"""单值 SIPG 通量装配 + 稳态守恒更新（规格 §1.2–§1.5），支持 P1/P2/P3/P4。

F̂_{K,σ} = -|σ| ({{Λ∇p}}·n) + |σ| η_σ [p]，η_σ = η0 σmax(Λ)/h_σ。
重构 p_K 为**平均保持 Taylor 多项式**（到 degree 阶），矩恢复线性 ⇒ 全系统 Au = b。
"""
import math
import numpy as np
import scipy.sparse as sp
import scipy.sparse.linalg as spla
from .quadrature import poly_integral, _monomials
from .recovery import Recovery


def sigma_max_2x2(Lam):
    w = np.linalg.eigvalsh(np.asarray(Lam, dtype=float))
    return float(w.max())


# 3 点 Gauss-Legendre（区间 [-1,1]，精确到 5 次），用于面通量 ∫_σ g ds
_GAUSS3_X = np.array([-np.sqrt(3 / 5), 0.0, np.sqrt(3 / 5)])
_GAUSS3_W = np.array([5 / 9, 8 / 9, 5 / 9])


# ---- 平均保持 Taylor 重构（degree 参数化）----

def _mom_val(monomials, d, xi, mom_cent):
    """p(xi) = u + Σ_{|α|≥1} (d_α/α!)(ξ^α − M_α)。一阶中心矩恒 0，不修正。"""
    p = d[0]
    for j in range(1, len(d)):
        a, b = monomials[j]
        fac = math.factorial(a) * math.factorial(b)
        term = xi[0] ** a * xi[1] ** b
        if a + b >= 2:
            term -= mom_cent.get((a, b), 0.0)
        p += d[j] / fac * term
    return p


def _mom_grad(monomials, d, xi):
    g = np.zeros(2)
    for j in range(1, len(d)):
        a, b = monomials[j]
        fac = math.factorial(a) * math.factorial(b)
        if a > 0:
            g[0] += d[j] / fac * a * xi[0] ** (a - 1) * xi[1] ** b
        if b > 0:
            g[1] += d[j] / fac * b * xi[0] ** a * xi[1] ** (b - 1)
    return g


def _mom_val_row(monomials, xi, mom_cent):
    row = np.zeros(len(monomials))
    row[0] = 1.0
    for j in range(1, len(monomials)):
        a, b = monomials[j]
        fac = math.factorial(a) * math.factorial(b)
        term = xi[0] ** a * xi[1] ** b
        if a + b >= 2:
            term -= mom_cent.get((a, b), 0.0)
        row[j] = term / fac
    return row


def _mom_grad_rows(monomials, xi):
    G = np.zeros((2, len(monomials)))
    for j in range(1, len(monomials)):
        a, b = monomials[j]
        fac = math.factorial(a) * math.factorial(b)
        if a > 0:
            G[0, j] = a * xi[0] ** (a - 1) * xi[1] ** b / fac
        if b > 0:
            G[1, j] = b * xi[0] ** a * xi[1] ** (b - 1) / fac
    return G


# 兼容旧签名（P2 的 val_at/grad_at/val_row/grad_rows），供外部诊断引用
_NDOF_TO_DEG = {6: 2, 10: 3, 15: 4}


def _deg_of(d):
    return _NDOF_TO_DEG.get(len(d), 2)


def val_at(d, xi, mom_cent):
    """val_at 兼容两种 mom_cent：dict {(a,b): M_ab} 或旧 2×2 二阶中心矩数组。"""
    if isinstance(mom_cent, dict):
        cent = mom_cent
    else:
        cent = {(2, 0): mom_cent[0, 0], (1, 1): mom_cent[0, 1], (0, 2): mom_cent[1, 1]}
    return _mom_val(_monomials(_deg_of(d)), d, xi, cent)


def grad_at(d, xi):
    return _mom_grad(_monomials(_deg_of(d)), d, xi)


class Scheme:
    def __init__(self, mesh, Lam, eta0=10.0, degree="P2", h_sigma_mode="max"):
        self.mesh = mesh
        # Lam 可为常数 2×2 矩阵，或变系数函数 x ↦ 2×2 矩阵（在面 Gauss 点采样）
        if callable(Lam):
            self.Lam_fn = lambda x: np.asarray(Lam(x), dtype=float)
        else:
            L = np.asarray(Lam, dtype=float)
            self.Lam_fn = lambda x: L
        # 罚参数用全局 sup σmax(Λ)（在形心采样近似）
        self.smag = max(sigma_max_2x2(self.Lam_fn(mesh.centroids[k]))
                        for k in range(mesh.nc))
        self.eta0 = eta0
        self.degree = degree
        self.h_sigma_mode = h_sigma_mode
        # P1 复用 P2 恢复（仅保留 m）；P2/P3/P4 各自阶
        rec_degree = "P2" if degree == "P1" else degree
        self.rec = Recovery(mesh, degree=rec_degree)
        self.pdeg = self.rec.pdeg
        self.ndof = self.rec.ndof
        self.mons = _monomials(self.pdeg)
        # 各阶中心矩 M_α = (1/|K|)∫ ξ^α（degree≥2 才需，用于平均保持修正）
        rule = "T3" if self.pdeg <= 2 else "T7"
        self.mom_cent = []
        for k in range(mesh.nc):
            xK = mesh.centroids[k]
            area = mesh.areas[k]
            cent = {}
            for (a, b) in self.mons:
                if a + b >= 2:
                    f = (lambda x, a=a, b=b, xK=xK:
                         (x[0] - xK[0]) ** a * (x[1] - xK[1]) ** b)
                    cent[(a, b)] = poly_integral(mesh, k, f, rule=rule) / area
            self.mom_cent.append(cent)
        self._dof_maps()
        self._assemble()

    def _lam(self, x):
        """在点 x 采样扩散张量 Λ(x)。"""
        return self.Lam_fn(x)

    def _dof_maps(self):
        """每胞 d = (u, 各阶矩) 对全局 u 的线性映射 (idx, B)。"""
        self.maps = []
        for k in range(self.mesh.nc):
            pat, B = self.rec.dof_map(k)     # B (ndof-1, #patch)
            if self.degree == "P1":
                B = B.copy()
                B[2:] = 0.0                  # H 及更高阶清零
            idx = np.array(pat, dtype=int)
            self.maps.append((idx, B))

    def _h_sigma(self, cA, cB):
        """罚参数长度尺度（L0.3 裁决对象）：h_σ = min/max(h_K, h_L)；边界面用 h_K。"""
        if cB < 0:
            return self.mesh.h_cell(cA)
        hA, hB = self.mesh.h_cell(cA), self.mesh.h_cell(cB)
        return min(hA, hB) if self.h_sigma_mode == "min" else max(hA, hB)

    def _face_pts(self, v0, v1):
        """面 [v0, v1] 上的 3 点 Gauss-Legendre 求积点与权重（∫_σ g ds = Σ w·g(x)）。"""
        p0 = self.mesh.points[v0]
        p1 = self.mesh.points[v1]
        ln = float(np.hypot(p1[0] - p0[0], p1[1] - p0[1]))
        mid = 0.5 * (p0 + p1)
        tvec = (p1 - p0) / ln
        out = []
        for xi, wi in zip(_GAUSS3_X, _GAUSS3_W):
            x = mid + 0.5 * xi * ln * tvec
            out.append((x, 0.5 * wi * ln))
        return out

    def recover(self, u):
        """唯一恢复入口（L0.1）：P1 时 Hessian 及更高阶强制清零。"""
        d = self.rec.recover(u)
        if self.degree == "P1":
            d = d.copy()
            d[:, 3:] = 0.0
        return d

    def cell_dof_contrib(self, k):
        """返回 (idx, C)：d_K = C @ u[idx]，C 形状 (ndof, #idx)。"""
        idx, B = self.maps[k]
        C = np.zeros((self.ndof, len(idx)))
        C[0, list(idx).index(k)] = 1.0
        C[1:] = B
        return idx, C

    def _assemble(self):
        mesh = self.mesh
        nc = mesh.nc
        mons = self.mons
        rows, cols, vals = [], [], []
        b = np.zeros(nc)

        def add_entry(r, c, v):
            rows.append(r); cols.append(c); vals.append(v)

        contrib = [self.cell_dof_contrib(k) for k in range(nc)]

        for fi, (cA, cB, v0, v1, mid, ln, nA) in enumerate(mesh.faces):
            hsig = self._h_sigma(cA, cB)
            eta = self.eta0 * self.smag / hsig
            gpts = self._face_pts(v0, v1)
            if cB >= 0:
                for (K, L, sgn) in ((cA, cB, 1.0), (cB, cA, -1.0)):
                    n = nA if K == cA else -nA
                    idxK, CK = contrib[K]; idxL, CL = contrib[L]
                    coefK = np.zeros(len(idxK)); coefL = np.zeros(len(idxL))
                    for x, w in gpts:
                        xiK = mesh.xi(K, x); xiL = mesh.xi(L, x)
                        gK = _mom_grad_rows(mons, xiK) @ CK
                        gL = _mom_grad_rows(mons, xiL) @ CL
                        vK = _mom_val_row(mons, xiK, self.mom_cent[K]) @ CK
                        vL = _mom_val_row(mons, xiL, self.mom_cent[L]) @ CL
                        coefK += w * (-0.5 * n @ (self._lam(x) @ gK) + eta * vK)
                        coefL += w * (-0.5 * n @ (self._lam(x) @ gL) - eta * vL)
                    for j, cj in zip(idxK, coefK):
                        add_entry(K, j, cj)
                    for j, cj in zip(idxL, coefL):
                        add_entry(K, j, cj)
            else:
                K = cA
                n = nA
                idxK, CK = contrib[K]
                coefK = np.zeros(len(idxK))
                for x, w in gpts:
                    xiK = mesh.xi(K, x)
                    gK = _mom_grad_rows(mons, xiK) @ CK
                    vK = _mom_val_row(mons, xiK, self.mom_cent[K]) @ CK
                    coefK += w * (-n @ (self._lam(x) @ gK) + eta * vK)
                for j, cj in zip(idxK, coefK):
                    add_entry(K, j, cj)
                self._bnd = getattr(self, "_bnd", [])
                self._bnd.append((K, v0, v1, ln, eta))

        A = sp.coo_matrix((vals, (rows, cols)), shape=(nc, nc)).tocsr()
        self.A = A
        self._b = b

    def rhs(self, f, ub=None):
        """b[K] = f_K |K| + 边界罚项 ∫_σ η u_b ds。"""
        mesh = self.mesh
        b = np.array([poly_integral(mesh, k, f) for k in range(mesh.nc)])
        if ub is not None:
            for (K, v0, v1, ln, eta) in getattr(self, "_bnd", []):
                for x, w in self._face_pts(v0, v1):
                    b[K] += w * eta * ub(x)
        return b

    def solve(self, f, ub=None):
        b = self.rhs(f, ub)
        u = spla.spsolve(self.A.tocsc(), b)
        return u

    def face_fluxes(self, u, f=None, ub=None):
        """回算逐面通量（诊断用）：返回 list (fi, K, L, F_K, F_L or None)。"""
        mesh = self.mesh
        mons = self.mons
        rec = self.recover(u)
        out = []
        for fi, (cA, cB, v0, v1, mid, ln, nA) in enumerate(mesh.faces):
            eta = self.eta0 * self.smag / self._h_sigma(cA, cB)
            gpts = self._face_pts(v0, v1)
            if cB >= 0:
                FK = 0.0; FL = 0.0
                for x, w in gpts:
                    xiK = mesh.xi(cA, x); xiL = mesh.xi(cB, x)
                    gK = _mom_grad(mons, rec[cA], xiK); gL = _mom_grad(mons, rec[cB], xiL)
                    vK = _mom_val(mons, rec[cA], xiK, self.mom_cent[cA])
                    vL = _mom_val(mons, rec[cB], xiL, self.mom_cent[cB])
                    avg = 0.5 * (self._lam(x) @ gK + self._lam(x) @ gL)
                    FK += w * (-float(avg @ nA) + eta * (vK - vL))
                    FL += w * (-float(avg @ (-nA)) + eta * (vL - vK))
                out.append((fi, cA, cB, FK, FL))
            else:
                FK = 0.0
                for x, w in gpts:
                    xiK = mesh.xi(cA, x)
                    gK = _mom_grad(mons, rec[cA], xiK)
                    vK = _mom_val(mons, rec[cA], xiK, self.mom_cent[cA])
                    uval = ub(x) if ub is not None else 0.0
                    FK += w * (-float(self._lam(x) @ gK @ nA) + eta * (vK - uval))
                out.append((fi, cA, -1, FK, None))
        return out
