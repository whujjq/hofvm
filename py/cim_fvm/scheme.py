"""单值 SIPG 通量装配 + 稳态守恒更新（规格 §1.2–§1.5）。

F̂_{K,σ} = -|σ| ({{Λ∇p}}·n) + |σ| η_σ [p]，η_σ = η0 σmax(Λ)/h_σ；
边界面单侧 + 边界罚项。矩恢复线性 ⇒ 全系统对 u 线性：Au = b。
"""
import numpy as np
import scipy.sparse as sp
import scipy.sparse.linalg as spla
from .quadrature import poly_integral
from .recovery import Recovery


def sigma_max_2x2(Lam):
    w = np.linalg.eigvalsh(np.asarray(Lam, dtype=float))
    return float(w.max())


def val_at(d, xi, Sig):
    """p_K(x_K+ξ)（平均保持版）：常数项 = u_K - ½tr(H Σ_K)，见规格 §1.1。"""
    u, mx, my, hxx, hxy, hyy = d
    corr = 0.5 * (hxx * Sig[0, 0] + 2 * hxy * Sig[0, 1] + hyy * Sig[1, 1])
    return (u - corr) + mx * xi[0] + my * xi[1] \
        + 0.5 * (hxx * xi[0]**2 + 2 * hxy * xi[0] * xi[1] + hyy * xi[1]**2)


def grad_at(d, xi):
    u, mx, my, hxx, hxy, hyy = d
    return np.array([mx + hxx * xi[0] + hxy * xi[1],
                     my + hxy * xi[0] + hyy * xi[1]])


def val_row(xi, Sig):
    """val_at 对 d 的线性系数行 (6,)（含平均保持修正）。"""
    return np.array([1.0, xi[0], xi[1],
                     0.5 * xi[0]**2 - 0.5 * Sig[0, 0],
                     xi[0] * xi[1] - Sig[0, 1],
                     0.5 * xi[1]**2 - 0.5 * Sig[1, 1]])


def grad_rows(xi):
    """grad_at 对 d 的线性系数 (2, 6)。"""
    G = np.zeros((2, 6))
    G[0] = [0, 1, 0, xi[0], xi[1], 0]
    G[1] = [0, 0, 1, 0, xi[0], xi[1]]
    return G


class Scheme:
    def __init__(self, mesh, Lam, eta0=10.0, degree="P2", h_sigma_mode="max"):
        self.mesh = mesh
        self.Lam = np.asarray(Lam, dtype=float)
        self.smag = sigma_max_2x2(self.Lam)
        self.eta0 = eta0
        self.degree = degree          # "P1": 仅 m；"P2": m+H
        self.h_sigma_mode = h_sigma_mode  # "min" | "max"（L0.3 裁决对象，其余冻结）
        self.rec = Recovery(mesh)
        # 每胞二阶中心矩张量 Σ_K = (1/|K|)∫ ξξᵀ（T3 求积，二次精确）
        self.Sigma = np.zeros((mesh.nc, 2, 2))
        for k in range(mesh.nc):
            xK = mesh.centroids[k]
            a = mesh.areas[k]
            self.Sigma[k, 0, 0] = poly_integral(mesh, k, lambda x: (x[0]-xK[0])**2, rule="T3") / a
            s01 = poly_integral(mesh, k, lambda x: (x[0]-xK[0])*(x[1]-xK[1]), rule="T3") / a
            self.Sigma[k, 0, 1] = s01; self.Sigma[k, 1, 0] = s01
            self.Sigma[k, 1, 1] = poly_integral(mesh, k, lambda x: (x[1]-xK[1])**2, rule="T3") / a
        self._dof_maps()
        self._assemble()

    def _dof_maps(self):
        """每胞 d = (u, mx, my, hxx, hxy, hyy) 对全局 u 的线性映射 (idx, Bm, B)。"""
        self.maps = []
        for k in range(self.mesh.nc):
            pat, B = self.rec.dof_map(k)     # B (5, #patch)：m, H 行
            if self.degree == "P1":
                B = B.copy()
                B[2:] = 0.0                  # H = 0
            idx = np.array(pat, dtype=int)
            self.maps.append((idx, B))

    def _h_sigma(self, cA, cB):
        """罚参数长度尺度（L0.3 裁决对象）：h_σ = min/max(h_K, h_L)；边界面用 h_K。"""
        if cB < 0:
            return self.mesh.h_cell(cA)
        hA, hB = self.mesh.h_cell(cA), self.mesh.h_cell(cB)
        return min(hA, hB) if self.h_sigma_mode == "min" else max(hA, hB)

    def dof_matrix(self, k):
        """6 × nc 稀疏行块：d_K = M_K u（稠密小阵按 patch 展开即可）。"""
        return self.maps[k]

    def recover(self, u):
        """唯一恢复入口（L0.1）：P1 时 Hessian 分量强制清零。

        `run_one`、`face_fluxes` 及一切诊断必须走这里，禁止直用 `self.rec.recover`——
        否则 P1 的诊断会掊入最小二乘 H（口径混乱，见 FAILURES 账本 L0.1）。"""
        d = self.rec.recover(u)
        if self.degree == "P1":
            d = d.copy()
            d[:, 3:] = 0.0
        return d

    def cell_dof_contrib(self, k):
        """返回 (idx, C)：d_K = C @ u[idx]，C 形状 (6, #idx)。"""
        idx, B = self.maps[k]
        C = np.zeros((6, len(idx)))
        C[0, list(idx).index(k)] = 1.0
        C[1:] = B
        return idx, C

    def _assemble(self):
        mesh = self.mesh
        nc = mesh.nc
        rows, cols, vals = [], [], []
        b = np.zeros(nc)

        def add_entry(r, c, v):
            rows.append(r); cols.append(c); vals.append(v)

        # 预取每胞 dof 映射
        contrib = [self.cell_dof_contrib(k) for k in range(nc)]

        for fi, (cA, cB, v0, v1, mid, ln, nA) in enumerate(mesh.faces):
            hsig = self._h_sigma(cA, cB)
            eta = self.eta0 * self.smag / hsig
            if cB >= 0:
                # 内面：F_K = -|σ| (Λ(gK+gL)/2)·n + |σ| η (vK - vL)
                for (K, L, sgn) in ((cA, cB, 1.0), (cB, cA, -1.0)):
                    n = nA if K == cA else -nA
                    xiK = mesh.xi(K, mid); xiL = mesh.xi(L, mid)
                    idxK, CK = contrib[K]; idxL, CL = contrib[L]
                    SigK = self.Sigma[K]; SigL = self.Sigma[L]
                    gK = grad_rows(xiK) @ CK      # (2, #idxK) ∇p_K(mid) 对 u
                    gL = grad_rows(xiL) @ CL
                    vK = val_row(xiK, SigK) @ CK        # (1, #idxK)
                    vL = val_row(xiL, SigL) @ CL
                    # 系数行：对 K 侧 -|σ| * 0.5 (Λ gK)·n + |σ| η vK
                    coefK = -ln * 0.5 * n @ (self.Lam @ gK) + ln * eta * vK
                    coefL = -ln * 0.5 * n @ (self.Lam @ gL) - ln * eta * vL
                    for j, cj in zip(idxK, coefK):
                        add_entry(K, j, cj)
                    for j, cj in zip(idxL, coefL):
                        add_entry(K, j, cj)
            else:
                # 边界面：单侧 + 边界罚（ub 由调用方给）——此处仅存算子，b 由 solve 补
                K = cA
                n = nA
                xiK = mesh.xi(K, mid)
                idxK, CK = contrib[K]
                gK = grad_rows(xiK) @ CK
                vK = val_row(xiK, self.Sigma[K]) @ CK
                coefK = -ln * n @ (self.Lam @ gK) + ln * eta * vK
                for j, cj in zip(idxK, coefK):
                    add_entry(K, j, cj)
                self._bnd = getattr(self, "_bnd", [])
                self._bnd.append((K, mid, ln, eta))
            # 右端 f_K |K| 稍后加

        A = sp.coo_matrix((vals, (rows, cols)), shape=(nc, nc)).tocsr()
        self.A = A
        self._b = b

    def rhs(self, f, ub=None):
        """b[K] = f_K |K| + 边界罚项 |σ| η u_b(mid)。"""
        mesh = self.mesh
        b = np.array([poly_integral(mesh, k, f) for k in range(mesh.nc)])
        if ub is not None:
            for (K, mid, ln, eta) in getattr(self, "_bnd", []):
                b[K] += ln * eta * ub(mid)
        return b

    def solve(self, f, ub=None):
        b = self.rhs(f, ub)
        u = spla.spsolve(self.A.tocsc(), b)
        return u

    def face_fluxes(self, u, f=None, ub=None):
        """回算逐面通量（诊断用）：返回 list (fi, K, L, F_K, F_L or None)。"""
        mesh = self.mesh
        rec = self.recover(u)
        out = []
        for fi, (cA, cB, v0, v1, mid, ln, nA) in enumerate(mesh.faces):
            eta = self.eta0 * self.smag / self._h_sigma(cA, cB)
            if cB >= 0:
                xiK = mesh.xi(cA, mid); xiL = mesh.xi(cB, mid)
                gK = grad_at(rec[cA], xiK); gL = grad_at(rec[cB], xiL)
                vK = val_at(rec[cA], xiK, self.Sigma[cA]); vL = val_at(rec[cB], xiL, self.Sigma[cB])
                avg = 0.5 * (self.Lam @ gK + self.Lam @ gL)
                FK = -ln * float(avg @ nA) + ln * eta * (vK - vL)
                FL = -ln * float(avg @ (-nA)) + ln * eta * (vL - vK)
                out.append((fi, cA, cB, FK, FL))
            else:
                xiK = mesh.xi(cA, mid)
                gK = grad_at(rec[cA], xiK)
                vK = val_at(rec[cA], mid - mesh.centroids[cA], self.Sigma[cA])
                uval = ub(mid) if ub is not None else 0.0
                FK = -ln * float(self.Lam @ gK @ nA) + ln * eta * (vK - uval)
                out.append((fi, cA, -1, FK, None))
        return out
