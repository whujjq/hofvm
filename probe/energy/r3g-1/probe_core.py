#!/usr/bin/env python3
# -*- coding: utf-8 -*-
"""probe_core.py — r3g-1 数值核心：网格 / 矩 / 行组 / 设计程序 / 谱（NUM 通道）

契约（与 spec 逐字一致）：
  z = [Dū; m]（Dū 含边界行 (Dū)_σ = ĝ_σ − ū_K ⇒ z = Dū + g，g=ĝ 仅边界面）；
  φ = ∂E/∂z = W z；F̂ = φ_face = H Dū + C m；r_mean = ∇_ūE = Dᵀ F̂；ψ = ∂E/∂m。
  E = ½ zᵀ W z（½ 钉死）。A_h = Gᵀ W G，G = blkdiag(D, I)。
  矩：m_{K,α} = h_K^{-|α|}|K|^{-1}∫_K u(x)(x−x_K)^α dx，h_K = |K|^{1/d}（雾区：h_K 定义 spec 未钉死，此处声明）。
  荷载：b_K = ∫_K f；ℓ_{K,α} = h_K^{-|α|}∫_K f(x)(x−x_K)^α dx。
  通量行 RHS：F̂_σ(z_p) = ∫_σ λ∇p·n_σ（n_σ = D 方向：内部 K→L、边界外向）；
  R_σ := −F̂_σ（1D 绿参照 (R_0,R_n)=(0,−2) for p=x² 逐字保留）。

W_0（对角参考度量）：H0_σσ = λ^h_σ|σ|/d_σ（内部 λ^h=2λ_Kλ_L/(λ_K+λ_L)，边界 λ^h=λ_K；
  边界 d_σ=2·dist(x_K,x_σ)）；M0 = λ_K|K|h_K² δ_{αβ}。
"""
import math
import numpy as np

NM = 5
MOMS = [(1, 0), (0, 1), (2, 0), (1, 1), (0, 2)]          # 矩多重指标（5/胞，k=2,d=2）
MONOS = [(0, 0), (1, 0), (0, 1), (2, 0), (1, 1), (0, 2)]  # P2 单项式基（6）
NB = len(MONOS)

# ---- 三角形 7 点 5 次精确求积（重心坐标，权重和=1） ----
_TRI_RULE = [
    ((0.59715871789770, 0.20143838031915, 0.20143838031915), 0.13239415278851),
    ((0.20143838031915, 0.59715871789770, 0.20143838031915), 0.13239415278851),
    ((0.20143838031915, 0.20143838031915, 0.59715871789770), 0.13239415278851),
    ((0.12494950323323, 0.43752524838338, 0.43752524838338), 0.12593918054483),
    ((0.43752524838338, 0.12494950323323, 0.43752524838338), 0.12593918054483),
    ((0.43752524838338, 0.43752524838338, 0.12494950323323), 0.12593918054483),
    ((1.0 / 3.0, 1.0 / 3.0, 1.0 / 3.0), 0.225),
]
# ---- 边 3 点 Gauss（[−1,1]→边），对 deg≤5 精确 ----
_EDGE_G = [(-math.sqrt(3.0 / 5.0), 5.0 / 9.0), (0.0, 8.0 / 9.0),
           (math.sqrt(3.0 / 5.0), 5.0 / 9.0)]


def mono_val(mono, x, y):
    return x ** mono[0] * y ** mono[1]


def mono_grad(mono, x, y):
    a, b = mono
    dx = a * x ** (a - 1) * y ** b if a > 0 else 0.0
    dy = b * x ** a * y ** (b - 1) if b > 0 else 0.0
    return np.array([dx, dy])


class Mesh:
    """多边形网格。faces: (v0,v1,cA,cB|None)；内部 n 由 cA 指向 cB，边界面 n 外向。
    D[f,cA]=−1；内部 D[f,cB]=+1；边界 z=ĝ−ū_{cA}（D[f,cA]=−1）。"""

    def __init__(self, verts, cells, lam=None, name=""):
        self.verts = np.asarray(verts, float)
        self.cells = [list(map(int, c)) for c in cells]
        self.nc = len(self.cells)
        self.lam = np.ones(self.nc) if lam is None else np.asarray(lam, float)
        self.name = name
        self._build()

    def _build(self):
        V, C = self.verts, self.cells
        self.area = np.zeros(self.nc)
        self.cent = np.zeros((self.nc, 2))
        self.hK = np.zeros(self.nc)
        for k, poly in enumerate(C):
            pts = V[poly]
            a = 0.0
            cx = cy = 0.0
            for i in range(len(pts)):
                x0, y0 = pts[i]
                x1, y1 = pts[(i + 1) % len(pts)]
                cr = x0 * y1 - x1 * y0
                a += cr
                cx += (x0 + x1) * cr
                cy += (y0 + y1) * cr
            a /= 2.0
            self.area[k] = a
            self.cent[k] = (cx / (6.0 * a), cy / (6.0 * a))
            self.hK[k] = math.sqrt(abs(a))      # h_K = |K|^{1/d}, d=2
        # 边→胞
        emap = {}
        for k, poly in enumerate(C):
            for i in range(len(poly)):
                e = (min(poly[i], poly[(i + 1) % len(poly)]),
                     max(poly[i], poly[(i + 1) % len(poly)]))
                emap.setdefault(e, []).append(k)
        self.faces = []
        for (a, b), ks in sorted(emap.items()):
            if len(ks) == 2:
                cA, cB = sorted(ks)
                self.faces.append((a, b, cA, cB))
            elif len(ks) == 1:
                self.faces.append((a, b, ks[0], None))
            else:
                raise ValueError("edge with %d cells" % len(ks))
        self.nf = len(self.faces)
        nf, nc = self.nf, self.nc
        self.D = np.zeros((nf, nc))
        self.flen = np.zeros(nf)
        self.fmid = np.zeros((nf, 2))
        self.nrm = np.zeros((nf, 2))       # 单位 n：D 方向（内部 cA→cB；边界外向）
        self.dsig = np.zeros(nf)
        self.incident = [set() for _ in range(nf)]
        for f, (v0, v1, cA, cB) in enumerate(self.faces):
            w = V[v1] - V[v0]
            self.flen[f] = float(np.hypot(*w))
            self.fmid[f] = (V[v0] + V[v1]) / 2.0
            perp = np.array([w[1], -w[0]]) / self.flen[f]
            if cB is not None:
                ref = self.cent[cB] - self.cent[cA]
                if perp @ ref < 0:
                    perp = -perp
                self.D[f, cA] = -1.0
                self.D[f, cB] = +1.0
                self.dsig[f] = abs((self.cent[cB] - self.cent[cA]) @ perp)
                self.incident[f] = {cA, cB}
            else:
                ref = self.cent[cA] - self.fmid[f]
                if perp @ ref < 0:
                    perp = -perp
                self.D[f, cA] = -1.0
                self.dsig[f] = 2.0 * abs((self.cent[cA] - self.fmid[f]) @ perp)
                self.incident[f] = {cA}
            self.nrm[f] = perp

    # ---------- 求积 ----------
    def cell_quad(self, func):
        """∫_K func(x,y) dA（三角扇 + 7 点 5 次规则）。func(x,y)->float"""
        out = np.zeros(self.nc)
        V = self.verts
        for k, poly in enumerate(self.cells):
            c = self.cent[k]
            pts = V[poly]
            tot = 0.0
            for i in range(len(pts)):
                p0, p1 = pts[i], pts[(i + 1) % len(pts)]
                at = 0.5 * abs((p1[0] - c[0]) * (p0[1] - c[1]) - (p0[0] - c[0]) * (p1[1] - c[1]))
                for (l0, l1, l2), wgt in _TRI_RULE:
                    x = l0 * c[0] + l1 * p0[0] + l2 * p1[0]
                    y = l0 * c[1] + l1 * p0[1] + l2 * p1[1]
                    tot += wgt * at * func(x, y)
            out[k] = tot
        return out

    def edge_quad(self, func, f):
        """∫_σ func ds（3 点 Gauss，deg≤5 精确）"""
        v0, v1, _, _ = self.faces[f]
        p0, p1 = self.verts[v0], self.verts[v1]
        tot = 0.0
        for t, wgt in _EDGE_G:
            x = (1 - t) / 2 * p0[0] + (1 + t) / 2 * p1[0]
            y = (1 - t) / 2 * p0[1] + (1 + t) / 2 * p1[1]
            tot += wgt * func(x, y)
        return tot * self.flen[f] / 2.0

    # ---------- P2 基数据 ----------
    def basis_data(self, ghat_from=None):
        """对每个基 p 返回 (ubar, m, z, gvec)。ĝ_σ = 面平均（deg≤5 精确规则）。
        ghat_from: callable(x,y)->u，用于制造解（默认取基本身）。"""
        nbc = NB
        ub = np.zeros((nbc, self.nc))
        mm = np.zeros((nbc, self.nc, NM))
        gz = np.zeros((nbc, self.nf))
        for bi, mono in enumerate(MONOS):
            f_p = (lambda x, y, m=mono: mono_val(m, x, y))
            ub[bi] = self.cell_quad(f_p) / self.area
            for ia, al in enumerate(MOMS):
                fac = self.hK ** (-al[0] - al[1])
                # 逐胞：∫ p(x)(x−c)^α
                vals = np.zeros(self.nc)
                for k in range(self.nc):
                    cx, cy = self.cent[k]
                    vals[k] = self.cell_quad_cell(
                        k, lambda x, y, m=mono, a=al, c=(cx, cy):
                        mono_val(m, x, y) * (x - c[0]) ** a[0] * (y - c[1]) ** a[1])
                mm[bi, :, ia] = fac * vals / self.area
            for f in range(self.nf):
                if self.faces[f][3] is None:
                    gz[bi, f] = self.edge_quad(f_p, f) / self.flen[f]
        z = (self.D @ ub.T).T + gz          # (NB, nf)
        return ub, mm, z, gz

    def cell_quad_cell(self, k, func):
        V = self.verts
        poly = self.cells[k]
        c = self.cent[k]
        pts = V[poly]
        tot = 0.0
        for i in range(len(pts)):
            p0, p1 = pts[i], pts[(i + 1) % len(pts)]
            at = 0.5 * abs((p1[0] - c[0]) * (p0[1] - c[1]) - (p0[0] - c[0]) * (p1[1] - c[1]))
            for (l0, l1, l2), wgt in _TRI_RULE:
                x = l0 * c[0] + l1 * p0[0] + l2 * p1[0]
                y = l0 * c[1] + l1 * p0[1] + l2 * p1[1]
                tot += wgt * at * func(x, y)
        return tot

    # ---------- 行 RHS ----------
    def row_rhs(self, lam_mode="harm"):
        """返回 (erhs[NB,NB], mrhs[NB,nc], lrhs[NB,nc,NM], frhs[NB,nf])。
        erhs[a][b] = Σ_K λ_K ∫∇p_a·∇p_b；mrhs[bi][K] = −λ_K∫Δp；
        lrhs[bi][K,α] = h^{-|α|}∫(−λ_KΔp)(x−c)^α；frhs[bi][f] = ∫λ∇p·n（λ 取 λ^h）。
        材料界面 λ 取值：雾区声明——内部面取调和 λ^h_σ，边界取 λ_K。"""
        lamh = self.lam_face_harm()
        erhs = np.zeros((NB, NB))
        for a in range(NB):
            for b in range(a, NB):
                ma, mb = MONOS[a], MONOS[b]
                tot = self.cell_quad(lambda x, y, A=ma, B=mb:
                                     float(mono_grad(A, x, y) @ mono_grad(B, x, y)))
                erhs[a, b] = erhs[b, a] = float(np.dot(self.lam, tot))
        mrhs = np.zeros((NB, self.nc))
        lrhs = np.zeros((NB, self.nc, NM))
        frhs = np.zeros((NB, self.nf))
        for bi, mono in enumerate(MONOS):
            lap = mono[0] * (mono[0] - 1) + mono[1] * (mono[1] - 1)  # Δp for p=x^a y^b 是单项式情形
            # 一般 P2 基单项式：Δ(x^a y^b) = a(a−1)x^{a−2}y^b + b(b−1)x^a y^{b−2}
            def f_src(x, y, m=mono):
                a, b = m
                t = 0.0
                if a >= 2:
                    t += a * (a - 1) * x ** (a - 2) * y ** b
                if b >= 2:
                    t += b * (b - 1) * x ** a * y ** (b - 2)
                return -t                       # −Δp（λ_K 乘在外面）
            val = self.cell_quad(f_src)         # ∫_K (−Δp)
            mrhs[bi] = self.lam * val           # ∫_K f = −λ_K∫Δp
            for ia, al in enumerate(MOMS):
                fac = self.hK ** (-al[0] - al[1])
                vals = np.zeros(self.nc)
                for k in range(self.nc):
                    cx, cy = self.cent[k]
                    vals[k] = self.cell_quad_cell(
                        k, lambda x, y, fn=f_src, a=al, c=(cx, cy):
                        fn(x, y) * (x - c[0]) ** a[0] * (y - c[1]) ** a[1])
                lrhs[bi, :, ia] = self.lam * fac * vals
            for f in range(self.nf):
                frhs[bi, f] = lamh[f] * self.flen[f] * \
                    float(mono_grad(mono, *self.fmid[f]) @ self.nrm[f])
        return erhs, mrhs, lrhs, frhs

    def lam_face_harm(self):
        out = np.zeros(self.nf)
        for f, (v0, v1, cA, cB) in enumerate(self.faces):
            if cB is None:
                out[f] = self.lam[cA]
            else:
                la, lb = self.lam[cA], self.lam[cB]
                out[f] = 2.0 * la * lb / (la + lb)
        return out

    def wref_diag(self):
        """W_0 对角（z 序：faces 然后 moments）"""
        lamh = self.lam_face_harm()
        h0 = lamh * self.flen / self.dsig
        m0 = np.zeros((self.nc, NM))
        for ia in range(NM):
            m0[:, ia] = self.lam * self.area * self.hK ** 2
        return np.concatenate([h0, m0.reshape(-1)])


# ==========================================================================
# 行组构造（未知量 = 对称支撑对 (i,j), i≤j，z-索引空间）
# ==========================================================================
def build_unknowns(mesh):
    nf, nc = mesh.nf, mesh.nc
    uH, uC, uM = [], [], []
    for f in range(nf):
        for g in range(f, nf):
            if f == g or (mesh.incident[f] & mesh.incident[g]):
                uH.append((f, g))
    for f in range(nf):
        for K in sorted(mesh.incident[f]):
            for a in range(NM):
                uC.append((f, K, a))
    for K in range(nc):
        for a in range(NM):
            for b in range(a, NM):
                uM.append((K, a, b))
    unk = []
    for (f, g) in uH:
        unk.append(("H", f, g, f, g))
    for (f, K, a) in uC:
        unk.append(("C", f, K, a, f, nf + K * NM + a))
    for (K, a, b) in uM:
        unk.append(("M", K, a, b, nf + K * NM + a, nf + K * NM + b))
    return unk


def build_rows(mesh, zlist, mlist, erhs, mrhs, lrhs, frhs=None,
               energy_rows=True, mean_rows=True, moment_rows=True,
               moment_rhs_zero=False, flux_nb=None):
    """行 = (dict{uidx: coef}, rhs, group, tag)。zlist[bi]:(nf,), mlist[bi]:(nc,NM)"""
    nf, nc = mesh.nf, mesh.nc
    unk = build_unknowns(mesh)
    rows = []
    D = mesh.D

    def mflat(mb, K, a):
        return mb[K, a]

    if energy_rows:
        for a in range(NB):
            for b in range(a, NB):
                za, zb = zlist[a], zlist[b]
                ma, mb = mlist[a], mlist[b]
                coef = {}
                for ui, u in enumerate(unk):
                    if u[0] == "H":
                        _, f, g, _, _ = u
                        if f == g:
                            v = za[f] * zb[f]
                        else:
                            v = za[f] * zb[g] + za[g] * zb[f]
                    elif u[0] == "C":
                        _, f, K, al, _, _ = u
                        v = za[f] * mb[K, al] + ma[K, al] * zb[f]
                    else:
                        _, K, al, bt, _, _ = u
                        if al == bt:
                            v = ma[K, al] * mb[K, al]
                        else:
                            v = ma[K, al] * mb[K, bt] + ma[K, bt] * mb[K, al]
                    if abs(v) > 1e-14:
                        coef[ui] = v
                rows.append((coef, erhs[a, b], "energy", (a, b)))
    if mean_rows:
        for K in range(nc):
            for b in range(NB):
                zb, mb = zlist[b], mlist[b]
                coef = {}
                for ui, u in enumerate(unk):
                    if u[0] == "H":
                        _, f, g, _, _ = u
                        if f == g:
                            v = D[f, K] * zb[f]
                        else:
                            v = D[f, K] * zb[g] + D[g, K] * zb[f]
                    elif u[0] == "C":
                        _, f, Kp, al, _, _ = u
                        v = D[f, K] * mb[Kp, al]
                    else:
                        continue
                    if abs(v) > 1e-14:
                        coef[ui] = coef.get(ui, 0.0) + v
                rows.append((coef, mrhs[b, K], "mean", (K, b)))
    if moment_rows:
        for K in range(nc):
            for al in range(NM):
                for b in range(NB):
                    zb, mb = zlist[b], mlist[b]
                    coef = {}
                    for ui, u in enumerate(unk):
                        if u[0] == "C":
                            _, f, Kp, alp, _, _ = u
                            if Kp == K and alp == al:
                                coef[ui] = zb[f]
                        elif u[0] == "M":
                            _, Kp, a1, a2, _, _ = u
                            if Kp != K:
                                continue
                            if a1 == a2 == al:
                                coef[ui] = mb[K, al]
                            elif a1 == al:
                                coef[ui] = mb[K, a2]
                            elif a2 == al:
                                coef[ui] = mb[K, a1]
                    rhs = 0.0 if moment_rhs_zero else lrhs[b, K, al]
                    rows.append((coef, rhs, "moment", (K, al, b)))
    if frhs is not None:
        nfb = NB if flux_nb is None else flux_nb
        for f in range(nf):
            for b in range(nfb):
                zb, mb = zlist[b], mlist[b]
                coef = {}
                for ui, u in enumerate(unk):
                    if u[0] == "H":
                        _, f1, g1, _, _ = u
                        if f1 == f:
                            coef[ui] = zb[g1]
                        elif g1 == f:
                            coef[ui] = zb[f1]
                    elif u[0] == "C":
                        _, f1, K, al, _, _ = u
                        if f1 == f:
                            coef[ui] = mb[K, al]
                rows.append((coef, frhs[b, f], "flux", (f, b)))
    return unk, rows


def rows_to_system(rows, nu):
    A = np.zeros((len(rows), nu))
    rhs = np.zeros(len(rows))
    for r, (coef, val, *_t) in enumerate(rows):
        for ui, v in coef.items():
            A[r, ui] += v
        rhs[r] = val
    return A, rhs


def group_residuals(rows, sol):
    out = {}
    for coef, val, grp, _tag in rows:
        s = 0.0
        for ui, v in coef.items():
            s += v * sol[ui]
        out.setdefault(grp, []).append(abs(s - val))
    return {g: float(np.max(v)) if v else 0.0 for g, v in out.items()}


# ==========================================================================
# 设计程序：最小距离（KKT 线性）与两阶段 SDP（小 patch）
# ==========================================================================
def assemble_W(vec, unk, nz):
    W = np.zeros((nz, nz))
    for ui, u in enumerate(unk):
        i, j = u[-2], u[-1]
        W[i, j] += vec[ui]
        if i != j:
            W[j, i] += vec[ui]
    return W


def kkt_min_distance(rows, unk, w0z, exact=False):
    """min Σ_{(i,j)∈supp} (W_ij−W0_ij)²/(w0_i·w0_j) s.t. 行组精确。
    返回 (vec, W, cond)。exact=True 用 sympy 有理（小 patch）。"""
    nu = len(unk)
    if exact:
        import sympy as sp
        from sympy import Rational as R
        d = [R(1) / (R(str(w0z[u[-2]])) * R(str(w0z[u[-1]]))) for u in unk]
        nrow = len(rows)
        M = sp.zeros(nu + nrow, nu + nrow)
        b = sp.zeros(nu + nrow, 1)
        for ui in range(nu):
            M[ui, ui] = d[ui]
            b[ui] = d[ui] * R(str(w0z[unk[ui][-2]])) if unk[ui][-2] == unk[ui][-1] else 0
            # W0_ij = w0_i if i==j else 0
        for r, (coef, val, *_t) in enumerate(rows):
            for ui, v in coef.items():
                M[nu + r, ui] += sp.nsimplify(v)
                M[ui, nu + r] += sp.nsimplify(v)
            b[nu + r] = sp.nsimplify(val)
        sol = M.LUsolve(b)
        vec = [sol[i] for i in range(nu)]
        W = sp.zeros(int(np.max([u[-1] for u in unk])) + 1, int(np.max([u[-1] for u in unk])) + 1)
        nz = W.shape[0]
        for ui, u in enumerate(unk):
            i, j = u[-2], u[-1]
            W[i, j] += vec[ui]
            if i != j:
                W[j, i] += vec[ui]
        return vec, W, None
    d = np.array([1.0 / (w0z[u[-2]] * w0z[u[-1]]) for u in unk])
    A, rhs = rows_to_system(rows, nu)
    nrow = A.shape[0]
    KKT = np.zeros((nu + nrow, nu + nrow))
    KKT[:nu, :nu] = np.diag(d)
    KKT[:nu, nu:] = A.T
    KKT[nu:, :nu] = A
    rhsfull = np.zeros(nu + nrow)
    for ui, u in enumerate(unk):
        if u[-2] == u[-1]:
            rhsfull[ui] = d[ui] * w0z[u[-2]]
    rhsfull[nu:] = rhs
    sol, *_ = np.linalg.lstsq(KKT, rhsfull, rcond=None)
    vec = sol[:nu]
    W = assemble_W(vec, unk, len(w0z))
    return vec, W, None


def design_sdp(rows, unk, w0z, bisection=8, verbose=False):
    """两阶段：t* = max{t : 行组精确, W⪰t W_0, supp⊆S_min}；W=argmin Frobenius(W_0 度量)。"""
    import cvxpy as cp
    nz = len(w0z)
    nu = len(unk)
    S = np.zeros((nz, nz))
    W0m = np.diag(w0z)
    Gw = np.zeros((nz, nz))
    for u in unk:
        i, j = u[-2], u[-1]
        S[i, j] = S[j, i] = 1.0
        Gw[i, j] = Gw[j, i] = 1.0 / math.sqrt(w0z[i] * w0z[j])
    Sinv = np.ones((nz, nz))
    for i in range(nz):
        for j in range(nz):
            if S[i, j] == 0:
                Gw[i, j] = 0.0

    def solve(t_fix, obj):
        Wv = cp.Variable((nz, nz), symmetric=True)
        We = cp.multiply(S, Wv)
        cons = []
        for coef, val, *_t in rows:
            if not coef:
                continue
            expr = 0
            for ui, v in coef.items():
                i, j = unk[ui][-2], unk[ui][-1]
                expr = expr + v * We[i, j]
            cons.append(expr == val)
        if t_fix is not None:
            cons.append(We - t_fix * W0m >> 0)
        prob = cp.Problem(cp.Minimize(obj(We)), cons)
        for solver, kw in (("CLARABEL", {}), ("SCS", {"max_iters": 4000})):
            try:
                prob.solve(solver=solver, verbose=False, **kw)
                if prob.status in ("optimal", "optimal_inaccurate") and Wv.value is not None:
                    return np.multiply(S, Wv.value)
            except Exception:
                continue
        return None

    lo, hi = 0.0, 4.0
    tstar = None
    for _ in range(bisection):
        mid = (lo + hi) / 2.0
        Wt = solve(mid, lambda W: 0)
        if Wt is not None:
            lo = mid
        else:
            hi = mid
    tstar = lo
    W = solve(tstar, lambda W: cp.sum_squares(cp.multiply(Gw, W - W0m)))
    return W, tstar


def t_cert(W, w0z):
    """t = λ_min(W_0^{-1/2} W W_0^{-1/2})（Loewner 证书读数）"""
    d = 1.0 / np.sqrt(w0z)
    Wt = W * np.outer(d, d)
    return float(np.linalg.eigvalsh((Wt + Wt.T) / 2.0).min())


def cond_est(W):
    ev = np.linalg.eigvalsh((W + W.T) / 2.0)
    amin, amax = float(ev.min()), float(ev.max())
    if amin <= 0:
        return float("inf"), amin, amax
    return amax / amin, amin, amax


# ==========================================================================
# 谱：A_h 与 A_ref 广义特征值（均值零商空间）
# ==========================================================================
def assemble_A(W, mesh):
    nf, nc, NM_ = mesh.nf, mesh.nc, NM
    nx = nc + nc * NM_
    nz = nf + nc * NM_
    G = np.zeros((nz, nx))
    G[:nf, :nc] = mesh.D
    G[nf:, nc:] = np.eye(nc * NM_)
    return G.T @ W @ G


def stab_generalized(W, w0z, mesh, periodic):
    import scipy.linalg as sla
    A_h = assemble_A(W, mesh)
    W0 = np.diag(w0z)
    A_ref = assemble_A(W0, mesh)
    nx = A_h.shape[0]
    nc, NM_ = mesh.nc, NM
    if periodic:
        e = np.zeros(nx)
        e[:nc] = 1.0
        # 正交补基（QR）
        Q, _ = np.linalg.qr(np.eye(nx) - np.outer(e, e) / (e @ e))
        U = Q[:, 1:]
        Ah = U.T @ A_h @ U
        Ar = U.T @ A_ref @ U
    else:
        Ah, Ar = A_h, A_ref
    Ah = (Ah + Ah.T) / 2.0
    Ar = (Ar + Ar.T) / 2.0
    try:
        ev = sla.eigh(Ah, Ar, eigvals_only=True)
        lower = float(ev.min())
    except Exception:
        lower = float("nan")
    bare = float(np.linalg.eigvalsh(A_h).min())
    return lower, bare


# ==========================================================================
# 网格族
# ==========================================================================
def grid2d(nx, ny, perturb=0.0, periodic=True, lam=None, aspect=1.0, name=""):
    """结构 quad 网格。perturb: 顶点扰动（ε·h，x 向 sin 模式）；aspect: y 向拉伸（窄条）。"""
    hx, hy = 1.0 / nx, aspect / ny
    nvx, nvy = (nx, ny) if periodic else (nx + 1, ny + 1)
    verts = []
    vidx = {}
    for i in range(nvx):
        for j in range(nvy):
            x = i * hx + perturb * hx * math.sin(2 * math.pi * j / nvy)
            y = j * hy + perturb * hy * math.sin(2 * math.pi * i / nvx)
            vidx[(i, j)] = len(verts)
            verts.append((x, y))
    cells = []
    cidx = {}
    for i in range(nx):
        for j in range(ny):
            cidx[(i, j)] = len(cells)
            if periodic:
                cells.append([vidx[(i, j)], vidx[((i + 1) % nvx, j)],
                              vidx[((i + 1) % nvx, (j + 1) % nvy)], vidx[(i, (j + 1) % nvy)]])
            else:
                cells.append([vidx[(i, j)], vidx[(i + 1, j)],
                              vidx[(i + 1, j + 1)], vidx[(i, j + 1)]])
    name = name or f"quad-{nx}x{ny}-{'per' if periodic else 'dir'}-pert{perturb}-asp{aspect}"
    return Mesh(verts, cells, lam=lam, name=name)


def tri_grid(nx, ny, periodic=True, lam=None):
    """对角分裂 Cartesian 的三角网格（tri 族）"""
    hx, hy = 1.0 / nx, 1.0 / ny
    nvx, nvy = (nx, ny) if periodic else (nx + 1, ny + 1)
    verts = []
    vidx = {}
    for i in range(nvx):
        for j in range(nvy):
            vidx[(i, j)] = len(verts)
            verts.append((i * hx, j * hy))
    cells = []
    for i in range(nx):
        for j in range(ny):
            if periodic:
                v00 = vidx[(i, j)]
                v10 = vidx[((i + 1) % nvx, j)]
                v11 = vidx[((i + 1) % nvx, (j + 1) % nvy)]
                v01 = vidx[(i, (j + 1) % nvy)]
            else:
                v00 = vidx[(i, j)]
                v10 = vidx[(i + 1, j)]
                v11 = vidx[(i + 1, j + 1)]
                v01 = vidx[(i, j + 1)]
            cells.append([v00, v10, v11])
            cells.append([v00, v11, v01])
    name = f"tri-{nx}x{ny}-{'per' if periodic else 'dir'}"
    return Mesh(verts, cells, lam=lam, name=name)


def pentagon_patch(lam=None):
    """单胞五边形 patch（全 Dirichlet 边界）——混合族的五边形代表（覆盖有限，如实记账）"""
    verts = [(0.0, 0.0), (1.2, 0.0), (1.2, 0.8), (0.6, 1.3), (0.0, 0.8)]
    cells = [[0, 1, 2, 3, 4]]
    return Mesh(verts, cells, lam=lam, name="pentagon-1cell-dir")


# ==========================================================================
# 制造解数据（非多项式 u）
# ==========================================================================

def solution_data(mesh, ufun, ugrad):
    """u 光滑：返回 (ubar[nc], m[nc,NM], z[nf], gvec[nf], Jflux[nf])。
    z = Dū + g；Jflux = ∫_σ λ^h ∇u·n（5 点 Gauss）。"""
    ub = mesh.cell_quad(ufun) / mesh.area
    mm = np.zeros((mesh.nc, NM))
    for ia, al in enumerate(MOMS):
        fac = mesh.hK ** (-al[0] - al[1])
        vals = np.zeros(mesh.nc)
        for k in range(mesh.nc):
            cx, cy = mesh.cent[k]
            vals[k] = mesh.cell_quad_cell(
                k, lambda x, y, fn=ufun, a=al, c=(cx, cy):
                fn(x, y) * (x - c[0]) ** a[0] * (y - c[1]) ** a[1])
        mm[:, ia] = fac * vals / mesh.area
    gvec = np.zeros(mesh.nf)
    J = np.zeros(mesh.nf)
    lamh = mesh.lam_face_harm()
    for f in range(mesh.nf):
        J[f] = lamh[f] * mesh.edge_quad(
            lambda x, y, g=ugrad, f=f: float(g(x, y) @ mesh.nrm[f]), f)
        if mesh.faces[f][3] is None:
            gvec[f] = mesh.edge_quad(ufun, f) / mesh.flen[f]
    z = mesh.D @ ub + gvec
    return ub, mm, z, gvec, J

