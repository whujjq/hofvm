#!/usr/bin/env python3
# -*- coding: utf-8 -*-
"""
mim1_core.py — 候选 mim-1（CondDDR-k2 凝聚 DDR 互伴随对）NUM 验证核心（sympy 精确有理）。

数学契约（全程一致）：z=G_h u（有向面变量）；φ=∂E/∂z（面共轭）；r=∇_u E=G_h^Tφ（单元残差）。
P1 义务 = 显式构造 F̂ 并证 r=D_h^T F̂（面局部单值、两端反号、边界面单侧项）——链式法则本身不给出该分解。

mim-1 能量（spec §energy）：
  E(u) = Σ_K E_K(U_K),  U_K = (u_σ^j)_{σ⊂∂K,j=0,1} 拼上单元均值 c_K
  E_K = ½‖∇p_K(U_K)‖²_{L²(K)} + ½ S_K(U_K) = ½ U_Kᵀ[N_K+S_K]U_K
  p_K ∈ P2：矩匹配最小二乘重建；N_K = G_Kᵀ M_1 G_K；S_K 核补（ker S_K=C_K）
  凝聚 c_K：A_K^cond = A_ff − A_fc A_cc⁻¹ A_cf

变量：每面 σ 两个矩 u_σ^0=(1/|σ|)∫_σ u、u_σ^1=∫_σ(s−s_σ)u ds；c_K 凝聚；全局未知 u∈R^{2F}。

雾区（如实记账，不裁剪）：
  (F-W) LS 重建权重 W 未在 spec 钉死（本核用单位权重 on 矩残差；P3 复现与 W 无关，P1 结构与 W 无关）。
  (F-S) S_K 的 Gram_{L²(∂K)} 具体内积未钉死（本核取欧氏投影 Π_{C_K^⊥}，仅保证 ker S_K=C_K、PSD）。
  两者均不进入 P1 面局部分解的结构性判据；若 G2 谱界依赖它们，另记。
"""
import sympy as sp

X, Y = sp.symbols('x y')
P2B = [sp.Integer(1), X, Y, X**2, X*Y, Y**2]          # P2 单项式基，6
P1B = [sp.Integer(1), X, Y]                            # P1 单项式基，3


# ---------------------------------------------------------------- exact geometry
def poly_area_centroid(verts):
    n = len(verts)
    A2 = sp.Integer(0); cx = sp.Integer(0); cy = sp.Integer(0)
    for i in range(n):
        x0, y0 = verts[i]; x1, y1 = verts[(i + 1) % n]
        cr = x0 * y1 - x1 * y0
        A2 += cr
        cx += (x0 + x1) * cr
        cy += (y0 + y1) * cr
    A = sp.simplify(A2 / 2)
    return A, (sp.simplify(cx / (3 * A2)), sp.simplify(cy / (3 * A2)))


def line_int(expr, a, b):
    """∫_σ expr ds over segment a→b, exact."""
    t = sp.Symbol('t', real=True)
    L = sp.sqrt((b[0] - a[0])**2 + (b[1] - a[1])**2)
    e = sp.expand(expr.subs({X: a[0] + t * (b[0] - a[0]), Y: a[1] + t * (b[1] - a[1])}))
    return sp.expand(L * sp.integrate(e, (t, 0, 1)))


def line_int_first_moment(expr, a, b):
    """∫_σ (s−s_σ) expr ds, s=弧长自 a 起, s_σ=|σ|/2（面心）。精确。"""
    t = sp.Symbol('t', real=True)   # t=s/|σ| ∈[0,1]
    L = sp.sqrt((b[0] - a[0])**2 + (b[1] - a[1])**2)
    e = sp.expand(expr.subs({X: a[0] + t * (b[0] - a[0]), Y: a[1] + t * (b[1] - a[1])}))
    # (s−s_σ) = |σ|(t−1/2), ds=|σ|dt
    return sp.expand(L**2 * sp.integrate((t - sp.Rational(1, 2)) * e, (t, 0, 1)))


def cell_integral(expr, verts):
    """∫_K expr dxdy over convex polygon (triangle fan from centroid), exact."""
    A, c = poly_area_centroid(verts)
    total = sp.Integer(0)
    n = len(verts)
    s, t = sp.symbols('s t', real=True)
    for i in range(n):
        a, b, cc = c, verts[i], verts[(i + 1) % n]
        jac = sp.Abs((b[0] - a[0]) * (cc[1] - a[1]) - (b[1] - a[1]) * (cc[0] - a[0]))
        sub = {X: a[0] + s * (b[0] - a[0]) + t * (cc[0] - a[0]),
               Y: a[1] + s * (b[1] - a[1]) + t * (cc[1] - a[1])}
        e = sp.expand(expr.subs(sub))
        total += jac * sp.integrate(sp.integrate(e, (t, 0, 1 - s)), (s, 0, 1))
    return sp.simplify(total)


class Mesh:
    """多边形网格（CCW 顶点）。面：内面 (c1→c2, n̂ 由 c1 指向 c2)、边界面 (c, n̂ 外向)。"""
    def __init__(self, polys, name=""):
        self.name = name
        self.polys = [[(sp.Rational(x), sp.Rational(y)) for x, y in P] for P in polys]
        self.nc = len(self.polys)
        self.A, self.cent, self.h = [], [], []
        for P in self.polys:
            a, c = poly_area_centroid(P)
            self.A.append(a); self.cent.append(c)
            # h_K = 直径（顶点两两最大距）
            hh = sp.Integer(0)
            for i in range(len(P)):
                for j in range(i + 1, len(P)):
                    d = sp.sqrt((P[i][0] - P[j][0])**2 + (P[i][1] - P[j][1])**2)
                    hh = sp.Max(hh, d) if False else (d if sp.simplify(d - hh) > 0 else hh)
            self.h.append(sp.simplify(hh))
        edge_map = {}
        for ci, P in enumerate(self.polys):
            n = len(P)
            for i in range(n):
                a, b = P[i], P[(i + 1) % n]
                key = frozenset([a, b])
                edge_map.setdefault(key, []).append((ci, a, b))
        self.ifaces, self.bfaces = [], []
        for key, lst in edge_map.items():
            if len(lst) == 2:
                (c1, a1, b1), (c2, a2, b2) = lst
                self.ifaces.append(self._mkface(c1, a1, b1, c2=c2))
            else:
                (c, a, b), = lst
                self.bfaces.append(self._mkface(c, a, b, c2=None))
        # 全局面编号：内面在前，边界面在后
        self.faces = self.ifaces + self.bfaces
        self.nf = len(self.faces)
        for i, f in enumerate(self.faces):
            f['gidx'] = i

    def _mkface(self, c1, a, b, c2):
        d = (b[0] - a[0], b[1] - a[1])
        L = sp.sqrt(d[0]**2 + d[1]**2)
        nhat = (sp.simplify(d[1] / L), sp.simplify(-d[0] / L))  # outward of c1 (CCW)
        if c2 is not None:
            hs = sp.sqrt((self.cent[c2][0] - self.cent[c1][0])**2 +
                         (self.cent[c2][1] - self.cent[c1][1])**2)
        else:
            mid = ((a[0] + b[0]) / 2, (a[1] + b[1]) / 2)
            hs = sp.sqrt((mid[0] - self.cent[c1][0])**2 + (mid[1] - self.cent[c1][1])**2)
        return dict(c1=c1, c2=c2, a=a, b=b, nhat=nhat, L=L, h=sp.simplify(hs))


# ---------------------------------------------------------------- P2 LS reconstruction
def cell_moment_matrix(P):
    """M: P2 系数 a → 矩向量 [∫σ_i p; ∫σ_i(s−s_σ)p; ∫K p]，(2m+1)×6。"""
    m = len(P)
    rows = []
    for i in range(m):
        a, b = P[i], P[(i + 1) % m]
        rows.append([line_int(phi, a, b) for phi in P2B])
    for i in range(m):
        a, b = P[i], P[(i + 1) % m]
        rows.append([line_int_first_moment(phi, a, b) for phi in P2B])
    rows.append([cell_integral(phi, P) for phi in P2B])
    return sp.Matrix(rows)


def cell_target_map(P):
    """L: U=(u_i^0,u_i^1,c) → 目标矩 b=[u_i^0|σ_i|; u_i^1; c|K|]，(2m+1)×(2m+1)。"""
    m = len(P)
    A, _ = poly_area_centroid(P)
    nU = 2 * m + 1
    L = sp.zeros(nU, nU)
    for i in range(m):
        a, b = P[i], P[(i + 1) % m]
        Ls = sp.sqrt((b[0] - a[0])**2 + (b[1] - a[1])**2)
        L[i, 2 * i] = Ls          # u_i^0 * |σ_i|
        L[m + i, 2 * i + 1] = 1   # u_i^1
    L[2 * m, 2 * m] = A           # c * |K|
    return L


def grad_coeff_map():
    """D: P2 系数 a → ∇p 在 P1² 基 [p_x·{1,x,y}, p_y·{1,x,y}] 的系数，6×6。"""
    # p = a0 + a1 x + a2 y + a3 x² + a4 xy + a5 y²
    # p_x = a1 + 2a3 x + a4 y ; p_y = a2 + a4 x + 2a5 y
    D = sp.zeros(6, 6)
    D[0, 1] = 1          # p_x·1
    D[1, 3] = 2          # p_x·x
    D[2, 4] = 1          # p_x·y
    D[3, 2] = 1          # p_y·1
    D[4, 4] = 1          # p_y·x
    D[5, 5] = 2          # p_y·y
    return D


def gram_P1_sq(P):
    """M_1 = Gram of P1² = blockdiag(Gram{1,x,y}, Gram{1,x,y}) on K，6×6。"""
    g = sp.zeros(3, 3)
    for i in range(3):
        for j in range(3):
            g[i, j] = cell_integral(P1B[i] * P1B[j], P)
    M1 = sp.zeros(6, 6)
    M1[0:3, 0:3] = g
    M1[3:6, 3:6] = g
    return M1


def build_local(P, Wweight=None):
    """返回 (A, N, S, G, Mk, Lmap, M) for cell K with CCW polygon P.
    U=(u_i^0,u_i^1,c)∈R^{2m+1}。A=N+S。"""
    m = len(P)
    nU = 2 * m + 1
    M = cell_moment_matrix(P)         # (2m+1)×6
    Lmap = cell_target_map(P)         # (2m+1)×(2m+1)
    D = grad_coeff_map()              # 6×6
    M1 = gram_P1_sq(P)                # 6×6
    # LS 权重（F-W：spec 未钉死，取单位）
    W = sp.eye(nU) if Wweight is None else Wweight
    # a = (MᵀWM)^{-1} Mᵀ W Lmap U
    MtWM = M.T * W * M
    R = MtWM.inv() * M.T * W * Lmap          # 6×(2m+1)
    G = D * R                                # 6×(2m+1)，U→∇p 系数
    N = G.T * M1 * G                         # (2m+1)×(2m+1)
    A_, hK = poly_area_centroid(P)
    # 直径 h（几何重算）
    hh = sp.Integer(0)
    for i in range(len(P)):
        for j in range(i + 1, len(P)):
            d = sp.sqrt((P[i][0] - P[j][0])**2 + (P[i][1] - P[j][1])**2)
            hh = d if sp.simplify(d - hh) > 0 else hh
    # C_K = {U(q):q∈P2} 在 U 坐标 = range(Clift), Clift=Lmap⁻¹ M（P2 系数→U 坐标）
    Clift = Lmap.inv() * M
    CC = Clift.T * Clift
    Proj = sp.eye(nU) - Clift * CC.inv() * Clift.T   # 投影到 C_K^⊥
    S = sp.simplify((A_ / hh**2) * (Proj.T * Proj))
    A = sp.simplify(N + S)
    return dict(A=A, N=N, S=S, G=G, M=M, Lmap=Lmap, D=D, M1=M1, Clift=Clift,
                area=A_, h=hh, m=m, nU=nU, P=P)


# ---------------------------------------------------------------- global assembly
class GlobalEnergy:
    """全局能量 E(u,c)=Σ_K ½ U_Kᵀ A_K U_K。变量 u[σ][j]（面矩，j=0,1）、c[K]。
    u_σ^1 是有向矩：胞内局向与全局 s 向一致取 +，反向取 −。"""
    def __init__(self, mesh):
        self.mesh = mesh
        self.nc = mesh.nc; self.nf = mesh.nf
        self.uvar = {(i, j): sp.Symbol('u_%d_%d' % (i, j)) for i in range(self.nf) for j in (0, 1)}
        self.cvar = {K: sp.Symbol('c_%d' % K) for K in range(self.nc)}
        # 全局面 (a,b) 方向存于 mesh.faces[i]['a'/'b']
        self.loc = []   # loc[K] = list of (global_face_idx, local_edge (a,b), match_sign_for_u1)
        for K, P in enumerate(mesh.polys):
            m = len(P)
            l = []
            for i in range(m):
                a, b = P[i], P[(i + 1) % m]
                gf, sign = self._find_face(a, b)
                l.append((gf, (a, b), sign))
            self.loc.append(l)
        self.Loc = {}   # per-cell build_local cache
        for K, P in enumerate(mesh.polys):
            self.Loc[K] = build_local(P)

    def _find_face(self, a, b):
        for i, f in enumerate(self.mesh.faces):
            if (f['a'], f['b']) == (a, b):
                return i, sp.Integer(1)
            if (f['a'], f['b']) == (b, a):
                return i, sp.Integer(-1)
        raise RuntimeError('face not found %s %s' % (a, b))

    def U_K(self, K):
        """局部 U_K = (u_i^0, u_i^1*, c_K)∈R^{2m+1}，u^1 带方向号。"""
        m = len(self.mesh.polys[K])
        U = sp.zeros(2 * m + 1, 1)
        for i in range(m):
            gf, _, sign = self.loc[K][i]
            U[2 * i] = self.uvar[(gf, 0)]
            U[2 * i + 1] = sign * self.uvar[(gf, 1)]
        U[2 * m] = self.cvar[K]
        return U

    def E(self):
        E = sp.Integer(0)
        for K in range(self.nc):
            UK = self.U_K(K); AK = self.Loc[K]['A']
            E += sp.Rational(1, 2) * (UK.T * AK * UK)[0]
        return sp.expand(E)

    def face_vars(self):
        return [self.uvar[(i, j)] for i in range(self.nf) for j in (0, 1)]

    def cell_vars(self):
        return [self.cvar[K] for K in range(self.nc)]
