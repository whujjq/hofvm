#!/usr/bin/env python3
# -*- coding: utf-8 -*-
"""
probe/energy/r3t-1/probe_core.py — r3t-1 验证波核心机器（exact ℚ + float 双轨）

契约口径（全程一致，勿用旧口径）：
  z = G_h u（有向面变量，方向 = +x/+y，z = u_right − u_left）；
  φ = ∂E/∂z（面共轭）；r = ∇_u E = G_h^T φ；P1: r = D_h^T F̂，F̂ := −φ，D := −G。
  E := ½ z^T W z（½ 口径）；等价窗形式 E = ½ Σ_K w_K^T B w_K（w_K = 窗胞数据）。

边界数据三分离（D1/D3 修复，本候选口径）：
  面槽 ĝ_σ = (1/|σ|)∫_σ g ds（仅面槽/通量行用面平均）；
  窗口 ghost 胞平均 g_{K*} = (1/|K*|)∫_{K*} g dx（重构用胞平均）；
  角 ghost 显式 = 角 ghost 胞上 g 的胞平均（不再用两 ĝ 平均）。

求积族规则（F6 修复）：𝔊_K = 逐向 (k+1) 点 Gauss–Legendre（矩精确 deg ≤ 2k）。
k 点 Gauss 保留为变异/族灯（M8/F7）。
"""
import numpy as np
import sympy as sym

# ==========================================================================
# 精确有理核心
# ==========================================================================
def offsets(k):
    """窗口胞偏移（K=0 在中心）：k=2 -> (-1,0,1)；k>=3 -> (-1,0,1,..,k-1)（窗口 k+1 胞）"""
    return list(range(-1, k))


def avg_monomial_cell(m, c, h):
    """∫_cell x^m dx / h，cell 中心 c、宽 h（c/h 可为 sympy 有理）"""
    if m < 0:
        return sym.Integer(0)
    return ((c + h / 2) ** (m + 1) - (c - h / 2) ** (m + 1)) / (h * (m + 1))


def int_monomial(m, h):
    """∫_{-h/2}^{h/2} t^m dt（奇次为零）"""
    if m < 0:
        return sym.Integer(0)
    if m % 2 == 1:
        return sym.Integer(0)
    return h ** (m + 1) / (2 ** m * (m + 1))


def inv_avg_map(k, h):
    """1D 反平均映射：窗口 k+1 胞平均 -> 次数 k 多项式系数（t = x − x_K）"""
    O = offsets(k)
    M = sym.zeros(k + 1, k + 1)
    for i, di in enumerate(O):
        for m in range(k + 1):
            M[i, m] = sym.expand(avg_monomial_cell(m, sym.Integer(di) * h, h))
    return M.inv()


def gauss_nodes_weights(n):
    """n 点 Gauss–Legendre 节点/权（[-1,1]，精确符号）。n ∈ {2,3,4}"""
    if n == 2:
        s = 1 / sym.sqrt(3)
        return [s, -s], [sym.Integer(1), sym.Integer(1)]
    if n == 3:
        s = sym.sqrt(sym.Rational(3, 5))
        return [sym.Integer(0), s, -s], [sym.Rational(8, 9), sym.Rational(5, 9), sym.Rational(5, 9)]
    if n == 4:
        s1 = sym.sqrt((sym.Integer(3) - 2 * sym.sqrt(sym.Rational(6, 5))) / 7)
        s2 = sym.sqrt((sym.Integer(3) + 2 * sym.sqrt(sym.Rational(6, 5))) / 7)
        w1 = (18 + sym.sqrt(30)) / 36
        w2 = (18 - sym.sqrt(30)) / 36
        return [s1, -s1, s2, -s2], [w1, w1, w2, w2]
    raise ValueError(n)


def gauss_moment(p, h, n):
    """n 点 Gauss 对 ∫_{-h/2}^{h/2} t^p dt 的值（精确符号）"""
    nodes, wts = gauss_nodes_weights(n)
    tot = sym.Integer(0)
    for xi, w in zip(nodes, wts):
        tot += w * (xi * h / 2) ** p
    return sym.expand(sym.simplify(tot * h / 2))


def cell_form(k, hx, hy, Lam, quad=None, mut=None):
    """逐胞能量二次型 B：w^T B w = ∫_K(∇R)^TΛ(∇R)（全量；E=½Σ w^TBw）。
    quad: None=矩精确；('gauss',n)=逐向 n 点 Gauss；'mid'=中点（M2 变异）。
    mut: 'M3'=a_0 去 −δ²ū/24；'M6'=横质量阵改对角。返回 (B, Xinv, Yinv)。"""
    a, b, c = Lam
    n = k + 1
    Xinv = inv_avg_map(k, hx)
    Yinv = inv_avg_map(k, hy)
    if mut == "M3":
        Xinv = Xinv.copy()
        Xinv[0, :] = sym.zeros(1, n)
        Xinv[0, 1] = sym.Integer(1)          # a_0 := ū_K（去反平均修正）

    def Ix(p):
        if quad == "mid":
            return hx if p == 0 else sym.Integer(0)
        if isinstance(quad, tuple) and quad[0] == "gauss":
            return gauss_moment(p, hx, quad[1])
        return int_monomial(p, hx)

    def Iy(p):
        if quad == "mid":
            return hy if p == 0 else sym.Integer(0)
        if isinstance(quad, tuple) and quad[0] == "gauss":
            return gauss_moment(p, hy, quad[1])
        return int_monomial(p, hy)

    idx = [(i, j) for i in range(n) for j in range(n)]
    B = sym.zeros(n * n, n * n)
    for (m, n1) in [(mm, nn) for mm in range(k + 1) for nn in range(k + 1)]:
        for (m2, n2) in [(mm, nn) for mm in range(k + 1) for nn in range(k + 1)]:
            coeff = sym.Integer(0)
            if m >= 1 and m2 >= 1:
                coeff += a * m * m2 * Ix(m + m2 - 2) * Iy(n1 + n2)
            if m >= 1 and n2 >= 1:
                coeff += b * m * n2 * Ix(m + m2 - 1) * Iy(n1 + n2 - 1)
            if m2 >= 1 and n1 >= 1:
                coeff += b * m2 * n1 * Ix(m + m2 - 1) * Iy(n1 + n2 - 1)
            if n1 >= 1 and n2 >= 1:
                coeff += c * n1 * n2 * Ix(m + m2) * Iy(n1 + n2 - 2)
            if coeff == 0:
                continue
            for r1, (i1, j1) in enumerate(idx):
                for r2, (i2, j2) in enumerate(idx):
                    B[r1, r2] += coeff * Xinv[m, i1] * Yinv[n1, j1] * Xinv[m2, i2] * Yinv[n2, j2]
    if mut == "M6":
        for r1 in range(n * n):
            for r2 in range(n * n):
                if (r1 % n) != (r2 % n):
                    B[r1, r2] = sym.Integer(0)
    B = sym.simplify(B)
    return B, Xinv, Yinv


def local_faces(k):
    """局部面变量树（(k+1)^2 胞 -> (k+1)^2-1 面）。
    ('x',a,b)：面在 (a+1/2,b) 连 (a,b)-(a+1,b)；('y',a,b)：面在 (a,b+1/2) 连 (a,b)-(a,b+1)。"""
    O = offsets(k)
    faces = []
    for j in O:
        for i in O[:-1]:
            faces.append(("x", i, j))
    for j in O[:-1]:
        faces.append(("y", 0, j))
    return faces


def local_T(k):
    """T：w_win − ū_K·1 = T z_local（树路径和）。行序 = offsets×offsets 展平。"""
    O = offsets(k)
    faces = local_faces(k)
    fidx = {f: cc for cc, f in enumerate(faces)}
    T = sym.zeros((k + 1) * (k + 1), len(faces))
    for ii, i in enumerate(O):
        for jj, j in enumerate(O):
            row = ii * (k + 1) + jj
            if i > 0:
                for aa in range(0, i):
                    T[row, fidx[("x", aa, j)]] += 1
            elif i < 0:
                for aa in range(i, 0):
                    T[row, fidx[("x", aa, j)]] -= 1
            if j > 0:
                for b2 in range(0, j):
                    T[row, fidx[("y", 0, b2)]] += 1
            elif j < 0:
                for b2 in range(j, 0):
                    T[row, fidx[("y", 0, b2)]] -= 1
    return T, faces


def local_form(k, hx, hy, Lam, quad=None, mut=None):
    """逐胞局部面二次型 Q = T^T B T。返回 (Q, faces, B, T)。"""
    B, Xinv, Yinv = cell_form(k, hx, hy, Lam, quad=quad, mut=mut)
    T, faces = local_T(k)
    Q = sym.simplify(T.T * B * T)
    return Q, faces, B, T


# ==========================================================================
# 全局窗/槽装配（周期 / Dirichlet，数据三分离；角槽=数据-数据槽也入 W）
# ==========================================================================
class Grid:
    """Cartesian 张量网格。cells (i,j), i<Nx, j<Ny。周期或 Dirichlet。"""

    def __init__(self, Nx, Ny, hx=sym.Integer(1), hy=sym.Integer(1), periodic=True):
        self.Nx, self.Ny, self.hx, self.hy, self.per = Nx, Ny, hx, hy, periodic
        self.cell_id = {}
        self.cells = []
        for j in range(Ny):
            for i in range(Nx):
                self.cell_id[(i, j)] = len(self.cells)
                self.cells.append((i, j))
        self.nc = Nx * Ny

    def inside(self, i, j):
        return 0 <= i < self.Nx and 0 <= j < self.Ny


def build_slots(grid, k):
    """枚举所有窗口树面 → 规范槽键。槽 ('x',i,j)：胞 (i,j)-(i+1,j) 之间；('y',i,j)：(i,j)-(i,j+1)。
    胞越界 = ghost（数据）。返回 slots: dict key -> (left_cell, right_cell)（插入序）。"""
    slots = {}
    for (ci, cj) in grid.cells:
        for (kind, a, b) in local_faces(k):
            if kind == "x":
                left, right = (ci + a, cj + b), (ci + a + 1, cj + b)
                key = ("x", ci + a, cj + b)
            else:
                left, right = (ci + a, cj + b), (ci + a, cj + b + 1)
                key = ("y", ci + a, cj + b)
            if grid.per:
                def nz(c):
                    return (c[0] % grid.Nx, c[1] % grid.Ny)
                key = (key[0], key[1] % grid.Nx, key[2] % grid.Ny)
                left, right = nz(left), nz(right)
            if key in slots:
                assert slots[key] == (left, right), f"slot conflict {key}"
            else:
                slots[key] = (left, right)
    return slots


def assemble_win(grid, k, hx, hy, Lam, quad=None, mut=None):
    """窗装配：W（槽×槽，a_h = z̃^T W z̃），Gt（槽×胞：z̃ = Gt u + z̃_aff）。
    槽含内部面/边界面/角槽（数据-数据槽，Gt 行=0）。返回 (W, Gt, slots, Q, faces, B, T)。"""
    Q, faces, B, T = local_form(k, hx, hy, Lam, quad=quad, mut=mut)
    slots = build_slots(grid, k)
    keys = list(slots.keys())
    sidx = {key: n for n, key in enumerate(keys)}
    nf = len(keys)
    W = sym.zeros(nf, nf)
    Gt = sym.zeros(nf, grid.nc)
    O = offsets(k)
    for (ci, cj) in grid.cells:
        l2g = []
        for (kind, a, b) in faces:
            if kind == "x":
                key = ("x", ci + a, cj + b)
            else:
                key = ("y", ci + a, cj + b)
            if grid.per:
                key = (key[0], key[1] % grid.Nx, key[2] % grid.Ny)
            l2g.append(sidx[key])
        for p in range(len(faces)):
            for q in range(len(faces)):
                W[l2g[p], l2g[q]] += Q[p, q]
    for n_, key in enumerate(keys):
        left, right = slots[key]
        if grid.inside(*right):
            Gt[n_, grid.cell_id[right]] += 1
        if grid.inside(*left):
            Gt[n_, grid.cell_id[left]] -= 1
    W = sym.simplify(W)
    return W, Gt, slots, Q, faces, B, T


def window_cells(grid, k, ci, cj):
    """窗口 (ci,cj) 的 (k+1)^2 胞键（含 ghost），行序 = offsets×offsets 展平。"""
    O = offsets(k)
    return [(ci + di, cj + dj) for di in O for dj in O]


# ==========================================================================
# 数据（多项式胞平均 / 面平均 / 精确面通量 / 精确荷载）
# ==========================================================================
def cell_avg_monomial(a, b, i, j, hx, hy):
    """x^a y^b 在胞 (i,j)（中心 (i*hx, j*hy)）的胞平均，精确有理（i,j 可负）"""
    return sym.expand(avg_monomial_cell(a, sym.Integer(i) * hx, hx)
                      * avg_monomial_cell(b, sym.Integer(j) * hy, hy))


def poly_cell_avgs(grid, mono, hx, hy):
    """mono: dict {(a,b): coeff}；全网格（含 ghost 坐标）胞平均字典"""
    out = {}
    def one(m, c, h):
        return avg_monomial_cell(m, sym.Integer(c) * h, h)
    # 只在需要时算；调用方通过 ghost_val 取
    return out


def ghost_cell_avg(mono, i, j, hx, hy):
    """ghost 胞平均 = g 在 ghost 胞上的胞平均（D1 修复：不用面平均）"""
    s = sym.Integer(0)
    for (a, b), c in mono.items():
        s += c * cell_avg_monomial(a, b, i, j, hx, hy)
    return sym.expand(s)


def face_avg_g(mono, kind, i, j, h):
    """边界面 ĝ = (1/|σ|)∫_σ p ds（D1：仅面槽用面平均）。
    kind='x'：竖直面 x=(i+1/2)h，y∈(j±1/2)h；kind='y'：水平面 y=(j+1/2)h。"""
    if kind == "x":
        xf = sym.Rational(2 * i + 1, 2) * h
        s = sym.Integer(0)
        for (aa, bb), cc in mono.items():
            s += cc * xf ** aa * avg_monomial_cell(bb, j * h, h)
        return sym.simplify(s)
    yf = sym.Rational(2 * j + 1, 2) * h
    s = sym.Integer(0)
    for (aa, bb), cc in mono.items():
        s += cc * yf ** bb * avg_monomial_cell(aa, i * h, h)
    return sym.simplify(s)


def poly_grad(mono, x, y):
    px = sym.Integer(0)
    py = sym.Integer(0)
    for (a, b), c in mono.items():
        if a >= 1:
            px += c * a * x ** (a - 1) * y ** b
        if b >= 1:
            py += c * b * x ** a * y ** (b - 1)
    return sym.expand(px), sym.expand(py)


def exact_face_flux(mono, Lam, kind, i, j, h):
    """精确面通量（槽方向 +x/+y）：F̂ 精确 = −∫_σ (Λ∇p)·n̂ ds，n̂ = +x̂（kind='x'）/ +ŷ。
    kind='x'：x=(i+1/2)h 面，y∈(j±1/2)h。"""
    a, b, c = Lam
    x, y = sym.symbols('x y')
    px, py = poly_grad(mono, x, y)
    if kind == "x":
        xf = sym.Rational(2 * i + 1, 2) * h
        integrand = (a * px + b * py).subs(x, xf)
        return -sym.expand(sum(cf * avg_monomial_cell(e[0], j * h, h) * h
                              for e, cf in sym.Poly(integrand, y).terms()))
    yf = sym.Rational(2 * j + 1, 2) * h
    integrand = (b * px + c * py).subs(y, yf)
    return -sym.expand(sum(cf * avg_monomial_cell(e[0], i * h, h) * h
                           for e, cf in sym.Poly(integrand, x).terms()))


def exact_cell_load(mono, Lam, i, j, hx, hy):
    """−∫_K div(Λ∇p)（K 中心 (i*hx, j*hy)，精确有理）"""
    a, b, c = Lam
    x, y = sym.symbols('x y')
    px, py = poly_grad(mono, x, y)
    divv = sym.expand(a * sym.diff(px, x) + 2 * b * sym.diff(px, y) + c * sym.diff(py, y))
    s = sym.Integer(0)
    for (mm, nn), cf in sym.Poly(divv, x, y).terms():
        s += cf * avg_monomial_cell(mm, i * hx, hx) * hx * avg_monomial_cell(nn, j * hy, hy) * hy
    return -sym.expand(s)


def exact_energy_bilinear(mp, mq, Lam, hx, hy, ci=0, cj=0):
    """∫_K ∇p^T Λ ∇q（K 中心 (ci*hx, cj*hy)）"""
    a, b, c = Lam
    x, y = sym.symbols('x y')
    px, py = poly_grad(mp, x, y)
    qx, qy = poly_grad(mq, x, y)
    integrand = sym.expand(a * px * qx + b * (px * qy + py * qx) + c * py * qy)
    s = sym.Integer(0)
    for (m, n), cf in sym.Poly(integrand, x, y).terms():
        s += cf * avg_monomial_cell(m, ci * hx, hx) * hx * avg_monomial_cell(n, cj * hy, hy) * hy
    return sym.simplify(s)


def win_avgs(mono, k, hx, hy, ci=0, cj=0):
    """窗口胞平均（窗中心 (ci,cj)），行序 = offsets×offsets 展平（精确有理）"""
    O = offsets(k)
    w = sym.zeros((k + 1) * (k + 1), 1)
    for ii, di in enumerate(O):
        for jj, dj in enumerate(O):
            s = sym.Integer(0)
            for (a, b), c in mono.items():
                s += c * avg_monomial_cell(a, (ci + di) * hx, hx) * avg_monomial_cell(b, (cj + dj) * hy, hy)
            w[ii * (k + 1) + jj, 0] = sym.expand(s)
    return w


# ==========================================================================
# float 镜像（谱 / 收敛 / 扫描）
# ==========================================================================
def f_inv_avg_map(k, h):
    O = offsets(k)
    M = np.zeros((k + 1, k + 1))
    for i, di in enumerate(O):
        for m in range(k + 1):
            c = di * h
            M[i, m] = ((c + h / 2) ** (m + 1) - (c - h / 2) ** (m + 1)) / (h * (m + 1))
    return np.linalg.inv(M)


def f_int_mom(m, h):
    if m < 0 or m % 2 == 1:
        return 0.0
    return h ** (m + 1) / (2 ** m * (m + 1))


def f_gauss_moment(p, h, n):
    nodes, wts = np.polynomial.legendre.leggauss(n)
    return sum(w * (xi * h / 2) ** p for xi, w in zip(nodes, wts)) * h / 2


def f_cell_form(k, hx, hy, Lam, quad=None, mut=None):
    a, b, c = Lam
    n = k + 1
    Xinv = f_inv_avg_map(k, hx)
    Yinv = f_inv_avg_map(k, hy)
    if mut == "M3":
        Xinv = Xinv.copy()
        Xinv[0, :] = 0.0
        Xinv[0, 1] = 1.0
    def Ix(p):
        if quad == "mid":
            return hx if p == 0 else 0.0
        if isinstance(quad, tuple) and quad[0] == "gauss":
            return f_gauss_moment(p, hx, quad[1])
        return f_int_mom(p, hx)
    def Iy(p):
        if quad == "mid":
            return hy if p == 0 else 0.0
        if isinstance(quad, tuple) and quad[0] == "gauss":
            return f_gauss_moment(p, hy, quad[1])
        return f_int_mom(p, hy)
    B = np.zeros((n * n, n * n))
    for m in range(n):
        for n1 in range(n):
            for m2 in range(n):
                for n2 in range(n):
                    cf = 0.0
                    if m >= 1 and m2 >= 1:
                        cf += a * m * m2 * Ix(m + m2 - 2) * Iy(n1 + n2)
                    if m >= 1 and n2 >= 1:
                        cf += b * m * n2 * Ix(m + m2 - 1) * Iy(n1 + n2 - 1)
                    if m2 >= 1 and n1 >= 1:
                        cf += b * m2 * n1 * Ix(m + m2 - 1) * Iy(n1 + n2 - 1)
                    if n1 >= 1 and n2 >= 1:
                        cf += c * n1 * n2 * Ix(m + m2) * Iy(n1 + n2 - 2)
                    if cf == 0:
                        continue
                    for i1 in range(n):
                        for j1 in range(n):
                            w1 = Xinv[m, i1] * Yinv[n1, j1]
                            if w1 == 0:
                                continue
                            for i2 in range(n):
                                for j2 in range(n):
                                    B[i1 * n + j1, i2 * n + j2] += cf * w1 * Xinv[m2, i2] * Yinv[n2, j2]
    if mut == "M6":
        for r1 in range(n * n):
            for r2 in range(n * n):
                if (r1 % n) != (r2 % n):
                    B[r1, r2] = 0.0
    return B, Xinv, Yinv


def f_local_form(k, hx, hy, Lam, quad=None, mut=None):
    B, Xinv, Yinv = f_cell_form(k, hx, hy, Lam, quad=quad, mut=mut)
    T, faces = local_T(k)
    Tf = np.array(T).astype(float)
    Q = Tf.T @ B @ Tf
    return Q, faces, B, Tf


def f_assemble_win(grid, k, hx, hy, Lam, quad=None, mut=None):
    """float 版窗装配。返回 (W dict-based dense, Gt, slots, keys, B)。"""
    Q, faces, B, Tf = f_local_form(k, hx, hy, Lam, quad=quad, mut=mut)
    slots = build_slots(grid, k)
    keys = list(slots.keys())
    sidx = {key: n for n, key in enumerate(keys)}
    nf = len(keys)
    W = np.zeros((nf, nf))
    Gt = np.zeros((nf, grid.nc))
    for (ci, cj) in grid.cells:
        l2g = []
        for (kind, a, b) in faces:
            key = ("x", ci + a, cj + b) if kind == "x" else ("y", ci + a, cj + b)
            if grid.per:
                key = (key[0], key[1] % grid.Nx, key[2] % grid.Ny)
            l2g.append(sidx[key])
        for p in range(len(faces)):
            for q in range(len(faces)):
                W[l2g[p], l2g[q]] += Q[p, q]
    for n_, key in enumerate(keys):
        left, right = slots[key]
        if grid.inside(*right):
            Gt[n_, grid.cell_id[right]] += 1.0
        if grid.inside(*left):
            Gt[n_, grid.cell_id[left]] -= 1.0
    return W, Gt, slots, keys, B


def f_window_matrix(grid, k):
    """窗值采集矩阵 Mwin（9·Nw × Nc 稠密）：w = Mwin u + waff（ghost 由数据补）。
    返回 (Mwin, win_cells_list)。win_cells_list[w][pos] = 胞键（含 ghost）。"""
    Nw = grid.nc
    n = (k + 1) * (k + 1)
    Mwin = np.zeros((n * Nw, grid.nc))
    wcells = []
    for w, (ci, cj) in enumerate(grid.cells):
        cells = window_cells(grid, k, ci, cj)
        wcells.append(cells)
        for pos, (gi, gj) in enumerate(cells):
            if grid.inside(gi, gj):
                Mwin[w * n + pos, grid.cell_id[(gi, gj)]] = 1.0
    return Mwin, wcells
