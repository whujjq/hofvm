#!/usr/bin/env python3
# -*- coding: utf-8 -*-
"""
hke-1 核心：环三角形矩匹配重构（VEM 路线，spec probe/energy/hke-1/spec.md）。
契约：z=G_h u（面变量 δ_σ=u_tail−u_head，全局边定向 ⇒ 两胞单值）；
      φ=∂E/∂z；r=∇_uE=G_h^T φ；P1=r=D_h^T F̂（面局部单值、两端反号、边界面单侧）。
数据 d_K=(δ∈R^{n_e} | a_σ^(m) | b̃_j)；重构 p_K=R_K(d_K)∈P_k 由矩条件（spec §3）：
    ∫_σ ∂_t p ds = −δ_σ                     (m=0，沿全局边定向)
    ∫_σ ∂_t p q_m ds = a_σ^(m), m=1..k−1    (q_m=P_m(2t−1) 缩放 Legendre)
    ∫_K p φ_j − ν̄(p)∫φ_j = b̃_j              (φ_j=泡基；ν̄(p)=顶点均值；bubble='abs' 为变异)
    + 规范 p(c_K)=0（重心取零，钉常数）
冗余数据取最小范数左逆（系数欧氏范数）。
mode='vertex'：顶点行 p(x_ν)=u_ν（spec (ix) 方形系统；平移不变性检验用）。
变异入口：delta_flip 在装配层（见 probe.py Patch）；bubble='abs'、drop_bubble、
drop_top_moment 在重构层。
"""
import numpy as np
import sympy as sp

xs, ys = sp.symbols('x y')

def monomials(k):
    return [(i, j) for i in range(k + 1) for j in range(k + 1 - i)]

def mono_expr(m):
    return xs**m[0] * ys**m[1]

def ring_tris(verts):
    n = len(verts)
    cx = sum(v[0] for v in verts) / n
    cy = sum(v[1] for v in verts) / n
    return [((cx, cy), verts[i], verts[(i + 1) % n]) for i in range(n)]

def _sq(v):
    if isinstance(v, sp.Rational):
        return v
    return sp.Rational(str(v))

# ------------------------------------------------------------ exact polynomial integration
def tri_int_mono(A, B, C, i, j):
    t, s = sp.symbols('t s')
    A = tuple(_sq(a) for a in A); B = tuple(_sq(b) for b in B); C = tuple(_sq(c) for c in C)
    jac = abs((B[0]-A[0])*(C[1]-A[1]) - (B[1]-A[1])*(C[0]-A[0]))
    X = A[0] + t*(B[0]-A[0]) + s*(C[0]-A[0])
    Y = A[1] + t*(B[1]-A[1]) + s*(C[1]-A[1])
    expr = sp.expand(X**i * Y**j)
    return sp.expand(jac * sp.integrate(sp.integrate(expr, (s, 0, 1 - t)), (t, 0, 1)))

def poly_int_K(verts, expr):
    verts = [tuple(_sq(c) for c in v) for v in verts]
    expr = sp.expand(expr)
    if expr == 0:
        return sp.Integer(0)
    total = sp.Integer(0)
    p = sp.Poly(expr, xs, ys)
    for (i, j), coef in zip(p.monoms(), p.coeffs()):
        for (A, B, C) in ring_tris(verts):
            total += coef * tri_int_mono(A, B, C, i, j)
    return sp.expand(total)

def edge_line(x0, x1):
    x0 = tuple(_sq(c) for c in x0); x1 = tuple(_sq(c) for c in x1)
    dx = x1[0] - x0[0]; dy = x1[1] - x0[1]
    return sp.expand(-dy * (xs - x0[0]) + dx * (ys - x0[1]))

def bubble_basis(verts, k):
    n = len(verts)
    if k < n:
        return []
    verts = [tuple(_sq(c) for c in v) for v in verts]
    prod = sp.Integer(1)
    for i in range(n):
        prod = sp.expand(prod * edge_line(verts[i], verts[(i + 1) % n]))
    out = []
    for a in range(k - n + 1):
        for b in range(k - n + 1 - a):
            out.append(sp.expand(prod * xs**a * ys**b))
    return out

# ------------------------------------------------------------ exact cell (sympy, ℚ)
class CellExact:
    """
    d = (δ∈R^{n} | a∈R^{n·nm} | b̃∈R^{nb})；E=½ d^T M d。
    edges：全局定向边列表 [(i0,i1)]（索引到 verts；缺省=环序）。
    rhs 约定：m0 行 rhs = −δ_e（T 对角 −1）；vertex 模式 rhs = u_v（T=+1）。
    """
    def __init__(self, verts, k, edges=None, mode='delta', bubble='rel',
                 drop_bubble=False, drop_top_moment=False, lam=(1, 1)):
        self.verts = [tuple(_sq(c) for c in v) for v in verts]
        self.k = k
        self.n = len(self.verts)
        self.edges = edges or [(e, (e + 1) % self.n) for e in range(self.n)]
        self.mode = mode
        self.bubble = bubble
        self.drop_bubble = drop_bubble
        self.nm = (k - 1) - (1 if drop_top_moment else 0)
        self.lam = tuple(sp.expand(l) for l in lam)
        self.mono = monomials(k)
        self.N = len(self.mono)
        self.nb = 0 if drop_bubble else len(bubble_basis(self.verts, k))
        self._build()

    @property
    def ndata(self):
        return self.n + self.n * max(self.nm, 0) + self.nb

    def _build(self):
        verts, mono = self.verts, self.mono
        rows, slots, tdiag = [], [], []
        cx = sum(v[0] for v in verts) / self.n
        cy = sum(v[1] for v in verts) / self.n
        if self.mode == 'delta':
            for e, (i0, i1) in enumerate(self.edges):
                rows.append(self._edge_moment_row(verts[i0], verts[i1], 0))
                slots.append(('d', e))
                tdiag.append(-1)                 # rhs = −δ_e
        else:
            for v in range(self.n):
                rows.append([self._mono_at(m, verts[v]) for m in mono])
                slots.append(('u', v))
                tdiag.append(1)
        for e, (i0, i1) in enumerate(self.edges):
            for m in range(1, self.nm + 1):
                rows.append(self._edge_moment_row(verts[i0], verts[i1], m))
                slots.append(('a', e, m))
                tdiag.append(1)
        if not self.drop_bubble:
            phis = bubble_basis(verts, self.k)
            if self.bubble == 'rel':
                nu_bar = [sp.expand(sum(self._mono_at(m, verts[v]) for v in range(self.n)) / self.n)
                          for m in mono]
            for j, phi in enumerate(phis):
                row = []
                for idx, m in enumerate(mono):
                    val = poly_int_K(verts, sp.expand(phi * mono_expr(m)))
                    if self.bubble == 'rel':
                        val = sp.expand(val - nu_bar[idx] * poly_int_K(verts, phi))
                    row.append(val)
                rows.append(row)
                slots.append(('b', j))
                tdiag.append(1)
        gauge = [self._mono_at(m, (cx, cy)) for m in mono]
        self.slots = slots
        self.tdiag = tdiag
        use_gauge = (self.mode == 'delta')   # vertex 模式顶点行自带层级，加规范会破坏平移不变性
        D = sp.Matrix(rows + ([gauge] if use_gauge else []))
        self.D = D
        self.R = self._left_inverse(D)[:, :len(slots)]   # rhs(slot) → coeffs
        self.G = self._grad_gram()
        RT = self.R * sp.diag(*tdiag)                    # data → coeffs
        self.RT = RT
        self.M = sp.simplify(RT.T * self.G * RT)

    def _mono_at(self, m, pt):
        return _sq(pt[0])**m[0] * _sq(pt[1])**m[1]

    def _edge_moment_row(self, x0, x1, m):
        t = sp.Symbol('t')
        x0 = tuple(_sq(c) for c in x0); x1 = tuple(_sq(c) for c in x1)
        dx = x1[0] - x0[0]; dy = x1[1] - x0[1]
        row = []
        for (a, b) in self.mono:
            dpx = a * xs**(a - 1) * ys**b if a > 0 else sp.Integer(0)
            dpy = b * xs**a * ys**(b - 1) if b > 0 else sp.Integer(0)
            integ = sp.expand(dpx * dx + dpy * dy).subs({xs: x0[0] + t * dx, ys: x0[1] + t * dy})
            val = sp.integrate(sp.expand(integ) * sp.legendre(m, 2 * t - 1), (t, 0, 1))
            row.append(sp.expand(val))
        return row

    def _grad_gram(self):
        N = self.N
        G = sp.zeros(N, N)
        grads = []
        for (a, b) in self.mono:
            dpx = sp.expand(a * xs**(a - 1) * ys**b) if a > 0 else sp.Integer(0)
            dpy = sp.expand(b * xs**a * ys**(b - 1)) if b > 0 else sp.Integer(0)
            grads.append((dpx, dpy))
        for i in range(N):
            for j in range(i, N):
                expr = sp.expand(self.lam[0] * grads[i][0] * grads[j][0]
                                 + self.lam[1] * grads[i][1] * grads[j][1])
                val = poly_int_K(self.verts, expr) if expr != 0 else sp.Integer(0)
                G[i, j] = val
                G[j, i] = val
        return G

    @staticmethod
    def _left_inverse(D):
        rows, cols = D.shape
        if rows == cols:
            return D.inv()
        return (D.T * D).inv() * D.T

    def coeffs(self, dvals):
        return self.RT * sp.Matrix(dvals)

    def energy(self, dvals):
        d = sp.Matrix(dvals)
        return sp.expand((d.T * self.M * d)[0] / 2)

    def grad_poly(self, dvals):
        c = self.coeffs(dvals)
        p = sum(c[i] * mono_expr(m) for i, m in enumerate(self.mono))
        return sp.expand(sp.diff(p, xs)), sp.expand(sp.diff(p, ys))

# ------------------------------------------------------------ numeric cell (numpy)
class CellNumeric:
    """float 版；δ/边矩用 GL 求积（精确 ≥2k+2），环三角形 collapsed Gauss（精确 ≥2k+3）。"""
    def __init__(self, verts, k, edges=None, bubble='rel', drop_bubble=False,
                 drop_top_moment=False, lam=None, quad_deg=None):
        self.verts = np.asarray(verts, dtype=float)
        self.k = k
        self.n = len(self.verts)
        self.edges = edges or [(e, (e + 1) % self.n) for e in range(self.n)]
        self.bubble = bubble
        self.drop_bubble = drop_bubble
        self.nm = (k - 1) - (1 if drop_top_moment else 0)
        self.lam = lam
        self.mono = monomials(k)
        self.N = len(self.mono)
        self.nb = 0 if drop_bubble else len(bubble_basis(verts, k))
        self.quad_deg = quad_deg or (2 * (k - 1) + 2)
        self._build()

    @property
    def ndata(self):
        return self.n + self.n * max(self.nm, 0) + self.nb

    def _mono_at(self, m, px, py):
        return float(px)**m[0] * float(py)**m[1]

    def _edge_moment_row(self, x0, x1, m, npts=None):
        npts = npts or (self.k + 3)
        t, w = np.polynomial.legendre.leggauss(npts)
        t = 0.5 * (t + 1.0); w = 0.5 * w
        dx = x1[0] - x0[0]; dy = x1[1] - x0[1]
        px = x0[0] + t * dx; py = x0[1] + t * dy
        Pm = np.polynomial.legendre.legval(2 * t - 1, [0]*m + [1])
        row = np.zeros(self.N)
        for idx, (a, b) in enumerate(self.mono):
            dpx = a * px**(a - 1) * py**b if a > 0 else 0.0
            dpy = b * px**a * py**(b - 1) if b > 0 else 0.0
            row[idx] = np.sum(w * (dpx * dx + dpy * dy) * Pm)
        return row

    def _tri_rule(self, A, B, C, min_deg):
        npts = max(3, (min_deg + 3) // 2)
        t, wt = np.polynomial.legendre.leggauss(npts)
        t = 0.5 * (t + 1.0); wt = 0.5 * wt
        pts, wts = [], []
        jac = abs((B[0]-A[0])*(C[1]-A[1]) - (B[1]-A[1])*(C[0]-A[0]))
        for i in range(npts):
            for j in range(npts):
                u = t[i]; v = t[j] * (1 - t[i])
                x = A[0] + u*(B[0]-A[0]) + v*(C[0]-A[0])
                y = A[1] + u*(B[1]-A[1]) + v*(C[1]-A[1])
                pts.append((x, y))
                wts.append(wt[i] * wt[j] * (1 - t[i]) * jac)
        return pts, np.array(wts)

    def _build(self):
        verts, mono, N = self.verts, self.mono, self.N
        rows, slots, tdiag = [], [], []
        cx, cy = verts[:, 0].mean(), verts[:, 1].mean()
        for e, (i0, i1) in enumerate(self.edges):
            rows.append(self._edge_moment_row(verts[i0], verts[i1], 0))
            slots.append(('d', e)); tdiag.append(-1.0)
        for e, (i0, i1) in enumerate(self.edges):
            for m in range(1, self.nm + 1):
                rows.append(self._edge_moment_row(verts[i0], verts[i1], m))
                slots.append(('a', e, m)); tdiag.append(1.0)
        if not self.drop_bubble:
            phis = bubble_basis(verts, self.k)
            deg = self.k + (self.k - self.n) + 2
            qp, qwl = [], []
            for (A, B, C) in ring_tris(verts):
                p_, w_ = self._tri_rule(tuple(map(float, A)), tuple(map(float, B)),
                                        tuple(map(float, C)), deg)
                qp += p_; qwl.append(w_)
            qw = np.concatenate(qwl)
            phi_vals = np.zeros((len(phis), len(qp)))
            for j, phi in enumerate(phis):
                pe = sp.Poly(phi, xs, ys)
                for q, (qx, qy) in enumerate(qp):
                    s = 0.0
                    for (i1, i2), coef in zip(pe.monoms(), pe.coeffs()):
                        s += float(coef) * qx**i1 * qy**i2
                    phi_vals[j, q] = s
            if self.bubble == 'rel':
                nu_bar = np.array([sum(self._mono_at(m, verts[v]) for v in range(self.n)) / self.n
                                   for m in mono])
            for j in range(len(phis)):
                row = np.zeros(N)
                for idx, m in enumerate(mono):
                    vals = np.array([self._mono_at(m, qx, qy) for qx, qy in qp])
                    val = np.sum(qw * phi_vals[j] * vals)
                    if self.bubble == 'rel':
                        val -= nu_bar[idx] * np.sum(qw * phi_vals[j])
                    row[idx] = val
                rows.append(row)
                slots.append(('b', j)); tdiag.append(1.0)
        gauge = np.array([[self._mono_at(m, cx, cy) for m in mono]])
        D = np.vstack(rows + [gauge])
        self.slots = slots
        self.tdiag = tdiag
        self.R = self._left_inverse(D)[:, :len(slots)]
        self.G = self._grad_gram()
        RT = self.R * np.diag(tdiag)
        self.RT = RT
        self.M = RT.T @ self.G @ RT
        self.M = 0.5 * (self.M + self.M.T)

    def _grad_gram(self):
        verts, mono, N = self.verts, self.mono, self.N
        qp, qwl = [], []
        deg = 2 * (self.k - 1) + 4
        for (A, B, C) in ring_tris(verts):
            p_, w_ = self._tri_rule(tuple(map(float, A)), tuple(map(float, B)),
                                    tuple(map(float, C)), deg)
            qp += p_; qwl.append(w_)
        qw = np.concatenate(qwl)
        gx = np.zeros((N, len(qp))); gy = np.zeros((N, len(qp)))
        for idx, (a, b) in enumerate(mono):
            for q, (qx, qy) in enumerate(qp):
                gx[idx, q] = a * qx**(a - 1) * qy**b if a > 0 else 0.0
                gy[idx, q] = b * qx**a * qy**(b - 1) if b > 0 else 0.0
        if self.lam is None:
            lxx = np.ones(len(qp)); lyy = np.ones(len(qp))
        else:
            lv = [self.lam(qx, qy) for qx, qy in qp]
            lxx = np.array([v[0] for v in lv]); lyy = np.array([v[1] for v in lv])
        G = (gx * (qw * lxx)) @ gx.T + (gy * (qw * lyy)) @ gy.T
        return 0.5 * (G + G.T)

    @staticmethod
    def _left_inverse(D):
        rows, cols = D.shape
        if rows == cols:
            return np.linalg.solve(D, np.eye(cols))
        return np.linalg.solve(D.T @ D, D.T)

    def coeffs(self, dvals):
        return self.RT @ np.asarray(dvals, dtype=float)

# ------------------------------------------------------------ patch assembly (exact)
class Patch:
    """
    多胞 patch（精确 ℚ）。全局 DOF x=(u_ν | a_σ^(m) | b̃_K^j)。
    全局边定向：端点全局顶点 index 小者为 tail ⇒ δ_σ=u_tail−u_head（两胞单值）。
    delta_flip={(cell,local_edge)}：该胞该边数据槽填 −δ（单值性变异）。
    """
    def __init__(self, cells_verts, k, bubble='rel', drop_bubble=False,
                 drop_top_moment=False, lam=(1, 1), delta_flip=(), mode='delta'):
        self.k = k
        self.cells = [[tuple(_sq(c) for c in v) for v in cv] for cv in cells_verts]
        self.vkey = {}
        self.verts = []
        for ci, cv in enumerate(self.cells):
            for v in cv:
                key = (v[0], v[1])
                if key not in self.vkey:
                    self.vkey[key] = len(self.verts)
                    self.verts.append(key)
        self.ekey = {}
        self.edges = []           # (tail_gid, head_gid)
        self.cell_edges = []      # per cell: list of (edge_gid, sgn_local)
        for ci, cv in enumerate(self.cells):
            n = len(cv)
            elist = []
            for e in range(n):
                ga = self.vkey[(cv[e][0], cv[e][1])]
                gb = self.vkey[(cv[(e + 1) % n][0], cv[(e + 1) % n][1])]
                key = (min(ga, gb), max(ga, gb))
                if key not in self.ekey:
                    self.ekey[key] = len(self.edges)
                    self.edges.append(key)
                elist.append(self.ekey[key])
            self.cell_edges.append(elist)
        self.delta_flip = set(delta_flip)
        self.mode = mode
        self.cell_objs = []
        self.nm = (k - 1) - (1 if drop_top_moment else 0)
        for ci, cv in enumerate(self.cells):
            n = len(cv)
            # 全局定向边列表（局部顶点 index 对）
            el = []
            for e in range(n):
                ga = self.vkey[(cv[e][0], cv[e][1])]
                gb = self.vkey[(cv[(e + 1) % n][0], cv[(e + 1) % n][1])]
                if ga < gb:
                    el.append((e, (e + 1) % n))       # 局部环向与全局同向
                else:
                    el.append(((e + 1) % n, e))       # 反向
            self.cell_objs.append(CellExact(cv, k, edges=el, mode=mode, bubble=bubble,
                                            drop_bubble=drop_bubble,
                                            drop_top_moment=drop_top_moment, lam=lam))
        self.ndof = self._ndof()
        self._build_S()

    def _ndof(self):
        nb = self.cell_objs[0].nb
        return len(self.verts) + len(self.edges) * max(self.nm, 0) + nb * len(self.cells)

    def dofs_of(self):
        """(u_off, a_off, b_off)"""
        return 0, len(self.verts), len(self.verts) + len(self.edges) * max(self.nm, 0)

    def _build_S(self):
        """S_K：全局 x → 局部 d_K（含 δ 符号与 delta_flip 变异）。返回 [ (K, S_K 稀疏三元组) ]"""
        self.S = []
        u_off, a_off, b_off = self.dofs_of()
        for ci, cv in enumerate(self.cells):
            n = len(cv)
            rows, cols, vals = [], [], []
            r = 0
            for e in range(n):
                ga = self.vkey[(cv[e][0], cv[e][1])]
                gb = self.vkey[(cv[(e + 1) % n][0], cv[(e + 1) % n][1])]
                if self.mode == 'vertex':
                    # 槽 ('u', e) = 局部顶点 e 的值 = 全局共享顶点值
                    rows.append(r); cols.append(u_off + ga); vals.append(1)
                else:
                    # 槽 ('d', e) = δ_σ = u_tail − u_head（全局定向，两胞单值）
                    tail, head = (ga, gb) if ga < gb else (gb, ga)
                    sgn = -1 if (ci, e) in self.delta_flip else 1
                    rows += [r, r]; cols += [u_off + tail, u_off + head]; vals += [sgn, -sgn]
                r += 1
            for e in range(n):
                g = self.cell_edges[ci][e]
                for m in range(1, self.nm + 1):
                    rows.append(r); cols.append(a_off + (g * self.nm + (m - 1))); vals.append(1)
                    r += 1
            nb = self.cell_objs[ci].nb
            for j in range(nb):
                rows.append(r); cols.append(b_off + ci * nb + j); vals.append(1)
                r += 1
            nd = self.cell_objs[ci].ndata
            S = sp.zeros(nd, self.ndof)
            for rr, cc, vv in zip(rows, cols, vals):
                S[rr, cc] = vv
            self.S.append(S)

    def assemble(self):
        A = sp.zeros(self.ndof, self.ndof)
        for ci in range(len(self.cells)):
            M = self.cell_objs[ci].M
            S = self.S[ci]
            A += S.T * M * S
        return sp.simplify(A)

    def local_d(self, ci, xvec):
        return self.S[ci] * sp.Matrix(xvec)
