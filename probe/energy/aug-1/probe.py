#!/usr/bin/env python3
# -*- coding: utf-8 -*-
"""
probe.py — 候选 aug-1（SIPG 型增广能量 + 静态凝聚）NUM 验证，漏斗 G1→G4。

数学契约（全程一致）：z=G_h u（有向面变量）；φ=∂E/∂z；r=∇_u E。
P1 义务 = 显式构造 F̂ 并证 r=D_h^T F̂（面局部单值、两端反号、边界面单侧项）。
均匀稳定 = 对参考离散 H1/Gram 的广义特征值下界（禁裸欧氏 λ_min）。

G1（sympy 精确有理）：
  - r_en(ū,g) = D_h^T F̂ 的恒等式，在【声明 F̂_box】（spec fluxRule 盒式）与
    【构造 F̂_true】（逐面 ∂e_σ/∂ū_K 的显式闭式）两路上分别验；
  - 两端反号（∂e_σ/∂ū_K = −∂e_σ/∂ū_{K'}）、边界面单侧项；
  - falsifiable #2 仿射 patch：F̂ 对 −|σ|n̂Λ∇u。
G2：最小 patch 精确秩/核维数（ker S = 常数？A_gg ≻ 0？Dirichlet SPD？）；
     细化谱：λ_min(S,H_ref) 广义特征值（零均值/Dirichlet），h 一致下界；另记裸 λ_min 供对照（不作判据）。
G3：复现（完整单项式基 1,x,y）/双线性能量精确/通量精确/残差精确/荷载·边界闭合/求积扰动变异；
     制造解最后跑（预测阶见 PREDICTED_ORDERS.md）。
G4：变异 M1/M2/M3/求积扰动/η 扰动，每条断言先见红。

用法：python3 probe.py [all|g1|g2|g3|mms|g4]
输出：findings.csv + results.csv + stdout 日志。只写 probe/energy/aug-1/ 本地文件。
"""
import sys, os, csv, math, json
import sympy as sp

HERE = os.path.dirname(os.path.abspath(__file__))
X, Y = sp.symbols('x y')

CHECKS = []
RESULTS = []   # (norm, n, value) for MMS

def check(phase, name, metric, value, threshold, result):
    CHECKS.append(dict(phase=phase, name=name, metric=metric,
                       value=str(value), threshold=str(threshold), result=result))
    print("[%s] %s:%s | %s = %s | %s" % (result.upper(), phase, name, metric, value, threshold))

def note(msg):
    print("[note] " + msg)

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
    return sp.simplify(A2 / 2), (sp.simplify(cx / (3 * A2)), sp.simplify(cy / (3 * A2)))

def line_int(expr, a, b):
    """∫_σ expr ds over segment a→b, exact."""
    t = sp.Symbol('t', real=True)
    L = sp.sqrt((b[0] - a[0])**2 + (b[1] - a[1])**2)
    e = sp.expand(expr.subs({X: a[0] + t * (b[0] - a[0]), Y: a[1] + t * (b[1] - a[1])}))
    return sp.expand(L * sp.integrate(e, (t, 0, 1)))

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
    def __init__(self, polys, Lam=None, name=""):
        self.name = name
        self.polys = [[(sp.Rational(x), sp.Rational(y)) for x, y in P] for P in polys]
        self.nc = len(self.polys)
        self.A, self.cent = [], []
        for P in self.polys:
            a, c = poly_area_centroid(P)
            self.A.append(a); self.cent.append(c)
        self.Lam = Lam or [sp.eye(2) for _ in self.polys]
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
                d = (b1[0] - a1[0], b1[1] - a1[1])
                L = sp.sqrt(d[0]**2 + d[1]**2)
                nhat = (sp.simplify(d[1] / L), sp.simplify(-d[0] / L))  # outward of c1 (CCW)
                hs = sp.sqrt((self.cent[c2][0] - self.cent[c1][0])**2 +
                             (self.cent[c2][1] - self.cent[c1][1])**2)
                self.ifaces.append(dict(c1=c1, c2=c2, a=a1, b=b1, nhat=nhat, L=L, h=hs))
            else:
                (c, a, b), = lst
                d = (b[0] - a[0], b[1] - a[1])
                L = sp.sqrt(d[0]**2 + d[1]**2)
                nhat = (sp.simplify(d[1] / L), sp.simplify(-d[0] / L))
                mid = ((a[0] + b[0]) / 2, (a[1] + b[1]) / 2)
                hb = sp.sqrt((mid[0] - self.cent[c][0])**2 + (mid[1] - self.cent[c][1])**2)
                self.bfaces.append(dict(c=c, a=a, b=b, nhat=nhat, L=L, h=hb))

def eta_of(mesh, L, h, cA, cB=None, eta_hat=sp.Integer(1)):
    """η_σ = η̂ · C_inv(K,σ)，C_inv = |σ|·h_σ / min(|K|,|K'|)（雾区 F-B 的一个具体实例，记账标注）。"""
    if cB is None:
        return sp.simplify(eta_hat * L * h / mesh.A[cA])
    return sp.simplify(eta_hat * L * h / min(mesh.A[cA], mesh.A[cB], key=lambda a: a))

# ---------------------------------------------------------------- energy builder

def build_energy(mesh, eta_hat=sp.Integer(1), penalty='jump', consistency=True,
                 data=None, quad_perturb=False):
    """
    返回 (E_en, ub, gx, gy)：E_en = 破碎梯度能 + 内面罚/一致性项 + 边界面（含数据 g=u_D）。
    不含体积荷载。quad_perturb: ∫_σ[v]ds 用错误规则（2 点权 3/4,1/4 代替精确）→ 仅用于变异。
    """
    nc = mesh.nc
    ub = sp.symbols('u0:%d' % nc)
    gx = sp.symbols('gx0:%d' % nc)
    gy = sp.symbols('gy0:%d' % nc)

    def vK(c):
        xc, yc = mesh.cent[c]
        return ub[c] + gx[c] * (X - xc) + gy[c] * (Y - yc)

    def gdot_n(c, nhat):
        Lm = mesh.Lam[c]
        wx = Lm[0, 0] * gx[c] + Lm[0, 1] * gy[c]
        wy = Lm[1, 0] * gx[c] + Lm[1, 1] * gy[c]
        return nhat[0] * wx + nhat[1] * wy

    E = sp.Integer(0)
    for c in range(nc):
        Lm = mesh.Lam[c]
        gvec = sp.Matrix([gx[c], gy[c]])
        E += sp.Rational(1, 2) * mesh.A[c] * (gvec.T * Lm * gvec)[0, 0]

    for f in mesh.ifaces:
        c1, c2 = f['c1'], f['c2']
        v1, v2 = vK(c1), vK(c2)
        jump = sp.expand(v1 - v2)
        avg = sp.expand((v1 + v2) / 2)
        eta = eta_of(mesh, f['L'], f['h'], c1, c2, eta_hat)
        pw = jump if penalty == 'jump' else avg
        if quad_perturb:
            # 坏求积：∫pw²ds → |σ|(3/4 pw(0)² + 1/4 pw(1)²)（对二次型不精确）
            a, b = f['a'], f['b']
            p0 = pw.subs({X: a[0], Y: a[1]}); p1 = pw.subs({X: b[0], Y: b[1]})
            int_pw2 = f['L'] * (sp.Rational(3, 4) * p0**2 + sp.Rational(1, 4) * p1**2)
        else:
            int_pw2 = line_int(pw**2, f['a'], f['b'])
        E += sp.Rational(1, 2) * (eta / f['h']) * int_pw2
        if consistency:
            flux = sp.expand((gdot_n(c1, f['nhat']) + gdot_n(c2, f['nhat'])) / 2)
            int_jump = line_int(jump, f['a'], f['b'])
            E += -flux * int_jump

    if data is not None:
        for bi, f in enumerate(mesh.bfaces):
            c = f['c']
            uD, gD = data[bi]  # u_D(x,y) 表达式；gD=(∂x u_D, ∂y u_D) 表达式
            v = vK(c)
            eta = eta_of(mesh, f['L'], f['h'], c, eta_hat=eta_hat)
            gv_n = gdot_n(c, f['nhat'])
            gD_n = sp.expand(f['nhat'][0] * gD[0] + f['nhat'][1] * gD[1])
            # e_b = −∫(∂v/∂n)v + (η/2h)∫v² + ∫(∂v/∂n)g − (η/h)∫g v   （对称 Nitsche 边界能）
            E += -gv_n * line_int(v, f['a'], f['b'])
            E += sp.Rational(1, 2) * (eta / f['h']) * line_int(v**2, f['a'], f['b'])
            E += gv_n * line_int(uD, f['a'], f['b'])
            E += -(eta / f['h']) * line_int(uD * v, f['a'], f['b'])
    return sp.expand(E), ub, gx, gy

def face_flux_true(mesh, ub, gx, gy, data=None, eta_hat=sp.Integer(1)):
    """F̂_true：逐面 ∂e_σ/∂ū_{c1} 的显式闭式（精确），边界面单侧。返回 dict。"""
    def vK(c):
        xc, yc = mesh.cent[c]
        return ub[c] + gx[c] * (X - xc) + gy[c] * (Y - yc)
    def gdot_n(c, nhat):
        Lm = mesh.Lam[c]
        wx = Lm[0, 0] * gx[c] + Lm[0, 1] * gy[c]
        wy = Lm[1, 0] * gx[c] + Lm[1, 1] * gy[c]
        return nhat[0] * wx + nhat[1] * wy
    out = {'int': [], 'bnd': []}
    for f in mesh.ifaces:
        c1, c2 = f['c1'], f['c2']
        jump = sp.expand(vK(c1) - vK(c2))
        eta = eta_of(mesh, f['L'], f['h'], c1, c2, eta_hat)
        flux = sp.expand((gdot_n(c1, f['nhat']) + gdot_n(c2, f['nhat'])) / 2)
        F = (eta / f['h']) * line_int(jump, f['a'], f['b']) - f['L'] * flux
        out['int'].append(sp.expand(F))
    if data is not None:
        for bi, f in enumerate(mesh.bfaces):
            c = f['c']
            uD, gD = data[bi]
            eta = eta_of(mesh, f['L'], f['h'], c, eta_hat=eta_hat)
            gv_n = gdot_n(c, f['nhat'])
            v = vK(c)
            F = (eta / f['h']) * line_int(v - uD, f['a'], f['b']) - f['L'] * gv_n
            out['bnd'].append(sp.expand(F))
    return out

def face_flux_box(mesh, ub, gx, gy, eta_hat=sp.Integer(1)):
    """F̂_box：spec fluxRule 盒式（声明式）：(η|σ|/h)[ū] − (|σ|/2)n̂·Λ(g_K+g_K')。"""
    out = []
    for f in mesh.ifaces:
        c1, c2 = f['c1'], f['c2']
        eta = eta_of(mesh, f['L'], f['h'], c1, c2, eta_hat)
        flux = (f['nhat'][0] * ((mesh.Lam[c1][0, 0] * gx[c1] + mesh.Lam[c1][0, 1] * gy[c1] +
                                 mesh.Lam[c2][0, 0] * gx[c2] + mesh.Lam[c2][0, 1] * gy[c2]) / 2) +
                f['nhat'][1] * ((mesh.Lam[c1][1, 0] * gx[c1] + mesh.Lam[c1][1, 1] * gy[c1] +
                                 mesh.Lam[c2][1, 0] * gx[c2] + mesh.Lam[c2][1, 1] * gy[c2]) / 2))
        F = (eta * f['L'] / f['h']) * (ub[c1] - ub[c2]) - f['L'] * flux
        out.append(sp.expand(F))
    return out

def r_en(mesh, E, ub, gx, gy):
    """r_en,K = ∂E_en/∂ū_K（固定 g；包络定理下 = 凝聚后能量残差）。"""
    return [sp.expand(sp.diff(E, ub[c])) for c in range(mesh.nc)]

# ---------------------------------------------------------------- G1

def g1_section():
    print("=" * 70); print("G1：P1 面局部分解（sympy 精确有理）"); print("=" * 70)
    # 网格 A：2 Cartesian 胞（最小反例载体）
    mA = Mesh([[(0, 0), (1, 0), (1, 1), (0, 1)],
               [(1, 0), (2, 0), (2, 1), (1, 1)]], name="m2c")
    # 网格 B：一般多边形对（方 + 凸五边形，声明域=多边形）
    mB = Mesh([[(0, 0), (1, 0), (1, 1), (0, 1)],
               [(1, 0), (2, 0), (2, 1), (sp.Rational(3, 2), sp.Rational(3, 2)), (1, 1)]],
              name="mpoly")

    for mesh in (mA, mB):
        tag = mesh.name
        E, ub, gx, gy = build_energy(mesh, eta_hat=sp.Integer(1))
        r = r_en(mesh, E, ub, gx, gy)
        Ftrue = face_flux_true(mesh, ub, gx, gy)['int']
        Fbox = face_flux_box(mesh, ub, gx, gy)

        # ---- 断言 1：r = D_h^T F̂（构造 F̂_true）——恒等式级，全部变量
        def dT(mesh, Fs):
            acc = [sp.Integer(0)] * mesh.nc
            for f, F in zip(mesh.ifaces, Fs):
                acc[f['c1']] += F
                acc[f['c2']] -= F
            return acc
        dTt = dT(mesh, Ftrue); dTb = dT(mesh, Fbox)
        errT = [sp.simplify(r[c] - dTt[c]) for c in range(mesh.nc)]
        errB = [sp.simplify(r[c] - dTb[c]) for c in range(mesh.nc)]
        okT = all(e == 0 for e in errT)
        check("check", "G1a-decomp-true-%s" % tag,
              "max|r−D_h^T F̂_true|（多项式恒等式，全部变量）",
              0 if okT else errT, "=0 才绿", "green" if okT else "red")
        # 声明 F̂_box 的缺陷：精确值（取变量样本 ℚ）
        sample = {}
        rng = [sp.Integer(1), sp.Integer(0), sp.Integer(-1), sp.Integer(2)]
        for i, v in enumerate(ub + gx + gy):
            sample[v] = rng[i % 4]
        defect = [sp.simplify(e.subs(sample)) for e in errB]
        maxdef = max([abs(d) for d in defect], default=sp.Integer(0))
        okB = all(e == 0 for e in errB)
        check("check", "G1b-decomp-box-%s" % tag,
              "max|r−D_h^T F̂_box|（声明 fluxRule；精确 ℚ 样本值 + 恒等式）",
              "0" if okB else "defect=%s（样本 ℚ：%s）" % (maxdef, defect),
              "=0 才绿", "green" if okB else "red")

        # ---- 断言 2：两端反号（∂e_σ/∂ū_K = −∂e_σ/∂ū_{K'}），逐内面（逐面隔离重算）
        def face_energy(mesh, f, ub, gx, gy):
            c1, c2 = f['c1'], f['c2']
            xc1, yc1 = mesh.cent[c1]; xc2, yc2 = mesh.cent[c2]
            v1 = ub[c1] + gx[c1] * (X - xc1) + gy[c1] * (Y - yc1)
            v2 = ub[c2] + gx[c2] * (X - xc2) + gy[c2] * (Y - yc2)
            jump = sp.expand(v1 - v2)
            eta = eta_of(mesh, f['L'], f['h'], c1, c2)
            Lm1, Lm2 = mesh.Lam[c1], mesh.Lam[c2]
            f1 = f['nhat'][0] * (Lm1[0, 0] * gx[c1] + Lm1[0, 1] * gy[c1]) + \
                 f['nhat'][1] * (Lm1[1, 0] * gx[c1] + Lm1[1, 1] * gy[c1])
            f2 = f['nhat'][0] * (Lm2[0, 0] * gx[c2] + Lm2[0, 1] * gy[c2]) + \
                 f['nhat'][1] * (Lm2[1, 0] * gx[c2] + Lm2[1, 1] * gy[c2])
            flux = (f1 + f2) / 2
            return sp.expand(sp.Rational(1, 2) * (eta / f['h']) * line_int(jump**2, f['a'], f['b'])
                             - flux * line_int(jump, f['a'], f['b']))
        antiBad = []
        for i, f in enumerate(mesh.ifaces):
            esig = face_energy(mesh, f, ub, gx, gy)
            d1 = sp.simplify(sp.diff(esig, ub[f['c1']]) - Ftrue[i])
            d2 = sp.simplify(sp.diff(esig, ub[f['c2']]) + Ftrue[i])
            if d1 != 0 or d2 != 0:
                antiBad.append((i, d1, d2))
        check("check", "G1c-two-end-sign-%s" % tag,
              "逐面 ∂e_σ/∂ū_K + ∂e_σ/∂ū_{K'}（两端反号恒等式）违规数",
              len(antiBad), "=0 才绿", "green" if not antiBad else "red")

        # ---- falsifiable #2：仿射 patch（声明 F̂_box 与构造 F̂_true 分开报）
        al, be, ga = sp.symbols('al be ga')
        uaff = al + be * X + ga * Y
        sub_u = {}
        for c in range(mesh.nc):
            sub_u[ub[c]] = sp.simplify(cell_integral(uaff, mesh.polys[c]) / mesh.A[c])
        # g*：完整问题（边界补全 u_D=u_affine + 载荷 f=0）→ 先代入 ū_affine 再解驻值
        # 注：spec 字面能量（只含内面）下仿射 u 非 Neumann 解，g*≠∇u；
        #     spec “g*=∇u” 主张隐含边界补全（雾区），此处按补全口径测。
        data_aff = [(uaff, (be, ga)) for _ in mesh.bfaces]
        Eg, ubv, gxv, gyv = build_energy(mesh, eta_hat=sp.Integer(1), data=data_aff)
        gvars = gxv + gyv
        eqs = [sp.diff(Eg, gv).subs(sub_u) for gv in gvars]
        A_, b_ = sp.linear_eq_to_matrix(eqs, gvars)
        gstar = sp.simplify(A_.LUsolve(b_))
        okg = all(sp.simplify(gstar[i] - (be if i < mesh.nc else ga)) == 0
                  for i in range(2 * mesh.nc))
        check("check", "G1d-gstar-affine-%s" % tag, "g*(ū_affine) − ∇u（凝聚解，精确 ℚ）",
              0 if okg else list(gstar), "=0 才绿", "green" if okg else "red")
        # 仿射 patch：代入 g=∇u、ū=均值（已证 g*=∇u）
        sub_all = dict(sub_u)
        for i in range(mesh.nc):
            sub_all[gxv[i]] = be; sub_all[gyv[i]] = ga
        dev_box = []; dev_true = []
        for i, f in enumerate(mesh.ifaces):
            Lm = mesh.Lam[f['c1']]
            target = -f['L'] * (f['nhat'][0] * (Lm[0, 0] * be + Lm[0, 1] * ga) +
                                f['nhat'][1] * (Lm[1, 0] * be + Lm[1, 1] * ga))
            dev_box.append(sp.simplify(Fbox[i].subs(sub_all) - target))
            dev_true.append(sp.simplify(Ftrue[i].subs(sub_all) - target))
        ok_box = all(d == 0 for d in dev_box)
        ok_true = all(d == 0 for d in dev_true)
        if tag == "mpoly":
            note("mpoly 的 g* 凝聚在同一补全口径下验证；缺陷表达式含非正交杠杆臂，理论值应=0（见 G1d）。")
        check("check", "G1e-patch-box-%s" % tag,
              "仿射 patch：F̂_box − (−|σ|n̂Λ∇u)（falsifiable #2 声明式）",
              "0" if ok_box else dev_box, "≤1e-12·scale 才绿（声明阈值）",
              "green" if ok_box else "red")
        check("check", "G1e-patch-true-%s" % tag,
              "仿射 patch：F̂_true − (−|σ|n̂Λ∇u)（构造式）",
              "0" if ok_true else dev_true, "≤1e-12·scale 才绿",
              "green" if ok_true else "red")

    # ---- 边界面单侧项（D2：fog 补全——spec 无边界项，用对称 Nitsche 边界能）
    data_u = X  # u_D = x，∇u_D=(1,0)
    data = [(data_u, (sp.Integer(1), sp.Integer(0))) for _ in mA.bfaces]
    Ed, ub, gx, gy = build_energy(mA, eta_hat=sp.Integer(1), data=data)
    rd = r_en(mA, Ed, ub, gx, gy)
    Ft = face_flux_true(mA, ub, gx, gy, data=data)
    acc = [sp.Integer(0)] * mA.nc
    for f, F in zip(mA.ifaces, Ft['int']):
        acc[f['c1']] += F; acc[f['c2']] -= F
    for f, F in zip(mA.bfaces, Ft['bnd']):
        acc[f['c']] += F  # 单侧项：只进该胞
    err = [sp.simplify(rd[c] - acc[c]) for c in range(mA.nc)]
    ok = all(e == 0 for e in err)
    check("check", "G1f-boundary-oneside-m2c",
          "r = D_int^T F̂_int + Σ_b F̂_b（边界面单侧项，fog 补全边界能）",
          0 if ok else err, "=0 才绿", "green" if ok else "red")
    # 边界面仿射 patch：F̂_b = −|σ|n̂Λ∇u
    worst = sp.Integer(0)
    for bi, f in enumerate(mA.bfaces):
        target = -f['L'] * (f['nhat'][0] * 1 + f['nhat'][1] * 0)
        fb = sp.simplify(Ft['bnd'][bi].subs({ub[0]: sp.Rational(1, 2), ub[1]: sp.Rational(3, 2),
                                             gx[0]: 1, gx[1]: 1, gy[0]: 0, gy[1]: 0}))
        worst = max(worst, abs(sp.simplify(fb - target)))
    check("check", "G1g-boundary-patch-m2c",
          "边界面仿射 patch：max|F̂_b − (−|σ|n̂Λ∇u)|",
          worst, "=0 才绿", "green" if worst == 0 else "red")

    # ---- 最小反例固化（falsifiable #2 的 2 胞实例，供 redLight 复现）
    Fb2 = face_flux_box(mA, (ub[0], ub[1]), (gx[0], gx[1]), (gy[0], gy[1]))[0]
    v_box = sp.simplify(Fb2.subs({ub[0]: sp.Rational(1, 2), ub[1]: sp.Rational(3, 2),
                                  gx[0]: 1, gx[1]: 1, gy[0]: 0, gy[1]: 0}))
    v_true = sp.simplify(Ft['int'][0].subs({ub[0]: sp.Rational(1, 2), ub[1]: sp.Rational(3, 2),
                                            gx[0]: 1, gx[1]: 1, gy[0]: 0, gy[1]: 0})
                         if len(Ft['int']) else 0)
    note("最小反例（2 Cartesian 胞，u=x，Λ=I，η̂=1，h=|σ|=1）：F̂_box=%s，F̂_true=%s，精确=−1；"
         "相对误差=|F̂_box−(−1)|/1=%s" % (v_box, v_true, abs(v_box + 1)))
    check("check", "G1h-min-counterexample-m2c",
          "2 胞 u=x：F̂_box 相对误差（falsifiable #2 实例）",
          abs(v_box + 1), ">1e-12 ⇒ 死（spec 自判）", "red" if abs(v_box + 1) > 0 else "green")

# ---------------------------------------------------------------- G2

def g2_section():
    print("=" * 70); print("G2：核/谱（最小 patch 精确秩 + 细化谱）"); print("=" * 70)
    # 2×2 Cartesian，spec 字面能量（只含内面 = 自然 Neumann）
    m = Mesh([[(0, 0), (1, 0), (1, 1), (0, 1)],
              [(1, 0), (2, 0), (2, 1), (1, 1)],
              [(0, 1), (1, 1), (1, 2), (0, 2)],
              [(1, 1), (2, 1), (2, 2), (1, 2)]], name="m2x2")
    E, ub, gx, gy = build_energy(m, eta_hat=sp.Integer(1))
    allv = ub + gx + gy
    Q = sp.hessian(E, allv) / 2 * 2  # Hessian = 2×二次型矩阵
    Q = sp.simplify(sp.hessian(E, allv))
    nc = m.nc
    Agg = Q[nc:, nc:]
    # A_gg ≻ 0（精确：LDL 主子式）
    ok_pd = Agg.is_positive_definite
    check("check", "G2a-Agg-PD-m2x2", "A_gg ≻ 0（精确 LDL/Sylvester）",
          "PD" if ok_pd else "not PD", "PD 才绿", "green" if ok_pd else "red")
    # 凝聚 S = Q_uu − Q_ug A_gg^{-1} Q_gu（精确）
    Quu = Q[:nc, :nc]; Qug = Q[:nc, nc:]; Qgu = Q[nc:, :nc]
    S = sp.simplify(Quu - Qug * Agg.inv() * Qgu)
    sym = sp.simplify(S - S.T)
    sym_zero = all(sym[i, j] == 0 for i in range(nc) for j in range(nc))
    check("check", "G2b-S-symmetric-m2x2", "max|S − S^T|（精确）",
          0 if sym_zero else sym, "=0 才绿", "green" if sym_zero else "red")
    ns = S.nullspace()
    isconst = (len(ns) == 1 and all(sp.simplify(ns[0][i] - ns[0][0]) == 0 for i in range(nc)))
    check("check", "G2c-ker-S-m2x2", "ker S 维数（精确 nullspace；=1 且=常数?）",
          "%d（常数模=%s）" % (len(ns), isconst), "=1 且 ker=常数 才绿（Neumann=PSD+常数核）",
          "green" if isconst else "red")
    # PSD：特征值数值（精确矩阵→float）——只证非负，核维数已精确
    ev = [complex(e) for e in S.evalf().eigenvals().keys()]
    lam_min = min(e.real for e in ev)
    check("check", "G2d-S-PSD-m2x2", "λ_min(S)（裸欧氏，仅 PSD 记账，不作稳定判据）",
          "%.3e" % lam_min, "≥−1e-12（PSD 记账）", "green" if lam_min >= -1e-12 else "red")
    # Dirichlet：边界补全（fog）+ 齐次数据 → SPD
    data = [((sp.Integer(0)), (sp.Integer(0), sp.Integer(0))) for _ in m.bfaces]
    Ed, ubd, gxd, gyd = build_energy(m, eta_hat=sp.Integer(5), data=data)
    allvd = ubd + gxd + gyd
    Qd = sp.simplify(sp.hessian(Ed, allvd))
    Aggd = Qd[nc:, nc:]
    Sd = sp.simplify(Qd[:nc, :nc] - Qd[:nc, nc:] * Aggd.inv() * Qd[nc:, :nc])
    nsd = Sd.nullspace()
    evd = [complex(e) for e in Sd.evalf().eigenvals().keys()]
    lam_min_d = min(e.real for e in evd)
    check("check", "G2e-Dirichlet-SPD-m2x2", "Dirichlet 后 ker 维数 / λ_min(S)",
          "ker=%d, λ_min=%.3e" % (len(nsd), lam_min_d), "ker=0 且 λ_min>0 才绿（SPD）",
          "green" if (len(nsd) == 0 and lam_min_d > 0) else "red")

    # ---- 细化谱：λ_min(S, H_ref) 广义特征值（h 一致下界），spec 字面能量（内面/Neumann，零均值投影）
    #      另扫 η̂∈{1,2,3,5,10}（P4：spec 称 η̂≥1 通用）；裸 λ_min 只记账
    import numpy as np
    from scipy.linalg import eigh
    for etah in (1.0, 2.0, 3.0, 5.0, 10.0):
        rows = []
        for n in (2, 4, 8, 16):
            Sf, Hf = cart_matrices(n, eta_hat=etah, dirichlet=False)
            # 零均值投影 Z（1^⊥ 正交基）
            nc2 = n * n
            u, s, vt = np.linalg.svd(np.ones((1, nc2)))
            Z = vt[1:].T
            Sz = Z.T @ Sf @ Z; Hz = Z.T @ Hf @ Z
            w = eigh(Sz, Hz, eigvals_only=True)
            bare = np.linalg.eigvalsh(Sz)
            rows.append((n, w.min(), bare.min()))
            RESULTS.append(("gen-eig-lambda-min(S,Href)-etah%s" % etah, n, w.min()))
            RESULTS.append(("bare-lambda-min-S-NOT-A-CRITERION-etah%s" % etah, n, bare.min()))
        s_lam = " ".join("n=%d: λ_gen=%.4e, λ_bare=%.4e" % r for r in rows)
        uniform = all(r[1] > 1e-8 for r in rows) and min(r[1] for r in rows) > 0.05 * max(r[1] for r in rows)
        check("check", "G2f-uniform-stability-etah%s" % etah,
              "λ_min(S,H_ref) 随 n（广义特征值，零均值；内面能量）",
              s_lam, "下界对 h 一致且 >0 才绿", "green" if uniform else "red")
        note("η̂=%s 裸欧氏 λ_min（对照记账，不作判据）：%s" %
             (etah, " ".join("n=%d:%.2e" % (r[0], r[2]) for r in rows)))
    # P4 边注：spec 称 η̂≥1 通用；η̂=1 若红则坐实 falsifiable #6（阶/常数对 η̂ 敏感）

def cart_matrices(n, eta_hat=1.0, dirichlet=True):
    """n×n 单位网格 Cartesian：返回 (S, H_ref) float 阵（Hessian 口径）。
    dirichlet=True：边界补全（fog，数据 0）；False：spec 字面能量（内面/Neumann）。"""
    import numpy as np
    nc = n * n
    def cid(i, j): return i * n + j
    # 变量序：ū(0..nc-1), gx, gy
    N = 3 * nc
    Q = np.zeros((N, N))
    def add(i, j, v):
        Q[i, j] += v
    for i in range(n):
        for j in range(n):
            c = cid(i, j)
            add(nc + 2 * c, nc + 2 * c, 1.0)      # ½|K| g^T Λ g, |K|=1, Λ=I
            add(nc + 2 * c + 1, nc + 2 * c + 1, 1.0)
    def eta(L, h): return eta_hat * (L * h / 1.0)
    # 内面（x 向）
    for i in range(n - 1):
        for j in range(n):
            c1, c2 = cid(i, j), cid(i + 1, j)
            x1 = i + 0.5; y1 = j + 0.5
            x2 = i + 1.5; y2 = j + 0.5
            xs = i + 1.0; ybar = j + 0.5
            hC = 1.0; L = 1.0
            et = eta(L, hC)
            w = np.zeros(N)
            w[c1] += 1.0; w[c2] -= 1.0
            w[nc + 2 * c1] += (xs - x1); w[nc + 2 * c2] -= (xs - x2)
            w[nc + 2 * c1 + 1] += (ybar - y1); w[nc + 2 * c2 + 1] -= (ybar - y2)
            a1 = np.zeros(N); a1[nc + 2 * c1 + 1] = 1.0; a1[nc + 2 * c2 + 1] = -1.0
            # e_pen = (η/2h)(a0² + a1²/12)
            Q += (et / hC) * (np.outer(w, w) + np.outer(a1, a1) / 12.0)
            # e_cons = −{·}·a0；{·} = ½(gx1+gx2)
            fl = np.zeros(N); fl[nc + 2 * c1] += 0.5; fl[nc + 2 * c2] += 0.5
            Q += -(np.outer(fl, w) + np.outer(w, fl))
    # 内面（y 向）
    for i in range(n):
        for j in range(n - 1):
            c1, c2 = cid(i, j), cid(i, j + 1)
            x1 = i + 0.5; y1 = j + 0.5
            x2 = i + 0.5; y2 = j + 1.5
            xbar = i + 0.5; ys = j + 1.0
            et = eta(1.0, 1.0)
            w = np.zeros(N)
            w[c1] += 1.0; w[c2] -= 1.0
            w[nc + 2 * c1 + 1] += (ys - y1); w[nc + 2 * c2 + 1] -= (ys - y2)
            w[nc + 2 * c1] += (xbar - x1); w[nc + 2 * c2] -= (xbar - x2)
            a1 = np.zeros(N); a1[nc + 2 * c1] = 1.0; a1[nc + 2 * c2] = -1.0
            Q += et * (np.outer(w, w) + np.outer(a1, a1) / 12.0)
            fl = np.zeros(N); fl[nc + 2 * c1 + 1] += 0.5; fl[nc + 2 * c2 + 1] += 0.5
            Q += -(np.outer(fl, w) + np.outer(w, fl))
    # 边界面（Dirichlet 补全，u_D=0）：e_b = −(n̂Λg)∫v + (η/2h)∫v²
    # v on face affine；∫v = a0 = ū + g·(x̄_f − x_c)；∫v² = a0² + var
    def bnd(i, j, nhat, cx, cy, xbar, ybar, L):
        if not dirichlet:
            return
        c = cid(i, j)
        et = eta_hat * (L * 1.0)
        a0 = np.zeros(N)
        a0[c] = 1.0
        a0[nc + 2 * c] = (xbar - cx); a0[nc + 2 * c + 1] = (ybar - cy)
        # ∫v²ds = a0²·L + L³/12·(g·t̂)²，t̂ = 切向
        tvec = np.zeros(N)
        tvec[nc + 2 * c] = -nhat[1]; tvec[nc + 2 * c + 1] = nhat[0]
        Q[:] += et * (np.outer(a0, a0) + (L**2 / 12.0) * np.outer(tvec, tvec))
        fl = np.zeros(N)
        fl[nc + 2 * c] = nhat[0]; fl[nc + 2 * c + 1] = nhat[1]
        Q[:] += -(1.0) * (np.outer(fl, a0) + np.outer(a0, fl)) * L
    for j in range(n):
        bnd(0, j, (-1, 0), 0.5, j + 0.5, 0.0, j + 0.5, 1.0)
        bnd(n - 1, j, (1, 0), n - 0.5, j + 0.5, n * 1.0, j + 0.5, 1.0)
    for i in range(n):
        bnd(i, 0, (0, -1), i + 0.5, 0.5, i + 0.5, 0.0, 1.0)
        bnd(i, n - 1, (0, 1), i + 0.5, n - 0.5, i + 0.5, n * 1.0, 1.0)
    # 凝聚
    Agg = Q[nc:, nc:]
    S = Q[:nc, :nc] - Q[:nc, nc:] @ np.linalg.solve(Agg, Q[nc:, :nc])
    # H_ref：min_g [Σ|K||g|² + Σ_int h⁻¹∫[v]² + Σ_b h⁻¹∫v²]
    Hq = np.zeros((N, N))
    for c in range(nc):
        Hq[nc + 2 * c, nc + 2 * c] = 1.0
        Hq[nc + 2 * c + 1, nc + 2 * c + 1] = 1.0
    for i in range(n - 1):
        for j in range(n):
            c1, c2 = cid(i, j), cid(i + 1, j)
            x1 = i + 0.5; y1 = j + 0.5; xs = i + 1.0; ybar = j + 0.5
            x2 = i + 1.5; y2 = j + 0.5
            w = np.zeros(N); w[c1] = 1.0; w[c2] = -1.0
            w[nc + 2 * c1] = (xs - x1); w[nc + 2 * c2] = -(xs - x2)
            w[nc + 2 * c1 + 1] = (ybar - y1); w[nc + 2 * c2 + 1] = -(ybar - y2)
            a1 = np.zeros(N); a1[nc + 2 * c1 + 1] = 1.0; a1[nc + 2 * c2 + 1] = -1.0
            Hq += (np.outer(w, w) + np.outer(a1, a1) / 12.0)
    for i in range(n):
        for j in range(n - 1):
            c1, c2 = cid(i, j), cid(i, j + 1)
            x1 = i + 0.5; y1 = j + 0.5; xbar = i + 0.5; ys = j + 1.0
            x2 = i + 0.5; y2 = j + 1.5
            w = np.zeros(N); w[c1] = 1.0; w[c2] = -1.0
            w[nc + 2 * c1 + 1] = (ys - y1); w[nc + 2 * c2 + 1] = -(ys - y2)
            w[nc + 2 * c1] = (xbar - x1); w[nc + 2 * c2] = -(xbar - x2)
            a1 = np.zeros(N); a1[nc + 2 * c1] = 1.0; a1[nc + 2 * c2] = -1.0
            Hq += (np.outer(w, w) + np.outer(a1, a1) / 12.0)
    def bndH(i, j, nhat, cx, cy, xbar, ybar, L):
        if not dirichlet:
            return
        c = cid(i, j)
        a0 = np.zeros(N); a0[c] = 1.0
        a0[nc + 2 * c] = (xbar - cx); a0[nc + 2 * c + 1] = (ybar - cy)
        tvec = np.zeros(N)
        tvec[nc + 2 * c] = -nhat[1]; tvec[nc + 2 * c + 1] = nhat[0]
        Hq[:] += (np.outer(a0, a0) + (L**2 / 12.0) * np.outer(tvec, tvec))
    for j in range(n):
        bndH(0, j, (-1, 0), 0.5, j + 0.5, 0.0, j + 0.5, 1.0)
        bndH(n - 1, j, (1, 0), n - 0.5, j + 0.5, n * 1.0, j + 0.5, 1.0)
    for i in range(n):
        bndH(i, 0, (0, -1), i + 0.5, 0.5, i + 0.5, 0.0, 1.0)
        bndH(i, n - 1, (0, 1), i + 0.5, n - 0.5, i + 0.5, n * 1.0, 1.0)
    Hg = Hq[nc:, nc:]
    H = 2.0 * (Hq[:nc, :nc] - Hq[:nc, nc:] @ np.linalg.solve(Hg, Hq[nc:, :nc]))
    return S, H

# ---------------------------------------------------------------- G3

def g3_section():
    print("=" * 70); print("G3：逐项（复现/能量/通量/残差/边界闭合/求积扰动）"); print("=" * 70)
    mA = Mesh([[(0, 0), (1, 0), (1, 1), (0, 1)],
               [(1, 0), (2, 0), (2, 1), (1, 1)]], name="m2c")
    mB = Mesh([[(0, 0), (1, 0), (1, 1), (0, 1)],
               [(1, 0), (2, 0), (2, 1), (sp.Rational(3, 2), sp.Rational(3, 2)), (1, 1)]],
              name="mpoly")
    mons = [("1", sp.Integer(1)), ("x", X), ("y", Y)]
    mons2 = [("x^2", X**2), ("xy", X * Y), ("y^2", Y**2)]

    for mesh in (mA, mB):
        tag = mesh.name
        for mp in mons + mons2:
            p = mp[1]
            f_expr = sp.simplify(-(sp.diff(sp.diff(p, X), X) + sp.diff(sp.diff(p, Y), Y)))  # Λ=I
            grad = (sp.diff(p, X), sp.diff(p, Y))
            data = [(p, grad) for _ in mesh.bfaces]
            # E_total = E_en − Σ_K∫f·v
            E, ub, gx, gy = build_energy(mesh, eta_hat=sp.Integer(1), data=data)
            load = sp.Integer(0)
            for c in range(mesh.nc):
                xc, yc = mesh.cent[c]
                v = ub[c] + gx[c] * (X - xc) + gy[c] * (Y - yc)
                load += cell_integral(f_expr * v, mesh.polys[c])
            Etot = sp.expand(E - load)
            allv = ub + gx + gy
            eqs = [sp.diff(Etot, vv) for vv in allv]
            Am, bm = sp.linear_eq_to_matrix(eqs, allv)
            sol = sp.simplify(Am.LUsolve(bm))
            # 精确解：ū = 均值，g = ∇p
            ex = []
            for c in range(mesh.nc):
                ex.append(sp.simplify(cell_integral(p, mesh.polys[c]) / mesh.A[c]))
            ex += [sp.diff(p, X)] * mesh.nc + [sp.diff(p, Y)] * mesh.nc
            deg1 = mp[0] in ("1", "x", "y")
            dev = (max(abs(sp.simplify(sol[i] - ex[i])) for i in range(len(allv)))
                   if deg1 else None)
            if deg1:
                check("check", "G3a-repro-%s-%s" % (tag, mp[0]),
                      "复现 max|解 − 精确(ū=均值,g=∇p)|（完整单项式基）",
                      dev, "=0 才绿（k=1 完整基 {1,x,y}）",
                      "green" if dev == 0 else "red")
                # 双线性能量精确：纯内面能量（spec 字面）在精确表示处 = ½∫|∇p|²Λ
                Ei, ubi, gxi, gyi = build_energy(mesh, eta_hat=sp.Integer(1))
                subi = {}
                for c in range(mesh.nc):
                    subi[ubi[c]] = ex[c]
                    subi[gxi[c]] = sp.diff(p, X)
                    subi[gyi[c]] = sp.diff(p, Y)
                Eex = sp.simplify(Ei.subs(subi))
                Econt = sp.Integer(0)
                for c in range(mesh.nc):
                    Econt += cell_integral(sp.Rational(1, 2) *
                                           (sp.diff(p, X)**2 + sp.diff(p, Y)**2), mesh.polys[c])
                ediff = sp.simplify(Eex - Econt)
                check("check", "G3b-energy-exact-%s-%s" % (tag, mp[0]),
                      "双线性能量精确：Ê_int(精确表示) − ½∫|∇p|²（精确 ℚ，纯内面能量）",
                      ediff, "=0 才绿", "green" if ediff == 0 else "red")
                # 通量精确（声明 box vs 构造 true）
                Fbox = face_flux_box(mesh, ub, gx, gy)
                Ft = face_flux_true(mesh, ub, gx, gy, data=data)
                wbox = sp.Integer(0); wtrue = sp.Integer(0)
                for i, f in enumerate(mesh.ifaces):
                    tgt = -f['L'] * (f['nhat'][0] * sp.diff(p, X) + f['nhat'][1] * sp.diff(p, Y))
                    wbox = max(wbox, abs(sp.simplify(Fbox[i].subs(dict(zip(allv, ex))) - tgt)))
                    wtrue = max(wtrue, abs(sp.simplify(Ft['int'][i].subs(dict(zip(allv, ex))) - tgt)))
                check("check", "G3c-flux-exact-box-%s-%s" % (tag, mp[0]),
                      "max|F̂_box − (−|σ|n̂Λ∇p)|（声明 fluxRule）",
                      wbox, "=0 才绿（falsifiable #2）", "green" if wbox == 0 else "red")
                check("check", "G3c-flux-exact-true-%s-%s" % (tag, mp[0]),
                      "max|F̂_true − (−|σ|n̂Λ∇p)|（构造式）",
                      wtrue, "=0 才绿", "green" if wtrue == 0 else "red")
                # 残差精确：r_total(rep)=0 ⇔ r_en = D^TF̂ = load
                rres = [sp.simplify(sp.diff(Etot, ub[c]).subs(dict(zip(allv, ex))))
                        for c in range(mesh.nc)]
                check("check", "G3d-residual-exact-%s-%s" % (tag, mp[0]),
                      "max|r_total(精确表示)|（荷载一致残差）",
                      max([abs(x) for x in rres], default=0), "=0 才绿",
                      "green" if all(x == 0 for x in rres) else "red")
                # 荷载/边界闭合：Σ_K load_K = Σ_b F̂_b（Gauss/望远镜）
                loads = [sp.simplify(cell_integral(f_expr, mesh.polys[c])) for c in range(mesh.nc)]
                bnd = sum(sp.simplify(Ft['bnd'][bi].subs(dict(zip(allv, ex))))
                          for bi in range(len(mesh.bfaces)))
                # 该恒等式对精确表示：Σ_K r_en,K = Σ_b F̂_b；且 r_en = load
                ren = [sp.simplify(sp.diff(E, ub[c]).subs(dict(zip(allv, ex))))
                       for c in range(mesh.nc)]
                lhs = sp.simplify(sum(ren)); rhs = sp.simplify(bnd)
                okclose = (sp.simplify(lhs - rhs) == 0 and
                           sp.simplify(sum(ren) - sum(loads)) == 0)
                check("check", "G3e-boundary-closure-%s-%s" % (tag, mp[0]),
                      "telescoping max|Σr_en − Σ_b F̂_b| 及 |Σr_en − Σload|",
                      0 if okclose else (sp.simplify(lhs - rhs), sp.simplify(sum(ren) - sum(loads))),
                      "=0 才绿", "green" if okclose else "red")
            else:
                check("check", "G3a-repro-%s-%s" % (tag, mp[0]),
                      "复现（旁记：k=2 非 k=1 完整基，∇p 非常数）",
                      "n.a.", "旁记不计红绿", "n.a.")

    # ---- 求积扰动变异（G3 项 + G4 断言见红）：F̂ 侧坏求积 → 分解恒等式红
    mesh = mA
    E, ub, gx, gy = build_energy(mesh, eta_hat=sp.Integer(1))
    Ebad, ubb, gxb, gyb = build_energy(mesh, eta_hat=sp.Integer(1), quad_perturb=True)
    rbad = r_en(mesh, Ebad, ubb, gxb, gyb)
    Ftrue_good = face_flux_true(mesh, ubb, gxb, gyb)['int']  # 精确规则的 F̂
    acc = [sp.Integer(0)] * mesh.nc
    for f, F in zip(mesh.ifaces, Ftrue_good):
        acc[f['c1']] += F; acc[f['c2']] -= F
    errq = [sp.simplify(rbad[c] - acc[c]) for c in range(mesh.nc)]
    okq = all(e == 0 for e in errq)
    check("check", "G3f-quad-perturb-decomp-m2c",
          "求积扰动变异（能量坏求积 + 精确 F̂）：max|r−D^TF̂|",
          "0" if okq else errq, "变异须红（断言灵敏度）", "red" if not okq else "green")

# ---------------------------------------------------------------- MMS

def mms_section():
    print("=" * 70); print("G3-MMS：制造解 u=cos(πx)cos(2πy)（Neumann 相容）；(π,π) 模式另列旁记"); print("=" * 70)
    import numpy as np
    # 预测阶（PREDICTED_ORDERS.md，跑之前已写）：L2=2，能量H1=1，通量(true)=2 / 通量(box)=0
    try:
        pred = open(os.path.join(HERE, "PREDICTED_ORDERS.md")).read()
        note("预测阶文件已在运行前落盘（PREDICTED_ORDERS.md）。")
    except Exception:
        note("警告：PREDICTED_ORDERS.md 缺失")
    note("旁记：制造解 cos(πx)cos(πy)（(π,π) 模式）的 F̂_true 面通量在所有面/所有 n 上机器精确"
         "（实测 1e-13–1e-14），而解本身不准（L2~5e-2@n=4）——模式特定恒等式/巧合，"
         "不作判据；取 (π,2π) 模式测率。")
    for eta_hat in (1.0, 5.0, 10.0):
        print("--- η̂ = %s ---" % eta_hat)
        prev = None
        for n in (4, 8, 16, 32):
            err = mms_solve(n, eta_hat)
            if prev is not None:
                rates = {k: math.log(prev[k] / err[k]) / math.log(2) for k in err}
            else:
                rates = {k: float('nan') for k in err}
            for k in err:
                RESULTS.append(("mms-eta%s-%s" % (eta_hat, k), n, err[k]))
            print("n=%3d  L2=%.4e(r=%.2f)  H1=%.4e(r=%.2f)  fluxTrue=%.4e(r=%.2f)  fluxBox=%.4e(r=%.2f)"
                  % (n, err['L2'], rates['L2'], err['H1'], rates['H1'],
                     err['fluxT'], rates['fluxT'], err['fluxB'], rates['fluxB']))
            if eta_hat == 5.0:
                RESULTS.append(("rate-L2", n, rates['L2']))
                RESULTS.append(("rate-H1", n, rates['H1']))
                RESULTS.append(("rate-fluxT", n, rates['fluxT']))
                RESULTS.append(("rate-fluxB", n, rates['fluxB']))
            prev = err
    # η̂ 阈值扫描（P4：spec 称 η̂≥1 通用）：n=8/16 的 L2/H1 率
    print("--- η̂ 阈值扫描（n=8→16 率）---")
    for eta_hat in (1.0, 2.0, 3.0, 4.0, 5.0):
        e8 = mms_solve(8, eta_hat); e16 = mms_solve(16, eta_hat)
        rL2 = math.log(e8['L2'] / e16['L2']) / math.log(2)
        rH1 = math.log(e8['H1'] / e16['H1']) / math.log(2)
        RESULTS.append(("threshold-eta%s-L2rate" % eta_hat, 16, rL2))
        RESULTS.append(("threshold-eta%s-H1rate" % eta_hat, 16, rH1))
        print("η̂=%4.1f  L2rate=%.2f  H1rate=%.2f" % (eta_hat, rL2, rH1))

def mms_solve(n, eta_hat):
    import numpy as np
    nc = n * n
    def cid(i, j): return i * n + j
    N = 3 * nc
    Q = np.zeros((N, N)); load = np.zeros(N)
    h = 1.0 / n
    def uex(x, y): return math.cos(math.pi * x) * math.cos(2 * math.pi * y)
    def fsrc(x, y): return 5 * math.pi**2 * math.cos(math.pi * x) * math.cos(2 * math.pi * y)
    def grad_u(x, y):
        return (-math.pi * math.sin(math.pi * x) * math.cos(2 * math.pi * y),
                -2 * math.pi * math.cos(math.pi * x) * math.sin(2 * math.pi * y))
    for i in range(n):
        for j in range(n):
            c = cid(i, j)
            Q[nc + 2 * c, nc + 2 * c] += h * h / 2 * 2 / 2 * 2  # ½|K|g^TΛg → Hessian 贡献 |K|
            Q[nc + 2 * c + 1, nc + 2 * c + 1] += h * h
            # 荷载 ∫_K f v：∫f·ū + g·∫f(x−x_K)
            xK, yK = (i + 0.5) * h, (j + 0.5) * h
            gpts = 6
            xs = np.polynomial.legendre.leggauss(gpts)
            Iu = 0.0; Ix = 0.0; Iy = 0.0
            for (t1, w1) in zip(*xs):
                for (t2, w2) in zip(*xs):
                    x = xK + t1 * h / 2; y = yK + t2 * h / 2
                    fv = fsrc(x, y) * w1 * w2 * (h / 2)**2
                    Iu += fv; Ix += fv * (x - xK); Iy += fv * (y - yK)
            load[c] += Iu
            load[nc + 2 * c] += Ix
            load[nc + 2 * c + 1] += Iy
    eta = eta_hat  # C_inv = |σ|h/|K| = 1 于均匀网格 → η_σ = η̂
    def face_terms(c1, c2, w, a1, normal_g, L, hC):
        # e = (η/2h)∫[v]² − {·}∫[v]；w: a0 系数向量，a1: 线性系数向量，normal_g: {·} 系数向量
        Q[:] += (eta / (2 * hC)) * (np.outer(w, w) + np.outer(a1, a1) * (L / 12.0 * L**0)) * 1.0
    # 直接按精确式装配：∫[v]² ds = L(a0² + a1²L²/12)（a0 = 中点跳，a1 = 斜率）
    for i in range(n - 1):
        for j in range(n):
            c1, c2 = cid(i, j), cid(i + 1, j)
            xK1, yK1 = (i + 0.5) * h, (j + 0.5) * h
            xK2, yK2 = (i + 1.5) * h, (j + 0.5) * h
            xsF, ybar = (i + 1) * h, (j + 0.5) * h
            a0 = np.zeros(N)
            a0[c1] = 1.0; a0[c2] = -1.0
            a0[nc + 2 * c1] = (xsF - xK1); a0[nc + 2 * c2] = -(xsF - xK2)
            a0[nc + 2 * c1 + 1] = (ybar - yK1); a0[nc + 2 * c2 + 1] = -(ybar - yK2)
            a1 = np.zeros(N); a1[nc + 2 * c1 + 1] = 1.0; a1[nc + 2 * c2 + 1] = -1.0
            L = h; hC = h
            Q += (eta / hC) * L * (np.outer(a0, a0) + np.outer(a1, a1) * L**2 / 12.0)
            fl = np.zeros(N); fl[nc + 2 * c1] = 0.5; fl[nc + 2 * c2] = 0.5
            Q += -L * (np.outer(fl, a0) + np.outer(a0, fl))
    for i in range(n):
        for j in range(n - 1):
            c1, c2 = cid(i, j), cid(i, j + 1)
            xK1, yK1 = (i + 0.5) * h, (j + 0.5) * h
            xK2, yK2 = (i + 0.5) * h, (j + 1.5) * h
            xbar, ysF = (i + 0.5) * h, (j + 1) * h
            a0 = np.zeros(N)
            a0[c1] = 1.0; a0[c2] = -1.0
            a0[nc + 2 * c1] = (xbar - xK1); a0[nc + 2 * c2] = -(xbar - xK2)
            a0[nc + 2 * c1 + 1] = (ysF - yK1); a0[nc + 2 * c2 + 1] = -(ysF - yK2)
            a1 = np.zeros(N); a1[nc + 2 * c1] = 1.0; a1[nc + 2 * c2] = -1.0
            L = h; hC = h
            Q += (eta / hC) * L * (np.outer(a0, a0) + np.outer(a1, a1) * L**2 / 12.0)
            fl = np.zeros(N); fl[nc + 2 * c1 + 1] = 0.5; fl[nc + 2 * c2 + 1] = 0.5
            Q += -L * (np.outer(fl, a0) + np.outer(a0, fl))
    Agg = Q[nc:, nc:]
    S = Q[:nc, :nc] - Q[:nc, nc:] @ np.linalg.solve(Agg, Q[nc:, :nc])
    b = load[:nc] - Q[:nc, nc:] @ np.linalg.solve(Agg, load[nc:])
    # 常数核（Neumann）：pin + 零均值
    A = S.copy(); rhs = b.copy()
    A[0, :] = 0; A[0, 0] = 1.0; rhs[0] = 0.0
    uh = np.linalg.solve(A, rhs)
    uh -= uh.mean()
    gstar = np.linalg.solve(Agg, load[nc:] - Q[nc:, :nc] @ uh)
    # 误差
    gpts = 8
    xs = np.polynomial.legendre.leggauss(gpts)
    eL2 = 0.0; eH1 = 0.0
    for i in range(n):
        for j in range(n):
            c = cid(i, j)
            xK, yK = (i + 0.5) * h, (j + 0.5) * h
            gxv, gyv = gstar[2 * c], gstar[2 * c + 1]
            for (t1, w1) in zip(*xs):
                for (t2, w2) in zip(*xs):
                    x = xK + t1 * h / 2; y = yK + t2 * h / 2
                    v = uh[c] + gxv * (x - xK) + gyv * (y - yK)
                    gu = grad_u(x, y)
                    wt = w1 * w2 * (h / 2)**2
                    eL2 += (v - uex(x, y))**2 * wt
                    eH1 += ((gxv - gu[0])**2 + (gyv - gu[1])**2) * wt
    eL2 = math.sqrt(eL2); eH1 = math.sqrt(eH1)
    # 通量
    fT = 0.0; fB = 0.0
    def face_fluxes(c1, c2, xsF, ybar, xK1, yK1, xK2, yK2, nhat, L, hC):
        a0v = ((uh[c1] - uh[c2]) +
               gstar[2 * c1] * (xsF - xK1) + gstar[2 * c1 + 1] * (ybar - yK1) -
               gstar[2 * c2] * (xsF - xK2) - gstar[2 * c2 + 1] * (ybar - yK2))
        fluxavg = 0.5 * (nhat[0] * (gstar[2 * c1] + gstar[2 * c2]) +
                         nhat[1] * (gstar[2 * c1 + 1] + gstar[2 * c2 + 1]))
        Ft = (eta / hC) * L * a0v - L * fluxavg
        Fb = (eta * L / hC) * (uh[c1] - uh[c2]) - L * fluxavg
        # 精确：面平均 −n̂∇u
        tg = 0.0; m = 5
        xsa = np.polynomial.legendre.leggauss(m)
        accE = 0.0
        for (t, w) in zip(*xsa):
            if abs(nhat[0]) > 0.5:
                x = xsF; y = ybar + t * L / 2
            else:
                x = xsF + t * L / 2; y = ybar
            gu = grad_u(x, y)
            accE += -(nhat[0] * gu[0] + nhat[1] * gu[1]) * w * (L / 2) * 2 / 2 * 2 / 2
        exF = accE  # 平均×L 近似：∫−n̂∇u ds
        return Ft, Fb, exF
    for i in range(n - 1):
        for j in range(n):
            c1, c2 = cid(i, j), cid(i + 1, j)
            Ft, Fb, exF = face_fluxes(c1, c2, (i + 1) * h, (j + 0.5) * h,
                                      (i + 0.5) * h, (j + 0.5) * h,
                                      (i + 1.5) * h, (j + 0.5) * h, (1, 0), h, h)
            fT += ((Ft - exF) / h)**2 * h
            fB += ((Fb - exF) / h)**2 * h
    for i in range(n):
        for j in range(n - 1):
            c1, c2 = cid(i, j), cid(i, j + 1)
            Ft, Fb, exF = face_fluxes(c1, c2, (i + 0.5) * h, (j + 1) * h,
                                      (i + 0.5) * h, (j + 0.5) * h,
                                      (i + 0.5) * h, (j + 1.5) * h, (0, 1), h, h)
            fT += ((Ft - exF) / h)**2 * h
            fB += ((Fb - exF) / h)**2 * h
    return dict(L2=eL2, H1=eH1, fluxT=math.sqrt(fT), fluxB=math.sqrt(fB))

# ---------------------------------------------------------------- G4 mutations

def g4_section():
    print("=" * 70); print("G4：变异（每条断言先见红）"); print("=" * 70)
    mA = Mesh([[(0, 0), (1, 0), (1, 1), (0, 1)],
               [(1, 0), (2, 0), (2, 1), (1, 1)]], name="m2c")

    # M1：罚项 ∫[v]² → ∫{v}²：两端反号断言必红（e_σ 对 (ū_K,ū_K') 对称依赖）
    E1, ub, gx, gy = build_energy(mA, eta_hat=1, penalty='avg')
    f0 = mA.ifaces[0]
    esig_pen = None
    # 直接构造面能（avg 版）：
    c1, c2 = f0['c1'], f0['c2']
    v1 = ub[c1] + gx[c1] * (X - mA.cent[c1][0]) + gy[c1] * (Y - mA.cent[c1][1])
    v2 = ub[c2] + gx[c2] * (X - mA.cent[c2][0]) + gy[c2] * (Y - mA.cent[c2][1])
    eta = eta_of(mA, f0['L'], f0['h'], c1, c2)
    esig_pen = sp.expand(sp.Rational(1, 2) * (eta / f0['h']) * line_int(((v1 + v2) / 2)**2,
                                                                       f0['a'], f0['b']))
    d1 = sp.diff(esig_pen, ub[c1]); d2 = sp.diff(esig_pen, ub[c2])
    okm1 = sp.simplify(d1 + d2) == 0
    check("mutation", "M1-antisym-jump-to-avg",
          "罚项 [v]²→{v}²：∂e/∂ū_K + ∂e/∂ū_{K'}（两端反号）",
          0 if okm1 else sp.simplify(d1 + d2), "变异须红（≠0）", "red" if not okm1 else "green")
    # M1 也应打红核断言：常数离开核（E(1,0)>0）
    Ec, ubc, gxc, gyc = build_energy(mA, eta_hat=1, penalty='avg')
    subc = {}
    for c in range(mA.nc):
        subc[ubc[c]] = 1; subc[gxc[c]] = 0; subc[gyc[c]] = 0
    Eval = sp.simplify(Ec.subs(subc))
    okm1k = Eval == 0
    check("mutation", "M1-kernel-const-leaves",
          "罚项变异后 E(ū=1,g=0)（常数应留核 ⇒ =0）",
          Eval, "变异须红（≠0）", "red" if not okm1k else "green")

    # M2：删 SIPG 一致性交叉项：仿射 patch 必红
    E2, ub2, gx2, gy2 = build_energy(mA, eta_hat=1, consistency=False)
    # 能量残差在精确表示处：r_K = Σ ε F̂_pen-only；patch：F̂ 应= −|σ|n̂Λ∇u
    F2 = face_flux_true_m2_cons_off(mA, ub2, gx2, gy2)
    sub = {ub2[0]: sp.Rational(1, 2), ub2[1]: sp.Rational(3, 2),
           gx2[0]: 1, gx2[1]: 1, gy2[0]: 0, gy2[1]: 0}
    tgt = -mA.ifaces[0]['L'] * 1  # u=x：−|σ|·1
    dev2 = abs(sp.simplify(F2[0].subs(sub) - tgt))
    check("mutation", "M2-drop-consistency-patch",
          "删一致性项后 2 胞 u=x：|F̂ − (−|σ|n̂Λ∇u)|",
          dev2, "变异须红（>1e-12）", "red" if dev2 > 0 else "green")

    # M3：不做凝聚、代入 g=R(ū)（非变分单侧差分恢复）→ 对称断言红
    import numpy as np
    n = 2; nc4 = n * n; h = 1.0
    def cid(i, j): return i * n + j
    Rm = np.zeros((2 * nc4, nc4))
    for i in range(n):
        for j in range(n):
            c = cid(i, j)
            s = 1.0 if (i + j) % 2 == 0 else 2.0  # 逐胞不同权（非变分）
            cr = cid(i + 1, j) if i + 1 < n else None
            if cr is not None:
                Rm[2 * c, cr] += s / h; Rm[2 * c, c] += -s / h
            else:
                cl = cid(i - 1, j)
                Rm[2 * c, c] += s / h; Rm[2 * c, cl] += -s / h
            Rm[2 * c + 1] = Rm[2 * c]  # 轴混淆：y 梯度从 x 邻差取（变异：物理上就是错的）
    faces = []
    for i in range(n - 1):
        for j in range(n):
            faces.append((cid(i, j), cid(i + 1, j)))
    for i in range(n):
        for j in range(n - 1):
            faces.append((cid(i, j), cid(i, j + 1)))
    Mop = np.zeros((nc4, nc4))
    for (c1, c2) in faces:
        nhat_x = (abs(c1 - c2) == 1)  # x 向邻接
        coef = np.zeros(nc4)
        coef[c1] += 1.0; coef[c2] += -1.0
        gn = np.zeros(nc4)
        if nhat_x:
            gn += 0.5 * (Rm[2 * c1] + Rm[2 * c2])
        else:
            gn += 0.5 * (Rm[2 * c1 + 1] + Rm[2 * c2 + 1])
        Frow = coef - gn
        Mop[c1] += Frow; Mop[c2] -= Frow
    asym = np.abs(Mop - Mop.T).max()
    check("mutation", "M3-nonsymmetric-substitution",
          "g=R(ū) 非变分代入（单侧差分恢复）：max|M − M^T|",
          asym, "变异须红（>0）", "red" if asym > 0 else "green")
    note("M3 说明：把 g=R(ū)（非 ∂E/∂g=0 凝聚）直接塞进通量失去 Hessian 对称保证；实测非对称量 = %s。" % asym)

    # 求积扰动已在 G3f 见红（能量坏求积 + 精确 F̂ ⇒ 分解红）。
    # η 扰动：η̂ 极小（低于强制阈值）→ S 负方向 ⇒ 均匀稳定断言红（内面能量、零均值投影）
    S, H = cart_matrices(6, eta_hat=0.001, dirichlet=False)
    import numpy as np
    nc2 = 36
    u_, s_, vt_ = np.linalg.svd(np.ones((1, nc2)))
    Z = vt_[1:].T
    from scipy.linalg import eigh
    w = eigh(Z.T @ S @ Z, Z.T @ H @ Z, eigvals_only=True)
    oketa = w.min() > 1e-8
    check("mutation", "M4-eta-collapse",
          "η̂=0.001（低于强制阈值）λ_min(S,H_ref)（零均值）",
          "%.3e" % w.min(), "变异须红（≤0 或塌缩）", "red" if not oketa else "green")

def face_flux_true_m2_cons_off(mesh, ub, gx, gy, eta_hat=sp.Integer(1)):
    out = []
    for f in mesh.ifaces:
        c1, c2 = f['c1'], f['c2']
        v1 = ub[c1] + gx[c1] * (X - mesh.cent[c1][0]) + gy[c1] * (Y - mesh.cent[c1][1])
        v2 = ub[c2] + gx[c2] * (X - mesh.cent[c2][0]) + gy[c2] * (Y - mesh.cent[c2][1])
        jump = sp.expand(v1 - v2)
        eta = eta_of(mesh, f['L'], f['h'], c1, c2, eta_hat)
        out.append(sp.expand((eta / f['h']) * line_int(jump, f['a'], f['b'])))
    return out

# ---------------------------------------------------------------- main

def dump():
    with open(os.path.join(HERE, "findings.csv"), "w", newline="") as fh:
        w = csv.writer(fh)
        w.writerow(["phase", "name", "metric", "value", "threshold", "result"])
        for c in CHECKS:
            w.writerow([c["phase"], c["name"], c["metric"], c["value"], c["threshold"], c["result"]])
    with open(os.path.join(HERE, "results.csv"), "w", newline="") as fh:
        w = csv.writer(fh)
        w.writerow(["metric", "n", "value"])
        for r in RESULTS:
            w.writerow(list(r))
    red = [c for c in CHECKS if c["result"] == "red"]
    print("\n== 汇总：%d checks，red=%d ==" % (len(CHECKS), len(red)))
    for c in red:
        print("  RED %s: %s = %s" % (c["name"], c["metric"], c["value"]))

if __name__ == "__main__":
    sec = sys.argv[1] if len(sys.argv) > 1 else "all"
    if sec in ("all", "g1"): g1_section()
    if sec in ("all", "g2"): g2_section()
    if sec in ("all", "g3"): g3_section()
    if sec in ("all", "mms"): mms_section()
    if sec in ("all", "g4"): g4_section()
    dump()
