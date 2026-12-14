#!/usr/bin/env python3
# -*- coding: utf-8 -*-
"""
seed-1 TensorQ 数值验证探针（数值验证者 v1）
数学契约：z = G_h u（有向面变量）；φ = ∂E/∂z；r = ∇_u E = G_h^T φ。
P1 = 显式构造 F̂ 使 r = D_h^T F̂（面局部单值、两端反号、边界面单侧项）。

用法:  python3 probe.py g1 | g2 | g3 | g4 | f4 | all
输出:  logs/<stage>.log、findings.csv、（g3）results-rates.csv
只写 probe/energy/seed-1/ 本地文件。
"""
import sys, os, math, json, time
import sympy as sp

HERE = os.path.dirname(os.path.abspath(__file__))
LOGD = os.path.join(HERE, "logs")
CSVF = os.path.join(HERE, "findings.csv")
os.makedirs(LOGD, exist_ok=True)

ROWS = []          # (stage, check, case, metric, value, threshold, verdict)
_cur_log = None

def log(msg):
    print(msg)
    if _cur_log:
        _cur_log.write(msg + "\n")
        _cur_log.flush()

def row(stage, check, case, metric, value, threshold, verdict):
    ROWS.append((stage, check, case, metric, str(value), str(threshold), verdict))
    log(f"  [{verdict}] {check} | {case} | {metric} = {value} (阈值 {threshold})")

def dump_csv():
    # 合并写入：同 (stage,check,case,metric) 新行覆盖旧行，不同行保留（防跨进程丢账）
    merged = {}
    if os.path.exists(CSVF):
        try:
            import csv as _csv
            with open(CSVF) as f:
                for r in _csv.reader(f):
                    if len(r) == 7 and r[0] != "stage":
                        merged[tuple(r[:4])] = r
        except Exception:
            pass
    for r in ROWS:
        merged[tuple(str(x) for x in r[:4])] = [str(x) for x in r]
    with open(CSVF, "w") as f:
        f.write("stage,check,case,metric,value,threshold,verdict\n")
        for r in merged.values():
            f.write(",".join('"'+str(x).replace('"','""')+'"' for x in r) + "\n")

# ============================================================
# 精确 1D 机制（有理算术）
# ============================================================
def dr_coefs(widths, xs, k, i, periodic):
    """D_r(u) = Σ_w coef·u_w, r = 0..k（r! 因子已含；D_r = 局部 k 次重构在 x_i 的 r 阶导）。
    返回 list of dict{cell: Rational}；窗口不满（非周期边界）返回 None。"""
    n = len(widths)
    lo = k // 2
    win = []
    for d in range(-lo, -lo + k + 1):
        j = i + d
        if periodic:
            j %= n
        elif j < 0 or j >= n:
            return None
        win.append(j)
    if len(set(win)) != k + 1:
        return None
    m_ = len(win)
    # 局部中心偏移（周期绕回按相邻步长走，避免接缝处用绝对坐标错位）
    soff = {0: sp.Integer(0)}
    hi = k - lo
    for d in range(0, hi):
        j1 = (i + d) % n if periodic else i + d
        j2 = (i + d + 1) % n if periodic else i + d + 1
        soff[d + 1] = soff[d] + (widths[j1] + widths[j2]) / 2
    for d in range(0, lo):
        j1 = (i - d) % n if periodic else i - d
        j2 = (i - d - 1) % n if periodic else i - d - 1
        soff[-(d + 1)] = soff[-d] - (widths[j1] + widths[j2]) / 2
    V = sp.zeros(m_, k + 1)
    for wi, w in enumerate(win):
        hw = widths[w]
        sw = soff[wi - lo]      # 该窗口元的局部中心偏移
        for m in range(k + 1):
            s = 0
            for t in range(0, m + 1):
                if t % 2 == 0:
                    s += sp.binomial(m, t) * sw**(m - t) * hw**(t + 1) / (sp.Integer(2)**t * (t + 1))
            V[wi, m] = s / hw
    Vinv = V.inv()
    D = [dict() for _ in range(k + 1)]
    for wi, w in enumerate(win):
        for r in range(k + 1):
            c = sp.factorial(r) * Vinv[r, wi]
            if c != 0:
                D[r][w] = D[r].get(w, sp.Integer(0)) + c
    return D

def covered_cells(widths, xs, k, periodic):
    return [i for i in range(len(widths)) if dr_coefs(widths, xs, k, i, periodic) is not None]

def energy_matrix_1d(widths, xs, k, periodic, cells=None):
    """a_k(u,v) = Σ_i Σ_{m<k} h_i^{2m+1}/(2^{2m}(2m+1)!) Σ_l C(2m,l) D_{l+1}u D_{2m-l+1}v"""
    n = len(widths)
    if cells is None:
        cells = covered_cells(widths, xs, k, periodic)
    cache = {i: dr_coefs(widths, xs, k, i, periodic) for i in cells}
    K = sp.zeros(n, n)
    for i in cells:
        D, h = cache[i], widths[i]
        for m in range(0, k):
            base = h**(2*m+1) / (sp.Integer(2)**(2*m) * sp.factorial(2*m + 1))
            for l in range(0, 2*m + 1):
                c = base * sp.binomial(2*m, l)
                if c == 0:
                    continue
                Da = D[l + 1] if l + 1 <= k else {}
                Db = D[2*m - l + 1] if 2*m - l + 1 <= k else {}
                if not Da or not Db:
                    continue
                for p, cp in Da.items():
                    for q, cq in Db.items():
                        K[p, q] += c * cp * cq
    return sp.simplify(K), cache

def mass_matrix_1d(widths, xs, k, periodic, cells=None):
    """M(u,v) = Σ_c ∫_{cell c} rec_u rec_v（同一矩求积，m ≤ k）；D_0 = 重构值泛函"""
    n = len(widths)
    if cells is None:
        cells = covered_cells(widths, xs, k, periodic)
    cache = {i: dr_coefs(widths, xs, k, i, periodic) for i in cells}
    M = sp.zeros(n, n)
    for i in cells:
        D, h = cache[i], widths[i]
        for m in range(0, k + 1):
            base = h**(2*m + 1) / (sp.Integer(2)**(2*m) * sp.factorial(2*m + 1))
            for l in range(0, 2*m + 1):
                if l > k or 2*m - l > k:
                    continue
                c = base * sp.binomial(2*m, l)
                if c == 0:
                    continue
                Da = D[l] if l <= k else {}
                Db = D[2*m - l] if 2*m - l <= k else {}
                if not Da or not Db:
                    continue
                for p, cp in Da.items():
                    for q, cq in Db.items():
                        M[p, q] += c * cp * cq
    return sp.simplify(M), cache

def face_grad_1d(n, periodic):
    """G: cells → faces；z_i = u_{i+1} − u_i（周期含绕回面）。非周期：n−1 个内部面。"""
    if periodic:
        G = sp.zeros(n, n)
        for i in range(n):
            G[i, i] = -1
            G[i, (i + 1) % n] = 1
    else:
        G = sp.zeros(n - 1, n)
        for i in range(n - 1):
            G[i, i] = -1
            G[i, i + 1] = 1
    return G

def cum_anti(n, periodic):
    """C: r → φ (φ_i = Σ_{j>i} r_j)。周期要求 Σr=0；此时 r = G^T φ 自动成立（φ_{i-1} − φ_i = r_i）。"""
    C = sp.zeros(n, n)
    for i in range(n):
        for j in range(i + 1, n):
            C[i, j] = 1
    return C

# ============================================================
# G1：P1 面局部分解（精确恒等）
# ============================================================
def g1_identity_1d(tag, widths, xs, k, periodic, spec_flux=False):
    n = len(widths)
    K, _ = energy_matrix_1d(widths, xs, k, periodic)
    Aform = K                                   # E(u,v) = u^T Aform v
    Grad = 2 * Aform                            # r = ∇E = 2 Aform u
    G = face_grad_1d(n, periodic)
    if periodic:
        C = cum_anti(n, periodic)
        Phi = C * Grad                          # φ = ∂E/∂z 的矩阵（telescoping 反导）
    else:
        # φ_i = Σ_{j>i} r_j（内部面）；边界面单侧项 φ_{-1}=φ_{n-1}=0
        C = sp.zeros(n - 1, n)
        for i in range(n - 1):
            for j in range(i + 1, n):
                C[i, j] = 1
        Phi = C * Grad
    # 核心恒等：r = G^T φ
    resid = G.T * Phi - Grad
    ok = all(resid[p, q] == 0 for p in range(n) for q in range(n))
    # 行和（移位不变性）：Σr = 0
    rsum = [sum(Grad[i, q] for i in range(n)) for q in range(n)]
    rsum_ok = all(x == 0 for x in rsum)
    # 面局部性：φ 面泛函支撑半径
    radius = 0
    nf = n if periodic else n - 1
    for i in range(nf):
        for q in range(n):
            if Phi[i, q] != 0:
                d = abs(q - i)
                if periodic:
                    d = min(d, n - d)
                radius = max(radius, d)
    row("G1", "P1-face-decomposition", tag, "r − G^Tφ = 0（精确）", f"ok={ok}", "must-be-True", "green" if ok else "red")
    row("G1", "P1-shift-invariance", tag, "Σ_i r_i = 0（精确）", f"ok={rsum_ok}", "must-be-True", "green" if rsum_ok else "red")
    row("G1", "P1-face-locality", tag, "φ 面泛函支撑半径", radius, f"<= {k+2}", "green" if radius <= k + 2 else "red")
    if spec_flux:
        # spec fluxRule（k=2 等距）：F_{i+1/2} = (u_{i-1} − u_{i+2})/(6h) + (u_i − u_{i+1})/(2h)
        h = widths[0]
        assert all(widths[q] == h for q in range(n)) and periodic
        F = sp.zeros(n, n)
        for i in range(n):
            F[i, (i - 1) % n] += sp.Rational(1, 6) / h
            F[i, (i + 2) % n] -= sp.Rational(1, 6) / h
            F[i, i] += sp.Rational(1, 2) / h
            F[i, (i + 1) % n] -= sp.Rational(1, 2) / h
        # (a) 分解恒等：D^T(2F_spec) = r（合同方向 D^TF = F_{i+1/2} − F_{i-1/2}）
        resid = sp.zeros(n, n)
        for q in range(n):
            for i in range(n):
                resid[i, q] = 2*(F[i, q] - F[(i - 1) % n, q]) - Grad[i, q]
        eq_dec = all(resid[p, q] == 0 for p in range(n) for q in range(n))
        row("G1", "spec-fluxRule-decomposition", tag, "D^T(2F_spec) − r = 0（精确）", f"ok={eq_dec}",
            "must-be-True", "green" if eq_dec else "red")
        # (b) 归一化：φ=∂E/∂z 与 F_spec 的关系（模规范常数：全体面加同一 u-泛函）
        S = Phi + 2*F                       # 期望：所有行相等 ⇒ φ = −2F + 规范
        gauge_ok = all(S[p, q] == S[0, q] for p in range(n) for q in range(n))
        literal_ok = all((Phi - F)[p, q] == 0 for p in range(n) for q in range(n))
        if gauge_ok and not literal_ok:
            row("G1", "spec-fluxRule-normalization", tag, "φ=∂E/∂z vs F_spec（模规范）",
                "φ = −2·F_spec + 规范常数（精确）；spec 字面『F = ∂E/∂u』差因子 −2",
                "φ = F_spec（字面）", "red")
        elif literal_ok:
            row("G1", "spec-fluxRule-normalization", tag, "φ vs F_spec", "φ = F_spec（字面）", "φ = F_spec", "green")
        else:
            row("G1", "spec-fluxRule-normalization", tag, "φ vs F_spec 模规范", f"gauge_ok={gauge_ok}",
                "gauge_ok", "red")
    return Phi, Grad, G

def run_g1():
    global _cur_log
    _cur_log = open(os.path.join(LOGD, "g1.log"), "w")
    log("=== G1：P1 面局部分解（sympy 精确有理） ===")
    # 1D k=2 均匀周期
    n = 6
    w = [sp.Integer(1)] * n
    x = [sp.Integer(i) for i in range(n)]
    g1_identity_1d("1D k=2 uniform periodic n=6", w, x, 2, True, spec_flux=True)
    # 1D k=2 非等距（有理宽度）周期
    w2 = [sp.Integer(v) for v in (1, 2, 1, 3, 2, 1)]
    x2, acc = [], sp.Integer(0)
    for h in w2:
        x2.append(acc + h / 2); acc += h
    g1_identity_1d("1D k=2 nonuniform periodic (1,2,1,3,2,1)", w2, x2, 2, True)
    # 1D k=3 均匀周期（窗口 i-1..i+2）
    g1_identity_1d("1D k=3 uniform periodic n=7", [sp.Integer(1)]*7, [sp.Integer(i) for i in range(7)], 3, True)
    # 1D k=2 非周期边界补丁（覆盖胞 1..n-2；边界面单侧项）
    n = 7
    w3 = [sp.Integer(1)] * n
    x3 = [sp.Integer(i) for i in range(n)]
    Phi, Grad, G = g1_identity_1d("1D k=2 nonperiodic n=7 (Dirichlet/Neumann patch)", w3, x3, 2, False)
    # 打印边界面单侧项结构
    log("  边界面单侧项：r_0 = φ_0（仅面 1/2 单侧），r_{n-1} = −φ_{n-2}；φ 末端值：")
    log(f"    φ_0 = {list(Phi[0, :])}")
    log(f"    φ_{{n-2}} = {list(Phi[Phi.rows-1, :])}")

    # ---- 2D 张量网格 ----
    log("--- 2D 张量网格 ---")
    def g1_2d(tag, wx, wy, k, spec_flux=False):
        nx, ny = len(wx), len(wy)
        xs = []; acc = sp.Integer(0)
        for h in wx: xs.append(acc + h / 2); acc += h
        ys = []; acc = sp.Integer(0)
        for h in wy: ys.append(acc + h / 2); acc += h
        Kx, _ = energy_matrix_1d(wx, xs, k, True)
        Ky, _ = energy_matrix_1d(wy, ys, k, True)
        Mx, _ = mass_matrix_1d(wx, xs, k, True)
        My, _ = mass_matrix_1d(wy, ys, k, True)
        N = nx * ny
        Kron = sp.kronecker_product
        Aform = Kron(Kx, My) + Kron(Mx, Ky)      # vec(i,j)=i*ny+j
        Grad = 2 * Aform
        Gx = Kron(face_grad_1d(nx, True), sp.eye(ny))
        Gy = Kron(sp.eye(nx), face_grad_1d(ny, True))
        Cx = Kron(cum_anti(nx, True), sp.eye(ny))
        Cy = Kron(sp.eye(nx), cum_anti(ny, True))
        Rx = Kron(Kx, My) * 2                      # r 的 x 部分
        Ry = Kron(Mx, Ky) * 2
        Phix = Cx * Rx
        Phiy = Cy * Ry
        resid = Gx.T * Phix + Gy.T * Phiy - Grad
        ok = all(resid[p, q] == 0 for p in range(N) for q in range(N))
        row("G1", "P1-face-decomposition-2D", tag, "r − (Gx^Tφx+Gy^Tφy) = 0（精确）", f"ok={ok}", "must-be-True",
            "green" if ok else "red")
        # 面局部性
        radius = 0
        for i in range(nx):
            for j in range(ny):
                fidx = i * ny + j
                for q in range(N):
                    for Ph in (Phix, Phiy):
                        if Ph[fidx, q] != 0:
                            qi, qj = q // ny, q % ny
                            dx = min(abs(qi - i), nx - abs(qi - i))
                            dy = min(abs(qj - j), ny - abs(qj - j))
                            radius = max(radius, max(dx, dy))
        row("G1", "P1-face-locality-2D", tag, "φ 面泛函支撑半径（逐向）", radius, f"<= {k+2}",
            "green" if radius <= k + 2 else "red")
        if spec_flux:
            assert k == 2
            hx, hy = wx[0], wy[0]
            F1 = sp.zeros(nx, nx)       # 1D 通量映射（面 i ← 胞系数），F = F1 u
            for i in range(nx):
                F1[i, (i - 1) % nx] += sp.Rational(1, 6) / hx
                F1[i, (i + 2) % nx] -= sp.Rational(1, 6) / hx
                F1[i, i] += sp.Rational(1, 2) / hx
                F1[i, (i + 1) % nx] -= sp.Rational(1, 2) / hx
            F2 = sp.zeros(ny, ny)
            for j in range(ny):
                F2[j, (j - 1) % ny] += sp.Rational(1, 6) / hy
                F2[j, (j + 2) % ny] -= sp.Rational(1, 6) / hy
                F2[j, j] += sp.Rational(1, 2) / hy
                F2[j, (j + 1) % ny] -= sp.Rational(1, 2) / hy
            Fx_spec = Kron(F1, My)     # F^x_{i+1/2,j} = Σ_{j'} M^y_{jj'} F1d(row_{j'})
            Fy_spec = Kron(Mx, F2)
            # (a) 分解恒等：(Gx^T Fx + Gy^T Fy) 取负号 = r（合同方向 F_{i+1/2} − F_{i-1/2}）
            # 直接验证：r_i = Fx_i − Fx_{i-1} + Fy_j − Fy_{j-1}（按分量构造残差）
            R = 2*Fx_spec + 2*Fy_spec
            resid = sp.zeros(N, N)
            Ix = sp.eye(nx); Iy = sp.eye(ny)
            Dx = Kron(face_grad_1d(nx, True), Iy)   # (Dx z)_idx = z_{i} − z_{i-1} 按 G^T 约定
            Dy = Kron(Ix, face_grad_1d(ny, True))
            # 合同方向散度：DF = −G^T F
            dec = -(Dx.T * (2*Fx_spec) + Dy.T * (2*Fy_spec)) - Grad
            eq_dec = all(dec[p, q] == 0 for p in range(N) for q in range(N))
            row("G1", "spec-fluxRule-decomposition", tag, "D^T(2F_spec) − r = 0（精确，x/y 合成）", f"ok={eq_dec}",
                "must-be-True", "green" if eq_dec else "red")
            # (b) 归一化模规范：φ = −2F + 规范（x 面规范 = 每 j 行同加一 u-泛函；y 面同理）
            Sx = Phix + 2*Fx_spec; Sy = Phiy + 2*Fy_spec
            def gauge_ok(S, fixed_j):
                return all(S[p, q] == S[fixed_j, q] for p in range(N) for q in range(N))
            okx = True
            for j in range(ny):
                for i in range(nx):
                    if not all(Sx[i*ny + j, q] == Sx[j, q] for q in range(N)):
                        okx = False
            oky = True
            for i in range(nx):
                for j in range(ny):
                    if not all(Sy[i*ny + j, q] == Sy[i*ny, q] for q in range(N)):
                        oky = False
            gauge_ok = okx and oky
            literal_ok = all((Phix - Fx_spec)[p, q] == 0 for p in range(N) for q in range(N))
            if gauge_ok and not literal_ok:
                row("G1", "spec-fluxRule-normalization", tag, "φ vs F_spec（x/y 两向，模规范）",
                    "φ = −2·F_spec + 规范常数（精确）；spec 字面『F = ∂E/∂u』差因子 −2",
                    "φ = F_spec（字面）", "red")
            elif literal_ok:
                row("G1", "spec-fluxRule-normalization", tag, "φ vs F_spec", "φ = F_spec（字面）", "φ = F_spec", "green")
            else:
                row("G1", "spec-fluxRule-normalization", tag, "φ vs F_spec 模规范", f"gauge_ok={gauge_ok}",
                    "gauge_ok", "red")
        return Aform

    wx = [sp.Integer(1)] * 3; wy = [sp.Integer(1)] * 3
    g1_2d("2D k=2 uniform periodic 3x3", wx, wy, 2, spec_flux=True)
    wx = [sp.Integer(v) for v in (1, 2, 1)]; wy = [sp.Integer(v) for v in (2, 1, 1)]
    g1_2d("2D k=2 nonuniform periodic 3x3", wx, wy, 2)
    wx = [sp.Integer(1)] * 4; wy = [sp.Integer(1)] * 5
    g1_2d("2D k=3 uniform periodic 4x5", wx, wy, 3)

    # G1 变异：spec 通量系数改坏（u_{i-1} 系数 1/6 → 1/5），断言必须见红
    log("--- G1 变异（通量系数 1/6→1/5）：r − G^T(2F_bad) ≠ 0 必须红 ---")
    n = 6; h = sp.Integer(1)
    w = [h]*n; x = [sp.Integer(i) for i in range(n)]
    K, _ = energy_matrix_1d(w, x, 2, True)
    Grad = 2*K
    Fbad = sp.zeros(n, n)
    for i in range(n):
        Fbad[i, (i-1) % n] += sp.Rational(1, 5)/h
        Fbad[i, (i+2) % n] -= sp.Rational(1, 6)/h
        Fbad[i, i] += sp.Rational(1, 2)/h
        Fbad[i, (i+1) % n] -= sp.Rational(1, 2)/h
    G = face_grad_1d(n, True)
    resid = G.T * (2*Fbad) - Grad
    bad = sum(1 for p in range(n) for q in range(n) if resid[p, q] != 0)
    row("G4", "M0-P1-flux-mutation", "1D k=2 系数 1/6→1/5", "r − G^T(2F_bad) 非零元个数", bad, "> 0（必须见红）",
        "red" if bad > 0 else "green")
    dump_csv()
    _cur_log.close(); _cur_log = None
    log(f"G1 完成，findings.csv 已写。")

# ============================================================
# F4：1D 退化对照（逐位还原 op1-hunt §2.3 反例 B / §3 格式 D）
# ============================================================
def run_f4():
    global _cur_log
    _cur_log = open(os.path.join(LOGD, "f4.log"), "w")
    log("=== F4：1D 退化对照（张量机制逐位还原反例 B 与格式 D）===")
    # 反例 B（k=2 等距闭式）：a(u,v) = Σ [ (u_{i+1}−u_{i−1})(v_{i+1}−v_{i−1})/(4h) + δ²u δ²v/(12h) ]
    n = 6; h = sp.Rational(3, 2)
    w = [h]*n; x = [h*i for i in range(n)]
    K, _ = energy_matrix_1d(w, x, 2, True)
    # 字面闭式矩阵
    Klit = sp.zeros(n, n)
    for i in range(n):
        # 宽差系数向量：u_{i+1} − u_{i−1}
        wd = sp.zeros(n, 1); wd[(i+1) % n, 0] = 1; wd[(i-1) % n, 0] = -1
        cu = sp.zeros(n, 1); cu[(i+1) % n, 0] = 1; cu[i, 0] = -2; cu[(i-1) % n, 0] = 1
        Klit += wd*wd.T/(4*h) + cu*cu.T/(12*h)
    same = all(K[p, q] == Klit[p, q] for p in range(n) for q in range(n))
    row("F4", "F4-counterexampleB-reproduce", f"1D k=2 等距 h={h} n={n}", "张量机制 K == 反例 B 闭式 K（逐位）",
        f"ok={same}", "must-be-True", "green" if same else "red")
    # 格式 D（非等距）：Σ_i [ h_i P_i P_i + (h_i³/12) κ_i κ_i ]，P/κ 由三窗重构解出
    w = [sp.Rational(1), sp.Rational(3,2), sp.Rational(2), sp.Rational(1,2), sp.Rational(5,2), sp.Rational(1)]
    xs = []; acc = sp.Integer(0)
    for hh in w: xs.append(acc + hh/2); acc += hh
    n = len(w)
    K2, cache = energy_matrix_1d(w, xs, 2, False)   # 覆盖胞 1..n-2
    Kd = sp.zeros(n, n)
    for i in range(1, n-1):
        D = dr_coefs(w, xs, 2, i, False)
        P, kap = D[1], D[2]
        hi = w[i]
        for p_, cp in P.items():
            for q_, cq in P.items():
                Kd[p_, q_] += hi*cp*cq
        for p_, cp in kap.items():
            for q_, cq in kap.items():
                Kd[p_, q_] += hi**3*cp*cq/12
    same2 = all(K2[p, q] == Kd[p, q] for p in range(n) for q in range(n))
    row("F4", "F4-formatD-reproduce", f"1D k=2 非等距 n={n}（覆盖胞 1..{n-2}）",
        "张量机制 K == 格式 D 闭式 K（逐位）", f"ok={same2}", "must-be-True", "green" if same2 else "red")
    dump_csv()
    _cur_log.close(); _cur_log = None
    log("F4 完成。")


# ============================================================
# G2：P2 核/谱
# ============================================================
import numpy as np
import scipy.linalg as sla

def mats_np(widths, k, periodic):
    """float 版 1D 能量阵 K 与质量阵 M（同一公式）"""
    n = len(widths)
    K = np.zeros((n, n)); M = np.zeros((n, n))
    for i in range(n):
        D = dr_coefs(widths, None, k, i, periodic)
        if D is None:
            continue
        h = float(widths[i])
        Df = [{w: float(c) for w, c in dr.items()} for dr in D]
        for m in range(0, k):
            base = h**(2*m + 1) / (2**(2*m) * math.factorial(2*m + 1))
            for l in range(0, 2*m + 1):
                c = base * math.comb(2*m, l)
                Da = Df[l + 1] if l + 1 <= k else {}
                Db = Df[2*m - l + 1] if 2*m - l + 1 <= k else {}
                for p, cp in Da.items():
                    for q, cq in Db.items():
                        K[p, q] += c * cp * cq
        for m in range(0, k + 1):
            base = h**(2*m + 1) / (2**(2*m) * math.factorial(2*m + 1))
            for l in range(0, 2*m + 1):
                if l > k or 2*m - l > k:
                    continue
                c = base * math.comb(2*m, l)
                for p, cp in Df[l].items():
                    for q, cq in Df[2*m - l].items():
                        M[p, q] += c * cp * cq
    return K, M

def stiff_1d_np(widths, periodic):
    """TPFA 刚度：Σ_faces (Δu)²/d_face"""
    n = len(widths)
    S = np.zeros((n, n))
    nf = n if periodic else n - 1
    for i in range(nf):
        j = (i + 1) % n
        d = (float(widths[i]) + float(widths[j])) / 2
        S[i, i] += 1/d; S[j, j] += 1/d; S[i, j] -= 1/d; S[j, i] -= 1/d
    return S

def gref_1d_np(widths, periodic):
    return np.diag([float(h) for h in widths]) + stiff_1d_np(widths, periodic)

def gref_2d_np(wx, wy, periodic):
    Mx = np.diag([float(h) for h in wx]); My = np.diag([float(h) for h in wy])
    return np.kron(Mx, My) + np.kron(stiff_1d_np(wx, periodic), My) + np.kron(Mx, stiff_1d_np(wy, periodic))

def gen_eig_stats(A, Gref, vols):
    w = vols / np.linalg.norm(vols)
    Z = sla.null_space(w.reshape(1, -1))
    Az = Z.T @ A @ Z; Gz = Z.T @ Gref @ Z
    ev = sla.eigh(Az, Gz, eigvals_only=True)
    return float(ev.min()), float(ev.max())

def psd_certificate_1d(widths, xs, k, periodic, is_mass=False):
    """精确验证（能量）K == Σ L^T H L 或（质量）M == Σ Q^T H̃ Q；H = 区间单项式 Gram（精确 PD）"""
    n = len(widths)
    if is_mass:
        A, cache = mass_matrix_1d(widths, xs, k, periodic)
        rmax = k + 1          # D_0..D_k
    else:
        A, cache = energy_matrix_1d(widths, xs, k, periodic)
        rmax = k              # D_1..D_k（rec' 系数）
    cert = sp.zeros(n, n)
    min_eig_H = None
    for i, D in cache.items():
        h = widths[i]
        r0 = 0 if is_mass else 1
        L = sp.zeros(rmax, n)
        for a in range(rmax):
            r = a + r0
            fac = sp.factorial(a)
            for q, c in D[r].items():
                L[a, q] += c / fac
        H = sp.zeros(rmax, rmax)
        for a in range(rmax):
            for b in range(rmax):
                # ∫_{−h/2}^{h/2} s^{a+b} ds：奇数矩 = 0
                H[a, b] = 0 if (a + b) % 2 == 1 else h**(a + b + 1) / (sp.Integer(2)**(a + b) * (a + b + 1))
        cert += L.T * H * L
        Hev = np.linalg.eigvalsh(np.array(H.tolist(), dtype=float))
        m = float(Hev.min())
        min_eig_H = m if min_eig_H is None else min(min_eig_H, m)
    ident = all(cert[p, q] == A[p, q] for p in range(n) for q in range(n))
    return ident, min_eig_H

def run_g2():
    global _cur_log
    _cur_log = open(os.path.join(LOGD, "g2.log"), "w")
    log("=== G2：P2 核/谱（精确秩/核 + 广义特征值）===")
    # ---- 精确部分：最小 patch ----
    cases = [
        ("1D k=2 uniform periodic n=5", [sp.Integer(1)]*5, 2, True),
        ("1D k=2 nonuniform periodic (1,2,1,3,2,1)", [sp.Integer(v) for v in (1,2,1,3,2,1)], 2, True),
        ("1D k=3 uniform periodic n=7", [sp.Integer(1)]*7, 3, True),
    ]
    for tag, w, k, per in cases:
        n = len(w)
        x = [sp.Integer(0)]*n
        K, _ = energy_matrix_1d(w, x, k, per)
        rk = K.rank()
        ns = K.nullspace()
        ker_const = (len(ns) == 1 and all(ns[0][q] == ns[0][0] for q in range(n)) and ns[0][0] != 0)
        row("G2", "P2-kernel", tag, "dim ker A", len(ns), "= 1（常数核）", "green" if ker_const else "red")
        row("G2", "P2-rank", tag, "rank A", rk, f"= {n-1}", "green" if rk == n - 1 else "red")
        idE, mE = psd_certificate_1d(w, x, k, per, is_mass=False)
        idM, mM = psd_certificate_1d(w, x, k, per, is_mass=True)
        row("G2", "P2-PSD-certificate", tag, "A == Σ L^T H L（精确）+ H 精确 PD", f"energy:{idE}, mass:{idM}, minEigH={min(mE,mM):.3e}",
            "identity True + minEigH > 0", "green" if (idE and idM and min(mE, mM) > 0) else "red")
    # 2D 精确核（张量和）
    for tag, wx, wy, k in [
        ("2D k=2 uniform periodic 3x3", [sp.Integer(1)]*3, [sp.Integer(1)]*3, 2),
        ("2D k=3 uniform periodic 4x5", [sp.Integer(1)]*4, [sp.Integer(1)]*5, 3),
    ]:
        nx, ny = len(wx), len(wy)
        xdummy = [sp.Integer(0)]*nx; ydummy = [sp.Integer(0)]*ny
        Kx, _ = energy_matrix_1d(wx, xdummy, k, True)
        Ky, _ = energy_matrix_1d(wy, ydummy, k, True)
        Mx, _ = mass_matrix_1d(wx, xdummy, k, True)
        My, _ = mass_matrix_1d(wy, ydummy, k, True)
        A = sp.kronecker_product(Kx, My) + sp.kronecker_product(Mx, Ky)
        N = nx * ny
        ns = A.nullspace()
        ker_const = (len(ns) == 1 and all(ns[0][q] == ns[0][0] for q in range(N)) and ns[0][0] != 0)
        row("G2", "P2-kernel-2D", tag, "dim ker A（张量和）", len(ns), "= 1（常数核）", "green" if ker_const else "red")
        # ker G = 常数（有向面变量图）
        Gx = sp.kronecker_product(face_grad_1d(nx, True), sp.eye(ny))
        Gy = sp.kronecker_product(sp.eye(nx), face_grad_1d(ny, True))
        Gfull = Gx.col_join(Gy)
        nsg = Gfull.nullspace()
        ker_g = (len(nsg) == 1 and all(nsg[0][q] == nsg[0][0] for q in range(N)))
        row("G2", "P2-kernel-G", tag, "dim ker G_h", len(nsg), "= 1（常数）且 ker A = ker G",
            "green" if (ker_g and ker_const) else "red")

    # ---- 数值谱：均匀稳定 = 广义特征值（对参考离散 H1/Gram）下界 h 一致 ----
    log("--- 广义特征值（零均值商空间；G_ref = 质量 + TPFA 刚度）---")
    import random
    def lognormal(n, seed):
        rng = np.random.default_rng(seed)
        w = np.exp(rng.normal(0, 0.3, n))
        return w / w.sum()
    spec_results = {}
    for fam in ["1D", "2D"]:
        for k in [2, 3]:
            for mesh in ["uniform", "lognormal"]:
                seq = []
                ns_list = [8, 16, 32, 64] if fam == "1D" else [6, 8, 12, 16]
                for n in ns_list:
                    if fam == "1D":
                        # 固定域 [0,1]：h = 1/n；均匀稳定 = λ_min 在 h→0 下界一致
                        wx = np.ones(n) / n if mesh == "uniform" else lognormal(n, 42) / 1.0
                        if mesh == "lognormal":
                            wx = wx / wx.sum()
                        K, M = mats_np(list(wx), k, True)
                        A = K
                        Gref = gref_1d_np(list(wx), True)
                        vols = wx.copy()
                    else:
                        wx = np.ones(n) / n if mesh == "uniform" else lognormal(n, 42)
                        wy = np.ones(n) / n if mesh == "uniform" else lognormal(n, 43)
                        wx = wx / wx.sum(); wy = wy / wy.sum()
                        Kx, Mx = mats_np(list(wx), k, True)
                        Ky, My = mats_np(list(wy), k, True)
                        A = np.kron(Kx, My) + np.kron(Mx, Ky)
                        Gref = gref_2d_np(list(wx), list(wy), True)
                        vols = np.kron(wx, wy)
                    lmin, lmax = gen_eig_stats(A, Gref, vols)
                    bare = float(np.linalg.eigvalsh(A).min())   # 旁记：禁用的裸欧氏 λ_min
                    seq.append((n, lmin, lmax, bare))
                key = f"{fam} k={k} {mesh}"
                spec_results[key] = seq
                mins = [s[1] for s in seq]
                green = (min(mins) > 1e-3) and (mins[-1] >= 0.5 * mins[0])
                row("G2", "P2-uniform-stability", key, "广义 λ_min 序列（h 加倍）",
                    " → ".join(f"{m:.4f}" for m in mins), "下界 h 一致：min>1e-3 且末层≥0.5×首层",
                    "green" if green else "red")
                row("G2", "P2-PSD-spectrum", key, "广义 λ_min / λ_max", f"λ_min={mins[0]:.4f}..{mins[-1]:.4f}, λ_max={seq[-1][2]:.4f}",
                    "λ_min ≥ 0（PSD）；零均值商空间 λ_min>0（SPD）",
                    "green" if min(mins) > 1e-3 else "red")
                row("G2", "P2-bare-euclidean-side", key, "旁记：裸欧氏 λ_min(A)（禁用口径，仅示范）",
                    " → ".join(f"{s[3]:.2e}" for s in seq), "（不作判据）", "n.a.")
    json.dump({k: [[float(x) for x in s] for s in v] for k, v in spec_results.items()},
              open(os.path.join(HERE, "logs", "g2-spectra.json"), "w"), indent=1)
    dump_csv()
    _cur_log.close(); _cur_log = None
    log("G2 完成。")



# ============================================================
# G3：P3/P4 逐项
# ============================================================
def cell_edges(widths):
    e = [sp.Integer(0)]
    for h in widths:
        e.append(e[-1] + h)
    return e

def mono_int(a, xl, xr):
    """∫ x^a dx over [xl,xr]（精确）"""
    return (xr**(a + 1) - xl**(a + 1)) / sp.Integer(a + 1)

def run_g3_repro():
    global _cur_log
    _cur_log = open(os.path.join(LOGD, "g3-repro.log"), "w")
    log("=== G3-A：复现/双线性能量精确（完整单项式基，精确有理，覆盖区逐单元）===")
    # 1D：k=2 与 k=3，非等距有理宽度
    for k, wdt in [(2, (1, 2, 1, 3, 2, 1, 2, 2)), (3, (1, 2, 1, 3, 2, 1, 2))]:
        widths = [sp.Integer(v) for v in wdt]
        n = len(widths); edges = cell_edges(widths)
        xs = [(edges[i] + edges[i+1]) / 2 for i in range(n)]
        K, cache = energy_matrix_1d(widths, xs, k, False)
        cov = sorted(cache.keys())
        worst = 0; bad = 0
        for a in range(k + 1):
            for b in range(k + 1):
                u = sp.Matrix([mono_int(a, edges[i], edges[i+1]) / widths[i] for i in range(n)])
                v = sp.Matrix([mono_int(b, edges[i], edges[i+1]) / widths[i] for i in range(n)])
                E = (u.T * K * v)[0]
                ex = sum(sp.Integer(0) if (a == 0 or b == 0) else
                         a * b * mono_int(a + b - 2, edges[i], edges[i+1]) for i in cov)
                gap = sp.simplify(E - ex)
                if gap != 0:
                    bad += 1
                    worst = max(worst, abs(float(gap)))
        row("G3", "P3-reproduction-monomials", f"1D k={k} 非等距 n={n}（{len(cov)} 覆盖胞，{(k+1)**2} 单项式对）",
            "max|E(p̄,q̄) − Σ∫p'q'|（精确）", f"bad_pairs={bad}, worst={worst}", "0（精确恒等）",
            "green" if bad == 0 else "red")
    # 2D：k=2 与 k=3，非等距有理张量网格
    for k, wxv, wyv in [(2, (1, 2, 1, 3, 2), (2, 1, 3, 1, 2)), (3, (1, 2, 1, 3, 2, 1), (2, 1, 3, 1, 2, 1))]:
        wx = [sp.Integer(v) for v in wxv]; wy = [sp.Integer(v) for v in wyv]
        nx, ny = len(wx), len(wy)
        ex_ = cell_edges(wx); ey_ = cell_edges(wy)
        xsg = [(ex_[i] + ex_[i+1]) / 2 for i in range(nx)]
        ysg = [(ey_[j] + ey_[j+1]) / 2 for j in range(ny)]
        Kx, cx = energy_matrix_1d(wx, xsg, k, False)
        Ky, cy = energy_matrix_1d(wy, ysg, k, False)
        Mx, _ = mass_matrix_1d(wx, xsg, k, False)
        My, _ = mass_matrix_1d(wy, ysg, k, False)
        A = sp.kronecker_product(Kx, My) + sp.kronecker_product(Mx, Ky)
        covx = sorted(cx.keys()); covy = sorted(cy.keys())
        def avgvec(widths, edges, deg):
            return sp.Matrix([mono_int(deg, edges[t], edges[t+1]) / widths[t] for t in range(len(widths))])
        worst = 0; bad = 0; npairs = 0
        mons = [(a, b) for a in range(k + 1) for b in range(k + 1)]
        for (a, b) in mons:
            ux = avgvec(wx, ex_, a); uy = avgvec(wy, ey_, b)
            u = sp.kronecker_product(ux, uy)     # u[(i*ny+j)] = ux_i uy_j
            for (c, d) in mons:
                npairs += 1
                vx = avgvec(wx, ex_, c); vy = avgvec(wy, ey_, d)
                v = sp.kronecker_product(vx, vy)
                E = (u.T * A * v)[0]
                ex = sp.Integer(0)
                for i in covx:
                    for j in covy:
                        tx = sp.Integer(0); ty = sp.Integer(0)
                        if a > 0 and c > 0:
                            tx = a * c * mono_int(a + c - 2, ex_[i], ex_[i+1]) * mono_int(b + d, ey_[j], ey_[j+1])
                        if b > 0 and d > 0:
                            ty = b * d * mono_int(a + c, ex_[i], ex_[i+1]) * mono_int(b + d - 2, ey_[j], ey_[j+1])
                        ex += tx + ty
                gap = sp.simplify(E - ex)
                if gap != 0:
                    bad += 1
                    worst = max(worst, abs(float(gap)))
        row("G3", "P3-reproduction-monomials-2D", f"2D k={k} 非等距 {nx}x{ny}（覆盖 {len(covx)}x{len(covy)}，{npairs} 单项式对）",
            "max|E(p̄,q̄) − Σ∫∇p·∇q|（精确）", f"bad_pairs={bad}, worst={worst}", "0（精确恒等）",
            "green" if bad == 0 else "red")
    # F1 浮点随机：≥5×5 非等距 lognormal，随机 Q₂ 场对
    rng = np.random.default_rng(7)
    nx = ny = 6
    wx = np.exp(rng.normal(0, 0.3, nx)); wx *= 1.0
    wy = np.exp(rng.normal(0, 0.3, ny))
    Kx, Mx = mats_np(list(wx), 2, False)
    Ky, My = mats_np(list(wy), 2, False)
    A = np.kron(Kx, My) + np.kron(Mx, Ky)
    ex_ = np.concatenate([[0], np.cumsum(wx)]); ey_ = np.concatenate([[0], np.cumsum(wy)])
    def avgv(widths, edges, deg):
        return np.array([(edges[t+1]**(deg+1) - edges[t]**(deg+1))/(deg+1)/widths[t] for t in range(len(widths))])
    worst = 0.0
    worstrel = 0.0
    for trial in range(20):
        cu = rng.normal(size=(3, 3)); cv = rng.normal(size=(3, 3))
        u = np.zeros(nx*ny); v = np.zeros(nx*ny)
        ex = 0.0
        for a in range(3):
            for b in range(3):
                u += cu[a, b]*np.kron(avgv(wx, ex_, a), avgv(wy, ey_, b))
                v += cv[a, b]*np.kron(avgv(wx, ex_, a), avgv(wy, ey_, b))
        # 简洁实现：
        def MI(deg, xl, xr):
            return 0.0 if deg < 0 else (xr**(deg+1) - xl**(deg+1))/(deg+1)
        ex = 0.0
        for i in range(1, nx-1):
            for j in range(1, ny-1):
                for a in range(3):
                    for b in range(3):
                        for c in range(3):
                            for d in range(3):
                                cf = cu[a, b]*cv[c, d]
                                if a > 0 and c > 0:
                                    ex += cf*a*c*MI(a+c-2, ex_[i], ex_[i+1])*MI(b+d, ey_[j], ey_[j+1])
                                if b > 0 and d > 0:
                                    ex += cf*b*d*MI(a+c, ex_[i], ex_[i+1])*MI(b+d-2, ey_[j], ey_[j+1])
        E = float(u @ A @ v)
        worst = max(worst, abs(E - ex))
        worstrel = max(worstrel, abs(E - ex) / max(1.0, abs(ex)))
    row("G3", "F1-energy-exactness", "2D k=2 lognormal 6x6，20 组随机 Q₂ 场对",
        "max|E(p̄,q̄) − ∫∇p·∇q|（浮点）", f"abs={worst:.3e}, rel={worstrel:.3e}",
        "rel ≤ 1e-11（绝对阈值受浮点尺度限制；精确恒等已由单项式基验证）",
        "green" if worstrel <= 1e-11 else "red")
    dump_csv()
    _cur_log.close(); _cur_log = None
    log("G3-A 完成。")

def deep_rows(widths, xs, k):
    """深内区行：窗口完整落在覆盖胞内的胞（所有触及 i 的窗口胞都在 covered 中）"""
    n = len(widths)
    cov = set(covered_cells(widths, xs, k, False))
    win_of = {}
    for c in cov:
        lo = k // 2
        win_of[c] = [c + d for d in range(-lo, -lo + k + 1)]
    DI = []
    lo = k // 2
    for i in range(n):
        alltouch = [c for c in range(n) if i in [c + d for d in range(-lo, -lo + k + 1)]]
        if alltouch and all(c in cov for c in alltouch):
            DI.append(i)
    return sorted(cov), DI

def run_g3_fluxres():
    global _cur_log
    _cur_log = open(os.path.join(LOGD, "g3-fluxres.log"), "w")
    log("=== G3-B：通量精确 / 残差精确（非周期覆盖区）===")
    log("注：覆盖区截断 ⇒ 边界行不完整；精确性在【深内区行】（窗口完整）判定。")
    log("注：算子通量 F_op = F̂/2（F̂ = ∂E/∂z 合同定向），物理通量 = −p'(face)。")
    for k, wdt, tagpre in [(2, (1, 1, 1, 1, 1, 1), "uniform"),
                           (2, (1, 2, 1, 3, 2, 1), "nonuniform"),
                           (3, (1, 1, 1, 1, 1, 1, 1), "uniform"),
                           (3, (1, 2, 1, 3, 2, 1, 2), "nonuniform")]:
        widths = [sp.Integer(v) for v in wdt]
        n = len(widths); edges = cell_edges(widths)
        xs = [(edges[i] + edges[i + 1]) / 2 for i in range(n)]
        K, cache = energy_matrix_1d(widths, xs, k, False)
        cov, DI = deep_rows(widths, xs, k)
        wR = 0.0; rbad = 0
        worst_rows = {}
        for a in range(1, k + 1):
            u = sp.Matrix([mono_int(a, edges[i], edges[i + 1]) / widths[i] for i in range(n)])
            Aop = K * u
            for i in DI:
                Rex = sp.Integer(0) if a < 2 else -(a * (a - 1) * mono_int(a - 2, edges[i], edges[i + 1]))
                d = abs(float(Aop[i] - Rex))
                if d > wR:
                    wR = d
                if d > 1e-11:
                    rbad += 1
        row("G3", "P3-residual-exact", f"1D k={k} {tagpre} n={n}（深内区 {len(DI)} 胞，单项式 a=1..k）",
            "max|Au − ∫(−p″)|（深内区）", f"{wR:.3e}（非精确胞数 {rbad}）", "≤ 1e-11",
            "green" if rbad == 0 else "red")
        # 边界行缺陷（旁记，量级）
        wB = 0.0
        for a in range(1, k + 1):
            u = sp.Matrix([mono_int(a, edges[i], edges[i + 1]) / widths[i] for i in range(n)])
            Aop = K * u
            for i in cov:
                if i in DI:
                    continue
                Rex = sp.Integer(0) if a < 2 else -(a * (a - 1) * mono_int(a - 2, edges[i], edges[i + 1]))
                wB = max(wB, abs(float(Aop[i] - Rex)))
        row("G3", "P3-boundary-row-defect-side", f"1D k={k} {tagpre} n={n}",
            "旁记：边界覆盖行 max|Au − ∫(−p″)|（截断缺陷）", f"{wB:.3e}", "（不作判据，记账）", "n.a.")
        # 通量：(a) k=2 等距：spec 局部通量公式（面 i：u_{i-1..i+2}）vs −p'(face)
        if k == 2 and tagpre == "uniform":
            h = widths[0]
            wF = 0.0; fbad = 0
            for a in range(1, k + 1):
                u = sp.Matrix([mono_int(a, edges[i], edges[i + 1]) / widths[i] for i in range(n)])
                for i in range(1, n - 2):   # 面 i（胞 i,i+1），需要 u_{i-1..i+2}
                    F = (u[i - 1] - u[i + 2]) / (6 * h) + (u[i] - u[i + 1]) / (2 * h)
                    Fex = -a * edges[i + 1]**(a - 1)
                    d = abs(float(F - Fex))
                    wF = max(wF, d)
                    if d > 1e-11:
                        fbad += 1
            row("G3", "P3-flux-exact", f"1D k=2 uniform n={n}（spec 局部通量公式，面 i=1..n−3）",
                "max|F_spec − (−p′(face))|", f"{wF:.3e}（非精确面数 {fbad}）", "≤ 1e-11",
                "green" if fbad == 0 else "red")
        # 通量：(b) 锚定 telescoping（算子通量 = 残差的路径积分；首面锚定物理值）
        wFa = 0.0; fbad = 0
        for a in range(1, k + 1):
            u = sp.Matrix([mono_int(a, edges[i], edges[i + 1]) / widths[i] for i in range(n)])
            Aop = K * u
            if not DI:
                continue
            i0f = DI[0]                     # 锚面 = 深内区首胞的左面
            F = -a * edges[i0f]**(a - 1) if a >= 1 else 0   # 锚 = 物理值
            for i in DI:
                F = F + float(Aop[i])       # F(face_{i+1/2}) = F(face_{i-1/2}) + Au_i
                Fex = -a * edges[i + 1]**(a - 1)
                d = abs(F - Fex)
                wFa = max(wFa, d)
                if d > 1e-11:
                    fbad += 1
        row("G3", "P3-flux-via-residual", f"1D k={k} {tagpre} n={n}（锚定 telescoping，深内区）",
            "max|F_op − (−p′(face))|", f"{wFa:.3e}（非精确面数 {fbad}）", "≤ 1e-11",
            "green" if fbad == 0 else "red")
    # 2D
    for k, (wxv, wyv), tagpre in [(2, ((1,) * 6, (1,) * 6), "uniform"),
                                  (2, ((1, 2, 1, 3, 2, 1), (2, 1, 3, 1, 2, 1)), "nonuniform"),
                                  (3, ((1,) * 7, (1,) * 7), "uniform")]:
        wx = [sp.Integer(v) for v in wxv]; wy = [sp.Integer(v) for v in wyv]
        nx, ny = len(wx), len(wy)
        ex_ = cell_edges(wx); ey_ = cell_edges(wy)
        xsg = [(ex_[i] + ex_[i + 1]) / 2 for i in range(nx)]
        ysg = [(ey_[j] + ey_[j + 1]) / 2 for j in range(ny)]
        Kx, cx = energy_matrix_1d(wx, xsg, k, False)
        Ky, cy = energy_matrix_1d(wy, ysg, k, False)
        Mx, _ = mass_matrix_1d(wx, xsg, k, False)
        My, _ = mass_matrix_1d(wy, ysg, k, False)
        A = sp.kronecker_product(Kx, My) + sp.kronecker_product(Mx, Ky)
        covx, DIx = deep_rows(wx, xsg, k)
        covy, DIy = deep_rows(wy, ysg, k)
        def av(widths, edges_, deg):
            return sp.Matrix([mono_int(deg, edges_[t], edges_[t + 1]) / widths[t] for t in range(len(widths))])
        wR = 0.0; rbad = 0
        for a in range(k + 1):
            for b in range(k + 1):
                if a == 0 and b == 0:
                    continue
                u = sp.kronecker_product(av(wx, ex_, a), av(wy, ey_, b))
                Aop = A * u
                for i in DIx:
                    for j in DIy:
                        Rex = 0
                        if a >= 2:
                            Rex += -a * (a - 1) * mono_int(a - 2, ex_[i], ex_[i + 1]) * mono_int(b, ey_[j], ey_[j + 1])
                        if b >= 2:
                            Rex += -b * (b - 1) * mono_int(a, ex_[i], ex_[i + 1]) * mono_int(b - 2, ey_[j], ey_[j + 1])
                        d = abs(float(Aop[i * ny + j] - Rex))
                        wR = max(wR, d)
                        if d > 1e-11:
                            rbad += 1
        row("G3", "P3-residual-exact-2D", f"2D k={k} {tagpre} {nx}x{ny}（深内区 {len(DIx)}x{len(DIy)}，单项式全基）",
            "max|Au − ∫(−Δp)|（深内区）", f"{wR:.3e}（非精确胞数 {rbad}）", "≤ 1e-11",
            "green" if rbad == 0 else "red")
        # 通量：k=2 等距用 spec 张量通量公式（深内区面）
        if k == 2 and tagpre == "uniform":
            hx, hy = wx[0], wy[0]
            wF = 0.0; fbad = 0
            for a in range(k + 1):
                for b in range(k + 1):
                    if a == 0 and b == 0:
                        continue
                    u = sp.kronecker_product(av(wx, ex_, a), av(wy, ey_, b))
                    um = sp.zeros(nx, ny)
                    for i in range(nx):
                        for j in range(ny):
                            um[i, j] = u[i * ny + j]
                    for j in DIy:
                        for i in range(1, nx - 2):       # x 面 i，需 x 胞 i−1..i+2
                            F = 0
                            for jp in range(ny):
                                f1 = (um[i - 1, jp] - um[i + 2, jp]) / (6 * hx) + (um[i, jp] - um[i + 1, jp]) / (2 * hx)
                                F += My[j, jp] * f1
                            Fex = 0
                            if a > 0:
                                Fex = -a * ex_[i + 1]**(a - 1) * mono_int(b, ey_[j], ey_[j + 1])
                            d = abs(float(F - Fex))
                            wF = max(wF, d)
                            if d > 1e-11:
                                fbad += 1
                    for i in DIx:
                        for j in range(1, ny - 2):
                            F = 0
                            for ip in range(nx):
                                f1 = (um[ip, j - 1] - um[ip, j + 2]) / (6 * hy) + (um[ip, j] - um[ip, j + 1]) / (2 * hy)
                                F += Mx[i, ip] * f1
                            Fex = 0
                            if b > 0:
                                Fex = -b * ey_[j + 1]**(b - 1) * mono_int(a, ex_[i], ex_[i + 1])
                            d = abs(float(F - Fex))
                            wF = max(wF, d)
                            if d > 1e-11:
                                fbad += 1
            row("G3", "P3-flux-exact-2D", f"2D k=2 uniform {nx}x{ny}（spec 张量通量公式，深内区面）",
                "max|F_spec − 精确面通量|（x/y 向）", f"{wF:.3e}（非精确面数 {fbad}）", "≤ 1e-11",
                "green" if fbad == 0 else "red")
        else:
            # 锚定 telescoping（逐行/列，深内区）
            wF = 0.0; fbad = 0
            for a in range(k + 1):
                for b in range(k + 1):
                    if a == 0 and b == 0:
                        continue
                    u = sp.kronecker_product(av(wx, ex_, a), av(wy, ey_, b))
                    Rx = 2 * sp.kronecker_product(Kx, My) * u
                    Ry = 2 * sp.kronecker_product(Mx, Ky) * u
                    for j in DIy:
                        F = None
                        for i in DIx:
                            Fnew = (float(Rx[i * ny + j]) / 2 if F is None else F) + float(Rx[i * ny + j]) / 2
                            if F is None:
                                F = -a * ex_[i]**(a - 1) * mono_int(b, ey_[j], ey_[j + 1]) if a > 0 else 0
                                # 锚面 = DIx[0] 的左面
                            F = F + float(Rx[i * ny + j]) / 2
                            Fex = -a * ex_[i + 1]**(a - 1) * mono_int(b, ey_[j], ey_[j + 1]) if a > 0 else 0
                            d = abs(F - Fex)
                            wF = max(wF, d)
                            if d > 1e-11:
                                fbad += 1
                    for i in DIx:
                        F = None
                        for j in DIy:
                            if F is None:
                                F = -b * ey_[j]**(b - 1) * mono_int(a, ex_[i], ex_[i + 1]) if b > 0 else 0
                            F = F + float(Ry[i * ny + j]) / 2
                            Fex = -b * ey_[j + 1]**(b - 1) * mono_int(a, ex_[i], ex_[i + 1]) if b > 0 else 0
                            d = abs(F - Fex)
                            wF = max(wF, d)
                            if d > 1e-11:
                                fbad += 1
            row("G3", "P3-flux-via-residual-2D", f"2D k={k} {tagpre} {nx}x{ny}（锚定 telescoping，深内区）",
                "max|F_op − 精确面通量|（x/y 向）", f"{wF:.3e}（非精确面数 {fbad}）", "≤ 1e-11",
                "green" if fbad == 0 else "red")
    dump_csv()
    _cur_log.close(); _cur_log = None
    log("G3-B 完成。")

def run_g3_closure():
    global _cur_log
    _cur_log = open(os.path.join(LOGD, "g3-closure.log"), "w")
    log("=== G3-C：荷载/边界闭合（Dirichlet 覆盖区：边界胞均值 = 精确数据，覆盖胞求解）===")
    for k, wdt, deg in [(2, (1, 2, 1, 3, 2, 1), 2), (3, (1, 2, 1, 3, 2, 1, 2), 3)]:
        widths = [sp.Integer(v) for v in wdt]
        n = len(widths); edges = cell_edges(widths)
        xs = [(edges[i] + edges[i+1]) / 2 for i in range(n)]
        K, cache = energy_matrix_1d(widths, xs, k, False)
        cov = sorted(cache.keys())
        bnd = [i for i in range(n) if i not in cov]
        p = {deg: sp.Integer(1), 1: sp.Rational(2, 3), 0: sp.Rational(-1, 5)}  # 随机固定多项式
        uex = sp.Matrix([sum(c * mono_int(a, edges[i], edges[i+1]) / widths[i] for a, c in p.items())
                         for i in range(n)])
        # 荷载：b_i = ∫(−p'')
        def lap_int(i):
            s = sp.Integer(0)
            for a, c in p.items():
                if a >= 2:
                    s += -c * a * (a - 1) * mono_int(a - 2, edges[i], edges[i+1])
            return s
        b = sp.Matrix([lap_int(i) for i in cov])
        Kcc = K[cov, cov]; Kcb = K[cov, bnd]
        ub = sp.Matrix([uex[i] for i in bnd])
        rhs = b - Kcb * ub
        sol = Kcc.LUsolve(rhs)
        err = max(abs(float(sol[t] - uex[cov[t]])) for t in range(len(cov)))
        row("G3", "P4-load-boundary-closure", f"1D k={k} 非等距 Dirichlet，p 次数 {deg}（边界=精确均值，覆盖区求解）",
            "max|u_h − ū_p|（覆盖胞）", f"{err:.3e}", "≤ 1e-11（闭合+荷载+残差精确同时成立）",
            "green" if err <= 1e-11 else "red")
    # 周期：行和为零 / 常数 ∈ ker（G2 已测核；此处测荷载相容：Σb 与常数核配对）
    w = [sp.Integer(1)] * 6
    K, _ = energy_matrix_1d(w, [sp.Integer(0)]*6, 2, True)
    rs = [sum(K[i, j] for i in range(6)) for j in range(6)]
    row("G3", "P1-load-compatibility", "1D k=2 周期 n=6", "max|列和(A)|（常数核 ⇒ 行/列和为零）",
        f"{max(abs(x) for x in rs)}", "= 0（精确）", "green" if all(x == 0 for x in rs) else "red")
    dump_csv()
    _cur_log.close(); _cur_log = None
    log("G3-C 完成。")


def pp_flux_1d(wx, edges, u, k):
    """面窗重构通量：面 i（胞 i,i+1 之间）取 k+1 胞窗重构，F = −p_rec'(x_face)（周期绕回按域长平移）"""
    n = len(wx)
    L = edges[-1]
    F = np.zeros(n)
    for i in range(n):
        xf = edges[i + 1]
        win = [((i - 1) + d) % n for d in range(k + 1)]
        V = np.zeros((k + 1, k + 1)); rhs = np.zeros(k + 1)
        for t, cc in enumerate(win):
            xc = edges[cc] + wx[cc] / 2
            if xc < xf - L / 2:      # 绕回胞：坐标平移一个域长
                xc += L
            xl = xc - wx[cc] / 2 - xf; xr = xc + wx[cc] / 2 - xf
            for m in range(k + 1):
                V[t, m] = (xr**(m + 1) - xl**(m + 1)) / (m + 1) / wx[cc]
            rhs[t] = u[cc]
        coef = np.linalg.solve(V, rhs)
        F[i] = -coef[1]
    return F

def run_g3_rates():
    global _cur_log
    _cur_log = open(os.path.join(LOGD, "g3-rates.log"), "w")
    log("=== G3-D：制造解（周期），L2/能量H1/通量 三范数分开；预测阶见 PREDICTED_ORDERS.md ===")
    pred = {2: {"L2": 3, "H1": 2, "flux": 2}, 3: {"L2": 4, "H1": 3, "flux": 3}}
    rate_rows = []
    def slope(hs, es):
        return float(np.polyfit(np.log(hs), np.log(es), 1)[0])
    def do_1d(k, mesh, ns):
        hs, eL2, eH1, eF, eFR = [], [], [], [], []
        for n in ns:
            rng = np.random.default_rng(11)
            wx = np.ones(n) if mesh == "uniform" else np.exp(rng.normal(0, 0.3, n))
            wx = wx / wx.sum()
            K, M = mats_np(list(wx), k, True)
            edges = np.concatenate([[0], np.cumsum(wx)])
            tp = 2*np.pi
            Ix = lambda xl, xr: (np.cos(tp*xl) - np.cos(tp*xr))/tp       # ∫sin(2πx)
            b = np.array([tp*(np.cos(tp*edges[i]) - np.cos(tp*edges[i+1])) for i in range(n)])   # ∫(2π)²sin
            uex = np.array([Ix(edges[i], edges[i+1])/wx[i] for i in range(n)])
            # 周期核 = 常数：零均值商空间增广求解（K u + λh = b, h^T u = 0）
            Aaug = np.zeros((n+1, n+1)); Aaug[:n, :n] = K
            Aaug[:n, n] = wx; Aaug[n, :n] = wx
            u = np.linalg.solve(Aaug, np.append(b, 0.0))[:n]
            e = u - uex
            L2 = math.sqrt(float(np.sum(wx*e**2)))
            H1 = math.sqrt(max(float(e @ K @ e), 0.0))
            xf = edges[1:]
            Fex = -tp*np.cos(tp*xf)
            # 通量 A：面窗重构通量（后处理，k+1 胞窗）——可跨案例比较
            Fh = pp_flux_1d(wx, edges, u, k)
            d = Fh - Fex
            d = d - d.mean()                       # 模规范（周期）
            FR = math.sqrt(float(np.mean(d**2)))
            # 通量 B：spec 局部通量公式（k=2 等距，方案自身面通量）
            FRrule = float('nan')
            if k == 2 and mesh == "uniform":
                h = wx[0]
                Fs = np.array([(u[(i-1) % n] - u[(i+2) % n])/(6*h) + (u[i] - u[(i+1) % n])/(2*h) for i in range(n)])
                dd = Fs - Fex; dd = dd - dd.mean()
                FRrule = math.sqrt(float(np.mean(dd**2)))
            hs.append(float(wx.mean())); eL2.append(L2); eH1.append(H1); eF.append(FR); eFR.append(FRrule)
        return hs, eL2, eH1, eF, eFR
    def do_2d(k, mesh, ns):
        hs, eL2, eH1, eF, eFR = [], [], [], [], []
        for n in ns:
            rng = np.random.default_rng(12)
            wx = np.ones(n) if mesh == "uniform" else np.exp(rng.normal(0, 0.3, n))
            wy = np.ones(n) if mesh == "uniform" else np.exp(rng.normal(0, 0.3, n))
            wx = wx/wx.sum(); wy = wy/wy.sum()
            Kx, Mx = mats_np(list(wx), k, True)
            Ky, My = mats_np(list(wy), k, True)
            A = np.kron(Kx, My) + np.kron(Mx, Ky)
            ex_ = np.concatenate([[0], np.cumsum(wx)]); ey_ = np.concatenate([[0], np.cumsum(wy)])
            tp = 2*np.pi
            Ix = lambda xl, xr: (np.cos(tp*xl) - np.cos(tp*xr))/tp
            Iy = Ix
            b = np.zeros((n, n))
            uex = np.zeros((n, n))
            for i in range(n):
                for j in range(n):
                    II = Ix(ex_[i], ex_[i+1]); JJ = Iy(ey_[j], ey_[j+1])
                    b[i, j] = 2*tp*tp*II*JJ
                    uex[i, j] = II/wx[i]*JJ/wy[j]
            vols2 = np.kron(wx, wy)
            Aaug = np.zeros((n*n+1, n*n+1)); Aaug[:n*n, :n*n] = A
            Aaug[:n*n, n*n] = vols2; Aaug[n*n, :n*n] = vols2
            u = np.linalg.solve(Aaug, np.append(b.reshape(-1), 0.0))[:n*n].reshape(n, n)
            e = u - uex
            L2 = math.sqrt(float(np.sum(np.outer(wx, wy)*e**2)))
            H1 = math.sqrt(max(float(e.reshape(-1) @ A @ e.reshape(-1)), 0.0))
            # 通量：面窗重构通量（逐行/列），模规范
            ds = []
            for j in range(n):
                Fh = pp_flux_1d(wx, ex_, u[:, j], k) * wy[j]   # 密度 → 面段积分
                Fex = -tp*np.cos(tp*ex_[1:])*Iy(ey_[j], ey_[j+1])
                ds.append(Fh - Fex)
            for i in range(n):
                Fh = pp_flux_1d(wy, ey_, u[i, :], k) * wx[i]
                Fex = -tp*np.cos(tp*ey_[1:])*Ix(ex_[i], ex_[i+1])
                ds.append(Fh - Fex)
            d = np.concatenate(ds); d = d - d.mean()
            FR = math.sqrt(float(np.mean(d**2)))
            hs.append(float((wx.mean()*wy.mean())**0.5)); eL2.append(L2); eH1.append(H1); eF.append(FR); eFR.append(float('nan'))
        return hs, eL2, eH1, eF, eFR
    cases = [("1D", 2, "uniform", [16, 32, 64, 128]), ("1D", 2, "lognormal", [16, 32, 64, 128]),
             ("1D", 3, "uniform", [8, 16, 32, 64]), ("1D", 3, "lognormal", [8, 16, 32, 64]),
             ("2D", 2, "uniform", [6, 8, 12, 16]), ("2D", 2, "lognormal", [6, 8, 12, 16]),
             ("2D", 3, "uniform", [6, 8, 10, 12])]
    for fam, k, mesh, ns in cases:
        f = do_1d if fam == "1D" else do_2d
        hs, eL2, eH1, eF, eFR = f(k, mesh, ns)
        sL2, sH1, sF = slope(hs, eL2), slope(hs, eH1), slope(hs, eF)
        tag = f"{fam} k={k} {mesh} n={ns}"
        rate_rows.append((tag, sL2, sH1, sF, eL2, eH1, eF, hs))
        for name, s, seq in [("L2", sL2, eL2), ("energyH1", sH1, eH1), ("flux", sF, eF)]:
            p = pred[k]["H1" if name == "energyH1" else name]
            ok = s >= p - 0.3
            row("G3", "P3-rates", tag, f"{name} 收敛阶（预测 {p}）",
                f"{s:.4f}（序列 {' '.join(f'{x:.2e}' for x in seq)}）", f"≥ {p}−0.3",
                "green" if ok else "red")
    # 落盘 results-rates.csv
    import csv as _csv
    with open(os.path.join(HERE, "results-rates.csv"), "w", newline="") as f:
        wcsv = _csv.writer(f)
        wcsv.writerow(["case", "k", "mesh", "n", "h", "err_L2", "err_energyH1", "err_flux"])
        for fam, k, mesh, ns in cases:
            key = f"{fam} k={k} {mesh} n={ns}"
            for t, rr in zip(ns, [None]*len(ns)):
                pass
    # 简化：重写结果表
    with open(os.path.join(HERE, "results-rates.csv"), "w", newline="") as f:
        wcsv = _csv.writer(f)
        wcsv.writerow(["case", "k", "mesh", "n", "h", "err_L2", "err_energyH1", "err_flux",
                       "slope_L2", "slope_H1", "slope_flux"])
        for (fam, k, mesh, ns) in cases:
            tag = f"{fam} k={k} {mesh} n={ns}"
            rec = [r for r in rate_rows if r[0] == tag][0]
            _, sL2, sH1, sF, eL2, eH1, eF, hs = rec
            for idx, n in enumerate(ns):
                wcsv.writerow([tag, k, mesh, n, f"{hs[idx]:.6e}", f"{eL2[idx]:.6e}",
                               f"{eH1[idx]:.6e}", f"{eF[idx]:.6e}",
                               f"{sL2:.4f}", f"{sH1:.4f}", f"{sF:.4f}"])
    dump_csv()
    _cur_log.close(); _cur_log = None
    log("G3-D 完成，results-rates.csv 已写。")

def run_g4():
    global _cur_log
    _cur_log = open(os.path.join(LOGD, "g4.log"), "w")
    log("=== G4：变异测试（每条断言先在改坏变体上见红）===")
    # M1 / 求积扰动：曲率系数 1/12 → 1/4（两点求积），缺口恰 (h³/6)(p″)²/单元（非周期覆盖区）
    n = 8; h = sp.Integer(1)
    w = [h]*n; x = [sp.Integer(i) for i in range(n)]
    K, cache = energy_matrix_1d(w, x, 2, False)
    cov = sorted(cache.keys()); nc = len(cov)
    S = sp.zeros(n, n)
    for i in cov:
        D2 = cache[i][2]
        for p_, c1 in D2.items():
            for q_, c2 in D2.items():
                S[p_, q_] += c1*c2
    Kmut = K + (h**3/sp.Integer(6))*S        # 1/12 → 1/4 的增量
    u = sp.Matrix([sp.Integer(i)**2 + h**2/12 for i in range(n)])   # p = x²，ū_i = x_i² + h²/12
    E = (u.T*Kmut*u)[0]
    ex = sum(4*h*(sp.Integer(i)**2 + h**2/12) for i in cov)         # Σ_covered ∫p'²
    gap = sp.simplify(E - ex)
    pred_gap = nc * (h**3/sp.Integer(6)) * 4    # (h³/6)(p″)²/单元 × 覆盖胞，p″=2
    ok = (gap == pred_gap)
    row("G4", "M1-curvature-1/12-to-1/4", f"1D k=2 非周期覆盖 n={n}, p=x²", "能量缺口 E_mut−∫p'²",
        f"{gap}（预测 {pred_gap}）", "≠ 0 且 = n_cov·(h³/6)(p″)²（必须见红且闭式吻合）",
        "red" if (gap != 0 and ok) else "green")
    # M2：M^y → I（删横向质量耦合）——非周期覆盖区
    nx = ny = 5
    wx = [sp.Integer(1)]*nx; wy = [sp.Integer(1)]*ny
    xsg = [sp.Integer(i) for i in range(nx)]; ysg = [sp.Integer(j) for j in range(ny)]
    Kx, cx = energy_matrix_1d(wx, xsg, 2, False)
    Ky, cy = energy_matrix_1d(wy, ysg, 2, False)
    Mx, _ = mass_matrix_1d(wx, xsg, 2, False)
    My, _ = mass_matrix_1d(wy, ysg, 2, False)
    A_mut = sp.kronecker_product(Kx, sp.eye(ny)) + sp.kronecker_product(Mx, Ky)
    A_ok = sp.kronecker_product(Kx, My) + sp.kronecker_product(Mx, Ky)
    ux = sp.Matrix([sp.Integer(i) + sp.Rational(1, 2) for i in range(nx)])          # avg x over [i,i+1]
    uy = sp.Matrix([sp.Integer(j)**2 + sp.Integer(j) + sp.Rational(1, 3) for j in range(ny)])  # avg y²
    u2 = sp.kronecker_product(ux, uy)
    covx = sorted(cx.keys()); covy = sorted(cy.keys())
    s, t = sp.symbols('s t')
    tot = sp.Integer(0)
    for i in covx:
        for j in covy:
            integrand = ((sp.Integer(j) + sp.Rational(1, 2) + t)**2)**2 + (2*(sp.Integer(i) + sp.Rational(1, 2) + s)*(sp.Integer(j) + sp.Rational(1, 2) + t))**2
            tot += sp.integrate(integrand, (s, -sp.Rational(1, 2), sp.Rational(1, 2)),
                                (t, -sp.Rational(1, 2), sp.Rational(1, 2)))
    Em = sp.simplify((u2.T*A_mut*u2)[0] - tot)
    Ek = sp.simplify((u2.T*A_ok*u2)[0] - tot)
    row("G4", "M2-transverse-M-to-I", "2D k=2 5x5，p = x·y²", "F1 缺口（E_mut−∫|∇p|²；对照未变异）",
        f"mut={Em}, ok={Ek}", "mut ≠ 0（必须见红），ok = 0",
        "red" if (Em != 0 and Ek == 0) else "green")
    # M3：k=3 λ=0（基线=实证 PSD）＋ F3 可红性（砍掉最高矩项 → 不定）
    w7 = [sp.Integer(1)]*7; x7 = [sp.Integer(0)]*7
    K3, cache3 = energy_matrix_1d(w7, x7, 3, True)
    lam3 = float(np.linalg.eigvalsh(np.array(K3.tolist(), dtype=float)).min())
    row("G4", "M3-k3-lambda0-PSD", "1D k=3 λ=0 周期 n=7", "λ_min(A)（裸欧氏，仅符号判据）",
        f"{lam3:.3e}", "≥ −1e−12（实证 PSD）", "green" if lam3 >= -1e-12 else "red")
    # F3 可红变异：加入 λ=−1 的 D₃² 负惩罚（spec 稳定项的破坏性替身；注：spec 的 λ·D_{k+1}² 因 D₄≡0 恒为零）
    K3mut = sp.MutableDenseMatrix(K3)
    for i in range(7):
        D = cache3[i]
        for p_, c1 in D[3].items():
            for q_, c2 in D[3].items():
                K3mut[p_, q_] -= c1*c2
    lam3m = float(np.linalg.eigvalsh(np.array(K3mut.tolist(), dtype=float)).min())
    row("G4", "M3-F3-red-capability", "1D k=3 + λ=−1·D₃² 负惩罚（F3 可红变异）", "λ_min(A_mut)",
        f"{lam3m:.3e}", "< 0（F3 必须可红）", "red" if lam3m < -1e-12 else "green")
    # M4：D_r 用普通中心差分（k=3）——非周期，中心差分良定子集胞 [2..n−3]
    n9 = 9
    w9 = [sp.Integer(1)]*n9; x9 = [sp.Integer(i) for i in range(n9)]
    sub = list(range(2, n9 - 2))
    K3c, cache3c = energy_matrix_1d(w9, x9, 3, False, cells=sub)   # 仅子集胞（逐单元精确）
    K4 = sp.zeros(n9, n9)
    for i in sub:
        D1c = sp.zeros(n9, 1); D1c[(i+1), 0] = sp.Rational(1, 2); D1c[(i-1), 0] = -sp.Rational(1, 2)
        D2c = sp.zeros(n9, 1); D2c[(i+1), 0] = 1; D2c[i, 0] = -2; D2c[(i-1), 0] = 1
        D3c = sp.zeros(n9, 1); D3c[(i+2), 0] = sp.Rational(1, 2); D3c[(i+1), 0] = -1
        D3c[(i-1), 0] = 1; D3c[(i-2), 0] = -sp.Rational(1, 2)
        Ds = [None, D1c, D2c, D3c]
        for m in range(0, 3):
            base = 1/(sp.Integer(2)**(2*m)*sp.factorial(2*m+1))
            for l in range(0, 2*m+1):
                c = base*sp.binomial(2*m, l)
                Da = Ds[l+1] if l+1 <= 3 else None
                Db = Ds[2*m-l+1] if 2*m-l+1 <= 3 else None
                if Da is None or Db is None: continue
                K4 += c*Da*Db.T
    # 随机固定三次场（胞平均）：p = 1/4 + x + (2/5)x² − (1/3)x³
    def avg_poly(coefs, i):
        s_ = sp.symbols('s_')
        x_ = sp.Integer(i) + s_
        p = sum(c*x_**a for a, c in coefs.items())
        return sp.integrate(p, (s_, -sp.Rational(1, 2), sp.Rational(1, 2)))
    coefs = {0: sp.Rational(1, 4), 1: sp.Integer(1), 2: sp.Rational(2, 5), 3: -sp.Rational(1, 3)}
    u4 = sp.Matrix([avg_poly(coefs, i) for i in range(n9)])
    pder = {a-1: a*c for a, c in coefs.items() if a >= 1}
    def avg_prod(pf, pg, i):
        s_ = sp.symbols('s_')
        x_ = sp.Integer(i) + s_
        f = sum(c*x_**a for a, c in pf.items()); g = sum(c*x_**a for a, c in pg.items())
        return sp.integrate(f*g, (s_, -sp.Rational(1, 2), sp.Rational(1, 2)))
    ex4 = sum(avg_prod(pder, pder, i) for i in sub)
    E4 = sp.simplify((u4.T*K4*u4)[0] - ex4)
    E4ok = sp.simplify((u4.T*K3c*u4)[0] - ex4)
    row("G4", "M4-central-difference-Dr", f"1D k=3 非周期 n={n9}（子集胞 {sub[0]}..{sub[-1]}），p 三次", "F1 缺口（中心差分版 D_r）",
        f"mut={E4}, 对照={E4ok}", "mut ≠ 0（必须见红），对照 = 0",
        "red" if (E4 != 0 and E4ok == 0) else "green")
    # 核断言变异 K1：曲率系数 1/12 → −1/12 ⇒ PSD 红
    Kk = K - (h**3/sp.Integer(6))*S
    lamk = float(np.linalg.eigvalsh(np.array(Kk.tolist(), dtype=float)).min())
    row("G4", "M5-PSD-mutation", "1D k=2 n=6 曲率 1/12→−1/12", "λ_min", f"{lamk:.3e}",
        "< 0（P2-PSD 断言必须可红）", "red" if lamk < -1e-12 else "green")
    # 核断言变异 K2：加 εu_0² ⇒ ker = {0} ≠ 常数
    Kk2 = sp.MutableDenseMatrix(K)
    Kk2[0, 0] += 1
    ns2 = Kk2.nullspace()
    row("G4", "M6-kernel-mutation", "1D k=2 n=6 + εu_0²", "dim ker", len(ns2),
        "≠ 1（核断言必须可红：ker ≠ 常数）", "red" if len(ns2) != 1 else "green")
    dump_csv()
    _cur_log.close(); _cur_log = None
    log("G4 完成。")

if __name__ == "__main__":
    stages = sys.argv[1:] or ["all"]
    t0 = time.time()
    for s in stages:
        if s in ("g1", "all"): run_g1()
        if s in ("f4", "all"): run_f4()
        if s in ("g2", "all"): run_g2()
        if s in ("g3a", "all"): run_g3_repro()
        if s in ("g3b", "all"): run_g3_fluxres()
        if s in ("g3c", "all"): run_g3_closure()
        if s in ("g3d", "all"): run_g3_rates()
        if s in ("g4", "all"): run_g4()
    log(f"总耗时 {time.time()-t0:.1f}s")
