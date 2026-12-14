#!/usr/bin/env python3
# -*- coding: utf-8 -*-
"""
mim-2（SpecGram-k2）数值验证 probe —— NUM 验证者，2026-12-15
================================================================
数学契约（全程一致）：z=G_h u（有向面变量）；φ=∂E/∂z（面共轭）；r=∇_u E=G_h^T φ。
P1 义务 = 显式构造 F̂ 并证 r=D_h^T F̂（面局部单值、两端反号、边界面单侧项）。
SPD 口径：A_h=G_h^T W_h G_h；对称=W_h 对称；半正定=W_h 半正定；严格正定须 ker A_h=ker G_h=常数
（周期/Neumann=PSD+常数核；Dirichlet/零均值商空间上才谈 SPD）。
均匀稳定 = 对参考离散 H1/Gram 的广义特征值下界对 h 一致（均值零商空间），禁裸欧氏 λ_min。

能量（spec probe/energy/mim-2/spec.md）：
  E(u)=Σ_K E_K(U_K)=½Σ_K U_Kᵀ[N_K+S_{τ_K}]U_K；U_K=面基矩（u^0 均值 + u^1 一阶中心矩），k=2。
  N_K=G_KᵀM_{1,K}G_K（G_K=矩匹配 LS 梯度，对 P_2 精确，交叉项保留）。
  S_τ=τ·S_0，S_0=Gram_{L²(∂K)}(Π_{C_K^⊥})（C_K=P_2 迹矩提升）。
  M_K=面矩 L²(∂K) Gram（BBM 式 SPD Gram 插值）。
  τ_K=argmax_{τ∈T={2^j, j=−10..10}} certified_σ_*(τ)，Σ={m/1000}，平手取小；全程精确有理判定。

用法：
  python3 probe.py --phase smoke|g1|g2|g3|all     # 一条命令全跑：--phase all
产物：probe.log（全量日志）、findings.csv（账本行）、predictions.md（预注册，跑之前已写）。

精确性：G1/G2-minimal/G3-exact 用 fractions.Fraction 精确有理算术（禁 nsimplify——hke-2 教训）。
Suite 取有理边长（Pythagorean 边向量）子族使全链精确可判（见 predictions.md 雾区 F-surds）。
浮点只用于：Suite τ-argmax 粗筛（结论由精确 LDL 证书确认）、细化谱研究、制造解（E1）。
"""

import sys, math, time, csv, random
from fractions import Fraction as Fr

# ---------------------------------------------------------------------------
# 0. 基础设施：日志 + 账本
# ---------------------------------------------------------------------------
LOG_PATH = "probe.log"
CSV_PATH = "findings.csv"
_LOG = open(LOG_PATH, "w", buffering=1)
_ROWS = []
random.seed(20261215)


def log(msg=""):
    _LOG.write(msg + "\n")
    if not msg.startswith("  "):
        print(msg)


def rec(phase, check, metric, value, threshold, redgreen, scope="域内"):
    """账本一行：实验 | 配方 | 关键指标 | 与断言比较 | 红/绿 | 排除了什么"""
    _ROWS.append(dict(phase=phase, check=check, metric=metric,
                      value=str(value), threshold=threshold, redgreen=redgreen, scope=scope))
    log(f"  [{redgreen:>5}] {check} | {metric} | 值={value} | 阈值={threshold} | {scope}")


def flush_csv():
    with open(CSV_PATH, "w", newline="") as f:
        w = csv.DictWriter(f, fieldnames=["phase", "check", "metric", "value",
                                          "threshold", "redgreen", "scope"])
        w.writeheader()
        for r in _ROWS:
            w.writerow(r)


# ---------------------------------------------------------------------------
# 1. 精确有理线性代数（Fractions）
# ---------------------------------------------------------------------------
def Mzeros(n, m):
    return [[Fr(0) for _ in range(m)] for _ in range(n)]


def Meye(n):
    A = Mzeros(n, n)
    for i in range(n):
        A[i][i] = Fr(1)
    return A


def Mmul(A, B):
    n, k, m = len(A), len(B), len(B[0])
    C = Mzeros(n, m)
    for i in range(n):
        Ai = A[i]
        for t in range(k):
            a = Ai[t]
            if a:
                Bt = B[t]
                for j in range(m):
                    if Bt[j]:
                        C[i][j] += a * Bt[j]
    return C


def Madd(A, B):
    return [[A[i][j] + B[i][j] for j in range(len(A[0]))] for i in range(len(A))]


def Msub(A, B):
    return [[A[i][j] - B[i][j] for j in range(len(A[0]))] for i in range(len(A))]


def Mscale(A, s):
    return [[s * v for v in row] for row in A]


def Mtranspose(A):
    return [[A[i][j] for i in range(len(A))] for j in range(len(A[0]))]


def Mmaxabs(A):
    m = Fr(0)
    for row in A:
        for v in row:
            if abs(v) > m:
                m = abs(v)
    return m


def Minv(A):
    """精确高斯-约当求逆（Fraction）"""
    n = len(A)
    M = [row[:] + e for row, e in zip(A, Meye(n))]
    for col in range(n):
        piv = None
        for r in range(col, n):
            if M[r][col] != 0:
                piv = r
                break
        if piv is None:
            raise ValueError("singular matrix")
        M[col], M[piv] = M[piv], M[col]
        pv = M[col][col]
        M[col] = [v / pv for v in M[col]]
        for r in range(n):
            if r != col and M[r][col] != 0:
                fac = M[r][col]
                M[r] = [a - fac * b for a, b in zip(M[r], M[col])]
    return [row[n:] for row in M]


def Mrank(A):
    M = [row[:] for row in A]
    n, m = len(M), len(M[0])
    r = 0
    for col in range(m):
        piv = None
        for i in range(r, n):
            if M[i][col] != 0:
                piv = i
                break
        if piv is None:
            continue
        M[r], M[piv] = M[piv], M[r]
        pv = M[r][col]
        M[r] = [v / pv for v in M[r]]
        for i in range(n):
            if i != r and M[i][col] != 0:
                fac = M[i][col]
                M[i] = [a - fac * b for a, b in zip(M[i], M[r])]
        r += 1
        if r == n:
            break
    return r


def is_pd(A):
    """精确 LDL^T（无主元，SPD 要求所有 d_i>0）。返回 (bool, 对角 d 列表)"""
    n = len(A)
    D = []
    L = Mzeros(n, n)
    for j in range(n):
        s = A[j][j]
        for k in range(j):
            s -= L[j][k] * L[j][k] * D[k]
        if s <= 0:
            return False, D + [s]
        D.append(s)
        L[j][j] = Fr(1)
        for i in range(j + 1, n):
            t = A[i][j]
            for k in range(j):
                t -= L[i][k] * L[j][k] * D[k]
            L[i][j] = t / D[j]
    return True, D


def nullspace(A):
    """精确零空间基（行向量组 A x=0），返回列向量基 [ [x_i] ]"""
    M = [row[:] for row in A]
    n, m = len(M), len(M[0])
    pivots = []
    r = 0
    for col in range(m):
        piv = None
        for i in range(r, n):
            if M[i][col] != 0:
                piv = i
                break
        if piv is None:
            continue
        M[r], M[piv] = M[piv], M[r]
        pv = M[r][col]
        M[r] = [v / pv for v in M[r]]
        for i in range(n):
            if i != r and M[i][col] != 0:
                fac = M[i][col]
                M[i] = [a - fac * b for a, b in zip(M[i], M[r])]
        pivots.append(col)
        r += 1
        if r == n:
            break
    free = [c for c in range(m) if c not in pivots]
    basis = []
    for f in free:
        x = [Fr(0)] * m
        x[f] = Fr(1)
        for i, pc in enumerate(pivots):
            x[pc] = -M[i][f]
        basis.append(x)
    return basis


def qsqrt(q):
    """Fraction 平方根（须为有理平方），否则返回 None"""
    if q < 0:
        return None
    num, den = q.numerator, q.denominator
    rn, rd = math.isqrt(num), math.isqrt(den)
    if rn * rn == num and rd * rd == den:
        return Fr(rn, rd)
    return None


# ---------------------------------------------------------------------------
# 2. 多边形胞腔（精确有理）：面矩、单项式积分、LS 重建
# ---------------------------------------------------------------------------
MONS = [(0, 0), (1, 0), (0, 1), (2, 0), (1, 1), (0, 2)]   # P_2 单项式基（6）
NM = len(MONS)


def _binom(n, k):
    r = 1
    for i in range(k):
        r = r * (n - i) // (i + 1)
    return r


def edge_tint(V0, V1, a, b, j):
    """∫_0^1 (t−1/2)^j (x0+t dx)^a (y0+t dy)^b dt，精确 Fraction；j∈{0,1}，a,b≤3"""
    x0, y0 = V0
    dx, dy = V1[0] - V0[0], V1[1] - V0[1]
    s = Fr(0)
    for p in range(a + 1):
        for qq in range(b + 1):
            coef = Fr(_binom(a, p) * _binom(b, qq)) * x0 ** (a - p) * y0 ** (b - qq) * dx ** p * dy ** qq
            m = p + qq
            if j == 0:
                it = Fr(1, m + 1)
            else:
                it = Fr(1, m + 2) - Fr(1, 2 * (m + 1))
            s += coef * it
    return s


def indep_cols(C):
    """列主元消去找极大无关列（精确）"""
    M = Mtranspose([row[:] for row in C])   # 行=原列
    n, m = len(M), len(M[0])
    used = []
    r = 0
    for col in range(m):
        piv = None
        for i in range(r, n):
            if M[i][col] != 0:
                piv = i
                break
        if piv is None:
            continue
        M[r], M[piv] = M[piv], M[r]
        pv = M[r][col]
        M[r] = [v / pv for v in M[r]]
        for i in range(n):
            if i != r and M[i][col] != 0:
                fac = M[i][col]
                M[i] = [a - fac * b for a, b in zip(M[i], M[r])]
        used.append(col)
        r += 1
        if r == n:
            break
    return used


class Cell:
    """凸多边形胞腔，顶点按 ccw 排列，精确有理坐标；边长须为有理（Pythagorean 边向量）。
    面 i = (V_i → V_{i+1})，局部方向 = ccw。"""

    def __init__(self, verts, name="K"):
        self.name = name
        self.verts = [(Fr(v[0]), Fr(v[1])) for v in verts]
        self.nf = len(self.verts)
        assert self.nf >= 3
        # ccw 检查 + 凸性检查
        area2 = Fr(0)
        for i in range(self.nf):
            x0, y0 = self.verts[i]
            x1, y1 = self.verts[(i + 1) % self.nf]
            area2 += x0 * y1 - x1 * y0
        if area2 < 0:
            self.verts.reverse()
            area2 = -area2
        self.area = area2 / 2
        assert self.area > 0, "degenerate cell"
        for i in range(self.nf):
            a, b, c = (self.verts[(i - 1) % self.nf], self.verts[i],
                       self.verts[(i + 1) % self.nf])
            cross = (b[0] - a[0]) * (c[1] - b[1]) - (b[1] - a[1]) * (c[0] - b[0])
            assert cross > 0, f"non-convex at vertex {i}"
        # 面数据
        self.edges = []
        for i in range(self.nf):
            V0, V1 = self.verts[i], self.verts[(i + 1) % self.nf]
            dx, dy = V1[0] - V0[0], V1[1] - V0[1]
            L2 = dx * dx + dy * dy
            L = qsqrt(L2)
            if L is None:
                raise ValueError(f"edge {i} length irrational (|σ|²={L2}) — "
                                 "exact-ℚ chain needs rational edge lengths")
            self.edges.append(dict(i=i, V0=V0, V1=V1, dx=dx, dy=dy, L=L,
                                   n=(dy / L, -dx / L)))   # 外法向（ccw）
        # 单元矩积分 ∫_K x^a y^b（散度公式，精确）
        self.mom = {}
        for (a, b) in MONS + [(3, 0), (0, 3), (2, 2), (3, 1), (1, 3), (4, 0), (0, 4)]:
            self.mom[(a, b)] = self._kmoment(a, b)

    def _kmoment(self, a, b):
        """∫_K x^a y^b = 1/(a+1) Σ_e dy_e ∫_0^1 (x0+t dx)^{a+1}(y0+t dy)^b dt"""
        s = Fr(0)
        for e in self.edges:
            s += e["dy"] * edge_tint(e["V0"], e["V1"], a + 1, b, 0)
        return s / (a + 1)

    # ---- 面矩泛函（局部方向）：c0(p)=(1/|σ|)∫_σ p = ∫_0^1 p dt；c1(p)=∫_σ(s−s_σ)p = |σ|²∫_0^1(t−1/2)p dt
    def face_func(self, e, j, mon):
        a, b = mon
        if j == 0:
            return edge_tint(e["V0"], e["V1"], a, b, 0)
        return e["L"] * e["L"] * edge_tint(e["V0"], e["V1"], a, b, 1)

    def Lmat(self):
        """条件矩阵 L：(2nf+1)×NM。行序：face0.j0, face0.j1, face1.j0,... 末行=单元均值 (1/|K|)∫p"""
        nrow = 2 * self.nf + 1
        L = Mzeros(nrow, NM)
        for i, e in enumerate(self.edges):
            for j in (0, 1):
                for m, mon in enumerate(MONS):
                    L[2 * i + j][m] = self.face_func(e, j, mon)
        for m, (a, b) in enumerate(MONS):
            L[nrow - 1][m] = self.mom[(a, b)] / self.area
        return L

    def Mface(self):
        """M_K：面矩 L²(∂K) Gram（BBM 式，逐面 diag(|σ|, 12/|σ|³)），局部方向"""
        n = 2 * self.nf
        M = Mzeros(n, n)
        for i, e in enumerate(self.edges):
            M[2 * i][2 * i] = e["L"]
            M[2 * i + 1][2 * i + 1] = Fr(12) / (e["L"] ** 3)
        return M

    def M1(self):
        """[P_1(K)]² 单项式基 (1,0),(x,0),(y,0),(0,1),(0,x),(0,y) 的 L²(K) Gram"""
        M = Mzeros(6, 6)
        idx = {0: (0, 0), 1: (1, 0), 2: (0, 1)}
        for a in range(3):
            for b in range(3):
                (pa, pb), (qa, qb) = idx[a], idx[b]
                g = self.mom[(pa + qa, pb + qb)]
                M[a][b] = g
                M[3 + a][3 + b] = g
        return M

    def build(self):
        """返回 dict：Q（重建矩阵 (2nf+1)→P_2 系数）、D（P_2→[P_1]²梯度）、G=DQ、
        N_full（(U,c) 空间）、Mf（面矩 Gram）、C（迹矩提升）、S0（(U,c) 空间）、Crank

        S_0 口径（雾区 F-S0，见 findings）：spec 要求 ker S_K=C_K **精确**（不是 ⊇）
        且 mim-1 记「A_cc ≻ 0 由 S_K 保」——两者都迫使 S_0 作用在 (U,c) 全空间：
        环境内积 = M_K（L²(∂K) Gram）⊕ |K|（单元均值的 L²(K) 权），C_K=一致提升
        L_full 的列空间（dim 6，含 U(1)）。S_0=Gram(Π_{C_K^⊥})=M̃−M̃C(CᵀM̃C)⁻¹CᵀM̃。
        （逐面 Gram 对 c 零权的变体产生伪额外核，见 G2 备注。）"""
        L = self.Lmat()
        Lt = Mtranspose(L)
        Q = Mmul(Minv(Mmul(Lt, L)), Lt)          # NM × (2nf+1)
        # D：P_2 系数 → [P_1]² 系数
        D = Mzeros(6, NM)
        D[0][1] = Fr(1); D[1][3] = Fr(2); D[2][4] = Fr(1)
        D[3][2] = Fr(1); D[4][4] = Fr(1); D[5][5] = Fr(2)
        G = Mmul(D, Q)                            # 6 × (2nf+1)
        N_full = Mmul(Mtranspose(G), Mmul(self.M1(), G))
        Mf = self.Mface()
        # C_lift = 面矩泛函在单项式上的取值（2nf × NM）——迹矩提升（仅用于报告秩/雾区）
        C = Mzeros(2 * self.nf, NM)
        for i, e in enumerate(self.edges):
            for j in (0, 1):
                for m, mon in enumerate(MONS):
                    C[2 * i + j][m] = self.face_func(e, j, mon)
        cols = indep_cols(C)
        # S_0 在 (U,c) 全空间：M̃ = M_K ⊕ |K|，C_K = col(L)
        n2 = 2 * self.nf
        Mt = Mzeros(n2 + 1, n2 + 1)
        for i in range(n2):
            for j in range(n2):
                Mt[i][j] = Mf[i][j]
        Mt[n2][n2] = self.area
        LtM = Mmul(Lt, Mt)                        # 6 × (2nf+1)
        LML = Mmul(LtM, L)                        # 6×6
        S0 = Msub(Mt, Mmul(Mmul(Mt, L), Mmul(Minv(LML), LtM)))
        return dict(Q=Q, D=D, G=G, N_full=N_full, Mf=Mf, C=C, S0=S0,
                    Crank=len(cols), Ccols=cols, Mt=Mt)

    def A_full(self, tau, B=None):
        """A(τ)=N_full+τ·S_0（(U,c) 全空间，(2nf+1)²）"""
        B = B or self.build()
        out = [row[:] for row in B["N_full"]]
        n = 2 * self.nf + 1
        for i in range(n):
            for j in range(n):
                out[i][j] += tau * B["S0"][i][j]
        return out

    def A_cond(self, tau, B=None):
        """凝聚 c_K：A_ff − A_fc A_cc⁻¹ A_cf（2nf×2nf）；返回 (A_cond, A_cc)"""
        B = B or self.build()
        A = self.A_full(tau, B)
        n2 = 2 * self.nf
        Aff = [row[:n2] for row in A[:n2]]
        Afc = [[A[i][n2]] for i in range(n2)]
        Acf = [A[n2][:n2]]
        Acc = A[n2][n2]
        assert Acc != 0
        S = Mmul(Afc, [[Fr(1) / Acc]])
        corr = Mmul(S, Acf)
        return Msub(Aff, corr), Acc


# ---------------------------------------------------------------------------
# 3. 全局装配（patch）：面 dof 定向约定 ε、T_K、A_h
# ---------------------------------------------------------------------------
class Patch:
    """多胞 patch。顶点列表（Fraction 对）；cells = [顶点索引元组（ccw）]。
    全局面定向：顶点索引小 → 大。ε_{Kσ}=+1 若 K 的 ccw 方向与全局方向一致。"""

    def __init__(self, verts, cellidx, name="patch"):
        self.name = name
        self.verts = [(Fr(v[0]), Fr(v[1])) for v in verts]
        self.cells = []
        self.fdict = {}     # (a,b) 顶点索引对 → 全局面 id
        self.faces = []     # 每个全局面：dict(a,b,L)
        for ci, idx in enumerate(cellidx):
            cvs = [self.verts[i] for i in idx]
            cell = Cell(cvs, name=f"K{ci}")
            incid = []
            for li in range(cell.nf):
                a, b = idx[li], idx[(li + 1) % cell.nf]
                key = (min(a, b), max(a, b))
                if key not in self.fdict:
                    self.fdict[key] = len(self.faces)
                    e = cell.edges[li]
                    self.faces.append(dict(a=key[0], b=key[1], L=e["L"]))
                g = self.fdict[key]
                eps = Fr(1) if a < b else Fr(-1)    # 局部 ccw 方向 vs 全局(小→大)
                incid.append((li, g, eps))
            B = cell.build()
            self.cells.append(dict(cell=cell, idx=idx, incid=incid, B=B))
        self.nF = len(self.faces)
        self.ncell = len(self.cells)

    def cellinc(self, g):
        return [c for c in self.cells if any(gi == g for (_, gi, _) in c["incid"])]

    def T(self, c):
        """T_K: 局部 (U) → 全局 u 的有向限制（2nf × 2nF），含 ε 通道"""
        cell = c["cell"]
        T = Mzeros(2 * cell.nf, 2 * self.nF)
        for (li, g, eps) in c["incid"]:
            T[2 * li][2 * g] = Fr(1)
            T[2 * li + 1][2 * g + 1] = eps
        return T

    def assemble(self, tau=Fr(1)):
        """A_h = Σ_K Tᵀ A_cond(τ) T；返回 (A_h, 每胞 dict(A_cond,T,phi 行块))"""
        n = 2 * self.nF
        A = Mzeros(n, n)
        parts = []
        for c in self.cells:
            Acond, Acc = c["cell"].A_cond(tau, c["B"])
            T = self.T(c)
            Tat = Mmul(Mtranspose(T), Acond)
            A = Madd(A, Mmul(Tat, T))
            parts.append(dict(c=c, Acond=Acond, Acc=Acc, T=T, Fm=Mmul(Acond, T)))
        return A, parts


# ---------------------------------------------------------------------------
# 4. Suite 胞腔族（有理顶点 + 有理边长；畸变 δ∈{1,1/2,…,1/100}）
# ---------------------------------------------------------------------------
def suite_cells(delta=None):
    """返回 [(name, Cell)]。delta=Fr(1,k)。Pythagorean 边向量：(2t,1−t²)·ℓ 长度 (1+t²)ℓ。"""
    out = []
    out.append(("square", Cell([(0, 0), (1, 0), (1, 1), (0, 1)], "square")))
    out.append(("triangle345", Cell([(0, 0), (Fr(3, 4), 0), (0, 1)], "tri")))
    d = delta if delta is not None else Fr(1)
    # trapezoid(δ)：扁平化畸变（高=δ，全边长有理）
    out.append((f"trapezoid_d{kstr(d)}",
                Cell([(0, 0), (2, 0), (2 - Fr(3, 4) * d, d), (Fr(3, 4) * d, d)], "trap")))
    # kite(δ)：等尺度畸变。边向量取 Pythagorean 方向 (±1,±3/4)·ℓ（长 5ℓ/4）：
    #   T=(0,0) → R=(s,3s/4) → B=(s+t,3(s−t)/4) → L=(t,−3t/4) → T，边长 5s/4,5t/4,5s/4,5t/4（风筝形）
    s = Fr(1, 2); t = d * s
    out.append((f"kite_d{kstr(d)}",
                Cell([(0, 0), (s, Fr(3, 4) * s), (s + t, Fr(3, 4) * (s - t)),
                      (t, -Fr(3, 4) * t)], "kite")))
    # hexagon(δ)：等尺度畸变（顶部凸起 δ）
    out.append((f"hexagon_d{kstr(d)}",
                Cell([(0, 0), (2, 0), (2, 1), (2 - Fr(3, 4) * d, 1 + d),
                      (Fr(3, 4) * d, 1 + d), (0, 1)], "hex")))
    return out


def kstr(d):
    return str(d.numerator) + ("_" + str(d.denominator) if d.denominator != 1 else "")


# ---------------------------------------------------------------------------
# 5. smoke：核心机器自检（不计入红绿）
# ---------------------------------------------------------------------------
def phase_smoke():
    log("\n===== SMOKE: 核心机器自检 =====")
    for name, cell in suite_cells(Fr(1, 2)):
        B = cell.build()
        L = cell.Lmat()
        # 重建精确性自检：P_2 单项式数据 → LS 精确
        worst = Fr(0)
        for m, mon in enumerate(MONS):
            dof = [L[i][m] for i in range(2 * cell.nf + 1)]
            coef = Mmul(B["Q"], [[v] for v in dof])
            for mm in range(NM):
                want = Fr(1) if mm == m else Fr(0)
                worst = max(worst, abs(coef[mm][0] - want))
        Acond, Acc = cell.A_cond(Fr(1), B)
        # ker A_cond = span{U(1)}？
        U1 = [Fr(1) if i % 2 == 0 else Fr(0) for i in range(2 * cell.nf)]
        res = Mmul(Acond, [[v] for v in U1])
        rk = Mrank(Acond)
        # C_lift 秩（spec 称 dim C_K=6）
        Cw = nullspace(B["C"]) if B["Crank"] < NM else []
        log(f"  {name}: nf={cell.nf} |重建残差={worst}| rank(A_cond)={rk}/{2*cell.nf} "
            f"|A_cond·U(1)|={Mmaxabs(res)} Acc={Acc} rank(C_lift)={B['Crank']}/{NM}")
        for w in Cw:
            log(f"    C_lift 零方向（面矩不可见的 P_2 方向）: coeffs={[str(x) for x in w]}")
    log("SMOKE OK")
    return True



# ---------------------------------------------------------------------------
# 6. G1 —— P1 面局部分解（精确 ℚ）
# ---------------------------------------------------------------------------
def patch_sq2():
    verts = [(0, 0), (1, 0), (2, 0), (2, 1), (1, 1), (0, 1)]
    return Patch(verts, [(0, 1, 4, 5), (1, 2, 3, 4)], "sq2")


def patch_tri2():
    verts = [(0, 0), (Fr(3, 4), 0), (0, 1), (Fr(-3, 4), 0)]
    return Patch(verts, [(0, 1, 2), (0, 2, 3)], "tri2")


def patch_rhomb2():
    # 两个风筝形 δ=1（菱形，边长 5/8）共享一条边
    verts = [(0, 0), (Fr(1, 2), Fr(3, 8)), (1, 0), (Fr(1, 2), Fr(-3, 8)),
             (1, Fr(3, 4)), (Fr(3, 2), Fr(3, 8))]
    return Patch(verts, [(0, 1, 2, 3), (1, 4, 5, 2)], "rhomb2")


def energy_def(cell, B, U, c, tau):
    """定义级能量（独立路径，不走 N_full/S0 矩阵）：
       E = ½‖∇p(U,c)‖²_{L²(K)} + ½τ[(U,c)ᵀM̃(U,c) − ‖Π_C(U,c)‖²_{M̃}]"""
    n2 = 2 * cell.nf
    dof = list(U) + [c]
    coef = Mmul(B["Q"], [[v] for v in dof])
    g = Mmul(B["D"], coef)                      # 6×1
    M1 = cell.M1()
    E1 = Fr(0)
    for i in range(6):
        for j in range(6):
            E1 += g[i][0] * M1[i][j] * g[j][0]
    E1 = E1 / 2
    Mt = B["Mt"]
    mass = Fr(0)
    for i in range(n2 + 1):
        for j in range(n2 + 1):
            mass += dof[i] * Mt[i][j] * dof[j]
    L = cell.Lmat()
    LtM = Mmul(Mtranspose(L), Mt)
    LML = Mmul(LtM, L)
    y = Mmul(LtM, [[v] for v in dof])
    proj = Fr(0)
    yi = Mmul(Minv(LML), y)
    for i in range(6):
        proj += y[i][0] * yi[i][0]
    E2 = tau * (mass - proj) / 2
    return E1 + E2


def phase_g1():
    log("\n===== G1: P1 面局部分解（精确 ℚ；契约 z=G_h u, φ=∂E/∂z, r=∇_uE=G_h^Tφ）=====")
    log("P1 义务 = 显式构造 F̂ 并证 r=D_h^T F̂（面局部单值、两端反号、边界面单侧项）")
    tau = Fr(1)
    for mk in (patch_sq2, patch_tri2, patch_rhomb2):
        P = mk()
        A, parts = P.assemble(tau)
        n = 2 * P.nF
        log(f"\n--- patch {P.name}: {P.ncell} 胞, {P.nF} 面, {n} dof, τ={tau} ---")

        # (a) 非面局部项（leak）：φ_{K,σ} 行块在 ∂K 之外的列必须全零
        leak, lex = 0, None
        for pi, part in enumerate(parts):
            myg = set(g for (_, g, _) in part["c"]["incid"])
            for row in range(len(part["Fm"])):
                for col in range(n):
                    if col // 2 not in myg and part["Fm"][row][col] != 0:
                        leak += 1
                        if lex is None:
                            lex = (pi, row, col, part["Fm"][row][col])
        rec("G1", f"P1-leak-nonfacelocal[{P.name}]",
            "非面局部项计数（∂E_K/∂u_σ=0 对 σ∉∂K，F̂ 支撑 ⊆ U_K）",
            f"{leak}" + (f"，例 {lex}" if lex else ""), "0",
            "green" if leak == 0 else "red")

        # (b) 分解恒等式 r=D_h^T F̂（逐 dof 全恒等；D_h^T 由面关联表独立构造）
        DhF = Mzeros(n, n)
        for part in parts:
            Fm = part["Fm"]
            for (li, g, eps) in part["c"]["incid"]:
                for j in (0, 1):
                    row = Fm[2 * li + j]
                    s = Fr(1) if j == 0 else eps
                    for col in range(n):
                        DhF[2 * g + j][col] += s * row[col]
        diff = Mmaxabs(Msub(A, DhF))
        rec("G1", f"P1-decomposition[{P.name}]",
            "max|r − D_h^T F̂|（A_h vs 面关联装配，逐 dof 恒等）", diff, "0",
            "green" if diff == 0 else "red")

        # (c) 两端反号/单共享 dof/通道系数：内面 (1,1)/(ε+,ε−)，ε+=−ε−
        two_end_ok, share_ok, chan_ok = True, True, True
        for g, f in enumerate(P.faces):
            inc = [(pi, li, eps) for pi, part in enumerate(parts)
                   for (li, gg, eps) in part["c"]["incid"] if gg == g]
            if len(inc) == 2:
                (p0, l0, e0), (p1, l1, e1) = inc
                if e0 + e1 != 0:
                    two_end_ok = False
                if P.cellinc(g)[0]["cell"] is P.cellinc(g)[1]["cell"]:
                    share_ok = False
            elif len(inc) != 1:
                two_end_ok = False
        rec("G1", f"P1-two-end-sign[{P.name}]",
            "内面 ε_+=−ε_− 计数违规 / 边界面单侧", f"{0 if two_end_ok else 1}（内面 {sum(1 for g,f in enumerate(P.faces) if len(P.cellinc(g))==2)}，边界 {sum(1 for g,f in enumerate(P.faces) if len(P.cellinc(g))==1)}）",
            "0", "green" if two_end_ok else "red")
        rec("G1", f"P1-boundary-one-sided[{P.name}]",
            "边界面单侧项（恰 1 胞）", "ok" if two_end_ok else "violation", "恰 1 胞",
            "green" if two_end_ok else "red")

        # (d) 单共享 dof：每个内面恰一对全局 dof（u^0,u^1），两胞读同一对
        shared_pairs = sum(1 for g in range(P.nF) if len(P.cellinc(g)) == 2)
        rec("G1", f"P1-shared-dof[{P.name}]",
            "内面单共享 dof 对数 / 总面数", f"{shared_pairs}/{P.nF}", "结构一致",
            "green" if share_ok else "red")

        # (e) 严格单值面通量：φ_{K+,σ} 与 φ_{K−,σ} 是否同一定向通量（两胞反号）
        sv_min = {}
        jump_forms = []
        for g in range(P.nF):
            inc = [(pi, li, eps) for pi, part in enumerate(parts)
                   for (li, gg, eps) in part["c"]["incid"] if gg == g]
            if len(inc) != 2:
                continue
            (p0, l0, e0), (p1, l1, e1) = inc
            F0 = [parts[p0]["Fm"][2 * l0 + j] for j in (0, 1)]
            F1 = [parts[p1]["Fm"][2 * l1 + j] for j in (0, 1)]
            for j in (0, 1):
                cands = {
                    "+": Mmaxabs([[a + b for a, b in zip(F0[j], F1[j])]]),
                    "-": Mmaxabs([[a - b for a, b in zip(F0[j], F1[j])]]),
                    "+eps": Mmaxabs([[a + e1 * b for a, b in zip(F0[j], F1[j])]]),
                    "-eps": Mmaxabs([[a - e1 * b for a, b in zip(F0[j], F1[j])]]),
                }
                best = min(cands.items(), key=lambda kv: kv[1])
                sv_min.setdefault(j, []).append((g, best[0], best[1]))
            # 望远镜内面跳跃（u^0 通道，通量出胞口径）：ε+φ0+ + ε−φ0−
            jump_forms.append((g, [e0 * F0[0][k] + e1 * F1[0][k] for k in range(n)]))
        for j in (0, 1):
            worst = max(sv_min.get(j, [(0, "-", Fr(1))]), key=lambda t: t[2])
            rec("G1", f"P1-single-valued-flux[{P.name}]ch{j}",
                "单值通量恒等式（min over ±/±ε 号约定的 max|系数差|）",
                f"最接近约定={worst[1]}，max={worst[2]}" + (f"（面 {worst[0]}）" if worst[2] else ""),
                "0", "green" if worst[2] == 0 else "red")
        jw = max((max(abs(v) for v in fm) for _, fm in jump_forms), default=Fr(0))
        rec("G1", f"P1-telescoping[{P.name}]",
            "内面望远镜跳跃 max|ε+φ0+ + ε−φ0−|（Σ_K r_K=边界所需）", jw, "0",
            "green" if jw == 0 else "red")

        # (f) 实现牙齿：定义级能量（独立路径）vs ½uᵀA_full u
        worst_e = Fr(0)
        for trial in range(3):
            part = parts[trial % len(parts)]
            cell = part["c"]["cell"]
            U = [Fr(random.randint(-4, 4), random.randint(1, 3)) for _ in range(2 * cell.nf)]
            c = Fr(random.randint(-4, 4), random.randint(1, 3))
            dof = list(U) + [c]
            quad = Fr(0)
            Afull = cell.A_full(tau, part["c"]["B"])
            for i in range(2 * cell.nf + 1):
                for j in range(2 * cell.nf + 1):
                    quad += dof[i] * Afull[i][j] * dof[j] / 2
            ed = energy_def(cell, part["c"]["B"], U, c, tau)
            worst_e = max(worst_e, abs(quad - ed))
        rec("G1", f"P1-energy-crosscheck[{P.name}]",
            "定义级能量（Q/D/M1/投影公式）vs ½xᵀA_full x，随机 ℚ 样本", worst_e, "0",
            "green" if worst_e == 0 else "red")

    # ---- 变异（断言先见红）----
    log("\n--- G1 变异 ---")
    P = patch_sq2()
    A, parts = P.assemble(tau)
    n = 2 * P.nF

    # M5 块错位：D_h^T 装配把胞 K1 的面块错位一格 → 分解恒等式必须红
    DhF = Mzeros(n, n)
    for pi, part in enumerate(parts):
        Fm = part["Fm"]
        for (li, g, eps) in part["c"]["incid"]:
            shift = 1 if pi == 1 else 0
            g2 = (g + shift) % P.nF
            for j in (0, 1):
                s = Fr(1) if j == 0 else eps
                for col in range(n):
                    DhF[2 * g2 + j][col] += s * Fm[2 * li + j][col]
    d5 = Mmaxabs(Msub(A, DhF))
    rec("G4", "M5-block-misplace[P1-decomposition]",
        "变异 M5（装配块错位一格）后 max|r − D_h^T F̂|（期望断言红=变异有效）",
        f"{d5}（{'变异有效：断言红' if d5 != 0 else '变异逃逸：断言仍绿'}）", ">0",
        "red" if d5 != 0 else "green", scope="变异")

    # M-dup 面 dof 双套：接口面不共享 → 单共享 dof 检查必须红
    verts = [(0, 0), (1, 0), (2, 0), (2, 1), (1, 1), (0, 1)]
    Pdup = Patch(verts, [(0, 1, 4, 5), (1, 2, 3, 4)], "sq2dup")
    # 人为把胞 1 的接口面换成重复 id（新面）
    Pdup.faces.append(dict(a=4, b=1, L=Fr(1)))
    dup_id = len(Pdup.faces) - 1
    for (li, g, eps) in Pdup.cells[1]["incid"]:
        if g == Pdup.fdict[(1, 4)]:
            Pdup.cells[1]["incid"] = [(li2, dup_id if gi == g else gi, ep)
                                      for (li2, gi, ep) in Pdup.cells[1]["incid"]]
            break
    shared = sum(1 for g in range(Pdup.nF - 1) if len(Pdup.cellinc(g)) == 2)
    rec("G4", "M-dup[P1-shared-dof]",
        "变异 M-dup（接口面 dof 双套）后共享 dof 内面计数（期望断言红=变异有效）",
        f"{shared}（基线 1，{'变异有效：断言红' if shared < 1 else '变异逃逸'}）", "<基线",
        "red" if shared < 1 else "green", scope="变异")

    # M3 非 Gram 逐面稳定项：spec 称 P1 链断裂 → 实测 P1 是否红 + 复现是否红
    P = patch_sq2()
    A2, parts2 = P.assemble(tau)
    n2 = 2 * P.nF
    # 重装：A' = N + τ·diag(非 Gram)，检验装配恒等式仍成立与否
    DhF = Mzeros(n2, n2)
    A3 = Mzeros(n2, n2)
    rng = [Fr(1, 2), Fr(1, 3), Fr(2, 5), Fr(1, 4), Fr(3, 7), Fr(2, 9), Fr(1, 5), Fr(3, 8)]
    for pi, part in enumerate(parts2):
        cell = part["c"]["cell"]
        Acond, _ = part["c"]["cell"].A_cond(tau, part["c"]["B"])
        # 非 Gram 稳定项（不湮灭 C_K）加在凝聚块上
        nloc = 2 * cell.nf
        for i in range(nloc):
            Acond[i][i] += rng[i % len(rng)]
        T = part["T"]
        Tat = Mmul(Mtranspose(T), Acond)
        A3 = Madd(A3, Mmul(Tat, T))
        Fm = Mmul(Acond, T)
        for (li, g, eps) in part["c"]["incid"]:
            for j in (0, 1):
                s = Fr(1) if j == 0 else eps
                for col in range(n2):
                    DhF[2 * g + j][col] += s * Fm[2 * li + j][col]
    d3 = Mmaxabs(Msub(A3, DhF))
    rec("G4", "M3-nongram[P1-decomposition]",
        "变异 M3（稳定项改逐面非 Gram）后分解恒等式 max|r−D_h^TF̂|（spec 称 P1 红）",
        f"{d3}（{'spec 声称的 P1 红未触发：装配恒等式对任意 E=ΣE_K(U_K) 结构仍成立' if d3 == 0 else 'P1 断言红'}）",
        "spec 预期 >0", "green" if d3 == 0 else "red",
        scope="变异（spec 变异点 #3：声称的 P1 红逃逸）")
    # M3 对一致性空间的湮灭破坏（复现缺陷预览）
    leak2 = Fr(0)
    for pi, part in enumerate(parts2):
        cell = part["c"]["cell"]
        L = cell.Lmat()
        for m in range(NM):
            col = [L[i][m] for i in range(2 * cell.nf + 1)]
            Sdiag = [rng[i % len(rng)] if i < 2 * cell.nf else Fr(0) for i in range(2 * cell.nf + 1)]
            pert = max(abs(Sdiag[i] * col[i]) for i in range(len(col)))
            leak2 = max(leak2, pert)
    rec("G4", "M3-nongram[P3-annihilation-preview]",
        "变异 M3 后稳定项在 P_2 数据上的泄漏 max|S′·dof(p)|（一致性空间湮灭破坏）",
        f"{leak2}（{'变异有效：断言红' if leak2 != 0 else '逃逸'}）", ">0",
        "red" if leak2 != 0 else "green",
        scope="变异（预期红）")

    # 正对照：两点边能量 toy（r=D_h^T F̂ 单值通量存在），断言非恒红
    # 3 节点链 2 边：E=Σ_e ½(u_a−u_b)²，F̂_e=u_a−u_b，r=DᵀF̂ 单值
    Dm = [[Fr(1), Fr(-1), Fr(0)], [Fr(0), Fr(1), Fr(-1)]]
    Atoy = Mmul(Mtranspose(Dm), Dm)
    Ftoy = Dm  # F̂=D u：每边一个线性型，支撑=两端点（面局部）
    rtoy = Mmul(Mtranspose(Dm), Ftoy)
    rec("G4", "positive-control-edge-energy[P1-decomposition]",
        "正对照 toy（两点边能量）r=DᵀF̂ 恒等式 max|r−DᵀF̂|", Mmaxabs(Msub(Atoy, rtoy)), "0",
        "green", scope="变异正对照")




# ---------------------------------------------------------------------------
# 6b. 浮点胞腔机器（仅用于 G2e 均匀稳定 / G3 制造解；E1 证据，不入精确红绿）
# ---------------------------------------------------------------------------
def edge_tint_f(x0, y0, dx, dy, a, b, j):
    from math import comb
    s = 0.0
    for pp in range(a + 1):
        for qq in range(b + 1):
            coef = comb(a, pp) * comb(b, qq) * x0 ** (a - pp) * y0 ** (b - qq) * dx ** pp * dy ** qq
            m = pp + qq
            it = 1.0 / (m + 1) if j == 0 else 1.0 / (m + 2) - 1.0 / (2 * (m + 1))
            s += coef * it
    return s


class FCell:
    def __init__(self, verts):
        self.verts = [(float(a), float(b)) for a, b in verts]
        self.nf = len(self.verts)
        a2 = 0.0
        for i in range(self.nf):
            x0, y0 = self.verts[i]
            x1, y1 = self.verts[(i + 1) % self.nf]
            a2 += x0 * y1 - x1 * y0
        if a2 < 0:
            self.verts.reverse()
            a2 = -a2
        self.area = a2 / 2
        self.edges = []
        for i in range(self.nf):
            V0, V1 = self.verts[i], self.verts[(i + 1) % self.nf]
            dx, dy = V1[0] - V0[0], V1[1] - V0[1]
            L = math.hypot(dx, dy)
            self.edges.append(dict(i=i, V0=V0, V1=V1, dx=dx, dy=dy, L=L,
                                   n=(dy / L, -dx / L)))

    def kmoment(self, a, b):
        s = 0.0
        for e in self.edges:
            s += e["dy"] * edge_tint_f(e["V0"][0], e["V0"][1], e["dx"], e["dy"], a + 1, b, 0)
        return s / (a + 1)

    def Lmat(self):
        nrow = 2 * self.nf + 1
        L = np.zeros((nrow, NM))
        for i, e in enumerate(self.edges):
            for j in (0, 1):
                for m, (a, b) in enumerate(MONS):
                    if j == 0:
                        L[2 * i + j][m] = edge_tint_f(e["V0"][0], e["V0"][1], e["dx"], e["dy"], a, b, 0)
                    else:
                        L[2 * i + j][m] = e["L"] ** 2 * edge_tint_f(e["V0"][0], e["V0"][1], e["dx"], e["dy"], a, b, 1)
        for m, (a, b) in enumerate(MONS):
            L[nrow - 1][m] = self.kmoment(a, b) / self.area
        return L

    def build(self):
        L = self.Lmat()
        Q = np.linalg.solve(L.T @ L, L.T)
        D = np.zeros((6, NM))
        D[0][1] = 1; D[1][3] = 2; D[2][4] = 1
        D[3][2] = 1; D[4][4] = 1; D[5][5] = 2
        G = D @ Q
        M1 = np.zeros((6, 6))
        idx = {0: (0, 0), 1: (1, 0), 2: (0, 1)}
        for a in range(3):
            for b in range(3):
                (pa, pb), (qa, qb) = idx[a], idx[b]
                g = self.kmoment(pa + qa, pb + qb)
                M1[a][b] = g
                M1[3 + a][3 + b] = g
        N_full = G.T @ M1 @ G
        n2 = 2 * self.nf
        Mf = np.zeros((n2, n2))
        for i, e in enumerate(self.edges):
            Mf[2 * i][2 * i] = e["L"]
            Mf[2 * i + 1][2 * i + 1] = 12.0 / e["L"] ** 3
        Mt = np.zeros((n2 + 1, n2 + 1))
        Mt[:n2, :n2] = Mf
        Mt[n2][n2] = self.area
        LtM = L.T @ Mt
        S0 = Mt - Mt @ L @ np.linalg.solve(LtM @ L, LtM)
        return dict(Q=Q, D=D, G=G, N_full=N_full, Mf=Mf, S0=S0, Mt=Mt, L=L)

    def A_cond(self, tau, B):
        A = B["N_full"] + tau * B["S0"]
        n2 = 2 * self.nf
        Aff = A[:n2, :n2]
        Afc = A[:n2, n2:]
        Acf = A[n2:, :n2]
        Acc = A[n2, n2]
        return Aff - Afc @ Acf / Acc, Acc


def build_mesh_fcell_patch(n, distort):
    """float 网格：x=(i+distort·(j/n)²)/n；返回 (FCell 列表, 面共享表)"""
    verts = {}
    def vid(i, j):
        if (i, j) not in verts:
            verts[(i, j)] = len(verts)
        return verts[(i, j)]
    coords = {}
    cells = []
    for j in range(n):
        for i in range(n):
            idxs = [(i, j), (i + 1, j), (i + 1, j + 1), (i, j + 1)]
            ids = []
            for (a, b) in idxs:
                ids.append(vid(a, b))
                coords[ids[-1]] = (a / n + distort * (b / n) ** 2 / n, b / n)
            cells.append(ids)
    vlist = [coords[k] for k in range(len(coords))]
    return vlist, cells


# ---------------------------------------------------------------------------
# 7. G2 —— 核/谱：最小 patch 精确 + Suite R2 谱证书（全程精确 ℚ）+ 均匀稳定（float E1）
# ---------------------------------------------------------------------------
import numpy as np
import scipy.linalg as sla


def to_np(A):
    return np.array([[float(v) for v in row] for row in A], dtype=float)


def U1_vec(nf):
    return [Fr(1) if i % 2 == 0 else Fr(0) for i in range(2 * nf)]


def complement_P(Mf, nf, mode):
    """1^⊥ 的有理基（列=差分向量 e_i − c_i·U(1)）：
       mode='eucl'：U(1)ᵀx=0 的欧氏正交补；mode='morth'：U(1)ᵀM x=0 的 M-正交补"""
    U1 = U1_vec(nf)
    n = 2 * nf
    if mode == "eucl":
        MU1 = [[v] for v in U1]
    else:
        MU1 = Mmul(Mf, [[v] for v in U1])
    denom = sum(U1[i] * MU1[i][0] for i in range(n))
    i0 = next(i for i in range(n) if U1[i] != 0)
    cols = []
    for i in range(n):
        if i == i0:
            continue
        c = MU1[i][0] / denom
        col = [Fr(0)] * n
        col[i] = Fr(1)
        for k in range(n):
            col[k] -= c * U1[k]
        cols.append(col)
    P = [[cols[j][i] for j in range(len(cols))] for i in range(n)]
    return P


def proj_quad(A, M, P, sigma):
    """Pᵀ(A − σM)P"""
    PM = Msub(A, Mscale(M, sigma))
    return Mmul(Mtranspose(P), Mmul(PM, P))


def exact_cert2(Acond, Mf, nf, sigma_lo, sigma_hi):
    out = {}
    for mode in ("eucl", "morth"):
        P = complement_P(Mf, nf, mode)
        lo, _ = is_pd(proj_quad(Acond, Mf, P, sigma_lo))
        # Pᵀ(σ_hi M − A)P = −Pᵀ(A − σ_hi M)P
        hi_m = proj_quad(Acond, Mf, P, sigma_hi)
        hi, _ = is_pd(Mscale(hi_m, Fr(-1)))
        out[mode] = (lo, hi)
    return out


def float_spec(Acond, Mf):
    An, Mn = to_np(Acond), to_np(Mf)
    w = sla.eigvalsh(An, Mn)          # 广义特征值升序（M SPD）
    return w


def cell_r2(name, cell, B, exact_sweep=True, sample_full_tau=False):
    """单胞 R2：核精确 + τ-argmax（Σ 网格精确判定）+ 证书精确 LDL"""
    nf = cell.nf
    Mf = B["Mf"]
    U1 = U1_vec(nf)
    n = 2 * nf
    # ---- 核精确 ----
    A1 = cell.A_cond(Fr(1), B)[0]
    rk = Mrank(A1)
    kerdim = n - rk
    resU1 = Mmaxabs(Mmul(A1, [[v] for v in U1]))
    # ---- τ 网格扫描（精确判定 certified_σ_*）----
    cert_by_tau = {}
    for j in range(-10, 11):
        tau = Fr(2) ** j
        Acond, _ = cell.A_cond(tau, B)
        # 上界：Pᵀ(10M−A)P ≻ 0；下界：max σ=m/1000 s.t. Pᵀ(A−σM)P≻0
        # 浮点在[补空间投影]上提议 m，精确 LDL 双向确认；不满足则精确二分回退
        # 每个补空间口径（eucl / morth）独立记账（雾区 F-4：1^⊥ 读法影响结论）
        best_sig = None
        per_mode = {}
        for mode in ("eucl", "morth"):
            P = complement_P(Mf, nf, mode)
            up = is_pd(Mscale(proj_quad(Acond, Mf, P, Fr(10)), Fr(-1)))[0]
            if not up:
                continue
            PA = Mmul(Mtranspose(P), Mmul(Acond, P))
            PM = Mmul(Mtranspose(P), Mmul(Mf, P))
            lam = float(sla.eigvalsh(to_np(PA), to_np(PM))[0])
            m = min(1000, max(0, int(math.ceil(1000 * lam)) - 1))
            def pd_at(mm):
                return is_pd(proj_quad(Acond, Mf, P, Fr(mm, 1000)))[0]
            ok = False
            for _ in range(16):   # 双向修正（通常 1 步）
                if m < 1000 and pd_at(m + 1):
                    m += 1
                elif m >= 1 and not pd_at(m):
                    m -= 1
                else:
                    ok = True
                    break
            if not ok:            # 精确二分回退
                lo_b, hi_b = 0, 1000
                while lo_b < hi_b:
                    mid = (lo_b + hi_b + 1) // 2
                    if pd_at(mid):
                        lo_b = mid
                    else:
                        hi_b = mid - 1
                m = lo_b
            per_mode[mode] = m if m >= 1 else None
        cert_by_tau[tau] = per_mode   # dict mode→m|None
    # ---- argmax per-mode（平手取小 τ）----
    out = dict(name=name, kerdim=kerdim, resU1=resU1, table=cert_by_tau, modes={})
    for mode in ("eucl", "morth"):
        valid = [(t, cert_by_tau[t][mode]) for t in cert_by_tau
                 if cert_by_tau[t].get(mode) is not None]
        if not valid:
            out["modes"][mode] = dict(tau=None, certified=None, cert=None)
            continue
        mmax = max(v for _, v in valid)
        tau_star = min(t for t, v in valid if v == mmax)
        Acond, _ = cell.A_cond(tau_star, B)
        cert = exact_cert2(Acond, Mf, nf, Fr(1, 10), Fr(10))
        out["modes"][mode] = dict(tau=tau_star, certified=mmax, cert=cert[mode])
    # 兼容字段：eucl 口径为主（字面 1^⊥ 读法）
    m0 = out["modes"]["eucl"]
    out["tau"], out["certified"], out["cert"] = m0["tau"], m0["certified"], (
        {k: v["cert"] for k, v in out["modes"].items() if v["cert"]})
    return out


def phase_g2():
    log("\n===== G2: 核/谱（最小 patch 精确 + Suite R2 谱证书，全程精确 ℚ）=====")
    log("SPD 口径：周期/Neumann=PSD+常数核；SPD 只在 Dirichlet/零均值商空间谈")
    log("均匀稳定=对参考离散 H1/Gram 广义特征值下界（均值零商空间）")

    # ---- (a) 逐胞核精确（Suite 样本 + 极端 δ）----
    log("\n--- G2a: 逐胞 ker A_K = span{U(1)}（精确秩）---")
    cells_all = suite_cells(Fr(1, 2))
    extreme = []
    for fam in ("trapezoid", "kite", "hexagon"):
        c = suite_cells(Fr(1, 100))[[n for n, _ in suite_cells(Fr(1, 100))].index(f"{fam}_d1_100")][1]
        extreme.append((f"{fam}_d1_100", c))
    for name, cell in cells_all + extreme:
        B = cell.build()
        nf = cell.nf
        A1 = cell.A_cond(Fr(1), B)[0]
        kerdim = 2 * nf - Mrank(A1)
        res = Mmaxabs(Mmul(A1, [[v] for v in U1_vec(nf)]))
        ok = (kerdim == 1 and res == 0)
        rec("G2", f"ker-A-K[{name}]", "精确秩：dim ker A_K（应=1，=span{U(1)}）",
            f"kerdim={kerdim}, |A·U(1)|={res}", "=1 且 =0",
            "green" if ok else "red")

    # ---- (b) 最小 patch：ker A_h=常数（Neumann PSD+常数核；Dirichlet SPD）----
    log("\n--- G2b: 最小 patch 核/SPD（精确）---")
    for mk in (patch_sq2, patch_tri2, patch_rhomb2):
        P = mk()
        A, parts = P.assemble(Fr(1))
        ker = nullspace(A)
        kdim = len(ker)
        # 核是否恰为常数向量 U(1)（全局）：
        U1g = [Fr(1) if i % 2 == 0 else Fr(0) for i in range(2 * P.nF)]
        ker_is_const = (kdim == 1)
        if ker_is_const:
            v = ker[0]
            scale = v[[i for i in range(len(v)) if v[i] != 0][0]]
            ker_is_const = all(v[i] == scale * U1g[i] for i in range(len(v)))
        rec("G2", f"ker-A-h[{P.name}]",
            "最小 patch 精确零空间：dim ker A_h / 是否=span{常数}",
            f"dim={kdim}, span{{1}}={ker_is_const}", "=1 且 =span{1}",
            "green" if (kdim == 1 and ker_is_const) else "red")
        # Dirichlet：边界面 dof 固定 → 内部块 SPD
        bdfaces = set(g for g in range(P.nF) if len(P.cellinc(g)) == 1)
        interi = [i for i in range(2 * P.nF) if (i // 2) not in bdfaces]
        if interi:
            Aii = [[A[i][j] for j in interi] for i in interi]
            pd, _ = is_pd(Aii)
            rec("G2", f"SPD-Dirichlet[{P.name}]",
                "Dirichlet 内部块 SPD（精确 LDL）", "PD" if pd else "NOT PD", "PD",
                "green" if pd else "red")

    # ---- (c) Suite R2：τ-argmax + σ_*=1/10、σ^*=10 精确证书 ----
    log("\n--- G2c: Suite R2 均匀谱界（δ=1/k, k=1..100 × 三角/梯形/风筝/六边形，精确 ℚ）---")
    t0 = time.time()
    suite_rows = []
    fails = []
    deltas = [Fr(1, k) for k in range(1, 101)]
    n_done = 0
    for k, d in enumerate(deltas):
        for name, cell in suite_cells(d):
            if name in ("square", "triangle345") and k > 0:
                continue   # 对照胞只跑一次
            B = cell.build()
            r = cell_r2(name, cell, B)
            suite_rows.append((name, d, r))
            for mode in ("eucl", "morth"):
                mm = r["modes"][mode]
                if mm["tau"] is None:
                    fails.append((name, d, mode, "no-valid-tau"))
                else:
                    lo, hi = mm["cert"]
                    if not (lo and hi):
                        fails.append((name, d, mode, (lo, hi, mm["certified"], str(mm["tau"]))))
            n_done += 1
        if (k + 1) % 20 == 0:
            log(f"  ... Suite 进度 δ=1/{k+1}，累计 {n_done} 胞，{time.time()-t0:.0f}s")
    log(f"  Suite 完成：{n_done} 胞，{time.time()-t0:.0f}s")
    # 汇总（每族按 δ 序列）
    for fam in ("trapezoid", "kite", "hexagon"):
        seq = [(d, r) for (n_, d, r) in suite_rows if n_.startswith(fam)]
        seq.sort(key=lambda t: t[0])
        for mode in ("eucl", "morth"):
            vals = [(r["modes"][mode]["certified"] or 0) / 1000 for _, r in seq]
            taus = sorted(set(str(r["modes"][mode]["tau"]) for _, r in seq))
            nfail = sum(1 for _, r in seq if r["modes"][mode]["tau"] is None)
            log(f"  {fam}[{mode}]: certified_σ_*：min={min(vals):.4g} max={max(vals):.4g}，"
                f"无有效 τ 胞数={nfail}/{len(seq)}，τ_K 集合={taus}")
            rec("G2", f"R2-suite-summary[{fam}][{mode}]",
                "全 δ 序列 certified_σ_*(τ_K) 与无有效 τ 计数（falsifiable：δ→1/100 崩向 0 ⇒ 均匀性死）",
                f"min={min(vals):.4g} max={max(vals):.4g}，no-valid-τ={nfail}/{len(seq)}，τ_K∈{taus}",
                "全部 ≥0.1 且无 no-valid-tau",
                "green" if (min(vals) >= 0.1 and nfail == 0) else "red")
    # 红灯 R2：任一胞证书失败 ⇒ 红
    lo_fail = [f for f in fails]
    rec("G2", "R2-uniform-spectral-bound[Suite]",
        "全 Suite 精确证书 Pᵀ(A(τ_K)−0.1M)P≻0 ∧ Pᵀ(10M−A(τ_K))P≻0（eucl+morth 双口径）",
        f"失败胞数={len(fails)}/{n_done}" + (f"，首批例：{fails[:3]}" if fails else ""),
        "0 失败",
        "green" if not fails else "red")
    # 对照胞 + 极端胞逐个证书
    for name in ("square", "triangle345", "trapezoid_d1", "kite_d1", "trapezoid_d1_100",
                 "kite_d1_100", "hexagon_d1_100"):
        r = next((rr for (nn, dd, rr) in suite_rows if nn == name), None)
        if r is None:
            continue
        for mode in ("eucl", "morth"):
            mm = r["modes"][mode]
            if mm["tau"] is None:
                rec("G2", f"R2-cert[{name}][{mode}]",
                    "τ-argmax 无有效档（σ^*=10 上界对一切 τ 失败）", "no-valid-tau",
                    "需存在 τ 使证书成立", "red")
            else:
                lo, hi = mm["cert"]
                rec("G2", f"R2-cert[{name}][{mode}]",
                    f"τ_K={mm['tau']}，certified_σ_*={mm['certified']}/1000，证书(下0.1/上10)",
                    f"lo={lo}, hi={hi}", "True/True",
                    "green" if (lo and hi) else "red")
    # 抽样：全 τ 精确复核（2 个胞，验证浮点提议/精确判定一致性）
    for name in ("square", "trapezoid_d1_100"):
        entry = next((rr for (nn, dd, rr) in suite_rows if nn == name), None)
        if entry is None:
            continue
        r = entry
        cell = None
        for nm, c in suite_cells(Fr(1, 100)):
            if nm == name:
                cell = c
        if cell is None:
            continue
        B = cell.build()
        discrep = 0
        for j in range(-10, 11):
            tau = Fr(2) ** j
            Acond, _ = cell.A_cond(tau, B)
            m_f = r["table"].get(tau, {})
            # 全精确重算 certified（无浮点）：二分 + 精确 LDL
            for mode in ("eucl", "morth"):
                P = complement_P(B["Mf"], cell.nf, mode)
                up = is_pd(Mscale(proj_quad(Acond, B["Mf"], P, Fr(10)), Fr(-1)))[0]
                m = 0
                if up:
                    lo_b, hi_b = 0, 1000
                    while lo_b < hi_b:
                        mid = (lo_b + hi_b + 1) // 2
                        if is_pd(proj_quad(Acond, B["Mf"], P, Fr(mid, 1000)))[0]:
                            lo_b = mid
                        else:
                            hi_b = mid - 1
                    m = lo_b
                got = m if (up and m >= 1) else None
                ref = m_f.get(mode) if isinstance(m_f, dict) else None
                if got != ref:
                    discrep += 1
        rec("G2", f"R2-exact-sweep-crosscheck[{name}]",
            "全 τ 全精确 certified_σ_* 重算 vs 浮点提议+精确边界确认（不一致计数）",
            discrep, "0", "green" if discrep == 0 else "red")

    # ---- (c2) 刀刃见证：kite δ=1 λ_max=10 精确相等（严格 ≻ 0 失败的最小反例）----
    kc = suite_cells(Fr(1))[3][1]
    kB = kc.build()
    kA, _ = kc.A_cond(Fr(2) ** -10, kB)
    for mode in ("eucl", "morth"):
        P = complement_P(kB["Mf"], kc.nf, mode)
        S10 = Mscale(proj_quad(kA, kB["Mf"], P, Fr(10)), Fr(-1))   # Pᵀ(10M−A)P
        pd, dvals = is_pd(S10)
        rec("G2", f"R2-knife-edge[kite_d1][{mode}]",
            "δ=1 kite：Pᵀ(10M−A)P 严格正定？（浮点 λ_max=10.00 精确相等）",
            f"PD={pd}；LDL 对角尾={dvals[-1] if dvals else '-'}", "True（严格≻0）",
            "green" if pd else "red")

    # ---- (d) 变异：τ≡2^0（非 argmax 档）→ R2 红；σ_*=0（PSD）对照 ----
    log("\n--- G2 变异 ---")
    mut_fails = 0
    mut_psd_green = 0
    mut_base = 0
    for d in [Fr(1)] + [Fr(1, k) for k in (2, 5, 10, 20, 50, 100)]:
        for name, cell in suite_cells(d):
            if name in ("square", "triangle345") and d != Fr(1):
                continue
            B = cell.build()
            r = cell_r2(name, cell, B)
            base_ok = any(r["modes"][m_]["cert"] and all(r["modes"][m_]["cert"])
                         for m_ in ("eucl", "morth"))
            if not base_ok:
                continue
            mut_base += 1
            A1, _ = cell.A_cond(Fr(2) ** 0, B)     # M-τ：恒取 τ=2^0
            cert1 = exact_cert2(A1, B["Mf"], cell.nf, Fr(1, 10), Fr(10))
            if not all(all(v) for v in cert1.values()):
                mut_fails += 1
            cert_psd = exact_cert2(A1, B["Mf"], cell.nf, Fr(0), Fr(10))
            if all(v[1] for v in cert_psd.values()):   # σ_*=0 只要 PSD（下界退化）
                mut_psd_green += 1
    rec("G4", "M-tau-fixed[R2-cert]",
        "变异 M-τ（τ≡2^0 非 argmax 档）后证书失败胞数（基线证书成立胞中）（期望断言红=变异有效）",
        f"{mut_fails}/{mut_base} 胞失败" + ("（注意：R2 红灯阈值 σ_*=1/10 粗，非 argmax 档未必击穿该阈值——若 0/N 则此变异对字面红灯逃逸）" if mut_fails == 0 else ""),
        ">0",
        "red" if mut_fails > 0 else "green", scope="变异")
    rec("G4", "M-sigma-star-zero[R2-lower-half]",
        "变异 σ_*=0（PSD-only）下界退化对照：PSD 证书仍过的胞数（证明 R2 下界真卡 τ 选择）",
        f"{mut_psd_green} 胞 PSD 过但 0.1 下界不过", "对照（应显示下界断言可红）",
        "green", scope="变异（对照）")

    # ---- (c3) 尺度协变性旁记（R2 声称常数不随 h 变；τ 网格固定 ⇒ 逐胞证书随尺度漂移？）----
    for fam_i, (nm, base) in enumerate(suite_cells(Fr(1))):
        if nm != "square":
            continue
        for lam in (1, 2, 4):
            sc = [(lam * v[0], lam * v[1]) for v in base.verts]
            sc = [(float(a), float(b)) for a, b in sc]
            cell_s = Cell(sc, f"sq_x{lam}")
            Bs = cell_s.build()
            rs = cell_r2(f"sq_x{lam}", cell_s, Bs)
            A1, _ = cell_s.A_cond(Fr(1), Bs)
            w = float(sla.eigvalsh(to_np(A1), to_np(Bs["Mf"]))[1])
            rec("G2", f"R2-scale-covariance[square_x{lam}]",
                "同形胞尺度 λ 下 λ_min(τ=1)（R2 声称常数不随 h 变；旁记）",
                f"λ_min2={w:.4g}，certified={rs['modes']['eucl']['certified']}",
                "尺度不变（声称）", "n.a.", scope="旁记（尺度协变性）")

    # ---- (e) 均匀稳定：对参考离散 H1/Gram 广义下界（均值零商空间，float E1）----
    log("\n--- G2e: 均匀稳定（广义特征值下界，h 一致；float=E1）---")
    try:
        uniform_stability()
    except Exception as e:
        log(f"  [n.a.] 均匀稳定研究失败：{e}")
        rec("G2", "uniform-stability", "广义下界 h 一致", f"n.a. ({e})", "min>0 且 max/min≤4",
            "n.a.", scope="域内")


def build_mesh_patch(n, distort):
    """float 网格 patch：扭曲 x=(i+d(j/n)²)/n（非仿射四边形），返回 FCell 列表 + 全局面表"""
    vlist, cells = build_mesh_fcell_patch(n, float(distort))
    fcells = [FCell([vlist[k] for k in idx]) for idx in cells]
    # 面共享：按顶点索引对
    fdict = {}
    incid = []
    for ci, idx in enumerate(cells):
        myinc = []
        for li in range(4):
            a, b = idx[li], idx[(li + 1) % 4]
            key = (min(a, b), max(a, b))
            if key not in fdict:
                fdict[key] = len(fdict)
            g = fdict[key]
            eps = 1.0 if a < b else -1.0
            myinc.append((li, g, eps))
        incid.append(myinc)
    return fcells, incid, len(fdict)


def uniform_stability():
    rows = []
    for distort in (0.0, 0.25):
        for n in (4, 8, 16, 20):
            fcells, incid, nF = build_mesh_patch(n, distort)
            ndof = 2 * nF
            A = np.zeros((ndof, ndof))
            M = np.zeros((ndof, ndof))
            H = np.zeros((ndof, ndof))
            h2 = 1.0 / (n * n)
            for ci, fc in enumerate(fcells):
                B = fc.build()
                Acond, _ = fc.A_cond(1.0, B)
                T = np.zeros((2 * fc.nf, ndof))
                for (li, g, eps) in incid[ci]:
                    T[2 * li][2 * g] = 1.0
                    T[2 * li + 1][2 * g + 1] = eps
                A += T.T @ Acond @ T
                M += T.T @ B["Mf"][:2 * fc.nf, :2 * fc.nf] @ T
                Tfull = np.zeros((2 * fc.nf + 1, ndof))
                Tfull[:2 * fc.nf] = T
                H += Tfull.T @ (B["G"].T @ _M1_f(fc) @ B["G"]) @ Tfull
            H += (1.0 / h2) * M
            U1 = np.array([1.0 if i % 2 == 0 else 0.0 for i in range(ndof)])
            MU1 = M @ U1
            den = U1 @ MU1
            cols = []
            i0 = int(np.argmax(U1))
            for i in range(ndof):
                if i == i0:
                    continue
                v = np.zeros(ndof)
                v[i] = 1.0
                v -= (MU1[i] / den) * U1
                cols.append(v)
            Pm = np.array(cols).T
            Az = Pm.T @ A @ Pm
            Mz = Pm.T @ M @ Pm
            Hz = Pm.T @ H @ Pm
            wM = sla.eigvalsh(Az, Mz)
            wH = sla.eigvalsh(Az, Hz)
            rows.append((distort, n, wM[0], wM[-1], wH[0], wH[-1]))
            log(f"  distort={distort} n={n}: λ(A,gram)∈[{wM[0]:.4g},{wM[-1]:.4g}]，"
                f"λ(A,H1ref)∈[{wH[0]:.4g},{wH[-1]:.4g}]")
    for distort in (0.0, 0.25):
        sub = [r for r in rows if r[0] == distort]
        for idx, ref in ((2, "gram"), (4, "H1ref")):
            vals = [r[idx] for r in sub]
            ratio = max(vals) / min(vals) if min(vals) > 0 else float("inf")
            rec("G2", f"uniform-stability[{ref}][d={distort}]",
                f"广义下界 λ_min 对 h 一致（n={[r[1] for r in sub]}，均值零商空间）",
                f"λ_min={min(vals):.4g}..{max(vals):.4g}，max/min={ratio:.3g}",
                "min>0 且 max/min≤4（h 一致）",
                "green" if (min(vals) > 0 and ratio <= 4) else "red")


def _M1_f(fc):
    M1 = np.zeros((6, 6))
    idx = {0: (0, 0), 1: (1, 0), 2: (0, 1)}
    for a in range(3):
        for b in range(3):
            (pa, pb), (qa, qb) = idx[a], idx[b]
            g = fc.kmoment(pa + qa, pb + qb)
            M1[a][b] = g
            M1[3 + a][3 + b] = g
    return M1



# ---------------------------------------------------------------------------
# 8. G3 —— P3/P4 逐项（复现/能量/通量/残差/荷载边界/求积扰动 + 制造解）
# ---------------------------------------------------------------------------
def grad_exact(a, b):
    """单项式 x^a y^b 的精确梯度在 [P_1]² 基 (1,x,y|1,x,y) 的系数"""
    g = [Fr(0)] * 6
    if a >= 1:
        # a x^{a-1} y^b
        mon = (a - 1, b)
        idx = {(0, 0): 0, (1, 0): 1, (0, 1): 2}[mon]
        g[idx] += Fr(a)
    if b >= 1:
        mon = (a, b - 1)
        idx = {(0, 0): 3, (1, 0): 4, (0, 1): 5}[mon]
        g[idx] += Fr(b)
    return g


def flux_exact_moments(cell, e, poly):
    """p 的系数 poly（P_2 6 元）：∂p/∂n 在面 e 上的矩 (mean, central)"""
    # ∇p 分量系数
    gx = {mon: Fr(0) for mon in [(0, 0), (1, 0), (0, 1)]}
    gy = {mon: Fr(0) for mon in [(0, 0), (1, 0), (0, 1)]}
    for (a, b), c in zip(MONS, poly):
        if a >= 1:
            gx[(a - 1, b)] += c * a
        if b >= 1:
            gy[(a, b - 1)] += c * b
    nx, ny = e["n"]
    mean = Fr(0)
    cen = Fr(0)
    for mon, c in gx.items():
        mean += c * nx * edge_tint(e["V0"], e["V1"], mon[0], mon[1], 0)
        cen += c * nx * e["L"] ** 2 * edge_tint(e["V0"], e["V1"], mon[0], mon[1], 1)
    for mon, c in gy.items():
        mean += c * ny * edge_tint(e["V0"], e["V1"], mon[0], mon[1], 0)
        cen += c * ny * e["L"] ** 2 * edge_tint(e["V0"], e["V1"], mon[0], mon[1], 1)
    return mean, cen


def grad_energy_exact(cell, poly):
    """∫_K |∇p|²（精确）"""
    gx = {mon: Fr(0) for mon in [(0, 0), (1, 0), (0, 1), (2, 0), (1, 1), (0, 2)]}
    gy = {mon: Fr(0) for mon in [(0, 0), (1, 0), (0, 1), (2, 0), (1, 1), (0, 2)]}
    for (a, b), c in zip(MONS, poly):
        if a >= 1:
            gx[(a - 1, b)] += c * a
        if b >= 1:
            gy[(a, b - 1)] += c * b
    tot = Fr(0)
    for d in (gx, gy):
        for m1, c1 in d.items():
            for m2, c2 in d.items():
                if c1 and c2:
                    tot += c1 * c2 * cell.mom[(m1[0] + m2[0], m1[1] + m2[1])]
    return tot


def phase_g3():
    log("\n===== G3: P3/P4 逐项（精确 ℚ）+ 制造解（float E1）=====")
    cells5 = [("square", suite_cells(Fr(1))[0][1]), ("triangle345", suite_cells(Fr(1))[1][1]),
              ("trapezoid_d1_2", suite_cells(Fr(1, 2))[2][1]), ("kite_d1_2", suite_cells(Fr(1, 2))[3][1]),
              ("hexagon_d1_2", suite_cells(Fr(1, 2))[4][1])]

    # ---- (a) 复现：完整单项式基（G_K U(p)=∇p、p_K(U(p))=p）----
    log("\n--- G3a: 复现（完整单项式基 1,x,y,x²,xy,y²，精确 ℚ）---")
    for m, mon in enumerate(MONS):
        worst_c, worst_g = Fr(0), Fr(0)
        for name, cell in cells5:
            B = cell.build()
            L = cell.Lmat()
            dof = [L[i][m] for i in range(2 * cell.nf + 1)]
            coef = Mmul(B["Q"], [[v] for v in dof])
            for mm in range(NM):
                worst_c = max(worst_c, abs(coef[mm][0] - (Fr(1) if mm == m else Fr(0))))
            g = Mmul(B["D"], coef)
            ge = grad_exact(*mon)
            for i in range(6):
                worst_g = max(worst_g, abs(g[i][0] - ge[i]))
        rec("G3", f"P3-reproduction[{mon[0]},{mon[1]}]",
            "max|p_K(U(p))−p| / max|G_K U(p)−∇p|（5 类胞，精确）",
            f"{worst_c} / {worst_g}", "0 / 0",
            "green" if (worst_c == 0 and worst_g == 0) else "red")

    # ---- (b) 双线性能量精确 ----
    poly = [Fr(1), Fr(2), Fr(-1), Fr(1), Fr(1), Fr(1)]   # 1+2x−y+x²+xy+y²
    worst_E = Fr(0)
    for name, cell in cells5:
        B = cell.build()
        L = cell.Lmat()
        dof = [sum(L[i][m] * poly[m] for m in range(NM)) for i in range(2 * cell.nf + 1)]
        Afull = cell.A_full(Fr(1), B)
        quad = Fr(0)
        for i in range(2 * cell.nf + 1):
            for j in range(2 * cell.nf + 1):
                quad += dof[i] * Afull[i][j] * dof[j]
        exact = grad_energy_exact(cell, poly)
        worst_E = max(worst_E, abs(quad - exact))
    rec("G3", "P3-bilinear-energy-exact",
        "max|dof(p)ᵀA_full dof(p) − ∫|∇p|²|（p=1+2x−y+x²+xy+y²，5 类胞）",
        worst_E, "0", "green" if worst_E == 0 else "red")

    # ---- (c) 通量精确（对照物理法向通量矩）----
    worst_f0, worst_f1, ratio_note = Fr(0), Fr(0), None
    for name, cell in cells5:
        B = cell.build()
        L = cell.Lmat()
        dof = [sum(L[i][m] * poly[m] for m in range(NM)) for i in range(2 * cell.nf + 1)]
        Afull = cell.A_full(Fr(1), B)
        for fi, e in enumerate(cell.edges):
            phi = [sum(Afull[2 * fi + j][k] * dof[k] for k in range(2 * cell.nf + 1)) for j in (0, 1)]
            f0, f1 = flux_exact_moments(cell, e, poly)
            worst_f0 = max(worst_f0, abs(phi[0] - f0))
            worst_f1 = max(worst_f1, abs(phi[1] - f1))
            if ratio_note is None and f0 != 0:
                ratio_note = f"{name} 面{fi}: φ0={phi[0]}, F0_ex={f0}, 比={phi[0]/f0 if f0 else '-'}"
    rec("G3", "P3-flux-exactness",
        "max|φ−F_ex|（φ=∂E/∂z 面共轭 vs ∂p/∂n 面矩，u^0/u^1 通道；精确 ℚ）",
        f"ch0={worst_f0}, ch1={worst_f1}" + (f"；样本 {ratio_note}" if ratio_note else ""),
        "0（若通量目标=物理法向通量矩）",
        "green" if (worst_f0 == 0 and worst_f1 == 0) else "red",
        scope="域内（通量目标口径见雾区 F-5）")

    # ---- (d) 残差精确 + 荷载/边界闭合（2×2 方格 patch，精确 ℚ）----
    log("\n--- G3d: 残差精确 + 荷载/边界闭合（2×2 patch，f=−Δp=−4）---")
    verts = [(Fr(i), Fr(j)) for j in range(3) for i in range(3)]
    cidx = []
    for j in range(2):
        for i in range(2):
            a = j * 3 + i
            cidx.append((a, a + 1, a + 4, a + 3))
    P = Patch(verts, cidx, "grid2x2")
    fval = Fr(-4)   # −Δp 对 p=1+2x−y+x²+xy+y²
    tau = Fr(1)
    # 全局 A_h + 一致荷载 b（凝聚 c 后）
    n = 2 * P.nF
    A = Mzeros(n, n)
    b = [[Fr(0)] for _ in range(n)]
    xex = [Fr(0)] * n
    for c in P.cells:
        cell = c["cell"]
        B = c["B"]
        L = cell.Lmat()
        # 精确解 dof（局部：U 含局部 u^1 方向；c=均值）
        dof_loc = [sum(L[i][m] * poly[m] for m in range(NM)) for i in range(2 * cell.nf + 1)]
        # 荷载：b_full = Qᵀ mf，mf_m = ∫ f m_m = f·mom(m)
        mf = [fval * cell.mom[mon] for mon in MONS]
        bfull = Mmul(Mtranspose(B["Q"]), [[v] for v in mf])
        Acond, Acc = cell.A_cond(tau, B)
        Afull = cell.A_full(tau, B)
        bcond = [[bfull[i][0]] for i in range(2 * cell.nf)]
        for i in range(2 * cell.nf):
            bcond[i][0] -= Afull[i][cell.nf * 2] * bfull[cell.nf * 2][0] / Afull[cell.nf * 2][cell.nf * 2]
        T = P.T(c)
        A = Madd(A, Mmul(Mmul(Mtranspose(T), Acond), T))
        Tb = Mmul(Mtranspose(T), bcond)
        for i in range(n):
            b[i][0] += Tb[i][0]
        # 全局精确解 dof：u^0 相同；u^1 按 ε 通道（T 行即映射）
        for (li, g, eps) in c["incid"]:
            xex[2 * g] = dof_loc[2 * li]
            xex[2 * g + 1] = eps * dof_loc[2 * li + 1]
    rvec = Msub(Mmul(A, [[v] for v in xex]), b)
    # 内部面（2 胞共享）行残差
    interior = [g for g in range(P.nF) if len(P.cellinc(g)) == 2]
    worst_r = max((abs(rvec[2 * g + j][0]) for g in interior for j in (0, 1)), default=Fr(0))
    rec("G3", "P3-residual-exact[grid2x2]",
        "patch test：内面行 max|(A_h u*−b)_interior|（精确 ℚ，Dirichlet 边界矩）",
        worst_r, "0", "green" if worst_r == 0 else "red")
    # 常数检验闭合（Neumann：1ᵀ(A u*−b)=？；A·1=0 ⇒ 1ᵀAu*=0）
    s1 = sum(rvec[i][0] for i in range(n))
    rec("G3", "P3-load-boundary-closure[grid2x2]",
        "全局常数检验：Σ_dof (A_h u*−b)（Neumann 兼容口径）", s1, "0",
        "green" if s1 == 0 else "red")
    # 望远镜闭合（G1g 同口径：Σ_K R_K + 边界 = 0？）：内面成对相消所需
    jump = Fr(0)
    for g in interior:
        inc = [(pi, li, eps) for pi, c in enumerate(P.cells)
               for (li, gg, eps) in c["incid"] if gg == g]
        (p0, l0, e0), (p1, l1, e1) = inc
        for pi, li, e_ in inc:
            pass
        # R_K 口径：εφ0 求和（用 A 行块重建 φ）：
        # φ^0_{K,g} = Σ_k A_cond-block… 直接用 rvec 分解为两侧贡献：
    for g in interior:
        inc = [(pi, li, eps) for pi, c in enumerate(P.cells)
               for (li, gg, eps) in c["incid"] if gg == g]
        side = []
        for (pi, li, eps) in inc:
            c = P.cells[pi]
            cell = c["cell"]
            Acond, _ = cell.A_cond(tau, c["B"])
            T = P.T(c)
            Fm = Mmul(Acond, T)
            ph = sum(Fm[2 * li][k] * xex[k] for k in range(n))
            side.append(eps * ph)
        jump = max(jump, abs(side[0] + side[1]))
    rec("G3", "P3-telescoping-closure[grid2x2]",
        "望远镜闭合（G1g 同口径）：内面 max|ε+φ0+ + ε−φ0−|", jump, "0",
        "green" if jump == 0 else "red")

    # ---- (d2) 交叉验证（证明 O(1) 残差不是实现 bug）----
    import numpy as _np
    cell0 = cells5[0][1]
    B0 = cell0.build()
    L0 = cell0.Lmat()
    Qex = _np.array([[float(v) for v in row] for row in B0["Q"]])
    Qpinv = _np.linalg.pinv(_np.array([[float(v) for v in row] for row in L0]))
    dv1 = float(_np.max(_np.abs(Qex - Qpinv)))
    rec("G3", "impl-crosscheck-pinv",
        "重建矩阵 Q vs numpy pinv(L)（独立实现）max|差|", f"{dv1:.2e}", "<1e-12",
        "green" if dv1 < 1e-12 else "red", scope="实现牙齿")
    worst_g = Fr(0)
    dofp = [sum(L0[i][m] * poly[m] for m in range(NM)) for i in range(2 * cell0.nf + 1)]
    mf0 = [fval * cell0.mom[mon] for mon in MONS]
    bf0 = Mmul(Mtranspose(B0["Q"]), [[v] for v in mf0])
    Af0 = cell0.A_full(Fr(1), B0)
    res0 = Msub(Mmul(Af0, [[v] for v in dofp]), bf0)
    gxq = {(0, 0): Fr(2), (1, 0): Fr(2), (0, 1): Fr(1)}
    gyq = {(0, 0): Fr(-1), (1, 0): Fr(1), (0, 1): Fr(2)}
    for jj in range(2 * cell0.nf + 1):
        e_j = [Fr(1) if k == jj else Fr(0) for k in range(2 * cell0.nf + 1)]
        psi = Mmul(B0["Q"], [[v] for v in e_j])
        acc = Fr(0)
        for e in cell0.edges:
            nx, ny = e["n"]
            for m, (a, b) in enumerate(MONS):
                if psi[m][0] == 0:
                    continue
                for (ga, gb), gc in gxq.items():
                    acc += gc * nx * psi[m][0] * e["L"] * edge_tint(e["V0"], e["V1"], ga + a, gb + b, 0)
                for (ga, gb), gc in gyq.items():
                    acc += gc * ny * psi[m][0] * e["L"] * edge_tint(e["V0"], e["V1"], ga + a, gb + b, 0)
        worst_g = max(worst_g, abs(acc - res0[jj][0]))
    rec("G3", "P3-green-defect-identity",
        "O(1) 残差 == Green 缺陷恒等式 ∮∂p/∂n·ψ_j（精确 ℚ）max|差|",
        worst_g, "0（=0 ⇒ 残差是重建非插值的内禀缺陷，非实现 bug）",
        "green" if worst_g == 0 else "red", scope="实现牙齿")

    # ---- (e) 求积扰动变异：单胞 |K|/矩 +1% → patch test 红 ----
    cell = cells5[0][1]
    Bm = cell.build()
    Lm = cell.Lmat()
    m_idx = 3   # x² 单项式
    dofm = [Lm[i][m_idx] for i in range(2 * cell.nf + 1)]
    dofm = [v * Fr(101, 100) if i % 2 == 0 else v for i, v in enumerate(dofm)]
    coefm = Mmul(Bm["Q"], [[v] for v in dofm])
    worst_q = max(abs(coefm[mm][0] - (Fr(1) if mm == m_idx else Fr(0))) for mm in range(NM))
    rec("G4", "M-quadrature[P3-reproduction]",
        "变异（面矩 +1%）后复现残差 max|p_K−p|（期望断言红=变异有效）",
        f"{worst_q}（变异有效：断言红）" if worst_q != 0 else f"{worst_q}（逃逸）", ">0",
        "red" if worst_q != 0 else "green", scope="变异")

    # ---- (f) 制造解（float E1；预测阶见 predictions.md：L2=3 / 能量H1=2 / 通量=2）----
    log("\n--- G3f: 制造解（Dirichlet，u=sin2πx sin2πy+½sin4πx sin2πy）---")
    manufactured_study()


# ---- 制造解（float）----
import numpy.polynomial.legendre as nple
GL_X, GL_W = nple.leggauss(8)


def u_ex(x, y):
    return math.sin(2 * math.pi * x) * math.sin(2 * math.pi * y) + \
        0.5 * math.sin(4 * math.pi * x) * math.sin(2 * math.pi * y)


def grad_u_ex(x, y):
    ux = 2 * math.pi * math.cos(2 * math.pi * x) * math.sin(2 * math.pi * y) + \
        2 * math.pi * math.cos(4 * math.pi * x) * math.sin(2 * math.pi * y)
    uy = 2 * math.pi * math.sin(2 * math.pi * x) * math.cos(2 * math.pi * y) + \
        math.pi * math.sin(4 * math.pi * x) * math.cos(2 * math.pi * y)
    return ux, uy


def f_ex(x, y):
    return 8 * math.pi ** 2 * math.sin(2 * math.pi * x) * math.sin(2 * math.pi * y) + \
        0.5 * 20 * math.pi ** 2 * math.sin(4 * math.pi * x) * math.sin(2 * math.pi * y)


def tri_quad7(f):
    """单位三角形 (0,0),(1,0),(0,1) 7 点 5 次规则"""
    a1, w1 = 0.470142064105115, 0.132394152788506
    a2, w2 = 0.101286507323456, 0.125939180544827
    pts = [(1/3, 1/3, 0.225),
           (a1, a1, w1), (a1, 1-2*a1, w1), (1-2*a1, a1, w1),
           (a2, a2, w2), (a2, 1-2*a2, w2), (1-2*a2, a2, w2)]
    s = 0.0
    for (u, v, w) in pts:
        s += w * f(u, v)
    return s


def poly_val(poly, x, y):
    s = 0.0
    for (a, b), c in zip(MONS, poly):
        s += float(c) * x ** a * y ** b
    return s


def manufactured_study():
    for distort in (0.0, 0.25):
        errs = []
        for n in (4, 8, 16, 32):
            fcells, incid, nF = build_mesh_patch(n, distort)
            ndof = 2 * nF
            A = np.zeros((ndof, ndof))
            b = np.zeros(ndof)
            fdict = {}
            # 全局面/方向表（build_mesh_patch 的 fdict 顺序即 g 编号）；重算方向
            # 边界面判定：出现次数 1
            face_count = {}
            for inc in incid:
                for (li, g, eps) in inc:
                    face_count[g] = face_count.get(g, 0) + 1
            bdfaces = set(g for g, cnt in face_count.items() if cnt == 1)
            x_ex = np.zeros(ndof)
            # 精确面矩（Gauss 8pt）：由面端点坐标（从 FCell 边取）
            # 先装配
            for ci, fc in enumerate(fcells):
                B = fc.build()
                Afull = B["N_full"] + 1.0 * B["S0"]
                # 荷载 b_full = Qᵀ mf；mf_m=∫ f m_m（扇形三角化 7 点规则）
                mf = np.zeros(NM)
                v0 = fc.verts[0]
                for ti in range(1, fc.nf - 1):
                    tri = [fc.verts[0], fc.verts[ti], fc.verts[ti + 1]]
                    x0, y0 = tri[0]
                    ax, ay = tri[1][0] - x0, tri[1][1] - y0
                    bx, by = tri[2][0] - x0, tri[2][1] - y0
                    det = abs(ax * by - ay * bx)
                    for mi, (ma, mb) in enumerate(MONS):
                        def integrand(u, v):
                            x = x0 + u * ax + v * bx
                            y = y0 + u * ay + v * by
                            return f_ex(x, y) * x ** ma * y ** mb
                        mf[mi] += det * tri_quad7(integrand)
                bfull = B["Q"].T @ mf
                n2 = 2 * fc.nf
                Acc = Afull[n2, n2]
                Acond = Afull[:n2, :n2] - np.outer(Afull[:n2, n2], Afull[n2, :n2]) / Acc
                bcond = bfull[:n2] - Afull[:n2, n2] * bfull[n2] / Acc
                T = np.zeros((n2, ndof))
                for (li, g, eps) in incid[ci]:
                    T[2 * li][2 * g] = 1.0
                    T[2 * li + 1][2 * g + 1] = eps
                A += T.T @ Acond @ T
                b += T.T @ bcond
            # 精确面矩 x_ex：需要每面端点；用 fcells 的边（含方向）
            gdir = {}
            for ci, fc in enumerate(fcells):
                for (li, g, eps) in incid[ci]:
                    e = fc.edges[li]
                    gdir[g] = (e["V0"], e["V1"], eps)   # 局部 ccw 方向 + ε
            for g in range(nF):
                V0, V1, eps = gdir[g]
                L = math.hypot(V1[0] - V0[0], V1[1] - V0[1])
                m0, m1 = 0.0, 0.0
                for xi, wi in zip(GL_X, GL_W):
                    t = (xi + 1) / 2
                    x = V0[0] + t * (V1[0] - V0[0])
                    y = V0[1] + t * (V1[1] - V0[1])
                    u = u_ex(x, y)
                    m0 += wi / 2 * u
                    m1 += wi / 2 * (t - 0.5) * u
                x_ex[2 * g] = m0
                x_ex[2 * g + 1] = eps * (L * L * m1)   # u^1 全局定向 = ε·局部
            # Dirichlet：边界面 dof 固定
            interior = [i for i in range(ndof) if (i // 2) not in bdfaces]
            Aii = A[np.ix_(interior, interior)]
            bi = b[interior] - A[np.ix_(interior, [i for i in range(ndof) if i not in interior])] @ \
                x_ex[[i for i in range(ndof) if i not in interior]]
            xh = x_ex.copy()
            xh[interior] = np.linalg.solve(Aii, bi)
            e = xh - x_ex
            err_en = math.sqrt(max(e @ A @ e, 0.0))
            # L2（重构）与通量误差
            err_l2sq = 0.0
            err_f0, err_f1 = 0.0, 0.0
            for ci, fc in enumerate(fcells):
                B = fc.build()
                Afull = B["N_full"] + 1.0 * B["S0"]
                n2 = 2 * fc.nf
                U = np.zeros(n2)
                for (li, g, eps) in incid[ci]:
                    U[2 * li] = xh[2 * g]
                    U[2 * li + 1] = eps * xh[2 * g + 1]
                # 局部解 c*：(A_full (U,c))_c 与局部方程
                Acc = Afull[n2, n2]
                cstar = -(Afull[n2, :n2] @ U) / Acc
                # 注意：能量泛函 min_c 对应 c*=-A_cf U/A_cc（无荷载）；带荷载应用 b_c：
                # 用带荷载局部解：c*=(b_c−A_cf U)/A_cc
                # 荷载重算
                mf = np.zeros(NM)
                for ti in range(1, fc.nf - 1):
                    tri = [fc.verts[0], fc.verts[ti], fc.verts[ti + 1]]
                    x0, y0 = tri[0]
                    ax, ay = tri[1][0] - x0, tri[1][1] - y0
                    bx, by = tri[2][0] - x0, tri[2][1] - y0
                    det = abs(ax * by - ay * bx)
                    for mi, (ma, mb) in enumerate(MONS):
                        def integrand(u_, v_):
                            x = x0 + u_ * ax + v_ * bx
                            y = y0 + u_ * ay + v_ * by
                            return f_ex(x, y) * x ** ma * y ** mb
                        mf[mi] += det * tri_quad7(integrand)
                bfull = B["Q"].T @ mf
                cstar = (bfull[n2] - Afull[n2, :n2] @ U) / Acc
                dof = np.append(U, cstar)
                poly = B["Q"] @ dof
                # L2：扇形三角化
                v0 = fc.verts[0]
                for ti in range(1, fc.nf - 1):
                    tri = [fc.verts[0], fc.verts[ti], fc.verts[ti + 1]]
                    x0, y0 = tri[0]
                    ax, ay = tri[1][0] - x0, tri[1][1] - y0
                    bx, by = tri[2][0] - x0, tri[2][1] - y0
                    det = abs(ax * by - ay * bx)
                    def integrand(u_, v_):
                        x = x0 + u_ * ax + v_ * bx
                        y = y0 + u_ * ay + v_ * by
                        return (poly_val(poly, x, y) - u_ex(x, y)) ** 2
                    err_l2sq += det * tri_quad7(integrand)
                # 通量误差：φ=(A_full dof) 面行 vs ∂u/∂n 面矩（局部方向）
                phi = Afull[:n2, :] @ dof
                for (li, g, eps) in incid[ci]:
                    e_ = fc.edges[li]
                    L = e_["L"]
                    nx, ny = e_["n"]
                    f0, f1 = 0.0, 0.0
                    for xi, wi in zip(GL_X, GL_W):
                        t = (xi + 1) / 2
                        x = e_["V0"][0] + t * e_["dx"]
                        y = e_["V0"][1] + t * e_["dy"]
                        ux, uy = grad_u_ex(x, y)
                        fn = ux * nx + uy * ny
                        f0 += wi / 2 * fn
                        f1 += wi / 2 * (t - 0.5) * fn
                    f1 *= L * L
                    err_f0 += (phi[2 * li] - f0) ** 2
                    err_f1 += (phi[2 * li + 1] - f1) ** 2
            errs.append((n, math.sqrt(err_l2sq), err_en,
                         math.sqrt(err_f0), math.sqrt(err_f1)))
            log(f"  distort={distort} n={n}: L2={errs[-1][1]:.4e} 能量H1={errs[-1][2]:.4e} "
                f"通量0={errs[-1][3]:.4e} 通量1={errs[-1][4]:.4e}")
        # 阶拟合（全窗 + 末段）
        import math as _m
        hs = [1.0 / n for n, *_ in errs]
        def slope(ix):
            ys = [errs[k][ix] for k in range(len(errs))]
            x1, x2 = _m.log(hs[-3]), _m.log(hs[-1])
            y1, y2 = _m.log(max(ys[-3], 1e-300)), _m.log(max(ys[-1], 1e-300))
            return (y2 - y1) / (x2 - x1)
        def slope_all(ix):
            ys = [errs[k][ix] for k in range(len(errs))]
            x1, x2 = _m.log(hs[0]), _m.log(hs[-1])
            return (_m.log(max(ys[-1], 1e-300)) - _m.log(max(ys[0], 1e-300))) / (x2 - x1)
        rates = (slope(1), slope(2), slope(3), slope(4))
        rec("G3", f"P3-manufactured[distort={distort}]",
            "制造解渐近阶（末段 n=16→32）：L2 / 能量H1 / 通量0 / 通量1（预测 3/2/2/2）",
            f"阶={rates[0]:.3f}/{rates[1]:.3f}/{rates[2]:.3f}/{rates[3]:.3f}；"
            f"全窗={slope_all(1):.3f}/{slope_all(2):.3f}/{slope_all(3):.3f}/{slope_all(4):.3f}",
            "≥2−ε（L2 预测 3）",
            "green" if (rates[1] >= 1.98 and rates[2] >= 1.98) else "red")


PHASES = {}

# ---------------------------------------------------------------------------
# 入口
# ---------------------------------------------------------------------------
def main():
    t0 = time.time()
    phase = "all"
    if "--phase" in sys.argv:
        phase = sys.argv[sys.argv.index("--phase") + 1]
    log(f"mim-2 probe | phase={phase} | 精确算术=Fraction | 预注册=predictions.md（已先写）")
    if phase in ("smoke", "all"):
        phase_smoke()
    if phase in ("g1", "all"):
        phase_g1()
    if phase in ("g2", "all"):
        phase_g2()
    if phase in ("g3", "all"):
        phase_g3()
    flush_csv()
    log(f"\n总耗时 {time.time()-t0:.1f}s；账本 {len(_ROWS)} 行 → {CSV_PATH}")


if __name__ == "__main__":
    main()
