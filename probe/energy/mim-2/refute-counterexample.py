#!/usr/bin/env python3
# -*- coding: utf-8 -*-
"""
mim-2 证反配套：最小反例显式数据提取（精确 ℚ，无浮点）
==========================================================
最小 patch = sq2（两单位方格共享面 1 = 顶点(1,0)-(1,1)），τ ∈ {1, 2}（τ=2 是 P4
argmax 规则对单位方格的**正典输出** certified_σ_*=1000/1000；τ=1 对应 probe G1 红灯）。
目的：为 refute.lean 提供**可复算的数据出处**（Lean 文件的字面矩阵由此脚本产出，
Lean 侧按构造定义逐行核验，不靠浮点）。

一条命令：python3 refute-counterexample.py
断言（全绿才输出 OK）：
  1. Ginv1 · (LᵀL) = I = (LᵀL) · Ginv1（LS 正规方程可逆证书）——两胞
  2. Ginv2 · (LᵀMtL) = I = (LᵀMtL) · Ginv2（稳定项投影 Gram 证书）——两胞
  3. Q·L = I（P₂ 复现）、G·L = D（梯度对 P₂ 精确）、S0·L = 0（稳定项湮灭迹矩提升）
  4. 共享面 1 通道 0：φ₊ 0 = −3/2 ≠ 0 = φ₋ 0（τ=1 与 τ=2 同值）——四号约定全灭
  5. 共享面 1 通道 0：望远镜跳跃 (ε₊φ₊+ε₋φ₋) 0 = −3/2 ≠ 0
  6. 共享 dof 2 两端反号失败：φ₊ 2 = φ₋ 2 ≠ −φ₋ 2（τ=2：14767/5476）
  7. 通道 1：φ₊¹ 7 = −4071/1369 ≠ 0 = φ₋¹ 7（τ=2）
  8. τ 网格扫描 {2^j} 上单值通量恒等式全红（正典 τ=2 也在内）
输出：refute-data.txt（refute.lean 字面数据的 Lean 语法块，逐字节可比对）
"""
import sys
from fractions import Fraction as Fr

import probe as P

OUT = []


def emit(s=""):
    OUT.append(s)


def fr(x):
    """ℚ → Lean 字面"""
    x = Fr(x)
    if x.denominator == 1:
        return str(x.numerator)
    return f"({x.numerator}/{x.denominator})"


def lean_rows(M, indent="  "):
    return "![\n" + ",\n".join(indent + "![" + ", ".join(fr(x) for x in r) + "]" for r in M) + "\n]"


def lean_vec(v):
    return "![" + ", ".join(fr(x) for x in v) + "]"


def main():
    tau = Fr(1)
    patch = P.patch_sq2()
    n = 2 * patch.nF
    assert patch.nF == 7 and patch.ncell == 2

    shared = [g for g in range(patch.nF) if len(patch.cellinc(g)) == 2]
    assert shared == [1], shared
    g = 1

    A_h, parts = patch.assemble(tau)
    inc = [(pi, li, eps) for pi, part in enumerate(parts)
           for (li, gg, eps) in part["c"]["incid"] if gg == g]
    assert len(inc) == 2
    (p0, l0, e0), (p1, l1, e1) = inc
    print(f"# sq2 patch: 2 cells, {patch.nF} faces, {n} dofs")
    print(f"# shared face g=1; cell0 li={l0} eps={e0}, cell1 li={l1} eps={e1}")

    # ---- 胞级 τ 无关构造数据 ----
    data = {}
    for pi, part in enumerate(parts):
        c = part["c"]
        cell, B = c["cell"], c["B"]
        L = cell.Lmat()
        LtL = P.Mmul(P.Mtranspose(L), L)
        Ginv1 = P.Minv(LtL)
        assert P.Mmaxabs(P.Msub(P.Mmul(Ginv1, LtL), P.Meye(P.NM))) == 0
        assert P.Mmaxabs(P.Msub(P.Mmul(LtL, Ginv1), P.Meye(P.NM))) == 0
        Mt = B["Mt"]
        LtM = P.Mmul(P.Mtranspose(L), Mt)
        C = P.Mmul(LtM, L)
        Ginv2 = P.Minv(C)
        assert P.Mmaxabs(P.Msub(P.Mmul(Ginv2, C), P.Meye(P.NM))) == 0
        assert P.Mmaxabs(P.Msub(P.Mmul(C, Ginv2), P.Meye(P.NM))) == 0
        Q = P.Mmul(Ginv1, P.Mtranspose(L))
        G = P.Mmul(B["D"], Q)
        # P2 复现 / 梯度精确 / 稳定项湮灭
        assert P.Mmaxabs(P.Msub(P.Mmul(Q, L), P.Meye(P.NM))) == 0
        assert P.Mmaxabs(P.Msub(P.Mmul(G, L), B["D"])) == 0
        W = P.Mmul(Mt, L)
        W = P.Mmul(W, Ginv2)
        S0 = P.Msub(Mt, P.Mmul(W, P.Mmul(P.Mtranspose(L), Mt)))
        assert P.Mmaxabs(P.Mmul(S0, L)) == 0
        M1c = cell.M1()
        data[pi] = dict(L=L, Ginv1=Ginv1, Ginv2=Ginv2, Q=Q, G=G, W=W, S0=S0, Mt=Mt,
                        D=B["D"], M1=M1c)
        print(f"# cell {pi}: all inverse/reproduction/annihilation certificates OK")
    # 跨胞检查：D/Mt 平移不变；M1 逐胞（绝对坐标矩，[0,1]^2 vs [1,2]^2 不同）；
    # N/S0/A_cond 平移不变（重建复现 P2 使能量平移协变）
    D = data[0]["D"]
    assert P.Mmaxabs(P.Msub(D, data[1]["D"])) == 0
    assert P.Mmaxabs(P.Msub(data[0]["Mt"], data[1]["Mt"])) == 0
    assert P.Mmaxabs(P.Msub(data[0]["S0"], data[1]["S0"])) == 0
    N = P.Mmul(P.Mtranspose(data[0]["G"]), P.Mmul(data[0]["M1"], data[0]["G"]))
    assert P.Mmaxabs(P.Msub(N, P.Mmul(P.Mtranspose(data[1]["G"]),
                                     P.Mmul(data[1]["M1"], data[1]["G"])))) == 0
    print("# shared literals D, Mt, N, S0 verified identical; M1 is per-cell")

    # ---- 装配 T0/T1（9×14：8 面矩行 + 末行 0）----
    Ts = []
    for pi, part in enumerate(parts):
        Tall = P.Mzeros(2 * part["c"]["cell"].nf + 1, n)
        for (li, gg, eps) in part["c"]["incid"]:
            Tall[2 * li][2 * gg] = Fr(1)
            Tall[2 * li + 1][2 * gg + 1] = eps
        Ts.append(Tall)

    # ---- τ 实例：φ 行与见证 ----
    def flux_rows(tau_):
        A2, parts2 = patch.assemble(tau_)
        inc2 = [(pi, li, eps) for pi, part in enumerate(parts2)
                for (li, gg, eps) in part["c"]["incid"] if gg == g]
        (q0, m0, f0), (q1, m1, f1) = inc2
        F0 = [parts2[q0]["Fm"][2 * m0 + jj] for jj in (0, 1)]
        F1 = [parts2[q1]["Fm"][2 * m1 + jj] for jj in (0, 1)]
        return F0, F1, f0, f1

    print("\n# ---- witness values ----")
    for tau_ in (Fr(1), Fr(2)):
        F0, F1, ee0, ee1 = flux_rows(tau_)
        jump0 = [ee0 * F0[0][k] + ee1 * F1[0][k] for k in range(n)]
        print(f"# tau={tau_}: phi+ ch0[0]={F0[0][0]}, phi- ch0[0]={F1[0][0]}, "
              f"jump0[0]={jump0[0]}")
        print(f"#          phi+ ch0[2]={F0[0][2]} (=phi- ch0[2]={F1[0][2]}), "
              f"phi+ ch1[7]={F0[1][7]}, phi- ch1[7]={F1[1][7]}, "
              f"phi+ ch1[3]={F0[1][3]}, phi- ch1[3]={F1[1][3]}")
        assert F0[0][0] == -Fr(3, 2) and F1[0][0] == 0 and jump0[0] == -Fr(3, 2)
        assert F0[0][2] == F1[0][2] and F0[0][2] != 0
        assert F1[1][7] == 0 and F0[1][7] != 0
        assert F0[1][3] == -F1[1][3]          # 绿灯：ch1 共享 dof 两端反号成立
        # 单值四约定全灭（ch0 dof 0 见证）
        for s in (Fr(1), -Fr(1), ee1, -ee1):
            assert F0[0][0] != s * F1[0][0]
        # max|jump| 与 probe 红灯一致
        if tau_ == Fr(1):
            assert max(abs(v) for v in jump0) == Fr(3, 2)

    # ---- τ 网格扫描：单值通量恒等式全红 ----
    print("\n# ---- tau sweep (single-valued flux identity) ----")
    for j in range(-10, 11):
        tau_ = Fr(2) ** j
        F0, F1, ee0, ee1 = flux_rows(tau_)
        jump0 = [ee0 * F0[0][k] + ee1 * F1[0][k] for k in range(n)]
        jw = max(abs(v) for v in jump0)
        assert jw != 0, f"tau={tau_} single-valued flux unexpectedly holds"
        print(f"# tau=2^{j}: max|jump0|={jw}  phi+0[0]={F0[0][0]}")

    # ---- Lean 字面数据块 ----
    emit("  -- L0 (9x6): 单位方格 [0,1]^2 面矩条件矩阵（行序 face0.j0, face0.j1, ..., 单元均值）")
    emit(f"  def L0 : Matrix (Fin 9) (Fin 6) ℚ := {lean_rows(data[0]['L'])}")
    emit("")
    emit(f"  def L1 : Matrix (Fin 9) (Fin 6) ℚ := {lean_rows(data[1]['L'])}")
    emit("")
    emit("  -- D (6x6): P2 系数 → [P1]^2 梯度系数（spec G_K=D·Q 的 D）")
    emit(f"  def D : Matrix (Fin 6) (Fin 6) ℚ := {lean_rows(D)}")
    emit("")
    emit("  -- M1_* (6x6): [P1]^2 单项式基 (1,0),(x,0),(y,0),(0,1),(0,x),(0,y) 的 L2(K) Gram")
    emit("  -- （绝对坐标矩，逐胞；两胞 N/Gram 行为平移协变故 N/S0 共享）")
    emit(f"  def M1_0 : Matrix (Fin 6) (Fin 6) ℚ := {lean_rows(data[0]['M1'])}")
    emit("")
    emit(f"  def M1_1 : Matrix (Fin 6) (Fin 6) ℚ := {lean_rows(data[1]['M1'])}")
    emit("")
    emit("  -- Mt (9x9): 面矩 L2(∂K) Gram ⊕ |K|（BBM 式 diag(|σ|,12/|σ|^3)，单位方格 |σ|=1）")
    emit(f"  def Mt : Matrix (Fin 9) (Fin 9) ℚ := {lean_rows(data[0]['Mt'])}")
    emit("")
    emit("  -- Ginv1_*: (LᵀL)⁻¹ 证书载体（性质由 ginv1_* 定理核验，不作信任输入）")
    emit(f"  def Ginv1_0 : Matrix (Fin 6) (Fin 6) ℚ := {lean_rows(data[0]['Ginv1'])}")
    emit("")
    emit(f"  def Ginv1_1 : Matrix (Fin 6) (Fin 6) ℚ := {lean_rows(data[1]['Ginv1'])}")
    emit("")
    emit("  -- Ginv2_*: (LᵀMtL)⁻¹ 证书载体")
    emit(f"  def Ginv2_0 : Matrix (Fin 6) (Fin 6) ℚ := {lean_rows(data[0]['Ginv2'])}")
    emit("")
    emit(f"  def Ginv2_1 : Matrix (Fin 6) (Fin 6) ℚ := {lean_rows(data[1]['Ginv2'])}")
    emit("")
    emit("  -- Q_*: LS 矩重建 = Ginv1·Lᵀ（由 q*_eq 核验）")
    emit(f"  def Q0 : Matrix (Fin 6) (Fin 9) ℚ := {lean_rows(data[0]['Q'])}")
    emit("")
    emit(f"  def Q1 : Matrix (Fin 6) (Fin 9) ℚ := {lean_rows(data[1]['Q'])}")
    emit("")
    emit("  -- G_*: 矩匹配梯度 = D·Q（由 g*_eq 核验）")
    emit(f"  def G0 : Matrix (Fin 6) (Fin 9) ℚ := {lean_rows(data[0]['G'])}")
    emit("")
    emit(f"  def G1 : Matrix (Fin 6) (Fin 9) ℚ := {lean_rows(data[1]['G'])}")
    emit("")
    emit("  -- W_*: 稳定项中间量 = (Mt·L)·Ginv2（由 w*_eq 核验）")
    emit(f"  def W0 : Matrix (Fin 9) (Fin 6) ℚ := {lean_rows(data[0]['W'])}")
    emit("")
    emit(f"  def W1 : Matrix (Fin 9) (Fin 6) ℚ := {lean_rows(data[1]['W'])}")
    emit("")
    emit("  -- N: 一致性 Gram = Gᵀ·M1·G（由 n_eq* 核验；两胞平移不变）")
    emit(f"  def N : Matrix (Fin 9) (Fin 9) ℚ := {lean_rows(N)}")
    emit("")
    emit("  -- S0: 稳定项 = Mt − (Mt·L)(LᵀMtL)⁻¹(LᵀMt)（由 s0_eq* 核验；湮灭迹矩提升 s0_ann*）")
    emit(f"  def S0 : Matrix (Fin 9) (Fin 9) ℚ := {lean_rows(data[0]['S0'])}")
    emit("")
    emit("  -- T0/T1: 局部面矩 → 全局面矩的有向限制（ε 通道：u^0 无向、u^1 随 ε 反号；末行=cell mean 无全局对应）")
    emit(f"  def T0 : Matrix (Fin 9) (Fin 14) ℚ := {lean_rows(Ts[0])}")
    emit("")
    emit(f"  def T1 : Matrix (Fin 9) (Fin 14) ℚ := {lean_rows(Ts[1])}")
    with open("refute-data.txt", "w") as f:
        f.write("\n".join(OUT) + "\n")
    print("\nrefute-data.txt written (Lean literal blocks)")
    print("OK: all assertions passed (exact rational)")


if __name__ == "__main__":
    main()
