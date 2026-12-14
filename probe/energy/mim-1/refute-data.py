#!/usr/bin/env python3
# -*- coding: utf-8 -*-
"""
refute-data.py —— mim-1 证反数据生成器（精确 ℚ，禁浮点）。

为 probe/energy/mim-1/refute.lean 生成字面矩阵（信任边界 = 纯几何数据：
Mom/Perm/Gram/GradD 面矩泛函与单项式积分；下游全部代数（含一切矩阵求逆）
由 Lean 内核经证书链核验）。

最小反例 patch：m2c = 两单位方格共享一面（K0=[0,1]^2, K1=[1,2]^2，
共享面 σ=face0 = (1,0)-(1,1)）。局部边序 CCW 自各胞首顶点：
K0: e0=(0,0)-(1,0), e1=(1,0)-(1,1)[共享], e2=(1,1)-(0,1), e3=(0,1)-(0,0)
K1: e0=(1,0)-(2,0), e1=(2,0)-(2,1), e2=(2,1)-(1,1), e3=(1,1)-(1,0)[共享]

U 槽位（build_local 顺序）：slot 2i = u_i^0（面均值），slot 2i+1 = sgn·u_i^1
（一阶中心矩，带胞内局向号），slot 8 = c_K（单元均值）。

用法：python3 refute-data.py        # 打印 Lean 字面 + 一致性断言
"""
import sympy as sp
import mim1_core as mc

P0 = [(0, 0), (1, 0), (1, 1), (0, 1)]
P1 = [(1, 0), (2, 0), (2, 1), (1, 1)]


def chain(L):
    """mim-1 spec energy/§kernel 构造链（单位方格：Lmap=Perm 置换、W=I）。
    R=(MᵀM)⁻¹MᵀPerm；G=D·R；N=GᵀM1G；Clift=PermᵀM；CC=CliftᵀClift；
    Proj=I−Clift·CC⁻¹·Cliftᵀ；S=(|K|/h²)ProjᵀProj=½ ProjᵀProj；A=N+S。"""
    M = L['M']; Perm = L['Lmap']; D = L['D']; M1 = L['M1']
    Ginv = (M.T * M).inv()
    Clift = Perm.T * M
    CC = Clift.T * Clift
    Cinv = CC.inv()
    R = Ginv * M.T * Perm
    G = D * R
    N = G.T * M1 * G
    Proj = sp.eye(9) - Clift * Cinv * Clift.T
    S = sp.Rational(1, 2) * (Proj.T * Proj)
    A = N + S
    return dict(Ginv=Ginv, Clift=Clift, Cinv=Cinv, R=R, G=G, N=N,
                Proj=Proj, S=S, A=A)


def rat(x):
    x = sp.Rational(x)
    if x.q == 1:
        return str(x.p)
    return "(%d/%d)" % (x.p, x.q)


def mat_lean(name, M, comment=""):
    rows, cols = M.shape
    ty = "Matrix (Fin %d) (Fin %d) ℚ" % (rows, cols)
    out = ["  def %s : %s := ![" % (name, ty)]
    for i in range(rows):
        line = "  ![" + ", ".join(rat(M[i, j]) for j in range(cols)) + "]"
        if i < rows - 1:
            line += ","
        out.append(line)
    out.append("]")
    return "\n".join(out)


def main():
    L0 = mc.build_local(P0)
    L1 = mc.build_local(P1)
    C0 = chain(L0)
    C1 = chain(L1)

    # ---- 一致性断言（不信任生成器自身输出，逐层核对 mim1_core 与链条）----
    assert C0['A'] == L0['A'] and C1['A'] == L1['A'], "chain A != build_local A"
    assert L0['A'] == L1['A'], "translation covariance failed"
    assert L0['Lmap'] == L1['Lmap'], "Perm differs between cells"
    for k, (L, C) in enumerate([(L0, C0), (L1, C1)]):
        M = L['M']
        assert C['Ginv'] * (M.T * M) == sp.eye(6), "Ginv%d cert" % k
        assert (M.T * M) * C['Ginv'] == sp.eye(6), "Ginv%d cert R" % k
        assert C['Cinv'] * (C['Clift'].T * C['Clift']) == sp.eye(6), "Cinv%d" % k
        assert (C['Clift'].T * C['Clift']) * C['Cinv'] == sp.eye(6), "Cinv%d R" % k
        assert C['R'] == C['Ginv'] * M.T * L['Lmap'], "R%d" % k
        assert C['G'] == L['D'] * C['R'], "G%d" % k
        assert C['N'] == C['G'].T * L['M1'] * C['G'], "N%d" % k
        assert C['Clift'] == L['Lmap'].T * M, "Clift%d" % k
        assert C['Proj'] == sp.eye(9) - C['Clift'] * C['Cinv'] * C['Clift'].T, "Proj%d" % k
        assert C['S'] == sp.Rational(1, 2) * (C['Proj'].T * C['Proj']), "S%d" % k
    crow = [sp.Integer(-6), 0, sp.Integer(-6), 0, sp.Integer(-6), 0,
            sp.Integer(-6), 0, sp.Integer(24)]
    assert [C0['A'][8, j] for j in range(9)] == crow, "A0 c-row"
    assert [C1['A'][8, j] for j in range(9)] == crow, "A1 c-row"
    # 见证：共享面 u^0 槽（K0 局部 slot 2；K1 局部 slot 6）→ 两端缺陷 (−6)+(−6)=−12
    assert C0['A'][8, 2] + C1['A'][8, 6] == -12, "G1d defect"
    # 绿对照：u^1 槽（slot 3 / slot 7，带号）缺陷 = 0（probe G1c-m2c-j1 GREEN）
    assert C0['A'][8, 3] + C1['A'][8, 7] == 0, "j1 control"
    print("-- 所有一致性断言通过；下面输出 Lean 字面")

    parts = []
    parts.append(mat_lean("Mom0", L0['M'], "K0 面矩条件矩阵"))
    parts.append(mat_lean("Mom1", L1['M']))
    parts.append(mat_lean("Perm", L0['Lmap']))
    parts.append(mat_lean("Gram0", L0['M1']))
    parts.append(mat_lean("Gram1", L1['M1']))
    parts.append(mat_lean("GradD", L0['D']))
    parts.append(mat_lean("Ginv0", C0['Ginv']))
    parts.append(mat_lean("Ginv1", C1['Ginv']))
    parts.append(mat_lean("Cinv0", C0['Cinv']))
    parts.append(mat_lean("Cinv1", C1['Cinv']))
    parts.append(mat_lean("R0", C0['R']))
    parts.append(mat_lean("R1", C1['R']))
    parts.append(mat_lean("G0", C0['G']))
    parts.append(mat_lean("G1", C1['G']))
    parts.append(mat_lean("N0", C0['N']))
    parts.append(mat_lean("N1", C1['N']))
    parts.append(mat_lean("Clift0", C0['Clift']))
    parts.append(mat_lean("Clift1", C1['Clift']))
    parts.append(mat_lean("Proj0", C0['Proj']))
    parts.append(mat_lean("Proj1", C1['Proj']))
    parts.append(mat_lean("S0", C0['S']))
    parts.append(mat_lean("S1", C1['S']))
    print("\n\n".join(parts))


if __name__ == "__main__":
    main()
