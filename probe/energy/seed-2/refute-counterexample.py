#!/usr/bin/env python3
# refute-counterexample.py —— seed-2（GeoRule-5）证反数据生成（精确 ℚ，禁浮点）
#
# 产出 probe/energy/seed-2/refute.lean 的字面数据块（refute-data.txt 同步落盘）。
# 反例机理（命题 A，网格无关）：任何满足矩条件 C t = d 的面通量权重（含 t^ex+Nc 的
# 一切 c，因 CN=0）对仿射场逐面精确 ⇒ 每行（闭合环 + 边界面单侧）= −∮ ∇p·n = 0
# ⇒ ker A ⊇ span{ū(1), ū(x), ū(y)} ≥ 2 维 ⇒ P2『核=常数』死；w = ū(x)−mean 为
# 非零均值零核向量 ⇒ F2『零均值商空间严格正定/广义下界>0』死。
#
# 实例：3×3 有界 patch（9 胞 / 24 面，闭合行 + 边界面单侧，块按域内截断）——
# rule 良定义（rank C=6）的最小有界 patch。几何 = 整数顶点非线性 warp
# vert(i,j) = (2i+j+ij, 2j+i+j²)（正宽度、凸、面非正交，声明适用域内；
# 张量型网格在 2 列边界块必亏秩，故需非线性 warp；probe 的 vert warp 同样适用，
# 见 probe.log 的 G2 精确核红灯）。
# 全部数据经 probe.py 同一代码路径精确复算（仅替换顶点映射）；下游全部代数
# 由 Lean 内核核验。

import sys, os
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
sys.set_int_max_str_digits(0)
import sympy as sp
import probe as P

NX, NY = 3, 3
NCELL = NX * NY          # 9 cells, index k = i*NY + j (probe 的行指标约定)


def vert_shear(i, j):
    """整数顶点非线性 warp（正宽度、凸、面非正交）。替换 probe.vert 后
    其余构造（块/矩/伪逆/装配）全部走 probe.py 原代码路径。"""
    return (sp.Rational(2 * i + j + i * j),
            sp.Rational(2 * j + i + j * j))


def kidx(ci, cj):
    return ci * NY + cj


def lean_q(q):
    """ℚ 字面 → Lean 记法：整数裸写；分数 (p/q)；负数 (-p/q)（mim-2 先例记法）。"""
    q = sp.Rational(q)
    if q.q == 1:
        return str(q.p)
    return f"({q.p}/{q.q})"


def lean_row(vals):
    return "![" + ", ".join(lean_q(v) for v in vals) + "]"


def lean_mat(rows):
    return "![" + ",\n  ".join(lean_row(r) for r in rows) + "]"


def main():
    P.vert = vert_shear          # 同一代码路径，仅换顶点映射
    P.CELLCACHE.clear()
    faces = P.bounded_faces(NX, NY)
    assert len(faces) == 24, len(faces)

    # ---- 数据表 ----------------------------------------------------------
    # avgM[m][k] = Q2 单项式 m 在胞 k 的平均（= probe cell_data 的 avgs）
    avgM = [[P.cell_data(ci, cj)["avgs"][m]
             for ci in range(NX) for cj in range(NY)] for m in range(6)]
    dM = [list(fd["d"]) for fd in faces]                      # 24 x 6
    nvM = [list(fd["nv"]) for fd in faces]                    # 24 x 2
    # tM[σ][k] = t^ex（最小范数精确解）铺到 9 个域内胞槽（块外为 0）
    tM = [[sp.Integer(0)] * NCELL for _ in range(len(faces))]
    epsM = [[sp.Integer(0)] * len(faces) for _ in range(NCELL)]
    ranks = []
    for σ, fd in enumerate(faces):
        C = P.moment_matrix_b(fd["blk"])
        ranks.append(P.rank_exact(C))
        t = P.t_ex(C, fd["d"])
        for s2, (ci, cj) in enumerate(fd["blk"]):
            tM[σ][kidx(ci, cj)] = sp.cancel(t[s2])
        for sgn, kk in ((1, fd["KL"]), (-1, fd["KR"])):
            if kk is not None:
                epsM[kidx(*kk)][σ] = sgn

    # ---- 断言（全部精确 ℚ，零容差）--------------------------------------
    # (1) 矩条件 t * avgᵀ = d（候选定义方程 htEx；rank C=6 保证良定义）
    for σ in range(len(faces)):
        for m in range(6):
            lhs = sum(tM[σ][k] * avgM[m][k] for k in range(NCELL))
            assert sp.cancel(lhs - dM[σ][m]) == 0, (σ, m)
    assert all(r == 6 for r in ranks), ranks
    # (2) 闭合环：Σ_σ ε_{Kσ} nv_σ = 0（多边形闭合；边界面单侧）
    for k in range(NCELL):
        for c in range(2):
            lhs = sum(epsM[k][σ] * nvM[σ][c] for σ in range(len(faces)))
            assert lhs == 0, (k, c)
    # (3) d 的几何行：d(1)=0, d(x)=−nv_x, d(y)=−nv_y
    for σ in range(len(faces)):
        assert dM[σ][0] == 0
        assert sp.cancel(dM[σ][1] + nvM[σ][0]) == 0
        assert sp.cancel(dM[σ][2] + nvM[σ][1]) == 0
    # (4) A = epsM·tM 与 probe assemble_A_bounded 逐项一致（保真对照）
    A_probe = P.assemble_A_bounded(NX, NY)
    for K in range(NCELL):
        for L in range(NCELL):
            mine = sum(epsM[K][σ] * tM[σ][L] for σ in range(len(faces)))
            assert sp.cancel(mine - A_probe[K, L]) == 0, (K, L)
    # (5) 核见证：A·ū(1) = A·ū(x) = A·ū(y) = 0（精确 0）
    u = {m: [avgM[m][k] for k in range(NCELL)] for m in range(3)}
    for m in range(3):
        for K in range(NCELL):
            lhs = sum(sum(epsM[K][σ] * tM[σ][L] for σ in range(len(faces))) * u[m][L]
                      for L in range(NCELL))
            assert lhs == 0, (m, K)
    # (6) 仿射见证独立性（3x3 minor ≠ 0）：胞 0、3、1
    det = (u[0][0] * (u[1][3] * u[2][1] - u[2][3] * u[1][1])
           - u[1][0] * (u[0][3] * u[2][1] - u[2][3] * u[0][1])
           + u[2][0] * (u[0][3] * u[1][1] - u[1][3] * u[0][1]))
    assert det != 0, det
    # (7) F2 见证：w = ū(x) − mean 非零、均值零、A w = 0
    mu = sum(u[1]) / NCELL
    w = [u[1][k] - mu for k in range(NCELL)]
    assert sum(w) == 0
    assert any(wi != 0 for wi in w)
    for K in range(NCELL):
        lhs = sum(sum(epsM[K][σ] * tM[σ][L] for σ in range(len(faces))) * w[L]
                  for L in range(NCELL))
        assert lhs == 0, K

    # ---- emit Lean 数据块 -----------------------------------------------
    out = []
    out.append("-- refute-counterexample.py 自动生成（精确 ℚ；勿手改）")
    out.append("-- 3×3 非正交 quad patch（vert(i,j)=(2i+j+ij, 2j+i+j²)，整数顶点）")
    out.append("-- 9 胞（k = i*3+j）/ 24 面；t^ex = C⁺d（块内最小范数精确解，块外填 0）")
    out.append(f"def avgM : Matrix (Fin 6) (Fin {NCELL}) ℚ :=")
    out.append("  " + lean_mat(avgM))
    out.append("")
    out.append(f"def dM : Matrix (Fin {len(faces)}) (Fin 6) ℚ :=")
    out.append("  " + lean_mat(dM))
    out.append("")
    out.append(f"def nvM : Matrix (Fin {len(faces)}) (Fin 2) ℚ :=")
    out.append("  " + lean_mat(nvM))
    out.append("")
    out.append(f"def tM : Matrix (Fin {len(faces)}) (Fin {NCELL}) ℚ :=")
    out.append("  " + lean_mat(tM))
    out.append("")
    out.append(f"def epsM : Matrix (Fin {NCELL}) (Fin {len(faces)}) ℚ :=")
    out.append("  " + lean_mat(epsM))
    out.append("")
    out.append(f"def mu : ℚ := {lean_q(mu)}")
    open(os.path.join(os.path.dirname(os.path.abspath(__file__)), "refute-data.txt"),
         "w").write("\n".join(out) + "\n")
    print("\n".join(out[:8]))
    print(f"...")
    print(f"[ok] 24 faces, rank C all 6; moments/closed-loop/kill/indep/zero-mean all exact-0")
    print(f"[ok] det(3x3 minor) = {sp.cancel(det)}")
    print(f"[ok] mu = {mu}")
    # 数据规模（norm_num 成本参考）
    print(f"[size] tM entries {len(faces)*NCELL}, max |num|,|den| = "
          f"{max(abs(int(q.p)) for r in tM for q in r)}, "
          f"{max(int(q.q) for r in tM for q in r)}")


if __name__ == "__main__":
    main()
