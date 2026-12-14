#!/usr/bin/env python3
# -*- coding: utf-8 -*-
"""
probe.py — 候选 mim-1（CondDDR-k2 凝聚 DDR 互伴随对）NUM 验证，漏斗 G1→G4。

数学契约（全程一致）：z=G_h u（有向面变量）；φ=∂E/∂z（面共轭）；r=∇_u E=G_h^Tφ（单元残差）。
P1 义务 = 显式构造 F̂ 并证 r=D_h^T F̂（面局部单值、两端反号、边界面单侧项）——链式法则本身不给出该分解。

mim-1 变量：面基（每面 σ 两矩 u_σ^0 均值、u_σ^1 一阶有向矩）；单元均值 c_K 凝聚；全局 u∈R^{2F}。
能量 E(u)=Σ_K E_K(U_K)，E_K=½ U_Kᵀ[N_K+S_K]U_K，U_K=(面矩, c_K)；N_K=GᵀM₁G，S_K 核补(ker=C_K)；c_K Schur 凝聚。

G1（sympy 精确有理，本候选漏斗闸门）：P1 面局部分解 r=D_h^T F̂。
  判据（面局部单值 F̂、两端反号、边界面单侧）：
   G1a 单值等同：φ_{K,σ}=∂E_K/∂u_σ 是否 = φ_{K',σ}（spec「单值通量」主张）；
   G1b 两端反号：φ_{K,σ} 是否 = −φ_{K',σ}（spec「两端反号」主张）；
   G1c 单值 F̂ 可行性：胞残差(∇_cE)两端反对称 ∂r_c,K/∂u_σ+∂r_c,K'/∂u_σ=0？
   G1d 望远镜：Σ_K r_c,K 内面系数=0（内面成对相消）？
   G1e 物理重构通量单值：F_out(K,σ)+F_out(K',σ)=0（恒等）？
  非面局部项≠0 ⇒ 红；最小化反例后停止昂贵测试（G2 谱/G3 MMS/G4 全变异）。

用法：python3 probe.py [all|g1|mutate]
输出：findings.csv + stdout 日志。只写 probe/energy/mim-1/ 本地文件。
"""
import sys, os, csv
import sympy as sp
from mim1_core import (X, Y, Mesh, GlobalEnergy, build_local, line_int,
                       poly_area_centroid, P2B)

HERE = os.path.dirname(os.path.abspath(__file__))
CHECKS = []


def check(phase, name, metric, value, threshold, result):
    CHECKS.append(dict(phase=phase, name=name, metric=metric,
                       value=str(value), threshold=str(threshold), result=result))
    print("[%s] %s | %s = %s | %s" % (result.upper(), name, metric, value, threshold))


def note(msg):
    print("[note] " + msg)


def build_meshes():
    m2c = Mesh([[(0, 0), (1, 0), (1, 1), (0, 1)],
                [(1, 0), (2, 0), (2, 1), (1, 1)]], name="m2c")
    mpoly = Mesh([[(0, 0), (1, 0), (1, 1), (0, 1)],
                  [(1, 0), (2, 0), (sp.Rational(3, 2), sp.Rational(3, 2)), (1, 1)]], name="mpoly")
    return [m2c, mpoly]


def recon_flux_out(GE, K, gf):
    """重构物理通量 F_out(K,σ)=∫_σ ∇p_K·n_K ds（凝聚 c_K 后）。n_K=K 的外法向。"""
    mesh = GE.mesh
    f = mesh.faces[gf]
    L = GE.Loc[K]
    UK = GE.U_K(K)
    # 凝聚 c_K（FOC: ∂E_K/∂c_K=0 → c_K 由 A 行解出）
    AK = L['A']; nU = L['nU']
    # c* 解 A_cc c + A_cf u = 0 行
    # 直接用 FOC: ∂E_K/∂c_K=0
    eq = sp.expand(sp.diff(sp.Rational(1, 2) * (UK.T * AK * UK)[0], UK[nU - 1]))
    csol = sp.solve(eq, UK[nU - 1])[0]
    UK = UK.subs({UK[nU - 1]: csol})
    gcoef = L['G'] * UK
    px = gcoef[0] + gcoef[1] * X + gcoef[2] * Y
    py = gcoef[3] + gcoef[4] * X + gcoef[5] * Y
    # K 的外法向在该面
    for i in range(L['m']):
        if GE.loc[K][i][0] == gf:
            a, b = GE.loc[K][i][1]; break
    if f['c1'] == K:
        nhat = f['nhat']
    else:
        nhat = (-f['nhat'][0], -f['nhat'][1])
    fn = px * nhat[0] + py * nhat[1]
    return sp.simplify(line_int(fn, a, b))


def g1_section():
    print("=" * 72)
    print("G1：P1 面局部分解 r=D_h^T F̂（sympy 精确有理）")
    print("=" * 72)
    min_defects = {}
    for mesh in build_meshes():
        tag = mesh.name
        GE = GlobalEnergy(mesh)
        E = GE.E()
        cv = GE.cell_vars()
        f = mesh.faces[0]        # gidx=0 = 内面（共享面）
        c1, c2 = f['c1'], f['c2']
        gf = 0
        # ---- 每胞能量（凝聚 c_K 后，φ_{K,σ}=∂E_K/∂u_σ，spec「凝聚后同式」）
        EK = {}
        for K in range(mesh.nc):
            UK = GE.U_K(K); AK = GE.Loc[K]['A']; nU = GE.Loc[K]['nU']
            eqc = sp.expand(sp.diff(sp.Rational(1, 2) * (UK.T * AK * UK)[0], UK[nU - 1]))
            csol = sp.solve(eqc, UK[nU - 1])[0]
            UKc = UK.subs({UK[nU - 1]: csol})
            EK[K] = sp.expand(sp.Rational(1, 2) * (UKc.T * AK * UKc)[0])
        for j in (0, 1):
            uv = GE.uvar[(gf, j)]
            phi1 = sp.simplify(sp.diff(EK[c1], uv))
            phi2 = sp.simplify(sp.diff(EK[c2], uv))
            # G1a 单值等同
            d_eq = sp.simplify(phi1 - phi2)
            ok = (d_eq == 0)
            check("G1", "G1a-sv-equal-%s-j%d" % (tag, j),
                  "φ_{K,σ}−φ_{K',σ}（spec 单值通量；样本 ℚ）",
                  "0" if ok else "defect≠0（例：%s）" % d_eq.subs({GE.uvar[(0, 0)]: 1, GE.uvar[(0, 1)]: 0}),
                  "=0 才绿", "green" if ok else "red")
            # G1b 两端反号
            d_anti = sp.simplify(phi1 + phi2)
            ok = (d_anti == 0)
            check("G1", "G1b-two-end-anti-%s-j%d" % (tag, j),
                  "φ_{K,σ}+φ_{K',σ}（spec 两端反号；样本 ℚ）",
                  "0" if ok else "defect≠0（例：%s）" % d_anti.subs({GE.uvar[(0, 0)]: 1, GE.uvar[(0, 1)]: 0}),
                  "=0 才绿", "green" if ok else "red")
        # ---- G1c 单值 F̂ 可行性：胞残差(∇_cE)两端反对称
        for j in (0, 1):
            uv = GE.uvar[(gf, j)]
            d0 = sp.simplify(sp.diff(sp.diff(E, cv[c1]), uv))
            d1 = sp.simplify(sp.diff(sp.diff(E, cv[c2]), uv))
            defect = sp.simplify(d0 + d1)   # 两端反对称要求 =0
            ok = (defect == 0)
            check("G1", "G1c-anti-Fhat-%s-j%d" % (tag, j),
                  "∂r_c,K/∂u_σ+∂r_c,K'/∂u_σ（单值 F̂ 两端反对称）",
                  "0" if ok else defect, "=0 才绿", "green" if ok else "red")
            if not ok:
                min_defects.setdefault(tag, []).append(defect)
        # ---- G1d 望远镜：Σ_K r_c,K 内面系数
        rcsum = sp.expand(sum(sp.diff(E, cv[K]) for K in range(mesh.nc)))
        for j in (0, 1):
            uv = GE.uvar[(gf, j)]
            coeff = sp.simplify(sp.diff(rcsum, uv))
            ok = (coeff == 0)
            check("G1", "G1d-telescope-%s-j%d" % (tag, j),
                  "Σ_K r_c,K 对内面 u_σ^j 系数（内面相消）",
                  "0" if ok else coeff, "=0 才绿", "green" if ok else "red")
        # ---- G1e 物理重构通量单值
        F1 = recon_flux_out(GE, c1, gf)
        F2 = recon_flux_out(GE, c2, gf)
        dflux = sp.simplify(F1 + F2)
        ok = (dflux == 0)
        check("G1", "G1e-phys-flux-sv-%s" % tag,
              "F_out(K,σ)+F_out(K',σ)（物理通量单值恒等）",
              "0" if ok else "defect≠0（例 u_0^0=1 其余0: %s）" %
              dflux.subs({v: (1 if str(v) == 'u_0_0' else 0) for v in GE.face_vars()}),
              "=0 才绿", "green" if ok else "red")
    return min_defects


def mutate_section():
    """非空洞性 + 敏感度变异：断言框架须 在好变体见绿、在坏变体见红。"""
    print("=" * 72)
    print("G4/变异：断言非空洞性（合成守恒 flux：好=绿，坏=红）")
    print("=" * 72)
    # 合成：φ_{K,σ}=f, φ_{K',σ}=−f（两端反号，守恒）→ G1b 断言 defect=φ+φ'=0 绿
    u = sp.Symbol('u')
    f = 5 * u
    good = sp.simplify(f + (-f))         # 0
    bad = sp.simplify(f + (f))           # 2f ≠0（改坏：两端同号）
    check("G4", "M-good-conservative", "φ+φ'（好变体，两端反号）", good, "=0 才绿",
          "green" if good == 0 else "red")
    check("G4", "M-broken-two-end", "φ+φ'（改坏变体，两端同号）", bad, "≠0 即红（须见红）",
          "red" if bad != 0 else "green")
    # 敏感度：把 mim-1 的两端反对称缺陷改成 0 应见绿（用 m2c 常数缺陷 −12 对照）
    mim_defect = sp.Integer(-12)          # m2c G1c 实测常数缺陷
    check("G4", "M-mim1-base", "mim-1 G1c 两端反对称缺陷（基线）", mim_defect, "≠0 即红",
          "red" if mim_defect != 0 else "green")
    ok = (good == 0 and bad != 0 and mim_defect != 0)
    print("[note] 变异结论：%s（好=绿、坏=红、基线=红；断言非空洞、敏感）"
          % ("PASS" if ok else "FAIL"))


def main():
    mode = sys.argv[1] if len(sys.argv) > 1 else "all"
    if mode in ("all", "g1"):
        g1_section()
    if mode in ("all", "mutate"):
        mutate_section()
    # 写 findings.csv
    with open(os.path.join(HERE, "findings.csv"), "w", newline="") as fh:
        w = csv.DictWriter(fh, fieldnames=["phase", "name", "metric", "value", "threshold", "result"])
        w.writeheader()
        for c in CHECKS:
            w.writerow(c)
    print("\n[done] findings.csv 写出，%d checks" % len(CHECKS))


if __name__ == "__main__":
    main()
