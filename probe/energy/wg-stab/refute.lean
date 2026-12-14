/-
Copyright (c) 2026 Jage. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import CMath.Geometry.PolygonCell

/-!
# 证反（REFUTE）：wg-stab 的 P1 恒等式级面通量反号为假

候选规格：`probe/energy/wg-stab/spec.md`（弱 Galerkin 弱梯度能量 + 几何定标凸稳定项）。
候选第一死穴（spec M1 / falsifiable 3）：面通量反号 `F̂_{K,σ} + F̂_{L,σ} = 0` 若被要求
**恒等式级**（对一切数据 `u` 成立，而非只在解上），本候选在 P1 降级。本文件把该降级
**固化为机器可查的精确反例**（ℚ 上 `norm_num` 求值，0 `sorry`）。

## 最小反例（k=0，2 胞单位正方形 patch，全部 ℚ）

* patch：`K0 = [0,1]²`、`K1 = [1,2]×[0,1]`（逆时针），共享面 `f3 = {x=1}×[0,1]`；
  全局面 `f0..f6`（f0=K0底, f1=K1底, f2=K0左, f3=共享, f4=K1右, f5=K0顶, f6=K1顶）。
* k=0：胞自由度 `c_K = v_K`，面自由度 `u_σ = v_b`（每面 1 个矩，共享单值）。
* 弱梯度（k=0 系统精确解）：对常值 `φ ∈ (P_0(K))²`，
  `(g,φ)_K = −(v_K,div φ)_K + ⟨v_b,φ·n_K⟩_∂K ⇒ |K| g = ∑_σ (u_σ − c) N_σ`，
  `N_σ = n̂|σ|` = 积分外法向（CCW 胞取 `− integratedNormal`；本网格 `|σ| = 1`，
  单位性由 `dot N N = 1` 认证，遵循无根号约定）。
* 稳定项：`ρ_σ = (n̂·Λn̂)/|σ|`（Λ = I）⇒ `ρ_σ|σ| = n̂·Λn̂ = 1`（`rhoLen`，几何定标，无旋钮）。
* 凝聚：逐胞精确变分最小 `c* = argmin_c E_K`（FOC `∑_σ (c − u_σ) = 0` ⇒ `c* = 面均值`，
  见 `eK0_eq_min`：等号仅当 `c = c*`，不是投影）。
* 面通量（spec fluxRule，`μ = 1`）：`F̂_{K,σ} = ⟨Λ∇_w v·n̂,μ⟩_σ + ρ_σ(v_b − v_K|_σ,μ)_σ`。

## 判决（P1 死，恒等式级）

* 闭式（`fluxSum_eq`）：`F̂_K0 + F̂_K1 = 4u₃ − u₂ − u₄ − c*₀ − c*₁`——
  它恰是能量面方程残差 `∂Ê/∂u₃`，**不是**恒等抵消对。
* 反点 `u* = e₃`（只有共享面矩非零）：`F̂_K0 + F̂_K1 = 7/2 ≠ 0`（`fluxSum_uStar`；
  单侧通量各为 `7/4`，连一侧都没消掉）。
* 绿灯正对照（`fluxSum_uSol`）：非平凡解点 `uSol`（面矩取 `x+y` 的面均值、共享面取面方程解
  `u₃ = 3/2`）上 `F̂_K0 + F̂_K1 = 0`——反号**只在解上**成立，恒等式级不成立。
* 故 `¬ (∀ u, F̂_K0 + F̂_K1 = 0)`（`wg-stab_p1_false`）。P1 按 spec falsifiable 3
  「若判定解上反号不足（要求恒等式）⇒ 如实降级 P1」降级，死。

k=1 同型见证（同一 patch 形状，14 面矩、非解点 `u_i = (7i mod 5) − 2`）：`F̂_K+F̂_L = 115/16`，
固化在 `probe.py --phase p1`（恒等式级反号行**保持报红**），是本文件的数值孪生。

红灯纪律：本文件是断言的红侧（`wg-stab_p1_false` 已被精确证明为真 = 反例存在）；
绿灯正对照证明同一断言在解上读法下为绿——读法差就是 P1 降级的全部内容。
证明方式：ℚ 精确求值（`norm_num` 全展开；`decide` 不归约 Rat 算术）。
-/

namespace HOFVM.WgStabRefute

open CMath

/-! ## 0. 反例数据：2 胞单位正方形 patch（ℚ） -/

/-- `K0 = [(0,0),(1,0),(1,1),(0,1)]`（逆时针，面积 1） -/
def K0 : Fin 4 → Pt := ![![0, 0], ![1, 0], ![1, 1], ![0, 1]]

/-- `K1 = [(1,0),(2,0),(2,1),(1,1)]`（逆时针，面积 1） -/
def K1 : Fin 4 → Pt := ![![1, 0], ![2, 0], ![2, 1], ![1, 1]]

/-- K0 局部面 → 全局面：底=f0、共享=f3、顶=f5、左=f2 -/
def fg0 : Fin 4 → Fin 7 := ![0, 3, 5, 2]

/-- K1 局部面 → 全局面：底=f1、右=f4、顶=f6、共享=f3 -/
def fg1 : Fin 4 → Fin 7 := ![1, 4, 6, 3]

/-- 全局面查找表（`fg` 字面量归约，`Fin` 值用 `rfl` 认证） -/
theorem fg0_0 : fg0 0 = 0 := by rfl
theorem fg0_1 : fg0 1 = 3 := by rfl
theorem fg0_2 : fg0 2 = 5 := by rfl
theorem fg0_3 : fg0 3 = 2 := by rfl
theorem fg1_0 : fg1 0 = 1 := by rfl
theorem fg1_1 : fg1 1 = 4 := by rfl
theorem fg1_2 : fg1 2 = 6 := by rfl
theorem fg1_3 : fg1 3 = 3 := by rfl

/-- 反点 `u* = e₃`：只有共享面矩非零（数据最小；红灯见证点） -/
def uStar : Fin 7 → ℚ := ![0, 0, 0, 1, 0, 0, 0]

/-- 非平凡解点：`uSol` = `x+y` 的面均值（`u₃` 取面方程解 `3/2`；绿灯正对照点） -/
def uSol : Fin 7 → ℚ := ![1 / 2, 3 / 2, 1 / 2, 3 / 2, 5 / 2, 3 / 2, 5 / 2]

/-- `finRotate 4` 的四条下标环绕（kernel 可判定） -/
theorem frz0 : finRotate 4 0 = 1 := by decide
theorem frz1 : finRotate 4 1 = 2 := by decide
theorem frz2 : finRotate 4 2 = 3 := by decide
theorem frz3 : finRotate 4 3 = 0 := by decide

/-! ## 1. 几何：外法向、面积、ρ 定标 -/

/-- 积分外法向 `N_σ = n̂|σ|`：CCW 胞的 `integratedNormal = rot90(e)` 向内，取负向外。
本网格 `|σ| = 1`，故 `N_σ = n̂`（单位性见证 `dot N N = 1`，无根号约定）。 -/
def nOut (v : Fin 4 → Pt) (σ : Fin 4) : Pt := - integratedNormal v σ

/-- 各向同性 `Λ = I`（本反例取 Λ=I，已在候选 P1 口径内） -/
def lam : Matrix (Fin 2) (Fin 2) ℚ := ![![1, 0], ![0, 1]]

/-- `Λv`（矩阵-向量作用） -/
def lamv (v : Pt) : Pt := fun i => lam i 0 * v 0 + lam i 1 * v 1

/-- 几何定标稳定权重 `ρ_σ|σ| = n̂·Λn̂`（定义级定标，无可调倍数；P4 口径） -/
def rhoLen (v : Fin 4 → Pt) (σ : Fin 4) : ℚ := dot (nOut v σ) (lamv (nOut v σ))

/-- ℚ 精确求值宏（几何 + 查找表 + Pi 分量全展开） -/
macro "wg_eval" : tactic =>
  `(tactic| norm_num [nOut, integratedNormal, rot90, edgeVector, area, cross₂, dot,
      lam, lamv, rhoLen, K0, K1, fg0, fg1, uStar, uSol,
      frz0, frz1, frz2, frz3, Fin.sum_univ_four,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
      Matrix.vecHead, Matrix.vecTail, Pi.sub_apply, Pi.neg_apply, Pi.add_apply, Pi.mul_apply,
      Pi.ofNat_apply])

theorem area_K0 : area K0 = 1 := by wg_eval
theorem area_K1 : area K1 = 1 := by wg_eval

/-- 外法向表（K0）：底 (0,−1)、共享 (1,0)、顶 (0,1)、左 (−1,0） -/
theorem nOut_K0_0 : nOut K0 0 = ![0, -1] := by apply Pt.ext_iff.2; constructor <;> wg_eval
theorem nOut_K0_1 : nOut K0 1 = ![1, 0] := by apply Pt.ext_iff.2; constructor <;> wg_eval
theorem nOut_K0_2 : nOut K0 2 = ![0, 1] := by apply Pt.ext_iff.2; constructor <;> wg_eval
theorem nOut_K0_3 : nOut K0 3 = ![-1, 0] := by apply Pt.ext_iff.2; constructor <;> wg_eval

/-- 外法向表（K1）：底 (0,−1)、右 (1,0)、顶 (0,1)、共享 (−1,0） -/
theorem nOut_K1_0 : nOut K1 0 = ![0, -1] := by apply Pt.ext_iff.2; constructor <;> wg_eval
theorem nOut_K1_1 : nOut K1 1 = ![1, 0] := by apply Pt.ext_iff.2; constructor <;> wg_eval
theorem nOut_K1_2 : nOut K1 2 = ![0, 1] := by apply Pt.ext_iff.2; constructor <;> wg_eval
theorem nOut_K1_3 : nOut K1 3 = ![-1, 0] := by apply Pt.ext_iff.2; constructor <;> wg_eval

/-- 几何定标：`ρ_σ|σ| = n̂·Λn̂ = 1`（两胞全部面） -/
theorem rhoLen_K0 (σ : Fin 4) : rhoLen K0 σ = 1 := by
  fin_cases σ <;> wg_eval
theorem rhoLen_K1 (σ : Fin 4) : rhoLen K1 σ = 1 := by
  fin_cases σ <;> wg_eval

/-- 外法向之和为 0（边向量闭合；`∑ N_σ = 0` ⇒ k=0 弱梯度与 `c` 无关——弱梯度胖核） -/
theorem sum_nOut_K0 : (∑ σ : Fin 4, nOut K0 σ) = 0 := by
  apply Pt.ext_iff.2; constructor <;> wg_eval

/-! ## 2. k=0 WG 系统：弱梯度、精确凝聚、能量、面通量 -/

/-- k=0 弱梯度（弱梯度系统的精确解）：
`(g,φ)_K = −(v_K,div φ)_K + ⟨v_b,φ·n_K⟩_∂K` 对常值 `φ ∈ (P_0(K))²`
⇒ `|K| g = ∑_σ (u_σ − c) N_σ`（唯一解）。 -/
def gK (v : Fin 4 → Pt) (fg : Fin 4 → Fin 7) (u : Fin 7 → ℚ) (c : ℚ) : Pt :=
  fun i => (∑ σ : Fin 4, (u (fg σ) - c) * nOut v σ i) / area v

/-- 逐胞精确变分最小凝聚点：FOC `∑_σ (c − u_σ) = 0` ⇒ `c* = 面矩均值` -/
def cStar (v : Fin 4 → Pt) (fg : Fin 4 → Fin 7) (u : Fin 7 → ℚ) : ℚ :=
  (∑ σ : Fin 4, u (fg σ)) / 4

/-- 胞能量 `E_K = ½∫_K Λ∇_w v·∇_w v + ∑_σ ½ρ_σ∫_σ(v_K|_σ − v_b)²`
（k=0：`∫_K = |K|·(点值)`、`∫_σ = |σ|·(点值)`，`ρ_σ|σ| = rhoLen`） -/
def eK (v : Fin 4 → Pt) (fg : Fin 4 → Fin 7) (u : Fin 7 → ℚ) (c : ℚ) : ℚ :=
  dot (lamv (gK v fg u c)) (gK v fg u c) * area v / 2 +
    (∑ σ : Fin 4, (c - u (fg σ)) ^ 2 * rhoLen v σ) / 2

/-- 逐面通量（spec fluxRule，面基检验 `μ = 1`）：
`F̂_{K,σ} = ⟨Λ∇_w v·n̂,μ⟩_σ + ρ_σ(v_b − v_K|_σ,μ)_σ`
= `g·N_σ + (ρ_σ|σ|)(u_σ − c*)`（`c` 代入凝聚点 `c*`） -/
def fhat (v : Fin 4 → Pt) (fg : Fin 4 → Fin 7) (σ : Fin 4) (u : Fin 7 → ℚ) : ℚ :=
  dot (lamv (gK v fg u (cStar v fg u))) (nOut v σ) +
    rhoLen v σ * (u (fg σ) - cStar v fg u)

/-- 共享面 `f3` 的两胞通量和（P1 恒等式级反号的被判定量） -/
def fluxSum (u : Fin 7 → ℚ) : ℚ := fhat K0 fg0 1 u + fhat K1 fg1 3 u

/-! ## 3. 闭式（把构造归约到可求值的 ℚ 表达式） -/

/-- 弱梯度闭式（K0）：`g = (u₃ − u₂, u₅ − u₀)`——与 `c` 无关（`∑ N = 0`） -/
theorem gK0_eq (u : Fin 7 → ℚ) (c : ℚ) : gK K0 fg0 u c = ![u 3 - u 2, u 5 - u 0] := by
  funext i
  fin_cases i <;> simp only [gK, Fin.sum_univ_four, fg0_0, fg0_1, fg0_2, fg0_3,
    area_K0, nOut_K0_0, nOut_K0_1, nOut_K0_2, nOut_K0_3,
    Matrix.cons_val_zero, Matrix.cons_val_one, Pi.sub_apply, Pi.neg_apply, Pi.mul_apply] <;> ring

/-- 弱梯度闭式（K1）：`g = (u₄ − u₃, u₆ − u₁)` -/
theorem gK1_eq (u : Fin 7 → ℚ) (c : ℚ) : gK K1 fg1 u c = ![u 4 - u 3, u 6 - u 1] := by
  funext i
  fin_cases i <;> simp only [gK, Fin.sum_univ_four, fg1_0, fg1_1, fg1_2, fg1_3,
    area_K1, nOut_K1_0, nOut_K1_1, nOut_K1_2, nOut_K1_3,
    Matrix.cons_val_zero, Matrix.cons_val_one, Pi.sub_apply, Pi.neg_apply, Pi.mul_apply] <;> ring

/-- 凝聚点闭式（K0）：`c* = (u₀ + u₂ + u₃ + u₅)/4` -/
theorem cStar0_eq (u : Fin 7 → ℚ) : cStar K0 fg0 u = (u 0 + u 2 + u 3 + u 5) / 4 := by
  simp only [cStar, Fin.sum_univ_four, fg0_0, fg0_1, fg0_2, fg0_3]
  ring

/-- 凝聚点闭式（K1）：`c* = (u₁ + u₃ + u₄ + u₆)/4` -/
theorem cStar1_eq (u : Fin 7 → ℚ) : cStar K1 fg1 u = (u 1 + u 3 + u 4 + u 6) / 4 := by
  simp only [cStar, Fin.sum_univ_four, fg1_0, fg1_1, fg1_2, fg1_3]
  ring

/-- **凝聚 = 精确变分最小（K0，不是投影）**：
`E_K(u,c) = E_K(u,c*) + 2(c − c*)²`，等号仅当 `c = c*`（平方项系数 2 > 0） -/
theorem eK0_eq_min (u : Fin 7 → ℚ) (c : ℚ) :
    eK K0 fg0 u c = eK K0 fg0 u (cStar K0 fg0 u) + 2 * (c - cStar K0 fg0 u) ^ 2 := by
  simp only [eK, gK0_eq, cStar0_eq, rhoLen_K0, Fin.sum_univ_four,
    fg0_0, fg0_1, fg0_2, fg0_3, Matrix.cons_val_zero, Matrix.cons_val_one,
    Pi.sub_apply, Pi.mul_apply, pow_two]
  field_simp
  ring

/-- **凝聚 = 精确变分最小（K1）** -/
theorem eK1_eq_min (u : Fin 7 → ℚ) (c : ℚ) :
    eK K1 fg1 u c = eK K1 fg1 u (cStar K1 fg1 u) + 2 * (c - cStar K1 fg1 u) ^ 2 := by
  simp only [eK, gK1_eq, cStar1_eq, rhoLen_K1, Fin.sum_univ_four,
    fg1_0, fg1_1, fg1_2, fg1_3, Matrix.cons_val_zero, Matrix.cons_val_one,
    Pi.sub_apply, Pi.mul_apply, pow_two]
  field_simp
  ring

/-- **通量和闭式（判决主引擎）**：
`F̂_K0 + F̂_K1 = 4u₃ − u₂ − u₄ − c*₀ − c*₁`（= 面方程残差 `∂Ê/∂u₃`，非恒等 0） -/
theorem fluxSum_eq (u : Fin 7 → ℚ) :
    fluxSum u = 4 * u 3 - u 2 - u 4
      - (u 0 + u 2 + u 3 + u 5) / 4 - (u 1 + u 3 + u 4 + u 6) / 4 := by
  simp only [fluxSum, fhat, gK0_eq, gK1_eq, cStar0_eq, cStar1_eq,
    rhoLen_K0, rhoLen_K1, nOut_K0_1, nOut_K1_3,
    fg0_1, fg1_3, Matrix.cons_val_zero, Matrix.cons_val_one,
    Pi.sub_apply, Pi.mul_apply, Pi.add_apply]
  field_simp
  ring

/-! ## 4. 红灯：恒等式级反号为假（P1 死穴） -/

/-- 反点求值：`F̂_K0 + F̂_K1 = 7/2 ≠ 0`（单侧 `F̂ = 7/4`，两胞都没消掉） -/
theorem fluxSum_uStar : fluxSum uStar = 7 / 2 := by
  rw [fluxSum_eq]
  wg_eval

/-- **反例主定理（P1 恒等式级面通量反号为假）**：
两胞共享面的通量和不是恒等 0——反点 `u* = e₃` 见证 `7/2`。 -/
theorem «wg-stab_p1_false» : ¬ (∀ u : Fin 7 → ℚ, fluxSum u = 0) := by
  intro h
  have h3 := h uStar
  rw [fluxSum_uStar] at h3
  norm_num at h3

/-! ## 5. 绿灯正对照：解上反号成立（读法差异 = P1 降级的全部内容） -/

/-- 绿灯：解上 `F̂_K0 + F̂_K1 = 0`（面方程）——与 `fluxSum_uStar` 对照：
反号**只在解上**成立，恒等式级不成立（候选 spec M1 第一死穴） -/
theorem fluxSum_uSol : fluxSum uSol = 0 := by
  rw [fluxSum_eq]
  wg_eval

/-- `uSol` 非常数场（正对照不是常数模的平凡抵消） -/
theorem uSol_nonconstant : ¬ (∀ i j : Fin 7, uSol i = uSol j) := by
  intro h
  have h01 := h 0 1
  norm_num [uSol, Matrix.cons_val_zero, Matrix.cons_val_one] at h01

end HOFVM.WgStabRefute

-- 红灯断言：应仅列标准三项公理（propext, Classical.choice, Quot.sound），无 sorryAx
#print axioms HOFVM.WgStabRefute.fluxSum_uStar
#print axioms HOFVM.WgStabRefute.«wg-stab_p1_false»
#print axioms HOFVM.WgStabRefute.fluxSum_uSol
#print axioms HOFVM.WgStabRefute.eK0_eq_min
