import Mathlib
open scoped Matrix

/-!
# probe/energy/r3g-1/refute.lean —— r3g-1 候选的机器可查反例（P3 强制行组 R_a+R_b 不可行）

候选规格 `probe/energy/r3g-1/spec.md`；数值裁决 `verdict-num.json`（status=fail，
红灯 F1-minimal-counterexample / F1-incompatibility / F1-farkas）。本文件把决定性红灯
**升格为 ℚ 精确反例**（零浮点、0 sorry）。

契约口径（全程一致）：z = G_h u（有向面变量）；φ = ∂E/∂z（面共轭）；r = ∇_u E = G_hᵀφ
（单元残差）；P1 义务 = 显式构造 F̂ 并证 r = D_hᵀ F̂。SPD 口径：A_h = G_hᵀ W_h G_h，
半正定 = W_h 半正定；严格正定须核刻画 ker A_h = ker G_h = 常数。

## 反例结构（spec 自条款：「行组不可行 ⇒ 格式死（Farkas）」）

r3g-1 的强制行组 = R_a 能量行（(Z_k p)ᵀ W (Z_k q) = a(p,q)）+ R_b 残差行
（均值行 (DᵀF̂)_K = ∫_K f、矩行 ψ = ℓ）。**两反例都在声明适用域内**（周期 / Dirichlet
均为 spec scope 的边界类型；p ∈ {1,x,x²} = P₂ 基）：

* **反例一（周期，W 无关代数矛盾，最小 patch 1D 周期 n=3，h=1/3，λ=1）**：
  p = q = x（调和）。R_b(p=x) 要求 DᵀF̂ = b = 0（f = −λp'' = 0）且 ψ = ℓ = 0；
  于是能量二次型 z ᵀ W z = (Dū)ᵀF̂ + mᵀψ = ūᵀ(DᵀF̂) + mᵀψ = 0（任何 W！）；
  而 R_a(x,x) 要求 z ᵀ W z = a(x,x) = Σ_K∫_K λ(p')² = 1。**1 = 0，矛盾**。
  主定理 `«r3g-1_p3_false»`：不存在任何 W（对称与否均否）满足行组。
* **反例二（Dirichlet，最小 patch 1D n=1，h=1，λ=1，全局多项式 p=1 与 p=x²）**：
  能量行 (1,x²) 的功能泛函是 z₁ᵀW z₂ = (1/12)·(W z₂)_{α2}（z₁ = e_{α2}/12，ℚ 精确），
  右端 a(1,x²)=0；矩行 (K,α2 | 数据 x²) 同时钉 (W z₂)_{α2} = ℓ₂(x²) = −1/6。
  同一线性泛函被钉两个值 ⇒ **0 = −1/6，矛盾**（数值侧 Farkas 证书 wᵀA=0、wᵀb=−1/6 的
  精确版：w = −12·energy(1,x²) + 1·moment(K0,α2,x²)）。
  定理 `«r3g-1_p3_false_dirichlet»`。p=1、p=x² 是全局多项式——**排除了「周期域上
  非周期 p 超 scope」的抗辩**，反例在最保守读法下仍成立。

**死门**：P3（一致性——强制行组 R_a+R_b 联合不可行）；连带 P4（W_h = 两阶段规划唯一解
不可定义）、P2 证书（t* 不存在）、F8 锚（不可达）悬空。P1（r = DᵀF̂ 构造恒等）不由此
反例触及（其健康由数值侧 G1 全绿另行记录）。

## 实现与公理纪律（规则 8）

值等式由 `norm_num` 反射闭合（本工具链 kernel 对 `Rat` 算子不可归约，`decide`/`rfl`
对 ℚ 算术无效——与 anq-1/refute.lean 同款纪律）。0 sorry / 0 admit / 0 自定义 axiom；
文末 `#print axioms` 仅 `[propext, Classical.choice, Quot.sound]`。
变异测试：能量行右端 1 → 0（反例一）与 −1/6 → 0（反例二）后行组**可满足**（W = 0，
正对照 `mutate_*_sat_zero` 均已证明）——说明 1 ≠ 0 / −1/6 ≠ 0 正是判别点（能变红）。
主定理名用引号名（Lean 标识符不容连字符）：`«r3g-1_p3_false»` 等。
本工具链命名注记：`dotProduct`（根命名空间）+ `open scoped Matrix`（`ᵀ`/`*ᵥ`/`⬝ᵥ`）。
-/

namespace R3g1.Refute

/-! ## 0. 通用引理：残差行（均值行=0、矩行=0）⇒ 能量二次型 = 0（W 无关） -/

/-- **W 无关恒等式**：z = [Dū; m]、φ = W z。若均值行 Dᵀ(φ|face) = 0 且矩行 φ|mom = 0
（荷载为零的 R_b），则能量二次型 z ᵀ φ = (Dū)ᵀ(φ|face) + mᵀ(φ|mom) = ūᵀ(Dᵀ(φ|face)) + 0 = 0。
W 只经 φ 出现——故对**任何** W（对称与否），R_b 一行成立则 R_a 要求 z ᵀ W z = a ≠ 0 必失败。 -/
theorem quad_zero_of_residual_rows {Cell Face Mom : Type} [Fintype Cell] [Fintype Face]
    [Fintype Mom] (D : Matrix Face Cell ℚ) (ub : Cell → ℚ) (mm : Mom → ℚ)
    (φ : Face ⊕ Mom → ℚ)
    (hmean : ∀ k : Cell, (Dᵀ *ᵥ (fun i => φ (Sum.inl i))) k = 0)
    (hmom : ∀ a : Mom, φ (Sum.inr a) = 0) :
    dotProduct (Sum.elim (D *ᵥ ub) mm) φ = 0 := by
  have hface : dotProduct (D *ᵥ ub) (fun i => φ (Sum.inl i)) = 0 := by
    calc dotProduct (D *ᵥ ub) (fun i => φ (Sum.inl i))
        = dotProduct (fun i => φ (Sum.inl i)) (D *ᵥ ub) := dotProduct_comm _ _
      _ = dotProduct ub (Dᵀ *ᵥ (fun i => φ (Sum.inl i))) :=
          (Matrix.dotProduct_transpose_mulVec D ub (fun i => φ (Sum.inl i))).symm
      _ = 0 := by rw [funext hmean]; exact dotProduct_zero' ub
  have hmom' : dotProduct mm (fun a => φ (Sum.inr a)) = 0 := by
    rw [funext hmom]
    exact dotProduct_zero' mm
  calc dotProduct (Sum.elim (D *ᵥ ub) mm) φ
      = (∑ x : Face ⊕ Mom, Sum.elim (D *ᵥ ub) mm x * φ x) := by
        simp only [dotProduct]
    _ = (∑ i : Face, Sum.elim (D *ᵥ ub) mm (Sum.inl i) * φ (Sum.inl i))
        + (∑ a : Mom, Sum.elim (D *ᵥ ub) mm (Sum.inr a) * φ (Sum.inr a)) := by
        rw [Fintype.sum_sum_type]
    _ = dotProduct (D *ᵥ ub) (fun i => φ (Sum.inl i))
        + dotProduct mm (fun a => φ (Sum.inr a)) := by
        simp only [Sum.elim_inl, Sum.elim_inr, dotProduct]
    _ = 0 := by rw [hface, hmom']; ring

/-! ## 1. 反例一：1D 周期 n=3（h=1/3，λ=1，p = q = x）——ℚ 显式数据 -/

/-- 有向胞-面关联 D（probe chain1d 周期同款）：面 i 位于 x = i·h，连接胞 (i−1) 与 i，
(Dū)_i = ū_i − ū_{i−1 mod 3}。`i + 2 = i − 1`（Fin 3 环绕）。 -/
def D : Matrix (Fin 3) (Fin 3) ℚ := fun i j =>
  if j = i then 1 else if j = i + 2 then -1 else 0

/-- p = x 在胞 K_i = [i/3, (i+1)/3] 上的胞平均：ū_i = x_{c,i} = (2i+1)/6（ℚ 精确）。 -/
def ub : Fin 3 → ℚ := fun i => (2 * (i.val : ℚ) + 1) / 6

/-- z_face = D ū。 -/
def zface : Fin 3 → ℚ := D *ᵥ ub

/-- p = x 的缩放零均值中心矩（probe chain1d_data 同款，h=1/3）：
m_{K,1} = h/12 = 1/36；m_{K,2} = x_c/12 = (2K+1)/72。
索引 a : Fin 6：胞 K = a/2，阶 α = a%2+1。 -/
def mm : Fin 6 → ℚ := fun a =>
  if a.val % 2 = 0 then 1 / 36 else ((2 * (a.val / 2) + 1 : ℕ) : ℚ) / 72

/-- 组合能量变量 z = [Dū; m]（面 3 + 矩 6）。 -/
def z : Fin 3 ⊕ Fin 6 → ℚ := Sum.elim zface mm

/-- 能量行右端 a(x,x) = Σ_K ∫_K λ (p')² dx = 3 · (h·1) = 1（λ=1, h=1/3, p'=1）。 -/
def a_xx : ℚ := 1 / 3 + 1 / 3 + 1 / 3

/-- 荷载（p = x 调和 ⇒ f = −λp'' = 0）：b_K = ∫_K f = 0。 -/
def loadB : Fin 3 → ℚ := fun _ => 0

/-- 荷载矩（同上）：ℓ_{K,α} = h^{−|α|}∫_K f (x−x_K)^α = 0。 -/
def loadL : Fin 6 → ℚ := fun _ => 0

/-- 显式数据核对（ℚ 求值）：z_face = (−2/3, 1/3, 1/3)。 -/
lemma zface_values : zface 0 = -2 / 3 ∧ zface 1 = 1 / 3 ∧ zface 2 = 1 / 3 := by
  norm_num [zface, D, ub, Matrix.mulVec_apply, Matrix.row_apply, dotProduct,
    Fin.sum_univ_three]

/-- 显式数据核对（ℚ 求值）：m = (1/36, 1/72, 1/36, 3/72, 1/36, 5/72)。 -/
lemma mm_values :
    mm 0 = 1 / 36 ∧ mm 1 = 1 / 72 ∧ mm 2 = 1 / 36 ∧ mm 3 = 3 / 72 ∧
    mm 4 = 1 / 36 ∧ mm 5 = 5 / 72 := by
  norm_num [mm]

/-- 显式数据核对（ℚ 求值）：a(x,x) = 1。 -/
lemma a_xx_eq : a_xx = 1 := by norm_num [a_xx]

/-- **反例一（周期读法）**：强制行组 R_a(p,q)=(x,x) + R_b(p=x) 无解——**任何 W**。
行组语义（spec consistency + 边界章逐字）：
* 能量行 z ᵀ W z = a(x,x) = 1；
* 均值行 (DᵀF̂)_K = b_K = 0（F̂ = φ|face）；
* 矩行 ψ = ℓ = 0（ψ = φ|mom）；φ = W z。
前两组行 ⇒（通用引理，W 无关）z ᵀ W z = 0，与第三行 1 = 0 矛盾。 -/
theorem «r3g-1_p3_false» :
    ¬ ∃ W : Matrix (Fin 3 ⊕ Fin 6) (Fin 3 ⊕ Fin 6) ℚ,
      (∀ k : Fin 3, (Dᵀ *ᵥ (fun i => (W *ᵥ z) (Sum.inl i))) k = loadB k) ∧
      (∀ a : Fin 6, (W *ᵥ z) (Sum.inr a) = loadL a) ∧
      (dotProduct z (W *ᵥ z) = a_xx) := by
  rintro ⟨W, hmean, hmom, hE⟩
  have hmean0 : ∀ k : Fin 3, (Dᵀ *ᵥ (fun i => (W *ᵥ z) (Sum.inl i))) k = 0 := by
    intro k; rw [hmean k]; rfl
  have hmom0 : ∀ a : Fin 6, (W *ᵥ z) (Sum.inr a) = 0 := by
    intro a; rw [hmom a]; rfl
  have hQ : dotProduct z (W *ᵥ z) = 0 :=
    quad_zero_of_residual_rows D ub mm (W *ᵥ z) hmean0 hmom0
  rw [hQ] at hE
  norm_num [a_xx] at hE

/-! ## 2. 反例二：1D n=1 Dirichlet（h=1，λ=1，p=1 与 p=x²）——同泛函钉两值 -/

/-- p = 1 的能量数据 z₁ = [Dū; m]（索引：面 0 = x=0、面 1 = x=1、2 = (K,α1)、3 = (K,α2)）：
ū = 1，ĝ = (1,1) ⇒ z_face = (0,0)；m = (∫(x−1/2)·1, ∫(x−1/2)²·1) = (0, 1/12)。 -/
def z1 : Fin 4 → ℚ := fun i => if i.val = 3 then 1 / 12 else 0

/-- p = x² 的能量数据 z₂：ū = ∫x² = 1/3，ĝ = (0,1) ⇒ z_face = (−1/3, 2/3)；
m = (∫(x−1/2)x², ∫(x−1/2)²x²) = (1/12, 1/30)。 -/
def z2 : Fin 4 → ℚ := fun i =>
  if i.val = 0 then -1 / 3 else if i.val = 1 then 2 / 3
  else if i.val = 2 then 1 / 12 else 1 / 30

/-- 显式数据核对（ℚ 求值）：z₁ = (0, 0, 0, 1/12)。 -/
lemma z1_values : z1 0 = 0 ∧ z1 1 = 0 ∧ z1 2 = 0 ∧ z1 3 = 1 / 12 := by
  norm_num [z1]

/-- 显式数据核对（ℚ 求值）：z₂ = (−1/3, 2/3, 1/12, 1/30)。 -/
lemma z2_values : z2 0 = -1 / 3 ∧ z2 1 = 2 / 3 ∧ z2 2 = 1 / 12 ∧ z2 3 = 1 / 30 := by
  norm_num [z2]

/-- **反例二（Dirichlet 读法）**：强制行组无解——任何 W（对称与否均否）。
两行钉同一泛函 ψ₂ := (W z₂)_{α2}：
* 能量行 (p,q)=(1,x²)：z₁ ᵀ W z₂ = (1/12)·ψ₂ = a(1,x²) = ∫₀¹ p'q' = 0；
* 矩行 (K,α2 | 数据 x²)：ψ₂ = ℓ₂(x²) = h^{−2}∫ f (x−x_K)² = −2·(1/12) = −1/6。
⇒ ψ₂ = 0 且 ψ₂ = −1/6，矛盾。此即数值侧 Farkas 证书（wᵀA = 0、wᵀb = −1/6，
w = −12·energy(1,x²) + 1·moment(K0,α2,x²)）的 ℚ 精确版。 -/
theorem «r3g-1_p3_false_dirichlet» :
    ¬ ∃ W : Matrix (Fin 4) (Fin 4) ℚ,
      (dotProduct z1 (W *ᵥ z2) = 0) ∧
      ((W *ᵥ z2) 3 = -1 / 6) := by
  rintro ⟨W, hE, hM⟩
  have key : dotProduct z1 (W *ᵥ z2) = (1 / 12) * (W *ᵥ z2) 3 := by
    simp only [dotProduct, z1]
    rw [Fin.sum_univ_four]
    norm_num
  rw [key, hM] at hE
  norm_num at hE

/-! ## 3. 变异测试（能变红的判别点）：右端 1 → 0 / −1/6 → 0 后行组可满足（W = 0） -/

/-- 变异正对照一：把能量行右端改为 0 后，W = 0 满足全部行 ⇒ 反例一的判别点正是 1 ≠ 0。 -/
theorem mutate_periodic_sat_zero :
    ∃ W : Matrix (Fin 3 ⊕ Fin 6) (Fin 3 ⊕ Fin 6) ℚ,
      (∀ k : Fin 3, (Dᵀ *ᵥ (fun i => (W *ᵥ z) (Sum.inl i))) k = loadB k) ∧
      (∀ a : Fin 6, (W *ᵥ z) (Sum.inr a) = loadL a) ∧
      (dotProduct z (W *ᵥ z) = 0) := by
  refine ⟨0, ?_, ?_, ?_⟩
  · intro k; simp [loadB, Matrix.mulVec_apply, Matrix.row_apply, dotProduct]
  · intro a; simp [loadL, Matrix.zero_mulVec]
  · simp [dotProduct]

/-- 变异正对照二：把矩行右端改为 0 后，W = 0 满足两行 ⇒ 反例二的判别点正是 −1/6 ≠ 0。 -/
theorem mutate_dirichlet_sat_zero :
    ∃ W : Matrix (Fin 4) (Fin 4) ℚ,
      (dotProduct z1 (W *ᵥ z2) = 0) ∧ ((W *ᵥ z2) 3 = 0) := by
  refine ⟨0, ?_, ?_⟩
  · simp [dotProduct]
  · simp [Matrix.zero_mulVec]

/-! ## 4. 公理审计（规则 8） -/

#print axioms quad_zero_of_residual_rows
#print axioms «r3g-1_p3_false»
#print axioms «r3g-1_p3_false_dirichlet»
#print axioms mutate_periodic_sat_zero
#print axioms mutate_dirichlet_sat_zero

end R3g1.Refute
