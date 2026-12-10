/-
Copyright (c) 2026 Jage. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib

/-!
# Assumption 5（§1–3）：能量 Gram 矩阵的对称性与正定性

对应 `docs/deepseek-audit/03-stability.md` §1–3。

在干净的抽象层（无几何）上：离散能量型为 `Q(v) = ∑ᵢ qᵢ(v) + b(v)`，
其中每个 `qᵢ` 是非负二次型（标准实例 `qᵢ v = ‖Tᵢ v‖²`，`Tᵢ` 线性），`b` 是边界跳项。
本文件在有限维空间 `Fin n → ℝ` 上证明：

* **对称（按构造）**：能量双线性型 `energyBilin`（逐项对称 `qBᵢ`、`bB`）对称，
  故其 Gram 矩阵 `gramMatrix` 对称（`gramMatrix_symm`）；
* **正定（零能量 ⇒ 零向量）**：在「体量项非负」「边界项在非零常数向量上严格正」
  「体量项消失 ⇒ 常数」之下，`Q(v) = 0 ⇒ v = 0`（`energy_posDef`）。

红灯断言：`lake env lean HOFVM/EnergyGram.lean` 退出 0，且
`#print axioms` 仅列 `propext` / `Classical.choice` / `Quot.sound`。
-/

namespace HOFVM

/-! ## 1. 标准基、常数向量与 Gram 矩阵 -/

/-- 标准基向量 `eᵢ`。 -/
def basisVec {n : ℕ} (i : Fin n) : Fin n → ℝ := fun k => if k = i then 1 else 0

/-- 常数向量（常数模式）`constVec c = fun _ => c`。 -/
def constVec {n : ℕ} (c : ℝ) : Fin n → ℝ := fun _ => c

/-- 双线性型 `B` 的 Gram 矩阵 `G i j = B(eᵢ, eⱼ)`。 -/
def gramMatrix {n : ℕ} (B : (Fin n → ℝ) → (Fin n → ℝ) → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  fun i j => B (basisVec i) (basisVec j)

/-! ## 2. 能量双线性型与二次型 -/

/-- 能量双线性型 `B(u,v) = ∑ᵢ qBᵢ(u,v) + bB(u,v)`。 -/
def energyBilin {n m : ℕ} (qB : Fin m → (Fin n → ℝ) → (Fin n → ℝ) → ℝ)
    (bB : (Fin n → ℝ) → (Fin n → ℝ) → ℝ) (u v : Fin n → ℝ) : ℝ :=
  ∑ i : Fin m, qB i u v + bB u v

/-- 能量二次型（对角）`Q(v) = B(v,v)`。 -/
def energyQ {n m : ℕ} (qB : Fin m → (Fin n → ℝ) → (Fin n → ℝ) → ℝ)
    (bB : (Fin n → ℝ) → (Fin n → ℝ) → ℝ) (v : Fin n → ℝ) : ℝ :=
  energyBilin qB bB v v

/-- 体量双线性型的标准实例：`qBᵢ(u,v) = (Tᵢ u) · (Tᵢ v)`（`Tᵢ` 线性），
    对角即 `qᵢ v = (Tᵢ v)² = ‖Tᵢ v‖²`（非负、对称）。 -/
def gradBilin {n : ℕ} (T : (Fin n → ℝ) →ₗ[ℝ] ℝ) (u v : Fin n → ℝ) : ℝ := T u * T v

/-- `gradBilin` 对称（按构造）。 -/
theorem gradBilin_symm {n : ℕ} (T : (Fin n → ℝ) →ₗ[ℝ] ℝ) (u v : Fin n → ℝ) :
    gradBilin T u v = gradBilin T v u := by
  unfold gradBilin
  ring

/-- `gradBilin` 对角非负：`0 ≤ gradBilin T v v = ‖T v‖²`。 -/
theorem gradBilin_nonneg {n : ℕ} (T : (Fin n → ℝ) →ₗ[ℝ] ℝ) (v : Fin n → ℝ) :
    0 ≤ gradBilin T v v := by
  unfold gradBilin
  exact mul_self_nonneg (T v)

/-! ## 3. 对称性（按构造） -/

/-- **能量双线性型对称**：`qBᵢ`、`bB` 逐项对称 ⇒ `energyBilin` 对称。 -/
theorem energyBilin_symm {n m : ℕ} (qB : Fin m → (Fin n → ℝ) → (Fin n → ℝ) → ℝ)
    (bB : (Fin n → ℝ) → (Fin n → ℝ) → ℝ)
    (hq : ∀ i u v, qB i u v = qB i v u) (hb : ∀ u v, bB u v = bB v u) :
    ∀ u v : Fin n → ℝ, energyBilin qB bB u v = energyBilin qB bB v u := by
  intro u v
  unfold energyBilin
  rw [hb u v]
  have hs : (∑ i : Fin m, qB i u v) = ∑ i : Fin m, qB i v u :=
    Finset.sum_congr rfl (fun i _ => hq i u v)
  rw [hs]

/-- **Gram 矩阵对称**（由能量双线性型对称推出）。 -/
theorem gramMatrix_symm {n m : ℕ} (qB : Fin m → (Fin n → ℝ) → (Fin n → ℝ) → ℝ)
    (bB : (Fin n → ℝ) → (Fin n → ℝ) → ℝ)
    (hq : ∀ i u v, qB i u v = qB i v u) (hb : ∀ u v, bB u v = bB v u) :
    ∀ i j : Fin n, gramMatrix (energyBilin qB bB) i j = gramMatrix (energyBilin qB bB) j i := by
  intro i j
  change energyBilin qB bB (basisVec i) (basisVec j) = energyBilin qB bB (basisVec j) (basisVec i)
  exact energyBilin_symm qB bB hq hb (basisVec i) (basisVec j)

/-! ## 4. 正定性（零能量 ⇒ 零向量） -/

/-- **正定性（零能量 ⇒ 零向量）**：

    若每个体量二次型非负（`hq_nonneg`）、边界二次型非负（`hb_nonneg`）、
    体量项全部消失 ⇒ 向量是常数（`hbulk`）、且边界项在非零常数向量上严格正（`hbdry`），
    则 `Q(v) = 0 ⇒ v = 0`。 -/
theorem energy_posDef {n m : ℕ} (qB : Fin m → (Fin n → ℝ) → (Fin n → ℝ) → ℝ)
    (bB : (Fin n → ℝ) → (Fin n → ℝ) → ℝ) (v : Fin n → ℝ)
    (hq_nonneg : ∀ i v, 0 ≤ qB i v v)
    (hb_nonneg : ∀ v, 0 ≤ bB v v)
    (hbulk : ∀ v, (∀ i, qB i v v = 0) → ∃ c : ℝ, v = constVec c)
    (hbdry : ∀ c : ℝ, c ≠ 0 → 0 < bB (constVec c) (constVec c)) :
    energyQ qB bB v = 0 → v = 0 := by
  intro hQ
  have hbulk_nonneg : 0 ≤ ∑ i : Fin m, qB i v v :=
    Finset.sum_nonneg (fun i _ => hq_nonneg i v)
  have hsum : (∑ i : Fin m, qB i v v) + bB v v = 0 := by
    simpa [energyQ, energyBilin] using hQ
  have hbulk0 : ∑ i : Fin m, qB i v v = 0 := by
    nlinarith [hbulk_nonneg, hb_nonneg v, hsum]
  have hb0 : bB v v = 0 := by
    nlinarith [hbulk_nonneg, hb_nonneg v, hsum]
  have hq0 : ∀ i, qB i v v = 0 := by
    intro i
    exact (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => hq_nonneg i v)).mp hbulk0 i (Finset.mem_univ i)
  obtain ⟨c, hconst⟩ := hbulk v hq0
  have hbconst : bB (constVec c) (constVec c) = 0 := by
    rw [← hconst]
    exact hb0
  by_cases hc : c = 0
  · rw [hconst, hc]
    ext i
    simp [constVec]
  · exfalso
    have hpos : 0 < bB (constVec c) (constVec c) := hbdry c hc
    linarith [hpos, hbconst]

end HOFVM

-- 红灯断言：应仅列标准三项公理，无 sorryAx
#print axioms HOFVM.gradBilin_symm
#print axioms HOFVM.gradBilin_nonneg
#print axioms HOFVM.energyBilin_symm
#print axioms HOFVM.gramMatrix_symm
#print axioms HOFVM.energy_posDef
