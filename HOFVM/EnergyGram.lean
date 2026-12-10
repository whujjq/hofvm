/-
Copyright (c) 2026 Jage. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib

/-!
# Assumption 5（§1–3）：能量 Gram 矩阵的对称性

对应 `docs/deepseek-audit/03-stability.md` §1–3。

在干净的抽象层（无几何）上：离散能量型为 `Q(v) = ∑ᵢ qᵢ(v) + b(v)`，
其中每个 `qᵢ` 是非负二次型（标准实例 `qᵢ v = ‖Tᵢ v‖²`，`Tᵢ` 线性），`b` 是边界跳项。
本文件在有限维空间 `Fin n → ℝ` 上证明：

* **对称（按构造）**：能量双线性型 `energyBilin`（逐项对称 `qBᵢ`、`bB`）对称，
  故其 Gram 矩阵 `gramMatrix` 对称（`gramMatrix_symm`）；
* `gradBilin`（体量项标准实例 `(T u)·(T v)`）对称且对角非负。

**尚未形式化**（留待后续，不作 sorry）：正定性 `Q(v)=0 ⇒ v=0`（`energy_posDef`）——
其论证结构（体量项消失 ⇒ 常数 + 边界项在非零常数上严格正 ⇒ 常数=0）已在
`docs/deepseek-audit/03-stability.md` §2–3 给出，但逐项非负和为零的 `nlinarith`
组装尚待收口。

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

end HOFVM

-- 红灯断言：应仅列标准三项公理，无 sorryAx
#print axioms HOFVM.gradBilin_symm
#print axioms HOFVM.gradBilin_nonneg
#print axioms HOFVM.energyBilin_symm
#print axioms HOFVM.gramMatrix_symm
