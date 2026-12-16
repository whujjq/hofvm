/-
Copyright (c) 2026 Jage. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import HOFVM.PFRTTri.ReferenceWeakNeumannKernel
import HOFVM.PFRTTri.GaugeBijective
import HOFVM.PFRTTri.ReferenceWeakNeumannKernelRT2

/-!
# Pure-Neumann gauge for the reference RT1 cell

The zero-face-moment weak constraint has kernel the constant-pressure line.
Adding the gauge multiplier yields a bijective square KKT system for the
reference-cell free interior flux DOFs and `P_1` pressure.
-/

namespace HOFVM.PFRTTri

open Matrix
open scoped BigOperators

theorem gaugeSquareKKT_eq_zero_of_kernel_vec {n m : ℕ}
    {W : Matrix (Fin n) (Fin n) ℝ} {B : Matrix (Fin n) (Fin m) ℝ}
    {g k : Fin m → ℝ}
    (hW : QuadPosDef W)
    (hker : ∀ u : Fin m → ℝ, B.mulVec u = 0 → ∃ lam : ℝ, u = lam • k)
    (hg : dotProduct g k ≠ 0)
    (z : ((Fin n → ℝ) × (Fin m → ℝ)) × ℝ)
    (hz : gaugeSquareKKT W B g z = ((0, 0), 0)) :
    z = 0 := by
  have hpair := congrArg Prod.fst hz
  have h1 : W.mulVec z.1.1 - B.mulVec z.1.2 = 0 := by
    simpa [gaugeSquareKKT] using congrArg Prod.fst hpair
  have h2 : -((Bᵀ).mulVec z.1.1) + z.2 • g = 0 := by
    simpa [gaugeSquareKKT] using congrArg Prod.snd hpair
  have h3 : dotProduct g z.1.2 = 0 := by
    simpa [gaugeSquareKKT] using congrArg Prod.snd hz
  have hWc : W.mulVec z.1.1 = B.mulVec z.1.2 := sub_eq_zero.1 h1
  have hdotB : dotProduct z.1.1 (B.mulVec z.1.2) = 0 := by
    have hdot := congrArg (fun v : Fin m → ℝ => dotProduct v z.1.2) h2
    simp [dotProduct_add, dotProduct_smul, h3] at hdot
    have htrans : dotProduct ((Bᵀ).mulVec z.1.1) z.1.2 =
        dotProduct z.1.1 (B.mulVec z.1.2) := by
      rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
    rw [htrans] at hdot
    simpa using hdot
  have hquad : dotProduct z.1.1 (W.mulVec z.1.1) = 0 := by
    calc
      dotProduct z.1.1 (W.mulVec z.1.1) =
          dotProduct z.1.1 (B.mulVec z.1.2) := by rw [hWc]
      _ = 0 := hdotB
  have hc : z.1.1 = 0 := by
    by_contra hc
    have hpos : 0 < dotProduct z.1.1 (W.mulVec z.1.1) := hW.2 z.1.1 hc
    linarith
  have hBu0 : B.mulVec z.1.2 = 0 := by
    rw [hc] at hWc
    simpa using hWc.symm
  obtain ⟨lam, hlam⟩ := hker z.1.2 hBu0
  have hlamdot : lam * dotProduct g k = 0 := by
    calc
      lam * dotProduct g k = dotProduct g (lam • k) := by
        rw [dotProduct_smul]
        simp [smul_eq_mul]
      _ = dotProduct g z.1.2 := by rw [← hlam]
      _ = 0 := h3
  have hlam0 : lam = 0 := by
    rcases mul_eq_zero.1 hlamdot with h | h
    · exact h
    · exact (hg h).elim
  have hu : z.1.2 = 0 := by
    rw [hlam, hlam0]
    simp
  have hgne : g ≠ 0 := by
    intro hg0
    apply hg
    simp [hg0]
  have hlambda : z.2 = 0 := by
    have h2' : z.2 • g = 0 := by
      simpa [hc] using h2
    rcases smul_eq_zero.1 h2' with h | h
    · exact h
    · exact (hgne h).elim
  exact Prod.ext (Prod.ext hc hu) hlambda

theorem gaugeSquareKKT_bijective_of_kernel_vec {n m : ℕ}
    {W : Matrix (Fin n) (Fin n) ℝ} {B : Matrix (Fin n) (Fin m) ℝ}
    {g k : Fin m → ℝ}
    (hW : QuadPosDef W)
    (hker : ∀ u : Fin m → ℝ, B.mulVec u = 0 → ∃ lam : ℝ, u = lam • k)
    (hg : dotProduct g k ≠ 0) :
    Function.Bijective (gaugeSquareKKT W B g) := by
  have hinj : Function.Injective (gaugeSquareKKTLinear W B g) := by
    intro z w h
    have hlin : gaugeSquareKKTLinear W B g (z - w) = 0 := by
      rw [map_sub, h, sub_self]
    have hlin' : gaugeSquareKKT W B g (z - w) = ((0, 0), 0) := by
      have hlin0 : gaugeSquareKKT W B g (z - w) = 0 := by
        simpa [gaugeSquareKKTLinear] using hlin
      rw [show (0 : (((Fin n → ℝ) × (Fin m → ℝ)) × ℝ)) = ((0, 0), 0) by rfl]
        at hlin0
      exact hlin0
    have hkerz := gaugeSquareKKT_eq_zero_of_kernel_vec hW hker hg (z - w) hlin'
    exact sub_eq_zero.mp hkerz
  refine ⟨?_, ?_⟩
  · intro z w h
    exact hinj h
  · exact LinearMap.injective_iff_surjective.mp hinj

noncomputable def constantPressureVec3 : Fin 3 → ℝ :=
  fun i => if i = 0 then 1 else 0

theorem referenceRT1_pureNeumann_gauge_bijective {a b c : ℝ}
    (ha : 0 < a) (hdet : 0 < a * c - b ^ 2) :
    Function.Bijective
      (gaugeSquareKKT (freeMassMatrixRT1 a b c)
        freeWeakConstraintMatrixRT1 constantPressureVec3) := by
  apply gaugeSquareKKT_bijective_of_kernel_vec
    (k := constantPressureVec3)
  · exact freeMassMatrixRT1_quadPosDef ha hdet
  · intro u hu
    change ∃ lam : ℝ, u = lam • (fun i : Fin 3 => if i = 0 then 1 else 0)
    simpa using freeWeakConstraintMatrixRT1_kernel u hu
  · simp [constantPressureVec3, dotProduct]

theorem referenceRT1_pureNeumann_gauge_exists_unique {a b c : ℝ}
    (ha : 0 < a) (hdet : 0 < a * c - b ^ 2)
    (rhs : ((Fin 2 → ℝ) × (Fin 3 → ℝ)) × ℝ) :
    ∃! z : ((Fin 2 → ℝ) × (Fin 3 → ℝ)) × ℝ,
      gaugeSquareKKT (freeMassMatrixRT1 a b c)
        freeWeakConstraintMatrixRT1 constantPressureVec3 z = rhs := by
  have hb := referenceRT1_pureNeumann_gauge_bijective ha hdet
  obtain ⟨z, hz⟩ := hb.2 rhs
  refine ⟨z, hz, ?_⟩
  intro w hw
  exact hb.1 (by rw [hw, hz])

noncomputable def constantPressureVec6 : Fin 6 → ℝ :=
  fun i => if i = 0 then 1 else 0

theorem referenceRT2_pureNeumann_gauge_bijective {a b c : ℝ}
    (ha : 0 < a) (hdet : 0 < a * c - b ^ 2) :
    Function.Bijective
      (gaugeSquareKKT (freeMassMatrixRT2 a b c)
        freeWeakConstraintMatrixRT2 constantPressureVec6) := by
  apply gaugeSquareKKT_bijective_of_kernel_vec
    (k := constantPressureVec6)
  · exact freeMassMatrixRT2_quadPosDef ha hdet
  · intro u hu
    change ∃ lam : ℝ, u = lam • (fun i : Fin 6 => if i = 0 then 1 else 0)
    simpa using freeWeakConstraintMatrixRT2_kernel u hu
  · simp [constantPressureVec6, dotProduct]

theorem referenceRT2_pureNeumann_gauge_exists_unique {a b c : ℝ}
    (ha : 0 < a) (hdet : 0 < a * c - b ^ 2)
    (rhs : ((Fin 6 → ℝ) × (Fin 6 → ℝ)) × ℝ) :
    ∃! z : ((Fin 6 → ℝ) × (Fin 6 → ℝ)) × ℝ,
      gaugeSquareKKT (freeMassMatrixRT2 a b c)
        freeWeakConstraintMatrixRT2 constantPressureVec6 z = rhs := by
  have hb := referenceRT2_pureNeumann_gauge_bijective ha hdet
  obtain ⟨z, hz⟩ := hb.2 rhs
  refine ⟨z, hz, ?_⟩
  intro w hw
  exact hb.1 (by rw [hw, hz])

end HOFVM.PFRTTri

-- 红灯断言：应仅标准三公理（propext, Classical.choice, Quot.sound），无 sorryAx
#print axioms HOFVM.PFRTTri.gaugeSquareKKT_eq_zero_of_kernel_vec
#print axioms HOFVM.PFRTTri.gaugeSquareKKT_bijective_of_kernel_vec
#print axioms HOFVM.PFRTTri.referenceRT1_pureNeumann_gauge_bijective
#print axioms HOFVM.PFRTTri.referenceRT1_pureNeumann_gauge_exists_unique
#print axioms HOFVM.PFRTTri.referenceRT2_pureNeumann_gauge_bijective
#print axioms HOFVM.PFRTTri.referenceRT2_pureNeumann_gauge_exists_unique
