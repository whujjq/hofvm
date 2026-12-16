/-
Copyright (c) 2026 Jage. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import HOFVM.PFRTTri.KktAlgebra

/-!
# Abstract pure-Neumann gauge algebra

For an SPD flux mass matrix `W` and a constraint matrix `B` whose kernel is the
constant-pressure line, adding the zero-mean gauge `g ⬝ u = 0` with
`g ⬝ 1 ≠ 0` removes the pressure nullspace.  This is the finite-dimensional
algebra behind the pure-Neumann gauge; the concrete global `B` and its kernel
characterization are later assembly obligations.
-/

namespace HOFVM.PFRTTri

open Matrix
open scoped BigOperators

/-- All-ones pressure vector. -/
noncomputable def onesVec (m : ℕ) : Fin m → ℝ := fun _ => 1

/-- The gauge-augmented KKT residual: `(W c - B u, -Bᵀ c, g ⬝ u)`. -/
noncomputable def gaugeAugmentedKKT {n m : ℕ}
    (W : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (g : Fin m → ℝ) (z : (Fin n → ℝ) × (Fin m → ℝ)) :
    ((Fin n → ℝ) × (Fin m → ℝ)) × ℝ :=
  ((W.mulVec z.1 - B.mulVec z.2, -((Bᵀ).mulVec z.1)), dotProduct g z.2)

theorem gaugeAugmentedKKT_eq_zero {n m : ℕ}
    {W : Matrix (Fin n) (Fin n) ℝ} {B : Matrix (Fin n) (Fin m) ℝ}
    {g : Fin m → ℝ}
    (hW : QuadPosDef W)
    (hker : ∀ u : Fin m → ℝ, B.mulVec u = 0 →
      ∃ lam : ℝ, u = lam • onesVec m)
    (hg : dotProduct g (onesVec m) ≠ 0)
    (z : (Fin n → ℝ) × (Fin m → ℝ))
    (hz : gaugeAugmentedKKT W B g z = ((0, 0), 0)) :
    z = 0 := by
  have hpair := congrArg Prod.fst hz
  have h1 : W.mulVec z.1 - B.mulVec z.2 = 0 := by
    simpa [gaugeAugmentedKKT] using congrArg Prod.fst hpair
  have h2 : -((Bᵀ).mulVec z.1) = 0 := by
    simpa [gaugeAugmentedKKT] using congrArg Prod.snd hpair
  have h3 : dotProduct g z.2 = 0 := by
    simpa [gaugeAugmentedKKT] using congrArg Prod.snd hz
  have hWc : W.mulVec z.1 = B.mulVec z.2 := sub_eq_zero.1 h1
  have hBc : (Bᵀ).mulVec z.1 = 0 := neg_eq_zero.1 h2
  have hdot : dotProduct z.1 (W.mulVec z.1) = 0 := by
    have htrans : dotProduct z.1 (B.mulVec z.2) =
        dotProduct ((Bᵀ).mulVec z.1) z.2 := by
      rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
    calc
      dotProduct z.1 (W.mulVec z.1) = dotProduct z.1 (B.mulVec z.2) := by rw [hWc]
      _ = dotProduct ((Bᵀ).mulVec z.1) z.2 := htrans
      _ = 0 := by rw [hBc]; simp
  have hc : z.1 = 0 := by
    by_contra hc
    have hpos : 0 < dotProduct z.1 (W.mulVec z.1) := hW.2 z.1 hc
    linarith
  have hBu : B.mulVec z.2 = 0 := by
    rw [hc] at hWc
    simpa using hWc.symm
  obtain ⟨lam, hlam⟩ := hker z.2 hBu
  have hlamdot : lam * dotProduct g (onesVec m) = 0 := by
    calc
      lam * dotProduct g (onesVec m) = dotProduct g (lam • onesVec m) := by
        rw [dotProduct_smul]
        simp [smul_eq_mul]
      _ = dotProduct g z.2 := by rw [← hlam]
      _ = 0 := h3
  have hlam0 : lam = 0 := by
    rcases mul_eq_zero.1 hlamdot with h | h
    · exact h
    · exact (hg h).elim
  have hu : z.2 = 0 := by
    rw [hlam, hlam0]
    simp
  exact Prod.ext hc hu

end HOFVM.PFRTTri

-- 红灯断言：应仅标准三公理（propext, Classical.choice, Quot.sound），无 sorryAx
#print axioms HOFVM.PFRTTri.gaugeAugmentedKKT_eq_zero
