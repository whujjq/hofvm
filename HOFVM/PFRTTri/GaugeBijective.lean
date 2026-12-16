/-
Copyright (c) 2026 Jage. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import HOFVM.PFRTTri.GaugeAlgebra
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Square pure-Neumann gauge KKT bijectivity

To make the pure-Neumann gauge system square, include the scalar gauge
multiplier `λ` and solve:

`W c - B u = f`,  `-Bᵀ c + λ g = 0`,  `g ⬝ u = 0`.

Under SPD `W`, `ker B = span{1}`, and `g ⬝ 1 ≠ 0`, the homogeneous system has
only the zero solution.  Since the map is a finite-dimensional linear
endomorphism, it is bijective and every right-hand side has a unique solution.
-/

namespace HOFVM.PFRTTri

open Matrix
open scoped BigOperators

noncomputable def gaugeSquareKKT {n m : ℕ}
    (W : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (g : Fin m → ℝ)
    (z : ((Fin n → ℝ) × (Fin m → ℝ)) × ℝ) :
    ((Fin n → ℝ) × (Fin m → ℝ)) × ℝ :=
  ((W.mulVec z.1.1 - B.mulVec z.1.2,
    -((Bᵀ).mulVec z.1.1) + z.2 • g), dotProduct g z.1.2)

theorem gaugeSquareKKT_eq_zero {n m : ℕ}
    {W : Matrix (Fin n) (Fin n) ℝ} {B : Matrix (Fin n) (Fin m) ℝ}
    {g : Fin m → ℝ}
    (hW : QuadPosDef W)
    (hker : ∀ u : Fin m → ℝ, B.mulVec u = 0 →
      ∃ lam : ℝ, u = lam • onesVec m)
    (hg : dotProduct g (onesVec m) ≠ 0)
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
  have hBu : B.mulVec z.1.2 = W.mulVec z.1.1 := hWc.symm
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
  have hlamdot : lam * dotProduct g (onesVec m) = 0 := by
    calc
      lam * dotProduct g (onesVec m) = dotProduct g (lam • onesVec m) := by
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

noncomputable def gaugeSquareKKTLinear {n m : ℕ}
    (W : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (g : Fin m → ℝ) :
    (((Fin n → ℝ) × (Fin m → ℝ)) × ℝ) →ₗ[ℝ]
      (((Fin n → ℝ) × (Fin m → ℝ)) × ℝ) where
  toFun := gaugeSquareKKT W B g
  map_add' := by
    intro z w
    apply Prod.ext
    · apply Prod.ext
      · funext i
        simp [gaugeSquareKKT, Matrix.mulVec_add]
        abel
      · funext i
        simp [gaugeSquareKKT, Matrix.mulVec_add, add_smul]
        abel
    · simp [gaugeSquareKKT, dotProduct_add]
  map_smul' := by
    intro s z
    apply Prod.ext
    · apply Prod.ext
      · funext i
        simp [gaugeSquareKKT, Matrix.mulVec_smul, smul_sub]
      · funext i
        simp [gaugeSquareKKT, Matrix.mulVec_smul, mul_smul, smul_add]
    · simp [gaugeSquareKKT, dotProduct_smul]

theorem gaugeSquareKKT_bijective {n m : ℕ}
    {W : Matrix (Fin n) (Fin n) ℝ} {B : Matrix (Fin n) (Fin m) ℝ}
    {g : Fin m → ℝ}
    (hW : QuadPosDef W)
    (hker : ∀ u : Fin m → ℝ, B.mulVec u = 0 →
      ∃ lam : ℝ, u = lam • onesVec m)
    (hg : dotProduct g (onesVec m) ≠ 0) :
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
    have hkerz := gaugeSquareKKT_eq_zero hW hker hg (z - w) hlin'
    exact sub_eq_zero.mp hkerz
  refine ⟨?_, ?_⟩
  · intro z w h
    exact hinj h
  · exact LinearMap.injective_iff_surjective.mp hinj

-- 红灯断言：应仅标准三公理（propext, Classical.choice, Quot.sound），无 sorryAx
#print axioms HOFVM.PFRTTri.gaugeSquareKKT_eq_zero
#print axioms HOFVM.PFRTTri.gaugeSquareKKT_bijective
