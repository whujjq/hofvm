/-
Copyright (c) 2026 Jage. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import HOFVM.PFRTTri.ReferenceAffineChange
import HOFVM.PFRTTri.ReferenceEnergyMeasure
import HOFVM.PFRTTri.AffinePiolaEnergy

/-!
# Affine-Piola physical energy as an actual Lebesgue integral

This file pulls the reference `r=1` constant-tensor energy through the affine
change of variables and identifies it with the physical Piola-transformed
energy density on the image triangle.
-/

namespace HOFVM.PFRTTri

open MvPolynomial
open MeasureTheory
open Matrix
open scoped BigOperators

lemma affineMapFin_injective (J : Matrix (Fin 2) (Fin 2) ℝ) (v : Fin 2 → ℝ)
    (hdet : J.det ≠ 0) : Function.Injective (affineMapFin J v) := by
  intro x y hxy
  have hL : (Matrix.toLin' J) x = (Matrix.toLin' J) y := by
    simpa [affineMapFin, add_left_inj] using hxy
  have h' : J.mulVec x = J.mulVec y := by
    simpa [Matrix.toLin'_apply] using hL
  exact Matrix.mulVec_injective_of_det_ne_zero hdet h'

theorem rt1Energy_eq_fin_integral (a b c : ℝ) (v : Fin 8 → ℝ) :
    rt1Energy a b c v =
      ∫ x in referenceTriangleSetFin,
        (a * (MvPolynomial.eval (fun j : Fin 2 => x j)
            (scalarPoly (rt1D0 v))) ^ 2
          + (2 * b) *
            (MvPolynomial.eval (fun j : Fin 2 => x j)
              (scalarPoly (rt1D0 v))) *
            (MvPolynomial.eval (fun j : Fin 2 => x j)
              (scalarPoly (rt1D1 v)))
          + c * (MvPolynomial.eval (fun j : Fin 2 => x j)
              (scalarPoly (rt1D1 v))) ^ 2) ∂volume := by
  let p : R2PolyR :=
    a • (scalarPoly (rt1D0 v) * scalarPoly (rt1D0 v))
      + (2 * b) • (scalarPoly (rt1D0 v) * scalarPoly (rt1D1 v))
      + c • (scalarPoly (rt1D1 v) * scalarPoly (rt1D1 v))
  have hp : rt1Energy a b c v = triIntegralR p := by
    unfold rt1Energy scalarBilin
    dsimp [p]
    rw [triIntegralR_add, triIntegralR_add,
      triIntegralR_smul, triIntegralR_smul, triIntegralR_smul]
  rw [hp, ← eval_integral_referenceTriangleSetFin p]
  apply setIntegral_congr_fun referenceTriangleSetFin_measurable
  intro x hx
  dsimp [p]
  simp [MvPolynomial.eval_add, MvPolynomial.eval_mul]
  ring

noncomputable def piolaEnergyDensity
    (J LamInv : Matrix (Fin 2) (Fin 2) ℝ) (v : Fin 8 → ℝ)
    (y : Fin 2 → ℝ) : ℝ :=
  let x := Function.invFun (affineMapFin J 0) y
  let q0 := MvPolynomial.eval (fun j : Fin 2 => x j)
    (scalarPoly (rt1D0 v))
  let q1 := MvPolynomial.eval (fun j : Fin 2 => x j)
    (scalarPoly (rt1D1 v))
  let M := affinePiolaM J LamInv
  (1 / J.det ^ 2) *
    (M 0 0 * q0 ^ 2 + 2 * M 0 1 * q0 * q1 + M 1 1 * q1 ^ 2)

theorem affinePiolaEnergy_eq_physical_integral
    {J LamInv : Matrix (Fin 2) (Fin 2) ℝ} (hJ : 0 < J.det)
    (hLam : LamInv.PosDef) (v : Fin 8 → ℝ) :
    affinePiolaEnergy J LamInv v =
      ∫ y in affineMapFin J 0 '' referenceTriangleSetFin,
        piolaEnergyDensity J LamInv v y ∂volume := by
  let F : (Fin 2 → ℝ) → (Fin 2 → ℝ) := affineMapFin J 0
  let M := affinePiolaM J LamInv
  let d0 := scalarPoly (rt1D0 v)
  let d1 := scalarPoly (rt1D1 v)
  have hdetn : J.det ≠ 0 := ne_of_gt hJ
  have hFinj : Function.Injective F :=
    affineMapFin_injective J 0 hdetn
  have hcov := affine_change_of_variables J 0 hdetn
    (piolaEnergyDensity J LamInv v)
  have hleft : ∀ x : Fin 2 → ℝ,
      Function.invFun F (F x) = x := by
    intro x
    exact Function.leftInverse_invFun hFinj x
  have hdensity : ∀ x ∈ referenceTriangleSetFin,
      piolaEnergyDensity J LamInv v (F x) =
        (1 / J.det ^ 2) *
          (M 0 0 * (MvPolynomial.eval (fun j : Fin 2 => x j) d0) ^ 2
            + 2 * M 0 1 * (MvPolynomial.eval (fun j : Fin 2 => x j) d0) *
              (MvPolynomial.eval (fun j : Fin 2 => x j) d1)
            + M 1 1 * (MvPolynomial.eval (fun j : Fin 2 => x j) d1) ^ 2) := by
    intro x hx
    unfold piolaEnergyDensity
    dsimp [F, M, d0, d1]
    rw [hleft x]
  have hdetabs : |J.det| = J.det := abs_of_pos hJ
  have htrans := congrArg (fun t : ℝ => (1 / J.det) * t) hcov
  -- Rewrite the pullback integral using the density formula.
  have hcov' : (∫ y in F '' referenceTriangleSetFin,
      piolaEnergyDensity J LamInv v y ∂volume)
      = |J.det| • ∫ x in referenceTriangleSetFin,
          piolaEnergyDensity J LamInv v (F x) ∂volume := by
    rw [hcov, integral_smul]
  have hPull : (∫ x in referenceTriangleSetFin,
      piolaEnergyDensity J LamInv v (F x) ∂volume)
      = (1 / J.det ^ 2) *
          ∫ x in referenceTriangleSetFin,
            (M 0 0 * (MvPolynomial.eval (fun j : Fin 2 => x j) d0) ^ 2
              + 2 * M 0 1 * (MvPolynomial.eval (fun j : Fin 2 => x j) d0) *
                (MvPolynomial.eval (fun j : Fin 2 => x j) d1)
              + M 1 1 * (MvPolynomial.eval (fun j : Fin 2 => x j) d1) ^ 2)
            ∂volume := by
    rw [← integral_const_mul]
    apply setIntegral_congr_fun referenceTriangleSetFin_measurable
    intro x hx
    exact hdensity x hx
  have href : (∫ x in referenceTriangleSetFin,
      (M 0 0 * (MvPolynomial.eval (fun j : Fin 2 => x j) d0) ^ 2
        + 2 * M 0 1 * (MvPolynomial.eval (fun j : Fin 2 => x j) d0) *
          (MvPolynomial.eval (fun j : Fin 2 => x j) d1)
        + M 1 1 * (MvPolynomial.eval (fun j : Fin 2 => x j) d1) ^ 2)
        ∂volume) = rt1Energy (M 0 0) (M 0 1) (M 1 1) v := by
    exact (rt1Energy_eq_fin_integral (M 0 0) (M 0 1) (M 1 1) v).symm
  unfold affinePiolaEnergy
  rw [hcov', hPull, href]
  simp only [smul_eq_mul, hdetabs]
  field_simp [hdetn]
  ring

theorem piolaEnergyDensity_affineMap
    {J LamInv : Matrix (Fin 2) (Fin 2) ℝ} (hJ : 0 < J.det)
    (v : Fin 8 → ℝ) (x : Fin 2 → ℝ) :
    piolaEnergyDensity J LamInv v (affineMapFin J 0 x) =
      let q0 := MvPolynomial.eval (fun j : Fin 2 => x j)
        (scalarPoly (rt1D0 v))
      let q1 := MvPolynomial.eval (fun j : Fin 2 => x j)
        (scalarPoly (rt1D1 v))
      let M := affinePiolaM J LamInv
      (1 / J.det ^ 2) *
        (M 0 0 * q0 ^ 2 + 2 * M 0 1 * q0 * q1 + M 1 1 * q1 ^ 2) := by
  let F : (Fin 2 → ℝ) → (Fin 2 → ℝ) := affineMapFin J 0
  let M := affinePiolaM J LamInv
  let q0 := MvPolynomial.eval (fun j : Fin 2 => x j) (scalarPoly (rt1D0 v))
  let q1 := MvPolynomial.eval (fun j : Fin 2 => x j) (scalarPoly (rt1D1 v))
  have hleft : Function.invFun F (F x) = x :=
    Function.leftInverse_invFun (affineMapFin_injective J 0 (ne_of_gt hJ)) x
  unfold piolaEnergyDensity
  dsimp [F, M, q0, q1]
  rw [hleft]

theorem affinePiolaEnergy_eq_mass_quadratic
    (J LamInv : Matrix (Fin 2) (Fin 2) ℝ) (v : Fin 8 → ℝ) :
    affinePiolaEnergy J LamInv v =
      dotProduct v ((affinePiolaMassMatrix (J := J) (LamInv := LamInv)).mulVec v) := by
  unfold affinePiolaEnergy affinePiolaMassMatrix
  dsimp only
  rw [Matrix.smul_mulVec, dotProduct_smul, rt1MassMatrix_dotProduct]
  simp [smul_eq_mul]

end HOFVM.PFRTTri

-- 红灯断言：应仅标准三公理（propext, Classical.choice, Quot.sound），无 sorryAx
#print axioms HOFVM.PFRTTri.rt1Energy_eq_fin_integral
#print axioms HOFVM.PFRTTri.affinePiolaEnergy_eq_physical_integral
#print axioms HOFVM.PFRTTri.affinePiolaEnergy_eq_mass_quadratic
#print axioms HOFVM.PFRTTri.piolaEnergyDensity_affineMap
