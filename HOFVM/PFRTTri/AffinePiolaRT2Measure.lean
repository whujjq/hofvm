/-
Copyright (c) 2026 Jage. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import HOFVM.PFRTTri.AffinePiolaMeasure
import HOFVM.PFRTTri.ReferenceRT2EnergyMeasure
import HOFVM.PFRTTri.AffinePiolaRT2

/-!
# `r=2` affine-Piola physical energy as a Lebesgue integral

The measure-level `r=2` reference energy is pulled through the affine change of
variables, giving the actual two-dimensional integral of the Piola-transformed
energy density on the image triangle.
-/

namespace HOFVM.PFRTTri

open MvPolynomial
open MeasureTheory
open Matrix
open scoped BigOperators

noncomputable def affinePiolaRT2Energy
    (J LamInv : Matrix (Fin 2) (Fin 2) ℝ) (v : Fin 15 → ℝ) : ℝ :=
  let M := affinePiolaM J LamInv
  (1 / J.det) * rt2Energy (M 0 0) (M 0 1) (M 1 1) v

noncomputable def piolaEnergyDensityRT2
    (J LamInv : Matrix (Fin 2) (Fin 2) ℝ) (v : Fin 15 → ℝ)
    (y : Fin 2 → ℝ) : ℝ :=
  let x := Function.invFun (affineMapFin J 0) y
  let qx := MvPolynomial.eval (fun j : Fin 2 => x j)
    (scalarPoly3 (rt2XVec v))
  let qy := MvPolynomial.eval (fun j : Fin 2 => x j)
    (scalarPoly3 (rt2YVec v))
  let M := affinePiolaM J LamInv
  (1 / J.det ^ 2) *
    (M 0 0 * qx ^ 2 + 2 * M 0 1 * qx * qy + M 1 1 * qy ^ 2)

theorem affinePiolaRT2Energy_eq_physical_integral
    {J LamInv : Matrix (Fin 2) (Fin 2) ℝ} (hJ : 0 < J.det)
    (_hLam : LamInv.PosDef) (v : Fin 15 → ℝ) :
    affinePiolaRT2Energy J LamInv v =
      ∫ y in affineMapFin J 0 '' referenceTriangleSetFin,
        piolaEnergyDensityRT2 J LamInv v y ∂volume := by
  let F : (Fin 2 → ℝ) → (Fin 2 → ℝ) := affineMapFin J 0
  let M := affinePiolaM J LamInv
  let d0 := scalarPoly3 (rt2XVec v)
  let d1 := scalarPoly3 (rt2YVec v)
  have hdetn : J.det ≠ 0 := ne_of_gt hJ
  have hFinj : Function.Injective F :=
    affineMapFin_injective J 0 hdetn
  have hcov := affine_change_of_variables J 0 hdetn
    (piolaEnergyDensityRT2 J LamInv v)
  have hleft : ∀ x : Fin 2 → ℝ,
      Function.invFun F (F x) = x := by
    intro x
    exact Function.leftInverse_invFun hFinj x
  have hdensity : ∀ x ∈ referenceTriangleSetFin,
      piolaEnergyDensityRT2 J LamInv v (F x) =
        (1 / J.det ^ 2) *
          (M 0 0 * (MvPolynomial.eval (fun j : Fin 2 => x j) d0) ^ 2
            + 2 * M 0 1 * (MvPolynomial.eval (fun j : Fin 2 => x j) d0) *
              (MvPolynomial.eval (fun j : Fin 2 => x j) d1)
            + M 1 1 * (MvPolynomial.eval (fun j : Fin 2 => x j) d1) ^ 2) := by
    intro x hx
    unfold piolaEnergyDensityRT2
    dsimp [F, M, d0, d1]
    rw [hleft x]
  have hdetabs : |J.det| = J.det := abs_of_pos hJ
  have hcov' : (∫ y in F '' referenceTriangleSetFin,
      piolaEnergyDensityRT2 J LamInv v y ∂volume)
      = |J.det| • ∫ x in referenceTriangleSetFin,
          piolaEnergyDensityRT2 J LamInv v (F x) ∂volume := by
    rw [hcov, integral_smul]
  have hPull : (∫ x in referenceTriangleSetFin,
      piolaEnergyDensityRT2 J LamInv v (F x) ∂volume)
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
        ∂volume) = rt2Energy (M 0 0) (M 0 1) (M 1 1) v := by
    exact (rt2Energy_eq_fin_integral (M 0 0) (M 0 1) (M 1 1) v).symm
  unfold affinePiolaRT2Energy
  rw [hcov', hPull, href]
  simp only [smul_eq_mul, hdetabs]
  field_simp [hdetn]
  ring

theorem affinePiolaRT2Energy_eq_mass_quadratic
    (J LamInv : Matrix (Fin 2) (Fin 2) ℝ) (v : Fin 15 → ℝ) :
    affinePiolaRT2Energy J LamInv v =
      dotProduct v ((affinePiolaRT2MassMatrix (J := J) (LamInv := LamInv)).mulVec v) := by
  let M := affinePiolaM J LamInv
  unfold affinePiolaRT2Energy
  rw [affinePiolaRT2MassMatrix_eq_smul]
  rw [Matrix.smul_mulVec, dotProduct_smul, rt2MassMatrix_dotProduct]
  simp [M, smul_eq_mul]

theorem piolaEnergyDensityRT2_affineMap
    {J LamInv : Matrix (Fin 2) (Fin 2) ℝ} (hJ : 0 < J.det)
    (v : Fin 15 → ℝ) (x : Fin 2 → ℝ) :
    piolaEnergyDensityRT2 J LamInv v (affineMapFin J 0 x) =
      let qx := MvPolynomial.eval (fun j : Fin 2 => x j)
        (scalarPoly3 (rt2XVec v))
      let qy := MvPolynomial.eval (fun j : Fin 2 => x j)
        (scalarPoly3 (rt2YVec v))
      let M := affinePiolaM J LamInv
      (1 / J.det ^ 2) *
        (M 0 0 * qx ^ 2 + 2 * M 0 1 * qx * qy + M 1 1 * qy ^ 2) := by
  let F : (Fin 2 → ℝ) → (Fin 2 → ℝ) := affineMapFin J 0
  let M := affinePiolaM J LamInv
  let qx := MvPolynomial.eval (fun j : Fin 2 => x j) (scalarPoly3 (rt2XVec v))
  let qy := MvPolynomial.eval (fun j : Fin 2 => x j) (scalarPoly3 (rt2YVec v))
  have hleft : Function.invFun F (F x) = x :=
    Function.leftInverse_invFun (affineMapFin_injective J 0 (ne_of_gt hJ)) x
  unfold piolaEnergyDensityRT2
  dsimp [F, M, qx, qy]
  rw [hleft]

theorem affinePiolaRT2Energy_pos
    {J LamInv : Matrix (Fin 2) (Fin 2) ℝ} (hJ : 0 < J.det)
    (hLam : LamInv.PosDef) {v : Fin 15 → ℝ} (hv : v ≠ 0) :
    0 < affinePiolaRT2Energy J LamInv v := by
  rw [affinePiolaRT2Energy_eq_mass_quadratic]
  exact (affinePiolaRT2MassMatrix_quadPosDef hJ hLam).2 v hv

end HOFVM.PFRTTri

-- 红灯断言：应仅标准三公理（propext, Classical.choice, Quot.sound），无 sorryAx
#print axioms HOFVM.PFRTTri.affinePiolaRT2Energy_eq_physical_integral
#print axioms HOFVM.PFRTTri.piolaEnergyDensityRT2_affineMap
#print axioms HOFVM.PFRTTri.affinePiolaRT2Energy_pos
