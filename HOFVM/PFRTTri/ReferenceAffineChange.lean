/-
Copyright (c) 2026 Jage. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import HOFVM.PFRTTri.ReferenceLebesgueTriangle
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.LinearAlgebra.Determinant
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Affine change of variables on the reference triangle

The reference triangle is transferred to `Fin 2 → ℝ`; for any invertible
2×2 matrix `J`, the affine map `x ↦ v + J x` changes the two-dimensional
Lebesgue integral by `|det J|`.
-/

namespace HOFVM.PFRTTri

open MeasureTheory
open scoped BigOperators

noncomputable def referenceTriangleSetFin : Set (Fin 2 → ℝ) :=
  {x | 0 ≤ x 0 ∧ x 0 ≤ 1 ∧ 0 ≤ x 1 ∧ x 1 ≤ 1 - x 0}

lemma referenceTriangleSetFin_measurable :
    MeasurableSet referenceTriangleSetFin := by
  have hclosed : IsClosed referenceTriangleSetFin := by
    have h1 : IsClosed {x : Fin 2 → ℝ | 0 ≤ x 0} :=
      isClosed_le continuous_const (continuous_apply 0)
    have h2 : IsClosed {x : Fin 2 → ℝ | x 0 ≤ 1} :=
      isClosed_le (continuous_apply 0) continuous_const
    have h3 : IsClosed {x : Fin 2 → ℝ | 0 ≤ x 1} :=
      isClosed_le continuous_const (continuous_apply 1)
    have h4 : IsClosed {x : Fin 2 → ℝ | x 1 ≤ 1 - x 0} :=
      isClosed_le (continuous_apply 1)
        (continuous_const.sub (continuous_apply 0))
    have heq : referenceTriangleSetFin =
        {x : Fin 2 → ℝ | 0 ≤ x 0} ∩ {x | x 0 ≤ 1} ∩
          {x | 0 ≤ x 1} ∩ {x | x 1 ≤ 1 - x 0} := by
      ext x
      simp [referenceTriangleSetFin, and_assoc]
    rw [heq]
    exact h1.inter h2 |>.inter h3 |>.inter h4
  exact hclosed.measurableSet

lemma finTwoArrow_preimage_referenceTriangleSet :
    MeasurableEquiv.finTwoArrow ⁻¹' referenceTriangleSet =
      referenceTriangleSetFin := by
  ext x
  simp [referenceTriangleSet, referenceTriangleSetFin,
    MeasurableEquiv.finTwoArrow]

theorem eval_integral_referenceTriangleSetFin (p : R2PolyR) :
    (∫ x in referenceTriangleSetFin,
      MvPolynomial.eval (fun j : Fin 2 => x j) p ∂volume)
      = triIntegralR p := by
  have hmap : MeasurePreserving
      (MeasurableEquiv.finTwoArrow (α := ℝ)) volume volume :=
    volume_preserving_finTwoArrow ℝ
  have h := setIntegral_map_equiv (μ := volume)
    (MeasurableEquiv.finTwoArrow (α := ℝ))
    (fun z : ℝ × ℝ =>
      MvPolynomial.eval (fun j : Fin 2 => if j = 0 then z.1 else z.2) p)
    referenceTriangleSet
  rw [hmap.map_eq, finTwoArrow_preimage_referenceTriangleSet] at h
  have h' : (∫ x in referenceTriangleSetFin,
      MvPolynomial.eval (fun j : Fin 2 => x j) p ∂volume)
      = ∫ x in referenceTriangleSetFin,
          MvPolynomial.eval
            (fun j : Fin 2 => if j = 0 then x 0 else x 1) p ∂volume := by
    apply setIntegral_congr_fun referenceTriangleSetFin_measurable
    intro x hx
    congr 1
    funext j
    fin_cases j <;> simp
  have hQ : (∫ x in referenceTriangleSetFin,
      MvPolynomial.eval
        (fun j : Fin 2 =>
          if j = 0 then (MeasurableEquiv.finTwoArrow x).1
          else (MeasurableEquiv.finTwoArrow x).2) p ∂volume)
      = ∫ x in referenceTriangleSetFin,
          MvPolynomial.eval
            (fun j : Fin 2 => if j = 0 then x 0 else x 1) p ∂volume := by
    apply setIntegral_congr_fun referenceTriangleSetFin_measurable
    intro x hx
    congr 1
  have h2 : (∫ x in referenceTriangleSetFin,
      MvPolynomial.eval
        (fun j : Fin 2 => if j = 0 then x 0 else x 1) p ∂volume)
      = ∫ y in referenceTriangleSet,
          MvPolynomial.eval
            (fun j : Fin 2 => if j = 0 then y.1 else y.2) p ∂volume :=
    hQ.symm.trans h.symm
  rw [h', h2]
  exact eval_integral_referenceTriangleSet_volume p

noncomputable def affineMapFin (J : Matrix (Fin 2) (Fin 2) ℝ) (v : Fin 2 → ℝ)
    (x : Fin 2 → ℝ) : Fin 2 → ℝ :=
  v + (Matrix.toLin' J) x

theorem affineMapFin_continuous (J : Matrix (Fin 2) (Fin 2) ℝ) (v : Fin 2 → ℝ) :
    Continuous (affineMapFin J v) := by
  unfold affineMapFin
  exact continuous_const.add
    ((Matrix.toLin' J).toContinuousLinearMap.continuous)

theorem affine_change_of_variables
    (J : Matrix (Fin 2) (Fin 2) ℝ) (v : Fin 2 → ℝ) (hdet : J.det ≠ 0)
    (g : (Fin 2 → ℝ) → ℝ) :
    (∫ y in affineMapFin J v '' referenceTriangleSetFin, g y ∂volume)
      = ∫ x in referenceTriangleSetFin,
          |J.det| • g (affineMapFin J v x) ∂volume := by
  let L : (Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ) := Matrix.toLin' J
  let Lc : (Fin 2 → ℝ) →L[ℝ] (Fin 2 → ℝ) := L.toContinuousLinearMap
  have hdetc : Lc.det = J.det := by
    simp [Lc, L, LinearMap.det_toContinuousLinearMap, LinearMap.det_toLin']
  have hs : MeasurableSet referenceTriangleSetFin :=
    referenceTriangleSetFin_measurable
  have hderiv : ∀ x ∈ referenceTriangleSetFin,
      HasFDerivWithinAt (affineMapFin J v) Lc referenceTriangleSetFin x := by
    intro x hx
    have hlin : HasFDerivAt (fun x : Fin 2 → ℝ => L x) Lc x :=
      Lc.hasFDerivAt
    have hf : HasFDerivAt (fun x : Fin 2 → ℝ => v + L x) Lc x :=
      hlin.const_add v
    exact hf.hasFDerivWithinAt
  have hLinj : Function.Injective L := by
    intro x y h
    have h' : J.mulVec x = J.mulVec y := by
      simpa [L, Matrix.toLin'_apply] using h
    exact Matrix.mulVec_injective_of_det_ne_zero hdet h'
  have hinj : Set.InjOn (affineMapFin J v) referenceTriangleSetFin := by
    intro x hx y hy hxy
    have hL : L x = L y := by
      simpa [affineMapFin, L, add_left_inj] using hxy
    exact hLinj hL
  have h := integral_image_eq_integral_abs_det_fderiv_smul
    (μ := volume)
    (f := affineMapFin J v)
    (f' := fun _ : Fin 2 → ℝ => Lc)
    (s := referenceTriangleSetFin) hs hderiv hinj g
  rw [h]
  have hdetabs : |(Lc).det| = |J.det| := by rw [hdetc]
  simp only [hdetabs]

end HOFVM.PFRTTri

-- 红灯断言：应仅标准三公理（propext, Classical.choice, Quot.sound），无 sorryAx
#print axioms HOFVM.PFRTTri.eval_integral_referenceTriangleSetFin
#print axioms HOFVM.PFRTTri.affine_change_of_variables
