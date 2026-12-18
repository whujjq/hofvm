/-
Copyright (c) 2026 Jage. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import HOFVM.PFRTTri.ReferenceRealMomentFunctional
import HOFVM.PFRTTri.ReferenceRT2Conservation
import HOFVM.PFRTTri.ReferenceLebesgueTriangle

/-!
# Reference-cell `RT_2` interpolation from real face and interior moments

This file defines the local reference-cell `RT_2` interpolation operator on real
vector polynomials `VecPolyR` by prescribing all fifteen `RT_2` moment
functionals:

* nine face moments `faceMomentRT2R edge i` (`edge : Fin 3`, `i : Fin 3`);
* six interior moments `interiorMomentRT2R comp i` (`comp : Fin 2`, `i : Fin 3`).

The coefficients are obtained from the proven bijectivity of the real moment
map `realMomentMapRT2R_bijective` (equivalently, invertibility of
`dofMatrixRT2R`).  The main results are:

* `referenceInterpolantRT2R` maps arbitrary moment data `Fin 15 → ℝ` to a real
  coefficient vector in the `RT_2` span;
* `referenceInterpolantRT2R_moment`, `referenceInterpolantRT2R_face`, and
  `referenceInterpolantRT2R_interior` prove that the interpolant reproduces
  the prescribed moments;
* `referenceRT2InterpolantR` is the induced operator on `VecPolyR`; it
  reproduces the nine face moments and six interior moments of any input vector
  polynomial, and reproduces the field itself on the `RT_2` span
  (`referenceRT2InterpolantR_reproduce`);
* `reference_localFluxBalanceRT2R` lifts the local flux balance to real
  coefficients, and `referenceInterpolantRT2R_divergenceIntegral` records the
  resulting local commuting-divergence statement: the integral of the
  divergence of the interpolant is exactly the sum of the three constant face
  moments in the data, and `referenceInterpolantRT2R_divergenceIntegral_volume`
  states the same identity with the actual reference-triangle integral.

This is a reference-cell/local construction; piecewise assembly is not part of
this file.
-/

namespace HOFVM.PFRTTri

open MvPolynomial
open MeasureTheory
open scoped BigOperators

/-- Moment data for the reference `RT_2` interpolation: nine face moments
(rows `0..8`) and six interior moments (`9..14`). -/
abbrev RT2MomentDataR := Fin 15 → ℝ

/-- Index of the face moment `(edge, i)` in the row ordering of
`referenceMomentRowRT2R`. -/
noncomputable def faceMomentIndexRT2 (edge : Fin 3) (i : Fin 3) : Fin 15 :=
  ⟨edge.val * 3 + i.val, by omega⟩

/-- Index of the interior moment `(comp, i)` in the row ordering of
`referenceMomentRowRT2R`. -/
noncomputable def interiorMomentIndexRT2 (comp : Fin 2) (i : Fin 3) : Fin 15 :=
  ⟨9 + comp.val * 3 + i.val, by omega⟩

/-- Coefficients of the reference `RT_2` interpolant selected from arbitrary
moment data by surjectivity of the real moment map. -/
noncomputable def referenceInterpolationCoeffsRT2R (m : RT2MomentDataR) :
    Fin 15 → ℝ :=
  Classical.choose (realMomentMapRT2R_bijective.2 m)

/-- The selected coefficients realize the prescribed moment data. -/
theorem referenceInterpolationCoeffsRT2R_spec (m : RT2MomentDataR) :
    (fun i : Fin 15 => referenceMomentRowRT2R i
      (basisLinRT2R (referenceInterpolationCoeffsRT2R m))) = m :=
  Classical.choose_spec (realMomentMapRT2R_bijective.2 m)

/-- The coefficients are unique: any coefficient vector with the same moments
equals the selected one. -/
theorem referenceInterpolationCoeffsRT2R_unique (m : RT2MomentDataR)
    (c : Fin 15 → ℝ)
    (hc : (fun i : Fin 15 =>
      referenceMomentRowRT2R i (basisLinRT2R c)) = m) :
    c = referenceInterpolationCoeffsRT2R m := by
  apply realMomentMapRT2R_bijective.1
  change (fun i : Fin 15 =>
      referenceMomentRowRT2R i (basisLinRT2R c)) =
    (fun i : Fin 15 => referenceMomentRowRT2R i
      (basisLinRT2R (referenceInterpolationCoeffsRT2R m)))
  rw [hc]
  exact (referenceInterpolationCoeffsRT2R_spec m).symm

/-- Reference-cell `RT_2` interpolant as a real vector polynomial, built from
prescribed face and interior moment data. -/
noncomputable def referenceInterpolantRT2R (m : RT2MomentDataR) : VecPolyR :=
  basisLinRT2R (referenceInterpolationCoeffsRT2R m)

/-- The interpolant reproduces all fifteen prescribed row moments. -/
theorem referenceInterpolantRT2R_moment (m : RT2MomentDataR) (i : Fin 15) :
    referenceMomentRowRT2R i (referenceInterpolantRT2R m) = m i :=
  congrFun (referenceInterpolationCoeffsRT2R_spec m) i

/-- The interpolant reproduces the prescribed nine face moments. -/
theorem referenceInterpolantRT2R_face (m : RT2MomentDataR)
    (edge : Fin 3) (i : Fin 3) :
    faceMomentRT2R edge i (referenceInterpolantRT2R m) =
      m (faceMomentIndexRT2 edge i) := by
  have h := referenceInterpolantRT2R_moment m (faceMomentIndexRT2 edge i)
  fin_cases edge <;> fin_cases i <;>
    simpa [faceMomentIndexRT2, referenceMomentRowRT2R, fin3OfNat] using h

/-- The interpolant reproduces the prescribed six interior moments. -/
theorem referenceInterpolantRT2R_interior (m : RT2MomentDataR)
    (comp : Fin 2) (i : Fin 3) :
    interiorMomentRT2R comp i (referenceInterpolantRT2R m) =
      m (interiorMomentIndexRT2 comp i) := by
  have h := referenceInterpolantRT2R_moment m (interiorMomentIndexRT2 comp i)
  fin_cases comp <;> fin_cases i <;>
    simpa [interiorMomentIndexRT2, referenceMomentRowRT2R, fin3OfNat] using h

/-- Uniqueness of the interpolant inside the `RT_2` span: a field with
coefficients `c` having the same moments equals the interpolant. -/
theorem referenceInterpolantRT2R_unique (m : RT2MomentDataR)
    (c : Fin 15 → ℝ)
    (hc : (fun i : Fin 15 =>
      referenceMomentRowRT2R i (basisLinRT2R c)) = m) :
    basisLinRT2R c = referenceInterpolantRT2R m := by
  unfold referenceInterpolantRT2R
  rw [referenceInterpolationCoeffsRT2R_unique m c hc]

/-- The interpolant of the moments of an `RT_2` field is that field. -/
theorem referenceInterpolantRT2R_reproduce (c : Fin 15 → ℝ) :
    referenceInterpolantRT2R
        (fun i : Fin 15 =>
          referenceMomentRowRT2R i (basisLinRT2R c)) =
      basisLinRT2R c := by
  unfold referenceInterpolantRT2R
  congr 1
  apply realMomentMapRT2R_bijective.1
  exact referenceInterpolationCoeffsRT2R_spec
    (fun i : Fin 15 => referenceMomentRowRT2R i (basisLinRT2R c))

/-- The reference `RT_2` interpolation operator on real vector polynomial
fields: take all fifteen moments of the input field and return the unique
`RT_2` interpolant realizing them. -/
noncomputable def referenceRT2InterpolantR (q : VecPolyR) : VecPolyR :=
  referenceInterpolantRT2R (fun i : Fin 15 => referenceMomentRowRT2R i q)

/-- The field interpolant matches all fifteen row moments of the input field. -/
theorem referenceRT2InterpolantR_moment (q : VecPolyR) (i : Fin 15) :
    referenceMomentRowRT2R i (referenceRT2InterpolantR q) =
      referenceMomentRowRT2R i q :=
  referenceInterpolantRT2R_moment
    (fun i : Fin 15 => referenceMomentRowRT2R i q) i

/-- The field interpolant reproduces all nine face moments of the input. -/
theorem referenceRT2InterpolantR_face (q : VecPolyR)
    (edge : Fin 3) (i : Fin 3) :
    faceMomentRT2R edge i (referenceRT2InterpolantR q) =
      faceMomentRT2R edge i q := by
  have h := referenceRT2InterpolantR_moment q (faceMomentIndexRT2 edge i)
  fin_cases edge <;> fin_cases i <;>
    simpa [faceMomentIndexRT2, referenceMomentRowRT2R, fin3OfNat] using h

/-- The field interpolant reproduces all six interior moments of the input. -/
theorem referenceRT2InterpolantR_interior (q : VecPolyR)
    (comp : Fin 2) (i : Fin 3) :
    interiorMomentRT2R comp i (referenceRT2InterpolantR q) =
      interiorMomentRT2R comp i q := by
  have h := referenceRT2InterpolantR_moment q (interiorMomentIndexRT2 comp i)
  fin_cases comp <;> fin_cases i <;>
    simpa [interiorMomentIndexRT2, referenceMomentRowRT2R, fin3OfNat] using h

/-- The interpolation operator reproduces every field in the reference `RT_2`
span. -/
theorem referenceRT2InterpolantR_reproduce (c : Fin 15 → ℝ) :
    referenceRT2InterpolantR (basisLinRT2R c) = basisLinRT2R c := by
  unfold referenceRT2InterpolantR
  exact referenceInterpolantRT2R_reproduce c

/-! ## Local divergence / flux bridge -/

/-- Divergence of a real-coefficient reference vector polynomial. -/
noncomputable def referenceDivergenceRT2R (q : VecPolyR) : R2PolyR :=
  MvPolynomial.pderiv 0 q.1 + MvPolynomial.pderiv 1 q.2

/-- Symbolic reference-triangle integral of the divergence of a real vector
polynomial. -/
noncomputable def referenceDivergenceIntegralRT2R (q : VecPolyR) : ℝ :=
  triIntegralR (referenceDivergenceRT2R q)

/-- Sum of the three constant outward face-normal moments. -/
noncomputable def referenceTotalFaceFluxRT2R (q : VecPolyR) : ℝ :=
  faceMomentRT2R 0 0 q + faceMomentRT2R 1 0 q + faceMomentRT2R 2 0 q

lemma referenceTotalFaceFluxRT2R_add (q r : VecPolyR) :
    referenceTotalFaceFluxRT2R (q + r) =
      referenceTotalFaceFluxRT2R q + referenceTotalFaceFluxRT2R r := by
  simp [referenceTotalFaceFluxRT2R, faceMomentRT2R_add]
  ring

lemma referenceTotalFaceFluxRT2R_smul (a : ℝ) (q : VecPolyR) :
    referenceTotalFaceFluxRT2R (a • q) =
      a * referenceTotalFaceFluxRT2R q := by
  simp [referenceTotalFaceFluxRT2R, faceMomentRT2R_smul]
  ring

noncomputable def referenceTotalFaceFluxRT2RLinear : VecPolyR →ₗ[ℝ] ℝ where
  toFun := referenceTotalFaceFluxRT2R
  map_add' := referenceTotalFaceFluxRT2R_add
  map_smul' := referenceTotalFaceFluxRT2R_smul

lemma divVecRT2R_mapRatToRealVec (q : VecPoly) :
    referenceDivergenceRT2R (mapRatToRealVec q) =
      mapRatToReal (divRT2 q) := by
  simp [referenceDivergenceRT2R, divRT2, mapRatToRealVec, mapRatToReal,
    MvPolynomial.pderiv_map, map_add]

lemma referenceDivergenceIntegralRT2R_mapRatToRealVec (q : VecPoly) :
    referenceDivergenceIntegralRT2R (mapRatToRealVec q) =
      ((divergenceIntegralRT2 q : ℚ) : ℝ) := by
  unfold referenceDivergenceIntegralRT2R divergenceIntegralRT2
  rw [divVecRT2R_mapRatToRealVec]
  exact triIntegralR_mapRatToReal (divRT2 q)

lemma referenceTotalFaceFluxRT2R_mapRatToRealVec (q : VecPoly) :
    referenceTotalFaceFluxRT2R (mapRatToRealVec q) =
      ((totalFaceFluxRT2 q : ℚ) : ℝ) := by
  unfold referenceTotalFaceFluxRT2R totalFaceFluxRT2
  simp [faceMomentRT2R_mapRatToRealVec]

lemma referenceDivergenceRT2R_add (q r : VecPolyR) :
    referenceDivergenceRT2R (q + r) =
      referenceDivergenceRT2R q + referenceDivergenceRT2R r := by
  simp [referenceDivergenceRT2R, map_add, add_left_comm, add_comm]

lemma referenceDivergenceRT2R_smul (a : ℝ) (q : VecPolyR) :
    referenceDivergenceRT2R (a • q) = a • referenceDivergenceRT2R q := by
  simp [referenceDivergenceRT2R, smul_add]

lemma referenceDivergenceIntegralRT2R_add (q r : VecPolyR) :
    referenceDivergenceIntegralRT2R (q + r) =
      referenceDivergenceIntegralRT2R q + referenceDivergenceIntegralRT2R r := by
  unfold referenceDivergenceIntegralRT2R triIntegralR
  rw [referenceDivergenceRT2R_add, polyMomentR_add]

lemma referenceDivergenceIntegralRT2R_smul (a : ℝ) (q : VecPolyR) :
    referenceDivergenceIntegralRT2R (a • q) =
      a * referenceDivergenceIntegralRT2R q := by
  unfold referenceDivergenceIntegralRT2R triIntegralR
  rw [referenceDivergenceRT2R_smul, polyMomentR_smul]

noncomputable def referenceDivergenceIntegralRT2RLinear :
    VecPolyR →ₗ[ℝ] ℝ where
  toFun := referenceDivergenceIntegralRT2R
  map_add' := referenceDivergenceIntegralRT2R_add
  map_smul' := referenceDivergenceIntegralRT2R_smul

/-- Real local flux balance on each real extension of the rational `RT_2`
basis. -/
lemma basisRT2R_localFluxBalance (j : Fin 15) :
    referenceTotalFaceFluxRT2R (basisRT2R j) =
      referenceDivergenceIntegralRT2R (basisRT2R j) := by
  change referenceTotalFaceFluxRT2R (mapRatToRealVec (basisRT2 j)) =
    referenceDivergenceIntegralRT2R (mapRatToRealVec (basisRT2 j))
  rw [referenceTotalFaceFluxRT2R_mapRatToRealVec,
    referenceDivergenceIntegralRT2R_mapRatToRealVec]
  have h := congrArg (fun x : ℚ => (x : ℝ)) (basis_local_flux_balanceRT2 j)
  simpa using h

/-- Local flux balance for every real coefficient vector in the reference
`RT_2` span. -/
theorem reference_localFluxBalanceRT2R (c : Fin 15 → ℝ) :
    referenceTotalFaceFluxRT2R (basisLinRT2R c) =
      referenceDivergenceIntegralRT2R (basisLinRT2R c) := by
  have h1 : referenceTotalFaceFluxRT2R (basisLinRT2R c) =
      ∑ j : Fin 15, c j * referenceTotalFaceFluxRT2R (basisRT2R j) := by
    change referenceTotalFaceFluxRT2RLinear (basisLinRT2R c) = _
    simp [basisLinRT2R, referenceTotalFaceFluxRT2RLinear, map_sum, map_smul,
      smul_eq_mul]
  have h2 : referenceDivergenceIntegralRT2R (basisLinRT2R c) =
      ∑ j : Fin 15, c j * referenceDivergenceIntegralRT2R (basisRT2R j) := by
    change referenceDivergenceIntegralRT2RLinear (basisLinRT2R c) = _
    simp [basisLinRT2R, referenceDivergenceIntegralRT2RLinear, map_sum,
      map_smul, smul_eq_mul]
  rw [h1, h2]
  apply Finset.sum_congr rfl
  intro j _
  rw [basisRT2R_localFluxBalance j]

/-- Local commuting-divergence statement for the chosen moment prescription:
the integral of the divergence of the interpolant is exactly the sum of the
three constant face moments in the prescribed data. -/
theorem referenceInterpolantRT2R_divergenceIntegral (m : RT2MomentDataR) :
    referenceDivergenceIntegralRT2R (referenceInterpolantRT2R m) =
      m 0 + m 3 + m 6 := by
  have hbal := reference_localFluxBalanceRT2R
    (referenceInterpolationCoeffsRT2R m)
  change referenceTotalFaceFluxRT2R (referenceInterpolantRT2R m) =
    referenceDivergenceIntegralRT2R (referenceInterpolantRT2R m) at hbal
  rw [← hbal]
  unfold referenceTotalFaceFluxRT2R
  rw [referenceInterpolantRT2R_face m 0 0,
    referenceInterpolantRT2R_face m 1 0,
    referenceInterpolantRT2R_face m 2 0]
  norm_num [faceMomentIndexRT2]

/-- The same local commuting-divergence statement with the actual reference
triangle Lebesgue integral. -/
theorem referenceInterpolantRT2R_divergenceIntegral_volume
    (m : RT2MomentDataR) :
    (∫ z in referenceTriangleSet,
      MvPolynomial.eval (fun j : Fin 2 => if j = 0 then z.1 else z.2)
        (referenceDivergenceRT2R (referenceInterpolantRT2R m)) ∂volume) =
      m 0 + m 3 + m 6 := by
  rw [eval_integral_referenceTriangleSet_volume]
  exact referenceInterpolantRT2R_divergenceIntegral m

/-- On reproduced `RT_2` fields the divergence is reproduced as well. -/
theorem referenceRT2InterpolantR_reproduce_divergence (c : Fin 15 → ℝ) :
    referenceDivergenceRT2R (referenceRT2InterpolantR (basisLinRT2R c)) =
      referenceDivergenceRT2R (basisLinRT2R c) := by
  rw [referenceRT2InterpolantR_reproduce c]

end HOFVM.PFRTTri

-- 红灯断言：应仅标准三公理（propext, Classical.choice, Quot.sound），无 sorryAx
#print axioms HOFVM.PFRTTri.referenceInterpolationCoeffsRT2R_spec
#print axioms HOFVM.PFRTTri.referenceInterpolationCoeffsRT2R_unique
#print axioms HOFVM.PFRTTri.referenceInterpolantRT2R_moment
#print axioms HOFVM.PFRTTri.referenceInterpolantRT2R_face
#print axioms HOFVM.PFRTTri.referenceInterpolantRT2R_interior
#print axioms HOFVM.PFRTTri.referenceInterpolantRT2R_reproduce
#print axioms HOFVM.PFRTTri.referenceRT2InterpolantR_face
#print axioms HOFVM.PFRTTri.referenceRT2InterpolantR_interior
#print axioms HOFVM.PFRTTri.referenceRT2InterpolantR_reproduce
#print axioms HOFVM.PFRTTri.reference_localFluxBalanceRT2R
#print axioms HOFVM.PFRTTri.referenceInterpolantRT2R_divergenceIntegral
#print axioms HOFVM.PFRTTri.referenceInterpolantRT2R_divergenceIntegral_volume
#print axioms HOFVM.PFRTTri.referenceRT2InterpolantR_reproduce_divergence
