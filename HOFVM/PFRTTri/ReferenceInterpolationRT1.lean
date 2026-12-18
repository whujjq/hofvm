/-
Copyright (c) 2026 Jage. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import HOFVM.PFRTTri.ReferenceRealMomentFunctional
import HOFVM.PFRTTri.ReferenceConservation
import HOFVM.PFRTTri.ReferenceLebesgueTriangle

/-!
# Reference-cell `RT_1` interpolation from real face and interior moments

This file defines the local reference-cell `RT_1` interpolation operator on real
vector polynomials `VecPolyR` by prescribing all eight `RT_1` moment functionals:

* six face moments `faceMomentRT1R edge i` (`edge : Fin 3`, `i : Fin 2`);
* two interior moments `interiorMomentRT1R comp` (`comp : Fin 2`).

The coefficients are obtained from the proven bijectivity of the real moment
map `realMomentMapRT1R_bijective` (equivalently, invertibility of
`dofMatrixRT1R`).  The main results are:

* `referenceInterpolantRT1R` maps arbitrary moment data `Fin 8 → ℝ` to a real
  coefficient vector in the `RT_1` span;
* `referenceInterpolantRT1R_moment`, `referenceInterpolantRT1R_face`, and
  `referenceInterpolantRT1R_interior` prove that the interpolant reproduces
  the prescribed moments;
* `referenceRT1InterpolantR` is the induced operator on `VecPolyR`; it
  reproduces the six face moments and two interior moments of any input vector
  polynomial, and reproduces the field itself on the `RT_1` span
  (`referenceRT1InterpolantR_reproduce`);
* `reference_localFluxBalanceRT1R` lifts the local flux balance to real
  coefficients, and `referenceInterpolantRT1R_divergenceIntegral` records the
  resulting local commuting-divergence statement: the integral of the
  divergence of the interpolant is exactly the sum of the three constant face
  moments in the data, and `referenceInterpolantRT1R_divergenceIntegral_volume`
  states the same identity with the actual reference-triangle integral.

The full `P_1`-projection commuting diagram (identifying the two face moments per
edge with the `P_1` trace test space and the two interior moments with the
gradients of `P_1` basis functions) is left as the next analytic step; this file
proves its constant (`P_0`) divergence component exactly.
-/

namespace HOFVM.PFRTTri

open MvPolynomial
open MeasureTheory
open scoped BigOperators

/-- Moment data for the reference `RT_1` interpolation: six face moments
(row indices `0..5`) and two interior moments (`6, 7`). -/
abbrev RT1MomentDataR := Fin 8 → ℝ

/-- Index of the face moment `(edge, i)` in the row ordering of
`referenceMomentRowRT1R`. -/
noncomputable def faceMomentIndex (edge : Fin 3) (i : Fin 2) : Fin 8 :=
  if edge = 0 then (if i = 0 then 0 else 1)
  else if edge = 1 then (if i = 0 then 2 else 3)
  else (if i = 0 then 4 else 5)

/-- Index of the interior moment `comp` in the row ordering of
`referenceMomentRowRT1R`. -/
noncomputable def interiorMomentIndex (comp : Fin 2) : Fin 8 :=
  if comp = 0 then 6 else 7

/-- Coefficients of the reference `RT_1` interpolant selected from arbitrary
moment data by surjectivity of the real moment map. -/
noncomputable def referenceInterpolationCoeffsRT1R (m : RT1MomentDataR) :
    Fin 8 → ℝ :=
  Classical.choose (realMomentMapRT1R_bijective.2 m)

/-- The selected coefficients realize the prescribed moment data. -/
theorem referenceInterpolationCoeffsRT1R_spec (m : RT1MomentDataR) :
    (fun i : Fin 8 => referenceMomentRowRT1R i
      (basisLinRT1R (referenceInterpolationCoeffsRT1R m))) = m :=
  Classical.choose_spec (realMomentMapRT1R_bijective.2 m)

/-- The coefficients are unique: any coefficient vector with the same moments
equals the selected one. -/
theorem referenceInterpolationCoeffsRT1R_unique (m : RT1MomentDataR)
    (c : Fin 8 → ℝ)
    (hc : (fun i : Fin 8 =>
      referenceMomentRowRT1R i (basisLinRT1R c)) = m) :
    c = referenceInterpolationCoeffsRT1R m := by
  apply realMomentMapRT1R_bijective.1
  change (fun i : Fin 8 =>
      referenceMomentRowRT1R i (basisLinRT1R c)) =
    (fun i : Fin 8 => referenceMomentRowRT1R i
      (basisLinRT1R (referenceInterpolationCoeffsRT1R m)))
  rw [hc]
  exact (referenceInterpolationCoeffsRT1R_spec m).symm

/-- Reference-cell `RT_1` interpolant as a real vector polynomial, built from
prescribed face and interior moment data. -/
noncomputable def referenceInterpolantRT1R (m : RT1MomentDataR) : VecPolyR :=
  basisLinRT1R (referenceInterpolationCoeffsRT1R m)

/-- The interpolant reproduces all eight prescribed row moments. -/
theorem referenceInterpolantRT1R_moment (m : RT1MomentDataR) (i : Fin 8) :
    referenceMomentRowRT1R i (referenceInterpolantRT1R m) = m i :=
  congrFun (referenceInterpolationCoeffsRT1R_spec m) i

/-- The interpolant reproduces the prescribed six face moments. -/
theorem referenceInterpolantRT1R_face (m : RT1MomentDataR)
    (edge : Fin 3) (i : Fin 2) :
    faceMomentRT1R edge i (referenceInterpolantRT1R m) =
      m (faceMomentIndex edge i) := by
  have h := referenceInterpolantRT1R_moment m (faceMomentIndex edge i)
  fin_cases edge <;> fin_cases i <;>
    simpa [faceMomentIndex, referenceMomentRowRT1R] using h

/-- The interpolant reproduces the prescribed two interior moments. -/
theorem referenceInterpolantRT1R_interior (m : RT1MomentDataR)
    (comp : Fin 2) :
    interiorMomentRT1R comp (referenceInterpolantRT1R m) =
      m (interiorMomentIndex comp) := by
  have h := referenceInterpolantRT1R_moment m (interiorMomentIndex comp)
  fin_cases comp <;>
    simpa [interiorMomentIndex, referenceMomentRowRT1R] using h

/-- Uniqueness of the interpolant inside the `RT_1` span: a field with
coefficients `c` having the same moments equals the interpolant. -/
theorem referenceInterpolantRT1R_unique (m : RT1MomentDataR)
    (c : Fin 8 → ℝ)
    (hc : (fun i : Fin 8 =>
      referenceMomentRowRT1R i (basisLinRT1R c)) = m) :
    basisLinRT1R c = referenceInterpolantRT1R m := by
  unfold referenceInterpolantRT1R
  rw [referenceInterpolationCoeffsRT1R_unique m c hc]

/-- The interpolant of the moments of an `RT_1` field is that field. -/
theorem referenceInterpolantRT1R_reproduce (c : Fin 8 → ℝ) :
    referenceInterpolantRT1R
        (fun i : Fin 8 =>
          referenceMomentRowRT1R i (basisLinRT1R c)) =
      basisLinRT1R c := by
  unfold referenceInterpolantRT1R
  congr 1
  apply realMomentMapRT1R_bijective.1
  exact referenceInterpolationCoeffsRT1R_spec
    (fun i : Fin 8 => referenceMomentRowRT1R i (basisLinRT1R c))

/-- The reference `RT_1` interpolation operator on real vector polynomial
fields: take all eight moments of the input field and return the unique
`RT_1` interpolant realizing them. -/
noncomputable def referenceRT1InterpolantR (q : VecPolyR) : VecPolyR :=
  referenceInterpolantRT1R (fun i : Fin 8 => referenceMomentRowRT1R i q)

/-- The field interpolant matches all eight row moments of the input field. -/
theorem referenceRT1InterpolantR_moment (q : VecPolyR) (i : Fin 8) :
    referenceMomentRowRT1R i (referenceRT1InterpolantR q) =
      referenceMomentRowRT1R i q :=
  referenceInterpolantRT1R_moment
    (fun i : Fin 8 => referenceMomentRowRT1R i q) i

/-- The field interpolant reproduces all six face moments of the input. -/
theorem referenceRT1InterpolantR_face (q : VecPolyR)
    (edge : Fin 3) (i : Fin 2) :
    faceMomentRT1R edge i (referenceRT1InterpolantR q) =
      faceMomentRT1R edge i q := by
  have h := referenceRT1InterpolantR_moment q (faceMomentIndex edge i)
  fin_cases edge <;> fin_cases i <;>
    simpa [faceMomentIndex, referenceMomentRowRT1R] using h

/-- The field interpolant reproduces both interior moments of the input. -/
theorem referenceRT1InterpolantR_interior (q : VecPolyR)
    (comp : Fin 2) :
    interiorMomentRT1R comp (referenceRT1InterpolantR q) =
      interiorMomentRT1R comp q := by
  have h := referenceRT1InterpolantR_moment q (interiorMomentIndex comp)
  fin_cases comp <;>
    simpa [interiorMomentIndex, referenceMomentRowRT1R] using h

/-- The interpolation operator reproduces every field in the reference `RT_1`
span. -/
theorem referenceRT1InterpolantR_reproduce (c : Fin 8 → ℝ) :
    referenceRT1InterpolantR (basisLinRT1R c) = basisLinRT1R c := by
  unfold referenceRT1InterpolantR
  exact referenceInterpolantRT1R_reproduce c

/-! ## Local divergence / flux bridge -/

/-- Divergence of a real-coefficient reference vector polynomial. -/
noncomputable def referenceDivergenceRT1R (q : VecPolyR) : R2PolyR :=
  MvPolynomial.pderiv 0 q.1 + MvPolynomial.pderiv 1 q.2

/-- Symbolic reference-triangle integral of the divergence of a real vector
polynomial. -/
noncomputable def referenceDivergenceIntegralRT1R (q : VecPolyR) : ℝ :=
  triIntegralR (referenceDivergenceRT1R q)

/-- Sum of the three constant outward face-normal moments. -/
noncomputable def referenceTotalFaceFluxRT1R (q : VecPolyR) : ℝ :=
  faceMomentRT1R 0 0 q + faceMomentRT1R 1 0 q + faceMomentRT1R 2 0 q

lemma referenceTotalFaceFluxRT1R_add (q r : VecPolyR) :
    referenceTotalFaceFluxRT1R (q + r) =
      referenceTotalFaceFluxRT1R q + referenceTotalFaceFluxRT1R r := by
  simp [referenceTotalFaceFluxRT1R, faceMomentRT1R_add]
  ring

lemma referenceTotalFaceFluxRT1R_smul (a : ℝ) (q : VecPolyR) :
    referenceTotalFaceFluxRT1R (a • q) =
      a * referenceTotalFaceFluxRT1R q := by
  simp [referenceTotalFaceFluxRT1R, faceMomentRT1R_smul]
  ring

noncomputable def referenceTotalFaceFluxRT1RLinear : VecPolyR →ₗ[ℝ] ℝ where
  toFun := referenceTotalFaceFluxRT1R
  map_add' := referenceTotalFaceFluxRT1R_add
  map_smul' := referenceTotalFaceFluxRT1R_smul

lemma divVecR_mapRatToRealVec (q : VecPoly) :
    referenceDivergenceRT1R (mapRatToRealVec q) =
      mapRatToReal (divRT1 q) := by
  simp [referenceDivergenceRT1R, divRT1, mapRatToRealVec, mapRatToReal,
    MvPolynomial.pderiv_map, map_add]

lemma referenceDivergenceIntegralRT1R_mapRatToRealVec (q : VecPoly) :
    referenceDivergenceIntegralRT1R (mapRatToRealVec q) =
      ((divergenceIntegral q : ℚ) : ℝ) := by
  unfold referenceDivergenceIntegralRT1R divergenceIntegral
  rw [divVecR_mapRatToRealVec]
  exact triIntegralR_mapRatToReal (divRT1 q)

lemma referenceTotalFaceFluxRT1R_mapRatToRealVec (q : VecPoly) :
    referenceTotalFaceFluxRT1R (mapRatToRealVec q) =
      ((totalFaceFlux q : ℚ) : ℝ) := by
  unfold referenceTotalFaceFluxRT1R totalFaceFlux
  simp [faceMomentRT1R_mapRatToRealVec]

lemma referenceDivergenceRT1R_add (q r : VecPolyR) :
    referenceDivergenceRT1R (q + r) =
      referenceDivergenceRT1R q + referenceDivergenceRT1R r := by
  simp [referenceDivergenceRT1R, map_add, add_left_comm, add_comm]

lemma referenceDivergenceRT1R_smul (a : ℝ) (q : VecPolyR) :
    referenceDivergenceRT1R (a • q) = a • referenceDivergenceRT1R q := by
  simp [referenceDivergenceRT1R, smul_add]

lemma referenceDivergenceIntegralRT1R_add (q r : VecPolyR) :
    referenceDivergenceIntegralRT1R (q + r) =
      referenceDivergenceIntegralRT1R q + referenceDivergenceIntegralRT1R r := by
  unfold referenceDivergenceIntegralRT1R triIntegralR
  rw [referenceDivergenceRT1R_add, polyMomentR_add]

lemma referenceDivergenceIntegralRT1R_smul (a : ℝ) (q : VecPolyR) :
    referenceDivergenceIntegralRT1R (a • q) =
      a * referenceDivergenceIntegralRT1R q := by
  unfold referenceDivergenceIntegralRT1R triIntegralR
  rw [referenceDivergenceRT1R_smul, polyMomentR_smul]

noncomputable def referenceDivergenceIntegralRT1RLinear :
    VecPolyR →ₗ[ℝ] ℝ where
  toFun := referenceDivergenceIntegralRT1R
  map_add' := referenceDivergenceIntegralRT1R_add
  map_smul' := referenceDivergenceIntegralRT1R_smul

/-- Real local flux balance on each real extension of the rational `RT_1`
basis. -/
lemma basisRT1R_localFluxBalance (j : Fin 8) :
    referenceTotalFaceFluxRT1R (basisRT1R j) =
      referenceDivergenceIntegralRT1R (basisRT1R j) := by
  change referenceTotalFaceFluxRT1R (mapRatToRealVec (basisRT1 j)) =
    referenceDivergenceIntegralRT1R (mapRatToRealVec (basisRT1 j))
  rw [referenceTotalFaceFluxRT1R_mapRatToRealVec,
    referenceDivergenceIntegralRT1R_mapRatToRealVec]
  have h := congrArg (fun x : ℚ => (x : ℝ)) (basis_local_flux_balance j)
  simpa using h

/-- Local flux balance for every real coefficient vector in the reference
`RT_1` span. -/
theorem reference_localFluxBalanceRT1R (c : Fin 8 → ℝ) :
    referenceTotalFaceFluxRT1R (basisLinRT1R c) =
      referenceDivergenceIntegralRT1R (basisLinRT1R c) := by
  have h1 : referenceTotalFaceFluxRT1R (basisLinRT1R c) =
      ∑ j : Fin 8, c j * referenceTotalFaceFluxRT1R (basisRT1R j) := by
    change referenceTotalFaceFluxRT1RLinear (basisLinRT1R c) = _
    simp [basisLinRT1R, referenceTotalFaceFluxRT1RLinear, map_sum, map_smul,
      smul_eq_mul]
  have h2 : referenceDivergenceIntegralRT1R (basisLinRT1R c) =
      ∑ j : Fin 8, c j * referenceDivergenceIntegralRT1R (basisRT1R j) := by
    change referenceDivergenceIntegralRT1RLinear (basisLinRT1R c) = _
    simp [basisLinRT1R, referenceDivergenceIntegralRT1RLinear, map_sum,
      map_smul, smul_eq_mul]
  rw [h1, h2]
  apply Finset.sum_congr rfl
  intro j _
  rw [basisRT1R_localFluxBalance j]

/-- Local commuting-divergence statement for the chosen moment prescription:
the integral of the divergence of the interpolant is exactly the sum of the
three constant face moments in the prescribed data. -/
theorem referenceInterpolantRT1R_divergenceIntegral (m : RT1MomentDataR) :
    referenceDivergenceIntegralRT1R (referenceInterpolantRT1R m) =
      m 0 + m 2 + m 4 := by
  have hbal := reference_localFluxBalanceRT1R
    (referenceInterpolationCoeffsRT1R m)
  change referenceTotalFaceFluxRT1R (referenceInterpolantRT1R m) =
    referenceDivergenceIntegralRT1R (referenceInterpolantRT1R m) at hbal
  rw [← hbal]
  unfold referenceTotalFaceFluxRT1R
  rw [referenceInterpolantRT1R_face m 0 0,
    referenceInterpolantRT1R_face m 1 0,
    referenceInterpolantRT1R_face m 2 0]
  norm_num [faceMomentIndex]

/-- The same local commuting-divergence statement with the actual reference
triangle Lebesgue integral. -/
theorem referenceInterpolantRT1R_divergenceIntegral_volume
    (m : RT1MomentDataR) :
    (∫ z in referenceTriangleSet,
      MvPolynomial.eval (fun j : Fin 2 => if j = 0 then z.1 else z.2)
        (referenceDivergenceRT1R (referenceInterpolantRT1R m)) ∂volume) =
      m 0 + m 2 + m 4 := by
  rw [eval_integral_referenceTriangleSet_volume]
  exact referenceInterpolantRT1R_divergenceIntegral m

/-- On reproduced `RT_1` fields the divergence is reproduced as well. -/
theorem referenceRT1InterpolantR_reproduce_divergence (c : Fin 8 → ℝ) :
    referenceDivergenceRT1R (referenceRT1InterpolantR (basisLinRT1R c)) =
      referenceDivergenceRT1R (basisLinRT1R c) := by
  rw [referenceRT1InterpolantR_reproduce c]

end HOFVM.PFRTTri

-- 红灯断言：应仅标准三公理（propext, Classical.choice, Quot.sound），无 sorryAx
#print axioms HOFVM.PFRTTri.referenceInterpolationCoeffsRT1R_spec
#print axioms HOFVM.PFRTTri.referenceInterpolationCoeffsRT1R_unique
#print axioms HOFVM.PFRTTri.referenceInterpolantRT1R_moment
#print axioms HOFVM.PFRTTri.referenceInterpolantRT1R_face
#print axioms HOFVM.PFRTTri.referenceInterpolantRT1R_interior
#print axioms HOFVM.PFRTTri.referenceInterpolantRT1R_reproduce
#print axioms HOFVM.PFRTTri.referenceRT1InterpolantR_face
#print axioms HOFVM.PFRTTri.referenceRT1InterpolantR_interior
#print axioms HOFVM.PFRTTri.referenceRT1InterpolantR_reproduce
#print axioms HOFVM.PFRTTri.reference_localFluxBalanceRT1R
#print axioms HOFVM.PFRTTri.referenceInterpolantRT1R_divergenceIntegral
#print axioms HOFVM.PFRTTri.referenceInterpolantRT1R_divergenceIntegral_volume
#print axioms HOFVM.PFRTTri.referenceRT1InterpolantR_reproduce_divergence
