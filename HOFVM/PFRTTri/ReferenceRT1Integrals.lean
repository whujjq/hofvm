/-
Copyright (c) 2026 Jage. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Tactic
import HOFVM.PFRTTri.ReferenceRT1
import HOFVM.PFRTTri.ReferenceRT1DOF
import HOFVM.PFRTTri.ReferenceRT1Mass

/-!
# Symbolic reference integrals for `RT_1` (P1b, first functional layer)

On the reference triangle this file defines the exact monomial integral
functional

`monomialIntegral s = a! b! / (a+b+2)!`

and extends it linearly to `MvPolynomial (Fin 2) ℚ` as `triIntegral`, using the
finite support of a polynomial.  The first proved fact is the monomial formula
`triIntegral (monomial s c) = c * monomialIntegral s`.

The face/edge integrals and the eventual identification with the explicit
`dofMatrix`/`massMatrixRT1` entries are the next P1b layers.
-/

namespace HOFVM.PFRTTri

open MvPolynomial
open scoped BigOperators

/-- Exact integral of `ξ₀^a ξ₁^b` over the reference triangle. -/
noncomputable def monomialIntegral (s : Fin 2 →₀ ℕ) : ℚ :=
  ((Nat.factorial (s 0) * Nat.factorial (s 1) : ℕ) : ℚ) /
    (Nat.factorial (s 0 + s 1 + 2) : ℚ)

/-- General moment functional on a polynomial, defined from a weight on monomials. -/
noncomputable def polyMoment (w : (Fin 2 →₀ ℕ) → ℚ) (p : R2Poly) : ℚ :=
  p.coeff.sum (fun s a => a * w s)

/-- Linear extension of the reference-triangle monomial integral to polynomials. -/
noncomputable def triIntegral (p : R2Poly) : ℚ :=
  polyMoment monomialIntegral p

/-- Monomial formula for an arbitrary reference moment functional. -/
theorem polyMoment_monomial (w : (Fin 2 →₀ ℕ) → ℚ) (s : Fin 2 →₀ ℕ) (c : ℚ) :
    polyMoment w (monomial s c) = c * w s := by
  simp [polyMoment]

theorem polyMoment_one (w : (Fin 2 →₀ ℕ) → ℚ) :
    polyMoment w (1 : R2Poly) = w 0 := by
  have h1 : (monomial (0 : Fin 2 →₀ ℕ) (1 : ℚ) : R2Poly) = 1 := by
    rw [MvPolynomial.monomial_zero', MvPolynomial.C_1]
  rw [← h1, polyMoment_monomial]
  simp

theorem polyMoment_zero (w : (Fin 2 →₀ ℕ) → ℚ) :
    polyMoment w (0 : R2Poly) = 0 := by
  simp [polyMoment]

/-- Exact monomial formula for the symbolic reference integral. -/
theorem triIntegral_monomial (s : Fin 2 →₀ ℕ) (c : ℚ) :
    triIntegral (monomial s c) = c * monomialIntegral s := by
  exact polyMoment_monomial monomialIntegral s c

theorem triIntegral_one : triIntegral (1 : R2Poly) = 1 / 2 := by
  change polyMoment monomialIntegral (1 : R2Poly) = 1 / 2
  rw [polyMoment_one]
  norm_num [monomialIntegral]

theorem triIntegral_X (i : Fin 2) : triIntegral (X i) = 1 / 6 := by
  have hx : (X i : R2Poly) = monomial (Finsupp.single i 1) 1 := by
    simp [MvPolynomial.X]
  rw [hx, triIntegral_monomial]
  fin_cases i <;> norm_num [monomialIntegral]

theorem polyMoment_add (w : (Fin 2 →₀ ℕ) → ℚ) (p q : R2Poly) :
    polyMoment w (p + q) = polyMoment w p + polyMoment w q := by
  simp [polyMoment, Finsupp.sum_add_index, add_mul]

theorem polyMoment_smul (w : (Fin 2 →₀ ℕ) → ℚ) (a : ℚ) (p : R2Poly) :
    polyMoment w (a • p) = a * polyMoment w p := by
  by_cases ha : a = 0
  · simp [polyMoment, ha]
  · simp [polyMoment, MvPolynomial.coeff_smul, Finsupp.sum,
      Finset.mul_sum, mul_assoc, Finsupp.support_smul_eq ha]

theorem triIntegral_add (p q : R2Poly) :
    triIntegral (p + q) = triIntegral p + triIntegral q := by
  simp [triIntegral, polyMoment_add]

theorem triIntegral_smul (a : ℚ) (p : R2Poly) :
    triIntegral (a • p) = a * triIntegral p := by
  simp [triIntegral, polyMoment_smul]

theorem triIntegral_zero : triIntegral (0 : R2Poly) = 0 := by
  simp [triIntegral, polyMoment]

/-- Reference bottom-edge normal moment weight (normal `(0,-1)`). -/
noncomputable def edgeBottomWeight (i : Fin 2) (s : Fin 2 →₀ ℕ) : ℚ :=
  if s 1 = 0 then
    if i = 0 then
      1 / ((s 0 : ℚ) + 1)
    else
      (s 0 : ℚ) / (((s 0 : ℚ) + 1) * ((s 0 : ℚ) + 2))
  else 0

/-- Reference diagonal-edge weight for `q_x + q_y` (normal `(1,1)/√2`,
length `√2`). -/
noncomputable def edgeDiagWeight (i : Fin 2) (s : Fin 2 →₀ ℕ) : ℚ :=
  if i = 0 then
    ((Nat.factorial (s 0) * Nat.factorial (s 1) : ℕ) : ℚ) /
      (Nat.factorial (s 0 + s 1 + 1) : ℚ)
  else
    (((Nat.factorial (s 0) * Nat.factorial (s 1) : ℕ) : ℚ) *
        ((s 1 : ℚ) - (s 0 : ℚ))) /
      (Nat.factorial (s 0 + s 1 + 2) : ℚ)

/-- Reference left-edge normal moment weight (normal `(-1,0)`). -/
noncomputable def edgeLeftWeight (i : Fin 2) (s : Fin 2 →₀ ℕ) : ℚ :=
  if s 0 = 0 then
    if i = 0 then
      1 / ((s 1 : ℚ) + 1)
    else
      -((s 1 : ℚ) / (((s 1 : ℚ) + 1) * ((s 1 : ℚ) + 2)))
  else 0

/-- Standard reference face normal-moment functional. -/
noncomputable def faceMoment (edge : Fin 3) (i : Fin 2) (q : VecPoly) : ℚ :=
  if edge = 0 then
    -polyMoment (edgeBottomWeight i) q.2
  else if edge = 1 then
    polyMoment (edgeDiagWeight i) (q.1 + q.2)
  else
    -polyMoment (edgeLeftWeight i) q.1

/-- Reference cell flux moment (`∫_T q_x` or `∫_T q_y`). -/
noncomputable def interiorMoment (comp : Fin 2) (q : VecPoly) : ℚ :=
  if comp = 0 then polyMoment monomialIntegral q.1
  else polyMoment monomialIntegral q.2

/-- Row-wise standard reference moment functionals for `RT_1`. -/
noncomputable def referenceMomentRow (i : Fin 8) (q : VecPoly) : ℚ :=
  if i = 0 then faceMoment 0 0 q
  else if i = 1 then faceMoment 0 1 q
  else if i = 2 then faceMoment 1 0 q
  else if i = 3 then faceMoment 1 1 q
  else if i = 4 then faceMoment 2 0 q
  else if i = 5 then faceMoment 2 1 q
  else if i = 6 then interiorMoment 0 q
  else interiorMoment 1 q

lemma referenceMomentRow_add (i : Fin 8) (q r : VecPoly) :
    referenceMomentRow i (q + r) =
      referenceMomentRow i q + referenceMomentRow i r := by
  fin_cases i <;>
    simp [referenceMomentRow, faceMoment, interiorMoment, polyMoment_add] <;>
    ring

lemma referenceMomentRow_smul (i : Fin 8) (a : ℚ) (q : VecPoly) :
    referenceMomentRow i (a • q) = a * referenceMomentRow i q := by
  fin_cases i <;>
    simp [referenceMomentRow, faceMoment, interiorMoment,
      polyMoment_add, polyMoment_smul] <;>
    ring

/-- Symbolic reference DOF matrix (rows = standard moments, columns = `basisRT1`). -/
noncomputable def dofMatrixMoments : Matrix (Fin 8) (Fin 8) ℚ :=
  fun i j => referenceMomentRow i (basisRT1 j)

/-- The row functional as a linear map on reference vector polynomials. -/
noncomputable def referenceMomentRowLinear (i : Fin 8) :
    VecPoly →ₗ[ℚ] ℚ where
  toFun := referenceMomentRow i
  map_add' := referenceMomentRow_add i
  map_smul' := referenceMomentRow_smul i

theorem referenceMomentRow_basisLin_sum (i : Fin 8) (c : Fin 8 → ℚ) :
    referenceMomentRow i (basisLin c) =
      ∑ j : Fin 8, c j * referenceMomentRow i (basisRT1 j) := by
  let f := referenceMomentRowLinear i
  change f (basisLin c) = _
  simp [basisLin, map_sum, map_smul, f, referenceMomentRowLinear, smul_eq_mul]

/-- The actual symbolic reference moments of a coefficient vector equal
`dofMatrixMoments.mulVec c`. -/
theorem referenceMomentRow_basisLin (i : Fin 8) (c : Fin 8 → ℚ) :
    referenceMomentRow i (basisLin c) =
      (dofMatrixMoments.mulVec c) i := by
  rw [referenceMomentRow_basisLin_sum]
  simp [Matrix.mulVec_apply_eq_sum, dofMatrixMoments, mul_comm]

/-- Symbolic reference mass matrix (rows/columns = `basisRT1`). -/
noncomputable def massMatrixMoments : Matrix (Fin 8) (Fin 8) ℝ :=
  fun i j =>
    ((polyMoment monomialIntegral
      ((basisRT1 i).1 * (basisRT1 j).1 + (basisRT1 i).2 * (basisRT1 j).2) : ℚ) : ℝ)

/-! ## Explicit monomial forms of the scaled `RT_1` basis -/

lemma basisRT1_fst_0 : (basisRT1 0).1 = 1 := by simp [basisRT1]
lemma basisRT1_snd_0 : (basisRT1 0).2 = 0 := by simp [basisRT1]
lemma basisRT1_fst_1 : (basisRT1 1).1 =
    monomial (Finsupp.single 0 1) 1 := by
  simp [basisRT1, MvPolynomial.X]
lemma basisRT1_snd_1 : (basisRT1 1).2 = 0 := by simp [basisRT1]
lemma basisRT1_fst_2 : (basisRT1 2).1 =
    monomial (Finsupp.single 1 1) 1 := by
  simp [basisRT1, MvPolynomial.X]
lemma basisRT1_snd_2 : (basisRT1 2).2 = 0 := by simp [basisRT1]
lemma basisRT1_fst_3 : (basisRT1 3).1 = 0 := by simp [basisRT1]
lemma basisRT1_snd_3 : (basisRT1 3).2 = 1 := by simp [basisRT1]
lemma basisRT1_fst_4 : (basisRT1 4).1 = 0 := by simp [basisRT1]
lemma basisRT1_snd_4 : (basisRT1 4).2 =
    monomial (Finsupp.single 0 1) 1 := by
  simp [basisRT1, MvPolynomial.X]
lemma basisRT1_fst_5 : (basisRT1 5).1 = 0 := by simp [basisRT1]
lemma basisRT1_snd_5 : (basisRT1 5).2 =
    monomial (Finsupp.single 1 1) 1 := by
  simp [basisRT1, MvPolynomial.X]
lemma basisRT1_fst_6 : (basisRT1 6).1 =
    monomial (Finsupp.single 0 1 + Finsupp.single 1 1) (1 / 3) := by
  have hx : (X 0 * X 1 : R2Poly) =
      monomial (Finsupp.single 0 1 + Finsupp.single 1 1) 1 := by
    rw [MvPolynomial.X, MvPolynomial.X, MvPolynomial.monomial_mul_monomial]
    simp
  simp [basisRT1, hx, MvPolynomial.C_mul_monomial]
lemma basisRT1_snd_6 : (basisRT1 6).2 =
    monomial (Finsupp.single 1 2) (1 / 3) := by
  have hx : (X 1 * X 1 : R2Poly) =
      monomial (Finsupp.single 1 2) 1 := by
    rw [← pow_two, MvPolynomial.X_pow_eq_monomial]
  simp [basisRT1, hx, MvPolynomial.C_mul_monomial]
lemma basisRT1_fst_7 : (basisRT1 7).1 =
    monomial (Finsupp.single 0 2) (1 / 3) := by
  have hx : (X 0 * X 0 : R2Poly) =
      monomial (Finsupp.single 0 2) 1 := by
    rw [← pow_two, MvPolynomial.X_pow_eq_monomial]
  simp [basisRT1, hx, MvPolynomial.C_mul_monomial]
lemma basisRT1_snd_7 : (basisRT1 7).2 =
    monomial (Finsupp.single 0 1 + Finsupp.single 1 1) (1 / 3) := by
  have hx : (X 0 * X 1 : R2Poly) =
      monomial (Finsupp.single 0 1 + Finsupp.single 1 1) 1 := by
    rw [MvPolynomial.X, MvPolynomial.X, MvPolynomial.monomial_mul_monomial]
    simp
  simp [basisRT1, hx, MvPolynomial.C_mul_monomial]

/-- The symbolic reference moments are exactly the explicit DOF matrix. -/
theorem dofMatrixMoments_eq_dofMatrix : dofMatrixMoments = dofMatrix := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [dofMatrixMoments, referenceMomentRow, faceMoment, interiorMoment,
      edgeBottomWeight, edgeDiagWeight, edgeLeftWeight,
      polyMoment_monomial, polyMoment_add, polyMoment_one, polyMoment_zero,
      monomialIntegral, dofMatrix,
      basisRT1_fst_0, basisRT1_snd_0, basisRT1_fst_1, basisRT1_snd_1,
      basisRT1_fst_2, basisRT1_snd_2, basisRT1_fst_3, basisRT1_snd_3,
      basisRT1_fst_4, basisRT1_snd_4, basisRT1_fst_5, basisRT1_snd_5,
      basisRT1_fst_6, basisRT1_snd_6, basisRT1_fst_7, basisRT1_snd_7,
      MvPolynomial.C_mul_monomial, MvPolynomial.monomial_mul_monomial,
      Fin.sum_univ_succ] <;> norm_num

/-- The symbolic reference mass matrix equals the explicit mass matrix. -/
theorem massMatrixMoments_eq_massMatrixRT1 :
    massMatrixMoments = massMatrixRT1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [massMatrixMoments, polyMoment_monomial, polyMoment_add, polyMoment_one,
      polyMoment_zero,
      monomialIntegral, massMatrixRT1,
      basisRT1_fst_0, basisRT1_snd_0, basisRT1_fst_1, basisRT1_snd_1,
      basisRT1_fst_2, basisRT1_snd_2, basisRT1_fst_3, basisRT1_snd_3,
      basisRT1_fst_4, basisRT1_snd_4, basisRT1_fst_5, basisRT1_snd_5,
      basisRT1_fst_6, basisRT1_snd_6, basisRT1_fst_7, basisRT1_snd_7,
      MvPolynomial.C_mul_monomial, MvPolynomial.monomial_mul_monomial] <;>
    norm_num

/-- The standard reference face/cell moments are injective on `RT_1`
coefficient vectors. -/
theorem referenceMomentFun_injective :
    Function.Injective (fun c : Fin 8 → ℚ => fun i : Fin 8 =>
      referenceMomentRow i (basisLin c)) := by
  intro c d h
  have h' : dofMatrixMoments.mulVec c = dofMatrixMoments.mulVec d := by
    funext i
    rw [← referenceMomentRow_basisLin i c, ← referenceMomentRow_basisLin i d]
    exact congrFun h i
  have h'' : dofMatrix.mulVec c = dofMatrix.mulVec d := by
    simpa [dofMatrixMoments_eq_dofMatrix] using h'
  exact dofMatrix_mulVec_injective h''

/-- The scaled reference `RT_1` basis map is injective. -/
theorem basisLin_injective : Function.Injective basisLin := by
  intro c d h
  apply referenceMomentFun_injective
  have hmom : (fun i : Fin 8 => referenceMomentRow i (basisLin c)) =
      (fun i : Fin 8 => referenceMomentRow i (basisLin d)) := by
    rw [h]
  exact hmom

end HOFVM.PFRTTri

-- 红灯断言：应仅标准三公理（propext, Classical.choice, Quot.sound），无 sorryAx
#print axioms HOFVM.PFRTTri.triIntegral_monomial
#print axioms HOFVM.PFRTTri.polyMoment_monomial
#print axioms HOFVM.PFRTTri.polyMoment_smul
#print axioms HOFVM.PFRTTri.dofMatrixMoments_eq_dofMatrix
#print axioms HOFVM.PFRTTri.massMatrixMoments_eq_massMatrixRT1
#print axioms HOFVM.PFRTTri.polyMoment_one
#print axioms HOFVM.PFRTTri.referenceMomentFun_injective
