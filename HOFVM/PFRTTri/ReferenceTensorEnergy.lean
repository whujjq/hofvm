/-
Copyright (c) 2026 Jage. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import HOFVM.PFRTTri.ScalarMonomialEnergy

/-!
# General constant-tensor energy on the reference `RT_1` coefficient space

This file writes the eight `RT_1` basis functions over `ℝ` as two scalar
degree-≤2 polynomials, identifies the scalar bilinear form induced by the
reference integral, and proves that the constant-tensor quadratic energy

`a ∫ q_x² + 2 b ∫ q_x q_y + c ∫ q_y²`

is positive definite whenever `a > 0` and `a*c - b² > 0`.  This is still a
reference-cell/constant-tensor statement; affine Piola, general variable
coefficients and global assembly remain later layers.
-/

namespace HOFVM.PFRTTri

open MvPolynomial
open scoped BigOperators

/-- Scalar monomial coefficients of the x-component of an `RT_1` coefficient
vector in the scaled basis. -/
noncomputable def rt1D0 (v : Fin 8 → ℝ) : Fin 6 → ℝ :=
  ![v 0, v 1, v 2, v 7 / 3, v 6 / 3, 0]

/-- Scalar monomial coefficients of the y-component of an `RT_1` coefficient
vector in the scaled basis. -/
noncomputable def rt1D1 (v : Fin 8 → ℝ) : Fin 6 → ℝ :=
  ![v 3, v 4, v 5, 0, v 7 / 3, v 6 / 3]

theorem rt1D0_add (v w : Fin 8 → ℝ) :
    rt1D0 (v + w) = rt1D0 v + rt1D0 w := by
  ext i
  fin_cases i <;> simp [rt1D0] <;> ring

theorem rt1D0_smul (s : ℝ) (v : Fin 8 → ℝ) :
    rt1D0 (s • v) = s • rt1D0 v := by
  ext i
  fin_cases i <;> simp [rt1D0] <;> ring

theorem rt1D1_add (v w : Fin 8 → ℝ) :
    rt1D1 (v + w) = rt1D1 v + rt1D1 w := by
  ext i
  fin_cases i <;> simp [rt1D1] <;> ring

theorem rt1D1_smul (s : ℝ) (v : Fin 8 → ℝ) :
    rt1D1 (s • v) = s • rt1D1 v := by
  ext i
  fin_cases i <;> simp [rt1D1] <;> ring

noncomputable def rt1D0Linear : (Fin 8 → ℝ) →ₗ[ℝ] (Fin 6 → ℝ) where
  toFun := rt1D0
  map_add' := rt1D0_add
  map_smul' := rt1D0_smul

noncomputable def rt1D1Linear : (Fin 8 → ℝ) →ₗ[ℝ] (Fin 6 → ℝ) where
  toFun := rt1D1
  map_add' := rt1D1_add
  map_smul' := rt1D1_smul

/-- Explicit left inverse of the two component-coefficient maps. -/
noncomputable def rt1CoeffOfD (d0 d1 : Fin 6 → ℝ) : Fin 8 → ℝ :=
  ![d0 0, d0 1, d0 2, d1 0, d1 1, d1 2, 3 * d0 4, 3 * d0 3]

theorem rt1CoeffOfD_rt1D (v : Fin 8 → ℝ) :
    rt1CoeffOfD (rt1D0 v) (rt1D1 v) = v := by
  ext i
  fin_cases i <;> simp [rt1CoeffOfD, rt1D0, rt1D1] <;> ring

/-- The scalar bilinear form induced by the exact reference integral. -/
noncomputable def scalarBilin (d e : Fin 6 → ℝ) : ℝ :=
  triIntegralR (scalarPoly d * scalarPoly e)

theorem scalarBilin_comm (d e : Fin 6 → ℝ) :
    scalarBilin d e = scalarBilin e d := by
  simp [scalarBilin, mul_comm]

theorem scalarPoly_zero : scalarPoly (0 : Fin 6 → ℝ) = 0 := by
  simp [scalarPoly]

theorem scalarBilin_zero_left (e : Fin 6 → ℝ) :
    scalarBilin 0 e = 0 := by
  simp [scalarBilin, scalarPoly_zero, triIntegralR_zero]

theorem scalarBilin_add_left (d e f : Fin 6 → ℝ) :
    scalarBilin (d + e) f = scalarBilin d f + scalarBilin e f := by
  simp [scalarBilin, scalarPoly_add, add_mul, triIntegralR_add]

theorem scalarBilin_smul_left (s : ℝ) (d e : Fin 6 → ℝ) :
    scalarBilin (s • d) e = s * scalarBilin d e := by
  simp [scalarBilin, scalarPoly_smul, smul_mul_assoc, triIntegralR_smul]

theorem scalarBilin_add_right (d e f : Fin 6 → ℝ) :
    scalarBilin d (e + f) = scalarBilin d e + scalarBilin d f := by
  rw [scalarBilin_comm d (e + f), scalarBilin_add_left]
  rw [scalarBilin_comm e d, scalarBilin_comm f d]

theorem scalarBilin_smul_right (s : ℝ) (d e : Fin 6 → ℝ) :
    scalarBilin d (s • e) = s * scalarBilin d e := by
  rw [scalarBilin_comm, scalarBilin_smul_left, scalarBilin_comm]

noncomputable def scalarBilinLeft (e : Fin 6 → ℝ) :
    (Fin 6 → ℝ) →ₗ[ℝ] ℝ where
  toFun := fun d => scalarBilin d e
  map_add' := fun d1 d2 => scalarBilin_add_left d1 d2 e
  map_smul' := fun s d => scalarBilin_smul_left s d e

noncomputable def scalarBilinRight (d : Fin 6 → ℝ) :
    (Fin 6 → ℝ) →ₗ[ℝ] ℝ where
  toFun := fun e => scalarBilin d e
  map_add' := fun e1 e2 => scalarBilin_add_right d e1 e2
  map_smul' := fun s e => scalarBilin_smul_right s d e

theorem scalarBilin_sum_left {ι : Type*} (s : Finset ι) (u : ι → Fin 6 → ℝ)
    (e : Fin 6 → ℝ) :
    scalarBilin (∑ i ∈ s, u i) e = ∑ i ∈ s, scalarBilin (u i) e := by
  change scalarBilinLeft e (∑ i ∈ s, u i) = _
  simp [scalarBilinLeft, map_sum]

theorem scalarBilin_sum_right {ι : Type*} (s : Finset ι) (d : Fin 6 → ℝ)
    (u : ι → Fin 6 → ℝ) :
    scalarBilin d (∑ i ∈ s, u i) = ∑ i ∈ s, scalarBilin d (u i) := by
  change scalarBilinRight d (∑ i ∈ s, u i) = _
  simp [scalarBilinRight, map_sum]

theorem scalarBilin_self_pos {d : Fin 6 → ℝ} (hd : d ≠ 0) :
    0 < scalarBilin d d := by
  simpa [scalarBilin] using triIntegralR_scalarPoly_sq_pos hd

theorem scalarBilin_self_nonneg (d : Fin 6 → ℝ) :
    0 ≤ scalarBilin d d := by
  simpa [scalarBilin] using triIntegralR_scalarPoly_sq_nonneg d

/-- The constant-tensor quadratic energy on an `RT_1` coefficient vector. -/
noncomputable def rt1Energy (a b c : ℝ) (v : Fin 8 → ℝ) : ℝ :=
  a * scalarBilin (rt1D0 v) (rt1D0 v)
    + (2 * b) * scalarBilin (rt1D0 v) (rt1D1 v)
    + c * scalarBilin (rt1D1 v) (rt1D1 v)

/-- Standard basis vector of the `8`-dimensional coefficient space. -/
noncomputable def rt1BasisVec (i : Fin 8) : Fin 8 → ℝ :=
  fun j => if j = i then 1 else 0

theorem rt1BasisVec_sum (v : Fin 8 → ℝ) :
    v = ∑ i : Fin 8, v i • rt1BasisVec i := by
  ext j
  simp [rt1BasisVec, Finset.sum_apply]

theorem rt1D0_eq_sum_basis (v : Fin 8 → ℝ) :
    rt1D0 v = ∑ i : Fin 8, v i • rt1D0 (rt1BasisVec i) := by
  conv_lhs => rw [rt1BasisVec_sum v]
  change rt1D0Linear (∑ i : Fin 8, v i • rt1BasisVec i) = _
  simp [rt1D0Linear, map_sum, map_smul]

theorem rt1D1_eq_sum_basis (v : Fin 8 → ℝ) :
    rt1D1 v = ∑ i : Fin 8, v i • rt1D1 (rt1BasisVec i) := by
  conv_lhs => rw [rt1BasisVec_sum v]
  change rt1D1Linear (∑ i : Fin 8, v i • rt1BasisVec i) = _
  simp [rt1D1Linear, map_sum, map_smul]

noncomputable def rt1MassMatrix (a b c : ℝ) : Matrix (Fin 8) (Fin 8) ℝ :=
  fun i j =>
    a * scalarBilin (rt1D0 (rt1BasisVec i)) (rt1D0 (rt1BasisVec j))
      + b * (scalarBilin (rt1D0 (rt1BasisVec i)) (rt1D1 (rt1BasisVec j))
        + scalarBilin (rt1D1 (rt1BasisVec i)) (rt1D0 (rt1BasisVec j)))
      + c * scalarBilin (rt1D1 (rt1BasisVec i)) (rt1D1 (rt1BasisVec j))

theorem rt1MassMatrix_dotProduct (a b c : ℝ) (v : Fin 8 → ℝ) :
    dotProduct v ((rt1MassMatrix a b c).mulVec v) = rt1Energy a b c v := by
  have hsum : ∀ (f g : Fin 8 → Fin 6 → ℝ),
      scalarBilin (∑ i : Fin 8, v i • f i)
          (∑ j : Fin 8, v j • g j) =
        ∑ i : Fin 8, ∑ j : Fin 8,
          v i * v j * scalarBilin (f i) (g j) := by
    intro f g
    rw [scalarBilin_sum_left]
    apply Finset.sum_congr rfl
    intro i _
    rw [scalarBilin_smul_left, scalarBilin_sum_right]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [scalarBilin_smul_right]
    ring
  have h00 := hsum (fun i => rt1D0 (rt1BasisVec i))
    (fun i => rt1D0 (rt1BasisVec i))
  have h01 := hsum (fun i => rt1D0 (rt1BasisVec i))
    (fun i => rt1D1 (rt1BasisVec i))
  have h10 := hsum (fun i => rt1D1 (rt1BasisVec i))
    (fun i => rt1D0 (rt1BasisVec i))
  have h11 := hsum (fun i => rt1D1 (rt1BasisVec i))
    (fun i => rt1D1 (rt1BasisVec i))
  have hcross :
      ∑ x : Fin 8, ∑ y : Fin 8,
          b * (v x * (v y * scalarBilin (rt1D1 (rt1BasisVec x))
            (rt1D0 (rt1BasisVec y)))) =
        ∑ x : Fin 8, ∑ y : Fin 8,
          b * (v x * (v y * scalarBilin (rt1D0 (rt1BasisVec x))
            (rt1D1 (rt1BasisVec y)))) := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro x _
    apply Finset.sum_congr rfl
    intro y _
    rw [scalarBilin_comm (rt1D1 (rt1BasisVec y)) (rt1D0 (rt1BasisVec x))]
    ring
  have hdouble :
      ∑ x : Fin 8, ∑ y : Fin 8,
          b * (v x * (v y * (2 * scalarBilin (rt1D0 (rt1BasisVec x))
            (rt1D1 (rt1BasisVec y))))) =
        2 * ∑ x : Fin 8, ∑ y : Fin 8,
          b * (v x * (v y * scalarBilin (rt1D0 (rt1BasisVec x))
            (rt1D1 (rt1BasisVec y)))) := by
    simp only [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro x _
    apply Finset.sum_congr rfl
    intro y _
    ring
  unfold rt1Energy
  rw [rt1D0_eq_sum_basis v, rt1D1_eq_sum_basis v]
  rw [h00, h01, h11]
  simp only [dotProduct, Matrix.mulVec_apply_eq_sum, rt1MassMatrix]
  simp only [Finset.mul_sum, Finset.sum_mul, mul_add, add_mul,
    Finset.sum_add_distrib]
  simp only [mul_assoc, mul_left_comm, mul_comm]
  rw [hcross, hdouble]
  ring

noncomputable def rt1Dr (a b : ℝ) (v : Fin 8 → ℝ) : Fin 6 → ℝ :=
  rt1D0 v + (b / a) • rt1D1 v

theorem rt1Energy_completeSquare (ha : a ≠ 0) (v : Fin 8 → ℝ) :
    rt1Energy a b c v =
      a * scalarBilin (rt1Dr a b v) (rt1Dr a b v)
        + ((a * c - b ^ 2) / a) *
            scalarBilin (rt1D1 v) (rt1D1 v) := by
  unfold rt1Energy rt1Dr
  simp only [scalarBilin_add_left, scalarBilin_smul_left,
    scalarBilin_add_right, scalarBilin_smul_right]
  field_simp [ha]
  have hcomm := scalarBilin_comm (rt1D1 v) (rt1D0 v)
  rw [hcomm]
  ring

/-- The reference constant-tensor energy is strictly positive for every
nonzero `RT_1` coefficient vector when the 2×2 tensor is SPD. -/
theorem rt1Energy_pos {a b c : ℝ} (ha : 0 < a) (hdet : 0 < a * c - b ^ 2)
    {v : Fin 8 → ℝ} (hv : v ≠ 0) : 0 < rt1Energy a b c v := by
  have ha_ne : a ≠ 0 := ne_of_gt ha
  rw [rt1Energy_completeSquare ha_ne]
  have hdet_div : 0 < (a * c - b ^ 2) / a := div_pos hdet ha
  by_cases hd1 : rt1D1 v = 0
  · have hd0 : rt1D0 v ≠ 0 := by
      intro hd0
      apply hv
      calc
        v = rt1CoeffOfD (rt1D0 v) (rt1D1 v) := (rt1CoeffOfD_rt1D v).symm
        _ = rt1CoeffOfD 0 0 := by rw [hd0, hd1]
        _ = 0 := by simp [rt1CoeffOfD]
    have hdr : rt1Dr a b v ≠ 0 := by
      simp [rt1Dr, hd1, hd0]
    have hR : 0 < scalarBilin (rt1Dr a b v) (rt1Dr a b v) :=
      scalarBilin_self_pos hdr
    have hzero : scalarBilin (rt1D1 v) (rt1D1 v) = 0 := by
      rw [hd1]
      exact scalarBilin_zero_left (0 : Fin 6 → ℝ)
    rw [hzero, mul_zero, add_zero]
    exact mul_pos ha hR
  · have hS : 0 < scalarBilin (rt1D1 v) (rt1D1 v) :=
      scalarBilin_self_pos hd1
    have hR : 0 ≤ scalarBilin (rt1Dr a b v) (rt1Dr a b v) :=
      scalarBilin_self_nonneg (rt1Dr a b v)
    have hleft : 0 ≤ a * scalarBilin (rt1Dr a b v) (rt1Dr a b v) :=
      mul_nonneg (le_of_lt ha) hR
    have hright : 0 < ((a * c - b ^ 2) / a) *
        scalarBilin (rt1D1 v) (rt1D1 v) := mul_pos hdet_div hS
    linarith

theorem rt1MassMatrix_quadPosDef {a b c : ℝ} (ha : 0 < a)
    (hdet : 0 < a * c - b ^ 2) :
    QuadPosDef (rt1MassMatrix a b c) := by
  refine ⟨?_, ?_⟩
  · ext i j
    simp only [Matrix.transpose_apply, rt1MassMatrix]
    rw [scalarBilin_comm (rt1D0 (rt1BasisVec j)) (rt1D0 (rt1BasisVec i))]
    rw [scalarBilin_comm (rt1D1 (rt1BasisVec j)) (rt1D1 (rt1BasisVec i))]
    rw [scalarBilin_comm (rt1D0 (rt1BasisVec j)) (rt1D1 (rt1BasisVec i))]
    rw [scalarBilin_comm (rt1D1 (rt1BasisVec j)) (rt1D0 (rt1BasisVec i))]
    ring
  · intro v hv
    rw [rt1MassMatrix_dotProduct a b c v]
    exact rt1Energy_pos ha hdet hv

end HOFVM.PFRTTri

-- 红灯断言：应仅标准三公理（propext, Classical.choice, Quot.sound），无 sorryAx
#print axioms HOFVM.PFRTTri.rt1Energy_pos
