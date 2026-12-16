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

end HOFVM.PFRTTri

-- 红灯断言：应仅标准三公理（propext, Classical.choice, Quot.sound），无 sorryAx
#print axioms HOFVM.PFRTTri.rt1Energy_pos
