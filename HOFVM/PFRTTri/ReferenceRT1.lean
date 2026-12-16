/-
Copyright (c) 2026 Jage. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Tactic

/-!
# Reference `RT_1` on the unit triangle (P1, first algebraic core)

This file starts the scheme-level local algebra for `pf-rt-tri`:

* `R2Poly = MvPolynomial (Fin 2) ℚ` models reference polynomial functions in
  coordinates `ξ₀, ξ₁`;
* `VecPoly = R2Poly × R2Poly` models two-component reference vector fields;
* `basisRT1 : Fin 8 → VecPoly` is the standard monomial `RT_1` basis
  `(P_1)^2 + x H_1` on the reference triangle;
* `divRT1` is its divergence map;
* `div_surjective_on_P1` exhibits a preimage in `basisLin` for every explicit
  `P_1` polynomial `a + b ξ₀ + c ξ₁`.

Not yet in this file: the exact face/cell DOF matrix and its unisolvence, and
the SPD proof of the local mass matrix.  Those are the next P1 obligations;
no integral/geometry claim is smuggled into this file.
-/

namespace HOFVM.PFRTTri

open MvPolynomial

/-- Polynomial functions on the reference triangle coordinates. -/
abbrev R2Poly := MvPolynomial (Fin 2) ℚ

/-- Two-component polynomial vector fields. -/
abbrev VecPoly := R2Poly × R2Poly

/-- Divergence of a reference vector polynomial. -/
noncomputable def divRT1 : VecPoly → R2Poly :=
  fun q => pderiv 0 q.1 + pderiv 1 q.2

/-- The standard monomial `RT_1` basis on the reference triangle:
`(1,0), (ξ₀,0), (ξ₁,0), (0,1), (0,ξ₀), (0,ξ₁), (ξ₀ξ₁,ξ₁²), (ξ₀²,ξ₀ξ₁)`.
It spans `(P_1)^2 + x H_1`. -/
noncomputable def basisRT1 : Fin 8 → VecPoly
  | 0 => (1, 0)
  | 1 => (X 0, 0)
  | 2 => (X 1, 0)
  | 3 => (0, 1)
  | 4 => (0, X 0)
  | 5 => (0, X 1)
  | 6 => (C (1 / 3) * (X 0 * X 1), C (1 / 3) * (X 1 * X 1))
  | 7 => (C (1 / 3) * (X 0 * X 0), C (1 / 3) * (X 0 * X 1))

/-- Coefficient-to-field map for the reference `RT_1` basis. -/
noncomputable def basisLin : (Fin 8 → ℚ) →ₗ[ℚ] VecPoly where
  toFun c := ∑ i : Fin 8, c i • basisRT1 i
  map_add' c d := by
    simp [Finset.sum_add_distrib, add_smul]
  map_smul' a c := by
    simp [Finset.smul_sum, smul_smul]

/-- Divergence of a coefficient vector in the reference `RT_1` basis. -/
noncomputable def divBasisLin : (Fin 8 → ℚ) →ₗ[ℚ] R2Poly :=
  { toFun := fun c => divRT1 (basisLin c)
    map_add' := by
      intro c d
      rw [basisLin.map_add]
      simp only [divRT1, Prod.fst_add, Prod.snd_add]
      rw [map_add, map_add]
      abel
    map_smul' := by
      intro a c
      rw [basisLin.map_smul]
      simp only [divRT1, Prod.smul_fst, Prod.smul_snd]
      simp only [Derivation.map_smul]
      simp [smul_eq_mul, add_comm, add_left_comm, add_assoc] }

/-- Scalar normalization used by the scaled `x H_1` reference basis. -/
lemma C_third_mul (p : R2Poly) :
    C ((3 : ℚ)⁻¹) * p * (3 : R2Poly) = p := by
  have h3 : (3 : R2Poly) = C (3 : ℚ) := by
    exact (map_natCast (MvPolynomial.C : ℚ →+* R2Poly) 3).symm
  calc
    C ((3 : ℚ)⁻¹) * p * (3 : R2Poly)
        = C ((3 : ℚ)⁻¹) * p * C (3 : ℚ) := by rw [h3]
    _ = (C ((3 : ℚ)⁻¹) * C (3 : ℚ)) * p := by ring
    _ = C ((3 : ℚ)⁻¹ * 3) * p := by rw [← C_mul]
    _ = p := by
      have h : (3 : ℚ)⁻¹ * 3 = 1 := by norm_num
      rw [h]
      simp

lemma C_third_mul_sum (p : R2Poly) :
    C ((3 : ℚ)⁻¹) * p + C ((3 : ℚ)⁻¹) * (p + p) = p := by
  calc
    C ((3 : ℚ)⁻¹) * p + C ((3 : ℚ)⁻¹) * (p + p)
        = C ((3 : ℚ)⁻¹) * p * (3 : R2Poly) := by ring
    _ = p := C_third_mul p

lemma C_third_mul_sum' (p : R2Poly) :
    C ((3 : ℚ)⁻¹) * (p + p) + C ((3 : ℚ)⁻¹) * p = p := by
  rw [add_comm]
  exact C_third_mul_sum p

/-- Explicit divergence of each reference `RT_1` basis field. -/
theorem div_basisRT1 :
    divRT1 (basisRT1 0) = 0 ∧
    divRT1 (basisRT1 1) = 1 ∧
    divRT1 (basisRT1 2) = 0 ∧
    divRT1 (basisRT1 3) = 0 ∧
    divRT1 (basisRT1 4) = 0 ∧
    divRT1 (basisRT1 5) = 1 ∧
    divRT1 (basisRT1 6) = X 1 ∧
    divRT1 (basisRT1 7) = X 0 := by
  simp [divRT1, basisRT1, pderiv_X, pderiv_one, pderiv_mul, pderiv_pow]
  constructor
  · exact C_third_mul_sum (X 1)
  · exact C_third_mul_sum' (X 0)

/-- Surjectivity of the reference `RT_1` divergence onto `P_1`, in the
explicit polynomial form `a + b ξ₀ + c ξ₁`. -/
theorem div_surjective_on_P1 (a b c : ℚ) :
    ∃ coeff : Fin 8 → ℚ,
      divBasisLin coeff = C a + C b * X 0 + C c * X 1 := by
  let coeff : Fin 8 → ℚ := fun i =>
    if i = 1 then a else if i = 7 then b else if i = 6 then c else 0
  refine ⟨coeff, ?_⟩
  simp [divBasisLin, basisLin, divRT1, basisRT1, coeff, pderiv_X, pderiv_one,
    pderiv_mul, pderiv_pow, Fin.sum_univ_succ, smul_eq_C_mul]
  have hc :
      C c * (C ((3 : ℚ)⁻¹) * (X (1 : Fin 2))) +
        C c * (C ((3 : ℚ)⁻¹) * ((X (1 : Fin 2)) + (X (1 : Fin 2)))) =
      C c * (X (1 : Fin 2)) := by
    rw [← mul_add]
    exact congrArg (fun z : R2Poly => C c * z)
      (C_third_mul_sum (X (1 : Fin 2)))
  have hb :
      C b * (C ((3 : ℚ)⁻¹) * ((X (0 : Fin 2)) + (X (0 : Fin 2)))) +
        C b * (C ((3 : ℚ)⁻¹) * (X (0 : Fin 2))) =
      C b * (X (0 : Fin 2)) := by
    rw [← mul_add]
    exact congrArg (fun z : R2Poly => C b * z)
      (C_third_mul_sum' (X (0 : Fin 2)))
  have hsum :
      C a +
          (C c * (C ((3 : ℚ)⁻¹) * (X (1 : Fin 2))) +
            C b * (C ((3 : ℚ)⁻¹) * ((X (0 : Fin 2)) + (X (0 : Fin 2))))) +
        (C c * (C ((3 : ℚ)⁻¹) * ((X (1 : Fin 2)) + (X (1 : Fin 2)))) +
          C b * (C ((3 : ℚ)⁻¹) * (X (0 : Fin 2)))) =
      C a + C c * (X (1 : Fin 2)) + C b * (X (0 : Fin 2)) := by
    calc
      C a +
            (C c * (C ((3 : ℚ)⁻¹) * (X (1 : Fin 2))) +
              C b * (C ((3 : ℚ)⁻¹) * ((X (0 : Fin 2)) + (X (0 : Fin 2))))) +
          (C c * (C ((3 : ℚ)⁻¹) * ((X (1 : Fin 2)) + (X (1 : Fin 2)))) +
            C b * (C ((3 : ℚ)⁻¹) * (X (0 : Fin 2))))
          = C a +
            ((C c * (C ((3 : ℚ)⁻¹) * (X (1 : Fin 2))) +
                C c * (C ((3 : ℚ)⁻¹) * ((X (1 : Fin 2)) + (X (1 : Fin 2))))) +
            (C b * (C ((3 : ℚ)⁻¹) * ((X (0 : Fin 2)) + (X (0 : Fin 2)))) +
              C b * (C ((3 : ℚ)⁻¹) * (X (0 : Fin 2))))) := by ring
      _ = C a + (C c * (X (1 : Fin 2)) + C b * (X (0 : Fin 2))) := by rw [hc, hb]
      _ = C a + C c * (X (1 : Fin 2)) + C b * (X (0 : Fin 2)) := by ring
  exact hsum.trans (by ring)

end HOFVM.PFRTTri

-- 红灯断言：应仅列标准三公理（propext, Classical.choice, Quot.sound），无 sorryAx
#print axioms HOFVM.PFRTTri.div_basisRT1
#print axioms HOFVM.PFRTTri.div_surjective_on_P1
