/-
Copyright (c) 2026 Jage. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import HOFVM.PFRTTri.ReferenceEnergyMeasure
import HOFVM.PFRTTri.ReferenceFinitePartition

/-!
# Variable-coefficient reference RT1 energy positivity

For a continuous (not necessarily constant) symmetric coefficient field on the
reference triangle satisfying a uniform coercivity bound, the RT1 quadratic
energy is strictly positive for every nonzero RT1 coefficient vector.
-/

namespace HOFVM.PFRTTri

open MvPolynomial
open MeasureTheory
open scoped BigOperators

noncomputable def rt1Eval0 (v : Fin 8 → ℝ) (z : ℝ × ℝ) : ℝ :=
  MvPolynomial.eval (fun j : Fin 2 => if j = 0 then z.1 else z.2)
    (scalarPoly (rt1D0 v))

noncomputable def rt1Eval1 (v : Fin 8 → ℝ) (z : ℝ × ℝ) : ℝ :=
  MvPolynomial.eval (fun j : Fin 2 => if j = 0 then z.1 else z.2)
    (scalarPoly (rt1D1 v))

lemma continuous_rt1Eval0 (v : Fin 8 → ℝ) : Continuous (rt1Eval0 v) := by
  unfold rt1Eval0
  exact (MvPolynomial.continuous_eval (p := scalarPoly (rt1D0 v))).comp (by
    apply continuous_pi
    intro j
    fin_cases j <;> simp <;> fun_prop)

lemma continuous_rt1Eval1 (v : Fin 8 → ℝ) : Continuous (rt1Eval1 v) := by
  unfold rt1Eval1
  exact (MvPolynomial.continuous_eval (p := scalarPoly (rt1D1 v))).comp (by
    apply continuous_pi
    intro j
    fin_cases j <;> simp <;> fun_prop)

noncomputable def rt1VarIntegrand
    (a00 a01 a10 a11 : ℝ × ℝ → ℝ) (v : Fin 8 → ℝ) (z : ℝ × ℝ) : ℝ :=
  a00 z * (rt1Eval0 v z) ^ 2
    + a01 z * (rt1Eval0 v z) * (rt1Eval1 v z)
    + a10 z * (rt1Eval1 v z) * (rt1Eval0 v z)
    + a11 z * (rt1Eval1 v z) ^ 2

noncomputable def rt1VarEnergy
    (a00 a01 a10 a11 : ℝ × ℝ → ℝ) (v : Fin 8 → ℝ) : ℝ :=
  ∫ z in referenceTriangleSet, rt1VarIntegrand a00 a01 a10 a11 v z ∂volume

theorem rt1VarEnergy_pos
    (a00 a01 a10 a11 : ℝ × ℝ → ℝ)
    (h00 : Continuous a00) (h01 : Continuous a01)
    (h10 : Continuous a10) (h11 : Continuous a11)
    {α : ℝ} (hα : 0 < α)
    (hcoer : ∀ z ∈ referenceTriangleSet, ∀ w : Fin 2 → ℝ,
      α * (w 0 ^ 2 + w 1 ^ 2)
        ≤ a00 z * w 0 ^ 2 + a01 z * w 0 * w 1
          + a10 z * w 1 * w 0 + a11 z * w 1 ^ 2)
    {v : Fin 8 → ℝ} (hv : v ≠ 0) :
    0 < rt1VarEnergy a00 a01 a10 a11 v := by
  let q0 : ℝ × ℝ → ℝ := rt1Eval0 v
  let q1 : ℝ × ℝ → ℝ := rt1Eval1 v
  have hq0 : Continuous q0 := continuous_rt1Eval0 v
  have hq1 : Continuous q1 := continuous_rt1Eval1 v
  have hlow_cont : Continuous (fun z : ℝ × ℝ => α * (q0 z ^ 2 + q1 z ^ 2)) := by
    fun_prop
  have hhigh_cont' : Continuous (fun z : ℝ × ℝ =>
      a00 z * q0 z ^ 2 + a01 z * q0 z * q1 z
        + a10 z * q1 z * q0 z + a11 z * q1 z ^ 2) := by
    fun_prop
  have hfun : rt1VarIntegrand a00 a01 a10 a11 v = fun z : ℝ × ℝ =>
      a00 z * q0 z ^ 2 + a01 z * q0 z * q1 z
        + a10 z * q1 z * q0 z + a11 z * q1 z ^ 2 := by
    funext z
    simp [rt1VarIntegrand, q0, q1]
  have hhigh_cont : Continuous (rt1VarIntegrand a00 a01 a10 a11 v) := by
    rw [hfun]
    exact hhigh_cont'
  have hlow_int : IntegrableOn (fun z : ℝ × ℝ => α * (q0 z ^ 2 + q1 z ^ 2))
      referenceTriangleSet volume :=
    hlow_cont.continuousOn.integrableOn_compact referenceTriangleSet_isCompact
  have hhigh_int : IntegrableOn (rt1VarIntegrand a00 a01 a10 a11 v)
      referenceTriangleSet volume :=
    hhigh_cont.continuousOn.integrableOn_compact referenceTriangleSet_isCompact
  have hmono : (∫ z in referenceTriangleSet,
        α * (q0 z ^ 2 + q1 z ^ 2) ∂volume)
      ≤ rt1VarEnergy a00 a01 a10 a11 v := by
    apply setIntegral_mono_on hlow_int hhigh_int
      referenceTriangleSet_isCompact.measurableSet
    intro z hz
    have h := hcoer z hz (fun j : Fin 2 => if j = 0 then q0 z else q1 z)
    simpa [Fin.sum_univ_two, rt1VarIntegrand, q0, q1] using h
  have hbase : (∫ z in referenceTriangleSet, q0 z ^ 2 + q1 z ^ 2 ∂volume)
      = rt1Energy 1 0 1 v := by
    rw [rt1Energy_eq_volume_integral 1 0 1 v]
    apply setIntegral_congr_fun referenceTriangleSet_isCompact.measurableSet
    intro z hz
    simp [q0, q1, rt1Eval0, rt1Eval1]
  have hlow_eq : (∫ z in referenceTriangleSet,
        α * (q0 z ^ 2 + q1 z ^ 2) ∂volume)
      = α * rt1Energy 1 0 1 v := by
    have hconst : (∫ z in referenceTriangleSet,
        α * (q0 z ^ 2 + q1 z ^ 2) ∂volume)
        = α * ∫ z in referenceTriangleSet, q0 z ^ 2 + q1 z ^ 2 ∂volume := by
      change (∫ z : ℝ × ℝ, α * (q0 z ^ 2 + q1 z ^ 2)
          ∂(volume.restrict referenceTriangleSet))
        = α * ∫ z : ℝ × ℝ, q0 z ^ 2 + q1 z ^ 2
          ∂(volume.restrict referenceTriangleSet)
      rw [integral_const_mul]
    rw [hconst, hbase]
  have hbase_pos : 0 < rt1Energy 1 0 1 v := by
    apply rt1Energy_pos (by norm_num) (by norm_num) hv
  rw [hlow_eq] at hmono
  exact lt_of_lt_of_le (mul_pos hα hbase_pos) hmono

lemma scalarPoly_zero_variable : scalarPoly (0 : Fin 6 → ℝ) = 0 := by
  simp [scalarPoly]

lemma scalarPoly_sum_variable {ι : Type*} (s : Finset ι) (d : ι → Fin 6 → ℝ) :
    scalarPoly (∑ i ∈ s, d i) = ∑ i ∈ s, scalarPoly (d i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [scalarPoly_zero_variable]
  | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha]
      simp [scalarPoly_add, ih]

lemma rt1Eval0_add (v w : Fin 8 → ℝ) (z : ℝ × ℝ) :
    rt1Eval0 (v + w) z = rt1Eval0 v z + rt1Eval0 w z := by
  simp [rt1Eval0, rt1D0_add, scalarPoly_add]

lemma rt1Eval0_smul (a : ℝ) (v : Fin 8 → ℝ) (z : ℝ × ℝ) :
    rt1Eval0 (a • v) z = a * rt1Eval0 v z := by
  simp [rt1Eval0, rt1D0_smul, scalarPoly_smul]

lemma rt1Eval1_add (v w : Fin 8 → ℝ) (z : ℝ × ℝ) :
    rt1Eval1 (v + w) z = rt1Eval1 v z + rt1Eval1 w z := by
  simp [rt1Eval1, rt1D1_add, scalarPoly_add]

lemma rt1Eval1_smul (a : ℝ) (v : Fin 8 → ℝ) (z : ℝ × ℝ) :
    rt1Eval1 (a • v) z = a * rt1Eval1 v z := by
  simp [rt1Eval1, rt1D1_smul, scalarPoly_smul]

lemma rt1Eval0_eq_sum (v : Fin 8 → ℝ) (z : ℝ × ℝ) :
    rt1Eval0 v z = ∑ i : Fin 8, v i * rt1Eval0 (rt1BasisVec i) z := by
  unfold rt1Eval0
  rw [rt1D0_eq_sum_basis v, scalarPoly_sum_variable]
  simp [scalarPoly_smul, map_sum]

lemma rt1Eval1_eq_sum (v : Fin 8 → ℝ) (z : ℝ × ℝ) :
    rt1Eval1 v z = ∑ i : Fin 8, v i * rt1Eval1 (rt1BasisVec i) z := by
  unfold rt1Eval1
  rw [rt1D1_eq_sum_basis v, scalarPoly_sum_variable]
  simp [scalarPoly_smul, map_sum]

noncomputable def rt1VarCrossIntegrand
    (a00 a01 a10 a11 : ℝ × ℝ → ℝ) (v w : Fin 8 → ℝ) (z : ℝ × ℝ) : ℝ :=
  a00 z * rt1Eval0 v z * rt1Eval0 w z
    + a01 z * rt1Eval0 v z * rt1Eval1 w z
    + a10 z * rt1Eval1 v z * rt1Eval0 w z
    + a11 z * rt1Eval1 v z * rt1Eval1 w z

noncomputable def rt1VarMassMatrix
    (a00 a01 a10 a11 : ℝ × ℝ → ℝ) : Matrix (Fin 8) (Fin 8) ℝ :=
  fun i j => ∫ z in referenceTriangleSet,
    rt1VarCrossIntegrand a00 a01 a10 a11 (rt1BasisVec i) (rt1BasisVec j) z ∂volume

lemma continuous_rt1VarCrossIntegrand
    (a00 a01 a10 a11 : ℝ × ℝ → ℝ)
    (h00 : Continuous a00) (h01 : Continuous a01)
    (h10 : Continuous a10) (h11 : Continuous a11)
    (v w : Fin 8 → ℝ) :
    Continuous (rt1VarCrossIntegrand a00 a01 a10 a11 v w) := by
  have hv0 : Continuous (rt1Eval0 v) := continuous_rt1Eval0 v
  have hv1 : Continuous (rt1Eval1 v) := continuous_rt1Eval1 v
  have hw0 : Continuous (rt1Eval0 w) := continuous_rt1Eval0 w
  have hw1 : Continuous (rt1Eval1 w) := continuous_rt1Eval1 w
  unfold rt1VarCrossIntegrand
  fun_prop

theorem rt1VarMassMatrix_quadPosDef
    (a00 a01 a10 a11 : ℝ × ℝ → ℝ)
    (h00 : Continuous a00) (h01 : Continuous a01)
    (h10 : Continuous a10) (h11 : Continuous a11)
    (hsym : a01 = a10)
    {α : ℝ} (hα : 0 < α)
    (hcoer : ∀ z ∈ referenceTriangleSet, ∀ w : Fin 2 → ℝ,
      α * (w 0 ^ 2 + w 1 ^ 2)
        ≤ a00 z * w 0 ^ 2 + a01 z * w 0 * w 1
          + a10 z * w 1 * w 0 + a11 z * w 1 ^ 2) :
    QuadPosDef (rt1VarMassMatrix a00 a01 a10 a11) := by
  refine ⟨?_, ?_⟩
  · ext i j
    simp only [Matrix.transpose_apply, rt1VarMassMatrix]
    rw [hsym]
    apply setIntegral_congr_fun referenceTriangleSet_isCompact.measurableSet
    intro z hz
    simp [rt1VarCrossIntegrand]
    ring
  · intro v hv
    have hpoint : ∀ z : ℝ × ℝ, rt1VarIntegrand a00 a01 a10 a11 v z =
        ∑ i : Fin 8, ∑ j : Fin 8, v i * v j *
          rt1VarCrossIntegrand a00 a01 a10 a11 (rt1BasisVec i) (rt1BasisVec j) z := by
      intro z
      have hstep : rt1VarIntegrand a00 a01 a10 a11 v z =
          a00 z * ((∑ i : Fin 8, v i * rt1Eval0 (rt1BasisVec i) z) *
              (∑ j : Fin 8, v j * rt1Eval0 (rt1BasisVec j) z))
            + a01 z * ((∑ i : Fin 8, v i * rt1Eval0 (rt1BasisVec i) z) *
              (∑ j : Fin 8, v j * rt1Eval1 (rt1BasisVec j) z))
            + a10 z * ((∑ i : Fin 8, v i * rt1Eval1 (rt1BasisVec i) z) *
              (∑ j : Fin 8, v j * rt1Eval0 (rt1BasisVec j) z))
            + a11 z * ((∑ i : Fin 8, v i * rt1Eval1 (rt1BasisVec i) z) *
              (∑ j : Fin 8, v j * rt1Eval1 (rt1BasisVec j) z)) := by
        rw [rt1VarIntegrand, rt1Eval0_eq_sum, rt1Eval1_eq_sum]
        ring
      rw [hstep]
      simp only [Fintype.sum_mul_sum, rt1VarCrossIntegrand]
      simp only [Finset.mul_sum]
      repeat rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro i hi
      simp_rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro j hj
      ring
    have hCrossInt : ∀ i j : Fin 8,
        IntegrableOn (rt1VarCrossIntegrand a00 a01 a10 a11
          (rt1BasisVec i) (rt1BasisVec j)) referenceTriangleSet volume := by
      intro i j
      exact (continuous_rt1VarCrossIntegrand a00 a01 a10 a11 h00 h01 h10 h11
        (rt1BasisVec i) (rt1BasisVec j)).continuousOn.integrableOn_compact
          referenceTriangleSet_isCompact
    have hEq : rt1VarEnergy a00 a01 a10 a11 v =
        ∑ i : Fin 8, ∑ j : Fin 8, v i * v j *
          (∫ z in referenceTriangleSet,
            rt1VarCrossIntegrand a00 a01 a10 a11
              (rt1BasisVec i) (rt1BasisVec j) z ∂volume) := by
      unfold rt1VarEnergy
      rw [show (∫ z in referenceTriangleSet,
          rt1VarIntegrand a00 a01 a10 a11 v z ∂volume)
          = ∫ z in referenceTriangleSet,
              (∑ i : Fin 8, ∑ j : Fin 8, v i * v j *
                rt1VarCrossIntegrand a00 a01 a10 a11
                  (rt1BasisVec i) (rt1BasisVec j) z) ∂volume from
            setIntegral_congr_fun referenceTriangleSet_isCompact.measurableSet
              (fun z hz => hpoint z)]
      change (∫ z : ℝ × ℝ, (∑ i : Fin 8, ∑ j : Fin 8, v i * v j *
          rt1VarCrossIntegrand a00 a01 a10 a11
            (rt1BasisVec i) (rt1BasisVec j) z)
          ∂(volume.restrict referenceTriangleSet)) = _
      rw [integral_finsetSum]
      · apply Finset.sum_congr rfl
        intro i hi
        rw [integral_finsetSum]
        · apply Finset.sum_congr rfl
          intro j hj
          have hcont : Continuous (fun z : ℝ × ℝ =>
              v i * v j * rt1VarCrossIntegrand a00 a01 a10 a11
                (rt1BasisVec i) (rt1BasisVec j) z) :=
            (continuous_rt1VarCrossIntegrand a00 a01 a10 a11 h00 h01 h10 h11
              (rt1BasisVec i) (rt1BasisVec j)).const_mul (v i * v j)
          rw [integral_const_mul]
        · intro j hj
          exact (hCrossInt i j).const_mul (v i * v j)
      · intro i hi
        refine integrable_finset_sum (μ := volume.restrict referenceTriangleSet)
          Finset.univ (f := fun j z => v i * v j *
            rt1VarCrossIntegrand a00 a01 a10 a11
              (rt1BasisVec i) (rt1BasisVec j) z) ?_
        intro j hj
        exact (hCrossInt i j).const_mul (v i * v j)
    have hpos := rt1VarEnergy_pos a00 a01 a10 a11 h00 h01 h10 h11 hα hcoer hv
    rw [hEq] at hpos
    simpa [dotProduct, Matrix.mulVec, rt1VarMassMatrix, Finset.mul_sum,
      Finset.sum_mul, mul_assoc, mul_comm, mul_left_comm] using hpos

end HOFVM.PFRTTri

-- 红灯断言：应仅标准三公理（propext, Classical.choice, Quot.sound），无 sorryAx
#print axioms HOFVM.PFRTTri.rt1VarMassMatrix_quadPosDef
#print axioms HOFVM.PFRTTri.rt1VarEnergy_pos
