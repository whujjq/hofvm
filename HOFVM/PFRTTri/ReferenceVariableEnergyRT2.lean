/-
Copyright (c) 2026 Jage. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import HOFVM.PFRTTri.ReferenceRT2EnergyMeasure
import HOFVM.PFRTTri.ReferenceTriangleVolume
import HOFVM.PFRTTri.ReferenceFinitePartition

/-!
# Variable-coefficient reference RT2 energy positivity
-/

namespace HOFVM.PFRTTri

open MvPolynomial
open MeasureTheory
open scoped BigOperators

noncomputable def rt2EvalX (v : Fin 15 → ℝ) (x : Fin 2 → ℝ) : ℝ :=
  MvPolynomial.eval (fun j : Fin 2 => x j) (scalarPoly3 (rt2XVec v))

noncomputable def rt2EvalY (v : Fin 15 → ℝ) (x : Fin 2 → ℝ) : ℝ :=
  MvPolynomial.eval (fun j : Fin 2 => x j) (scalarPoly3 (rt2YVec v))

lemma continuous_rt2EvalX (v : Fin 15 → ℝ) : Continuous (rt2EvalX v) := by
  unfold rt2EvalX
  simpa using (MvPolynomial.continuous_eval
    (p := scalarPoly3 (rt2XVec v)))

lemma continuous_rt2EvalY (v : Fin 15 → ℝ) : Continuous (rt2EvalY v) := by
  unfold rt2EvalY
  simpa using (MvPolynomial.continuous_eval
    (p := scalarPoly3 (rt2YVec v)))

noncomputable def rt2VarIntegrand
    (a00 a01 a10 a11 : (Fin 2 → ℝ) → ℝ) (v : Fin 15 → ℝ) (x : Fin 2 → ℝ) : ℝ :=
  a00 x * (rt2EvalX v x) ^ 2
    + a01 x * (rt2EvalX v x) * (rt2EvalY v x)
    + a10 x * (rt2EvalY v x) * (rt2EvalX v x)
    + a11 x * (rt2EvalY v x) ^ 2

noncomputable def rt2VarEnergy
    (a00 a01 a10 a11 : (Fin 2 → ℝ) → ℝ) (v : Fin 15 → ℝ) : ℝ :=
  ∫ x in referenceTriangleSetFin, rt2VarIntegrand a00 a01 a10 a11 v x ∂volume

theorem rt2VarEnergy_pos
    (a00 a01 a10 a11 : (Fin 2 → ℝ) → ℝ)
    (h00 : Continuous a00) (h01 : Continuous a01)
    (h10 : Continuous a10) (h11 : Continuous a11)
    {α : ℝ} (hα : 0 < α)
    (hcoer : ∀ x ∈ referenceTriangleSetFin, ∀ w : Fin 2 → ℝ,
      α * (w 0 ^ 2 + w 1 ^ 2)
        ≤ a00 x * w 0 ^ 2 + a01 x * w 0 * w 1
          + a10 x * w 1 * w 0 + a11 x * w 1 ^ 2)
    {v : Fin 15 → ℝ} (hv : v ≠ 0) :
    0 < rt2VarEnergy a00 a01 a10 a11 v := by
  let q0 : (Fin 2 → ℝ) → ℝ := rt2EvalX v
  let q1 : (Fin 2 → ℝ) → ℝ := rt2EvalY v
  have hq0 : Continuous q0 := continuous_rt2EvalX v
  have hq1 : Continuous q1 := continuous_rt2EvalY v
  have hlow_cont : Continuous (fun x : Fin 2 → ℝ => α * (q0 x ^ 2 + q1 x ^ 2)) := by
    fun_prop
  have hhigh_cont' : Continuous (fun x : Fin 2 → ℝ =>
      a00 x * q0 x ^ 2 + a01 x * q0 x * q1 x
        + a10 x * q1 x * q0 x + a11 x * q1 x ^ 2) := by
    fun_prop
  have hfun : rt2VarIntegrand a00 a01 a10 a11 v = fun x : Fin 2 → ℝ =>
      a00 x * q0 x ^ 2 + a01 x * q0 x * q1 x
        + a10 x * q1 x * q0 x + a11 x * q1 x ^ 2 := by
    funext x
    simp [rt2VarIntegrand, q0, q1]
  have hhigh_cont : Continuous (rt2VarIntegrand a00 a01 a10 a11 v) := by
    rw [hfun]
    exact hhigh_cont'
  have hlow_int : IntegrableOn (fun x : Fin 2 → ℝ => α * (q0 x ^ 2 + q1 x ^ 2))
      referenceTriangleSetFin volume :=
    hlow_cont.continuousOn.integrableOn_compact referenceTriangleSetFin_isCompact
  have hhigh_int : IntegrableOn (rt2VarIntegrand a00 a01 a10 a11 v)
      referenceTriangleSetFin volume :=
    hhigh_cont.continuousOn.integrableOn_compact referenceTriangleSetFin_isCompact
  have hmono : (∫ x in referenceTriangleSetFin,
        α * (q0 x ^ 2 + q1 x ^ 2) ∂volume)
      ≤ rt2VarEnergy a00 a01 a10 a11 v := by
    apply setIntegral_mono_on hlow_int hhigh_int referenceTriangleSetFin_measurable
    intro x hx
    have h := hcoer x hx (fun j : Fin 2 => if j = 0 then q0 x else q1 x)
    simpa [Fin.sum_univ_two, rt2VarIntegrand, q0, q1] using h
  have hbase : (∫ x in referenceTriangleSetFin, q0 x ^ 2 + q1 x ^ 2 ∂volume)
      = rt2Energy 1 0 1 v := by
    rw [rt2Energy_eq_fin_integral 1 0 1 v]
    apply setIntegral_congr_fun referenceTriangleSetFin_measurable
    intro x hx
    simp [q0, q1, rt2EvalX, rt2EvalY]
  have hlow_eq : (∫ x in referenceTriangleSetFin,
        α * (q0 x ^ 2 + q1 x ^ 2) ∂volume)
      = α * rt2Energy 1 0 1 v := by
    have hconst : (∫ x in referenceTriangleSetFin,
        α * (q0 x ^ 2 + q1 x ^ 2) ∂volume)
        = α * ∫ x in referenceTriangleSetFin, q0 x ^ 2 + q1 x ^ 2 ∂volume := by
      change (∫ x : Fin 2 → ℝ, α * (q0 x ^ 2 + q1 x ^ 2)
          ∂(volume.restrict referenceTriangleSetFin))
        = α * ∫ x : Fin 2 → ℝ, q0 x ^ 2 + q1 x ^ 2
          ∂(volume.restrict referenceTriangleSetFin)
      rw [integral_const_mul]
    rw [hconst, hbase]
  have hbase_pos : 0 < rt2Energy 1 0 1 v := by
    apply rt2Energy_pos (by norm_num) (by norm_num) hv
  rw [hlow_eq] at hmono
  exact lt_of_lt_of_le (mul_pos hα hbase_pos) hmono

noncomputable def rt2BasisVec (i : Fin 15) : Fin 15 → ℝ :=
  fun j => if j = i then 1 else 0

lemma rt2XVec_eq_sum_basis (v : Fin 15 → ℝ) :
    rt2XVec v = ∑ j : Fin 15, v j • rt2XVec (rt2BasisVec j) := by
  ext i
  fin_cases i <;> simp [rt2XVec, rt2BasisVec, Finset.sum_apply]

lemma rt2YVec_eq_sum_basis (v : Fin 15 → ℝ) :
    rt2YVec v = ∑ j : Fin 15, v j • rt2YVec (rt2BasisVec j) := by
  ext i
  fin_cases i <;> simp [rt2YVec, rt2BasisVec, Finset.sum_apply]

lemma scalarPoly3_add_variable (d e : Fin 10 → ℝ) :
    scalarPoly3 (d + e) = scalarPoly3 d + scalarPoly3 e := by
  simp [scalarPoly3, add_smul, Finset.sum_add_distrib]

lemma scalarPoly3_sum_variable {ι : Type*} (s : Finset ι) (d : ι → Fin 10 → ℝ) :
    scalarPoly3 (∑ i ∈ s, d i) = ∑ i ∈ s, scalarPoly3 (d i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [scalarPoly3]
  | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha]
      simp [scalarPoly3_add_variable, ih]

lemma rt2EvalX_eq_sum (v : Fin 15 → ℝ) (x : Fin 2 → ℝ) :
    rt2EvalX v x = ∑ j : Fin 15, v j * rt2EvalX (rt2BasisVec j) x := by
  unfold rt2EvalX
  rw [rt2XVec_eq_sum_basis v, scalarPoly3_sum_variable]
  simp [scalarPoly3, map_sum, smul_eq_mul, Finset.mul_sum, mul_assoc]

lemma rt2EvalY_eq_sum (v : Fin 15 → ℝ) (x : Fin 2 → ℝ) :
    rt2EvalY v x = ∑ j : Fin 15, v j * rt2EvalY (rt2BasisVec j) x := by
  unfold rt2EvalY
  rw [rt2YVec_eq_sum_basis v, scalarPoly3_sum_variable]
  simp [scalarPoly3, map_sum, smul_eq_mul, Finset.mul_sum, mul_assoc]

noncomputable def rt2VarCrossIntegrand
    (a00 a01 a10 a11 : (Fin 2 → ℝ) → ℝ) (v w : Fin 15 → ℝ) (x : Fin 2 → ℝ) : ℝ :=
  a00 x * rt2EvalX v x * rt2EvalX w x
    + a01 x * rt2EvalX v x * rt2EvalY w x
    + a10 x * rt2EvalY v x * rt2EvalX w x
    + a11 x * rt2EvalY v x * rt2EvalY w x

noncomputable def rt2VarMassMatrix
    (a00 a01 a10 a11 : (Fin 2 → ℝ) → ℝ) : Matrix (Fin 15) (Fin 15) ℝ :=
  fun i j => ∫ x in referenceTriangleSetFin,
    rt2VarCrossIntegrand a00 a01 a10 a11 (rt2BasisVec i) (rt2BasisVec j) x ∂volume

lemma continuous_rt2VarCrossIntegrand
    (a00 a01 a10 a11 : (Fin 2 → ℝ) → ℝ)
    (h00 : Continuous a00) (h01 : Continuous a01)
    (h10 : Continuous a10) (h11 : Continuous a11)
    (v w : Fin 15 → ℝ) :
    Continuous (rt2VarCrossIntegrand a00 a01 a10 a11 v w) := by
  have hv0 : Continuous (rt2EvalX v) := continuous_rt2EvalX v
  have hv1 : Continuous (rt2EvalY v) := continuous_rt2EvalY v
  have hw0 : Continuous (rt2EvalX w) := continuous_rt2EvalX w
  have hw1 : Continuous (rt2EvalY w) := continuous_rt2EvalY w
  unfold rt2VarCrossIntegrand
  fun_prop

theorem rt2VarMassMatrix_quadPosDef
    (a00 a01 a10 a11 : (Fin 2 → ℝ) → ℝ)
    (h00 : Continuous a00) (h01 : Continuous a01)
    (h10 : Continuous a10) (h11 : Continuous a11)
    (hsym : a01 = a10)
    {α : ℝ} (hα : 0 < α)
    (hcoer : ∀ x ∈ referenceTriangleSetFin, ∀ w : Fin 2 → ℝ,
      α * (w 0 ^ 2 + w 1 ^ 2)
        ≤ a00 x * w 0 ^ 2 + a01 x * w 0 * w 1
          + a10 x * w 1 * w 0 + a11 x * w 1 ^ 2) :
    QuadPosDef (rt2VarMassMatrix a00 a01 a10 a11) := by
  refine ⟨?_, ?_⟩
  · ext i j
    simp only [Matrix.transpose_apply, rt2VarMassMatrix]
    rw [hsym]
    apply setIntegral_congr_fun referenceTriangleSetFin_measurable
    intro x hx
    simp [rt2VarCrossIntegrand]
    ring
  · intro v hv
    have hpoint : ∀ x : Fin 2 → ℝ, rt2VarIntegrand a00 a01 a10 a11 v x =
        ∑ i : Fin 15, ∑ j : Fin 15, v i * v j *
          rt2VarCrossIntegrand a00 a01 a10 a11 (rt2BasisVec i) (rt2BasisVec j) x := by
      intro x
      have hstep : rt2VarIntegrand a00 a01 a10 a11 v x =
          a00 x * ((∑ i : Fin 15, v i * rt2EvalX (rt2BasisVec i) x) *
              (∑ j : Fin 15, v j * rt2EvalX (rt2BasisVec j) x))
            + a01 x * ((∑ i : Fin 15, v i * rt2EvalX (rt2BasisVec i) x) *
              (∑ j : Fin 15, v j * rt2EvalY (rt2BasisVec j) x))
            + a10 x * ((∑ i : Fin 15, v i * rt2EvalY (rt2BasisVec i) x) *
              (∑ j : Fin 15, v j * rt2EvalX (rt2BasisVec j) x))
            + a11 x * ((∑ i : Fin 15, v i * rt2EvalY (rt2BasisVec i) x) *
              (∑ j : Fin 15, v j * rt2EvalY (rt2BasisVec j) x)) := by
        rw [rt2VarIntegrand, rt2EvalX_eq_sum, rt2EvalY_eq_sum]
        ring
      rw [hstep]
      simp only [Fintype.sum_mul_sum, rt2VarCrossIntegrand]
      simp only [Finset.mul_sum]
      repeat rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro i hi
      simp_rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro j hj
      ring
    have hCrossInt : ∀ i j : Fin 15,
        IntegrableOn (rt2VarCrossIntegrand a00 a01 a10 a11
          (rt2BasisVec i) (rt2BasisVec j)) referenceTriangleSetFin volume := by
      intro i j
      exact (continuous_rt2VarCrossIntegrand a00 a01 a10 a11 h00 h01 h10 h11
        (rt2BasisVec i) (rt2BasisVec j)).continuousOn.integrableOn_compact
          referenceTriangleSetFin_isCompact
    have hEq : rt2VarEnergy a00 a01 a10 a11 v =
        ∑ i : Fin 15, ∑ j : Fin 15, v i * v j *
          (∫ x in referenceTriangleSetFin,
            rt2VarCrossIntegrand a00 a01 a10 a11
              (rt2BasisVec i) (rt2BasisVec j) x ∂volume) := by
      unfold rt2VarEnergy
      rw [show (∫ x in referenceTriangleSetFin,
          rt2VarIntegrand a00 a01 a10 a11 v x ∂volume)
          = ∫ x in referenceTriangleSetFin,
              (∑ i : Fin 15, ∑ j : Fin 15, v i * v j *
                rt2VarCrossIntegrand a00 a01 a10 a11
                  (rt2BasisVec i) (rt2BasisVec j) x) ∂volume from
            setIntegral_congr_fun referenceTriangleSetFin_measurable
              (fun x hx => hpoint x)]
      rw [integral_finsetSum]
      · apply Finset.sum_congr rfl
        intro i hi
        rw [integral_finsetSum]
        · apply Finset.sum_congr rfl
          intro j hj
          rw [integral_const_mul]
        · intro j hj
          exact (hCrossInt i j).const_mul (v i * v j)
      · intro i hi
        refine integrable_finset_sum (μ := volume.restrict referenceTriangleSetFin)
          Finset.univ (f := fun j x => v i * v j *
            rt2VarCrossIntegrand a00 a01 a10 a11
              (rt2BasisVec i) (rt2BasisVec j) x) ?_
        intro j hj
        exact (hCrossInt i j).const_mul (v i * v j)
    have hpos := rt2VarEnergy_pos a00 a01 a10 a11 h00 h01 h10 h11 hα hcoer hv
    rw [hEq] at hpos
    simpa [dotProduct, Matrix.mulVec, rt2VarMassMatrix, Finset.mul_sum,
      Finset.sum_mul, mul_assoc, mul_comm, mul_left_comm] using hpos

end HOFVM.PFRTTri

-- 红灯断言：应仅标准三公理（propext, Classical.choice, Quot.sound），无 sorryAx
#print axioms HOFVM.PFRTTri.rt2VarMassMatrix_quadPosDef
#print axioms HOFVM.PFRTTri.rt2VarEnergy_pos
