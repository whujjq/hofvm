/-
Copyright (c) 2026 Jage. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import HOFVM.PFRTTri.ReferenceEvalIntegral
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Topology.Algebra.MvPolynomial

/-!
# Two-dimensional Lebesgue integral over the reference triangle

For every real scalar polynomial, the iterated `intervalIntegral` is the
two-dimensional Lebesgue integral over the reference triangle in `ℝ × ℝ`,
with respect to the product of the two one-dimensional Lebesgue measures.
-/

namespace HOFVM.PFRTTri

open MeasureTheory
open scoped BigOperators

noncomputable def referenceTriangleSet : Set (ℝ × ℝ) :=
  {z | 0 ≤ z.1 ∧ z.1 ≤ 1 ∧ 0 ≤ z.2 ∧ z.2 ≤ 1 - z.1}

lemma referenceTriangleSet_subset_rectangle :
    referenceTriangleSet ⊆
      Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1 := by
  intro z hz
  rcases hz with ⟨hx0, hx1, hy0, hy1⟩
  refine ⟨⟨hx0, hx1⟩, ⟨hy0, ?_⟩⟩
  linarith

lemma referenceTriangleSet_isClosed :
    IsClosed referenceTriangleSet := by
  have h1 : IsClosed {z : ℝ × ℝ | 0 ≤ z.1} :=
    isClosed_le continuous_const continuous_fst
  have h2 : IsClosed {z : ℝ × ℝ | z.1 ≤ 1} :=
    isClosed_le continuous_fst continuous_const
  have h3 : IsClosed {z : ℝ × ℝ | 0 ≤ z.2} :=
    isClosed_le continuous_const continuous_snd
  have h4 : IsClosed {z : ℝ × ℝ | z.2 ≤ 1 - z.1} :=
    isClosed_le continuous_snd (continuous_const.sub continuous_fst)
  have heq : referenceTriangleSet =
      {z : ℝ × ℝ | 0 ≤ z.1} ∩ {z | z.1 ≤ 1} ∩
        {z | 0 ≤ z.2} ∩ {z | z.2 ≤ 1 - z.1} := by
    ext z
    simp [referenceTriangleSet, and_assoc]
  rw [heq]
  exact h1.inter h2 |>.inter h3 |>.inter h4

lemma referenceTriangleSet_isCompact :
    IsCompact referenceTriangleSet := by
  have hrect : IsCompact
      (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1) :=
    isCompact_Icc.prod isCompact_Icc
  exact hrect.of_isClosed_subset referenceTriangleSet_isClosed
    referenceTriangleSet_subset_rectangle

lemma eval_continuous_in_pair (p : R2PolyR) :
    Continuous fun z : ℝ × ℝ =>
      MvPolynomial.eval
        (fun j : Fin 2 => if j = 0 then z.1 else z.2) p := by
  have hcoord : Continuous fun z : ℝ × ℝ =>
      (fun j : Fin 2 => if j = 0 then z.1 else z.2) := by
    apply continuous_pi
    intro j
    fin_cases j <;> simp [continuous_fst, continuous_snd]
  exact (MvPolynomial.continuous_eval p).comp hcoord

set_option maxHeartbeats 400000 in
theorem eval_integral_referenceTriangleSet (p : R2PolyR) :
    (∫ z in referenceTriangleSet,
      MvPolynomial.eval (fun j : Fin 2 => if j = 0 then z.1 else z.2) p
        ∂(volume.prod volume))
      = iteratedEvalIntegral p := by
  let f : ℝ × ℝ → ℝ := fun z =>
    MvPolynomial.eval (fun j : Fin 2 => if j = 0 then z.1 else z.2) p
  let R : Set (ℝ × ℝ) :=
    Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1
  let T : Set (ℝ × ℝ) := referenceTriangleSet
  have hTmeas : MeasurableSet T := referenceTriangleSet_isClosed.measurableSet
  have hTsub : T ⊆ R := referenceTriangleSet_subset_rectangle
  have hf_cont : Continuous f := eval_continuous_in_pair p
  have hfT : IntegrableOn f T (volume.prod volume) :=
    hf_cont.continuousOn.integrableOn_compact referenceTriangleSet_isCompact
  have hFint : IntegrableOn (T.indicator f) R (volume.prod volume) :=
    (hfT.integrable_indicator hTmeas).integrableOn
  have hprod := setIntegral_prod (μ := volume) (ν := volume)
    (f := T.indicator f) (s := Set.Icc (0 : ℝ) 1) (t := Set.Icc (0 : ℝ) 1)
    (by simpa [R] using hFint)
  have hL : (∫ z in R, T.indicator f z ∂(volume.prod volume))
      = ∫ z in T, f z ∂(volume.prod volume) := by
    rw [setIntegral_indicator hTmeas]
    rw [Set.inter_eq_right.mpr hTsub]
  rw [← hL, hprod]
  have hinner : ∀ x ∈ Set.Icc (0 : ℝ) 1,
      (∫ y in Set.Icc (0 : ℝ) 1, T.indicator f (x, y) ∂volume)
        = ∫ y in Set.Icc (0 : ℝ) (1 - x), f (x, y) ∂volume := by
    intro x hx
    have hx' : 0 ≤ x ∧ x ≤ 1 := hx
    have hfun : (fun y : ℝ => T.indicator f (x, y)) =
        (Set.Icc (0 : ℝ) (1 - x)).indicator (fun y => f (x, y)) := by
      funext y
      by_cases hy : y ∈ Set.Icc (0 : ℝ) (1 - x)
      · have hmem : (x, y) ∈ T := by
          simp [T, referenceTriangleSet, hx'.1, hx'.2, hy.1, hy.2]
        simp [hmem, hy]
      · have hnot : (x, y) ∉ T := by
          intro hm
          have hy' : 0 ≤ y ∧ y ≤ 1 - x := by
            simpa [T, referenceTriangleSet, hx'.1, hx'.2] using hm
          exact hy hy'
        simp [hnot, hy]
    rw [hfun, setIntegral_indicator measurableSet_Icc]
    have hinter : Set.Icc (0 : ℝ) 1 ∩ Set.Icc (0 : ℝ) (1 - x)
        = Set.Icc (0 : ℝ) (1 - x) := by
      apply Set.inter_eq_right.mpr
      intro y hy
      refine ⟨hy.1, ?_⟩
      have : y ≤ 1 - x := hy.2
      linarith [hx'.1]
    rw [hinter]
  rw [setIntegral_congr_fun measurableSet_Icc
    (fun x hx => hinner x hx)]
  have hinner_ioc : (∫ x in Set.Icc (0 : ℝ) 1,
      ∫ y in Set.Icc (0 : ℝ) (1 - x), f (x, y) ∂volume ∂volume)
      = ∫ x in Set.Icc (0 : ℝ) 1,
          ∫ y in Set.Ioc (0 : ℝ) (1 - x), f (x, y) ∂volume ∂volume := by
    apply setIntegral_congr_fun measurableSet_Icc
    intro x hx
    exact integral_Icc_eq_integral_Ioc
  rw [hinner_ioc]
  rw [integral_Icc_eq_integral_Ioc
    (f := fun x : ℝ => ∫ y in Set.Ioc (0 : ℝ) (1 - x), f (x, y) ∂volume)]
  unfold iteratedEvalIntegral
  rw [← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
  apply intervalIntegral.integral_congr
  intro x hx
  have hxIcc : x ∈ Set.Icc (0 : ℝ) 1 := by
    simpa [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] using hx
  change (∫ y in Set.Ioc (0 : ℝ) (1 - x), f (x, y))
      = ∫ y in (0 : ℝ)..(1 - x), f (x, y)
  rw [intervalIntegral.integral_of_le (by linarith [hxIcc.2])]

theorem eval_integral_referenceTriangleSet_triIntegralR (p : R2PolyR) :
    (∫ z in referenceTriangleSet,
      MvPolynomial.eval (fun j : Fin 2 => if j = 0 then z.1 else z.2) p
        ∂(volume.prod volume))
      = triIntegralR p := by
  rw [eval_integral_referenceTriangleSet p, iteratedEvalIntegral_eq p]

theorem eval_integral_referenceTriangleSet_volume (p : R2PolyR) :
    (∫ z in referenceTriangleSet,
      MvPolynomial.eval (fun j : Fin 2 => if j = 0 then z.1 else z.2) p
        ∂volume)
      = triIntegralR p := by
  rw [Measure.volume_eq_prod, eval_integral_referenceTriangleSet p,
    iteratedEvalIntegral_eq p]

theorem vec_sq_eval_integral_referenceTriangleSet_volume
    (q : R2PolyR × R2PolyR) :
    (∫ z in referenceTriangleSet,
      (MvPolynomial.eval (fun j : Fin 2 => if j = 0 then z.1 else z.2) q.1) ^ 2
        + (MvPolynomial.eval
            (fun j : Fin 2 => if j = 0 then z.1 else z.2) q.2) ^ 2
        ∂volume)
      = triIntegralR (q.1 * q.1 + q.2 * q.2) := by
  have h := eval_integral_referenceTriangleSet_volume (q.1 * q.1 + q.2 * q.2)
  have hfun : (fun z : ℝ × ℝ =>
      MvPolynomial.eval (fun j : Fin 2 => if j = 0 then z.1 else z.2)
        (q.1 * q.1 + q.2 * q.2)) =
      fun z : ℝ × ℝ =>
        (MvPolynomial.eval (fun j : Fin 2 => if j = 0 then z.1 else z.2)
          q.1) ^ 2
        + (MvPolynomial.eval (fun j : Fin 2 => if j = 0 then z.1 else z.2)
          q.2) ^ 2 := by
    funext z
    simp [MvPolynomial.eval_add, MvPolynomial.eval_mul]
    ring
  rwa [hfun] at h

end HOFVM.PFRTTri

-- 红灯断言：应仅标准三公理（propext, Classical.choice, Quot.sound），无 sorryAx
#print axioms HOFVM.PFRTTri.eval_integral_referenceTriangleSet
#print axioms HOFVM.PFRTTri.eval_integral_referenceTriangleSet_triIntegralR
#print axioms HOFVM.PFRTTri.eval_integral_referenceTriangleSet_volume
#print axioms HOFVM.PFRTTri.vec_sq_eval_integral_referenceTriangleSet_volume
