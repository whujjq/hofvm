/-
Copyright (c) 2026 Jage. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Integration over finite a.e. partitions

A finite family of measurable sets with pairwise null intersections integrates a
function over the union as the sum of its integrals over the pieces.
-/

namespace HOFVM.PFRTTri

open MeasureTheory
open scoped BigOperators

lemma integrableOn_iUnion_finset {ι X : Type*} [MeasurableSpace X] [DecidableEq ι]
    (t : Finset ι) {s : ι → Set X} {f : X → ℝ} {μ : Measure X}
    (h : ∀ i ∈ t, IntegrableOn f (s i) μ) :
    IntegrableOn f (⋃ i ∈ t, s i) μ := by
  induction t using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
      rw [Finset.set_biUnion_insert]
      exact (h a (by simp)).union
        (ih (fun i hi => h i (by simp [hi])))

lemma setIntegral_iUnion_eq_sum_of_pairwise_null
    {ι X : Type*} [Fintype ι] [DecidableEq ι] [MeasurableSpace X]
    {μ : Measure X} {s : ι → Set X} {f : X → ℝ}
    (hmeas : ∀ i, MeasurableSet (s i))
    (hpair : ∀ i j, i ≠ j → μ (s i ∩ s j) = 0)
    (hint : ∀ i, IntegrableOn f (s i) μ) :
    (∫ x in ⋃ i, s i, f x ∂μ) = ∑ i, ∫ x in s i, f x ∂μ := by
  have hfi : IntegrableOn f (⋃ i, s i) μ := by
    have h := integrableOn_iUnion_finset (μ := μ) (t := Finset.univ)
      (s := s) (f := f) (fun i _ => hint i)
    simpa using h
  have hd : Pairwise (fun i j => AEDisjoint μ (s i) (s j)) := by
    intro i j hij
    exact hpair i j hij
  have h := integral_iUnion_ae (μ := μ) (f := f)
    (fun i => (hmeas i).nullMeasurableSet) hd hfi
  rw [h]
  exact tsum_fintype (fun i => ∫ x in s i, f x ∂μ)

lemma integrable_finset_sum {ι X E : Type*} [MeasurableSpace X] [DecidableEq ι]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (s : Finset ι) {f : ι → X → E} {μ : Measure X}
    (h : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun x => ∑ i ∈ s, f i x) μ := by
  induction s using Finset.induction_on with
  | empty => simpa using integrable_zero E μ
  | insert a s ha ih =>
      simp only [Finset.sum_insert ha]
      exact (h a (by simp)).add (ih (fun i hi => h i (by simp [hi])))

lemma setIntegral_piecewise_sum_eq_sum
    {ι X : Type*} [Fintype ι] [DecidableEq ι] [MeasurableSpace X]
    {μ : Measure X} {U : Set X} {s : ι → Set X} {e : ι → X → ℝ}
    (hsub : ∀ i, s i ⊆ U)
    (hmeas : ∀ i, MeasurableSet (s i))
    (hint : ∀ i, IntegrableOn ((s i).indicator (e i)) U μ) :
    (∫ x in U, (∑ i, (s i).indicator (e i) x) ∂μ)
      = ∑ i, ∫ x in s i, e i x ∂μ := by
  have hIndicator : ∀ i, IntegrableOn ((s i).indicator (e i)) U μ := hint
  have hsum : IntegrableOn (fun x => ∑ i, (s i).indicator (e i) x) U μ := by
    exact integrable_finset_sum (μ := μ.restrict U) (Finset.univ)
      (f := fun i x => (s i).indicator (e i) x)
      (fun i _ => hIndicator i)
  rw [integral_finsetSum Finset.univ
    (f := fun i x => (s i).indicator (e i) x)
    (fun i _ => hIndicator i)]
  apply Finset.sum_congr rfl
  intro i hi
  rw [setIntegral_indicator (hmeas i)]
  rw [Set.inter_eq_right.mpr (hsub i)]

end HOFVM.PFRTTri

-- 红灯断言：应仅标准三公理（propext, Classical.choice, Quot.sound），无 sorryAx
#print axioms HOFVM.PFRTTri.setIntegral_piecewise_sum_eq_sum
#print axioms HOFVM.PFRTTri.setIntegral_iUnion_eq_sum_of_pairwise_null
