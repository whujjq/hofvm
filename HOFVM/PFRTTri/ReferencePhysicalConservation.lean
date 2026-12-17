/-
Copyright (c) 2026 Jage. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import HOFVM.PFRTTri.ReferencePiolaWeakDivergence
import HOFVM.PFRTTri.ReferenceMeasureConservation
import HOFVM.PFRTTri.FinitePatchConservation
import Mathlib.Tactic

/-!
# Physical local conservation under the affine Piola map

For reference `RT_1`/`RT_2` fields with rational coefficients, the integral of
the physical divergence of the Piola-transported flux equals the sum of the
actual reference face moments.
-/

namespace HOFVM.PFRTTri

open MvPolynomial
open MeasureTheory
open scoped BigOperators

noncomputable def realVec (q : VecPoly) : Fin 2 → R2PolyR :=
  fun l => mapRatToReal (if l = 0 then q.1 else q.2)

lemma mapRatToReal_pderiv (q : R2Poly) (i : Fin 2) :
    MvPolynomial.pderiv i (mapRatToReal q) =
      mapRatToReal (MvPolynomial.pderiv i q) := by
  simpa [mapRatToReal] using
    (MvPolynomial.pderiv_map (φ := algebraMap ℚ ℝ) (f := q) (i := i))

lemma divVec_realVec (q : VecPoly) :
    divVec (realVec q) = mapRatToReal (divRT1 q) := by
  simp [divVec, realVec, divRT1, mapRatToReal_pderiv, Fin.sum_univ_two]

lemma divVec_realVecRT2 (q : VecPoly) :
    divVec (realVec q) = mapRatToReal (divRT2 q) := by
  simp [divVec, realVec, divRT2, mapRatToReal_pderiv, Fin.sum_univ_two]

lemma piolaPressure_one
    (J : Matrix (Fin 2) (Fin 2) ℝ) (v : Fin 2 → ℝ) (hdet : J.det ≠ 0) :
    piolaPressure J v hdet (1 : R2PolyR) = 1 := by
  apply affinePullback_injective J v hdet
  rw [affinePullback_piolaPressure]
  simp [affinePullback]

theorem physical_local_flux_balanceRT1
    (J : Matrix (Fin 2) (Fin 2) ℝ) (v : Fin 2 → ℝ)
    (hpos : 0 < J.det) (c : Fin 8 → ℚ) :
    (∫ y in affineMapFin J v '' referenceTriangleSetFin,
      MvPolynomial.eval (fun j : Fin 2 => y j)
        (divVec (piolaFlux J v (ne_of_gt hpos)
          (realVec (basisLin c))))) =
      ∑ edge : Fin 3, actualFaceMoment edge 0 (basisLin c) := by
  let qref : Fin 2 → R2PolyR := realVec (basisLin c)
  have hp1 : piolaPressure J v (ne_of_gt hpos) (1 : R2PolyR) = 1 :=
    piolaPressure_one J v (ne_of_gt hpos)
  have hweak := piola_weak_divergence_transport_eq J v hpos qref (1 : R2PolyR)
  have hweak' : (∫ y in affineMapFin J v '' referenceTriangleSetFin,
        MvPolynomial.eval (fun j : Fin 2 => y j)
          (divVec (piolaFlux J v (ne_of_gt hpos) qref)))
      = ∫ x in referenceTriangleSetFin,
          MvPolynomial.eval (fun j : Fin 2 => x j) (divVec qref) := by
    rw [hp1] at hweak
    simpa using hweak
  have hdiv : divVec qref = mapRatToReal (divRT1 (basisLin c)) :=
    divVec_realVec (basisLin c)
  calc
    (∫ y in affineMapFin J v '' referenceTriangleSetFin,
        MvPolynomial.eval (fun j : Fin 2 => y j)
          (divVec (piolaFlux J v (ne_of_gt hpos) (realVec (basisLin c)))))
        = ∫ x in referenceTriangleSetFin,
            MvPolynomial.eval (fun j : Fin 2 => x j) (divVec qref) := hweak'
    _ = triIntegralR (mapRatToReal (divRT1 (basisLin c))) := by
          rw [hdiv, eval_integral_referenceTriangleSetFin]
    _ = (triIntegral (divRT1 (basisLin c)) : ℝ) :=
          triIntegralR_mapRatToReal (divRT1 (basisLin c))
    _ = ∑ edge : Fin 3, actualFaceMoment edge 0 (basisLin c) := by
          rw [← triIntegralR_mapRatToReal (divRT1 (basisLin c))]
          have hbal := actual_local_flux_balanceRT1_volume c
          rw [eval_integral_referenceTriangleSet_volume] at hbal
          exact hbal

theorem physical_local_flux_balanceRT2
    (J : Matrix (Fin 2) (Fin 2) ℝ) (v : Fin 2 → ℝ)
    (hpos : 0 < J.det) (c : Fin 15 → ℚ) :
    (∫ y in affineMapFin J v '' referenceTriangleSetFin,
      MvPolynomial.eval (fun j : Fin 2 => y j)
        (divVec (piolaFlux J v (ne_of_gt hpos)
          (realVec (basisLinRT2 c))))) =
      ∑ edge : Fin 3, actualFaceMomentRT2 edge 0 (basisLinRT2 c) := by
  let qref : Fin 2 → R2PolyR := realVec (basisLinRT2 c)
  have hp1 : piolaPressure J v (ne_of_gt hpos) (1 : R2PolyR) = 1 :=
    piolaPressure_one J v (ne_of_gt hpos)
  have hweak := piola_weak_divergence_transport_eq J v hpos qref (1 : R2PolyR)
  have hweak' : (∫ y in affineMapFin J v '' referenceTriangleSetFin,
        MvPolynomial.eval (fun j : Fin 2 => y j)
          (divVec (piolaFlux J v (ne_of_gt hpos) qref)))
      = ∫ x in referenceTriangleSetFin,
          MvPolynomial.eval (fun j : Fin 2 => x j) (divVec qref) := by
    rw [hp1] at hweak
    simpa using hweak
  have hdiv : divVec qref = mapRatToReal (divRT2 (basisLinRT2 c)) :=
    divVec_realVecRT2 (basisLinRT2 c)
  calc
    (∫ y in affineMapFin J v '' referenceTriangleSetFin,
        MvPolynomial.eval (fun j : Fin 2 => y j)
          (divVec (piolaFlux J v (ne_of_gt hpos) (realVec (basisLinRT2 c)))))
        = ∫ x in referenceTriangleSetFin,
            MvPolynomial.eval (fun j : Fin 2 => x j) (divVec qref) := hweak'
    _ = triIntegralR (mapRatToReal (divRT2 (basisLinRT2 c))) := by
          rw [hdiv, eval_integral_referenceTriangleSetFin]
    _ = (triIntegral (divRT2 (basisLinRT2 c)) : ℝ) :=
          triIntegralR_mapRatToReal (divRT2 (basisLinRT2 c))
    _ = ∑ edge : Fin 3, actualFaceMomentRT2 edge 0 (basisLinRT2 c) := by
          rw [← triIntegralR_mapRatToReal (divRT2 (basisLinRT2 c))]
          have hbal := actual_local_flux_balanceRT2_volume c
          rw [eval_integral_referenceTriangleSet_volume] at hbal
          exact hbal

theorem finite_patch_physical_measure_balanceRT1 {Cell : Type*} [Fintype Cell]
    (J : Cell → Matrix (Fin 2) (Fin 2) ℝ) (v : Cell → Fin 2 → ℝ)
    (hpos : ∀ c, 0 < (J c).det) (coeff : Cell → Fin 8 → ℚ)
    (boundary : Finset (Cell × Fin 3))
    (mate : Cell × Fin 3 → Cell × Fin 3)
    (hboundary : ∀ x, x ∈ boundary ↔ mate x = x)
    (hmate : ∀ x, mate (mate x) = x)
    (hanti : ∀ x, x ∉ boundary →
      actualFaceMoment (mate x).2 0 (basisLin (coeff (mate x).1))
        = - actualFaceMoment x.2 0 (basisLin (coeff x.1))) :
    (∑ c : Cell,
      ∫ y in affineMapFin (J c) (v c) '' referenceTriangleSetFin,
        MvPolynomial.eval (fun j : Fin 2 => y j)
          (divVec (piolaFlux (J c) (v c) (ne_of_gt (hpos c))
            (realVec (basisLin (coeff c)))))) =
      ∑ x ∈ boundary, actualFaceMoment x.2 0 (basisLin (coeff x.1)) := by
  calc
    (∑ c : Cell,
      ∫ y in affineMapFin (J c) (v c) '' referenceTriangleSetFin,
        MvPolynomial.eval (fun j : Fin 2 => y j)
          (divVec (piolaFlux (J c) (v c) (ne_of_gt (hpos c))
            (realVec (basisLin (coeff c))))))
        = ∑ c : Cell,
            ∑ edge : Fin 3, actualFaceMoment edge 0 (basisLin (coeff c)) := by
          apply Finset.sum_congr rfl
          intro c hc
          exact physical_local_flux_balanceRT1 (J c) (v c) (hpos c) (coeff c)
    _ = ∑ c : Cell,
          ∫ z in referenceTriangleSet,
            MvPolynomial.eval (fun j : Fin 2 => if j = 0 then z.1 else z.2)
              (mapRatToReal (divRT1 (basisLin (coeff c)))) ∂volume := by
          apply Finset.sum_congr rfl
          intro c hc
          exact (actual_local_flux_balanceRT1_volume (coeff c)).symm
    _ = ∑ x ∈ boundary, actualFaceMoment x.2 0 (basisLin (coeff x.1)) :=
          finite_patch_measure_balanceRT1 coeff boundary mate hboundary hmate hanti

theorem finite_patch_physical_measure_balanceRT2 {Cell : Type*} [Fintype Cell]
    (J : Cell → Matrix (Fin 2) (Fin 2) ℝ) (v : Cell → Fin 2 → ℝ)
    (hpos : ∀ c, 0 < (J c).det) (coeff : Cell → Fin 15 → ℚ)
    (boundary : Finset (Cell × Fin 3))
    (mate : Cell × Fin 3 → Cell × Fin 3)
    (hboundary : ∀ x, x ∈ boundary ↔ mate x = x)
    (hmate : ∀ x, mate (mate x) = x)
    (hanti : ∀ x, x ∉ boundary →
      actualFaceMomentRT2 (mate x).2 0 (basisLinRT2 (coeff (mate x).1))
        = - actualFaceMomentRT2 x.2 0 (basisLinRT2 (coeff x.1))) :
    (∑ c : Cell,
      ∫ y in affineMapFin (J c) (v c) '' referenceTriangleSetFin,
        MvPolynomial.eval (fun j : Fin 2 => y j)
          (divVec (piolaFlux (J c) (v c) (ne_of_gt (hpos c))
            (realVec (basisLinRT2 (coeff c)))))) =
      ∑ x ∈ boundary, actualFaceMomentRT2 x.2 0 (basisLinRT2 (coeff x.1)) := by
  calc
    (∑ c : Cell,
      ∫ y in affineMapFin (J c) (v c) '' referenceTriangleSetFin,
        MvPolynomial.eval (fun j : Fin 2 => y j)
          (divVec (piolaFlux (J c) (v c) (ne_of_gt (hpos c))
            (realVec (basisLinRT2 (coeff c))))))
        = ∑ c : Cell,
            ∑ edge : Fin 3, actualFaceMomentRT2 edge 0 (basisLinRT2 (coeff c)) := by
          apply Finset.sum_congr rfl
          intro c hc
          exact physical_local_flux_balanceRT2 (J c) (v c) (hpos c) (coeff c)
    _ = ∑ c : Cell,
          ∫ z in referenceTriangleSet,
            MvPolynomial.eval (fun j : Fin 2 => if j = 0 then z.1 else z.2)
              (mapRatToReal (divRT2 (basisLinRT2 (coeff c)))) ∂volume := by
          apply Finset.sum_congr rfl
          intro c hc
          exact (actual_local_flux_balanceRT2_volume (coeff c)).symm
    _ = ∑ x ∈ boundary, actualFaceMomentRT2 x.2 0 (basisLinRT2 (coeff x.1)) :=
          finite_patch_measure_balanceRT2 coeff boundary mate hboundary hmate hanti

theorem two_cell_physical_flux_balanceRT1
    (J : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ) (v : Fin 2 → Fin 2 → ℝ)
    (hpos : ∀ c, 0 < (J c).det) (c0 c1 : Fin 8 → ℚ)
    (hshare : actualFaceMoment 1 0 (basisLin c0)
      + actualFaceMoment 1 0 (basisLin c1) = 0) :
    (∑ c : Fin 2,
      ∫ y in affineMapFin (J c) (v c) '' referenceTriangleSetFin,
        MvPolynomial.eval (fun j : Fin 2 => y j)
          (divVec (piolaFlux (J c) (v c) (ne_of_gt (hpos c))
            (realVec (basisLin (if c = 0 then c0 else c1)))))) =
      ∑ x ∈ (Finset.univ : Finset (Fin 2 × Fin 3)).filter (fun x => x.2 ≠ 1),
        actualFaceMoment x.2 0
          (basisLin (if x.1 = 0 then c0 else c1)) := by
  let coeff : Fin 2 → Fin 8 → ℚ := fun c => if c = 0 then c0 else c1
  let boundary : Finset (Fin 2 × Fin 3) :=
    (Finset.univ : Finset (Fin 2 × Fin 3)).filter (fun x => x.2 ≠ 1)
  let mate : Fin 2 × Fin 3 → Fin 2 × Fin 3 := fun x =>
    if x.2 = 1 then (1 - x.1, 1) else x
  have hboundary : ∀ x, x ∈ boundary ↔ mate x = x := by
    intro x
    rcases x with ⟨c, f⟩
    by_cases h : f = 1
    · simp [boundary, mate, h]
      fin_cases c <;> simp
    · simp [boundary, mate, h]
  have hmate : ∀ x, mate (mate x) = x := by
    intro x
    rcases x with ⟨c, f⟩
    by_cases h : f = 1
    · fin_cases c <;> simp [mate, h]
    · simp [mate, h]
  have hanti : ∀ x, x ∉ boundary →
      actualFaceMoment (mate x).2 0 (basisLin (coeff (mate x).1))
        = - actualFaceMoment x.2 0 (basisLin (coeff x.1)) := by
    intro x hx
    rcases x with ⟨c, f⟩
    have hf : f = 1 := by
      by_contra h
      exact hx (by simp [boundary, h])
    fin_cases c <;> simp [mate, hf, coeff] <;> linarith [hshare]
  have h := finite_patch_physical_measure_balanceRT1
    (Cell := Fin 2) (fun c => J c) (fun c => v c) (fun c => hpos c)
    coeff boundary mate hboundary hmate hanti
  simpa [coeff, boundary] using h


theorem two_cell_physical_flux_balanceRT2
    (J : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ) (v : Fin 2 → Fin 2 → ℝ)
    (hpos : ∀ c, 0 < (J c).det) (c0 c1 : Fin 15 → ℚ)
    (hshare : actualFaceMomentRT2 1 0 (basisLinRT2 c0)
      + actualFaceMomentRT2 1 0 (basisLinRT2 c1) = 0) :
    (∑ c : Fin 2,
      ∫ y in affineMapFin (J c) (v c) '' referenceTriangleSetFin,
        MvPolynomial.eval (fun j : Fin 2 => y j)
          (divVec (piolaFlux (J c) (v c) (ne_of_gt (hpos c))
            (realVec (basisLinRT2 (if c = 0 then c0 else c1)))))) =
      ∑ x ∈ (Finset.univ : Finset (Fin 2 × Fin 3)).filter (fun x => x.2 ≠ 1),
        actualFaceMomentRT2 x.2 0
          (basisLinRT2 (if x.1 = 0 then c0 else c1)) := by
  let coeff : Fin 2 → Fin 15 → ℚ := fun c => if c = 0 then c0 else c1
  let boundary : Finset (Fin 2 × Fin 3) :=
    (Finset.univ : Finset (Fin 2 × Fin 3)).filter (fun x => x.2 ≠ 1)
  let mate : Fin 2 × Fin 3 → Fin 2 × Fin 3 := fun x =>
    if x.2 = 1 then (1 - x.1, 1) else x
  have hboundary : ∀ x, x ∈ boundary ↔ mate x = x := by
    intro x
    rcases x with ⟨c, f⟩
    by_cases h : f = 1
    · simp [boundary, mate, h]
      fin_cases c <;> simp
    · simp [boundary, mate, h]
  have hmate : ∀ x, mate (mate x) = x := by
    intro x
    rcases x with ⟨c, f⟩
    by_cases h : f = 1
    · fin_cases c <;> simp [mate, h]
    · simp [mate, h]
  have hanti : ∀ x, x ∉ boundary →
      actualFaceMomentRT2 (mate x).2 0 (basisLinRT2 (coeff (mate x).1))
        = - actualFaceMomentRT2 x.2 0 (basisLinRT2 (coeff x.1)) := by
    intro x hx
    rcases x with ⟨c, f⟩
    have hf : f = 1 := by
      by_contra h
      exact hx (by simp [boundary, h])
    fin_cases c <;> simp [mate, hf, coeff] <;> linarith [hshare]
  have h := finite_patch_physical_measure_balanceRT2
    (Cell := Fin 2) (fun c => J c) (fun c => v c) (fun c => hpos c)
    coeff boundary mate hboundary hmate hanti
  simpa [coeff, boundary] using h

end HOFVM.PFRTTri

-- 红灯断言：应仅标准三公理（propext, Classical.choice, Quot.sound），无 sorryAx
#print axioms HOFVM.PFRTTri.physical_local_flux_balanceRT1
#print axioms HOFVM.PFRTTri.physical_local_flux_balanceRT2
#print axioms HOFVM.PFRTTri.finite_patch_physical_measure_balanceRT1
#print axioms HOFVM.PFRTTri.finite_patch_physical_measure_balanceRT2
#print axioms HOFVM.PFRTTri.two_cell_physical_flux_balanceRT1
#print axioms HOFVM.PFRTTri.two_cell_physical_flux_balanceRT2
