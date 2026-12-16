/-
Copyright (c) 2026 Jage. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import HOFVM.PFRTTri.ReferenceRT2Conservation
import HOFVM.PFRTTri.ReferenceMeasureConservation

/-!
# Finite-patch global flux balance

A finite collection of cells with a pairing (involution) on its internal
face-slots.  If local balances hold and paired internal face fluxes are
opposite, then the sum of all local balances reduces to the boundary-face sum.
-/

namespace HOFVM.PFRTTri

open Matrix
open MeasureTheory
open scoped BigOperators

set_option maxHeartbeats 300000 in
theorem finite_patch_flux_balance {Cell : Type*} [Fintype Cell]
    (faceFlux : Cell → Fin 3 → ℚ)
    (divergence : Cell → ℚ)
    (hLocal : ∀ c, (∑ f : Fin 3, faceFlux c f) = divergence c)
    (boundary : Finset (Cell × Fin 3))
    (mate : Cell × Fin 3 → Cell × Fin 3)
    (hboundary : ∀ x, x ∈ boundary ↔ mate x = x)
    (hmate : ∀ x, mate (mate x) = x)
    (hanti : ∀ x, x ∉ boundary →
      faceFlux (mate x).1 (mate x).2 = - faceFlux x.1 x.2) :
    (∑ c : Cell, divergence c)
      = ∑ x ∈ boundary, faceFlux x.1 x.2 := by
  classical
  have htotal : (∑ c : Cell, ∑ f : Fin 3, faceFlux c f)
      = ∑ x : Cell × Fin 3, faceFlux x.1 x.2 := by
    simp [Fintype.sum_prod_type]
  have hlocalSum : (∑ c : Cell, ∑ f : Fin 3, faceFlux c f)
      = ∑ c : Cell, divergence c := by
    exact Finset.sum_congr rfl (fun c _ => hLocal c)
  have hmate_mem : ∀ x, x ∉ boundary → mate x ∉ boundary := by
    intro x hx hmem
    have hx' := (hboundary (mate x)).mp hmem
    rw [hmate x] at hx'
    exact hx ((hboundary x).mpr hx'.symm)
  have hfixed : ∀ x, x ∉ boundary → mate x ≠ x := by
    intro x hx hfix
    exact hx ((hboundary x).mpr hfix)
  have hinternal : (∑ x ∈ (Finset.univ : Finset (Cell × Fin 3)) \ boundary,
      faceFlux x.1 x.2) = 0 := by
    apply Finset.sum_involution (f := fun x : Cell × Fin 3 => faceFlux x.1 x.2)
      (g := fun x _ => mate x)
    · intro x hx
      have hx' := (Finset.mem_sdiff.mp hx).2
      rw [hanti x hx']
      ring
    · intro x hx _ hfix
      exact (hfixed x (Finset.mem_sdiff.mp hx).2) hfix
    · intro x hx
      exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hmate_mem x
        (Finset.mem_sdiff.mp hx).2⟩
    · intro x _
      exact hmate x
  have hsdiff := Finset.sum_sdiff
    (s₁ := boundary) (s₂ := (Finset.univ : Finset (Cell × Fin 3)))
    (Finset.subset_univ boundary)
    (f := fun x : Cell × Fin 3 => faceFlux x.1 x.2)
  have hsplit : (∑ x : Cell × Fin 3, faceFlux x.1 x.2)
      = (∑ x ∈ boundary, faceFlux x.1 x.2)
        + (∑ x ∈ (Finset.univ : Finset (Cell × Fin 3)) \ boundary,
            faceFlux x.1 x.2) := by
    rw [← hsdiff, add_comm]
  rw [← hlocalSum, htotal, hsplit, hinternal, add_zero]

theorem finite_patch_flux_balanceRT2 {Cell : Type*} [Fintype Cell]
    (coeff : Cell → Fin 15 → ℚ)
    (boundary : Finset (Cell × Fin 3))
    (mate : Cell × Fin 3 → Cell × Fin 3)
    (hboundary : ∀ x, x ∈ boundary ↔ mate x = x)
    (hmate : ∀ x, mate (mate x) = x)
    (hanti : ∀ x, x ∉ boundary →
      faceMomentRT2 (mate x).2 0 (basisLinRT2 (coeff (mate x).1))
        = - faceMomentRT2 x.2 0 (basisLinRT2 (coeff x.1))) :
    (∑ c : Cell, divergenceIntegralRT2 (basisLinRT2 (coeff c)))
      = ∑ x ∈ boundary,
          faceMomentRT2 x.2 0 (basisLinRT2 (coeff x.1)) := by
  have h := finite_patch_flux_balance
    (fun c f => faceMomentRT2 f 0 (basisLinRT2 (coeff c)))
    (fun c => divergenceIntegralRT2 (basisLinRT2 (coeff c)))
    (by
      intro c
      simpa [totalFaceFluxRT2, Fin.sum_univ_three]
        using local_flux_balanceRT2 (coeff c))
    boundary mate hboundary hmate hanti
  exact h

set_option maxHeartbeats 300000 in
theorem finite_patch_flux_balance_real {Cell : Type*} [Fintype Cell]
    (faceFlux : Cell → Fin 3 → ℝ)
    (divergence : Cell → ℝ)
    (hLocal : ∀ c, (∑ f : Fin 3, faceFlux c f) = divergence c)
    (boundary : Finset (Cell × Fin 3))
    (mate : Cell × Fin 3 → Cell × Fin 3)
    (hboundary : ∀ x, x ∈ boundary ↔ mate x = x)
    (hmate : ∀ x, mate (mate x) = x)
    (hanti : ∀ x, x ∉ boundary →
      faceFlux (mate x).1 (mate x).2 = - faceFlux x.1 x.2) :
    (∑ c : Cell, divergence c)
      = ∑ x ∈ boundary, faceFlux x.1 x.2 := by
  classical
  have htotal : (∑ c : Cell, ∑ f : Fin 3, faceFlux c f)
      = ∑ x : Cell × Fin 3, faceFlux x.1 x.2 := by
    simp [Fintype.sum_prod_type]
  have hlocalSum : (∑ c : Cell, ∑ f : Fin 3, faceFlux c f)
      = ∑ c : Cell, divergence c := by
    exact Finset.sum_congr rfl (fun c _ => hLocal c)
  have hmate_mem : ∀ x, x ∉ boundary → mate x ∉ boundary := by
    intro x hx hmem
    have hx' := (hboundary (mate x)).mp hmem
    rw [hmate x] at hx'
    exact hx ((hboundary x).mpr hx'.symm)
  have hfixed : ∀ x, x ∉ boundary → mate x ≠ x := by
    intro x hx hfix
    exact hx ((hboundary x).mpr hfix)
  have hinternal : (∑ x ∈ (Finset.univ : Finset (Cell × Fin 3)) \ boundary,
      faceFlux x.1 x.2) = 0 := by
    apply Finset.sum_involution (f := fun x : Cell × Fin 3 => faceFlux x.1 x.2)
      (g := fun x _ => mate x)
    · intro x hx
      have hx' := (Finset.mem_sdiff.mp hx).2
      rw [hanti x hx']
      ring
    · intro x hx _ hfix
      exact (hfixed x (Finset.mem_sdiff.mp hx).2) hfix
    · intro x hx
      exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hmate_mem x
        (Finset.mem_sdiff.mp hx).2⟩
    · intro x _
      exact hmate x
  have hsdiff := Finset.sum_sdiff
    (s₁ := boundary) (s₂ := (Finset.univ : Finset (Cell × Fin 3)))
    (Finset.subset_univ boundary)
    (f := fun x : Cell × Fin 3 => faceFlux x.1 x.2)
  have hsplit : (∑ x : Cell × Fin 3, faceFlux x.1 x.2)
      = (∑ x ∈ boundary, faceFlux x.1 x.2)
        + (∑ x ∈ (Finset.univ : Finset (Cell × Fin 3)) \ boundary,
            faceFlux x.1 x.2) := by
    rw [← hsdiff, add_comm]
  rw [← hlocalSum, htotal, hsplit, hinternal, add_zero]

theorem finite_patch_measure_balanceRT2 {Cell : Type*} [Fintype Cell]
    (coeff : Cell → Fin 15 → ℚ)
    (boundary : Finset (Cell × Fin 3))
    (mate : Cell × Fin 3 → Cell × Fin 3)
    (hboundary : ∀ x, x ∈ boundary ↔ mate x = x)
    (hmate : ∀ x, mate (mate x) = x)
    (hanti : ∀ x, x ∉ boundary →
      actualFaceMomentRT2 (mate x).2 0 (basisLinRT2 (coeff (mate x).1))
        = - actualFaceMomentRT2 x.2 0 (basisLinRT2 (coeff x.1))) :
    (∑ c : Cell,
        ∫ z in referenceTriangleSet,
          MvPolynomial.eval (fun j : Fin 2 => if j = 0 then z.1 else z.2)
            (mapRatToReal (divRT2 (basisLinRT2 (coeff c)))) ∂volume)
      = ∑ x ∈ boundary,
          actualFaceMomentRT2 x.2 0 (basisLinRT2 (coeff x.1)) := by
  have h := finite_patch_flux_balance_real
    (fun c f => actualFaceMomentRT2 f 0 (basisLinRT2 (coeff c)))
    (fun c => ∫ z in referenceTriangleSet,
      MvPolynomial.eval (fun j : Fin 2 => if j = 0 then z.1 else z.2)
        (mapRatToReal (divRT2 (basisLinRT2 (coeff c)))) ∂volume)
    (by
      intro c
      simpa using (actual_local_flux_balanceRT2_volume (coeff c)).symm)
    boundary mate hboundary hmate hanti
  exact h

theorem finite_patch_measure_balanceRT1 {Cell : Type*} [Fintype Cell]
    (coeff : Cell → Fin 8 → ℚ)
    (boundary : Finset (Cell × Fin 3))
    (mate : Cell × Fin 3 → Cell × Fin 3)
    (hboundary : ∀ x, x ∈ boundary ↔ mate x = x)
    (hmate : ∀ x, mate (mate x) = x)
    (hanti : ∀ x, x ∉ boundary →
      actualFaceMoment (mate x).2 0 (basisLin (coeff (mate x).1))
        = - actualFaceMoment x.2 0 (basisLin (coeff x.1))) :
    (∑ c : Cell,
        ∫ z in referenceTriangleSet,
          MvPolynomial.eval (fun j : Fin 2 => if j = 0 then z.1 else z.2)
            (mapRatToReal (divRT1 (basisLin (coeff c)))) ∂volume)
      = ∑ x ∈ boundary,
          actualFaceMoment x.2 0 (basisLin (coeff x.1)) := by
  have h := finite_patch_flux_balance_real
    (fun c f => actualFaceMoment f 0 (basisLin (coeff c)))
    (fun c => ∫ z in referenceTriangleSet,
      MvPolynomial.eval (fun j : Fin 2 => if j = 0 then z.1 else z.2)
        (mapRatToReal (divRT1 (basisLin (coeff c)))) ∂volume)
    (by
      intro c
      simpa using (actual_local_flux_balanceRT1_volume (coeff c)).symm)
    boundary mate hboundary hmate hanti
  exact h

end HOFVM.PFRTTri

-- 红灯断言：应仅标准三公理（propext, Classical.choice, Quot.sound），无 sorryAx
#print axioms HOFVM.PFRTTri.finite_patch_flux_balance
#print axioms HOFVM.PFRTTri.finite_patch_flux_balanceRT2
#print axioms HOFVM.PFRTTri.finite_patch_flux_balance_real
#print axioms HOFVM.PFRTTri.finite_patch_measure_balanceRT2
#print axioms HOFVM.PFRTTri.finite_patch_measure_balanceRT1
