/-
Copyright (c) 2026 Jage. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import HOFVM.PFRTTri.ReferencePhysicalFaceMoment
import HOFVM.PFRTTri.ReferenceSquareMesh

/-!
# Physical conservation on the two-triangle unit square mesh

Instantiates the two-cell physical divergence/face-moment balance on the
two-triangle unit square mesh.  The shared diagonal is edge 1 of both cells;
its face-moment cancellation is kept as the explicit hypothesis `hshare`.
-/

namespace HOFVM.PFRTTri

open MvPolynomial

noncomputable def squareJ (c : Fin 2) : Matrix (Fin 2) (Fin 2) ℝ :=
  if c = 0 then 1 else Jdown

noncomputable def squareV (c : Fin 2) : Fin 2 → ℝ :=
  if c = 0 then 0 else fun _ : Fin 2 => (1 : ℝ)

lemma squareJ_det_pos : ∀ c : Fin 2, 0 < (squareJ c).det := by
  intro c
  fin_cases c <;> norm_num [squareJ, Jdown, Matrix.det_fin_two]


noncomputable def squareSharedCancelCoeff : Fin 8 → ℚ :=
  fun i => if i = 1 then 1 else if i = 4 then -1 else 0

lemma basisLin_squareSharedCancelCoeff_sum_zero :
    (basisLin squareSharedCancelCoeff).1 + (basisLin squareSharedCancelCoeff).2 = 0 := by
  unfold basisLin squareSharedCancelCoeff basisRT1
  simp [Fin.sum_univ_succ]

lemma actualFaceMoment_squareSharedCancelCoeff :
    actualFaceMoment 1 0 (basisLin squareSharedCancelCoeff) = 0 := by
  have hsum := basisLin_squareSharedCancelCoeff_sum_zero
  unfold actualFaceMoment
  simp [hsum]

lemma squareSharedCancelCoeff_one : squareSharedCancelCoeff 1 = 1 := by
  simp [squareSharedCancelCoeff]


lemma squareSharedCancelCoeff_hshare :
    actualFaceMoment 1 0 (basisLin squareSharedCancelCoeff)
      + actualFaceMoment 1 0 (basisLin squareSharedCancelCoeff) = 0 := by
  rw [actualFaceMoment_squareSharedCancelCoeff]
  norm_num


noncomputable def squareSharedCancelCoeffRT2 : Fin 15 → ℚ :=
  fun i => if i = 1 then 1 else if i = 7 then -1 else 0

lemma basisLinRT2_squareSharedCancelCoeff_sum_zero :
    (basisLinRT2 squareSharedCancelCoeffRT2).1
      + (basisLinRT2 squareSharedCancelCoeffRT2).2 = 0 := by
  unfold basisLinRT2 squareSharedCancelCoeffRT2 basisRT2
  simp [Fin.sum_univ_succ]

lemma actualFaceMomentRT2_squareSharedCancelCoeff :
    actualFaceMomentRT2 1 0 (basisLinRT2 squareSharedCancelCoeffRT2) = 0 := by
  have hsum := basisLinRT2_squareSharedCancelCoeff_sum_zero
  unfold actualFaceMomentRT2
  simp [hsum]

lemma squareSharedCancelCoeffRT2_one : squareSharedCancelCoeffRT2 1 = 1 := by
  simp [squareSharedCancelCoeffRT2]

lemma squareSharedCancelCoeffRT2_hshare :
    actualFaceMomentRT2 1 0 (basisLinRT2 squareSharedCancelCoeffRT2)
      + actualFaceMomentRT2 1 0 (basisLinRT2 squareSharedCancelCoeffRT2) = 0 := by
  rw [actualFaceMomentRT2_squareSharedCancelCoeff]
  norm_num

theorem two_cell_unitSquare_physical_flux_balanceRT1
    (c0 c1 : Fin 8 → ℚ)
    (hshare : actualFaceMoment 1 0 (basisLin c0)
      + actualFaceMoment 1 0 (basisLin c1) = 0) :
    (∑ c : Fin 2,
      ∫ y in affineMapFin (squareJ c) (squareV c) '' referenceTriangleSetFin,
        MvPolynomial.eval (fun j : Fin 2 => y j)
          (divVec (piolaFlux (squareJ c) (squareV c)
            (ne_of_gt (squareJ_det_pos c))
            (realVec (basisLin (if c = 0 then c0 else c1)))))) =
      ∑ x ∈ (Finset.univ : Finset (Fin 2 × Fin 3)).filter (fun x => x.2 ≠ 1),
        physicalFaceMoment (squareJ x.1) (squareV x.1)
          (ne_of_gt (squareJ_det_pos x.1))
          (basisLin (if x.1 = 0 then c0 else c1)) x.2
          (legendre2 (fin2ToFin3 0)) := by
  simpa [squareJ, squareV] using
    two_cell_physical_flux_balance_physicalFaceRT1
      squareJ squareV squareJ_det_pos c0 c1 hshare

theorem two_cell_unitSquare_physical_flux_balanceRT2
    (c0 c1 : Fin 15 → ℚ)
    (hshare : actualFaceMomentRT2 1 0 (basisLinRT2 c0)
      + actualFaceMomentRT2 1 0 (basisLinRT2 c1) = 0) :
    (∑ c : Fin 2,
      ∫ y in affineMapFin (squareJ c) (squareV c) '' referenceTriangleSetFin,
        MvPolynomial.eval (fun j : Fin 2 => y j)
          (divVec (piolaFlux (squareJ c) (squareV c)
            (ne_of_gt (squareJ_det_pos c))
            (realVec (basisLinRT2 (if c = 0 then c0 else c1)))))) =
      ∑ x ∈ (Finset.univ : Finset (Fin 2 × Fin 3)).filter (fun x => x.2 ≠ 1),
        physicalFaceMoment (squareJ x.1) (squareV x.1)
          (ne_of_gt (squareJ_det_pos x.1))
          (basisLinRT2 (if x.1 = 0 then c0 else c1)) x.2
          (legendre2 0) := by
  simpa [squareJ, squareV] using
    two_cell_physical_flux_balance_physicalFaceRT2
      squareJ squareV squareJ_det_pos c0 c1 hshare


noncomputable def squareSharedPosCoeff : Fin 8 → ℚ :=
  fun i => if i = 1 then 1 else 0

noncomputable def squareSharedNegCoeff : Fin 8 → ℚ :=
  fun i => if i = 4 then -1 else 0

lemma actualFaceMoment_squareSharedPosCoeff :
    actualFaceMoment 1 0 (basisLin squareSharedPosCoeff) = 1 / 2 := by
  unfold actualFaceMoment
  simp [basisLin, squareSharedPosCoeff, basisRT1, Fin.sum_univ_succ,
    mapRatToReal, legendre2, fin2ToFin3]
  rw [intervalIntegral.integral_sub]
  · norm_num
  · exact continuous_const.intervalIntegrable _ _
  · exact continuous_id.intervalIntegrable _ _

lemma actualFaceMoment_squareSharedNegCoeff :
    actualFaceMoment 1 0 (basisLin squareSharedNegCoeff) = -1 / 2 := by
  unfold actualFaceMoment
  simp [basisLin, squareSharedNegCoeff, basisRT1, Fin.sum_univ_succ,
    mapRatToReal, legendre2, fin2ToFin3]
  norm_num

lemma squareSharedPosCoeff_hshare :
    actualFaceMoment 1 0 (basisLin squareSharedPosCoeff)
      + actualFaceMoment 1 0 (basisLin squareSharedNegCoeff) = 0 := by
  rw [actualFaceMoment_squareSharedPosCoeff,
    actualFaceMoment_squareSharedNegCoeff]
  norm_num

lemma squareSharedPosCoeff_one : squareSharedPosCoeff 1 = 1 := by
  simp [squareSharedPosCoeff]

lemma squareSharedNegCoeff_four : squareSharedNegCoeff 4 = -1 := by
  simp [squareSharedNegCoeff]


noncomputable def squareSharedPosCoeffRT2 : Fin 15 → ℚ :=
  fun i => if i = 1 then 1 else 0

noncomputable def squareSharedNegCoeffRT2 : Fin 15 → ℚ :=
  fun i => if i = 7 then -1 else 0

lemma actualFaceMomentRT2_squareSharedPosCoeff :
    actualFaceMomentRT2 1 0 (basisLinRT2 squareSharedPosCoeffRT2) = 1 / 2 := by
  unfold actualFaceMomentRT2
  simp [basisLinRT2, squareSharedPosCoeffRT2, basisRT2, Fin.sum_univ_succ,
    mapRatToReal, legendre2, fin2ToFin3]
  rw [intervalIntegral.integral_sub]
  · norm_num
  · exact continuous_const.intervalIntegrable _ _
  · exact continuous_id.intervalIntegrable _ _

lemma actualFaceMomentRT2_squareSharedNegCoeff :
    actualFaceMomentRT2 1 0 (basisLinRT2 squareSharedNegCoeffRT2) = -1 / 2 := by
  unfold actualFaceMomentRT2
  simp [basisLinRT2, squareSharedNegCoeffRT2, basisRT2, Fin.sum_univ_succ,
    mapRatToReal, legendre2, fin2ToFin3]
  norm_num

lemma squareSharedPosCoeffRT2_hshare :
    actualFaceMomentRT2 1 0 (basisLinRT2 squareSharedPosCoeffRT2)
      + actualFaceMomentRT2 1 0 (basisLinRT2 squareSharedNegCoeffRT2) = 0 := by
  rw [actualFaceMomentRT2_squareSharedPosCoeff,
    actualFaceMomentRT2_squareSharedNegCoeff]
  norm_num

lemma squareSharedPosCoeffRT2_one : squareSharedPosCoeffRT2 1 = 1 := by
  simp [squareSharedPosCoeffRT2]

lemma squareSharedNegCoeffRT2_seven : squareSharedNegCoeffRT2 7 = -1 := by
  simp [squareSharedNegCoeffRT2]

theorem two_cell_unitSquare_physical_flux_balanceRT1_sharedCancel :
    (∑ c : Fin 2,
      ∫ y in affineMapFin (squareJ c) (squareV c) '' referenceTriangleSetFin,
        MvPolynomial.eval (fun j : Fin 2 => y j)
          (divVec (piolaFlux (squareJ c) (squareV c)
            (ne_of_gt (squareJ_det_pos c))
            (realVec (basisLin (if c = 0 then squareSharedCancelCoeff
              else squareSharedCancelCoeff)))))) =
      ∑ x ∈ (Finset.univ : Finset (Fin 2 × Fin 3)).filter (fun x => x.2 ≠ 1),
        physicalFaceMoment (squareJ x.1) (squareV x.1)
          (ne_of_gt (squareJ_det_pos x.1))
          (basisLin (if x.1 = 0 then squareSharedCancelCoeff
            else squareSharedCancelCoeff)) x.2
          (legendre2 (fin2ToFin3 0)) := by
  simpa using two_cell_unitSquare_physical_flux_balanceRT1
    squareSharedCancelCoeff squareSharedCancelCoeff
    squareSharedCancelCoeff_hshare

theorem two_cell_unitSquare_physical_flux_balanceRT2_sharedCancel :
    (∑ c : Fin 2,
      ∫ y in affineMapFin (squareJ c) (squareV c) '' referenceTriangleSetFin,
        MvPolynomial.eval (fun j : Fin 2 => y j)
          (divVec (piolaFlux (squareJ c) (squareV c)
            (ne_of_gt (squareJ_det_pos c))
            (realVec (basisLinRT2 (if c = 0 then squareSharedCancelCoeffRT2
              else squareSharedCancelCoeffRT2)))))) =
      ∑ x ∈ (Finset.univ : Finset (Fin 2 × Fin 3)).filter (fun x => x.2 ≠ 1),
        physicalFaceMoment (squareJ x.1) (squareV x.1)
          (ne_of_gt (squareJ_det_pos x.1))
          (basisLinRT2 (if x.1 = 0 then squareSharedCancelCoeffRT2
            else squareSharedCancelCoeffRT2)) x.2
          (legendre2 0) := by
  simpa using two_cell_unitSquare_physical_flux_balanceRT2
    squareSharedCancelCoeffRT2 squareSharedCancelCoeffRT2
    squareSharedCancelCoeffRT2_hshare

theorem two_cell_unitSquare_physical_flux_balanceRT1_oppositeMoments :
    (∑ c : Fin 2,
      ∫ y in affineMapFin (squareJ c) (squareV c) '' referenceTriangleSetFin,
        MvPolynomial.eval (fun j : Fin 2 => y j)
          (divVec (piolaFlux (squareJ c) (squareV c)
            (ne_of_gt (squareJ_det_pos c))
            (realVec (basisLin (if c = 0 then squareSharedPosCoeff
              else squareSharedNegCoeff)))))) =
      ∑ x ∈ (Finset.univ : Finset (Fin 2 × Fin 3)).filter (fun x => x.2 ≠ 1),
        physicalFaceMoment (squareJ x.1) (squareV x.1)
          (ne_of_gt (squareJ_det_pos x.1))
          (basisLin (if x.1 = 0 then squareSharedPosCoeff
            else squareSharedNegCoeff)) x.2
          (legendre2 (fin2ToFin3 0)) := by
  simpa using two_cell_unitSquare_physical_flux_balanceRT1
    squareSharedPosCoeff squareSharedNegCoeff squareSharedPosCoeff_hshare

theorem two_cell_unitSquare_physical_flux_balanceRT2_oppositeMoments :
    (∑ c : Fin 2,
      ∫ y in affineMapFin (squareJ c) (squareV c) '' referenceTriangleSetFin,
        MvPolynomial.eval (fun j : Fin 2 => y j)
          (divVec (piolaFlux (squareJ c) (squareV c)
            (ne_of_gt (squareJ_det_pos c))
            (realVec (basisLinRT2 (if c = 0 then squareSharedPosCoeffRT2
              else squareSharedNegCoeffRT2)))))) =
      ∑ x ∈ (Finset.univ : Finset (Fin 2 × Fin 3)).filter (fun x => x.2 ≠ 1),
        physicalFaceMoment (squareJ x.1) (squareV x.1)
          (ne_of_gt (squareJ_det_pos x.1))
          (basisLinRT2 (if x.1 = 0 then squareSharedPosCoeffRT2
            else squareSharedNegCoeffRT2)) x.2
          (legendre2 0) := by
  simpa using two_cell_unitSquare_physical_flux_balanceRT2
    squareSharedPosCoeffRT2 squareSharedNegCoeffRT2
    squareSharedPosCoeffRT2_hshare

end HOFVM.PFRTTri

-- 红灯断言：应仅标准三公理（propext, Classical.choice, Quot.sound），无 sorryAx
#print axioms HOFVM.PFRTTri.two_cell_unitSquare_physical_flux_balanceRT1
#print axioms HOFVM.PFRTTri.two_cell_unitSquare_physical_flux_balanceRT2
#print axioms HOFVM.PFRTTri.two_cell_unitSquare_physical_flux_balanceRT1_sharedCancel
#print axioms HOFVM.PFRTTri.two_cell_unitSquare_physical_flux_balanceRT2_sharedCancel
#print axioms HOFVM.PFRTTri.two_cell_unitSquare_physical_flux_balanceRT1_oppositeMoments
#print axioms HOFVM.PFRTTri.two_cell_unitSquare_physical_flux_balanceRT2_oppositeMoments
