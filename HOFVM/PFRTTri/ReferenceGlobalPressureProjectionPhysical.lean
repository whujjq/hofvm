/-
Copyright (c) 2026 Jage. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import HOFVM.PFRTTri.ReferenceGlobalPressureProjection
import HOFVM.PFRTTri.ReferencePressureProjectionLebesgue
import HOFVM.PFRTTri.ReferenceAffineChange
import HOFVM.PFRTTri.ReferenceAffinePullback
import HOFVM.PFRTTri.ReferenceEnergyMeasure
import HOFVM.PFRTTri.AffinePiolaMeasure

/-!
# Physical-cell `L²` pairings for the reference pressure projection

`ReferenceGlobalPressureProjection.lean` proves the Galerkin and orthogonality
statements of the block-assembled global pressure projection in the
reference-triangle `L²` pairing `referenceL2Pairing`.  This file bridges those
statements to physical affine-image cells

`Ω(J, v) = {v + J x : x ∈ referenceTriangleSetFin}`,

with `J : Matrix (Fin 2) (Fin 2) ℝ`, `v : Fin 2 → ℝ`, and `J.det ≠ 0`.

For a reference polynomial `p : R2PolyR` we form the physical polynomial

`physicalCellPoly J v p = affinePullback J⁻¹ (-J⁻¹ v) p`,

whose value at `y` is `p (J⁻¹ (y - v))`; equivalently its pullback along
`x ↦ v + J x` is `p`.  The physical-cell pairing is

`physicalL2Pairing J v p q =
  ∫ y in Ω(J, v), physicalPolyEval J v p y * physicalPolyEval J v q y ∂volume`.

The main bridge is the affine change-of-measure identity

`physicalL2Pairing J v p q = |J.det| * referenceL2Pairing p q`

for all `p q : R2PolyR`, assuming only `J.det ≠ 0`.  Since `p` and `q` are
polynomials, both physical pullbacks are continuous on the compact physical
image `Ω(J, v)`, hence the product integrand is `IntegrableOn Ω(J, v) volume`;
this integrability is proved explicitly below
(`integrableOn_physicalPolyEval_mul`) and no separate integrability hypothesis
is needed.  The determinant assumption is stated explicitly in every bridge
theorem.

Because the physical basis mass matrix is the reference mass matrix multiplied
by the scalar `|J.det|`, the reference projection coefficients also satisfy
the physical-cell Galerkin and orthogonality equations.  The transferred
cellwise and summed statements are given for both `P₁` and `P₂`.

## Scope

Only the pressure projection pairing is transported here; the vector Piola
transformation for the flux / divergence is handled in
`ReferencePiolaWeakDivergence.lean`.  No new projection operator is introduced:
the physical statements are direct corollaries of the existing reference
projection operators and the change-of-variables bridge.
-/

namespace HOFVM.PFRTTri

open MvPolynomial MeasureTheory
open scoped BigOperators

/-! ## Physical affine-image polynomials -/

/-- Evaluation of a reference polynomial at `x : Fin 2 → ℝ`. -/
noncomputable def referencePolyEvalFin (x : Fin 2 → ℝ) (p : R2PolyR) : ℝ :=
  MvPolynomial.eval (fun j : Fin 2 => x j) p

/-- The physical polynomial on the affine image cell `J • T + v` corresponding
to a reference polynomial `p`: `y ↦ p (J⁻¹ (y - v))`. -/
noncomputable def physicalCellPoly
    (J : Matrix (Fin 2) (Fin 2) ℝ) (v : Fin 2 → ℝ) (p : R2PolyR) : R2PolyR :=
  affinePullback (J⁻¹) (-((J⁻¹).mulVec v)) p

/-- Evaluation of the physical polynomial corresponding to `p` at a point of
the physical cell. -/
noncomputable def physicalPolyEval
    (J : Matrix (Fin 2) (Fin 2) ℝ) (v : Fin 2 → ℝ) (p : R2PolyR)
    (y : Fin 2 → ℝ) : ℝ :=
  MvPolynomial.eval (fun j : Fin 2 => y j) (physicalCellPoly J v p)

/-- The physical-cell `L²` pairing of the affine pullbacks of two reference
polynomials. -/
noncomputable def physicalL2Pairing
    (J : Matrix (Fin 2) (Fin 2) ℝ) (v : Fin 2 → ℝ) (p q : R2PolyR) : ℝ :=
  ∫ y in affineMapFin J v '' referenceTriangleSetFin,
    physicalPolyEval J v p y * physicalPolyEval J v q y ∂volume

/-- Summed physical pairing over a finite family of affine-image cells. -/
noncomputable def physicalGlobalL2Pairing {Cell : Type*} [Fintype Cell]
    (J : Cell → Matrix (Fin 2) (Fin 2) ℝ) (v : Cell → Fin 2 → ℝ)
    (f g : Cell → R2PolyR) : ℝ :=
  ∑ c : Cell, physicalL2Pairing (J c) (v c) (f c) (g c)

/-! ## Elementary properties of the physical pullbacks -/

/-- The affine pullback along `x ↦ v + J x` of the physical polynomial
associated to `p` is `p`, provided `J` is invertible. -/
theorem affinePullback_physicalCellPoly
    (J : Matrix (Fin 2) (Fin 2) ℝ) (v : Fin 2 → ℝ)
    (hdet : J.det ≠ 0) (p : R2PolyR) :
    affinePullback J v (physicalCellPoly J v p) = p := by
  unfold physicalCellPoly
  rw [affinePullback_comp]
  have hdetu : IsUnit J.det := isUnit_iff_ne_zero.mpr hdet
  have hmul : J⁻¹ * J = 1 := Matrix.nonsing_inv_mul J hdetu
  have hshift : -((J⁻¹).mulVec v) + (J⁻¹).mulVec v = 0 := by simp
  rw [hmul, hshift, affinePullback_id]

/-- Evaluation of the physical polynomial at the image of a reference point. -/
lemma eval_affineMapFin_physicalCellPoly
    (J : Matrix (Fin 2) (Fin 2) ℝ) (v : Fin 2 → ℝ)
    (hdet : J.det ≠ 0) (p : R2PolyR) (x : Fin 2 → ℝ) :
    physicalPolyEval J v p (affineMapFin J v x) = referencePolyEvalFin x p := by
  have h := congrArg (MvPolynomial.eval (fun j : Fin 2 => x j))
    (affinePullback_physicalCellPoly J v hdet p)
  rw [eval_affinePullback] at h
  have hF : (fun i : Fin 2 => affineMapFin J v x i) =
      (fun i : Fin 2 => v i + ∑ j : Fin 2, J i j * x j) := by
    funext i
    have hmain : affineMapFin J v x = v + J.mulVec x := by
      simp [affineMapFin, Matrix.toLin'_apply]
    rw [hmain]
    simp [Matrix.mulVec, Fin.sum_univ_two]
  unfold physicalPolyEval
  rw [hF]
  simpa [referencePolyEvalFin] using h

lemma continuous_physicalPolyEval
    (J : Matrix (Fin 2) (Fin 2) ℝ) (v : Fin 2 → ℝ) (p : R2PolyR) :
    Continuous (physicalPolyEval J v p) := by
  unfold physicalPolyEval
  exact (MvPolynomial.continuous_eval (physicalCellPoly J v p)).comp
    (continuous_pi fun j => continuous_apply j)

lemma integrableOn_physicalPolyEval_mul
    (J : Matrix (Fin 2) (Fin 2) ℝ) (v : Fin 2 → ℝ) (p q : R2PolyR) :
    IntegrableOn
      (fun y : Fin 2 → ℝ =>
        physicalPolyEval J v p y * physicalPolyEval J v q y)
      (affineMapFin J v '' referenceTriangleSetFin) volume := by
  have hcont : Continuous (fun y : Fin 2 → ℝ =>
      physicalPolyEval J v p y * physicalPolyEval J v q y) :=
    (continuous_physicalPolyEval J v p).mul
      (continuous_physicalPolyEval J v q)
  have hcompact : IsCompact
      (affineMapFin J v '' referenceTriangleSetFin) :=
    referenceTriangleSetFin_isCompact.image (affineMapFin_continuous J v)
  exact hcont.continuousOn.integrableOn_compact hcompact

/-! ## Reference pairing on `Fin 2 → ℝ` -/

/-- The reference-`L²` pairing rewritten as an integral over
`referenceTriangleSetFin`. -/
theorem referenceL2Pairing_eq_integralFin (p q : R2PolyR) :
    referenceL2Pairing p q =
      ∫ x in referenceTriangleSetFin,
        referencePolyEvalFin x p * referencePolyEvalFin x q ∂volume := by
  rw [referenceL2Pairing_eq_triIntegralR,
    ← eval_integral_referenceTriangleSetFin (p * q)]
  apply setIntegral_congr_fun referenceTriangleSetFin_measurable
  intro x _
  simp [referencePolyEvalFin, MvPolynomial.eval_mul]

/-! ## The affine change-of-measure bridge -/

/-- The physical-cell `L²` pairing of the affine pullbacks of reference
polynomials equals `|det J|` times their reference `L²` pairing.

The only assumption on the affine map is `J.det ≠ 0`.  Integrability on the
physical image is automatic for polynomial pullbacks and is proved in
`integrableOn_physicalPolyEval_mul`. -/
theorem physicalL2Pairing_eq_abs_det_mul_referenceL2Pairing
    (J : Matrix (Fin 2) (Fin 2) ℝ) (v : Fin 2 → ℝ)
    (hdet : J.det ≠ 0) (p q : R2PolyR) :
    physicalL2Pairing J v p q = |J.det| * referenceL2Pairing p q := by
  unfold physicalL2Pairing
  have hcov := affine_change_of_variables J v hdet
    (fun y : Fin 2 → ℝ =>
      physicalPolyEval J v p y * physicalPolyEval J v q y)
  rw [hcov]
  have hcong : ∀ x ∈ referenceTriangleSetFin,
      |J.det| • (physicalPolyEval J v p (affineMapFin J v x) *
        physicalPolyEval J v q (affineMapFin J v x))
      = |J.det| * (referencePolyEvalFin x p * referencePolyEvalFin x q) := by
    intro x _
    rw [eval_affineMapFin_physicalCellPoly J v hdet p x,
      eval_affineMapFin_physicalCellPoly J v hdet q x]
    simp [smul_eq_mul]
  rw [setIntegral_congr_fun referenceTriangleSetFin_measurable hcong,
    integral_const_mul, referenceL2Pairing_eq_integralFin]

/-- Orientation-preserving form of the change-of-measure bridge. -/
theorem physicalL2Pairing_eq_det_mul_referenceL2Pairing_of_pos
    (J : Matrix (Fin 2) (Fin 2) ℝ) (v : Fin 2 → ℝ)
    (hpos : 0 < J.det) (p q : R2PolyR) :
    physicalL2Pairing J v p q = J.det * referenceL2Pairing p q := by
  rw [physicalL2Pairing_eq_abs_det_mul_referenceL2Pairing J v (ne_of_gt hpos),
    abs_of_pos hpos]

/-- Physical `P₁` basis pairing with explicit `|det J|` scaling. -/
theorem physicalL2Pairing_pressureBasisP1
    (J : Matrix (Fin 2) (Fin 2) ℝ) (v : Fin 2 → ℝ)
    (hdet : J.det ≠ 0) (i j : Fin 3) :
    physicalL2Pairing J v (pressureBasisP1 i) (pressureBasisP1 j) =
      |J.det| * pressureMassMatrixP1 i j := by
  rw [physicalL2Pairing_eq_abs_det_mul_referenceL2Pairing J v hdet,
    referenceL2Pairing_pressureBasisP1]

/-- Physical `P₂` basis pairing with explicit `|det J|` scaling. -/
theorem physicalL2Pairing_pressureBasisP2
    (J : Matrix (Fin 2) (Fin 2) ℝ) (v : Fin 2 → ℝ)
    (hdet : J.det ≠ 0) (i j : Fin 6) :
    physicalL2Pairing J v (pressureBasisP2 i) (pressureBasisP2 j) =
      |J.det| * pressureMassMatrixP2 i j := by
  rw [physicalL2Pairing_eq_abs_det_mul_referenceL2Pairing J v hdet,
    referenceL2Pairing_pressureBasisP2]

/-- Summed change-of-measure bridge over a finite family of physical cells. -/
theorem physicalGlobalL2Pairing_eq_sum_abs_det_mul_referenceL2Pairing
    {Cell : Type*} [Fintype Cell]
    (J : Cell → Matrix (Fin 2) (Fin 2) ℝ) (v : Cell → Fin 2 → ℝ)
    (hdet : ∀ c : Cell, (J c).det ≠ 0)
    (f g : Cell → R2PolyR) :
    physicalGlobalL2Pairing J v f g =
      ∑ c : Cell, |(J c).det| * referenceL2Pairing (f c) (g c) := by
  unfold physicalGlobalL2Pairing
  apply Finset.sum_congr rfl
  intro c _
  exact physicalL2Pairing_eq_abs_det_mul_referenceL2Pairing
    (J c) (v c) (hdet c) (f c) (g c)

/-! ## Transfers of the global pressure projection statements -/

/-- Cellwise reference Galerkin equation for `P₁` against a general pressure
polynomial. -/
theorem referenceL2Pairing_globalPressureProjectionP1_pressurePolyP1
    {Cell : Type*} [Fintype Cell] [DecidableEq Cell]
    (f : Cell → R2PolyR) (c : Cell) (d : Fin 3 → ℝ) :
    referenceL2Pairing (globalPressureProjectionP1 (Cell := Cell) f c)
        (pressurePolyP1 d) =
      referenceL2Pairing (f c) (pressurePolyP1 d) := by
  simp only [globalPressureProjectionP1_apply]
  exact referenceL2Pairing_pressureProjectionP1_pressurePolyP1 (f c) d

/-- Cellwise reference Galerkin equation for `P₂` against a general pressure
polynomial. -/
theorem referenceL2Pairing_globalPressureProjectionP2_pressurePolyP2
    {Cell : Type*} [Fintype Cell] [DecidableEq Cell]
    (f : Cell → R2PolyR) (c : Cell) (d : Fin 6 → ℝ) :
    referenceL2Pairing (globalPressureProjectionP2 (Cell := Cell) f c)
        (pressurePolyP2 d) =
      referenceL2Pairing (f c) (pressurePolyP2 d) := by
  simp only [globalPressureProjectionP2_apply]
  exact referenceL2Pairing_pressureProjectionP2_pressurePolyP2 (f c) d

/-- Physical-cell `P₁` Galerkin equation tested against a pressure basis
function. -/
theorem physicalL2Pairing_globalPressureProjectionP1_mul_pressureBasisP1
    {Cell : Type*} [Fintype Cell] [DecidableEq Cell]
    (J : Cell → Matrix (Fin 2) (Fin 2) ℝ) (v : Cell → Fin 2 → ℝ)
    (hdet : ∀ c : Cell, (J c).det ≠ 0)
    (f : Cell → R2PolyR) (c : Cell) (j : Fin 3) :
    physicalL2Pairing (J c) (v c)
        (globalPressureProjectionP1 (Cell := Cell) f c) (pressureBasisP1 j) =
      physicalL2Pairing (J c) (v c) (f c) (pressureBasisP1 j) := by
  rw [physicalL2Pairing_eq_abs_det_mul_referenceL2Pairing
        (J c) (v c) (hdet c),
    physicalL2Pairing_eq_abs_det_mul_referenceL2Pairing
        (J c) (v c) (hdet c),
    referenceL2Pairing_globalPressureProjectionP1_mul_pressureBasisP1
      (Cell := Cell) f c j]

/-- Physical-cell `P₂` Galerkin equation tested against a pressure basis
function. -/
theorem physicalL2Pairing_globalPressureProjectionP2_mul_pressureBasisP2
    {Cell : Type*} [Fintype Cell] [DecidableEq Cell]
    (J : Cell → Matrix (Fin 2) (Fin 2) ℝ) (v : Cell → Fin 2 → ℝ)
    (hdet : ∀ c : Cell, (J c).det ≠ 0)
    (f : Cell → R2PolyR) (c : Cell) (j : Fin 6) :
    physicalL2Pairing (J c) (v c)
        (globalPressureProjectionP2 (Cell := Cell) f c) (pressureBasisP2 j) =
      physicalL2Pairing (J c) (v c) (f c) (pressureBasisP2 j) := by
  rw [physicalL2Pairing_eq_abs_det_mul_referenceL2Pairing
        (J c) (v c) (hdet c),
    physicalL2Pairing_eq_abs_det_mul_referenceL2Pairing
        (J c) (v c) (hdet c),
    referenceL2Pairing_globalPressureProjectionP2_mul_pressureBasisP2
      (Cell := Cell) f c j]

/-- Physical-cell `P₁` Galerkin equation tested against a general pressure
polynomial. -/
theorem physicalL2Pairing_globalPressureProjectionP1_pressurePolyP1
    {Cell : Type*} [Fintype Cell] [DecidableEq Cell]
    (J : Cell → Matrix (Fin 2) (Fin 2) ℝ) (v : Cell → Fin 2 → ℝ)
    (hdet : ∀ c : Cell, (J c).det ≠ 0)
    (f : Cell → R2PolyR) (c : Cell) (d : Fin 3 → ℝ) :
    physicalL2Pairing (J c) (v c)
        (globalPressureProjectionP1 (Cell := Cell) f c) (pressurePolyP1 d) =
      physicalL2Pairing (J c) (v c) (f c) (pressurePolyP1 d) := by
  rw [physicalL2Pairing_eq_abs_det_mul_referenceL2Pairing
        (J c) (v c) (hdet c),
    physicalL2Pairing_eq_abs_det_mul_referenceL2Pairing
        (J c) (v c) (hdet c),
    referenceL2Pairing_globalPressureProjectionP1_pressurePolyP1
      (Cell := Cell) f c d]

/-- Physical-cell `P₂` Galerkin equation tested against a general pressure
polynomial. -/
theorem physicalL2Pairing_globalPressureProjectionP2_pressurePolyP2
    {Cell : Type*} [Fintype Cell] [DecidableEq Cell]
    (J : Cell → Matrix (Fin 2) (Fin 2) ℝ) (v : Cell → Fin 2 → ℝ)
    (hdet : ∀ c : Cell, (J c).det ≠ 0)
    (f : Cell → R2PolyR) (c : Cell) (d : Fin 6 → ℝ) :
    physicalL2Pairing (J c) (v c)
        (globalPressureProjectionP2 (Cell := Cell) f c) (pressurePolyP2 d) =
      physicalL2Pairing (J c) (v c) (f c) (pressurePolyP2 d) := by
  rw [physicalL2Pairing_eq_abs_det_mul_referenceL2Pairing
        (J c) (v c) (hdet c),
    physicalL2Pairing_eq_abs_det_mul_referenceL2Pairing
        (J c) (v c) (hdet c),
    referenceL2Pairing_globalPressureProjectionP2_pressurePolyP2
      (Cell := Cell) f c d]

/-- Physical-cell `P₁` Galerkin orthogonality. -/
theorem physicalL2Pairing_globalPressureProjectionP1_orthogonal
    {Cell : Type*} [Fintype Cell] [DecidableEq Cell]
    (J : Cell → Matrix (Fin 2) (Fin 2) ℝ) (v : Cell → Fin 2 → ℝ)
    (hdet : ∀ c : Cell, (J c).det ≠ 0)
    (f : Cell → R2PolyR) (c : Cell) (d : Fin 3 → ℝ) :
    physicalL2Pairing (J c) (v c)
        (globalPressureProjectionP1 (Cell := Cell) f c - f c)
        (pressurePolyP1 d) = 0 := by
  rw [physicalL2Pairing_eq_abs_det_mul_referenceL2Pairing
        (J c) (v c) (hdet c),
    referenceL2Pairing_globalPressureProjectionP1_orthogonal
      (Cell := Cell) f c d, mul_zero]

/-- Physical-cell `P₂` Galerkin orthogonality. -/
theorem physicalL2Pairing_globalPressureProjectionP2_orthogonal
    {Cell : Type*} [Fintype Cell] [DecidableEq Cell]
    (J : Cell → Matrix (Fin 2) (Fin 2) ℝ) (v : Cell → Fin 2 → ℝ)
    (hdet : ∀ c : Cell, (J c).det ≠ 0)
    (f : Cell → R2PolyR) (c : Cell) (d : Fin 6 → ℝ) :
    physicalL2Pairing (J c) (v c)
        (globalPressureProjectionP2 (Cell := Cell) f c - f c)
        (pressurePolyP2 d) = 0 := by
  rw [physicalL2Pairing_eq_abs_det_mul_referenceL2Pairing
        (J c) (v c) (hdet c),
    referenceL2Pairing_globalPressureProjectionP2_orthogonal
      (Cell := Cell) f c d, mul_zero]

/-- Summed physical `P₁` Galerkin equation. -/
theorem physicalGlobalL2Pairing_globalPressureProjectionP1_galerkin
    {Cell : Type*} [Fintype Cell] [DecidableEq Cell]
    (J : Cell → Matrix (Fin 2) (Fin 2) ℝ) (v : Cell → Fin 2 → ℝ)
    (hdet : ∀ c : Cell, (J c).det ≠ 0)
    (f : Cell → R2PolyR) (u : Cell × Fin 3 → ℝ) :
    physicalGlobalL2Pairing J v
        (globalPressureProjectionP1 (Cell := Cell) f)
        (fun c => pressurePolyP1 (fun i => u (c, i))) =
      physicalGlobalL2Pairing J v f
        (fun c => pressurePolyP1 (fun i => u (c, i))) := by
  unfold physicalGlobalL2Pairing
  apply Finset.sum_congr rfl
  intro c _
  exact physicalL2Pairing_globalPressureProjectionP1_pressurePolyP1
    J v hdet f c (fun i => u (c, i))

/-- Summed physical `P₂` Galerkin equation. -/
theorem physicalGlobalL2Pairing_globalPressureProjectionP2_galerkin
    {Cell : Type*} [Fintype Cell] [DecidableEq Cell]
    (J : Cell → Matrix (Fin 2) (Fin 2) ℝ) (v : Cell → Fin 2 → ℝ)
    (hdet : ∀ c : Cell, (J c).det ≠ 0)
    (f : Cell → R2PolyR) (u : Cell × Fin 6 → ℝ) :
    physicalGlobalL2Pairing J v
        (globalPressureProjectionP2 (Cell := Cell) f)
        (fun c => pressurePolyP2 (fun i => u (c, i))) =
      physicalGlobalL2Pairing J v f
        (fun c => pressurePolyP2 (fun i => u (c, i))) := by
  unfold physicalGlobalL2Pairing
  apply Finset.sum_congr rfl
  intro c _
  exact physicalL2Pairing_globalPressureProjectionP2_pressurePolyP2
    J v hdet f c (fun i => u (c, i))

/-- Summed physical `P₁` Galerkin orthogonality. -/
theorem physicalGlobalL2Pairing_globalPressureProjectionP1_orthogonal
    {Cell : Type*} [Fintype Cell] [DecidableEq Cell]
    (J : Cell → Matrix (Fin 2) (Fin 2) ℝ) (v : Cell → Fin 2 → ℝ)
    (hdet : ∀ c : Cell, (J c).det ≠ 0)
    (f : Cell → R2PolyR) (u : Cell × Fin 3 → ℝ) :
    physicalGlobalL2Pairing J v
        (fun c => globalPressureProjectionP1 (Cell := Cell) f c - f c)
        (fun c => pressurePolyP1 (fun i => u (c, i))) = 0 := by
  unfold physicalGlobalL2Pairing
  apply Finset.sum_eq_zero
  intro c _
  exact physicalL2Pairing_globalPressureProjectionP1_orthogonal
    J v hdet f c (fun i => u (c, i))

/-- Summed physical `P₂` Galerkin orthogonality. -/
theorem physicalGlobalL2Pairing_globalPressureProjectionP2_orthogonal
    {Cell : Type*} [Fintype Cell] [DecidableEq Cell]
    (J : Cell → Matrix (Fin 2) (Fin 2) ℝ) (v : Cell → Fin 2 → ℝ)
    (hdet : ∀ c : Cell, (J c).det ≠ 0)
    (f : Cell → R2PolyR) (u : Cell × Fin 6 → ℝ) :
    physicalGlobalL2Pairing J v
        (fun c => globalPressureProjectionP2 (Cell := Cell) f c - f c)
        (fun c => pressurePolyP2 (fun i => u (c, i))) = 0 := by
  unfold physicalGlobalL2Pairing
  apply Finset.sum_eq_zero
  intro c _
  exact physicalL2Pairing_globalPressureProjectionP2_orthogonal
    J v hdet f c (fun i => u (c, i))

end HOFVM.PFRTTri

-- 红灯断言：应仅标准三公理（propext, Classical.choice, Quot.sound），无 sorryAx
#print axioms HOFVM.PFRTTri.referencePolyEvalFin
#print axioms HOFVM.PFRTTri.physicalCellPoly
#print axioms HOFVM.PFRTTri.physicalPolyEval
#print axioms HOFVM.PFRTTri.physicalL2Pairing
#print axioms HOFVM.PFRTTri.physicalGlobalL2Pairing
#print axioms HOFVM.PFRTTri.affinePullback_physicalCellPoly
#print axioms HOFVM.PFRTTri.eval_affineMapFin_physicalCellPoly
#print axioms HOFVM.PFRTTri.continuous_physicalPolyEval
#print axioms HOFVM.PFRTTri.integrableOn_physicalPolyEval_mul
#print axioms HOFVM.PFRTTri.referenceL2Pairing_eq_integralFin
#print axioms HOFVM.PFRTTri.physicalL2Pairing_eq_abs_det_mul_referenceL2Pairing
#print axioms HOFVM.PFRTTri.physicalL2Pairing_eq_det_mul_referenceL2Pairing_of_pos
#print axioms HOFVM.PFRTTri.physicalL2Pairing_pressureBasisP1
#print axioms HOFVM.PFRTTri.physicalL2Pairing_pressureBasisP2
#print axioms HOFVM.PFRTTri.physicalGlobalL2Pairing_eq_sum_abs_det_mul_referenceL2Pairing
#print axioms HOFVM.PFRTTri.referenceL2Pairing_globalPressureProjectionP1_pressurePolyP1
#print axioms HOFVM.PFRTTri.referenceL2Pairing_globalPressureProjectionP2_pressurePolyP2
#print axioms HOFVM.PFRTTri.physicalL2Pairing_globalPressureProjectionP1_mul_pressureBasisP1
#print axioms HOFVM.PFRTTri.physicalL2Pairing_globalPressureProjectionP2_mul_pressureBasisP2
#print axioms HOFVM.PFRTTri.physicalL2Pairing_globalPressureProjectionP1_pressurePolyP1
#print axioms HOFVM.PFRTTri.physicalL2Pairing_globalPressureProjectionP2_pressurePolyP2
#print axioms HOFVM.PFRTTri.physicalL2Pairing_globalPressureProjectionP1_orthogonal
#print axioms HOFVM.PFRTTri.physicalL2Pairing_globalPressureProjectionP2_orthogonal
#print axioms HOFVM.PFRTTri.physicalGlobalL2Pairing_globalPressureProjectionP1_galerkin
#print axioms HOFVM.PFRTTri.physicalGlobalL2Pairing_globalPressureProjectionP2_galerkin
#print axioms HOFVM.PFRTTri.physicalGlobalL2Pairing_globalPressureProjectionP1_orthogonal
#print axioms HOFVM.PFRTTri.physicalGlobalL2Pairing_globalPressureProjectionP2_orthogonal
