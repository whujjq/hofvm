/-
Copyright (c) 2026 Jage. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import HOFVM.PFRTTri.ReferenceDiscreteErrorEquation
import HOFVM.PFRTTri.ReferenceGlobalContinuityFirstLevelRT1
import HOFVM.PFRTTri.ReferenceGlobalContinuityFirstLevelRT2

/-!
# Full global coupled right-hand side with flux lifting

`ReferenceGlobalCoupledAssembly.lean` introduces the globally coupled stacked
constraint `stackedConstraint B C` and the KKT map

`kktMapGen W B z = (W *ᵥ z.1 - B *ᵥ z.2, -(Bᵀ *ᵥ z.1))`.

`ReferenceGlobalLoadAssembly.lean` assembles the cell pressure loads
`globalLoadVectorP1` / `globalLoadVectorP2`, but does not include a
boundary/continuity flux lift.  This file supplies the missing algebraic RHS
shift.

## Sign convention

For a flux lift `cN` we write the full flux as `cN + c`, where `c` is the
unknown correction (the `F = 1` case of `cN + F x`; an arbitrary lift and
arbitrary correction are parameters, so both `cN` and `c` range over all
possible vectors).  On the full globally coupled stacked system
`(W, Bstack) = (blockDiagMatrix Wcell, stackedConstraint B C)`, the KKT
equations for the lifted flux and multiplier `λ` are

* flux block: `W *ᵥ (cN + c) - Bstack *ᵥ λ = fFlux`;
* multiplier block: `-(Bstackᵀ *ᵥ (cN + c)) = fMult`.

Expanding and collecting the unknown `(c, λ)` gives the shifted system

* flux block: `W *ᵥ c - Bstack *ᵥ λ = fFlux - W *ᵥ cN`;
* multiplier block: `-(Bstackᵀ *ᵥ c) = fMult + Bstackᵀ *ᵥ cN`.

Thus the full coupled RHS pair is

`(fFlux - W *ᵥ cN, fMult + Bstackᵀ *ᵥ cN)`.

Splitting the multiplier index `Sum (Cell × Fin nu) (Fin nc)` into the local
pressure/constraint block and the global continuity block, and using
`Bstack = fromCols (blockDiagRect B) C`, gives

* local pressure/constraint multiplier block: `fPressure + (blockDiagRect B)ᵀ *ᵥ cN`;
* continuity multiplier block: `fContinuity + Cᵀ *ᵥ cN`.

The definitions below are parameterized by arbitrary finite `Cell`, arbitrary
constraint matrices `B`, `C`, arbitrary source data and arbitrary lift `cN`.
No analytic approximation, consistency or convergence statement is made; all
results are exact linear algebra.  The concrete two-cell and first-level
RT1/RT2 continuity instances are instantiated with the assembled pressure
loads `globalLoadVectorP1` / `globalLoadVectorP2` and arbitrary `cN`, flux
source and continuity data.
-/

namespace HOFVM.PFRTTri

open Matrix
open scoped BigOperators

/-! ## Generic KKT lift shift -/

/-- The RHS shift induced by adding a flux lift `cN`: the flux block is shifted
by `-W *ᵥ cN` and the multiplier block by `+Bᵀ *ᵥ cN`. -/
noncomputable def kktShiftedRHS {ι ν : Type*} [Fintype ι] [Fintype ν]
    (W : Matrix ι ι ℝ) (B : Matrix ι ν ℝ) (cN : ι → ℝ)
    (rhs : (ι → ℝ) × (ν → ℝ)) : (ι → ℝ) × (ν → ℝ) :=
  (rhs.1 - W.mulVec cN, rhs.2 + Bᵀ.mulVec cN)

/-- Additive form of the RHS shift: the lifted block equation is the original
equation shifted by `(W *ᵥ cN, -Bᵀ *ᵥ cN)`. -/
theorem kktShiftedRHS_eq_sub {ι ν : Type*} [Fintype ι] [Fintype ν]
    (W : Matrix ι ι ℝ) (B : Matrix ι ν ℝ) (cN : ι → ℝ)
    (rhs : (ι → ℝ) × (ν → ℝ)) :
    kktShiftedRHS W B cN rhs =
      rhs - (W.mulVec cN, -(Bᵀ.mulVec cN)) := by
  apply Prod.ext
  · funext i
    simp [kktShiftedRHS]
  · funext j
    simp [kktShiftedRHS]

/-- Adding a lift to the flux variable shifts the KKT map by
`(W *ᵥ cN, -Bᵀ *ᵥ cN)`. -/
theorem kktMapGen_lift_flux {ι ν : Type*} [Fintype ι] [Fintype ν]
    (W : Matrix ι ι ℝ) (B : Matrix ι ν ℝ) (cN : ι → ℝ)
    (z : (ι → ℝ) × (ν → ℝ)) :
    kktMapGen W B (cN + z.1, z.2) =
      kktMapGen W B z + (W.mulVec cN, -(Bᵀ.mulVec cN)) := by
  apply Prod.ext
  · funext i
    simp [kktMapGen, Matrix.mulVec_add, Pi.add_apply]
    ring
  · funext j
    simp [kktMapGen, Matrix.mulVec_add, Pi.add_apply]

/-- The lifted flux `cN + c` satisfies the full coupled KKT equation with the
original RHS exactly when the correction `c` satisfies the same KKT operator
with the shifted RHS `kktShiftedRHS W B cN rhs`. -/
theorem kkt_lifted_kkt_iff_shifted {ι ν : Type*} [Fintype ι] [Fintype ν]
    (W : Matrix ι ι ℝ) (B : Matrix ι ν ℝ) (cN : ι → ℝ)
    (rhs : (ι → ℝ) × (ν → ℝ)) (z : (ι → ℝ) × (ν → ℝ)) :
    kktMapGen W B (cN + z.1, z.2) = rhs ↔
      kktMapGen W B z = kktShiftedRHS W B cN rhs := by
  rw [kktMapGen_lift_flux, kktShiftedRHS_eq_sub, eq_sub_iff_add_eq]

/-- Residual identity: the residual of the lifted pair with respect to the
original RHS equals the residual of the correction with respect to the shifted
RHS. -/
theorem kktResidual_lifted_eq_shifted {ι ν : Type*} [Fintype ι] [Fintype ν]
    (W : Matrix ι ι ℝ) (B : Matrix ι ν ℝ) (cN : ι → ℝ)
    (rhs : (ι → ℝ) × (ν → ℝ)) (z : (ι → ℝ) × (ν → ℝ)) :
    kktResidualGen W B rhs (cN + z.1, z.2) =
      kktResidualGen W B (kktShiftedRHS W B cN rhs) z := by
  unfold kktResidualGen
  rw [kktMapGen_lift_flux, kktShiftedRHS_eq_sub]
  apply Prod.ext
  · funext i
    simp [Pi.sub_apply]
    ring
  · funext i
    simp [Pi.sub_apply]
    ring

/-- Lifted error equation: if the lifted pair `(cN + cH, λH)` solves the
original coupled KKT system, then for any approximate pair `(cI, λI)` its
lifted error `(cH - cI, λH - λI)` solves the KKT system with right-hand side
equal to the residual of the lifted approximate pair `(cN + cI, λI)`. -/
theorem kkt_lifted_error_equation {ι ν : Type*} [Fintype ι] [Fintype ν]
    {W : Matrix ι ι ℝ} {B : Matrix ι ν ℝ}
    {rhs : (ι → ℝ) × (ν → ℝ)} {cN : ι → ℝ}
    {zH zI : (ι → ℝ) × (ν → ℝ)}
    (hzH : kktMapGen W B (cN + zH.1, zH.2) = rhs) :
    kktMapGen W B (kktErrorGen zH zI) =
      kktResidualGen W B rhs (cN + zI.1, zI.2) := by
  have h := kkt_error_equation_gen (W := W) (B := B) (rhs := rhs)
    (zH := (cN + zH.1, zH.2)) (zI := (cN + zI.1, zI.2)) hzH
  have herr : kktErrorGen (cN + zH.1, zH.2) (cN + zI.1, zI.2) =
      kktErrorGen zH zI := by
    apply Prod.ext
    · funext i
      simp [kktErrorGen, kktErrorFluxGen]
    · funext j
      simp [kktErrorGen, kktErrorPressureGen]
  rwa [herr] at h

/-- Shifted error equation for the correction variables. -/
theorem kkt_shifted_error_equation {ι ν : Type*} [Fintype ι] [Fintype ν]
    {W : Matrix ι ι ℝ} {B : Matrix ι ν ℝ}
    {rhs : (ι → ℝ) × (ν → ℝ)} {cN : ι → ℝ}
    {zH zI : (ι → ℝ) × (ν → ℝ)}
    (hzH : kktMapGen W B zH = kktShiftedRHS W B cN rhs) :
    kktMapGen W B (kktErrorGen zH zI) =
      kktResidualGen W B (kktShiftedRHS W B cN rhs) zI :=
  kkt_error_equation_gen hzH

/-- Under SPD mass and injective constraints, every lifted coupled KKT system
has a unique solution for every RHS. -/
theorem kkt_lifted_kkt_exists_unique {ι ν : Type*} [Fintype ι] [Fintype ν]
    {W : Matrix ι ι ℝ} {B : Matrix ι ν ℝ}
    (hW : QuadPosDefGen W) (hB : Function.Injective B.mulVec)
    (cN : ι → ℝ) (rhs : (ι → ℝ) × (ν → ℝ)) :
    ∃! z : (ι → ℝ) × (ν → ℝ),
      kktMapGen W B (cN + z.1, z.2) = rhs := by
  have hb := kktMapGen_bijective hW hB
  obtain ⟨z, hz⟩ := hb.2 (kktShiftedRHS W B cN rhs)
  refine ⟨z, ?_, ?_⟩
  · exact (kkt_lifted_kkt_iff_shifted W B cN rhs z).2 hz
  · intro w hw
    have hw' : kktMapGen W B w = kktShiftedRHS W B cN rhs :=
      (kkt_lifted_kkt_iff_shifted W B cN rhs w).1 hw
    exact hb.1 (hw'.trans hz.symm)

/-! ## Stacked constraint and split RHS blocks -/

/-- The transpose of the stacked constraint acts on a diagonal flux vector by
sending it to its local pressure block and its continuity block separately. -/
theorem stackedConstraint_transpose_mulVec
    {Cell : Type*} [Fintype Cell] [DecidableEq Cell]
    {nq nu nc : ℕ} (B : Cell → Matrix (Fin nq) (Fin nu) ℝ)
    (C : Matrix (Cell × Fin nq) (Fin nc) ℝ)
    (v : Cell × Fin nq → ℝ) :
    (stackedConstraint B C)ᵀ.mulVec v =
      Sum.elim ((blockDiagRect B)ᵀ.mulVec v) (Cᵀ.mulVec v) := by
  funext s
  rcases s with p | k
  · simp [stackedConstraint, Matrix.mulVec, dotProduct, Matrix.transpose_apply,
      Matrix.fromCols_apply_inl]
  · simp [stackedConstraint, Matrix.mulVec, dotProduct, Matrix.transpose_apply,
      Matrix.fromCols_apply_inr]

/-- Shifted RHS for the globally coupled stacked KKT system with an arbitrary
multiplier RHS pair. -/
noncomputable def globalCoupledShiftedRHS
    {Cell : Type*} [Fintype Cell] [DecidableEq Cell] {nq nu nc : ℕ}
    (W : Matrix (Cell × Fin nq) (Cell × Fin nq) ℝ)
    (B : Cell → Matrix (Fin nq) (Fin nu) ℝ)
    (C : Matrix (Cell × Fin nq) (Fin nc) ℝ)
    (cN : Cell × Fin nq → ℝ)
    (rhs : (Cell × Fin nq → ℝ) × (Sum (Cell × Fin nu) (Fin nc) → ℝ)) :
    (Cell × Fin nq → ℝ) × (Sum (Cell × Fin nu) (Fin nc) → ℝ) :=
  kktShiftedRHS W (stackedConstraint B C) cN rhs

/-- Full global coupled RHS pair with separate local pressure and continuity
multiplier blocks and a flux lift `cN`.

The flux block is `fFlux - W *ᵥ cN`.  The local pressure/constraint multiplier
block is `fPressure + (blockDiagRect B)ᵀ *ᵥ cN`, and the continuity multiplier
block is `fContinuity + Cᵀ *ᵥ cN`. -/
noncomputable def globalCoupledRHS
    {Cell : Type*} [Fintype Cell] [DecidableEq Cell] {nq nu nc : ℕ}
    (W : Matrix (Cell × Fin nq) (Cell × Fin nq) ℝ)
    (B : Cell → Matrix (Fin nq) (Fin nu) ℝ)
    (C : Matrix (Cell × Fin nq) (Fin nc) ℝ)
    (cN : Cell × Fin nq → ℝ)
    (fFlux : Cell × Fin nq → ℝ)
    (fPressure : Cell × Fin nu → ℝ)
    (fContinuity : Fin nc → ℝ) :
    (Cell × Fin nq → ℝ) × (Sum (Cell × Fin nu) (Fin nc) → ℝ) :=
  (fFlux - W.mulVec cN,
    Sum.elim (fun p => fPressure p + ((blockDiagRect B)ᵀ.mulVec cN) p)
      (fun k => fContinuity k + (Cᵀ.mulVec cN) k))

/-- The split RHS pair is exactly the stacked shifted RHS pair. -/
theorem globalCoupledRHS_eq_shifted
    {Cell : Type*} [Fintype Cell] [DecidableEq Cell] {nq nu nc : ℕ}
    (W : Matrix (Cell × Fin nq) (Cell × Fin nq) ℝ)
    (B : Cell → Matrix (Fin nq) (Fin nu) ℝ)
    (C : Matrix (Cell × Fin nq) (Fin nc) ℝ)
    (cN : Cell × Fin nq → ℝ)
    (fFlux : Cell × Fin nq → ℝ)
    (fPressure : Cell × Fin nu → ℝ)
    (fContinuity : Fin nc → ℝ) :
    globalCoupledRHS W B C cN fFlux fPressure fContinuity =
      globalCoupledShiftedRHS W B C cN
        (fFlux, Sum.elim fPressure fContinuity) := by
  unfold globalCoupledRHS globalCoupledShiftedRHS kktShiftedRHS
  apply Prod.ext
  · funext i
    simp
  · funext s
    rcases s with p | k
    · simp [stackedConstraint_transpose_mulVec]
    · simp [stackedConstraint_transpose_mulVec]

/-- Lifted full coupled KKT equivalence: adding `cN` to the flux variable
turns the shifted system `globalCoupledRHS` into the original coupled system
with RHS `(fFlux, Sum.elim fPressure fContinuity)`. -/
theorem globalCoupled_lifted_kkt_iff
    {Cell : Type*} [Fintype Cell] [DecidableEq Cell] {nq nu nc : ℕ}
    (W : Matrix (Cell × Fin nq) (Cell × Fin nq) ℝ)
    (B : Cell → Matrix (Fin nq) (Fin nu) ℝ)
    (C : Matrix (Cell × Fin nq) (Fin nc) ℝ)
    (cN : Cell × Fin nq → ℝ)
    (fFlux : Cell × Fin nq → ℝ)
    (fPressure : Cell × Fin nu → ℝ)
    (fContinuity : Fin nc → ℝ)
    (z : (Cell × Fin nq → ℝ) × (Sum (Cell × Fin nu) (Fin nc) → ℝ)) :
    kktMapGen W (stackedConstraint B C) (cN + z.1, z.2) =
        (fFlux, Sum.elim fPressure fContinuity) ↔
      kktMapGen W (stackedConstraint B C) z =
        globalCoupledRHS W B C cN fFlux fPressure fContinuity := by
  rw [globalCoupledRHS_eq_shifted]
  exact kkt_lifted_kkt_iff_shifted W (stackedConstraint B C) cN
    (fFlux, Sum.elim fPressure fContinuity) z

/-- Residual identity for the full globally coupled stacked system: the
residual of the lifted pair `(cN + c, λ)` relative to the original RHS equals
the residual of `(c, λ)` relative to the shifted RHS `globalCoupledRHS`. -/
theorem globalCoupled_lifted_residual_eq_shifted
    {Cell : Type*} [Fintype Cell] [DecidableEq Cell] {nq nu nc : ℕ}
    (W : Matrix (Cell × Fin nq) (Cell × Fin nq) ℝ)
    (B : Cell → Matrix (Fin nq) (Fin nu) ℝ)
    (C : Matrix (Cell × Fin nq) (Fin nc) ℝ)
    (cN : Cell × Fin nq → ℝ)
    (fFlux : Cell × Fin nq → ℝ)
    (fPressure : Cell × Fin nu → ℝ)
    (fContinuity : Fin nc → ℝ)
    (z : (Cell × Fin nq → ℝ) × (Sum (Cell × Fin nu) (Fin nc) → ℝ)) :
    kktResidualGen W (stackedConstraint B C)
        (fFlux, Sum.elim fPressure fContinuity) (cN + z.1, z.2) =
      kktResidualGen W (stackedConstraint B C)
        (globalCoupledRHS W B C cN fFlux fPressure fContinuity) z := by
  rw [globalCoupledRHS_eq_shifted]
  exact kktResidual_lifted_eq_shifted W (stackedConstraint B C) cN
    (fFlux, Sum.elim fPressure fContinuity) z

/-- Error equation for the full globally coupled stacked system with lift:
if the lifted pair `(cN + cH, λH)` solves the original coupled system, then
for any approximate pair `(cI, λI)` the error solves the same coupled operator
with right-hand side equal to the residual of the lifted approximate pair. -/
theorem globalCoupled_lifted_error_equation
    {Cell : Type*} [Fintype Cell] [DecidableEq Cell] {nq nu nc : ℕ}
    {W : Matrix (Cell × Fin nq) (Cell × Fin nq) ℝ}
    {B : Cell → Matrix (Fin nq) (Fin nu) ℝ}
    {C : Matrix (Cell × Fin nq) (Fin nc) ℝ}
    {cN : Cell × Fin nq → ℝ}
    {fFlux : Cell × Fin nq → ℝ}
    {fPressure : Cell × Fin nu → ℝ}
    {fContinuity : Fin nc → ℝ}
    {zH zI : (Cell × Fin nq → ℝ) × (Sum (Cell × Fin nu) (Fin nc) → ℝ)}
    (hzH : kktMapGen W (stackedConstraint B C) (cN + zH.1, zH.2) =
      (fFlux, Sum.elim fPressure fContinuity)) :
    kktMapGen W (stackedConstraint B C) (kktErrorGen zH zI) =
      kktResidualGen W (stackedConstraint B C)
        (fFlux, Sum.elim fPressure fContinuity) (cN + zI.1, zI.2) :=
  kkt_lifted_error_equation hzH

/-- Error equation in shifted-correction form: if `(cH, λH)` solves the
shifted system `globalCoupledRHS`, then the error against any approximate
`(cI, λI)` solves the coupled operator with right-hand side the residual of
`(cI, λI)` relative to `globalCoupledRHS`. -/
theorem globalCoupled_lifted_error_equation_shifted
    {Cell : Type*} [Fintype Cell] [DecidableEq Cell] {nq nu nc : ℕ}
    {W : Matrix (Cell × Fin nq) (Cell × Fin nq) ℝ}
    {B : Cell → Matrix (Fin nq) (Fin nu) ℝ}
    {C : Matrix (Cell × Fin nq) (Fin nc) ℝ}
    {cN : Cell × Fin nq → ℝ}
    {fFlux : Cell × Fin nq → ℝ}
    {fPressure : Cell × Fin nu → ℝ}
    {fContinuity : Fin nc → ℝ}
    {zH zI : (Cell × Fin nq → ℝ) × (Sum (Cell × Fin nu) (Fin nc) → ℝ)}
    (hzH : kktMapGen W (stackedConstraint B C) zH =
      globalCoupledRHS W B C cN fFlux fPressure fContinuity) :
    kktMapGen W (stackedConstraint B C) (kktErrorGen zH zI) =
      kktResidualGen W (stackedConstraint B C)
        (globalCoupledRHS W B C cN fFlux fPressure fContinuity) zI :=
  kkt_error_equation_gen hzH

/-- Existence and uniqueness for the lifted global coupled stacked KKT system
under SPD mass and injective stacked constraint. -/
theorem globalCoupled_lifted_kkt_exists_unique
    {Cell : Type*} [Fintype Cell] [DecidableEq Cell] {nq nu nc : ℕ}
    {W : Matrix (Cell × Fin nq) (Cell × Fin nq) ℝ}
    {B : Cell → Matrix (Fin nq) (Fin nu) ℝ}
    {C : Matrix (Cell × Fin nq) (Fin nc) ℝ}
    (hW : QuadPosDefGen W)
    (hB : Function.Injective (stackedConstraint B C).mulVec)
    (cN : Cell × Fin nq → ℝ) (rhs : (Cell × Fin nq → ℝ) ×
      (Sum (Cell × Fin nu) (Fin nc) → ℝ)) :
    ∃! z : (Cell × Fin nq → ℝ) × (Sum (Cell × Fin nu) (Fin nc) → ℝ),
      kktMapGen W (stackedConstraint B C) (cN + z.1, z.2) = rhs :=
  kkt_lifted_kkt_exists_unique hW hB cN rhs

/-! ## Concrete two-cell and first-level RT1 / RT2 instances -/

/-- Flux mass of the two-cell `RT_1` coupled instance. -/
noncomputable def twoCellRT1Mass : Matrix (Fin 2 × Fin 8) (Fin 2 × Fin 8) ℝ :=
  blockDiagMatrix (fun _ : Fin 2 => rt1MassMatrix 1 0 1)

/-- Flux mass of the two-cell `RT_2` coupled instance. -/
noncomputable def twoCellRT2Mass : Matrix (Fin 2 × Fin 15) (Fin 2 × Fin 15) ℝ :=
  blockDiagMatrix (fun _ : Fin 2 => rt2MassMatrix 1 0 1)

/-- Flux mass of the four-cell first-level `RT_1` instance. -/
noncomputable def firstLevelRT1Mass : Matrix (Fin 4 × Fin 8) (Fin 4 × Fin 8) ℝ :=
  blockDiagMatrix (fun _ : Fin 4 => rt1MassMatrix 1 0 1)

/-- Flux mass of the four-cell first-level `RT_2` instance. -/
noncomputable def firstLevelRT2Mass : Matrix (Fin 4 × Fin 15) (Fin 4 × Fin 15) ℝ :=
  blockDiagMatrix (fun _ : Fin 4 => rt2MassMatrix 1 0 1)

/-- Full coupled RHS for the two-cell `RT_1` instance with continuity matrix
`continuityExampleC`, arbitrary flux lift `cN`, arbitrary flux source,
assembled `P_1` pressure load and arbitrary continuity data. -/
noncomputable def twoCellRT1CoupledRHS
    (cN : Fin 2 × Fin 8 → ℝ) (fFlux : Fin 2 × Fin 8 → ℝ)
    (f : Fin 2 → R2PolyR) (fContinuity : Fin 1 → ℝ) :
    (Fin 2 × Fin 8 → ℝ) × (Sum (Fin 2 × Fin 3) (Fin 1) → ℝ) :=
  globalCoupledRHS twoCellRT1Mass (fun _ : Fin 2 => constraintMatrixRT1)
    continuityExampleC cN fFlux (globalLoadVectorP1 f) fContinuity

/-- Full coupled RHS for the two-cell `RT_2` instance with all-moment
continuity matrix `sharedFaceMomentRT2C`, arbitrary flux lift `cN`, arbitrary
flux source, assembled `P_2` pressure load and arbitrary continuity data. -/
noncomputable def twoCellRT2CoupledRHS
    (cN : Fin 2 × Fin 15 → ℝ) (fFlux : Fin 2 × Fin 15 → ℝ)
    (f : Fin 2 → R2PolyR) (fContinuity : Fin 3 → ℝ) :
    (Fin 2 × Fin 15 → ℝ) × (Sum (Fin 2 × Fin 6) (Fin 3) → ℝ) :=
  globalCoupledRHS twoCellRT2Mass (fun _ : Fin 2 => constraintMatrixRT2R)
    sharedFaceMomentRT2C cN fFlux (globalLoadVectorP2 f) fContinuity

/-- Full coupled RHS for the four-cell first-level `RT_1` instance with the
six all-moment continuity rows `firstLevelContinuityC`. -/
noncomputable def firstLevelRT1CoupledRHS
    (cN : Fin 4 × Fin 8 → ℝ) (fFlux : Fin 4 × Fin 8 → ℝ)
    (f : Fin 4 → R2PolyR) (fContinuity : Fin 6 → ℝ) :
    (Fin 4 × Fin 8 → ℝ) × (Sum (Fin 4 × Fin 3) (Fin 6) → ℝ) :=
  globalCoupledRHS firstLevelRT1Mass (fun _ : Fin 4 => constraintMatrixRT1)
    firstLevelContinuityC cN fFlux (globalLoadVectorP1 f) fContinuity

/-- Full coupled RHS for the four-cell first-level `RT_2` instance with the
nine all-moment continuity rows `firstLevelContinuityRT2C`. -/
noncomputable def firstLevelRT2CoupledRHS
    (cN : Fin 4 × Fin 15 → ℝ) (fFlux : Fin 4 × Fin 15 → ℝ)
    (f : Fin 4 → R2PolyR) (fContinuity : Fin 9 → ℝ) :
    (Fin 4 × Fin 15 → ℝ) × (Sum (Fin 4 × Fin 6) (Fin 9) → ℝ) :=
  globalCoupledRHS firstLevelRT2Mass (fun _ : Fin 4 => constraintMatrixRT2R)
    firstLevelContinuityRT2C cN fFlux (globalLoadVectorP2 f) fContinuity

/-! ### Two-cell `RT_1` -/

/-- Lifted KKT equivalence for the two-cell `RT_1` coupled instance. -/
theorem twoCellRT1_lifted_kkt_iff
    (cN : Fin 2 × Fin 8 → ℝ) (fFlux : Fin 2 × Fin 8 → ℝ)
    (f : Fin 2 → R2PolyR) (fContinuity : Fin 1 → ℝ)
    (z : (Fin 2 × Fin 8 → ℝ) × (Sum (Fin 2 × Fin 3) (Fin 1) → ℝ)) :
    kktMapGen twoCellRT1Mass continuityExampleBstack (cN + z.1, z.2) =
        (fFlux, Sum.elim (globalLoadVectorP1 f) fContinuity) ↔
      kktMapGen twoCellRT1Mass continuityExampleBstack z =
        twoCellRT1CoupledRHS cN fFlux f fContinuity := by
  simpa [twoCellRT1CoupledRHS, continuityExampleBstack, twoCellRT1Mass]
    using globalCoupled_lifted_kkt_iff (W := twoCellRT1Mass)
      (B := fun _ : Fin 2 => constraintMatrixRT1)
      (C := continuityExampleC) cN fFlux (globalLoadVectorP1 f) fContinuity z

/-- Error equation for the two-cell `RT_1` coupled instance. -/
theorem twoCellRT1_lifted_error_equation
    {cN : Fin 2 × Fin 8 → ℝ} {fFlux : Fin 2 × Fin 8 → ℝ}
    {f : Fin 2 → R2PolyR} {fContinuity : Fin 1 → ℝ}
    {zH zI : (Fin 2 × Fin 8 → ℝ) × (Sum (Fin 2 × Fin 3) (Fin 1) → ℝ)}
    (hzH : kktMapGen twoCellRT1Mass continuityExampleBstack
      (cN + zH.1, zH.2) =
      (fFlux, Sum.elim (globalLoadVectorP1 f) fContinuity)) :
    kktMapGen twoCellRT1Mass continuityExampleBstack (kktErrorGen zH zI) =
      kktResidualGen twoCellRT1Mass continuityExampleBstack
        (fFlux, Sum.elim (globalLoadVectorP1 f) fContinuity)
        (cN + zI.1, zI.2) := by
  simpa [continuityExampleBstack, twoCellRT1Mass]
    using globalCoupled_lifted_error_equation (W := twoCellRT1Mass)
      (B := fun _ : Fin 2 => constraintMatrixRT1)
      (C := continuityExampleC) (cN := cN) (fFlux := fFlux)
      (fPressure := globalLoadVectorP1 f) (fContinuity := fContinuity)
      (zH := zH) (zI := zI) hzH

/-- Existence and uniqueness for the two-cell `RT_1` lifted coupled system. -/
theorem twoCellRT1_lifted_kkt_exists_unique
    (cN : Fin 2 × Fin 8 → ℝ) (fFlux : Fin 2 × Fin 8 → ℝ)
    (f : Fin 2 → R2PolyR) (fContinuity : Fin 1 → ℝ) :
    ∃! z : (Fin 2 × Fin 8 → ℝ) × (Sum (Fin 2 × Fin 3) (Fin 1) → ℝ),
      kktMapGen twoCellRT1Mass continuityExampleBstack (cN + z.1, z.2) =
        (fFlux, Sum.elim (globalLoadVectorP1 f) fContinuity) :=
  globalCoupled_lifted_kkt_exists_unique
    (blockDiagMatrix_quadPosDefGen (fun _ : Fin 2 => rt1MassMatrix 1 0 1)
      (fun _ => rt1MassMatrix_quadPosDef (a := 1) (b := 0) (c := 1)
        (by norm_num) (by norm_num)))
    continuityExampleBstack_mulVec_injective cN
    (fFlux, Sum.elim (globalLoadVectorP1 f) fContinuity)

/-! ### Two-cell `RT_2` -/

/-- Lifted KKT equivalence for the two-cell `RT_2` coupled instance. -/
theorem twoCellRT2_lifted_kkt_iff
    (cN : Fin 2 × Fin 15 → ℝ) (fFlux : Fin 2 × Fin 15 → ℝ)
    (f : Fin 2 → R2PolyR) (fContinuity : Fin 3 → ℝ)
    (z : (Fin 2 × Fin 15 → ℝ) × (Sum (Fin 2 × Fin 6) (Fin 3) → ℝ)) :
    kktMapGen twoCellRT2Mass sharedFaceMomentRT2Bstack (cN + z.1, z.2) =
        (fFlux, Sum.elim (globalLoadVectorP2 f) fContinuity) ↔
      kktMapGen twoCellRT2Mass sharedFaceMomentRT2Bstack z =
        twoCellRT2CoupledRHS cN fFlux f fContinuity := by
  simpa [twoCellRT2CoupledRHS, sharedFaceMomentRT2Bstack, twoCellRT2Mass]
    using globalCoupled_lifted_kkt_iff (W := twoCellRT2Mass)
      (B := fun _ : Fin 2 => constraintMatrixRT2R)
      (C := sharedFaceMomentRT2C) cN fFlux (globalLoadVectorP2 f)
      fContinuity z

/-- Error equation for the two-cell `RT_2` coupled instance. -/
theorem twoCellRT2_lifted_error_equation
    {cN : Fin 2 × Fin 15 → ℝ} {fFlux : Fin 2 × Fin 15 → ℝ}
    {f : Fin 2 → R2PolyR} {fContinuity : Fin 3 → ℝ}
    {zH zI : (Fin 2 × Fin 15 → ℝ) × (Sum (Fin 2 × Fin 6) (Fin 3) → ℝ)}
    (hzH : kktMapGen twoCellRT2Mass sharedFaceMomentRT2Bstack
      (cN + zH.1, zH.2) =
      (fFlux, Sum.elim (globalLoadVectorP2 f) fContinuity)) :
    kktMapGen twoCellRT2Mass sharedFaceMomentRT2Bstack (kktErrorGen zH zI) =
      kktResidualGen twoCellRT2Mass sharedFaceMomentRT2Bstack
        (fFlux, Sum.elim (globalLoadVectorP2 f) fContinuity)
        (cN + zI.1, zI.2) := by
  simpa [sharedFaceMomentRT2Bstack, twoCellRT2Mass]
    using globalCoupled_lifted_error_equation (W := twoCellRT2Mass)
      (B := fun _ : Fin 2 => constraintMatrixRT2R)
      (C := sharedFaceMomentRT2C) (cN := cN) (fFlux := fFlux)
      (fPressure := globalLoadVectorP2 f) (fContinuity := fContinuity)
      (zH := zH) (zI := zI) hzH

/-- Existence and uniqueness for the two-cell `RT_2` lifted coupled system. -/
theorem twoCellRT2_lifted_kkt_exists_unique
    (cN : Fin 2 × Fin 15 → ℝ) (fFlux : Fin 2 × Fin 15 → ℝ)
    (f : Fin 2 → R2PolyR) (fContinuity : Fin 3 → ℝ) :
    ∃! z : (Fin 2 × Fin 15 → ℝ) × (Sum (Fin 2 × Fin 6) (Fin 3) → ℝ),
      kktMapGen twoCellRT2Mass sharedFaceMomentRT2Bstack (cN + z.1, z.2) =
        (fFlux, Sum.elim (globalLoadVectorP2 f) fContinuity) :=
  globalCoupled_lifted_kkt_exists_unique
    (blockDiagMatrix_quadPosDefGen (fun _ : Fin 2 => rt2MassMatrix 1 0 1)
      (fun _ => rt2MassMatrix_quadPosDef (a := 1) (b := 0) (c := 1)
        (by norm_num) (by norm_num)))
    sharedFaceMomentRT2Bstack_mulVec_injective cN
    (fFlux, Sum.elim (globalLoadVectorP2 f) fContinuity)

/-! ### First-level `RT_1` -/

/-- Lifted KKT equivalence for the four-cell first-level `RT_1` instance. -/
theorem firstLevelRT1_lifted_kkt_iff
    (cN : Fin 4 × Fin 8 → ℝ) (fFlux : Fin 4 × Fin 8 → ℝ)
    (f : Fin 4 → R2PolyR) (fContinuity : Fin 6 → ℝ)
    (z : (Fin 4 × Fin 8 → ℝ) × (Sum (Fin 4 × Fin 3) (Fin 6) → ℝ)) :
    kktMapGen firstLevelRT1Mass firstLevelRT1Bstack (cN + z.1, z.2) =
        (fFlux, Sum.elim (globalLoadVectorP1 f) fContinuity) ↔
      kktMapGen firstLevelRT1Mass firstLevelRT1Bstack z =
        firstLevelRT1CoupledRHS cN fFlux f fContinuity := by
  simpa [firstLevelRT1CoupledRHS, firstLevelRT1Bstack, firstLevelRT1Mass]
    using globalCoupled_lifted_kkt_iff (W := firstLevelRT1Mass)
      (B := fun _ : Fin 4 => constraintMatrixRT1)
      (C := firstLevelContinuityC) cN fFlux (globalLoadVectorP1 f)
      fContinuity z

/-- Error equation for the four-cell first-level `RT_1` instance. -/
theorem firstLevelRT1_lifted_error_equation
    {cN : Fin 4 × Fin 8 → ℝ} {fFlux : Fin 4 × Fin 8 → ℝ}
    {f : Fin 4 → R2PolyR} {fContinuity : Fin 6 → ℝ}
    {zH zI : (Fin 4 × Fin 8 → ℝ) × (Sum (Fin 4 × Fin 3) (Fin 6) → ℝ)}
    (hzH : kktMapGen firstLevelRT1Mass firstLevelRT1Bstack
      (cN + zH.1, zH.2) =
      (fFlux, Sum.elim (globalLoadVectorP1 f) fContinuity)) :
    kktMapGen firstLevelRT1Mass firstLevelRT1Bstack (kktErrorGen zH zI) =
      kktResidualGen firstLevelRT1Mass firstLevelRT1Bstack
        (fFlux, Sum.elim (globalLoadVectorP1 f) fContinuity)
        (cN + zI.1, zI.2) := by
  simpa [firstLevelRT1Bstack, firstLevelRT1Mass]
    using globalCoupled_lifted_error_equation (W := firstLevelRT1Mass)
      (B := fun _ : Fin 4 => constraintMatrixRT1)
      (C := firstLevelContinuityC) (cN := cN) (fFlux := fFlux)
      (fPressure := globalLoadVectorP1 f) (fContinuity := fContinuity)
      (zH := zH) (zI := zI) hzH

/-- Existence and uniqueness for the four-cell first-level `RT_1` lifted
coupled system. -/
theorem firstLevelRT1_lifted_kkt_exists_unique
    (cN : Fin 4 × Fin 8 → ℝ) (fFlux : Fin 4 × Fin 8 → ℝ)
    (f : Fin 4 → R2PolyR) (fContinuity : Fin 6 → ℝ) :
    ∃! z : (Fin 4 × Fin 8 → ℝ) × (Sum (Fin 4 × Fin 3) (Fin 6) → ℝ),
      kktMapGen firstLevelRT1Mass firstLevelRT1Bstack (cN + z.1, z.2) =
        (fFlux, Sum.elim (globalLoadVectorP1 f) fContinuity) :=
  globalCoupled_lifted_kkt_exists_unique
    (blockDiagMatrix_quadPosDefGen (fun _ : Fin 4 => rt1MassMatrix 1 0 1)
      (fun _ => rt1MassMatrix_quadPosDef (a := 1) (b := 0) (c := 1)
        (by norm_num) (by norm_num)))
    firstLevelRT1Bstack_mulVec_injective cN
    (fFlux, Sum.elim (globalLoadVectorP1 f) fContinuity)

/-! ### First-level `RT_2` -/

/-- Lifted KKT equivalence for the four-cell first-level `RT_2` instance. -/
theorem firstLevelRT2_lifted_kkt_iff
    (cN : Fin 4 × Fin 15 → ℝ) (fFlux : Fin 4 × Fin 15 → ℝ)
    (f : Fin 4 → R2PolyR) (fContinuity : Fin 9 → ℝ)
    (z : (Fin 4 × Fin 15 → ℝ) × (Sum (Fin 4 × Fin 6) (Fin 9) → ℝ)) :
    kktMapGen firstLevelRT2Mass firstLevelRT2Bstack (cN + z.1, z.2) =
        (fFlux, Sum.elim (globalLoadVectorP2 f) fContinuity) ↔
      kktMapGen firstLevelRT2Mass firstLevelRT2Bstack z =
        firstLevelRT2CoupledRHS cN fFlux f fContinuity := by
  simpa [firstLevelRT2CoupledRHS, firstLevelRT2Bstack, firstLevelRT2Mass]
    using globalCoupled_lifted_kkt_iff (W := firstLevelRT2Mass)
      (B := fun _ : Fin 4 => constraintMatrixRT2R)
      (C := firstLevelContinuityRT2C) cN fFlux (globalLoadVectorP2 f)
      fContinuity z

/-- Error equation for the four-cell first-level `RT_2` instance. -/
theorem firstLevelRT2_lifted_error_equation
    {cN : Fin 4 × Fin 15 → ℝ} {fFlux : Fin 4 × Fin 15 → ℝ}
    {f : Fin 4 → R2PolyR} {fContinuity : Fin 9 → ℝ}
    {zH zI : (Fin 4 × Fin 15 → ℝ) × (Sum (Fin 4 × Fin 6) (Fin 9) → ℝ)}
    (hzH : kktMapGen firstLevelRT2Mass firstLevelRT2Bstack
      (cN + zH.1, zH.2) =
      (fFlux, Sum.elim (globalLoadVectorP2 f) fContinuity)) :
    kktMapGen firstLevelRT2Mass firstLevelRT2Bstack (kktErrorGen zH zI) =
      kktResidualGen firstLevelRT2Mass firstLevelRT2Bstack
        (fFlux, Sum.elim (globalLoadVectorP2 f) fContinuity)
        (cN + zI.1, zI.2) := by
  simpa [firstLevelRT2Bstack, firstLevelRT2Mass]
    using globalCoupled_lifted_error_equation (W := firstLevelRT2Mass)
      (B := fun _ : Fin 4 => constraintMatrixRT2R)
      (C := firstLevelContinuityRT2C) (cN := cN) (fFlux := fFlux)
      (fPressure := globalLoadVectorP2 f) (fContinuity := fContinuity)
      (zH := zH) (zI := zI) hzH

/-- Existence and uniqueness for the four-cell first-level `RT_2` lifted
coupled system. -/
theorem firstLevelRT2_lifted_kkt_exists_unique
    (cN : Fin 4 × Fin 15 → ℝ) (fFlux : Fin 4 × Fin 15 → ℝ)
    (f : Fin 4 → R2PolyR) (fContinuity : Fin 9 → ℝ) :
    ∃! z : (Fin 4 × Fin 15 → ℝ) × (Sum (Fin 4 × Fin 6) (Fin 9) → ℝ),
      kktMapGen firstLevelRT2Mass firstLevelRT2Bstack (cN + z.1, z.2) =
        (fFlux, Sum.elim (globalLoadVectorP2 f) fContinuity) :=
  globalCoupled_lifted_kkt_exists_unique
    (blockDiagMatrix_quadPosDefGen (fun _ : Fin 4 => rt2MassMatrix 1 0 1)
      (fun _ => rt2MassMatrix_quadPosDef (a := 1) (b := 0) (c := 1)
        (by norm_num) (by norm_num)))
    firstLevelRT2Bstack_mulVec_injective cN
    (fFlux, Sum.elim (globalLoadVectorP2 f) fContinuity)

end HOFVM.PFRTTri

-- 红灯断言：应仅标准三公理（propext, Classical.choice, Quot.sound），无 sorryAx
#print axioms HOFVM.PFRTTri.kktShiftedRHS
#print axioms HOFVM.PFRTTri.kktShiftedRHS_eq_sub
#print axioms HOFVM.PFRTTri.kktMapGen_lift_flux
#print axioms HOFVM.PFRTTri.kkt_lifted_kkt_iff_shifted
#print axioms HOFVM.PFRTTri.kktResidual_lifted_eq_shifted
#print axioms HOFVM.PFRTTri.kkt_lifted_error_equation
#print axioms HOFVM.PFRTTri.kkt_shifted_error_equation
#print axioms HOFVM.PFRTTri.kkt_lifted_kkt_exists_unique
#print axioms HOFVM.PFRTTri.stackedConstraint_transpose_mulVec
#print axioms HOFVM.PFRTTri.globalCoupledShiftedRHS
#print axioms HOFVM.PFRTTri.globalCoupledRHS
#print axioms HOFVM.PFRTTri.globalCoupledRHS_eq_shifted
#print axioms HOFVM.PFRTTri.globalCoupled_lifted_kkt_iff
#print axioms HOFVM.PFRTTri.globalCoupled_lifted_residual_eq_shifted
#print axioms HOFVM.PFRTTri.globalCoupled_lifted_error_equation
#print axioms HOFVM.PFRTTri.globalCoupled_lifted_error_equation_shifted
#print axioms HOFVM.PFRTTri.globalCoupled_lifted_kkt_exists_unique
#print axioms HOFVM.PFRTTri.twoCellRT1CoupledRHS
#print axioms HOFVM.PFRTTri.twoCellRT2CoupledRHS
#print axioms HOFVM.PFRTTri.firstLevelRT1CoupledRHS
#print axioms HOFVM.PFRTTri.firstLevelRT2CoupledRHS
#print axioms HOFVM.PFRTTri.twoCellRT1_lifted_kkt_iff
#print axioms HOFVM.PFRTTri.twoCellRT1_lifted_error_equation
#print axioms HOFVM.PFRTTri.twoCellRT1_lifted_kkt_exists_unique
#print axioms HOFVM.PFRTTri.twoCellRT2_lifted_kkt_iff
#print axioms HOFVM.PFRTTri.twoCellRT2_lifted_error_equation
#print axioms HOFVM.PFRTTri.twoCellRT2_lifted_kkt_exists_unique
#print axioms HOFVM.PFRTTri.firstLevelRT1_lifted_kkt_iff
#print axioms HOFVM.PFRTTri.firstLevelRT1_lifted_error_equation
#print axioms HOFVM.PFRTTri.firstLevelRT1_lifted_kkt_exists_unique
#print axioms HOFVM.PFRTTri.firstLevelRT2_lifted_kkt_iff
#print axioms HOFVM.PFRTTri.firstLevelRT2_lifted_error_equation
#print axioms HOFVM.PFRTTri.firstLevelRT2_lifted_kkt_exists_unique
