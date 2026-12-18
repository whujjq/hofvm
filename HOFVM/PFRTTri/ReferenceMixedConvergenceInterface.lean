/-
Copyright (c) 2026 Jage. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib

/-!
# Abstract mixed RT/P saddle-point convergence interface

This file supplies the P3/P4 **interface layer** for the mixed RT/P convergence
root.  It does not assume the locked `pf-rt-tri` scheme and does not assume any
LP/tuning-parameter hypothesis.  Instead, it isolates the objects that a concrete
global RT/P instance must provide:

* exact flux `q` and pressure `u`, discrete unknowns `q_h`, `u_h`;
* interpolation/projection maps `projFlux`, `projPressure` and their isometric
  inclusions into the continuous spaces;
* the discrete flux form `A` and divergence/constraint pairing `B`;
* a mixed error equation with explicit residual functionals `R_flux`, `R_pressure`;
* explicit stability, approximation, and consistency estimates;
* the mesh-size parameter `h`, declared order `k`, and data norm.

The main theorem `mixed_declared_order_error` combines those explicit estimates
into the declared-order bound

`‖q - q_h‖ + ‖u - u_h‖ ≤ C * h^k * dataNorm`,

with `C : ℝ` depending only on the explicit estimate constants (never on `h`).
The stability hypothesis is a statement about *residual error equations* (not a
restatement of the final interpolation error bound), so the template is not
tautological.

## Concrete instances still missing for `pf-rt-tri` (r = 1 / r = 2)

The following obligations are **not** discharged here; each must be supplied by
concrete Lean files before `pf-rt-tri` P3/P4 is closed:

1. **Global mesh / boundary family.**  A finite `Cell`/`Face` incidence structure
   with orientation signs, shared-face pairing, a boundary partition covering the
   declared Dirichlet/Neumann/mixed/pure-Neumann classes, and a mesh family
   `h_n → 0` with shape regularity.  Existing dyadic incidence is local geometry
   only.
2. **Global discrete solutions.**  Define `q`, `u`, `q_h`, `u_h` as the actual
   physical exact solution and the unique global KKT/weak-divergence solution for
   the assembled RT/P system, for both `r = 1` and `r = 2`.  The current Lean tree
   has local and block-diagonal KKT algebraic existence/uniqueness but no global
   assembled solutions with boundary rows.
3. **Real interpolation/projection and isometric embeddings.**  Instantiate
   `projFlux` by the canonical RT face-moment interpolation, `projPressure` by the
   pressure `L²` projection/interpolation, and `embedFlux`/`embedPressure` by the
   global piecewise `L²`/energy embeddings, proving
   `IsometricSubEmbedding`.  Local reference-cell interpolation and projection
   exist (`ReferenceInterpolationRT1/RT2`, `ReferencePressureProjection`), but
   global single-valued piecing, the commuting-divergence diagram, and global
   `L²` approximation estimates are missing.
4. **Concrete discrete forms and error equation.**  Define global `A` and `B`
   from the actual assembled mass/weak-constraint operators and derive
   `MixedErrorEquation P R_flux R_pressure` from the global KKT/weak-divergence
   equations.  No physical global load/residual consistency definition is
   currently present.
5. **Global stability.**  Discharge `StabilityEstimate P C_stab` with an
   `h`-independent constant, e.g. from a uniform kernel inf-sup estimate for `A`
   together with a uniform pressure inf-sup estimate for `B` (or the equivalent
   uniform Schur/KKT estimate) on the actual assembled boundary-class operator.
   `ReferenceGlobalCoupledAssembly` assumes injectivity of `Bstack`; it does not
   supply a mesh-uniform stability constant.
6. **Approximation estimates.**  Prove `ApproximationEstimate P C_app_flux
   C_app_pressure` in physical global norms at the declared order (`r+1` for both
   flux and pressure in the locked spec), connecting the existing local
   reference/affine Taylor bounds to the actual global interpolation operators
   and mesh family.  Existing dyadic/patch Taylor convergence results are
   diagnostics, not estimates for the discrete solution.
7. **Residual consistency.**  Prove `ResidualConsistency P R_flux R_pressure
   C_cons_flux C_cons_pressure` from load/weak-divergence consistency and any
   declared quadrature, with constants independent of `h`.  All three constants
   `C_stab`, `C_app_*`, `C_cons_*` must be uniform over the declared mesh family;
   no LP assumption and no tuning parameter is permitted.

The template below deliberately leaves items 1–7 as explicit parameters so that
the analytic skeleton is stable while the global concrete instances are built.
-/

namespace HOFVM.PFRTTri

/-- An additive inclusion of a discrete space into its continuous ambient space
    that preserves differences and the norm. -/
structure IsometricSubEmbedding {E F : Type*}
    [NormedAddCommGroup E] [NormedAddCommGroup F] (ι : E → F) : Prop where
  map_sub : ∀ x y : E, ι (x - y) = ι x - ι y
  norm_eq : ∀ x : E, ‖ι x‖ = ‖x‖

/-- Abstract mixed RT/P convergence problem at a fixed mesh/order parameter.
    The type parameters are the continuous flux/pressure spaces `X`, `M` and
    the discrete flux/pressure spaces `Vh`, `Wh`. -/
structure MixedConvergenceInterface (X M Vh Wh : Type*)
    [NormedAddCommGroup X] [NormedAddCommGroup M]
    [NormedAddCommGroup Vh] [NormedAddCommGroup Wh] where
  /-- Exact flux `q`. -/
  q : X
  /-- Exact pressure `u`. -/
  u : M
  /-- Discrete flux unknown `q_h`. -/
  q_h : Vh
  /-- Discrete pressure unknown `u_h`. -/
  u_h : Wh
  /-- RT flux interpolation/projection `I_h`. -/
  projFlux : X → Vh
  /-- Pressure interpolation/`L²` projection `J_h`. -/
  projPressure : M → Wh
  /-- Inclusion of the discrete flux space into the continuous flux space. -/
  embedFlux : Vh → X
  /-- Inclusion of the discrete pressure space into the continuous pressure space. -/
  embedPressure : Wh → M
  /-- Discrete flux bilinear form (RT mass/flux form). -/
  A : Vh → Vh → ℝ
  /-- Discrete flux-pressure/constraint pairing. -/
  B : Vh → Wh → ℝ
  /-- Mesh-size parameter `h`. -/
  h : ℝ
  /-- Declared convergence order `k`. -/
  k : ℕ
  /-- Data/regularity norm controlling the declared-order rate. -/
  dataNorm : ℝ

/-- Discrete flux error relative to the interpolation: `I_h q - q_h`. -/
def fluxError {X M Vh Wh : Type*}
    [NormedAddCommGroup X] [NormedAddCommGroup M]
    [NormedAddCommGroup Vh] [NormedAddCommGroup Wh]
    (P : MixedConvergenceInterface X M Vh Wh) : Vh :=
  P.projFlux P.q - P.q_h

/-- Discrete pressure error relative to the pressure interpolation/projection:
    `J_h u - u_h`. -/
def pressureError {X M Vh Wh : Type*}
    [NormedAddCommGroup X] [NormedAddCommGroup M]
    [NormedAddCommGroup Vh] [NormedAddCommGroup Wh]
    (P : MixedConvergenceInterface X M Vh Wh) : Wh :=
  P.projPressure P.u - P.u_h

/-- Flux approximation estimate:
    `‖q - I_h q‖ ≤ C_flux * h^k * dataNorm` (in the ambient norm). -/
def FluxApproxEstimate {X M Vh Wh : Type*}
    [NormedAddCommGroup X] [NormedAddCommGroup M]
    [NormedAddCommGroup Vh] [NormedAddCommGroup Wh]
    (P : MixedConvergenceInterface X M Vh Wh) (C_flux : ℝ) : Prop :=
  ‖P.q - P.embedFlux (P.projFlux P.q)‖ ≤ C_flux * P.h ^ P.k * P.dataNorm

/-- Pressure approximation estimate:
    `‖u - J_h u‖ ≤ C_pressure * h^k * dataNorm` (in the ambient norm). -/
def PressureApproxEstimate {X M Vh Wh : Type*}
    [NormedAddCommGroup X] [NormedAddCommGroup M]
    [NormedAddCommGroup Vh] [NormedAddCommGroup Wh]
    (P : MixedConvergenceInterface X M Vh Wh) (C_pressure : ℝ) : Prop :=
  ‖P.u - P.embedPressure (P.projPressure P.u)‖ ≤
    C_pressure * P.h ^ P.k * P.dataNorm

/-- Combined approximation data for flux and pressure. -/
structure ApproximationEstimate {X M Vh Wh : Type*}
    [NormedAddCommGroup X] [NormedAddCommGroup M]
    [NormedAddCommGroup Vh] [NormedAddCommGroup Wh]
    (P : MixedConvergenceInterface X M Vh Wh)
    (C_flux C_pressure : ℝ) : Prop where
  flux_bound : FluxApproxEstimate P C_flux
  pressure_bound : PressureApproxEstimate P C_pressure

/-- Mixed saddle-point error equation for the discrete errors `e_q = I_h q - q_h`
    and `e_u = J_h u - u_h`:

    `A e_q v + B v e_u = R_flux v` for all flux tests `v`,
    `B e_q χ = R_pressure χ` for all pressure tests `χ`.

    The residuals `R_flux`, `R_pressure` are explicit; they encode load,
    divergence, boundary, and quadrature consistency. -/
def MixedErrorEquation {X M Vh Wh : Type*}
    [NormedAddCommGroup X] [NormedAddCommGroup M]
    [NormedAddCommGroup Vh] [NormedAddCommGroup Wh]
    (P : MixedConvergenceInterface X M Vh Wh)
    (R_flux : Vh → ℝ) (R_pressure : Wh → ℝ) : Prop :=
  (∀ v : Vh, P.A (fluxError P) v + P.B v (pressureError P) = R_flux v) ∧
  (∀ χ : Wh, P.B (fluxError P) χ = R_pressure χ)

/-- Explicit residual consistency estimates:
    `|R_flux v| ≤ C_cons_flux * h^k * dataNorm * ‖v‖` and
    `|R_pressure χ| ≤ C_cons_pressure * h^k * dataNorm * ‖χ‖`. -/
structure ResidualConsistency {X M Vh Wh : Type*}
    [NormedAddCommGroup X] [NormedAddCommGroup M]
    [NormedAddCommGroup Vh] [NormedAddCommGroup Wh]
    (P : MixedConvergenceInterface X M Vh Wh)
    (R_flux : Vh → ℝ) (R_pressure : Wh → ℝ)
    (C_cons_flux C_cons_pressure : ℝ) : Prop where
  flux_bound : ∀ v : Vh,
    |R_flux v| ≤ C_cons_flux * P.h ^ P.k * P.dataNorm * ‖v‖
  pressure_bound : ∀ χ : Wh,
    |R_pressure χ| ≤ C_cons_pressure * P.h ^ P.k * P.dataNorm * ‖χ‖

/-- Abstract mixed residual stability.  For every pair `(e_q, e_u)` satisfying
    the homogeneous/inhomogeneous mixed error equations with residuals bounded
    by `C_res_flux`, `C_res_pressure`, the product norm of the error is bounded
    by `C_stab * (C_res_flux + C_res_pressure) * h^k * D`.

    This is the discrete saddle-point stability estimate (Brezzi/KKT stability),
    stated for arbitrary residuals rather than for the final interpolation
    error, so it does not assume the convergence conclusion.  All constants are
    independent of `h`; specific `h`/`k`/`D` enter only as scalar parameters. -/
def MixedResidualStability {Vh Wh : Type*}
    [NormedAddCommGroup Vh] [NormedAddCommGroup Wh]
    (A : Vh → Vh → ℝ) (B : Vh → Wh → ℝ) (C_stab : ℝ) : Prop :=
  ∀ (e_q : Vh) (e_u : Wh) (R_flux : Vh → ℝ) (R_pressure : Wh → ℝ)
    (C_res_flux C_res_pressure h : ℝ) (k : ℕ) (D : ℝ),
    (∀ v : Vh, A e_q v + B v e_u = R_flux v) →
    (∀ χ : Wh, B e_q χ = R_pressure χ) →
    (∀ v : Vh, |R_flux v| ≤ C_res_flux * h ^ k * D * ‖v‖) →
    (∀ χ : Wh, |R_pressure χ| ≤ C_res_pressure * h ^ k * D * ‖χ‖) →
    ‖e_q‖ + ‖e_u‖ ≤
      C_stab * (C_res_flux + C_res_pressure) * h ^ k * D

/-- Stability specialization for a concrete interface `P`. -/
def StabilityEstimate {X M Vh Wh : Type*}
    [NormedAddCommGroup X] [NormedAddCommGroup M]
    [NormedAddCommGroup Vh] [NormedAddCommGroup Wh]
    (P : MixedConvergenceInterface X M Vh Wh) (C_stab : ℝ) : Prop :=
  MixedResidualStability P.A P.B C_stab

/-- **Abstract declared-order mixed error bound.**

    Explicit mixed error equation, residual consistency, stability, isometric
    embeddings, and approximation estimates imply

    `‖q - q_h‖ + ‖u - u_h‖ ≤ C * h^k * dataNorm`,

    where
    `C = C_app_flux + C_app_pressure + C_stab * (C_cons_flux + C_cons_pressure)`
    depends only on the explicit estimate constants. -/
theorem mixed_declared_order_error {X M Vh Wh : Type*}
    [NormedAddCommGroup X] [NormedAddCommGroup M]
    [NormedAddCommGroup Vh] [NormedAddCommGroup Wh]
    (P : MixedConvergenceInterface X M Vh Wh)
    (R_flux : Vh → ℝ) (R_pressure : Wh → ℝ)
    (C_app_flux C_app_pressure C_cons_flux C_cons_pressure C_stab : ℝ)
    (h_emb_flux : IsometricSubEmbedding P.embedFlux)
    (h_emb_pressure : IsometricSubEmbedding P.embedPressure)
    (h_approx : ApproximationEstimate P C_app_flux C_app_pressure)
    (h_cons : ResidualConsistency P R_flux R_pressure
      C_cons_flux C_cons_pressure)
    (h_stab : StabilityEstimate P C_stab)
    (h_err : MixedErrorEquation P R_flux R_pressure) :
    ‖P.q - P.embedFlux P.q_h‖ + ‖P.u - P.embedPressure P.u_h‖ ≤
      (C_app_flux + C_app_pressure +
        C_stab * (C_cons_flux + C_cons_pressure)) * P.h ^ P.k * P.dataNorm := by
  set H : ℝ := P.h ^ P.k with hH
  have h_discrete :
      ‖fluxError P‖ + ‖pressureError P‖ ≤
        C_stab * (C_cons_flux + C_cons_pressure) * H * P.dataNorm := by
    simpa only [hH] using
      h_stab (fluxError P) (pressureError P) R_flux R_pressure
        C_cons_flux C_cons_pressure P.h P.k P.dataNorm
        h_err.1 h_err.2 h_cons.flux_bound h_cons.pressure_bound
  have h_flux_embed :
      ‖P.embedFlux (P.projFlux P.q) - P.embedFlux P.q_h‖ =
        ‖fluxError P‖ := by
    rw [← h_emb_flux.map_sub]
    exact h_emb_flux.norm_eq (P.projFlux P.q - P.q_h)
  have h_pressure_embed :
      ‖P.embedPressure (P.projPressure P.u) - P.embedPressure P.u_h‖ =
        ‖pressureError P‖ := by
    rw [← h_emb_pressure.map_sub]
    exact h_emb_pressure.norm_eq (P.projPressure P.u - P.u_h)
  have h_flux :
      ‖P.q - P.embedFlux P.q_h‖ ≤
        C_app_flux * H * P.dataNorm + ‖fluxError P‖ := by
    have hdecomp :
        P.q - P.embedFlux P.q_h =
          (P.q - P.embedFlux (P.projFlux P.q)) +
            (P.embedFlux (P.projFlux P.q) - P.embedFlux P.q_h) := by
      abel
    calc
      ‖P.q - P.embedFlux P.q_h‖
          = ‖(P.q - P.embedFlux (P.projFlux P.q)) +
              (P.embedFlux (P.projFlux P.q) - P.embedFlux P.q_h)‖ := by
              rw [hdecomp]
      _ ≤ ‖P.q - P.embedFlux (P.projFlux P.q)‖ +
            ‖P.embedFlux (P.projFlux P.q) - P.embedFlux P.q_h‖ :=
              norm_add_le _ _
      _ = ‖P.q - P.embedFlux (P.projFlux P.q)‖ + ‖fluxError P‖ := by
              rw [h_flux_embed]
      _ ≤ C_app_flux * H * P.dataNorm + ‖fluxError P‖ := by
              simpa only [hH] using
                add_le_add_left h_approx.flux_bound ‖fluxError P‖
  have h_pressure :
      ‖P.u - P.embedPressure P.u_h‖ ≤
        C_app_pressure * H * P.dataNorm + ‖pressureError P‖ := by
    have hdecomp :
        P.u - P.embedPressure P.u_h =
          (P.u - P.embedPressure (P.projPressure P.u)) +
            (P.embedPressure (P.projPressure P.u) - P.embedPressure P.u_h) := by
      abel
    calc
      ‖P.u - P.embedPressure P.u_h‖
          = ‖(P.u - P.embedPressure (P.projPressure P.u)) +
              (P.embedPressure (P.projPressure P.u) -
                P.embedPressure P.u_h)‖ := by
              rw [hdecomp]
      _ ≤ ‖P.u - P.embedPressure (P.projPressure P.u)‖ +
            ‖P.embedPressure (P.projPressure P.u) -
              P.embedPressure P.u_h‖ :=
              norm_add_le _ _
      _ = ‖P.u - P.embedPressure (P.projPressure P.u)‖ +
            ‖pressureError P‖ := by
              rw [h_pressure_embed]
      _ ≤ C_app_pressure * H * P.dataNorm + ‖pressureError P‖ := by
              simpa only [hH] using
                add_le_add_left h_approx.pressure_bound ‖pressureError P‖
  calc
    ‖P.q - P.embedFlux P.q_h‖ + ‖P.u - P.embedPressure P.u_h‖
        ≤ (C_app_flux * H * P.dataNorm + ‖fluxError P‖) +
            (C_app_pressure * H * P.dataNorm + ‖pressureError P‖) :=
          add_le_add h_flux h_pressure
    _ = (C_app_flux + C_app_pressure) * H * P.dataNorm +
          (‖fluxError P‖ + ‖pressureError P‖) := by ring
    _ ≤ (C_app_flux + C_app_pressure) * H * P.dataNorm +
          C_stab * (C_cons_flux + C_cons_pressure) * H * P.dataNorm :=
          add_le_add_right h_discrete _
    _ = (C_app_flux + C_app_pressure +
          C_stab * (C_cons_flux + C_cons_pressure)) * H * P.dataNorm := by ring

/-- Flux-only corollary: the declared-order bound for the ambient flux error. -/
theorem mixed_flux_error_bound {X M Vh Wh : Type*}
    [NormedAddCommGroup X] [NormedAddCommGroup M]
    [NormedAddCommGroup Vh] [NormedAddCommGroup Wh]
    (P : MixedConvergenceInterface X M Vh Wh)
    (R_flux : Vh → ℝ) (R_pressure : Wh → ℝ)
    (C_app_flux C_app_pressure C_cons_flux C_cons_pressure C_stab : ℝ)
    (h_emb_flux : IsometricSubEmbedding P.embedFlux)
    (_h_emb_pressure : IsometricSubEmbedding P.embedPressure)
    (h_approx : ApproximationEstimate P C_app_flux C_app_pressure)
    (h_cons : ResidualConsistency P R_flux R_pressure
      C_cons_flux C_cons_pressure)
    (h_stab : StabilityEstimate P C_stab)
    (h_err : MixedErrorEquation P R_flux R_pressure) :
    ‖P.q - P.embedFlux P.q_h‖ ≤
      (C_app_flux + C_stab * (C_cons_flux + C_cons_pressure))
        * P.h ^ P.k * P.dataNorm := by
  set H : ℝ := P.h ^ P.k with hH
  have h_discrete :
      ‖fluxError P‖ + ‖pressureError P‖ ≤
        C_stab * (C_cons_flux + C_cons_pressure) * H * P.dataNorm := by
    simpa only [hH] using
      h_stab (fluxError P) (pressureError P) R_flux R_pressure
        C_cons_flux C_cons_pressure P.h P.k P.dataNorm
        h_err.1 h_err.2 h_cons.flux_bound h_cons.pressure_bound
  have h_eq_le :
      ‖fluxError P‖ ≤
        C_stab * (C_cons_flux + C_cons_pressure) * H * P.dataNorm := by
    have h_nonneg : 0 ≤ ‖pressureError P‖ := norm_nonneg _
    exact le_trans (le_add_of_nonneg_right h_nonneg) h_discrete
  have h_flux_embed :
      ‖P.embedFlux (P.projFlux P.q) - P.embedFlux P.q_h‖ =
        ‖fluxError P‖ := by
    rw [← h_emb_flux.map_sub]
    exact h_emb_flux.norm_eq (P.projFlux P.q - P.q_h)
  have hdecomp :
      P.q - P.embedFlux P.q_h =
        (P.q - P.embedFlux (P.projFlux P.q)) +
          (P.embedFlux (P.projFlux P.q) - P.embedFlux P.q_h) := by
    abel
  calc
    ‖P.q - P.embedFlux P.q_h‖
        = ‖(P.q - P.embedFlux (P.projFlux P.q)) +
            (P.embedFlux (P.projFlux P.q) - P.embedFlux P.q_h)‖ := by
            rw [hdecomp]
    _ ≤ ‖P.q - P.embedFlux (P.projFlux P.q)‖ +
          ‖P.embedFlux (P.projFlux P.q) - P.embedFlux P.q_h‖ :=
            norm_add_le _ _
    _ = ‖P.q - P.embedFlux (P.projFlux P.q)‖ + ‖fluxError P‖ := by
            rw [h_flux_embed]
    _ ≤ C_app_flux * H * P.dataNorm +
          C_stab * (C_cons_flux + C_cons_pressure) * H * P.dataNorm := by
            simpa only [hH] using
              add_le_add h_approx.flux_bound h_eq_le
    _ = (C_app_flux + C_stab * (C_cons_flux + C_cons_pressure))
          * H * P.dataNorm := by ring

/-- Pressure-only corollary: the declared-order bound for the ambient pressure
    error. -/
theorem mixed_pressure_error_bound {X M Vh Wh : Type*}
    [NormedAddCommGroup X] [NormedAddCommGroup M]
    [NormedAddCommGroup Vh] [NormedAddCommGroup Wh]
    (P : MixedConvergenceInterface X M Vh Wh)
    (R_flux : Vh → ℝ) (R_pressure : Wh → ℝ)
    (C_app_flux C_app_pressure C_cons_flux C_cons_pressure C_stab : ℝ)
    (_h_emb_flux : IsometricSubEmbedding P.embedFlux)
    (h_emb_pressure : IsometricSubEmbedding P.embedPressure)
    (h_approx : ApproximationEstimate P C_app_flux C_app_pressure)
    (h_cons : ResidualConsistency P R_flux R_pressure
      C_cons_flux C_cons_pressure)
    (h_stab : StabilityEstimate P C_stab)
    (h_err : MixedErrorEquation P R_flux R_pressure) :
    ‖P.u - P.embedPressure P.u_h‖ ≤
      (C_app_pressure + C_stab * (C_cons_flux + C_cons_pressure))
        * P.h ^ P.k * P.dataNorm := by
  set H : ℝ := P.h ^ P.k with hH
  have h_discrete :
      ‖fluxError P‖ + ‖pressureError P‖ ≤
        C_stab * (C_cons_flux + C_cons_pressure) * H * P.dataNorm := by
    simpa only [hH] using
      h_stab (fluxError P) (pressureError P) R_flux R_pressure
        C_cons_flux C_cons_pressure P.h P.k P.dataNorm
        h_err.1 h_err.2 h_cons.flux_bound h_cons.pressure_bound
  have h_eq_le :
      ‖pressureError P‖ ≤
        C_stab * (C_cons_flux + C_cons_pressure) * H * P.dataNorm := by
    have h_nonneg : 0 ≤ ‖fluxError P‖ := norm_nonneg _
    exact le_trans (le_add_of_nonneg_left h_nonneg) h_discrete
  have h_pressure_embed :
      ‖P.embedPressure (P.projPressure P.u) - P.embedPressure P.u_h‖ =
        ‖pressureError P‖ := by
    rw [← h_emb_pressure.map_sub]
    exact h_emb_pressure.norm_eq (P.projPressure P.u - P.u_h)
  have hdecomp :
      P.u - P.embedPressure P.u_h =
        (P.u - P.embedPressure (P.projPressure P.u)) +
          (P.embedPressure (P.projPressure P.u) - P.embedPressure P.u_h) := by
    abel
  calc
    ‖P.u - P.embedPressure P.u_h‖
        = ‖(P.u - P.embedPressure (P.projPressure P.u)) +
            (P.embedPressure (P.projPressure P.u) -
              P.embedPressure P.u_h)‖ := by
            rw [hdecomp]
    _ ≤ ‖P.u - P.embedPressure (P.projPressure P.u)‖ +
          ‖P.embedPressure (P.projPressure P.u) -
            P.embedPressure P.u_h‖ :=
            norm_add_le _ _
    _ = ‖P.u - P.embedPressure (P.projPressure P.u)‖ +
          ‖pressureError P‖ := by
            rw [h_pressure_embed]
    _ ≤ C_app_pressure * H * P.dataNorm +
          C_stab * (C_cons_flux + C_cons_pressure) * H * P.dataNorm := by
            simpa only [hH] using
              add_le_add h_approx.pressure_bound h_eq_le
    _ = (C_app_pressure + C_stab * (C_cons_flux + C_cons_pressure))
          * H * P.dataNorm := by ring

end HOFVM.PFRTTri

-- 红灯断言：应仅列标准三项公理（propext, Classical.choice, Quot.sound），无 sorryAx
#print axioms HOFVM.PFRTTri.mixed_declared_order_error
#print axioms HOFVM.PFRTTri.mixed_flux_error_bound
#print axioms HOFVM.PFRTTri.mixed_pressure_error_bound
