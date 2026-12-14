> **SUPERSEDED（2026-12-14 彻底封存）**：属已封存的 LS+SIPG 旧主线/旧方向，仅作历史参考。
> 新主线（高阶 SPD 能量格式）见仓库根 `README.md` 与 `docs/energy-format-workflow.md`。

# Bramble–Hilbert / Sobolev approximation: scoping + formalization plan

Status: SCOPING / feasibility investigation (read-only). Date: 2026-12.

Goal: discharge the **Assumption 4 / Proposition 6** binder (`hdata` in
`HOFVM/RecoverySpectral.lean` `moment_remainder_le`) unconditionally, i.e. prove the
Sobolev approximation property of the reconstruction
$$\\|u-I_hu\\|_{L^2(K)} + h_K\\|\\nabla(u-I_hu)\\|_{L^2(K)} \\le C\\,h_K^{k+1}\\,|u|_{H^{k+1}(\\omega_K)}.$$

---

## 0. What the open goal actually is (in Lean terms)

`moment_remainder_le` is **conditional on two binders**; the Bramble–Hilbert content lives
entirely in the second one:

```lean
theorem moment_remainder_le (h : RecoverySpectralBound A W)
    (μ : (Fin N → ℝ) →ₗ[ℝ] ℝ) (s E : ℝ) (hs : 0 ≤ s) (hE : 0 ≤ E)
    (hμ  : ∀ v : Fin N → ℝ, |μ v| ^ 2 ≤ s ^ 2 * sqNorm v)          -- (i) moment Lipschitz / scaling
    (b : Fin M → ℝ) (d_ref : Fin N → ℝ)
    (hdata : sqNorm ((Aᵀ * W).mulVec (b - A.mulVec d_ref)) ≤ E ^ 2)  -- (ii) Bramble–Hilbert input
    : |μ (lsRecoverW A W b) - μ d_ref| ≤ s * (E / h.c0)
```

* `b` = scaled cell-average moments of `u`; `A.mulVec d_ref` = cell averages of the reference
  polynomial `πu` (Taylor/Bramble–Hilbert projection `d_ref`).
* `hdata` is **exactly** the claim “the scaled data residual of `u − πu` is `≤ E²`”.
* Discharging `hdata` with `E = C h_K^{k+1} |u|` is the Bramble–Hilbert lemma.
* `hμ` is polynomial scaling `s = α! h_K^{-|α|}` (reproduction side, see `Recovery.lean` /
  `RecoveryP1/P2.lean` and `coeffMoment_sq_le`).

`HOFVM/ReconApprox.lean` already formalizes the **algebraic bridge** moment-remainder →
eq:approx-local / eq:approx-global (over *discrete* L² / broken-H¹ norms, 0 sorry). So the only
analysis piece left open is the **local polynomial-approximation (Bramble–Hilbert) lemma** and
its conversion to the cell-average/moment bound `E ≤ C h^{k+1}|u|`.

---

## 1. Mathlib v4.35.0 — what exists (checked locally under `.lake/packages/mathlib/Mathlib/`)

| Need | Mathlib status |
|---|---|
| `BrambleHilbert` | **absent** (no file, no decl). |
| Poincaré (functional analysis) | **absent** (only `PoincareConjecture` in topology). |
| Sobolev spaces | **whole-space only**, Fourier/Bessel-potential based: `Analysis/Distribution/Sobolev.lean` (`TemperedDistribution.MemSobolev s p`, `besselPotential`), `Analysis/FunctionalSpaces/BesselPotentialSpace.lean` (`BesselPotentialSpace H^{s,p}(E,F)`, complete, `InnerProductSpace` for `p=2`). **No `W^{k,p}(Ω)` on a bounded domain.** |
| Sobolev embeddings | `Analysis/FunctionalSpaces/SobolevInequality.lean` (`eLpNorm_le_eLpNorm_fderiv*`, Gagliardo–Nirenberg–Sobolev). |
| Polynomial density in Sobolev | **absent**. |
| Trace / trace inequality | **absent**. |
| Star-shaped / patch shape | **present**: `StarConvex` in `Analysis/Convex/Star.lean` (`starConvex_iff_segment_subset`, `segment_subset`, …). |
| Taylor / Fréchet calculus | **present and already used by hofvm**: `Analysis/Calculus/Taylor`, `ContDiff`, `iteratedFDeriv`, `ContinuousMultilinearMap.opNorm`, `iteratedDeriv`. |
| Smooth approx in Lp (mollifiers) | `Analysis/Normed/Lp/SmoothApprox.lean`. |

**Verdict:** Mathlib gives the *calculus* layer (Taylor, `ContDiff`, `iteratedFDeriv`, `StarConvex`)
but **no** Bramble–Hilbert, no bounded-domain Sobolev, no Poincaré, no trace. The paper's proof
(“a `P_k` Taylor/Bramble–Hilbert projection”) cannot be quoted from Mathlib.

---

## 2. External libraries worth porting

### 2.1 EllipticPDE — `alejandro-soto-franco/EllipticPDE`
**Toolchain: `leanprover/lean4:v4.35.0` — SAME as hofvm** (port is near-mechanical, possibly
clean import). Relevant decls:

* `EllipticPdes.Sobolev.Wkp` — `W^{k,p}(U)` on a domain `U`, as a closed submodule of the graph
  space `WkpGraph` (weak derivatives cut out by test-function constraints). Theses:
  `isClosed_Wkp`, `Wkp.completeSpace`, `mem_Wkp_iff`, `norm_Wkp_eq`, `Wkp_zero_eq_top`.
  → this is the *faithful* Sobolev seminorm `|u|_{H^{k+1}(ω_K)}` (Option B).
* `EllipticPdes.Poincare.BoundedDomain.poincare_H01_of_bounded` — Poincaré on a bounded domain.
* `EllipticPdes.Poincare/*` (`OneDim`, `BoxSlice`, `Slab`, `GraphBounded`, `Density`) — the
  slicing-based Poincaré machinery that is the workhorse for a *genuine* star-shaped-domain
  Bramble–Hilbert.
* `EllipticPdes.Sobolev.GraphDense` / `Extension.GlobalApproximation` — smooth/compact-supported
  density in the graph Sobolev space (needed to transfer polynomial reproduction to Sobolev).

### 2.2 PDEAtlas — `lean-dojo/PDEAtlas`
**Toolchain: `leanprover/lean4:v4.36.0` (one minor ahead — small adaptations on port).**
It is a large Blueprint framework; extract only the 2–3 approximation lemmas, not the framework:

* `PDE.Analysis.Approximation.PolynomialRemainder` — `abs_sub_eval_le_of_lipschitz`,
  `abs_sub_eval_le_of_nodes`, `abs_sub_interpolate_le`: 1-D polynomial/Lagrange interpolation
  remainder with a **Lipschitz top derivative** (`|f − p| ≤ C |x−x₀|^{n+1}`).
* `PDE.Analysis.Approximation.LagrangeBounds` — `abs_sub_tensorLagrange_le`: the **2-D
  tensor-product** Lagrange remainder (`II = R₁(x,y) + ∑ pᵢ(x) R₂(xᵢ,y)`). This is the concrete
  multi-variable polynomial-approximation bound hofvm needs; it matches hofvm's existing
  segment/tensor Taylor machinery (`Taylor.lean`, `EndToEndHigh` `taylorGAvg3/4`).
* `Blueprint/Chapters/Sobolev/Trace` + `SobolevSpace.VectorValued.Trace.C1.traceLp*` —
  trace operator with `norm_traceLp_le` (for the jump/trace estimates in (iii), only needed
  later / not for the A4 core).
* `Blueprint/Chapters/Sobolev/Inequalities/PoincareHardy` and `Sobolev/Approximation` — Poincaré
  + smooth-density, mirroring EllipticPDE.

### 2.3 Porting granularity (recommended)
Port **one file** worth of content: the 1-D + tensor Lagrange remainder from PDEAtlas
(`PolynomialRemainder` + `LagrangeBounds`), expressed against Mathlib `ContDiff`/`iteratedFDeriv`
+ `StarConvex`. That is the minimum that discharges `hdata`. EllipticPDE's `Wkp`+`Poincare` is
the *optional* long-horizon upgrade to true Sobolev seminorms.

---

## 3. The target theorem (honest statement, two levels)

**Faithful target (Assumption 4, paper eq:approx-local):** for `u ∈ H^{k+1}(ω_K)` with
star-shaped patch `ω_K` of diameter `O(h_K)`:

```
‖u − p‖_{L²(ω_K)} + h_K ‖∇(u − p)‖_{L²(ω_K)} ≤ C h_K^{k+1} |u|_{H^{k+1}(ω_K)}
```
for some `p ∈ P_k` (the averaged-Taylor/Bramble–Hilbert projection), which then yields
`hdata` via the moment/cell-average bound
`sqNorm ((Aᵀ*W).mulVec (b − A.mulVec d_ref)) ≤ (C h_K^{k+1} |u|_{H^{k+1}(ω_K)})²`.

**Pragmatic target (matches hofvm's established convention):** replace the Sobolev seminorm by
the pointwise `C^{k+1}` seminorm `M = sup_{x∈ω_K} ‖iteratedFDeriv ℝ (k+1) u x‖` — exactly what
`EndToEnd.lean` / `EndToEndHigh.lean` / `DefectBoundsR.lean` already assume (`hM : ∀ x, ‖…‖ ≤ M`).
The lemma to prove is a **multi-variable Taylor moment bound**:

```lean
theorem moment_remainder_bh_le {u : (Fin 2 → ℝ) → ℝ} {k : ℕ} {hK M C : ℝ}
    (hu : ContDiff ℝ (k+1) u)
    (hM : ∀ x ∈ ωK, ‖iteratedFDeriv ℝ (k+1) u x‖ ≤ M)
    (hdiam : diam ωK ≤ C * hK) :
    sqNorm ((Aᵀ * W).mulVec (b u - A.mulVec (taylorCoeffs k u))) ≤ (C' * hK^(k+1) * M) ^ 2
```
where `b u` are the cell averages of `u`, `taylorCoeffs k u` the Taylor coefficients at `x_K`.
This **discharges `hdata` with `E = C' hK^(k+1) M`** and composes directly with
`moment_remainder_le` + `coeffMoment_remainder_le`.

---

## 4. Step-by-step breakdown (hard steps flagged ⚠)

**Stage A — reuse what exists (already done, 0 new work):**
1. `moment_remainder_le` / `moment_remainder_sq_le` / `coeffMoment_remainder_le` (the bridge).
2. `ReconApprox.lean` (moment-remainder → eq:approx-local / eq:approx-global bridge).
3. `Taylor.lean` (`abs_taylor_remainder_le`, 1-D Lagrange remainder), `TaylorGeneric.lean`
   (generic `(k,j)` family), `EndToEndHigh` (`taylorGAvg3/4`).
4. Polynomial reproduction + `α! h^{-|α|}` scaling in `Recovery.lean` (discharges `hμ`).

**Stage B — the actual open piece (one session):**
5. **⚠ (hard) 2-D tensor Taylor remainder with `C^{k+1}` seminorm.** Port/adapt PDEAtlas
   `abs_sub_tensorLagrange_le` (Lipschitz top derivative) to `ContDiff ℝ (k+1)` + the
   `iteratedFDeriv` op-norm bound. This is the crux: Mathlib's `taylor`/`FTaylorSeries`
   remainder is integral-form; converting to a clean `C' h^{k+1} M` pointwise bound is the work.
6. **⚠ (medium) moment integration lemma.** `‖monomial ξ^α‖_{L¹(ω_K)} ≤ C h_K^{|α|} |ω_K|`
   (polynomial-scale over the scaled patch). Pure algebra + the normalized-basis scaling.
7. Compose 5+6 into `moment_remainder_bh_le`; instantiate `moment_remainder_le` with
   `E = C' hK^{k+1} M` to get the **unconditional** moment-remainder bound.

**Stage C — faithful Sobolev upgrade (long horizon, optional):**
8. **⚠ (very hard) port `Wkp`** (EllipticPDE) for a true `W^{k+1,2}(ω_K)` seminorm, or bridge to
   Mathlib `BesselPotentialSpace` via a domain-restriction + extension.
9. **⚠ (very hard) star-shaped Poincaré** (EllipticPDE `Poincare/*` slicing) + induction on `k`
   to get the genuine Bramble–Hilbert (Poincaré ⇒ polynomial-approximation of order `k`).
10. Trace/jump estimates (PDEAtlas `Trace.C1.traceLp`) — only needed for the *broken*-H¹ /
    consistency leg, not for the A4 core.

---

## 5. Feasibility verdict

**One-session achievable:** Stage B (steps 5–7) — the pragmatic `C^{k+1}` moment bound. hofvm's
entire codebase already lives in the pointwise-`ContDiff`/`iteratedFDeriv` world, so the
pragmatic target **is** the project's natural theorem; the only new analysis is a 2-D tensor
Taylor remainder with a seminorm bound, and PDEAtlas's `LagrangeBounds` is a working template.

**Long-horizon / multi-session:** Stage C — a *faithful* `|u|_{H^{k+1}(ω_K)}` statement requires
porting `W^{k,p}(Ω)` + star-shaped Poincaré, which is a standalone Sobolev library (EllipticPDE
is exactly that, at the same v4.35.0 toolchain, but it is a multi-thousand-line port with real
measure/integrability work).

**Recommended first step:** port `PDE.Analysis.Approximation.PolynomialRemainder` +
`LagrangeBounds` (tensor Lagrange remainder) into a new `HOFVM/BrambleHilbert.lean` written
against `ContDiff`/`iteratedFDeriv`/`StarConvex`, and prove `moment_remainder_bh_le`. That single
theorem closes the A4 gap end-to-end inside hofvm's existing conventions and is the smallest
verifiable unit with a red→green assertion (mutate `C'` to `C'/2` and check it fails).
