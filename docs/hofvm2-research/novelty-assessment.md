# HOFVM-2 Research — Novelty Assessment (A/B/C vs closest prior art)

Bottom line up front: **the "cell-average-only + LS recovery + single-valued conservative flux" template is NOT novel — Blanc et al. 2024 already publish it.** Therefore HOFVM-2 cannot claim novelty at the template level. The defensible novelty is one of two *narrower* claims, each with a concrete falsifiable statement and a named closest-prior-art that it must beat.

---

## 0. The template is taken

| HOFVM ingredient | Already in Blanc et al. 2024 (JCP 518:113325) |
|---|---|
| Global unknowns = cell averages only | Yes (§3.3, unknowns are ū_i) |
| High-order polynomial recovered by neighbor LS | Yes (§3.3, `MᵀMa = Mᵀd` over stencil of (k+1)(k+2) cells) |
| Diagonal scaling to fix conditioning | Yes (scaling G, §3.3) |
| Single-valued conservative face flux | Yes (§3.1, F_iℓ = −F_jℓ) |
| Arbitrary order | Yes (numerically) |
| Patch/stencil growth with order | Yes (stencil rings grow to (k+1)(k+2)) |

What Blanc does **not** have (the only open doors):
1. No **convergence theorem** (only numerical order).
2. No **uniform spectral bound** c₀I ≤ MᵀWM ≤ C₀I on the recovery (the wall where HOFVM's own A3 sits).
3. No **symmetric** operator (explicitly non-symmetric, even nonlinear for positivity).
4. Requires interfaces on mesh edges + a star-shaped-like condition (H).

---

## Direction A — symmetric energy cell-centred FVM (cell-average-only)

**Claim.** A symmetric SPD operator with cell-average-only unknowns that is *strictly locally conservative on the primal mesh* and reproduces P_k, k≥2, exactly, with bounded stencil.

**Closest prior art.**
- Blanc et al. 2024 (10.1016/j.jcp.2024.113325) — same unknowns + conservation, but **non-symmetric**.
- Chen 2010 (10.1137/080720164) — high-order + locally conservative, but **FEM trial** (not cell-average-only), so symmetric-by-FEM is forfeited to Petrov–Galerkin.
- HHO Di Pietro–Ern 2015 (10.1016/j.crma.2014.10.013) — symmetric + conservative, but **cell+face** unknowns.
- MFD Beirão da Veiga et al. 2011 (10.1137/100807764) — symmetric + conservative, but **nodal** DOFs.
- Cockburn et al. 2009 HDG (10.1137/070706616) — symmetric + conservative, but **face traces**.

**Assessment.** Direction A is the *trichotomy* axis: every symmetric+conservative method adds unknowns; every cell-average-only+conservative method is non-symmetric. The claim "symmetric + cell-average-only + locally conservative + order≥2" is therefore either (a) **false** (a no-go), or (b) a genuinely new construction. Neither is established today.

**Falsifiable novelty statement (A).**
> *No linear, symmetric-positive-definite, exactly-locally-conservative finite-volume scheme with global unknowns equal to the cell averages alone, and with h-independent stencil radius, can reproduce all polynomials of degree 2 exactly (i.e. its consistency order is at most 1).*
> Refutation = one counterexample scheme. Confirmation = a theorem (which would *itself* be a publishable, novel, negative result that sharply separates HOFVM-2 from HHO/HDG/MFD).

**Verdict.** High theoretical value, but the *constructive* successor (if the no-go is true) collapses into Direction B, i.e. the novelty evaporates. Recommend resolving the no-go **first** (cheap: attempt a counterexample in 1D/2D); only if it is *false* does A become a real scheme direction.

---

## Direction B — hybrid flux-equilibrated moment FV

**Claim.** Few face moments + cell moments, static condensation, H(div)-exact flux.

**Closest prior art.** HHO (10.1515/cmam-2014-0018; 10.1016/j.crma.2014.10.013), HDG (10.1137/070706616), FCFV (10.1002/nme.5833), MFD (10.1137/100807764).

**Assessment.** **Not novel.** The repo's own design study scores it 1/5 on literature differentiation; the review (Di Pietro–Ern–Lemaire 2016) explicitly bridges HHO↔HDG↔high-order MFD up to equivalent stabilization. The *only* window is OP-4 (prove a strictly smaller face-moment set than P_{k-1}(F) that keeps consistency k+1 + uniform coercivity). Without that proof, B is a re-labeled HHO.

**Verdict.** Reject as a novelty claim; keep only as the *fallback* if the trichotomy no-go is proven and no symmetric cell-average-only scheme exists.

---

## Direction C — adaptive certified recovery FVM

**Claim.** A deterministic, mean-preserving, LS recovery whose (i) patch radius is bounded by R₀(k) on an explicit mesh class, (ii) sampling matrix satisfies c₀I ≤ MᵀWM ≤ C₀I **uniformly in h, K, patch geometry**, and (iii) selection is *certified* (σmin threshold), enabling a *proven* convergence theorem for the cell-average-only template.

**Closest prior art.**
- Blanc et al. 2024 (10.1016/j.jcp.2024.113325) — same recovery template, but **no certification, no spectral bound, no theorem**; stencil selection is heuristic ("shift so as not to cross the discontinuity").
- Wu–Xu–Pan 2026 (10.1016/j.jcp.2026.115009) — attacks mesh-shape constraints, but by **enriched cubic trial + relaxed test space** (a dual-partition/inf-sup mechanism), *not* by certifying LS recovery.
- Chen 2010 (10.1137/080720164) — high-order FVM, but FEM-based, no LS recovery.

**Assessment.** This is the **most defensible** novelty: it occupies the exact gap Blanc leaves open (no theorem, no spectral bound, no certification), and it does so by a mechanism (certified uniformly-well-conditioned mean-preserving recovery) that neither Blanc (heuristic LS) nor Wu–Xu–Pan (enriched trial) uses. It also converts HOFVM's *weakness* (A3 recovery spectral bound is only numerical) into the *contribution* (a proven bound).

**Falsifiable novelty statement (C).**
> *On the class of shape-regular polygonal meshes with patch radius ≤ R₀(k), there exists a deterministic mean-preserving recovery operator such that the cell-average sampling matrix satisfies c₀I ≤ MᵀWM ≤ C₀I with constants independent of h and of the patch, and the resulting cell-average-only FV scheme is provably O(h^k) in a broken-energy norm.*
> Refutation points: (i) an explicit mesh patch (bounded radius) where σmin(MᵀWM) → 0 as h→0 despite shape regularity; (ii) a proof that no bounded-patch recovery can be uniformly well-conditioned for k≥3 (the P3-needs-2-rings observation).

**Caveat (must be stated).** Direction C does **not** remove W3 (non-symmetric), W4/W7 (coercivity interval, L² blocked). It is an *upgrade* that removes only W1/W2/W9's sharpest edge (recovery dependence/conditioning). It is honest to present it as "the cell-average-only template, finally made provable", not as "a new method family".

---

## Recommendation

1. **Resolve OP-1 (trichotomy no-go) first** — one targeted counterexample search in 2D (a symmetric SPD cell-average-only P₂-reproducing conservative scheme) is decisive and cheap.
2. **If OP-1 is a no-go (likely):** the successor is Direction B in substance, and the novelty is *at most* OP-4 (minimal face-moment set). Expect this to be HHO-equivalent; be ready to concede novelty.
3. **If the goal is a *provable* cell-average-only high-order scheme** (the current HOFVM's natural completion): **Direction C**, with the certified-recovery spectral bound as the contribution, is the only defensible novelty, because it is the only place Blanc et al. 2024 has no result.
4. **Direction A as a *new scheme*** is only real if the no-go is *false*; otherwise it reduces to (a) a nice negative theorem + (b) Direction B.

**One-sentence recommendation:** Pursue **Direction C** as the successor's novelty (certified uniformly-well-conditioned mean-preserving recovery ⇒ first *proven* cell-average-only high-order FVM), while spending one week to settle the OP-1 trichotomy, which determines whether a genuinely symmetric successor is even possible.
