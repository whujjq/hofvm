# HOFVM-2 Research — Evidence Table (claim → source → status)

Status: **P** = PROVEN (with page/eq/thm); **N** = NUMERICALLY OBSERVED; **U** = UNVERIFIED (not found / paywalled / folklore).

## A. Claims about HOFVM's own weaknesses (W1–W10) and their literature grounding

| # | Claim | Source | Status |
|---|---|---|---|
| A1 | Cell-average-only + LS recovery + single-valued flux is a *known* template, not new | Blanc et al. 2024, §3.3 (LS recovery `MᵀMa=Mᵀd`, scaling G, stencil (k+1)(k+2)); §3.1 (conservative flux F_iℓ=−F_jℓ) | P |
| A2 | W1 (recovery dependence) is structural to the template | Blanc §3.3 (stencil must not cross discontinuity; "only works if enough cells"); HOFVM `Recovery` SVD+pinv | P (mechanism) |
| A3 | W2 (patch growth) mirrors Blanc's stencil growth | Blanc §3.3: stencil grows in rings until (k+1)(k+2) cells | P |
| A4 | W3 (non-symmetric eliminated operator) is the norm for cell-centred conservative schemes | Blanc Rem. 4.1 (nonlinear flux), §4 (non-symmetric); Breil–Maire 2007 (two temps per edge, non-symmetric); Wu–Gao–Dai 2012 (stabilized, non-symmetric) | P |
| A5 | Symmetric + locally conservative schemes *add* face/vertex unknowns | HHO (cell+face, symmetric coercive, conservative via reconstruction); MFD nodal (edge nodes); HDG (traces) | P |
| A6 | W7 (L² blocked at O(h^k) by cell-average-only test) — no Aubin–Nitsche lift | HOFVM `convergence-theorem.md` §5 (rem:scope); self-reported | P (self) |
| A7 | Blanc et al. prove NO convergence order (numerical only) | Blanc §5 (proves well-posedness of Picard + conservation only); §6 (accuracy "assessed") | P |
| A8 | HHO achieves energy O(h^{k+1}) and L² O(h^{k+2}) for variable diffusion | Di Pietro–Ern 2015, Thm 4.1 (energy), Thm 4.2 (L²) | P |
| A9 | HHO is locally conservative via reconstructed H(div) flux | Di Pietro–Ern–Lemaire 2016 review §1 ("locally conservative", ref [28]) | P |
| A10 | FVEM (primal) is NOT locally conservative; needs post-processing | Chen–Wang 2015 (flux recovery); standard FVEM literature | P |

## B. Claims about the "symmetric + cell-average-only + conservative" tension (Direction A)

| # | Claim | Source | Status |
|---|---|---|---|
| B1 | There is no published symmetric-SPD, cell-average-only, strictly-locally-conservative high-order scheme | Exhaustive search (OpenAlex/arXiv/publisher) found none; all symmetric+conservative methods use face/vertex unknowns (HHO/MFD/HDG); all cell-average-only conservative methods are non-symmetric (Blanc, Breil–Maire, MPFA, DDFV, linearity-preserving) | U (folklore / absence-of-evidence, not a theorem) |
| B2 | Symmetric energy form A=RᵀKR+S does not automatically give a single-valued face flux | HOFVM `hofvm2-design-study.md` §3 (Direction A risk ②) | P (self, structural) |
| B3 | FVEM (Petrov–Galerkin, test=P_0 on dual) gives a non-symmetric matrix | Standard FVEM theory; Chen 2010 combines FEM trial with FVM test precisely to recover conservation | P |

## C. Claims bounding the three directions

| # | Claim | Source | Status |
|---|---|---|---|
| C1 | Direction B (hybrid flux-equilibrated moment FV) is HHO/HDG/MFD up to equivalent stabilization | Di Pietro–Ern–Lemaire 2016 review (links HHO↔HDG↔high-order MFD); Cockburn et al. 2009 | P |
| C2 | Direction C (adaptive certified recovery) is *not* in Blanc (no certification, no spectral bound, no bounded-patch guarantee) | Blanc §3.3 (fixed stencil size, Givens LS, heuristic shift) — no σmin certification, no c₀I≤MᵀWM≤C₀I | P (absence in source) |
| C3 | Wu–Xu–Pan 2026 removes mesh-shape constraint by enriched cubic trial + relaxed test, a different mechanism than LS-recovery certification | Wu–Xu–Pan 2026 abstract | P (abstract) |
| C4 | Chen 2010 high-order FV is FEM-based (not cell-average-only, no LS recovery) | Chen 2010 abstract (zbMATH Zbl 1261.65109) | P |

## D. Numerical-verification checks performed on the primary sources

| # | Check | Result |
|---|---|---|
| D1 | HHO gradient reconstruction (Eq. 2) is a local Neumann problem with κ-weighted RHS — consistent, order k+1 | Confirmed from hal-01023302 text |
| D2 | HHO stabilization (Eq. 6/10) is a LS penalty on face mismatch, symmetric PSD, polynomially consistent | Confirmed |
| D3 | Blanc flux: two-point γℓ≥0 (α_gi,α_gj>0 via assumption (H)) + remainder r_iℓ = −r_jℓ ⇒ antisymmetry | Confirmed from cea-04211874 §3.1 |
| D4 | Blanc Taylor reconstruction integrates (4) over cells to match cell averages — mean-based, not point-based | Confirmed |
| D5 | Blanc positivity splitting r⁺,r⁻ yields two-point nonlinear flux, non-symmetric | Confirmed §4 |

## E. Unverified / flagged items
- Blanc et al. *error estimate*: none given (only "O(h^k)" truncation for the *exact* flux, §3.1) — the scheme's order is asserted via numerical experiments, not proven.
- Chen 2010 full formulation (whether the FEM trial is conforming or nonconforming, and the exact dual-mesh conservation statement) — paywalled; only abstract/zbMATH read.
- Wu–Gao–Dai 2012 error-estimate assumptions — paywalled; abstract-level.
- Wu–Xu–Pan 2026 — paywalled; abstract-level. Verify whether its "relaxed test space" implies symmetry or not.
