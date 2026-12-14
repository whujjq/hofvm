# HOFVM-2 Research — 11-Dimension Comparative Evidence Matrix

Legend for status: **P** = PROVEN (theorem in primary source); **N** = NUMERICALLY OBSERVED; **U** = UNVERIFIED/not stated. A "P/N" means theorem + supporting numerics.

Scheme columns (in order of closeness to HOFVM):
- **HOFVM** (current scheme, repo canonical operator)
- **BLANC24** = Blanc–Hermeline–Labourasse–Patela 2024 (JCP 518:113325)
- **CHEN10** = Chen 2010 (SINUM 47(6))
- **WGD12** = Wu–Gao–Dai 2012 (JCP 231(21))
- **WXP26** = Wu–Xu–Pan 2026 (JCP 562)
- **HHO** = Di Pietro–Ern–Lemaire 2014/2015/2016
- **HDG** = Cockburn–Gopalakrishnan–Lazarov 2009
- **FCFV** = Sevilla–Giacomini–Huerta 2018
- **MFD** = Beirão da Veiga–Lipnikov–Manzini 2011 (nodal)
- **VEM** = Beirão da Veiga et al. 2013

## Dimension 1 — Global/local unknowns
| Scheme | Global unknowns | Local (eliminable) | Status |
|---|---|---|---|
| HOFVM | cell averages only | internal moments m,H (LS recovery) | P (definition) |
| BLANC24 | cell averages only | polynomial coeffs (LS recovery) | P (§3.3) |
| CHEN10 | FEM DOFs (conforming/nonconforming) | none | P |
| WGD12 | cell centres | vertex unknowns (interpolated away) | P |
| WXP26 | FEM DOFs (enriched cubic) | none | P |
| HHO | cell P_k + face P_{k-1} | cell P_k (static condensation) | P (Eq. 4–5) |
| HDG | face traces | cell solution+gradient (local solve) | P |
| FCFV | face values (P_0) | cell solution+gradient (local solve) | P |
| MFD | edge Gauss–Lobatto node values + interior moments | none (nodal) | P |
| VEM | vertex/edge DOFs (H¹-conforming) | internal (implicit) | P |

## Dimension 2 — Reconstruction methodology
| Scheme | Reconstruction | Status |
|---|---|---|
| HOFVM | mean-preserving Taylor polynomial fitted by neighbor-LS (SVD+pinv, scaled basis) | P |
| BLANC24 | degree-k polynomial LS-fitted to cell averages over stencil of (k+1)(k+2) cells; diagonal scaling G; Givens solve | P (§3.3) |
| CHEN10 | none — uses FEM basis directly | P |
| WGD12 | vertex interpolation via linearity-preserving weights | P |
| WXP26 | enriched cubic trial space; relaxed dual partition | P |
| HHO | local discrete gradient/potential reconstruction via local Neumann problem | P (Eq. 2, Eq. 6) |
| HDG | local solvers for (u,grad u) given trace | P |
| FCFV | element-by-element mixed solve | P |
| MFD | local consistency condition exact for polynomials | P |
| VEM | computable polynomial projection of virtual functions | P |

## Dimension 3 — Non-isotropic (anisotropic) diffusion
| Scheme | Treatment | Status |
|---|---|---|
| HOFVM | Λ constant SPD in theorem; variable Λ = open (quadrature/σmax) | P (constant) / U (variable) |
| BLANC24 | full tensor via κᵀn substitution in normal decomposition | P (construction) / N (accuracy) |
| CHEN10 | isotropic/constant (not the focus) | U |
| WGD12 | full anisotropic tensor | P |
| WXP26 | anisotropic on polygons | P (claimed) / N |
| HHO | full tensor, explicit ρ_T = λmax/λmin tracking | P (Lemma 3.2, Thm 3.1) |
| HDG | tensor (variable) | P |
| FCFV | tensor (mixed) | P |
| MFD | full tensor | P |
| VEM | full tensor | P |

## Dimension 4 — Discontinuous-coefficient treatment
| Scheme | Treatment | Status |
|---|---|---|
| HOFVM | single polynomial per cell, NOT interface-aware (W8) | U (conjecture) |
| BLANC24 | discontinuities must coincide with mesh edges; stencil forbidden to cross κ-discontinuity | P (§2, §3.3) / N |
| CHEN10 | not addressed | U |
| WGD12 | harmonic averaging points at interfaces; discontinuity-dependent weights avoided | P |
| WXP26 | not central | U |
| HHO | piecewise-Lipschitz κ on compatible mesh; ρ_T-dependent constants | P (Def 2.2) |
| HDG | variable | P |
| FCFV | variable | P |
| MFD | variable | P |
| VEM | variable | P |

## Dimension 5 — Non-mesh-aligned interface treatment
| Scheme | Treatment | Status |
|---|---|---|
| HOFVM | none (would need interface-aware recovery) | U |
| BLANC24 | none (requires interface on edges) | P (limitation, §2) |
| CHEN10 | none | U |
| WGD12 | none | U |
| WXP26 | none | U |
| HHO | nonmatching interfaces supported (polytopal + agglomeration) | P (review §1) |
| HDG | nonmatching (mortar) | P |
| FCFV | general meshes | P |
| MFD | general polygonal/polyhedral | P |
| VEM | general polytopal | P |

## Dimension 6 — Local conservation
| Scheme | Local conservation | Mechanism | Status |
|---|---|---|---|
| HOFVM | yes (single-valued SIPG face flux, antisymmetry) | face flux telescope | P (Lean `sipgFlux_conservation`, conditional on normal) |
| BLANC24 | yes | F_iℓ = −F_jℓ by construction | P (Rem. 3.1, 4.1) |
| CHEN10 | yes (on dual mesh) | FEM + linear FVM test | P |
| WGD12 | yes | face flux | P |
| WXP26 | yes (FVEM dual mesh) | FVEM | P |
| HHO | yes (via equilibrated H(div) flux reconstruction) | reconstructed flux | P (review §1, ref [28]) |
| HDG | yes | single-valued trace flux | P |
| FCFV | yes | face flux | P |
| MFD | yes | discrete divergence theorem | P |
| VEM | NOT locally conservative in primal form | Galerkin, no face flux | P (well-known limitation) |

## Dimension 7 — Stability requirements
| Scheme | Stability mechanism | Status |
|---|---|---|
| HOFVM | interval coercivity η₀∈{1,4} (inf-sup after elimination); non-normal | P (numeric α₀) / N (η interval) |
| BLANC24 | positivity ⇒ nonlinear M-matrix-type; star-shaped-like (H) for α>0 | P (well-posedness of Picard) |
| CHEN10 | FEM-based (inf-sup/coercivity) | P |
| WGD12 | stabilized (L²-type stabilization) | P |
| WXP26 | enriched trial + relaxed test ⇒ inf-sup | P (claimed) |
| HHO | coercive symmetric form, ρ-robust | P (Lemma 3.3) |
| HDG | coercive (after elimination) | P |
| FCFV | global LS on face unknowns | P |
| MFD | symmetric positive definite (primal) | P |
| VEM | coercive + stabilization | P |

## Dimension 8 — Monotonicity / positivity
| Scheme | Positivity/monotonicity | Status |
|---|---|---|
| HOFVM | none | U |
| BLANC24 | yes (nonlinear two-point split r⁺,r⁻; Picard) | P (construction) / N |
| CHEN10 | none | U |
| WGD12 | harmonic points make interpolation positivity-preserving | P (claimed) |
| WXP26 | none | U |
| HHO | none (no DMP in general) | P (known absence) |
| HDG | none | U |
| FCFV | none | U |
| MFD | positivity for lowest-order (with conditions) | P |
| VEM | none | U |

## Dimension 9 — Convergence theorem + assumptions
| Scheme | Theorem | Assumptions | Status |
|---|---|---|---|
| HOFVM | broken-energy O(h^k) (P2=O(h²)); L² = O(h^k) | u∈W^{3,∞}; constant SPD Λ; recovery spectral bound; interval coercivity; dual consistency | P (conditional, G1–G4 open) |
| BLANC24 | NONE (order demonstrated numerically) | u∈W^{1,∞} for Taylor flux | N only |
| CHEN10 | optimal H¹/L² | shape-regular tri/rect | P |
| WGD12 | H¹ + error estimate | general polygons, mild conditions | P |
| WXP26 | high-order error (optimal) | minimal regularity, polygonal | P (claimed) |
| HHO | energy O(h^{k+1}), L² O(h^{k+2}) | u∈H^{k+2}, piecewise-const κ, elliptic regularity | P (Thm 3.1, 3.2) |
| HDG | O(h^{k+1}) energy, O(h^{k+2}) L² | elliptic regularity | P |
| FCFV | O(h) low-order (constant), superconvergent gradient | — | P |
| MFD | optimal mesh-dependent energy | C^m regularity | P |
| VEM | optimal H¹ | shape-regular polytopal | P |

## Dimension 10 — Complexity / stencil
| Scheme | Stencil / cost | Status |
|---|---|---|
| HOFVM | patch grows with order (P3 needs ≥2 rings); per-cell LS + factorizations | N (conditioning) |
| BLANC24 | stencil (k+1)(k+2) cells, grows with k; per-cell LS (Givens) | P |
| CHEN10 | FEM stencil (local) | P |
| WGD12 | local (neighbors) | P |
| WXP26 | local (dual partition) | P |
| HHO | cell-local + face coupling; static condensation → ~½k²N_F global DOFs | P (review) |
| HDG | face-only global (minimal) | P |
| FCFV | face-only, elementwise solve | P |
| MFD | nodal (edge-node values), dense in cell | P |
| VEM | cell-local projection | P |

## Dimension 11 — Author-reported limitations
| Scheme | Explicit limitations | Status |
|---|---|---|
| HOFVM | L² blocked at O(h^k) (rem:scope); variable Λ open (rem:quadrature); non-normal operator | P (self-reported) |
| BLANC24 | discontinuities must be on edges; star-shaped-like (H) required; positivity ⇒ nonlinear (Picard), no error *theorem*; "do not enforce continuity at vertices" | P (§2, §3.3) |
| CHEN10 | triangles/rectangles only | P |
| WGD12 | (none flagged prominently) | U |
| WXP26 | mesh-shape constraints removed but general polygons still need minimal regularity | P |
| HHO | constants grow with anisotropy ratio ρ_T | P |
| HDG | stabilization parameter choice | P |
| FCFV | low-order (constant faces; 2nd-order via mixed) | P |
| MFD | nodal (more DOFs than cell-centred) | P |
| VEM | not locally conservative (primal) | P |

## Headline finding
HOFVM's three-ingredient template (cell-average-only + LS local recovery + single-valued conservative flux) is **already published** in Blanc et al. 2024, including the LS recovery with diagonal scaling and stencil growth. The distinction HOFVM must defend is therefore **not** "cell-average-only high-order FV" but a narrower claim (see novelty-assessment.md).
