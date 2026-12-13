# HOFVM-2 Research — Open Problems

Ordered by how directly each gates the novelty claim. Each is stated so it can be proven or refuted.

## OP-1 (gates Direction A). The trichotomy no-go theorem.
**Statement to prove or refute.** Let S_h be a linear scheme for −∇·(Λ∇u)=f whose global unknowns are exactly the cell averages {ū_K}, whose operator A_h is symmetric positive definite, whose stencil has bounded radius (independent of h), and which is exactly locally conservative on the primal mesh (there exists a single-valued face flux F_σ(ū) with Σ_{σ⊂∂K}F_σ = |K|f_K for each K, F_{K,σ}=−F_{L,σ}). Then the polynomial-consistency order of S_h is ≤ 1 (i.e., it cannot reproduce degree-≥2 polynomials exactly).
**Status.** Open. Not located in the literature; consistent with (i) all symmetric+conservative methods adding face/vertex DOFs (HHO/MFD/HDG), and (ii) all cell-average-only conservative methods being non-symmetric (Blanc 2024, Breil–Maire 2007, MPFA, DDFV, linearity-preserving).
**Falsifiability.** A single counterexample (symmetric SPD cell-average-only locally-conservative scheme reproducing P_2 exactly, with bounded stencil) refutes it. Proving it sharply delineates HOFVM-2's design space.

## OP-2 (gates Direction C). Uniform spectral bound for mean-preserving recovery.
**Statement.** On a mesh class M (shape-regular polygons, patch radius ≤ R_0(k)), exhibit a *deterministic* mean-preserving recovery R with sampling matrix M satisfying c₀I ≤ MᵀWM ≤ C₀I with c₀,C₀ independent of h, K, and patch geometry.
**Status.** Open. Blanc et al. 2024 use LS + diagonal scaling + Givens but prove **no** spectral bound; HOFVM has only *numerical* σmin evidence (Kershaw n=128: 1.19e-8 → 2.108e-4 after scaling). The scaling G (Blanc) is known to improve conditioning empirically but no uniform two-sided bound is published for the cell-average sampling matrix on general polygons.
**Why hard.** The sampling matrix maps polynomial coefficients → cell averages; its conditioning depends on the Vandermonde-like geometry of the stencil, which can degenerate on anisotropic/distorted patches.

## OP-3. L² superconvergence for cell-average-only schemes.
**Statement.** Can a cell-average-only scheme achieve L² error O(h^{k+1}) (one order above the energy) without adding a richer global test/dual space?
**Status.** Open / likely negative. HOFVM's duality is blocked (rem:scope). The Aubin–Nitsche mechanism needs the dual solution to enter through a *first-order* (not cell-average) projection, which cell averages cannot provide. A proof of the negative would formalize W7; a constructive positive would be novel.

## OP-4 (Direction B's only novelty window). Minimal face-moment set.
**Statement.** Characterize the smallest face-polynomial degree/span such that a hybrid method retains (i) polynomial consistency k+1, (ii) uniform coercivity, (iii) exact local conservation. Is the HHO face set P_{k-1}(F) optimal, or can it be reduced (e.g., a single moment per face)?
**Status.** Open. Known: HHO uses P_{k-1}(F) and is ρ-robust; FCFV uses P_0 (low order). The gap P_0 → P_{k-1} with high-order consistency is unexplored; a reduction with proof would be novel, else B is HHO.

## OP-5. Interface-aware recovery for discontinuous coefficients without mesh alignment.
**Statement.** Give a cell-average-only recovery that is consistent across a coefficient discontinuity *not* aligned with mesh faces (cut-cell / embedded interface), preserving order k.
**Status.** Open. Blanc et al. require discontinuities on edges and forbid stencil crossing; HOFVM (W8) has no interface-aware recovery. Embedded-interface high-order FV exists only on Cartesian grids (Thacher–Johansen–Martin 2023).

## OP-6. Positivity + high order + *proven* convergence simultaneously.
**Statement.** A positivity-preserving high-order cell-average-only scheme with a *proven* convergence order (not just numerical).
**Status.** Open. Blanc et al. have positivity (construction) + high order (numerical) but no theorem; HOFVM has (conditional) theorem but no positivity. The nonlinear two-point flux defeats standard a priori analysis.

## OP-7. Interval-coercivity → uniform-coercivity without inf-sup.
**Statement.** Replace HOFVM's interval η₀∈{1,4} coercivity (W4) by a *parameter-free* symmetric stabilization that is uniformly coercive on all η>0.
**Status.** Open. The small-η₀ coercivity is refuted in HOFVM (`small-eta-coercivity.md`); the symmetric HHO-style stabilization avoids the issue but requires face unknowns — which is exactly the OP-1 trade-off.

## Cross-cutting note
OP-1 is the keystone: a sharp trichotomy result (either direction) simultaneously resolves the "is Direction A real?" question, explains *why* W3/W4/W7 are structural (not incidental) to cell-average-only schemes, and converts the successor design from "recombine known ingredients" into "operate at the only place the literature is silent."
