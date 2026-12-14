# cm-sipg-p1 · cell-moment energy baseline (spec v1)

> Status: **finite-patch algebra and small-grid numerical validation complete; general claims open; not novel**. This is a concrete cell-moment scheme against which a new energy construction can be compared. It is the standard symmetric interior penalty (SIPG) method written in cell-moment coordinates; discovering this equivalence is useful because it prevents relabeling a known method as a new FVM.

## Scope and specification identity

- `spec_id`: `cm-sipg-p1-v1`
- Domain: periodic unit square, uniform Cartesian square mesh, scalar diffusion `Λ=I`.
- Local polynomial space: `P₁(K)`; global field is discontinuous across cell faces.
- This version excludes boundaries, variable coefficients, non-Cartesian meshes, and load assembly.
- Cell size is `h`; all face integrals are exact.

## Cell moments and reconstruction

For each square cell with center `x_K=(x_K,y_K)`, store the three physical cell moments

`m_K^0 = h⁻² ∫_K u`, `m_K^x = 12 h⁻⁴ ∫_K (x-x_K)u`, and
`m_K^y = 12 h⁻⁴ ∫_K (y-y_K)u`.

Define `p_K(x,y)=m_K^0 + m_K^x(x-x_K) + m_K^y(y-y_K)`. On a square these are unisolvent coordinates for `P₁(K)`; for an affine function they equal its cell mean and its two constant derivatives. The global vector consists only of these cell moments.

## Energy and induced scheme

For each interior face `σ=K|L`, fix a normal `n_σ` from K to L and jump `[p]=p_K-p_L`; define `{∂_n p}=0.5(∇p_K+∇p_L)·n_σ`. Set

`a_h(p,v) = Σ_K ∫_K ∇p·∇v - Σ_σ ∫_σ ({∂_n p}[v] + {∂_n v}[p]) + (4/h) Σ_σ ∫_σ [p][v]`.

The quadratic energy is `E_h(m)=0.5 a_h(p(m),p(m))`. For a load functional `ℓ_h` the discrete solution minimizes `J_h(m)=E_h(m)-ℓ_h(p(m))`, equivalently `a_h(p,v)=ℓ_h(v)` for all discontinuous `P₁` test functions. The residual is the gradient of this one fixed energy in the moment coordinates; it is not a separately chosen stencil.

The associated numerical normal flux, with the same orientation, is `Fhat_σ = -{∂_n p} + (4/h)[p]`. It is single-valued by definition; the neighboring cell uses the opposite outward normal. Cell balance follows by testing with the cell indicator (piecewise constant test function), with the SIPG consistency terms retained in the induced residual.

## Claims and limits

- **P1, design claim:** shared-face numerical flux is single-valued and changes sign with orientation. Must still verify that the assembled cell-mean residual is exactly the sum of these face fluxes under the chosen load convention.
- **P2, open:** symmetry is immediate from the bilinear form; strict coercivity of penalty `4/h` on the periodic mean-zero space must be proved for this exact mesh and normalization. Do not infer it from a positive sampled spectrum.
- **P3, expected:** affine fields are exactly represented by the moments. This supports a second-order method, not a high-order claim. Prove consistency and an error estimate before claiming convergence order; run a manufactured-solution study only as E1 evidence.
- **P4:** penalty coefficient is fixed at 4 in v1, but this is not yet derived as a sharp geometry constant. Treat it as an explicit design parameter and report sensitivity; P4 is currently **not passed**.
- **Novelty:** none claimed. This is algebraically SIPG(P₁) under an invertible local basis change. Any proposed new method must demonstrate a mathematical operator difference and a benefit, not merely a moment-based coordinate system.

## Falsification targets and mutations

1. Exact rational assembly on a periodic 2×2 patch: symmetry; constant null vector; no additional null vectors. A checkerboard vector is a required adversarial mode.
2. Face orientation reversal must preserve the global bilinear form and reverse the oriented flux.
3. Replace `4/h` by zero: the patch coercivity/nullspace check must fail if the stability term is needed.
4. Replace one shared face jump by a one-sided trace: symmetry and orientation invariance must fail.
5. Compare assembled matrix against standard SIPG(P₁) assembled in a nodal basis after the exact moment-to-nodal basis transform. Equality is expected and documents the non-novelty baseline.

## Next action

Completed for the stated 2×2 periodic patch and n=4..20 numerical family; see `report.md`. Next: prove the penalty-4 coercivity bound for the full periodic Cartesian family, then use the basis-change identity to screen candidate operators for equivalence before investing in a genuinely different moment-to-energy map.
