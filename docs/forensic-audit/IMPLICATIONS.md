# Research Implications

Which of the paper's conclusions survive independent verification. Status:
**DEFENSIBLE** (independently reproduced), **QUALIFIED** (holds with caveats),
**OPEN** (unproved — as the paper itself acknowledges).

| Claim | Status | Evidence |
|---|---|---|
| Exact polynomial reproduction (PP_k-exact) | **DEFENSIBLE** | T1: 1e-14 for P1–P4, quad+tri, incl. boundary patches |
| Local conservation (telescoping) | **DEFENSIBLE** | interior-flux cancellation 1e-14; antisymmetry structural |
| Compact / bounded stencil | **QUALIFIED** | P2 bounded (nnz/row ≤21 quad, ≤25 tri). P3/P4 stencils are larger than the abstract's "one-ring" (up to 4 rings / 45-cell patches, nnz/row ≤55/64) — F-01, F-04 |
| P2 second order in L² and broken H¹ | **DEFENSIBLE** | EOC →2 reproduced; T3 shows discrete (cell-average) error dominates at O(h²) |
| P3 fourth order in L² | **DEFENSIBLE (as measurement); NOT captured by Theorem 2** | EOC 4.33; discrete error O(h⁴) — F-02 |
| P4 high order (3.6–4.8) | **DEFENSIBLE (with F-01 caveat)** | EOC 3.85 reproduced; ill-conditioned P4 moments may cap it below 4 |
| Anisotropic robustness | **OPEN (not re-run here)** | paper's tables only; constant-Λ anisotropic case not re-derived in this audit |
| Uniform inf–sup | **OPEN** | explicitly an assumption (A5); λ_min(sym A)<0 confirms non-coercivity, so inf–sup is the right notion but is unproved |
| Conditional energy theorem (O(hᵏ)) | **OPEN (consistent)** | P2 H¹ EOC →2 consistent with O(hᵏ) |
| Conditional L² theorem (O(hᵏ)) | **QUALIFIED** | holds for P2 (order 2); *too pessimistic for odd k* — P3 achieves O(hᵏ⁺¹), contradicting the "blocked boost" remark (F-02) |
| Machine-precision conservation residuals | **DEFENSIBLE** | A2 antisymmetry and interior cancellation 1e-14 |
| Face-quadrature repair (P4 midpoint→3pt Gauss) | **DEFENSIBLE** | P4 EOC 3.85 with 3-pt Gauss reproduced; 3-pt rule exact to degree 5 ≥ k |

## Bottom line

The numerical claims are **reproducible and trustworthy**. The single substantive
theoretical gap is the L² order: the paper's Theorem 2 and its "blocked
Aubin–Nitsche boost" remark correctly describe P2 but are contradicted by its own
P3 data (order 4). The cleanest reading is that this method inherits the standard
SIPG even–odd superconvergence (odd k → O(hᵏ⁺¹) in L²), which the paper should
state rather than asserting a universal O(hᵏ) with a "blocked boost".

The inf–sup stability, dual-consistency, and adjoint-consistency assumptions remain
unproved — as the paper candidly states. No fabricated or internally inconsistent
data was found.
