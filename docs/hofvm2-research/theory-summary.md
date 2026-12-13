# HOFVM-2 Research — Theory Summary per Method Family (mechanism, not features)

This records *why* each family has the properties it has, i.e. the mathematical mechanism, so the novelty assessment can name the real difference rather than a re-labeled combination.

## 1. Hybrid High-Order (HHO) — Di Pietro–Ern–Lemaire
**Unknowns.** Cell polynomial P_k(T) + face polynomial P_{k-1}(F), single-valued on faces.
**Mechanism.** (i) *Potential/gradient reconstruction*: solve a local κ-weighted Neumann problem (Eq. 2 of C.R. paper / Eq. 6 of review) so that the reconstructed gradient is an "elliptic projection"; this makes the reconstruction *polynomially exact* and its approximation error O(h^{k+1}) with explicit anisotropy-ratio ρ_T dependence. (ii) *Stabilization*: a LS penalty on the face mismatch (u_F − P_T u), symmetric PSD, polynomially consistent (vanishes on exact polynomials). (iii) *Bilinear form*: a_T = (κG u, G v)_T + j_T(u,v), which is **symmetric and coercive** ⇒ Lax–Milgram, no inf-sup.
**Why conservative.** The potential reconstruction is H¹-like; a post-processed H(div)-conforming flux (equilibrated) gives local conservation. Conservation is a *consequence of the reconstruction*, not of the primal bilinear form.
**Why high-order + robust.** Reconstruction + stabilization both exactly reproduce polynomials of degree k+1; coercivity constant is ρ_T-robust (only grows like ρ_T, not ρ_T²).
**Cost of the mechanism.** Face unknowns added; static condensation removes cell unknowns ⇒ ~½k²·N_F global DOFs.

## 2. Hybridizable DG (HDG) — Cockburn–Gopalakrishnan–Lazarov 2009
**Unknowns.** Numerical trace û on faces (single-valued); cell (u, q) solved locally given û.
**Mechanism.** Reformulate second-order problem as first-order system; eliminate (u,q) elementwise via local solvers parameterized by û; impose a global transmission condition (flux continuity) on û. This is a *discrete characterization of the exact solution*.
**Why conservative + symmetric-ish.** Single-valued trace flux ⇒ conservation; the global system on û is symmetric SPD for the diffusion case (after choosing the stabilization).
**Why high-order.** Local solvers are exact polynomial solvers; superconvergence of q via local post-processing.

## 3. Face-Centred FV (FCFV) — Sevilla–Giacomini–Huerta 2018
**Mechanism.** Constant-degree HDG collapsed: solution on faces only, constant per face; per-element mixed solve; global problem is a (weighted) LS on face values. Inherits HDG conservation + local element solves at lowest order; gradient recovered superconvergently.

## 4. Mimetic Finite Difference (MFD, nodal) — Beirão da Veiga–Lipnikov–Manzini 2011
**Unknowns.** Gauss–Lobatto edge-node values + interior moments.
**Mechanism.** *Local consistency condition exact for degree m*: the discrete operators are built so the discrete Stokes/divergence theorem holds exactly on polynomials. This gives a symmetric positive-definite discrete operator in a mesh-dependent energy norm.
**Why symmetric + conservative.** The construction mimics the continuous adjoint structure (support-operator / Tonti diagram), so discrete div and grad are genuinely adjoint; conservation is the discrete divergence theorem.
**Cost.** Nodal (edge-node) DOFs — more than cell-centred.

## 5. Virtual Element Method (VEM) — Beirão da Veiga et al. 2013
**Mechanism.** H¹-conforming space of *non-polynomial* functions on polytopes; only DOF values known; use computable polynomial projections to assemble. Symmetric coercive Galerkin.
**Why NOT locally conservative (primal).** No face flux in the primal form; conservative flux requires a separate mixed/mimetic reconstruction (as in HHO/equilibrated fluxes).

## 6. Cell-centred high-order FV — Blanc et al. 2024 (and linearity-preserving / MPFA / DDFV / Breil–Maire)
**Unknowns.** Cell averages only.
**Mechanism.** (i) *LS polynomial recovery* from neighbor cell averages (Eq: MᵀMa=Mᵀd with diagonal scaling); (ii) *conservative face flux* from a Taylor expansion at Gauss points + a two-point nonlinear splitting for positivity; (iii) local conservation by F_iℓ=−F_jℓ.
**Why non-symmetric.** The flux couples u_i,u_j through the recovery polynomial P_j (one-sided) and/or the positivity split r⁺/r⁻; the "test space" (cell indicator) ≠ "trial space" (recovered polynomial). The Petrov–Galerkin mismatch (test = P_0 on cells, trial = recovered P_k) is the source of non-symmetry — exactly HOFVM's W3.
**Why high-order (numerically).** Taylor consistency of the flux to order k; mean-based reconstruction exact for degree-k polynomials.
**Why no theorem.** The reconstructed polynomial has no provable *uniform* stability bound (σmin of the sampling matrix), so a convergence proof stalls at the same wall as HOFVM's recovery spectral bound (A3).

## 7. High-order FVM by FEM+FVM — Chen 2010
**Mechanism.** Use a high-order FEM trial space (conforming/nonconforming) with a linear-FVM test space (piecewise-linear on a dual mesh) so the residual is a sum of dual-cell fluxes ⇒ local conservation; high order inherited from the FEM trial space.
**Why different from HOFVM.** Trial unknowns are FEM coefficients, not cell averages; no LS recovery; symmetry is not the goal (Petrov–Galerkin).

## 8. Finite Volume Element (FVEM) high-order — Wu–Xu–Pan 2026
**Mechanism.** Enrich the trial space (cubic) and *relax the test space* (dual partition via edge duplication) so the inf-sup condition holds on general polygons. This attacks the *mesh-shape constraint* of classical FVEM, not the recovery-stability question.

## The unifying observation (for HOFVM-2)
Across all families, the *combination* is decisive:
- **Symmetric + coercive** ⟺ trial space = test space (Galerkin/HHO/VEM/MFD), which forces global unknowns to be richer than cell averages (face/vertex/FEM DOFs).
- **Cell-average-only** ⟺ test space = P_0 on cells (Petrov–Galerkin), which forces a non-symmetric operator and blocks Aubin–Nitsche (L² at O(h^k)).
- **Local conservation** is *free* when there is a single-valued flux (face/trace unknowns or an H(div) reconstruction), and *must be engineered* when unknowns are cell averages only.

The trichotomy **{symmetric SPD, cell-average-only, primal-mesh local conservation}** is the axis on which HOFVM-2's novelty must be located.
