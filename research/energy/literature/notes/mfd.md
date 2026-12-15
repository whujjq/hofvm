# Primary-paper notes: arbitrary-order mixed MFD / mimetic methods

**Worker:** `literature-mfd`
**Date:** 2026-12-15
**Inputs read (full text, page by page):**

- `research/energy/literature/papers/gyrya-lipnikov-manzini-2016-arbitrary-order-mixed-mfd.pdf`
- `research/energy/literature/papers/lipnikov-manzini-2016-mixed-formulations-polyhedral-meshes.pdf`

**Read-first context:** `AGENTS.md`, `docs/agent-handoff.md`, `docs/energy-format-workflow.md` §10.2–10.3, `README.md` §1–§4, `research/energy/literature/README.md`, `research/energy/mfd-survey/report.md`, `research/energy/route-assessment.md`.

**Page convention.** Paper A (Gyrya–Lipnikov–Manzini) uses the journal page numbers printed 851–877; the PDF page is printed page minus 850, and both are given. Paper B (Lipnikov–Manzini) is the 27-page arXiv version; printed page number equals PDF page number. All equation/theorem numbers and page locators below were read from the PDFs, not from abstracts or secondary notes. Statements marked **“Paper statement”** are at the cited locator; statements marked **“Reviewer inference”** are my own derivation or comparison.

**Search for missing details.** Full extracted text of both 27-page PDFs was searched for `static`, `condens`, `Schur`, `Neumann`, `Robin`, `mixed bound`, `nonhomogeneous`, `load`, `spectral`, `mean trace`, `trace of matrix`, `parameter`. Results are recorded in the “Missing/not found” section at the end.

---

## 1. Paper A — Gyrya, Lipnikov, Manzini (2016)

### A.1 Citation / version / DOI

- V. Gyrya, K. Lipnikov, G. Manzini, “The arbitrary order mixed mimetic finite difference method for the diffusion equation,” *ESAIM: Mathematical Modelling and Numerical Analysis* **50** (2016), 851–877.
- DOI printed on p. 851: **10.1051/m2an/2015088**.
- Received 19 April 2015; revised 15 October 2015; published online 23 May 2016 (p. 851).
- The downloaded PDF contains no arXiv identifier; the file is the published ESAIM version (27 PDF pages).

### A.2 Exact discrete unknowns (scalar and flux DOF table)

The degree is an arbitrary non-negative integer `k ≥ 0`. Polynomials in a cell have degree at most `k`; polynomials on an edge/face have degree at most `k+1` (**Paper statement**, p. 856; §2.3.1 heading and following sentence).

Basis notation (p. 856): `φ_{E,i}` is an orthogonal basis of `P_l(E)` with `∫_E φ_{E,i}φ_{E,j} dV = |E|δ_ij`, `φ_{E,0}=1`; `φ_{e,i}` is an orthogonal basis of `P_l(e)` with `∫_e φ_{e,i}φ_{e,j} dS = |e|δ_ij`. Gram–Schmidt after translation to barycenter and rescaling by `h_E`; in 2D face basis from rescaled Legendre polynomials. Cell basis is normalized with `φ_{E,0}=1`.

| Unknown block | Definition (paper) | Per cell / per face count | Degree / polynomial space | Locator |
|---|---|---|---|---|
| Scalar cell moments `q_{E,i}`, `i=0,...,n_k^E−1` | `q^I_{E,i} = (1/|E|)∫_E q φ_{E,i} dV` | `n_k^E` per cell; 2D `(k+1)(k+2)/2`; 3D `(k+1)(k+2)(k+3)/6` | `P_k(E)`, degree ≤ k | (2.9), (2.11), pp. 857–858 |
| Flux cell moments `v_{E,i}`, `i=1,...,n_k^E−1` | `v^I_{E,i} = (1/|E|)∫_E v·∇φ_{E,i} dV` | `n_k^E−1` per cell (zero for `k=0`) | tests are gradients of `P_k(E)`; moments against `∇P_k` | (2.12), p. 858 |
| Flux face moments `v_{e,i}`, `i=0,...,n_{k+1}^e−1` | `v^I_{e,i} = (1/|e|)∫_e n_e·v φ_{e,i} dS` | `n_{k+1}^e` per face; 2D `k+2`; 3D `(k+2)(k+3)/2` | `P_{k+1}(e)`, degree ≤ k+1 | (2.13), p. 858 |
| Global scalar space `Q_h` | `{q_{E,i}}_{E∈Ω_h}` | `dim Q_h = Σ_E n_k^E` | — | (2.9), p. 857 |
| Global flux space `X_h` | face moments + cell moments; each interior face has one shared face-DOF vector | `dim X_h = Σ_{e∈E_h} n_{k+1}^e + Σ_{E∈Ω_h}(n_k^E−1)` (faces counted once) | — | (2.10), p. 857 |

**Key structure.** There are **no scalar face unknowns** in Paper A. Face degrees of freedom are the moments of the normal flux; interior-face DOFs are shared by both adjacent cells, so normal-flux continuity is built into the space (**Paper statement**, Remark 2.3, p. 858). The flux has a cell-moment block in addition to the face-moment block; the cell-moment block excludes the zero-th-order direction because `∇φ_{E,0}=0`.

### A.3 Local inner product `M_E`, consistency/stability, reconstruction

#### Scalar inner product

**Paper statement** (2.17)–(2.19), p. 859:

```text
[p_h,q_h]_{Q_h} = Σ_E [p_h,q_h]_E,   [p_h,q_h]_E = |E| Σ_{i=0}^{n_k^E−1} p_{E,i} q_{E,i}.
```

This is exactly the L² product of the piecewise polynomial reconstructions:
`∫_E \tilde q_h \tilde p_h dV = |E| Σ_i q_{E,i}p_{E,i}` (2.18), and
`[p^I,q^I]_{Q_h} = Σ_E ∫_E Π_k^E(p)Π_k^E(q) dV` (2.19). There is no stabilization in the scalar product.

Scalar reconstruction (**Paper statement**, Remark 2.4, (2.14), p. 858):

```text
\tilde q_h(x) = Σ_{i=0}^{n_k^E−1} q_{E,i} φ_{E,i}(x),   x ∈ E.
```

When `q_h=q^I`, `\tilde q` is the L² projection `Π_k^E(q)`.

#### Flux inner product and its two conditions

**Paper statement** (2.20)–(2.23), pp. 860–861. The global flux inner product is assembled from cell contributions,

```text
[u_h,v_h]_{X_h} = Σ_E [u_h,v_h]_E,      [u_h,v_h]_E = (u_E)^T M_E v_E,
```

where `u_E,v_E` are the local DOF vectors of cell `E`. The local product must satisfy:

- **(S1) Stability** (2.21): for `σ_* , σ^* > 0` independent of `h`,
  `σ_* |E| |v_h|_E² ≤ [v_h,v_h]_E ≤ σ^* |E| |v_h|_E²` for all `v_h∈X_E`, with
  `|v_h|_E² = h_E² Σ_{i=0}^{n_k^E−1}|v_{E,i}|² + Σ_{e∈∂E}Σ_{i=0}^{n_{k+1}^e−1}|v_{e,i}|²` (2.22).
  The `h_E²` factor on cell moments is a normalization choice (**Paper statement**, Remark 2.9, p. 862).
- **(S2) Local consistency** (2.23): for every `q∈P_{k+2}(E)` and every `v∈S_{Ω_h}`,
  `[(Π_{k+1}^E(K∇q))^I, v^I]_E = ∫_E ∇q·v dV`.
  Here `S_{Ω_h} = {v∈V_{Ω_h}: div v|_E∈P_k(E), n_{E,e}·v∈P_{k+1}(e) for every E}` (p. 860). An equivalent form is (2.25), p. 861: `[(Π_{k+1}^E(K∇q))^I, v^I]_E = −∫_E q \widehat{DIV} v^I dV + Σ_e∫_e (\tilde v^I)^e q dS` for `v∈V_{Ω_h}` and `q∈P_{k+2}(E)`.

**Construction matrices** (2.27)–(2.28), p. 861:

- `N_i = (Π_{k+1}^E(K∇φ_{E,i}))^I`, for `i=1,...,n_{k+2}^E−1` (the `φ_{E,i}` here are the non-constant `P_{k+2}(E)` basis functions).
- `R_i` is defined by
  `v_E^T R_i = −∫_E \widehat{DIV} v_h φ_{E,i} dV + Σ_{e∈∂E}∫_e \tilde v_h^e φ_{E,i} dS`
  for every `v_E∈X_E` (i.e. for every `v_h`).
- **Matrix formula** (2.29), p. 861:

```text
M_E = M_0 + M_1 = R(N^T R)^{-1}R^T + μ_E (I − N(N^T N)^{-1}N^T),
```

where `M_0` is the consistency part and `M_1` the stability part. The paper states: “`μ_E` is a scalar factor, usually the trace of matrix `M_0`.” It also states that convergence depends only on (S1)–(S2), not on the specific `M_E`, and that a wider family of mimetic inner products satisfying (S1)–(S2) exists [11] (p. 861). **Paper statement**, Remark 2.8, p. 861: for constant `K` the projection `Π_{k+1}` can be dropped from (2.23) giving (2.30), and `N^T R` is symmetric positive definite because it contains `∫_E∇φ·∇φ dV`; hence `(N^T R)^{-1}` is well-defined. For general `K`, the printed argument still asserts the required invertibility; no explicit bound on `μ_E` is given.

**Parameter / spectral rule (exact wording).** Paper A gives **no unique or canonical rule** for `μ_E`: it says a scalar factor, “usually the trace of matrix `M_0`” (p. 861), and explicitly states a wider family exists. The only quantitative spectral requirement is the assumed two-sided bound (S1)/(2.21) with mesh-independent `σ_*,σ^*`; the paper does not derive explicit values of `σ_*,σ^*` for a particular choice such as `μ_E=tr(M_0)`, nor claim that this choice is optimal. The information about `K^{-1}` enters `M_0` through `(N^T R)^{-1}` (since `N` contains `K`) and `M_1` through the scalar `μ_E` (**Paper statement**, Remark 2.10, p. 862). This is a free construction parameter, not a fixed canonical rule.

**Stabilization.** `M_1 = μ_E(I−N(N^T N)^{-1}N^T)` is the stability/stabilization term; it acts on the Euclidean orthogonal complement of the columns of `N`. `M_0=R(N^T R)^{-1}R^T` enforces consistency. The paper does not use a “local reconstruction + penalty” form like HHO; the metric itself is assembled into `M_E` and the flux balance is the saddle-point system.

**Reconstruction of flux and gradient.**

- Scalar reconstruction: `\tilde q_h` via (2.14), p. 858.
- Face normal-flux reconstruction (**Paper statement**, Remark 2.5, p. 858): `\tilde v_h^e(ξ) = Σ_{i=0}^{n_{k+1}^e−1} v_{e,i}φ_{e,i}(ξ)` on each face `e`; when `v_h=v^I` it is `Π_{k+1}^e(n_e·v)` (the PDF writes `n_{E,e}` in the projection statement). There is **no explicit full cell-interior polynomial reconstruction of the flux** in Paper A; only its cell moments, face normal moments, and the local abstract inner product are defined.
- Discrete divergence (**Paper statement**, (2.15) and unnumbered formula, pp. 858–859): `DIV: X_h→Q_h` is defined by the commutation property `DIV v^I=(div v)^I` for every `v∈V_{Ω_h}`. Cellwise,
  `(DIV v)_{E,i} = (1/|E|)(−∫_E v·∇φ_{E,i} dV + Σ_{e∈∂E}∫_e n_{E,e}·v φ_{E,i} dS)`,
  for `i=0,...,n_k^E−1`. For `i=0` (`φ_{E,0}=1`) this is consistent with the Gauss divergence theorem (**Paper statement**, p. 859). When `v_h=v^I`, `\widetilde{DIV v^I}|_E=Π_k^E(div v)`.
- A discrete gradient `GRAD: Q_h→X_h` may be defined as `−DIV^*` (adjoint with respect to the mimetic inner products), but the paper explicitly does **not** introduce or use it (*“the discrete gradient operator leads to an equivalent weak formulation that has a saddle-point structure. For this reason, we do not introduce the discrete gradient operator here”*, p. 854). It is not a reconstructed gradient formula.
- A local lifting operator `R_E: X_E→H(div,E)` exists for the analysis, satisfying `div R_E(v_h)=\widehat{DIV v_h}`, `n_{E,e}·R_E(v_h)=\tilde v_h^e`, reproduction of polynomial vector fields, and norm equivalence; it is **not needed in implementation** and is not unique (**Paper statement**, (R1)–(R3), p. 867).

**Printed-notation caveat.** Equation (2.26), p. 861, prints `M_E` as `n_{k+1}^E × n_{k+1}^E` symmetric positive definite. But (2.10) gives `dim X_E = (n_k^E−1)+Σ_{e∈∂E} n_{k+1}^e`, and (2.27)–(2.29) have `N,R` with `n_{k+2}^E−1` columns. Thus the printed `n_{k+1}^E×n_{k+1}^E` size is inconsistent with the rest of the formulas; treat it as an apparent typo and use the actual local DOF dimension. Do not hard-code the printed size without checking the source book.

### A.4 Numerical flux, discrete formulation, and local conservation

**Mixed scheme** (**Paper statement**, (2.5a)–(2.5b), p. 854):

```text
find (u_h,p_h) ∈ X_h × Q_h such that
[u_h,v_h]_{X_h} − [p_h, DIV v_h]_{Q_h} = −⟨g, v_h⟩_h       ∀ v_h∈X_h,
[DIV u_h, q_h]_{Q_h} = [f_h, q_h]_{Q_h}                    ∀ q_h∈Q_h.
```

The Dirichlet boundary functional is `⟨g,v_h⟩_h = Σ_{e⊂Γ}∫_e g \tilde v_h^e dS` (2.6), p. 854, where `\tilde v_h^e` is the polynomial of degree `k+1` reconstructed from the face DOFs of `v_h` on `e`.

**What the numerical flux is.** Flux is a primary unknown of `X_h`; its face block is the vector of normal-flux moments on each face. Interior-face DOFs are shared, so there is one single-valued normal-flux polynomial per face (in the sense of moments) and the outward flux seen by adjacent cells has opposite sign according to the fixed face orientation vs. `n_{E,e}`. There is no explicit formula expressing the numerical flux as a function of pressure differences in Paper A; it is determined implicitly by the mixed system. (**Paper statement** for shared DOFs: Remark 2.3, p. 858; **Reviewer inference** for the outward sign bookkeeping via `n_{E,e}`.)

**Local conservation.**

- **Paper statement:** `DIV` is defined by the exact integration-by-parts formula using outward `n_{E,e}` and is consistent with Gauss’s theorem at `i=0` (pp. 858–859). Equation (2.5b) holds for every `q_h∈Q_h`. The constant test `q_h` supported on one cell (`q_{E,0}=1`, all other moments zero) gives the cell balance
  `(1/|E|)Σ_{e∈∂E}∫_e n_{E,e}·u_h dS = f_{E,0}`,
  equivalently `Σ_{e∈∂E} σ_{E,e}|e|u_{e,0} = |E|f_{E,0}`, with `σ_{E,e}` the orientation sign and `u_{e,0}` the shared zeroth face moment (since `φ_{e,0}=1`). This derivation of the zero-moment cell balance from (2.5b) is **reviewer inference**; Paper A itself states the divergence-theorem consistency and (2.5b), but does not write this balance as a separate numbered theorem.
- **Identity vs. solution:** The *structural* flux identity is part of the definition of `DIV` and holds for every discrete flux field `v_h` (the face DOFs are shared and the discrete divergence is exact integration by parts). The *PDE balance* `DIV u_h=f_h` in all scalar moments is imposed by (2.5b) and holds for the discrete solution, not for arbitrary `u_h`. Thus face cancellation/single-valuedness is structural, whereas `div u=f` is the solved equation. (**Reviewer inference** from (2.5b) and (2.15).)
- Higher moments `q_{E,i}` with `i>0` are additional local moment balance equations; the paper does not call them local conservation laws. There is no claim of a cell balance identity for arbitrary `u_h` beyond the definition of `DIV`.

### A.5 Boundary and load treatment

- **Dirichlet:** nonhomogeneous Dirichlet data `p=g` on the whole boundary `Γ` are included through the boundary functional (2.6)/(2.3), pp. 853–854. The paper assumes `g∈H^{1/2}(Γ)` (p. 853). The boundary condition is imposed weakly in the first mixed equation; boundary face flux DOFs remain unknowns and enter the cell balances one-sidedly. No boundary-flux elimination is stated.
- **Source/load:** `f` enters the second equation through `[f_h,q_h]_{Q_h}` (2.5b); `f∈L²(Ω)` in the well-posedness statement (p. 853). The scheme writes `f_h` without a separately displayed interpolation formula; in the proof on p. 859 it is identified with `f^I`, the moment interpolant of `f`, so the load is the vector of moments of `f` against the scalar test basis. (**Paper statement** for (2.5b) and the p. 859 identification; the lack of a standalone definition of `f_h` is an ambiguity.)
- **Neumann, Robin, mixed boundaries, pure-Neumann compatibility:** **not found** in Paper A. The only boundary condition formulated is Dirichlet on all of `Γ`; no boundary partition or nonhomogeneous Neumann data appear. No statement about the constant kernel/compatibility for pure Neumann.
- No quadrature rule is specified; the integrals are polynomial/basis moments. (If `g` or `f` is non-polynomial, the definition of the boundary/load integrals is not detailed beyond (2.6)/(2.5b).)

### A.6 Polynomial exactness and convergence theorem statements

**Consistency/exactness.** The local condition (S2)/(2.23) is an exactness property for every `q∈P_{k+2}(E)` and every `v∈S_{Ω_h}`: `[(Π_{k+1}^E(K∇q))^I,v^I]_E = ∫_E∇q·v`. Equivalently (2.25) is the discrete integration-by-parts form. This is the exactness condition used in the convergence proof; it is stronger than just reproducing degree-`k` polynomials. For `K` constant the projection can be removed (2.30), p. 861. **Paper statement**, §2.3.5.

Numerical polynomial-solution test: the paper says it solved problems with boundary/source data from `p(x,y)=x^m+y^m` on several polygonal meshes for `m=1,...,5`; for all cases with polynomial degree `k≥m`, the errors were of the order of machine precision (p. 871, first paragraph of §6). The extracted text does not give a detailed table for these tests.

**Assumptions.** Mesh regularity is stated for `d=3` and “readily obtained by reduction” in `d=2` (p. 854): (HG) star-shape regularity, existence of a sub-partition into shape-regular tetrahedra, (HG1) at most `N_s` tetrahedra per cell and Lipschitz boundary, (HG2) shape regularity `r_T/h_T≥ρ_s`, (HG3) star-shapedness with respect to a ball of radius `τ_* h_E` (pp. 854–855). Consequences (M1)–(M4) on p. 855: bounded number of faces/edges, measure and length scaling, Agmon inequality, local interpolation estimate (2.7). The paper assumes `K` symmetric, strongly elliptic with `κ_*||v||²≤v^T Kv≤κ^*||v||²` (2.4), components in `L^∞`; for convergence analysis it requires the stronger local regularity `K_{ij}∈W^{k+2,∞}(E)` (p. 853 and Lemma 3.2, p. 862). Standard well-posedness uses `f∈L²(Ω)`, `g∈H^{1/2}(Γ)` (p. 853). The solution regularity in the theorems is `p∈H^{k+3}(Ω)`, with `k≥0` an integer.

**Theorem 4.1 (flux convergence), p. 864 (PDF p. 14).** Let `(u,p)` be the exact solution of (2.1a)–(2.1c) with `p∈H^{k+3}(Ω)`, `k≥0`, and let `(u_h,p_h)` solve (2.5a)–(2.5b) under assumption (HG). Then

```text
|||u^I − u_h|||_{X_h} ≲ h^{k+2} ||p||_{k+3,Ω}.
```

The constants depend on the mesh regularity constants in (M1)–(M4), the ellipticity constants, `||K||_{k+2,∞,E}`, and the stability constants `σ_*,σ^*` (p. 862). The theorem statement itself lists `p∈H^{k+3}` and `(HG)`; the `K∈W^{k+2,∞}` regularity is used in Lemmas 3.2/3.4 in the proof.

**Theorem 5.1 (scalar convergence), p. 866 (PDF p. 16).** Under the same hypotheses with `p∈H^{k+3}(Ω)`,
`|||p^I−p_h|||_{Q_h} ≲ h^{k+2}||p||_{k+3,Ω}`.
The proof uses the lifting operator `R_E` (conditions (R1)–(R3), p. 867), the discrete inf-sup condition in Lemma 5.5/Corollary 5.6 (pp. 869–870), and Lemma 5.4 (p. 867). The discrete inf-sup constant `β_*` is stated to be independent of `h` (Corollary 5.6, p. 870).

**Theorem 5.7 (reconstructed scalar error), p. 870 (PDF p. 20).** For the piecewise polynomial `\tilde p_h` built from `p_h` by (2.14),
`||p−\tilde p_h||_{0,Ω} + h|p−\tilde p_h|_{1,Ω} ≲ h^{k+1}||p||_{k+3,Ω}`.
The paper notes that a pointwise approximation of `p` and `∇p` is provided for `k≥0`/`k>0` respectively; a better scalar post-processing using the flux approximation is left to future work (Remark 5.8, p. 871).

**Numerical observations (not proved).** In the numerical experiments (variable full tensor `K`, three mesh families M1–M3, `k=0,...,4`, Dirichlet only), the flux error in the `X_h` norm is observed at `O(h^{k+2})`, the scalar `Q_h` error is `O(h^{k+2})` for `k=0` but shows an unexplained superconvergence `O(h^{k+3})` for `k≥1`, and the reconstructed `L²`/`H¹` errors behave as `O(h^{k+1})`/`O(h^k)` (pp. 871–875, especially p. 875). The paper explicitly says the superconvergence has no theoretical explanation yet (p. 875, §7).

### A.7 Static condensation and what remains global

**Not found in Paper A.** The paper writes and analyzes the fully coupled mixed saddle-point system for `(u_h,p_h)∈X_h×Q_h`; it performs no static condensation and discusses no Schur complement (full-text search: no `condens`, no `Schur`). All scalar cell moments and both flux blocks (cell moments and shared face moments) are retained in the global system. **Reviewer inference:** because `M_E` and `DIV` are cell-local while face DOFs are shared, a Schur complement onto face flux moments is algebraically conceivable, but it is not derived or stated here; using it requires a separate construction/proof and must not be attributed to the paper.

### A.8 Relation to the HOFVM contract and D0

**D0 verdict: PASS in Paper A.** The scalar cell moments `q_{E,i}`, `i=0,...,n_k^E−1`, are independent elements of `Q_h` (2.9), of cardinality `n_k^E`, and they enter both (2.5a) via `[p_h,DIV v_h]_{Q_h}` and (2.5b) via `[DIV u_h,q_h]_{Q_h}`. They are solved for, not reconstructed after the fact; the cell polynomial `\tilde p_h` is built from them (2.14). The flux also has an independent cell-moment block `n_k^E−1` per cell, in addition to shared face moments. Thus these are genuine added solution DOFs in the D0 sense (though the method is mixed, not a cell-only mean/moment FV scheme).

**Face flux = `dE/dy` with oriented face-difference variables: NOT SATISFIED / not formulated.** Paper A defines a mixed saddle-point problem, not a scalar energy `E(x,y)` differentiated with respect to face-difference variables `y`. There are **no face scalar/trace variables** in the high-order space; the face unknowns are normal-flux moments, not differences of scalar face moments. The flux is a primary unknown determined by the constitutive equation and divergence balance; the discrete gradient is explicitly avoided (p. 854; “for this reason, we do not introduce the discrete gradient operator here”). The fixed face orientation and shared DOFs give a single-valued face-flux object, so the single-valuedness part of the project contract is structurally present, but the energy-gradient part is not.

**Cell residual = `dE/dx`: NOT in the paper.** The second equation is `[DIV u_h,q_h]_{Q_h}=[f_h,q_h]_{Q_h}`, a discrete divergence balance/constraint, not the derivative of a stated energy functional. **Reviewer inference:** if one eliminates the flux using homogeneous Dirichlet data, `u_h=−GRAD p_h` and the resulting operator for `p_h` is a symmetric positive operator (the reduced mixed Schur complement); one could view it as a Hessian of `½[u_h,u_h]_{X_h}` after that elimination. But (i) the paper does not formulate this energy, (ii) the “x” variables would be cell moments `p_h`, not face differences, (iii) the nonhomogeneous Dirichlet boundary term adds a lifting, and (iv) there is no `y` to differentiate with respect to. Do not cite Paper A as proving `face_flux=dE/dy` or `residual=dE/dx` in the HOFVM sense.

---

## 2. Paper B — Lipnikov and Manzini (2016)

### B.1 Citation / version / DOI

- K. Lipnikov, G. Manzini, “Discretization of mixed formulations of elliptic problems on polyhedral meshes,” arXiv:**1610.05850v1** [math.NA], 19 October 2016, 27 pp. (title page p. 1).
- The PDF does not print a DOI. The repository `research/energy/literature/README.md` records the book-chapter citation *Lecture Notes in Computational Science and Engineering* **114** (2016), 309–340; that bibliographic detail is not verifiable from the PDF text; the PDF itself identifies the arXiv version.
- Scope of this chapter: a review/design-principles chapter. It contains both low-order MFD/FV/FE bridges (Sections 2–3) and a high-order MFD summary (Section 4.1), plus a nonlinear low-order extension (Section 4.2). The arbitrary-order section is a summary that cites Paper A (reference [30], p. 26) for the detailed construction and error proof.

### B.2 Exact discrete unknowns (low-order and high-order)

#### Low-order baseline (`r=0`, Section 3.2, p. 10)

| Space | Definition / count | Locator |
|---|---|---|
| `C_h` | one scalar DOF per cell (cell value/average `p_c`); dimension = number of cells | p. 10 |
| `Λ_h` | one pressure/interface DOF per face (`λ_f`); dimension = number of faces | p. 10 |
| `F_h` | one flux DOF per boundary face and **two** per interior face before continuity; after constraint `u_f^{c1}=u_f^{c2}` (3.6), one flux value per face | p. 10, (3.6) |

`p^I_c` is typically the cell average; `λ_f` can be associated with the value of a smooth function at the face centroid; `(u_f^c)^I` is the face average of `u·n_f` with a fixed normal `n_f` (p. 10). The constraint (3.6) enforces normal-flux continuity. The local primary divergence is defined by the divergence theorem, `(DIV u_h)|_c = (1/|c|)Σ_{f∈∂c}|f|σ_{c,f}u_f^c` (3.7), p. 11; `σ_{c,f}=±1` is the orientation sign relative to the exterior normal `n_{c,f}`.

#### High-order summary (Section 4.1, pp. 19–20)

**Paper statement** (p. 19, see also Figure 3):

- `C_h` “contains multiple pressure unknowns that can be associated with the solution moments up to order r.” (The chapter does not print explicit moment definitions or count formulas in this section.)
- `F_h` “contains multiple flux unknowns both associated with the mesh cells and the mesh faces.”
- “The cell-based degrees of freedom represent moments of the flux up to order r except for the zero-th order moment.”
- “The face-based degrees of freedom represent flux moments up to order r+1.”
- The discrete divergence is defined cellwise by the commutation property `DIV_c u^I_c = (div u)^I_c = ...` (p. 19); for `ψ∈P^r(c)`, `(div u)^I_c = (1/|c|)∫_c(div u)ψ dx = ...` is computed using only the DOFs of `u^I` (displayed formula p. 19).

**Interpretation / gap:** This is a verbal summary of the same DOF pattern as Paper A: scalar cell moments up to degree `r`, flux cell moments except the zero-th, and face flux moments up to degree `r+1`. Paper B does **not** give the explicit orthogonal-polynomial definitions, counts `n_r^E`, `n_{r+1}^f`, or test spaces in Section 4.1; it cites [30] for the detailed construction/error analysis. No scalar face unknown `Λ_h` appears in the high-order section; `Λ_h`/`λ_f` are part of the low-order mixed-hybrid formulation and the nonlinear extension (Sections 3 and 4.2), not the arbitrary-order Section 4.1.

### B.3 Local inner product, consistency/stability, reconstruction

#### Low-order matrix and parameter rule (Section 3.2, pp. 11–12)

**Scalar product** (3.8): `[p_c,q_c]_{C_h,c}=|c|p_c q_c`.

**Flux consistency** (3.9), p. 11:

```text
[u^I_c,v^I_c]_{F_h,c} = ∫_c K_c^{-1} u·v dx   ∀u∈(P^0(c))^d, ∀v∈S^F_c,
S^F_c = {v: div v∈P^0(c), v·n_f∈P^0(f) ∀f∈∂c}.
```

Using `u=K_c∇q^1` with `q^1∈P^1(c)`, integration by parts gives the matrix equation `M_{F,c}(K_c∇q^1)^I_c = r_c(q^1)` (3.10), with `N_c=[(K_c∇x)^I_c, ...]`, `R_c=[r_c(x),...]` (3.11) and `M_{F,c}N_c=R_c` (3.12), p. 12.

**Lemma 3.1**, p. 12: `R_c^T N_c = |c|K_c`. The explicit formula (3.13), p. 12:

```text
M_{F,c} = R_c(R_c^T N_c)^{-1}R_c^T + γ_c P_c,
P_c = I − N_c(N_c^T N_c)^{-1}N_c^T,
```

with a positive factor `γ_c`; “A recommended choice for `γ_c` is the mean trace of the first term.” A family is obtained by replacing `γ_c` with an arbitrary symmetric positive definite matrix `G_c`:

```text
M_{F,c} = R_c(R_c^T N_c)^{-1}R_c^T + P_c G_c P_c.
```

Stability condition (3.14), p. 12:

```text
C_1 |c| Σ_{f∈∂c}|v_f^c|² ≤ v_c^T M_{F,c} v_c ≤ C_2 |c| Σ_{f∈∂c}|v_f^c|²
```

for every boundary-face vector `v_c={v_f^c}_{f∈∂c}`; `C_1,C_2` are generic constants independent of `h`, and the paper says their existence can be shown using (M1)–(M4). The stability of the method depends on the spectral bounds of `G_c`, which should be uniformly bounded by `γ_c` (p. 12). This is the low-order parameter/spectral rule; the high-order section does not print a separate formula.

**Parameter / spectral rule (exact wording).** Positive factor `γ_c`, recommended **“mean trace of the first term”** (not “trace”; compare Paper A's “usually the trace of matrix `M_0`”); arbitrary SPD `G_c` allowed with spectral bounds uniformly bounded by `γ_c`. The constants `C_1,C_2` are asserted to exist via the mesh assumptions but are not computed numerically. Thus, as in Paper A, the product is part of a family and is not a uniquely fixed canonical matrix.

**Local derived gradient** (low-order, (3.16), p. 13): the local formulation uses `[u_c,λ_c]_{Λ_h,c}=Σ_{f∈∂c}σ_{c,f}|f|λ_f u_f^c` (3.15) and

```text
\widehat{GRAD}_c (p_c,λ_c) =
−M_{F,c}^{-1} [σ_{c,f_1}|f_1|(p_c−λ_{f_1}), ..., σ_{c,f_{n_c}}|f_{n_c}|(p_c−λ_{f_{n_c}})]^T,
```

with `u_c=−\widehat{GRAD}_c(p_c,λ_c)` and `DIV_c u_c=b^I_c` (p. 13). This is an explicit low-order derived-gradient/flux formula; it is **not** the high-order reconstruction. Lemma 3.2 (p. 13) proves equivalence of local and global mimetic formulations under (2.8). The low-order nonlocal gradient matrix relation is also printed as `\widehat{GRAD}=−M_F^{-1}DIV^T M_C` (p. 5).

#### High-order consistency conditions (Section 4.1, p. 20)

**Paper statement** (constant `K`). First consistency condition:

```text
[p^I_c,q^I_c]_{C_h,c} = ∫_c p q dx   ∀p,q∈P^r(c).
```

Flux consistency is the exactness property

```text
[u^I_c,v^I_c]_{F_h,c} = ∫_c K_c^{-1} u·v dx
      ∀u∈K_c∇P^{r+2}(c), ∀v∈S^F_c,
S^F_c = {v: div v∈P^r(c), v·n_f∈P^{r+1}(f) ∀f∈∂c}.
```

The paper says the right-hand side is computable from the DOFs, writes `v^I_c` via the consistency condition, and states that the analogue of Lemma 3.1 holds because `K_c∇\tilde q∈S^F_c` for any polynomial `\tilde q∈P^{r+2}(c)` (p. 20). It does **not** print explicit `N,R` matrices or the formula for `M_{F,c}` at order `r`; it says the construction follows the same three steps as above and cites [30] for the error estimates.

**Variable `K` modification** (**Paper statement**, Remark 4.1, p. 20): if `K` is not constant, let `Π_c^{r+1}` be the local L² projector onto order-`r+1` polynomials; the consistency condition becomes

```text
[(Π_c^{r+1}(K∇q))^I, v^I_c]_{F_h,c} = ∫_c ∇q·v dx
      ∀q∈P^{r+2}(c), ∀v∈S^F_c.
```

(Note: one PDF text extraction dropped the `+1` in `Π_c^{r+1}`; the layout extraction of p. 20 shows `Π_c^{r+1}`, and this matches Paper A's (2.23) with `k=r`.) The chapter does not give a regularity assumption on `K` for this modification.

**Reconstruction.** Paper B's high-order section says only that `div v` inside a cell and `v·n_f` on faces are reconstructed from the DOFs, citing [30] (p. 20). It gives no explicit cell-interior full flux polynomial reconstruction, no explicit scalar reconstruction formula at order `r`, and no lifting operator; those details are in Paper A. The low-order derived gradient (3.16) is explicit but is not an arbitrary-order reconstruction.

### B.4 Numerical flux and local conservation

- **Low-order:** `F_h` has one boundary and two interior one-sided face values constrained by (3.6), hence a single-valued normal flux per face. `DIV` is defined by the divergence theorem `(DIV_c u_c)=(1/|c|)Σ_f |f|σ_{c,f}u_f^c` (3.7), and the scheme solves `DIV_c u_c=b^I_c` (3.2), p. 9. The chapter states generally that FV methods start from a **discrete representation of the flux balance equation** and that this representation is exact (p. 2), and that the mimetic duality gives discrete conservation laws (p. 6). Thus the low-order balance is exact for the discrete divergence; the PDE equality `DIV u=b^I` is the solved equation.
- **High-order:** `DIV` is defined by the commutation property and integration by parts (p. 19); taking `ψ=1` gives the zero-moment cell balance with shared face flux moments. **Reviewer inference:** exactly as in Paper A, the zero-th moment test yields `Σ_f σ_{c,f}|f|u_f^c=|c|b_c`, i.e. local balance, while higher moments are additional equations. Paper B does not write a numbered local-conservation theorem for the high-order scheme in Section 4.1. There is no explicit high-order numerical-flux formula in terms of pressure differences in this chapter; the flux is part of the mixed solution. The low-order HFV/MFV variants in Section 3.3 have additional stabilization parameters `α_{c,f}>0` (p. 15) and are not the high-order scheme.

### B.5 Boundary and load treatment

- The main low-order mixed problem (3.1), p. 8, is posed with **homogeneous Dirichlet boundary conditions on ∂Ω**. The local formulation imposes `λ_f=0` for boundary faces (p. 13). The chapter notes that boundary conditions can be incorporated by the mixed-hybrid formulation and explicitly says it does not follow the boundary-enrichment approach of [31] (p. 6). It does not give a nonhomogeneous Dirichlet boundary functional, Neumann/Robin data, mixed partitions, or pure-Neumann compatibility.
- Load: the source is `b` in (3.1); the flux balance uses `b^I_c` (3.2)/(3.5), with `b^I` described as an interpolant (p. 8–9, p. 12 returns `b^I∈C_h`). The exact moment/quadrature definition of `b^I` is not printed in this chapter.
- The nonlinear **Marshak heat equation** example (Section 4.2.2, p. 23) mentions a time-dependent Dirichlet condition on the left, a constant Dirichlet condition on the right, and homogeneous Neumann conditions on the remaining sides; this is a numerical example for the nonlinear scheme (Section 4.2), not a general mixed-boundary formulation, and no discrete Neumann/Robin boundary equation is given. It is outside the linear arbitrary-order method.
- High-order Section 4.1 does not separately discuss boundaries or loads; it inherits the homogeneous Dirichlet setting of Section 3 by context (the chapter does not restate a boundary theorem for Section 4.1).

### B.6 Polynomial exactness and convergence theorem statements

**Low-order error estimate** (**Paper statement**, p. 14): with shape-regular cells, `x_c` the centroid, Lipschitz boundary, and the mesh assumptions (M1)–(M4) of p. 9,

```text
|||p^I−p_h|||_{C_h} + |||u^I−u_h|||_{F_h} ≤ C h.
```

If additionally `Ω` is convex and `C_1` in (3.14) is sufficiently large, then
`|||p^I−p_h|||_{C_h} ≤ C h²` (p. 14). The chapter assumes `K` piecewise constant on the mesh (p. 8); if `K_c` is not constant it says one can take its values at cell centroids without losing approximation order (p. 9) — this is a low-order statement, not the high-order proof.

**High-order error estimate** (**Paper statement**, p. 20, quoting [30]):

```text
|||p^I−p_h|||_{C_h} + |||u^I−u_h|||_{F_h} ≤ C h^{r+2}.
```

The chapter says “The following error estimates have been shown in [30]”; reference [30] on p. 26 is the technical report version of Paper A (Gyrya–Lipnikov–Manzini, “The arbitrary order mixed mimetic finite difference method for the diffusion equation,” LA-UR-15-00000, submitted to *Mathematical Modelling and Numerical Analysis*). Paper B does **not** restate the high-order regularity of `p`, the `K` regularity, or the full mesh assumptions for this quoted estimate; those are in Paper A (there with `r=k`, `p∈H^{k+3}`, `K∈W^{k+2,∞}` local, (HG) mesh). The chapter's general mesh assumptions in Section 3.1 are (M1)–(M4) (p. 9): bounded faces/edges per cell, measure/shape bounds, star-shaped cell/face properties, and a pyramid condition; Agmon (3.4) and `P_1` approximation (3.5) are quoted. The high-order consistency conditions are, for constant `K`, exactness against `K∇P^{r+2}` and `S^F_c`; Remark 4.1 handles variable `K` with `Π^{r+1}`.

### B.7 Static condensation

**Not found in Paper B.** Full-text search finds no “static condensation”, “condens”, or “Schur”. The chapter proves local/global equivalence for the low-order mixed-hybrid formulation (Lemma 3.2, p. 13) and discusses FV/FE bridges, but does not eliminate cell unknowns to a face system. All `C_h`, `F_h` (and low-order `Λ_h`) unknowns are retained in the stated formulations. No condensation statement exists for the high-order Section 4.1 either.

### B.8 Relation to the HOFVM contract and D0

**D0 verdict: PASS by description for the high-order scheme; not fully self-contained.** Section 4.1 says `C_h` contains multiple pressure unknowns associated with solution moments up to order `r` (p. 19), i.e. the high-order scalar state has independent moment unknowns; the DOF count/formulas are not printed in this chapter but are in Paper A ([30]). The low-order `r=0` scheme has only one scalar DOF per cell; it should not be used as evidence for D0 at high order. The high-order flux also has independent cell and face moment blocks (p. 19).

**Face flux = `dE/dy`; cell residual = `dE/dx`: NOT stated / not formulated.** Paper B emphasizes discrete duality (2.1), (2.8), and the derived gradient `\widehat{GRAD}=−M_F^{-1}DIV^T M_C` (p. 5). This is a discrete integration-by-parts/adjoint pair, not a scalar energy functional in oriented face-difference variables. The high-order scheme has no scalar face unknowns (`Λ_h` is not present in Section 4.1), so there are no face-difference variables `y`; the low-order `λ_f` are face-pressure interface unknowns, not high-order face differences, and the low-order flux formula (3.16) is a mixed constitutive relation with `M_{F,c}^{-1}`, not a derivative of an energy in face differences. The chapter's “conservation of the total discrete energy” discussion (p. 6) is for the Euler equations via operator duality, not for the elliptic diffusion energy contract of HOFVM. The residual equations are discrete divergence/balance equations (`DIV u=b^I`), not `dE/dx`.

---

## 3. Cross-paper comparison

| Item | Paper A: Gyrya–Lipnikov–Manzini 2016 | Paper B: Lipnikov–Manzini 2016 |
|---|---|---|
| Role | Full primary arbitrary-order mixed MFD paper with definitions, proof, numerical tests | Review/design-principles chapter; low-order fields + summary of the arbitrary-order scheme |
| Citation | *ESAIM:M2AN* 50 (2016) 851–877; DOI 10.1051/m2an/2015088 | arXiv:1610.05850v1, 27 pp. (19 Oct 2016); README records LNCSE 114 (2016) 309–340; no DOI in PDF |
| Scalar DOFs | `P_k` moments `q_{E,i}`, `i=0..n_k^E−1`, per cell; counts explicit | Low order: 1 per cell. High order: multiple moments up to order `r` per cell (no explicit basis/count printed) |
| Flux cell DOFs | `n_k^E−1` per cell, moments against `∇P_k` | Low order: none beyond face flux. High order: moments up to order `r` except zero-th (verbal) |
| Flux face DOFs | `n_{k+1}^e` normal-flux moments per face; shared across adjacent cells | Low order: one per face after continuity. High order: moments up to order `r+1` per face |
| Scalar face DOFs | None | Low order: `λ_f` one per face. High order: none in Section 4.1 |
| Local scalar product | `|E|Σ p_{E,i}q_{E,i}` (exact L² projection) | Low order `|c|p_cq_c`; high order exact on `P^r(c)` |
| Local flux product | `M_E` on all flux DOFs; (S1) stability + (S2) `P_{k+2}` consistency | Low order `M_{F,c}` from `R(R^T N)^{-1}R^T+γP`; high order exactness on `K∇P^{r+2}` and `S^F_c`; explicit high-order matrix formula not printed |
| Parameter/spectral rule | `μ_E` scalar factor, “usually trace of `M_0`”; wider family; (S1) with `σ_*,σ^*` independent of `h`; no explicit optimal/unique choice | Low order: positive `γ_c`, “recommended mean trace of the first term”; arbitrary SPD `G_c`; stability (3.14) with `C_1,C_2` from mesh assumptions; high order defers to [30] |
| Reconstruction | Scalar `\tilde q` from (2.14); face normal flux polynomial; `DIV` via exact integration by parts; no full interior flux reconstruction; lifting only for analysis | Low order explicit derived gradient (3.16); high order reconstruction of `div v` and `v·n_f` via DOFs/consistency, no explicit full flux formula |
| Numerical flux/conservation | Flux primary unknown; shared face DOFs; (2.5b) all `q_h`; zero-moment cell balance structural, PDE balance at solution | Discrete divergence theorem (3.7), exact flux balance (3.2) in low order; high order `DIV` via integration by parts; no numbered high-order conservation theorem |
| Boundary/load | Nonhomogeneous Dirichlet on all `Γ` via (2.6); source `f` moments in (2.5b); no Neumann/Robin/mixed | Homogeneous Dirichlet in main mixed problem; source `b`; Marshak example mentions Neumann but no discrete boundary formulation; no nonhomogeneous Neumann/Robin/mixed scheme |
| Convergence | Thms 4.1 and 5.1: `X_h`/`Q_h` errors `≲h^{k+2}||p||_{k+3}`, `p∈H^{k+3}`, `K∈W^{k+2,∞}` used, (HG) mesh; Thm 5.7 reconstructed L² `h^{k+1}`, H¹ `h^k`; observed `h^{k+3}` superconvergence for `k≥1` unexplained | Low order: `h` error, under convexity + large `C_1` scalar `h²`; high order: quoted `Ch^{r+2}` from [30], assumptions not restated |
| Static condensation | Absent | Absent |
| D0 | PASS: cell scalar moments independent and retained in system | PASS by high-order description, but chapter not self-contained; low-order has mean only |
| Face flux `=dE/dy` contract | Not formulated; no `y`; no energy functional; saddle-point mixed method | Not formulated; low-order has `λ_f` but not high-order face differences; no energy functional |
| Cell residual `=dE/dx` | Not formulated; equation is discrete divergence balance; discrete gradient explicitly avoided | Not formulated; equation is discrete divergence balance/duality |
| Primary source for explicit high-order formulas | Yes | No; Section 4.1 summarizes/cites [30] (Paper A) |

---

## 4. Mapping to HOFVM contract (`face flux = dE/dy`; genuine cell moments)

| HOFVM requirement | What the two papers actually provide | Verdict / explicit gap |
|---|---|---|
| **Genuine added solution DOFs (D0)** | Paper A `Q_h` has `n_k^E` independent scalar cell moments per cell (`P_k`), all used in (2.5a)–(2.5b); paper B high-order section states multiple pressure moments up to order `r` per cell; no static condensation/postprocessing-only treatment | **D0 PASS** for both in intent (Paper B relies on Paper A for explicit formulas). The method is mixed: flux also has independent cell moments. |
| **One single-valued face flux, opposite outward signs** | Paper A: shared face normal-flux moments, continuity automatic (Remark 2.3); divergence uses outward `n_{E,e}`. Paper B: continuity constraint (3.6), divergence (3.7) with `σ_{c,f}` | **P1-type structure present** for the face-moment vector (and its degree-0 part). The balance equation holds at solution; face single-valuedness is structural. |
| **`face flux = dE/dy` with oriented face-difference variables `y`** | No scalar face variables in high order; face flux is an independent mixed unknown; no energy `E(x,y)`; no derivative map; Paper A avoids discrete gradient (p. 854); Paper B has only duality/adjoint `GRAD=−M^{-1}DIV^T M` and low-order face pressure `λ` | **NOT MET / not in papers.** There is no `y` and no `dE/dy`. Low-order `λ_f` is face pressure, not face difference, and belongs to the `r=0` formulation. |
| **`cell residual = dE/dx`** | Second equation is discrete divergence balance `[DIV u_h,q_h]_Q=[f_h,q_h]_Q` (Paper A) or `DIV u=b^I` (Paper B); the paper calls Paper A's formulation saddle-point (p. 854) | **NOT IN PAPERS.** No scalar total energy functional is stated whose `x`-gradient is the cell residual. A reduced SPD operator for `p_h` after flux elimination is a reviewer inference, not a paper theorem/statement. |
| **SPD / energy structure** | `M_E` is SPD local product approximating `K^{-1}`; mixed saddle-point system; adjoint pair `DIV`/`GRAD`; local stability (S1)/(3.14); no explicit discrete primal energy `E(x,y)` | **Partial.** Local SPD metric and mixed duality present; the HOFVM energy-gradient contract with `E(x,y)` is absent. |
| **Parameter-free canonical rule (P4)** | `μ_E` free scalar (“usually trace M_0”); low-order `γ_c` positive, “recommended mean trace of the first term”; arbitrary SPD `G_c`; wider family; spectral condition is an assumption | **FAIL / not established.** Papers do not fix a canonical parameter-free matrix or prove explicit uniform constants for the recommended choice. (One may choose a deterministic rule, but that is a new spec/audit, not a paper result.) |
| **General boundary coverage (B)** | Nonhomogeneous Dirichlet only in Paper A; homogeneous Dirichlet main formulation in Paper B; one Marshak example mentions Neumann; no mixed/Neumann/Robin/nonhomogeneous-Neumann formulation, no pure-Neumann kernel discussion | **Partially met only for Dirichlet.** General boundary contract is an explicit gap. |
| **Static condensation (not a hard project gate, but asked)** | Not in either paper; full mixed system retained | **Not found.** Any condensation is new work. |
| **High-order converged theorem** | Paper A gives `h^{k+2}` in `X_h`/`Q_h` for `p∈H^{k+3}`, `K∈W^{k+2,∞}` local, (HG); flux flux error; reconstructed `L² h^{k+1}`, `H¹ h^k` | **Available as reference theorem**, with cited assumptions; not a proof of the HOFVM `dE/dy` contract. |

**Bottom line on the contract.** The papers support using **genuine cell moments** (D0) and a **single-valued face normal-flux moment vector** with a discrete divergence balance (conservation structure). They do **not** support identifying the flux as `dE/dy` for oriented face-difference variables, nor the cell residual as `dE/dx`, and they do not provide a canonical parameter-free `M_K`, general mixed/Neumann boundary treatment, or static condensation. Treat MFD as a high-order mixed comparator/reference, not as a derivation of the HOFVM energy contract.

---

## 5. What to reuse for a P0 candidate spec

1. **DOF layout and unisolvence.** Reuse Paper A's DOF organization as a candidate baseline:
   - scalar: `n_k^E` moments of `P_k(E)` per cell, including the mean;
   - flux: `n_k^E−1` cell moments against `∇P_k(E)` plus `n_{k+1}^e` normal-flux moments per face, with interior-face moments shared;
   - explicit counts (2D/3D) and the fact that `n_k^E`, `n_{k+1}^e` are computable; check unisolvence for every local space.
   A P0 spec should state counts per cell/face and the local dimension formula; do not rely on the printed `n_{k+1}^E×n_{k+1}^E` typo in (2.26).
2. **Local consistency/stability conditions.** Reuse (S2)/(2.23) (or equivalent discrete integration-by-parts (2.25)) and (S1)/(2.21), plus the matrix assembly (2.27)–(2.29) as a baseline local product. If reusing, **lock a specific rule** for `μ_E` (e.g. `tr(M_0)`, or another explicitly defined geometry/coefficient rule) and separately prove/audit the uniform spectral bounds (S1), because the papers only leave it as “usually”/family and assume the bounds. That is required for P4; do not treat “trace” as automatically certified.
3. **Conservation structure.** Reuse the shared face-moment DOFs and the integration-by-parts divergence definition to get an exact structural single-valued face balance; define orientation signs explicitly (`σ_{E,e}`/`σ_{c,f}`). For the P0 spec, write the residual as a face-moment incidence operator (with one value per interior face and opposite outward signs), and state whether you need the full face-moment vector or only its zero-th moment for the requested cell balance. Paper A's `DIV` is an exact algebraic identity for all flux fields; the PDE balance is imposed by the discrete equation.
4. **Exactness/theorem template.** Reuse `P_{k+2}` consistency and the error-theorem hypothesis set: `p∈H^{k+3}`, `K∈W^{k+2,∞}` local (plus strong ellipticity), `(HG)` star-shape shape-regular sub-partition, and the discrete inf-sup/lifting structure. For a more general boundary/coefficient class, do not inherit these assumptions silently; re-prove or state the gap. Paper A's numerical superconvergence `h^{k+3}` for `k≥1` is observed only, not a theorem.
5. **Dirichlet boundary/load handling.** Paper A's nonhomogeneous Dirichlet functional (2.6) with `g` tested against the face polynomial is reusable for a Dirichlet part. The source load `[f_h,q_h]_{Q_h}` (with `f_h` made explicit as moments of `f`) is reusable. **Neumann/mixed/pure-Neumann** must be designed separately; neither paper provides a discrete recipe.
6. **Reconstruction details to reuse.** Scalar cell polynomial reconstruction (2.14), face normal-flux polynomial (Remark 2.5), and the `DIV` integration by parts (p. 859) are explicit and reimplementable. There is no reusable explicit full cell flux reconstruction in Paper A; if the P0 spec requires it, specify a new reconstruction rather than attributing it to MFD.
7. **Do not reuse/overclaim.** Do not claim `face flux=dE/dy`, `residual=dE/dx`, canonical `M_K`, static condensation, or general boundaries from these papers. If the candidate's target is the HOFVM energy-gradient contract, construct the energy and face-difference variables explicitly; MFD supplies a mixed comparator and a tested DOF/matrix/consistency/stability pattern.

---

## 6. Open questions / not found in the papers

**Missing details (with page-search record).**

1. **Static condensation / Schur complement:** not found in either PDF. Search terms `static`, `condens`, `Schur` over all 27 pages of each: Paper A's only `static`-like hit is `magnetostatics` in reference [40]; Paper B none; no `condens`/`Schur` hits. The formulations retain all cell and face unknowns.
2. **Neumann, Robin, mixed boundaries, nonhomogeneous Neumann, pure-Neumann compatibility/kernel:** not found. Paper A: zero hits for `Neumann`/`Robin`/`mixed bound`; only Dirichlet on all of `Γ`. Paper B: `Neumann` occurs only on p. 23 in the Marshak numerical example (homogeneous Neumann on remaining sides); no discrete Neumann/Robin boundary equation, no mixed-boundary partition, no nonhomogeneous Neumann definition, no pure-Neumann kernel/compatibility statement. Paper B's main Section 3 uses homogeneous Dirichlet on all of `∂Ω`.
3. **Exact parameter rule for `M_K` (high order):** Paper A does not give a unique rule; only “`μ_E` is a scalar factor, usually the trace of matrix `M_0`” (p. 861). Paper B low order gives “positive `γ_c`”, “recommended mean trace of the first term” (p. 12); high-order Section 4.1 does not restate the parameter rule or explicit high-order `M_{F,c}` formula. Neither paper computes explicit uniform `σ_*,σ^*` / `C_1,C_2` for the recommended choice, nor proves that the recommended trace choice is optimal/canonical. What is proved/assumed: stability bounds exist under mesh assumptions (Paper B p. 12; Paper A assumes (S1)).
4. **Explicit full cell-interior flux reconstruction / post-processing:** not found in Paper A (only face normal reconstruction, cell moments, and the abstract `M_E`/lifting). Paper A Remark 5.8 says better pointwise scalar post-processing for arbitrary `k` is under development (p. 871). Paper B's high-order section only says `div v` and `v·n_f` can be reconstructed (p. 20). If a pointwise flux field is required, it must be specified separately.
5. **Definition of `f_h` in Paper A:** the scheme uses `f_h` (2.5b) without a displayed standalone interpolation definition; the proof on p. 859 identifies it with `f^I`. Whether `f_h` is always `f^I` (moment interpolant) or could be another projection is not stated explicitly. Source/load accuracy beyond moments is not separately analyzed.
6. **Printed dimension in Paper A (2.26):** `M_E` is printed as `n_{k+1}^E×n_{k+1}^E`, inconsistent with the local DOF dimension from (2.10) and the `n_{k+2}^E−1` columns of `N,R` in (2.27)–(2.29); treat as apparent typo and verify against the published/book source before implementation.
7. **Paper B high-order section is not self-contained:** no explicit basis/moment definitions, counts, `N,R` matrices, explicit `M_{F,c}` formula, regularity assumptions, or boundary/load formulation for Section 4.1; it explicitly delegates the error estimate to [30] (Paper A's technical report). Do not cite Paper B alone for a complete high-order specification.
8. **High-order superconvergence:** Paper A reports `O(h^{k+3})` scalar `Q_h` errors for `k≥1` on M1–M3 but says it has no theoretical explanation (p. 875, §7). It is not a proved theorem and should not be used as a convergence guarantee.
9. **Nonconstant `K` in Paper B:** Section 4.1 Remark 4.1 gives a modified consistency condition using `Π_c^{r+1}` but no regularity/quantitative proof; the low-order statement about evaluating `K_c` at centroids (p. 9) is not an arbitrary-order proof. Paper A's assumption `K_{ij}∈W^{k+2,∞}` (p. 853) is the primary explicit regularity.
10. **No scalar face variables in high order:** Paper A has none; Paper B's high-order section has none. The face-pressure space `Λ_h` exists only in the low-order mixed-hybrid and nonlinear parts. This is a structural gap relative to any project construction that expects scalar face-difference variables at high order.

**Reviewer open items (not paper gaps, but relevant to a candidate).**

- Whether a particular canonical choice of `μ_E` (for example `μ_E=tr(M_0)` or a normalized mean trace) yields a mesh-uniform spectral bound for the P2 analysis, and how it interacts with the `h_E²` cell-moment scaling in (2.22). The papers do not answer this.
- Whether a P0 candidate can derive an energy functional `E(x,y)` whose `y`-gradient is the shared face flux while retaining the MFD DOF layout; this is not done in either paper and would be new work.
- Whether static condensation onto face moments preserves the SPD/stability structure and the P0 conservation identity; not addressed.
- Boundary/load closure for Neumann/mixed partitions, including the pure-Neumann constant kernel; not addressed.

---

## 7. Verification of prior survey notes and notes on interpretation

- `research/energy/mfd-survey/report.md` says MFD is a parameter family with spectral stability; this is confirmed: Paper A (S1)/(2.21), free `μ_E`/wider family (p. 861); Paper B (3.13)–(3.14), free `γ_c`/SPD `G_c`/spectral bounds (p. 12). However, the survey's statement should not be read as “uniform spectral bounds are proved with explicit constants”: both papers assume/assert existence of upper/lower constants; they do not derive explicit quantitative bounds for a fixed parameter rule.
- The survey's “energy→flux=gradient/Riesz” picture is a broader interpretation; in these two papers there is no scalar energy `E(x,y)`, no `y` oriented face-difference variable, and no `dE/dy` identity. Paper A explicitly avoids introducing the discrete gradient and works with the saddle-point mixed formulation (p. 854). Paper B's duality formulas are adjoint/integration-by-parts relations, not a variational energy in face differences.
- Paper B is a review chapter. For arbitrary-order formulas and the convergence proof, the primary source is Paper A; Paper B Section 4.1 is a summary and cites Paper A as [30]. The survey's bibliographic inclusion of both is appropriate, but a P0 spec should cite Paper A for explicit equations and Paper B for the general equivalence/low-order context.
- Paper B's high-order `C h^{r+2}` estimate is not an independent theorem in that chapter; it quotes [30]. The regularity assumptions `p∈H^{r+3}`, `K∈W^{r+2,∞}` should be imported from Paper A, not attributed to Paper B.

---

## 8. Locator summary for the success gate

| Extraction item | Paper A (Gyrya–Lipnikov–Manzini) | Paper B (Lipnikov–Manzini) |
|---|---|---|
| 1 Citation/version/DOI/arXiv | p. 851; DOI 10.1051/m2an/2015088 | p. 1; arXiv:1610.05850v1 (19 Oct 2016); no DOI printed; README gives LNCSE 114, 309–340 |
| 2 Scalar/flux DOFs and polynomial spaces | (2.9)–(2.13), pp. 857–858; dims p. 856; counts table above | Low order p. 10; high-order verbal p. 19, Fig. 3 |
| 3 Local product `M_K`, consistency/stability, parameter | (2.20)–(2.29), pp. 860–861; (S1) (2.21); (S2) (2.23); `μ_E` quote p. 861 | Low order (3.8)–(3.14), pp. 11–12; high-order consistency p. 20, Remark 4.1 |
| 4 Numerical flux and local conservation | Shared face DOFs Remark 2.3 p. 858; DIV pp. 858–859; (2.5b); zero-moment balance inference | Low order (3.2), (3.6), (3.7), pp. 9–11; high-order DIV p. 19; no high-order conservation theorem |
| 5 Boundary/load | Dirichlet functional (2.6), p. 854; source (2.5b); no Neumann/mixed | Homogeneous Dirichlet p. 8, p. 13; source `b^I` p. 9; Marshak example p. 23 only mentions Neumann |
| 6 Exactness/convergence theorem and assumptions | §2.3.5/§3; Thm 4.1 p. 864, Thm 5.1 p. 866, Thm 5.7 p. 870; (HG) pp. 854–855; `p∈H^{k+3}`, `K∈W^{k+2,∞}` | Low-order estimate p. 14; high-order quote `C h^{r+2}` p. 20; (M1)–(M4) p. 9; refers to [30] |
| 7 Static condensation | Not found (searched); saddle-point system retained | Not found (searched); local/global equivalence Lemma 3.2 only |
| 8 Contract and D0 | D0 PASS (2.9), (2.5); no `dE/dy`/`dE/dx` energy formulation; saddle-point p. 854 | D0 PASS by high-order description p. 19; low-order only mean; no high-order `dE/dy`/`dE/dx`; no high-order face scalar variables |
