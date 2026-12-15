# HHO/FVE primary-paper extraction (worker `literature-hho`)

Scope: the three downloaded HHO papers only. Every paper claim is marked with the original equation/theorem/section label and a page locator. Page locators give the PDF page and, when the PDF carries journal pagination, the printed journal page. `[P]` = stated in the paper; `[I]` = reviewer inference, not a statement made in the paper.

Notation used below: `P^k(D)` is the space of scalar polynomials of total degree `<= k` on a cell `T` (d variables) or face `F` (d-1 variables). `h_T` is the cell diameter, `h_F` the face diameter, `n_TF` the unit normal to `F` pointing out of `T`. `pi^{0,k}` is the L2-orthogonal projector; the papers sometimes write `pi^k_T`, `pi^k_F`.

Convention used for the local energy functional: none of the three papers writes an explicit functional `E_h(u_h)`; they write the symmetric bilinear form `a_h` (and call its induced norm an energy norm). The functional `E_h(u_h) = (1/2) a_h(u_h,u_h) - l_h(u_h)` and its derivatives are `[I]` reconstructions from the stated symmetric bilinear form, used in §5.

## 0. Version/citation summary and search log

| Local file | Citation/version as printed | DOI |
|---|---|---|
| `di-pietro-ern-2015-hho-variable-diffusion.pdf` | D. A. Di Pietro, A. Ern, "Hybrid high-order methods for variable-diffusion problems on general meshes", C. R. Acad. Sci. Paris, Ser. I 353 (2015) 31–34; received 11 July 2014, accepted 20 Oct 2014, available online 3 Nov 2014 (PDF p. 1 / p. 31) | 10.1016/j.crma.2014.10.013 |
| `cockburn-di-pietro-ern-2016-hho-hdg-bridge.pdf` | B. Cockburn, D. A. Di Pietro, A. Ern, "Bridging the hybrid high-order and hybridizable discontinuous Galerkin methods", ESAIM: M2AN 50 (2016) 635–650; received 10 Feb 2015, revised 4 July 2015, published online 23 May 2016 (PDF p. 1 / p. 635) | 10.1051/m2an/2015051 |
| `di-pietro-ern-2017-introduction-to-hho.pdf` | D. A. Di Pietro, R. Tittarelli, "An introduction to Hybrid High-Order methods", arXiv:1703.05136v2 [math.NA], 20 Apr 2017, 50 pp. (PDF p. 1). **Author check:** the PDF title page lists Di Pietro and Tittarelli, not Ern; the local filename says `di-pietro-ern-2017` and the literature README correctly lists Di Pietro and Tittarelli. | arXiv:1703.05136v2 (no journal DOI printed in this version) |

What is placed in the paper vs. inferred is separated below. All PDFs were readable (PyMuPDF `page.get_text()` with explicit `===== PAGE n =====` markers and a `pdftotext -layout` cross-check). Full-text searches over all pages for the absent items are recorded in §7.

## 1. Di Pietro–Ern 2015 (CRAS 353, 31–34) — variable diffusion, primal HHO

### 1.1 (1) Citation/version

See §0. Four-page note; proofs are sketches/adaptations of [7] (2014 HHO) and Lemma 2.1 gives a proof sketch.

### 1.2 (2) Actual independent cell and face unknowns (DOF table)

Local space (PDF p. 2 / p. 32):
`U^k_T := P^k_d(T) x {x_{F in F_T} P^k_{d-1}(F)}`.
The superscript is the polynomial degree and the subscript `d`/`d-1` is the space dimension (not the degree); thus both cell and face degrees are `k`. `k >= 0` is fixed (p. 32). Local DOFs are underlined.

| Locale | Space | Degree | Dimension (general d) | 2D count |
|---|---|---|---|---|
| cell `T` | `P^k_d(T)` | `k` | `binom(k+d, d)` | `(k+1)(k+2)/2` |
| each face `F` of `T` | `P^k_{d-1}(F)` | `k` | `binom(k+d-1, d-1)` | `k+1` |

Global space `U^k_h := {x_T P^k_d(T)} x {x_F P^k_{d-1}(F)}` with interface values patched (single-valued face unknowns), and `U^k_{h,0}` sets `v_F = 0` on every boundary face (PDF p. 3 / p. 33). Cell DOFs can be eliminated by static condensation (stated on p. 32, not detailed). Count per mesh: one cell block per cell plus one shared face block per face; the paper does not give a condensed skeletal-size formula. A representative element has `binom(k+d,d) + card(F_T) binom(k+d-1,d-1)` local DOFs.

### 1.3 (3) Local reconstruction operator

For `v_T = (v_T,(v_F)_{F in F_T}) in U^k_T`, the discrete gradient `G^k_T : U^k_T -> grad P^{k+1}_d(T)` is defined by (PDF p. 2 / p. 32, Eq. (2)):
`(kappa G^k_T v_T, grad w)_T = (kappa grad v_T, grad w)_T + sum_{F in F_T} (v_F - v_T, grad w · kappa · n_TF)_F` for all `w in P^{k+1}_d(T)`.
The paper states this is computed by solving a local (well-posed) Neumann problem in `P^{k+1}_d(T)` (p. 32), i.e. unisolvence/well-posedness is asserted there. The potential reconstruction `p^k_T : U^k_T -> P^{k+1}_d(T)` is defined by `grad p^k_T v_T := G^k_T v_T` and `int_T p^k_T v_T := int_T v_T` (p. 32; note the superscript `k` in `p^k_T` although its target is degree `k+1`; `p^k_T v_T` is said to be well-defined because `G^k_T v_T in grad P^{k+1}_d(T)`). Reduction/interpolation `I^k_T v := (pi^k_T v, (pi^k_F v)_F)` (p. 32). Approximation properties are Lemma 2.1, Eq. (3), p. 32: for `v in H^{k+2}(T)`,
`||v - p^k_T I^k_T v||_T + h_T^{1/2}||...||_{dT} + h_T||grad(...)||_T + h_T^{3/2}||grad(...)||_{dT} lesssim rho_T^alpha h_T^{k+2} ||v||_{H^{k+2}(T)}`, with `alpha = 1/2` if `kappa` is piecewise constant and `alpha = 1` in general; Remark 1 (p. 33) allows `alpha = 0` if the eigenvectors of `kappa|_T` are constant and `|lambda(x)-bar lambda_T| lesssim h_T lambda(x)`.

### 1.4 (4) Discrete bilinear/energy form and stabilization

Local forms (PDF p. 3 / p. 33, Eq. (6)):
`a_T(u_T,v_T) := (kappa G^k_T u_T, G^k_T v_T)_T + s_T(u_T,v_T)`,
`s_T(u_T,v_T) := sum_{F in F_T} (kappa_F/h_F) (pi^k_F(u_F - P^k_T u_T), pi^k_F(v_F - P^k_T v_T))_F`,
with `kappa_F := ||n_TF · kappa · n_TF||_{L^infty(F)}`, and `P^k_T : U^k_T -> P^{k+1}_d(T)` given by `P^k_T v_T := v_T + (p^k_T v_T - pi^k_T p^k_T v_T)` (here `pi^k_T` is the L2 projector onto `P^k_d(T)`). Global discrete problem (Eq. (7), p. 33): find `u_h in U^k_{h,0}` such that
`a_h(u_h,v_h) := sum_T a_T(u_T,v_T) = sum_T (f,v_T)_T =: l_h(v_h) for all v_h in U^k_{h,0}`.
Scaling: the stabilization coefficient is face-wise `kappa_F/h_F` (normal diffusion component at the face divided by face diameter); the Galerkin term carries `kappa` inside `G^k_T`. No free tuning parameter appears in (6)–(7). The paper's stability Lemma 3.1, Eq. (9), p. 33:
`rho_T^{-1} ||v_T||^2_{kappa,T} lesssim a_T(v_T,v_T) lesssim rho_T ||v_T||^2_{kappa,T}`,
with `rho_T := kappa^sharp_T/kappa^flat_T >= 1` (ratio of largest to smallest eigenvalue in `T`, p. 32) and
`||v_T||^2_{kappa,T} := ||kappa^{1/2} grad v_T||^2_T + sum_F (kappa_F/h_F)||v_F - v_T||^2_F` (Eq. (8), p. 33); consequently `||v_h||^2_{kappa,h} lesssim a_h(v_h,v_h)` for `v_h in U^k_{h,0}` and (7) is well-posed (p. 33). Symmetry of `a_T` and `a_h` follows from (6) and (7); no explicit free parameter is introduced.

### 1.5 (5) Numerical flux and conservation statement

Not found in this 2015 note. The paper is in primal form: it defines the reconstructed gradient `G^k_T` and the bilinear form, but no numerical face flux, no transmission condition, no explicit local balance/conservation identity, and no flux-continuity lemma. Full-text search found no occurrence of "conservative/flux" statements for this method beyond the generic PDE motivation ("diffusion"). If a flux is wanted from this paper, it must be defined externally.

### 1.6 (6) Boundary and load treatment

Model problem (p. 31, Eq. (1)): find `u in U_0 := H^1_0(Omega)` with `(kappa grad u, grad v)_Omega = (f,v)_Omega`. `kappa` is bounded, tensor-valued, symmetric, with lowest eigenvalue uniformly bounded below away from zero; the paper assumes a partition `P_Omega` so that `kappa` is piecewise Lipschitz and, for simplicity, piecewise polynomial (p. 32). Boundary condition: homogeneous Dirichlet enforced strongly through `U^k_{h,0}` (`v_F = 0` on all boundary faces `F^b_h`, p. 33). Load: only volumetric source term `l_h(v_h) = sum_T (f,v_T)_T` with `f in L^2(Omega)`; no face/Neumann load. No Neumann, mixed, or nonhomogeneous Dirichlet treatment is given; no pure-Neumann compatibility/kernel discussion.

### 1.7 (7) Polynomial exactness and convergence theorem assumptions

Mesh assumptions (p. 32): admissible mesh sequences in the sense of [4, Sect. 1.4] — each `T_h` has a matching simplicial submesh with locally equivalent mesh size and shape-regular simplices; `card(F_T)` uniformly bounded; discrete/multiplicative trace inequalities and optimal L2-projector approximation properties on cells; mesh compatible with the `kappa` partition. Degree `k >= 0` fixed. `kappa` assumptions as in §1.6; `L^kappa_T lesssim kappa^sharp_T` (p. 32) and `rho_T` tracked in bounds. Stability: Lemma 3.1, Eq. (9), p. 33. Approximation: Lemma 2.1, Eq. (3), p. 32 (requires `v in H^{k+2}(T)`). Energy error Theorem 4.1, Eq. (12), p. 34: with `u` solving (1), `u_h` solving (7), `u|_T in H^{k+2}(T)`, and `hat u_h := ((pi^k_T u)_T, (pi^k_F u)_F) in U^k_{h,0}`, consistency error `E_h(v_h) := a_h(hat u_h,v_h) - l_h(v_h)`:
`||hat u_h - u_h||_{kappa,h} lesssim sup_{v_h in U^k_{h,0}, ||v_h||_{kappa,h}=1} E_h(v_h) lesssim (sum_T kappa^sharp_T rho_T^{1+2 alpha} h_T^{2(k+1)} ||u||^2_{H^{k+2}(T)})^{1/2}`.
L2 error Theorem 4.2, p. 34: assume elliptic regularity `||z||_{H^2(Omega)} lesssim ||g||_Omega` for `z in U_0` solving (1) with data `g`, and `f in H^{k+delta}(Omega)` with `delta = 0` for `k >= 1`, `delta = 1` for `k = 0`; then
`||u - p^k_h u_h||_Omega lesssim |(kappa^sharp)^{1/2} rho^{1/2+alpha} h|_{l^infty} (sum_T kappa^sharp_T rho_T^{1+2 alpha} h_T^{2(k+1)}||u||^2_{H^{k+2}(T)})^{1/2} + h^{k+2}||f||_{H^{k+delta}(Omega)}`.
No explicit degree-`k+1` polynomial reproduction theorem is stated; the analysis goes through the elliptic projection comparison in Lemma 2.1. No L2 proof details are in this short note.

### 1.8 (8) Contract relation

Summary: HHO 2015 gives independent cell and face polynomial DOFs of degree `k` and a symmetric, parameter-free local/global bilinear form, but it does **not** identify a numerical face flux or state conservation, and it carries only homogeneous Dirichlet data. It therefore supplies only a partial baseline for the project's `face flux = dE/dy` contract. Detailed mapping and gaps are in §5.

## 2. Cockburn–Di Pietro–Ern 2016 (ESAIM M2AN 50, 635–650) — HHO/HOM variants, numerical-trace and flux

### 2.1 (1) Citation/version

See §0. PDF p. 1 / p. 635. Journal page offset: PDF page `n` = printed page `634+n`.

### 2.2 (2) Actual independent cell and face unknowns (DOF table)

The paper generalizes the local space with two integers `k >= 0` and `l in {k-1, k, k+1}`; for `k = 0` only `l in {k, k+1}` is considered for simplicity, and Remark 2.1 (p. 638) handles `k=0, l=k-1` (element unknowns unnecessary; modified closure). `l = k` is the original HHO choice [16]; `l = k-1` is essentially HOM [30]; `l = k+1` is a new variant (p. 637). Local space (Eq. (2.1), PDF p. 3 / p. 637):
`U^{k,l}_T := U^l_T x U^k_{dT}`, `U^l_T := P^l_d(T)`, `U^k_{dT} := x_{F in F_T} P^k_{d-1}(F)`.

| Locale | Space | Degree | Dimension (general d) | 2D count |
|---|---|---|---|---|
| cell `T` | `P^l_d(T)` | `l` | `binom(l+d, d)` | `(l+1)(l+2)/2` |
| each face `F` | `P^k_{d-1}(F)` | `k` | `binom(k+d-1, d-1)` | `k+1` |

Global spaces (p. 639): `U^{k,l}_h := U^l_{T_h} x U^k_{F_h}`, with `U^k_{F_h} := x_{F in F_h} P^k_{d-1}(F)` and `U^k_{F_h,0} := {v_{F_h} in U^k_{F_h} | v_F = 0 for all F in F^b_h}`; `U^{k,l}_{h,0} := U^l_{T_h} x U^k_{F_h,0}`. Face unknowns are single-valued across interfaces. DOF counts per element are the cell block plus `card(F_T)` face blocks. Static condensation leaves the face-based problem (2.23), p. 642; the paper does not print a condensed-size formula. Reduction map `I^{k,l}_T v := (pi^l_T v, pi^k_{dT} v)` (Eq. (2.6), p. 638).

### 2.3 (3) Local reconstruction operator

`p^{k+1}_T : U^{k,l}_T -> P^{k+1}_d(T)` solves the local Neumann problem (Eq. (2.2), PDF p. 3 / p. 637):
`(kappa grad p^{k+1}_T v_T, grad w)_T = (kappa grad v_T, grad w)_T + (v_{dT} - v_T, kappa grad w · n_T)_{dT}` for all `w in P^{k+1}_d(T)`, with closure `(p^{k+1}_T v_T,1)_T = (v_T,1)_T`. It is stated as a Neumann problem; uniqueness is fixed by the closure. High-order lifting `P^{k+1,l}_T : U^{k,l}_T -> P^{k+1}_d(T)` is Eq. (2.5), p. 638: `P^{k+1,l}_T v_T := v_T + (p^{k+1}_T v_T - pi^l_T p^{k+1}_T v_T)`. Two key properties are asserted (pp. 638–639): stability (2.7) with local energy seminorm `||v_T||^2_{a,T} := a_T(v_T,v_T)` and boundary-jump `j_T` (2.8), and approximation (2.9) for `v in H^{k+2}(T)`: `(||grad(v - p^{k+1}_T I^{k,l}_T v)||^2_T + s_T(I^{k,l}_T v, I^{k,l}_T v))^{1/2} lesssim h_T^{k+1}||v||_{H^{k+2}(T)}`. The paper notes `j_T` only has order `k` and therefore is not used in the method (p. 638). Section 2.4 (pp. 639–640) gives the HOM bridge for `kappa = Id`, using the virtual space `V^{k,l}_T` (2.13), map `Phi_T`, projection `Pi^{k+1}_T` (2.14), and `delta^{k,l}_T` (2.15); `I^{k,l}_T` is an isomorphism from `U^{k,l}_T` to `V^{k,l}_T` and `a_T^{tilde}(psi,phi) = a_T(I^{k,l}_T psi, I^{k,l}_T phi)` (p. 640). No separate "unisolvence theorem" for the local polynomial space is stated in this paper; well-posedness of (2.2) and the equivalence with the virtual space serve that role.

### 2.4 (4) Discrete bilinear/energy form and stabilization

Local form (Eq. (2.3), PDF p. 3 / p. 637):
`a_T(w_T,v_T) := (kappa grad p^{k+1}_T w_T, grad p^{k+1}_T v_T)_T + s_T(w_T,v_T)`.
Stabilization (Eq. (2.4), p. 637; `tau_{dT}` on p. 638):
`s_T(w_T,v_T) := (tau_{dT} pi^k_{dT}(P^{k+1,l}_T w_T - w_{dT}), pi^k_{dT}(P^{k+1,l}_T v_T - v_{dT}))_{dT}`,
where `pi^k_{dT}` is the L2 projector onto `U^k_{dT}` and `tau_{dT}|_F := kappa_TF / h_F` for all `F in F_T`, with `kappa_TF := n_F · kappa|_T · n_F` (printed as `n_F`; their face normal elsewhere is `n_TF`). For `l = k+1` (Remark 2.2, p. 638) `P^{k+1,k+1}_T v_T = v_T` and the stabilization simplifies to (2.10):
`s_T(w_T,v_T) = (tau_{dT} pi^k_{dT}(w_T - w_{dT}), pi^k_{dT}(v_T - v_{dT}))_{dT}`.
Global method (Eqs. (2.11)–(2.12), p. 639):
`a_h(w_h,v_h) := sum_T a_T(w_T,v_T) = sum_T (f,v_T)_T` for all `v_h in U^{k,l}_{h,0}`.
Scaling: stabilization coefficient is `kappa_TF/h_F` (a face normal diffusion coefficient divided by face diameter); no free tuning parameter is present. Stability (2.7), p. 638: `eta ||v_T||^2_{a,T} <= ||kappa^{1/2} grad v_T||^2_{L^2(T)^d} + j_T(v_T,v_T) <= eta^{-1}||v_T||^2_{a,T}`, with `eta > 0` independent of `T` and `h` but depending on `kappa` (dependence specified in [17, Lem. 3.1], not one of the three inputs). The global norm `||v_h||^2_{a,h} := sum_T ||v_T||^2_{a,T}` is a norm on `U^{k,l}_{h,0}` because of strong boundary conditions (p. 639). No free tuning parameter is introduced in (2.3)–(2.4); the parameter choices are `l in {k-1,k,k+1}` and the fixed coefficient `kappa_TF/h_F`. The paper's Section 4 (Table 1, p. 645) records `tau_{dT}|_F = kappa_TF/h_F` for all HHO variants and the LDG-H/HDG comparison methods.

### 2.5 (5) Numerical flux and conservation statement

Section 3, "Numerical-trace formulation of HHO method", starts on PDF p. 8 / printed p. 642. For the solution `u_h`, the global equation is rewritten as a transmission condition; the numerical trace of the flux is identified on PDF p. 9 / p. 643 (repeated in Proposition 3.1, pp. 643–644):
`hat q_T · n_T := -kappa grad p^{k+1}_T u_T · n_T + r^{k*}_{dT}(tau_{dT} r^k_{dT}(u_T - u_{dT}))`,
where `r^k_{dT}(lambda) := pi^k_{dT}(lambda - p^{k+1}_T(0,lambda) + pi^l_T p^{k+1}_T(0,lambda))` (p. 643) and `r^{k*}_{dT}` is the adjoint defined by `(r^{k*}_{dT}(lambda), mu)_{dT} = (lambda, r^k_{dT}(mu))_{dT}` for all `lambda, mu in U^k_{dT}` (Eq. (3.5), p. 643). The global problem becomes (p. 643):
`sum_T (hat q_T · n_T, v_{F_h})_{dT} = 0` for all `v_{F_h} in U^k_{F_h,0}`,
which the paper interprets as enforcing single-valuedness of the normal component of the numerical trace (p. 643). Proposition 3.1 (pp. 643–644) states the equivalent local problems for all `T`:
`(kappa grad p^{k+1}_T u_T, grad w)_T + (u_T, div(kappa grad w))_T = (u_{dT}, kappa grad w · n_T)_{dT}` for all `w in P^{k+1}_d(T)`,
`(kappa grad p^{k+1}_T u_T, grad v_T)_T + (hat q_T · n_T, v_T)_{dT} = (f,v_T)_T` for all `v_T in P^l_d(T)`,
together with the transmission condition `sum_T (hat q_T · n_T, v_{F_h})_{dT} = 0` for all `v_{F_h} in U^k_{F_h,0}`.
The second local equation is called a local conservation condition (p. 643: "which, since the numerical trace of the flux is single-valued, expresses a local conservation condition"). Conservation is derived for the discrete **solution** `u_h`: the transmission condition is the global equation (2.16b), and the local balance is the cell equation (2.16a). The flux expression itself is a formula in local DOFs, but the equality/opposite-sign cancellation across a face is enforced by the solution equations; it is not claimed as an algebraic identity for arbitrary non-solution DOFs. On boundary faces, Proposition 3.1's transmission condition tests only `U^k_{F_h,0}`, so boundary face values `v_F = 0` are not included; the one-sided boundary flux is the same expression restricted to a boundary face, with no prescribed Neumann data. No local balance/conservation statement exists for arbitrary DOFs, and no conservation error estimate is given.

### 2.6 (6) Boundary and load treatment

Model problem (p. 1 / p. 635, Eq. (1.1)): find `u in H^1_0(Omega)` with `int_Omega kappa grad u · grad v = int_Omega f v`. `kappa` is bounded, symmetric, uniformly positive-definite matrix-valued, piecewise Lipschitz on a partition `P_Omega`, and the mesh is assumed compatible with that partition (p. 637). Boundary condition: homogeneous Dirichlet, strongly enforced via `U^k_{F_h,0}` (`v_F = 0` for all boundary faces, p. 639). Load: only `sum_T (f,v_T)_T` (Eq. (2.12), p. 639); the test `v_T` ranges over cell polynomials, so face test functions carry no data. No Neumann, mixed, or nonhomogeneous Dirichlet treatment; no pure-Neumann compatibility/kernel discussion. Boundary faces are excluded from the transmission test (`U^k_{F_h,0}`).

### 2.7 (7) Polynomial exactness and convergence theorem assumptions

Mesh assumptions (p. 637): `h`-refined mesh sequences `(T_h)` with a matching simplicial submesh; there is `rho > 0` with `rho h_S <= r_S` for all simplices `S` and `rho h_T <= h_S` for all `S subset T`; this yields local trace/inverse inequalities and optimal approximation; the simplicial submesh is theoretical only; mesh compatible with `kappa` (p. 637). `kappa` piecewise Lipschitz, symmetric, uniformly positive-definite (p. 635). Convergence Theorem 2.3 (p. 639; recalled from [18] for `l=k`, with "minor variations" for `l=k +/- 1`, and the dependence of `C` on `kappa` suppressed): for `u in H^1_0(Omega)`, `u_h` the unique solution of (2.12), and `u in H^{k+2}(Omega)`, there is `C > 0` depending on `rho, k, d, kappa` (not `h`) such that
`max( ||p^{k+1}_h u_h - u||, ||u_h - pi^l_h u||, ||u_h - I^{k,l}_h u||_{a,h} ) <= C h^{k+1}||u||_{H^{k+2}(Omega)}`.
If elliptic regularity holds and additionally `f in H^1(Omega)` for `k=0`, the improved L2 estimate is
`max( ||p^{k+1}_h u_h - u||, ||u_h - pi^l_h u|| ) <= C h^{k+2}(||u||_{H^{k+2}(Omega)} + ||f||_{H^{k+delta}(Omega)})`, `delta = 1` if `k=0`, `delta = 0` if `k >= 1` (p. 639).
Table 1 (p. 645) lists, for all HHO variants, flux order `k+1` and potential order `k+2` in L2. Stability (2.7) and approximation (2.9) are stated on p. 638; the paper does not prove them in full here. Polynomial reproduction is not stated as an explicit identity in §2; the approximation (2.9) and the HOM bridge §2.4 are the stated properties.

### 2.8 (8) Contract relation

Summary: the 2016 bridge supplies the missing flux for HHO: a one-sided numerical trace `hat q_T · n_T` and a transmission condition enforcing its single-valuedness, with the local cell balance following from the discrete equations. However, the face DOFs are single-valued polynomial traces, not oriented face-difference variables; the face equation is a flux-continuity equation, not a statement that a single-valued flux equals `dE/dy`; and only homogeneous Dirichlet data are treated. Detailed mapping and gaps are in §5.

## 3. Di Pietro–Tittarelli 2017 (arXiv:1703.05136v2) — introduction to HHO

### 3.1 (1) Citation/version

See §0. PDF page numbers equal printed page numbers 1–50. The model problem in §3 is Poisson (`kappa = Id`); variable diffusion and weak boundary conditions appear later in §5.

### 3.2 (2) Actual independent cell and face unknowns (DOF table)

Local space (Eq. (13), p. 11):
`U^k_T := P^k(T) x ( x_{F in F_T} P^k(F) )`.
Both cell and face degrees are `k`; `k >= 0` is fixed. The paper notes that "naming `U^k_T` space of DOFs involves a shortcut: the actual DOFs can be chosen in several equivalent ways (polynomial moments, point values, etc.)" (p. 11). Reduction map `I^k_T v := (pi^{0,k}_T v, (pi^{0,k}_F v|_F)_{F in F_T})` (Eq. (15), p. 12).

| Locale | Space | Degree | Dimension (general d) | 2D count |
|---|---|---|---|---|
| cell `T` | `P^k(T)` | `k` | `binom(k+d, d)` | `(k+1)(k+2)/2` |
| each face `F` | `P^k(F)` | `k` | `binom(k+d-1, d-1)` | `k+1` |

Global space (p. 15): `U^k_h := (x_T P^k(T)) x (x_F P^k(F))` with single-valued interface unknowns; `U^k_{h,0} := {v_h in U^k_h | v_F = 0 for all F in F^b_h}` (p. 15). Static condensation (p. 18, Eqs. (38)–(39)): block solve for cell DOFs `U^T_h = A_{T_hT_h}^{-1}(B_{T_h} - A_{T_hF_h}U^{F_h})` and global skeletal problem `(A_{F_hF_h} - A^T_{T_hF_h} A_{T_hT_h}^{-1} A_{T_hF_h})U^{F_h} = A^T_{T_hF_h} A_{T_hT_h}^{-1} B_{T_h}`. The skeletal size is given explicitly (Eq. (39c), p. 19): `N_dof = card(F^i_h) x binom(k+d-1, k)`; in 2D this is `card(F^i_h)(k+1)`. (Dirichlet boundary face DOFs are fixed to zero.)

### 3.3 (3) Local reconstruction operator

Potential reconstruction `p^{k+1}_T : U^k_T -> P^{k+1}(T)` (Eq. (16), p. 12):
`(grad p^{k+1}_T v_T, grad w)_T = -(v_T, Delta w)_T + sum_{F in F_T} (v_F, grad w · n_TF)_F` for all `w in P^{k+1}(T)`,
with closure `(p^{k+1}_T v_T - v_T, 1)_T = 0`. This defines `p^{k+1}_T v_T` uniquely up to the constant fixed by the closure (p. 12; Riesz in `grad P^{k+1}(T)`); it is the `kappa = Id` version of the local Neumann problem. Key property (Eq. (17), p. 12): `(p^{k+1}_T o I^k_T)v = pi^{1,k+1}_T v`, the elliptic projector of §2.4.2 (defined by (6a)–(6b), p. 9). Consequently `p^{k+1}_T o I^k_T` has optimal approximation properties in `P^{k+1}(T)` (p. 12; (7a)–(7b), p. 9). For polynomials the paper notes `pi^{1,k+1}_T` leaves `P^{k+1}(T)` unchanged when verifying `delta` (p. 13), so the reconstruction reproduces degree `k+1` polynomials from their degree-`k` cell/face reductions. The local `H^1`-like seminorm is Eq. (14), p. 12: `||v_T||^2_{1,T} := ||grad v_T||^2_T + sum_F h_F^{-1}||v_F - v_T||^2_F`.

### 3.4 (4) Discrete bilinear/energy form and stabilization

Local form (Eq. (18), p. 12): `a_T(u_T,v_T) := (grad p^{k+1}_T u_T, grad p^{k+1}_T v_T)_T + s_T(u_T,v_T)`, where `s_T` satisfies Assumption 1 (S1)–(S3), pp. 12–13:
(S1) symmetric and positive semidefinite;
(S2) there is `eta > 0` independent of `h` and `T` (depending on `d, rho, k`) with `eta^{-1}||v_T||^2_{1,T} <= a_T(v_T,v_T) <= eta ||v_T||^2_{1,T}` for all `v_T in U^k_T` (Eq. (19), p. 13);
(S3) polynomial consistency: for all `w in P^{k+1}(T)` and all `v_T in U^k_T`, `s_T(I^k_T w, v_T) = 0` (Eq. (20), p. 13).
Residual operators (Eq. (21), p. 13): `delta^k_T v_T := pi^{0,k}_T(p^{k+1}_T v_T - v_T)` and `delta^k_{TF} v_T := pi^{0,k}_F(p^{k+1}_T v_T - v_F)` for all `F in F_T`. Two concrete stabilizations are given (p. 13):
Eq. (22): `s_T(u_T,v_T) := h_T^{-2}(delta^k_T u_T, delta^k_T v_T)_T + sum_{F in F_T} h_F^{-1}(delta^k_{TF} u_T, delta^k_{TF} v_T)_F`;
Eq. (23) (original HHO stabilization of [31]): `s_T(u_T,v_T) := sum_{F in F_T} h_F^{-1}(delta^k_{TF} u_T - delta^k_T u_T, delta^k_{TF} v_T - delta^k_T v_T)_F`.
Both satisfy (S1)–(S3) (p. 13); the paper says they are "essentially equivalent in terms of implementation" and gives other examples (p. 13). Scaling: `h_T^{-2}` on cell residuals, `h_F^{-1}` on face residuals (Eq. (22)) or only `h_F^{-1}` face jumps (Eq. (23)); the coefficient is fixed by geometry, with no numerical tuning parameter in these examples. (Proposition 1, Eq. (24), p. 14: `s_T(I^k_T v, I^k_T v)^{1/2} <= C h_T^{k+1}||v||_{H^{k+2}(T)}` for any `s_T` satisfying (S1)–(S3).) Global bilinear form and load (Eq. (31), p. 16, and (37), p. 18):
`a_h(u_h,v_h) := sum_T a_T(u_T,v_T)`, `s_h := sum_T s_T`, and the discrete problem is
`a_h(u_h,v_h) = (f,v_h)` for all `v_h in U^k_{h,0}` (Eq. (37), p. 18),
where `v_h in P^k(T_h)` is the broken polynomial with `v_h|_T = v_T` (p. 15). Lemma 1 (p. 16): stability (32) `eta^{-1}||v_h||^2_{1,h} <= a_h(v_h,v_h) =: ||v_h||^2_{a,h} <= eta ||v_h||^2_{1,h}` and consistency (33) `sup_{v_h in U^k_{h,0}, ||v_h||_{1,h}=1} E_h(w;v_h) <= C h^{k+1}||w||_{H^{k+2}(Omega)}` for `w in H^1_0(Omega) cap H^{k+2}(Omega)`, where `E_h(w;v_h) := -(Delta w, v_h) - a_h(I^k_h w,v_h)` (34). Global norm `||v_h||^2_{1,h} := sum_T ||v_T||^2_{1,T}` (29), p. 15.

**Weak-boundary variant (advection–diffusion–reaction, §5.1, p. 42):** the diffusive form is modified to (Eq. (99), p. 42)
`a_{kappa,h}(u_h,v_h) := sum_T kappa_T a_T(u_T,v_T) + sum_{F in F^b_h} [ -(kappa_{T_F} grad p^{k+1}_{T_F} u_T, v_F)_F + (u_F, kappa_{T_F} grad p^{k+1}_{T_F} v_T)_F + (zeta kappa_{T_F}/h_F)(u_F,v_F)_F ]`,
with `zeta > 0` a "user-dependent boundary penalty parameter" (p. 42) and coercivity (Eq. (100), p. 42) for `zeta >= 1`. This is the only free/user-dependent numerical parameter found in the three papers. The problem in §5 still has homogeneous `u = 0` on `dOmega` (p. 40–41); no Neumann or mixed boundary condition is treated. `kappa` in §5 is piecewise constant and uniformly elliptic on a compatible mesh (Assumption 2, p. 42); the variable-diffusion/tensor case is referred to [32] (p. 10), not these three inputs.

### 3.5 (5) Numerical flux and conservation statement

Section 3.2.5 ("Local conservation and flux continuity", pp. 19–21). For `v_T in U^k_T`, the boundary difference is `Delta^k_{dT} v_T = (Delta^k_{TF} v_T)_{F in F_T} := (v_F - v_T|_F)_F` (Eq. (42), p. 19). For any stabilization depending only on the residuals (21), Proposition 3 (Eq. (44), p. 20) gives `s_T(u_T,v_T) = s_T((0,Delta^k_{dT}u_T),(0,Delta^k_{dT}v_T))`. The boundary residual operator `R^k_{dT} : U^k_T -> U^k_{dT}` is defined by (Eq. (45), p. 20): `-sum_{F in F_T}(R^k_{TF}v_T, alpha_{TF})_F = s_T((0,Delta^k_{dT}v_T),(0,alpha_{dT}))` for all `alpha_{dT} = (alpha_{TF})_F in U^k_{dT}`. Lemma 3 (pp. 20–21) states: let `u_h in U^k_{h,0}` be the unique solution of (37); for all `T in Th` and `F in F_T`, define the numerical trace of the flux
`S_{TF}(u_T) := -grad p^{k+1}_T u_T · n_TF + R^k_{TF} u_T` (p. 21).
Then for all `T in Th` and all `v_T in P^k(T)` the discrete local balance is
`(grad p^{k+1}_T u_T, grad v_T)_T + sum_{F in F_T}(S_{TF}(u_T), v_T)_F = (f,v_T)_T` (Eq. (46a), p. 21),
and for every interior face `F in F^i_h` shared by distinct `T_1,T_2`, flux continuity is
`S_{T_1F}(u_{T_1}) + S_{T_2F}(u_{T_2}) = 0` (Eq. (46b), p. 21).
The proof (p. 21) uses (37) and tests with `v_h` supported on a single cell (gives (46a)) or a single interior face with `v_T = 0` (gives (46b)). Thus these are equations satisfied by the discrete solution `u_h` (the paper says "denote by `u_h` ... the unique solution of problem (37)"), not an algebraic identity asserted for arbitrary non-solution DOFs. The flux formula `S_{TF}(u_T)` is however a well-defined local expression for any `u_T in U^k_T`. Remark 4 (p. 21): the discrete problem consists of local balances (46a) (cell block) and the global transmission condition enforcing continuity (46b) (skeletal block). Boundary faces: (46a) sums over all `F in F_T` including boundary faces, so `S_{TF}` is a one-sided boundary flux; (46b) is only stated for interfaces `F in F^i_h`; no boundary flux condition/Neumann data is given.

### 3.6 (6) Boundary and load treatment

Model problem §3 (Eq. (8), p. 10): `-Delta u = f` in `Omega`, `u = 0` on `dOmega`, `f in L^2(Omega)`. The paper explicitly restricts this discussion to homogeneous Dirichlet "for the sake of simplicity" and says more general boundary conditions, including variable diffusion, can be found in [32] (p. 10; [32] is the 2016 Springer review chapter, not one of the three input PDFs). The homogeneous condition is enforced strongly via `U^k_{h,0}` (`v_F = 0` on all boundary faces, p. 15). The load tests only cell DOFs: `(f,v_h)` with `v_h` the broken polynomial of cell DOFs (Eq. (37), p. 18; p. 15). No Neumann, mixed, nonhomogeneous Dirichlet, compatibility, or pure-Neumann kernel discussion is present. Section 5.1's weak enforcement is still for `u=0` on `dOmega` (p. 41), with the user-dependent `zeta` described in §3.4; no conservation theorem is stated in §5.1.

### 3.7 (7) Polynomial exactness and convergence theorem assumptions

Mesh assumptions: §2.1 Definition 1 (polytopal mesh, pp. 5–6) and §2.2 Definition 2–3 (regular mesh sequences, p. 7): there is `rho in (0,1)` and for each `h` a matching simplicial submesh such that `rho h_tau <= r_tau` for simplices and `rho h_T <= h_tau` for `tau subset T`; `card(F_T)` uniformly bounded (1), and `rho^2 h_T <= h_F <= h_T` (2) (p. 7). Nonconforming junctions are treated as multiple coplanar faces (Remark 1, p. 6). `kappa = Id` in §3. Stabilization assumptions (S1)–(S3), pp. 12–13. Energy error Theorem 1 (Eq. (49), p. 22): for `k >= 0`, `u in H^1_0(Omega) cap H^{k+2}(Omega)`, `u_h in U^k_{h,0}` the unique solution of (37) with `s_T` satisfying (S1)–(S3):
`||grad_h(p^{k+1}_h u_h - u)|| + |u_h|_{s,h} <= C h^{k+1}||u||_{H^{k+2}(Omega)}`,
where `(p^{k+1}_h v_h)|_T := p^{k+1}_T v_T` (48), and `C` is independent of `h` (depending on `d, rho, k`). L2 error Theorem 2 (Eq. (56), p. 24): assume elliptic regularity (`||z||_{H^2} <= C||g||` for the Poisson problem, p. 24) and `f in H^1(Omega)` if `k=0`, `f in H^k(Omega)` if `k >= 1`; then
`||p^{k+1}_h u_h - u|| <= C h^2||f||_{H^1(Omega)}` if `k=0`, and `<= C h^{k+2}(||u||_{H^{k+2}(Omega)} + ||f||_{H^k(Omega)})` if `k>=1`
(constant independent of `h`, depending on `Omega,d,rho,k`). The proof of Theorem 2 is omitted in this chapter ("can be obtained using the arguments of [31, Theorem 10] and [1, Corollary 4.6]", p. 24). Jump convergence Lemma 4 (Eq. (55), p. 23): assuming `s_T` is (22), `|p^{k+1}_h u_h|_{J,h} <= C h^{k+1}||u||_{H^{k+2}(Omega)}`, with jump seminorm (53), p. 23. Consistency of stabilization Proposition 1 (24), p. 14; well-posedness Lemma 2 (p. 18), using Poincaré (30) p. 16 and coercivity (32) p. 16. Additional §4 (p-Laplacian) and §5 (advection–diffusion–reaction) are outside the linear diffusion scope of this extraction; §5.1's weak boundary form is recorded above.

### 3.8 (8) Contract relation

Summary: the 2017 chapter gives the cleanest statement of the primal HHO energy form, its stabilization assumptions, the local reconstruction, and the conservation/flux-continuity lemma. It also makes explicit that the conservation identities hold for the solution of the discrete equations, that the face unknowns are single-valued polynomial values/moments rather than oriented differences, and that only homogeneous Dirichlet data are covered in §3. Detailed mapping and gaps are in §5.

## 4. Cross-paper comparison table

| Item | Di Pietro–Ern 2015 (CRAS) | Cockburn–Di Pietro–Ern 2016 (M2AN) | Di Pietro–Tittarelli 2017 (arXiv) |
|---|---|---|---|
| Cell / face spaces | `P^k(T)` / `P^k(F)` (p. 32) | `P^l(T)` / `P^k(F)`, `l in {k-1,k,k+1}` (p. 637) | `P^k(T)` / `P^k(F)` (p. 11) |
| Local DOF counts (d-dim; 2D) | `binom(k+d,d)` + `card(F_T) binom(k+d-1,d-1)`; `(k+1)(k+2)/2` + faces `(k+1)` | `binom(l+d,d)` + `card(F_T) binom(k+d-1,d-1)`; `(l+1)(l+2)/2` + faces `(k+1)` | same as 2015; skeletal size `card(F^i_h) binom(k+d-1,k)` (39c, p. 19) |
| Reconstruction | `G^k_T` via (2); `p^k_T`; well-posed local Neumann problem (p. 32) | `p^{k+1}_T` via (2.2) Neumann + closure; `P^{k+1,l}_T` (2.5); (2.7)–(2.9) stated | `p^{k+1}_T` via (16); `p^{k+1}_T o I^k_T = pi^{1,k+1}_T` (17); optimal approximation |
| Bilinear/energy | (6)–(7): `a_T = (kappa G^k_T., G^k_T.) + s_T`; `s_T` has `kappa_F/h_F` on face residual (p. 33) | (2.3)–(2.4),(2.11)–(2.12): `a_T = (kappa grad p, grad p) + s_T`; `s_T` has `kappa_TF/h_F`; `l=k+1` simplifies to (2.10) | (18),(31),(37): `a_T = (grad p,grad p)+s_T`; `s_T` (22) or (23) with `h_T^{-2}, h_F^{-1}`; assumptions (S1)–(S3) |
| Free tuning parameter | none in (6)–(7) | none in (2.3)–(2.4) | none in §3 (22)/(23); **§5.1 `zeta>0` user-dependent** (p. 42) |
| Numerical flux | not found (no flux/conservation statement) | `hat q_T·n_T` (p. 643) via `r^k`, `r^{k*}` (3.5); transmission condition p. 643–644 | `S_TF := -grad p·n + R_TF` (p. 21), `R` via (45), p. 20 |
| Conservation | not found | local balance at `u_h` (Prop 3.1); single-valuedness via global equation; derived for solution | Lemma 3 (46a)–(46b); solution of (37); cell balance + transmission |
| Boundary / load | homogeneous Dirichlet strong (`U^k_{h,0}`, p. 33); load `sum (f,v_T)_T`; no Neumann/mixed/nonhomog. | homogeneous Dirichlet strong (`U^{k,l}_{h,0}`, p. 639); load `sum (f,v_T)_T`; no Neumann/mixed/nonhomog. | homogeneous Dirichlet strong (§3); load `(f,v_h)`; §5.1 weak homogeneous Dirichlet with `zeta>=1`; no Neumann/mixed/nonhomog. |
| Convergence | Lemma 3.1 (9); Thm 4.1 (12) energy `h^{k+1}`, Thm 4.2 `h^{k+2}` L2; `kappa` piecewise Lipschitz/polynomial, mesh compatible | Thm 2.3 (p. 639) `h^{k+1}` energy/potential; L2 `h^{k+2}` with elliptic regularity; `l=k`, minor variations `l=k±1`; `kappa` piecewise Lipschitz | Thm 1 (49) `h^{k+1}` energy; Thm 2 (56) `h^{k+2}` L2 with elliptic regularity; `kappa=Id`; regular mesh sequences |
| Exactness / reproduction | Lemma 2.1 (3) approximation; no explicit reproduction theorem stated | (2.9) approximation; HOM bridge §2.4; no explicit reproduction theorem stated | (17) elliptic-projector identity; `pi^{1,k+1}` leaves `P^{k+1}`; (S3) (20); reconstruction reproduces degree `k+1` |
| Contract `face flux = dE/dy` | partial primal energy only; no `y`/flux | flux identified but face DOF is trace value, not oriented difference; conservation at solution | same as 2016, with explicit Lemma 3; no `dE/dy` for face differences |

## 5. Mapping to HOFVM contract (`face flux = dE/dy`)

Contract (README §1): the preferred energy contract has solution DOFs `x`, oriented face-difference variables `y`, and asks for
`face_flux = dE/dy`, `residual = dE/dx`, `matrix = Hessian(E)`, with the flux in this identity equal to the single-valued flux used in the cell balances (README §1, lines 19–27).

### 5.1 What HHO actually supplies (with locators)

1. **Independent DOFs.** HHO has cell polynomial DOFs and single-valued face polynomial DOFs of degree `k` (2015 p. 32; 2017 p. 11) or `P^l(T) x P^k(F)` (2016 p. 637). These are genuine unknowns in the global assembled equations, not post-processing: 2016 static condensation (2.16)–(2.23), Proposition 2.4, pp. 641–642; 2017 (38)–(39), pp. 18–19. Cell DOFs are condensed only after being used in the local equations. `[P]`
2. **Symmetric discrete form / energy.** `a_h` is symmetric by (6)/(2.3)/(18) and assembled elementwise; the papers call its norm an energy norm (2015 Lemma 3.1, Theorem 4.1; 2016 p. 639; 2017 (18), Theorem 1). `[I]` Defining `E_h(u_h) := (1/2)a_h(u_h,u_h) - l_h(u_h)` (where `l_h` is the cell load in (7)/(2.12)/(37)) gives a quadratic functional whose Hessian is the assembled matrix `A_h`. The papers do not write `E_h` explicitly in these symbols.
3. **Cell residual.** The cell-DOF equation is `a_h(u_h,(v_T,0)) = (f,v_T)` for all `v_T in P^k(T)` (2017 (37), (46a); 2016 (2.16a), Prop 3.1). `[I]` This is the cell component of `dE_h/dx = 0` (with `x` the full DOF vector). Using 2016 Prop 3.1 or 2017 Lemma 3, this cell equation is exactly the local balance with the numerical flux `S_TF` / `hat q_T·n_T`; so "cell balance residual `= dE/dx`" is consistent with the paper's equations for HHO's own DOF vector `x`, but the papers do not state it in derivative notation.
4. **Face residual / conservation.** The face-DOF equation is `a_h(u_h,(0,v_F)) = 0` for all interior face test functions (2016 (2.16b); 2017 (37) restricted to face DOFs, see (38)–(39)). `[I]` This is the face component of `dE_h/dx = 0`; by 2016 §3 (pp. 642–644) and 2017 Lemma 3 (46b), it is precisely the transmission condition enforcing a single-valued numerical flux on interior faces. Thus the face equation is the **flux-continuity residual**, not the flux itself. The flux itself is the one-sided local expression `S_TF`/`hat q_T·n_T`; it becomes single-valued (opposite signs across the face) only when the face equation holds, i.e. at the discrete solution. `[P]` for the statements at the solution; `[I]` for the derivative interpretation.
5. **Explicit local identification in 2016.** From (3.4) and the definition of `hat q_T·n_T` (p. 643), `[I]` algebraic rearrangement gives `a_T(u_T,(0,v_{dT})) = -(hat q_T·n_T, v_{dT})_{dT}`. Summing over `T` and using `a_h(u_h,(0,v_{F_h})) = 0` gives the flux transmission condition. This shows each local face contribution is the derivative of the local energy w.r.t. local face test data, but it is a one-sided cell expression, not a derivative w.r.t. an oriented global face-difference variable.

### 5.2 Verdict on the two contract identities

| Contract assertion | HHO finding | Gap / caveat |
|---|---|---|
| `face_flux = dE/dy` for **oriented face-difference variables `y`** | Not present in any of the three papers. HHO's face variable is the shared single-valued polynomial trace `u_F` (or face moments/values), not an oriented face difference `D u_bar` (2017 (13), p. 11; 2015 p. 32; 2016 (2.1), p. 637). The only face-difference objects are the local residuals `Delta^k_{dT}v_T = v_F - v_T` restricted to `F` (2017 (42), p. 19; used in (23)/(45), and analogous difference residuals in 2015 (6) and 2016 (2.4)) — internal to stabilization, not independent global energy variables `y`. | The exact `dE/dy` identity is **not established** by these three papers; a candidate would have to define `y` and prove that its face flux is the `y`-derivative of the same energy. |
| `residual = dE/dx` | `[I]` With `x = (cell DOFs, face DOFs)` and `E_h = (1/2)a_h(u_h,u_h) - l_h(u_h)`, `dE_h/dx = 0` is the HHO system `a_h(u_h,v_h) = l_h(v_h)` (2017 (37); 2016 (2.12)). The cell component matches the local balance (2017 (46a); 2016 Prop 3.1); the face component matches the transmission condition (2017 (46b); 2016 p. 643). | The papers do not phrase it as `dE/dx`, and `x` includes face trace DOFs, not only cell moments. The identity is a standard consequence of a symmetric primal form, not a stated theorem here. |
| single-valued flux used in the cell balances | At the solution, yes: the one-sided traces are single-valued across interior faces and satisfy opposite signs sum to zero (2017 (46b); 2016 transmission condition). `[P]` Local cell balance uses the same flux (2017 (46a); 2016 Prop 3.1). | Off-solution, single-valuedness is **not** an algebraic identity: each cell has its own one-sided trace; opposite-sign cancellation is the face equation at the solution. Boundary faces have only one-sided traces; no Neumann data are imposed. |
| matrix = Hessian(E) | `[I]` `a_h` is symmetric, so the assembled matrix is the Hessian of `E_h`; static condensation gives the Schur complement (2016 (2.23), p. 642; 2017 (39b), p. 19). | The Hessian is with respect to HHO's `(cell,face)` polynomial DOF coordinates, not the contract's `(x,y)` energy coordinates. No statement that it equals the Hessian in oriented face-difference variables. |

### 5.3 Explicit gaps (summary)

1. **No oriented face-difference variables.** HHO face DOFs are single-valued traces of degree `k`; face differences appear only as local stabilization residuals. Hence the specific contract `face_flux = dE/dy` for oriented face-difference variables is not verified by these papers (`not found`).
2. **Conservation is a solution property, not an off-solution identity.** Lemma 3 of 2017 and Proposition 3.1 of 2016 derive local balance and flux continuity from the discrete equations for the solution. For arbitrary DOFs the one-sided fluxes need not be single-valued. This matters for a contract demanding a single-valued flux for all DOFs.
3. **No face-difference energy functional.** The papers state discrete bilinear forms and energy norms, not an explicit `E_h(x,y)` whose `y`-gradient is the physical face flux, nor a cell-moment-only `x`.
4. **Boundary/load incompleteness for the project gates.** All three papers treat only homogeneous Dirichlet strongly; no Neumann, mixed, nonhomogeneous Dirichlet/Neumann data, no pure-Neumann compatibility/kernel, no boundary flux data. 2017 §5.1 adds a weak homogeneous Dirichlet form with a user-dependent `zeta` (p. 42), not a Neumann/mixed treatment.
5. **Parameter freedom.** Bulk stabilization has no numerical tuning parameter (fixed `kappa_F/h_F` or `kappa_TF/h_F`, or `h_T^{-2}, h_F^{-1}`), but the stabilization form is not unique (2015 (6); 2016 (2.4)/(2.10); 2017 (22)/(23) and other examples on p. 13). The papers impose design conditions (S1)–(S3) rather than a unique canonical metric. Only the weak-boundary penalty `zeta` is explicitly user-dependent.
6. **Degree/DOF structure.** The papers use `P^k` cell and face traces (2015/2017) or `P^l(T) x P^k(F)` (2016), not cell mean plus centered moments plus oriented face differences. The project can choose equivalent moment coordinates for the cell space (2017 p. 11 notes moments are an equivalent DOF choice), but the face space is still trace-valued, not difference-valued.
7. **Exactness/convergence conditions.** `[P]` HHO gives optimal energy `h^{k+1}` and L2 `h^{k+2}` estimates under mesh regularity (matching simplicial submesh, `rho`), diffusion regularity (piecewise Lipschitz/polynomial `kappa`, mesh compatible; or `kappa=Id` in 2017 §3), and solution regularity `H^{k+2}`, with elliptic regularity for L2. These are not stated for an energy-gradient face-difference contract.

## 6. What to reuse for a P0 candidate spec

These are reusable ingredients for a preliminary P0 candidate spec / baseline, not a claim that HHO itself satisfies the project contract.

1. **DOF organization and counts.** Use the HHO cell+face polynomial arrangement as a reference construction: cell `P^k(T)` and single-valued face `P^k(F)` with counts `binom(k+d,d)` and `binom(k+d-1,d-1)` (2015 p. 32; 2017 (13), p. 11; 2016 (2.1), p. 637 for `P^l(T) x P^k(F)`). Optionally use the 2016 `l=k` variant for the original HHO. For a P0 spec, record `l`, `k`, `d`, the cell/face counts, and the equivalence of polynomial moments to nodal values (2017 p. 11).
2. **Reconstruction and closure.** Reuse `p^{k+1}_T` from 2017 (16) (or the variable-diffusion version 2015 (2), 2016 (2.2)) with its mean closure and the uniqueness argument; include the elliptic-projector identity (2017 (17)) as the reproduction check. For variable `kappa`, use 2015 (2) with `kappa` compatible with the mesh (2015 p. 32; 2016 p. 637).
3. **Parameter-free baseline bilinear form.** Reuse 2015 (6)–(7) for variable diffusion (`kappa_F/h_F` face residual) or 2017 (18), (22)/(23) for `kappa=Id` (`h_T^{-2}`, `h_F^{-1}` residuals), with the (S1)–(S3) design checks (2017 pp. 12–13). For the `P^l(T) x P^k(F)` family, reuse 2016 (2.3)–(2.10) with `tau = kappa_TF/h_F`. Do not add a numerical penalty; record that stabilization form choice itself is not unique.
4. **Flux identification and conservation test.** Reuse 2016 §3.1–3.2 (Eqs. (3.4)–(3.5), Proposition 3.1) or 2017 (45)–(46) to derive one-sided traces, the transmission equation, and the local balance. In a P0 spec, state explicitly that these identities hold at the solution of the discrete equations and check whether the chosen P0 energy can instead make the flux single-valued off-solution (not supplied by HHO).
5. **Static condensation.** Reuse 2016 (2.16)–(2.23) and Proposition 2.4 (pp. 641–642), or 2017 (38)–(39) (pp. 18–19), including the skeletal size `card(F^i_h) binom(k+d-1,k)` (39c). This is useful as an algebraic reference for eliminating cell moments and checking the Schur complement.
6. **Theorem assumptions to carry into any proof.** Match the project's proof obligations to the HHO hypotheses: regular mesh sequences with matching simplicial submesh (2017 Definition 3, p. 7; 2016 p. 637; 2015 p. 32), `card(F_T)` bounded (2017 (1), p. 7), compatible piecewise-Lipschitz/polynomial diffusion (2015 p. 32; 2016 p. 635, p. 637), `u in H^{k+2}`, elliptic regularity for L2 (2015 Theorem 4.2; 2016 Theorem 2.3; 2017 Theorem 2). Use `kappa=Id` only as a controlled model; the project's declared diffusion class must be checked separately.
7. **What must be added for the contract.** A definition of oriented face-difference variables `y` and a proof that the face flux is `dE/dy`; a decision about off-solution single-valuedness; Neumann/mixed/nonhomogeneous data with load pairing and compatibility/kernel; and a canonical stabilization/metric rule (the papers offer a family, e.g. 2017 p. 13 and 2016 Table 1). These are gaps, not properties to copy.

Concrete "safe" P0 reading: use HHO as a parameter-free high-order **baseline/comparator** (with the 2015/2016/2017 formulas above), not as an already-satisfying candidate for the project's energy-gradient face-difference contract. For a third-order-or-higher solution target, HHO with `k=1` gives L2 order `k+2=3` under the stated regularity assumptions (2017 Theorem 2, p. 24; 2016 Table 1, p. 645), while `k=2` gives L2 order 4; report polynomial degree and observed/theorem order separately as the project requires.

## 7. Open questions / not found in papers

**Searches performed:** full-text, case-insensitive searches over all pages of each PDF (PyMuPDF page text with page markers; `pdftotext -layout` cross-check) for `Neumann`, `mixed`, `Robin`, `inhomogeneous`, `nonhomogeneous`, `compatibility`, `kernel`, `nullspace/null space`, `conserv/const`, `flux`, `numerical trace`, `penalty`, `parameter`, `tuning`. The PDFs were readable; no page was unreadable.

- **Neumann boundary / mixed boundary / nonhomogeneous data.** Not found in any of the three papers. `Neumann` occurs only for the local reconstruction problems (2015 Eq. (2), p. 32; 2016 Eq. (2.2), p. 637; 2017 (16) is the equivalent local problem). All three treat homogeneous Dirichlet (`u=0` on `dOmega`), with 2017 p. 10 deferring more general boundary conditions to [32] (not one of the three inputs). 2017 §5.1 (p. 42) is weak enforcement of homogeneous Dirichlet with a user-dependent `zeta`. No pure-Neumann compatibility, constant kernel, or boundary load treatment was found.
- **Conservation in 2015.** Not found (no numerical flux, no transmission condition, no local balance statement in the 4-page note).
- **Off-solution single-valued flux.** The one-sided flux expressions are defined for arbitrary local DOFs, but single-valuedness/local balance are asserted only for the discrete solution via the discrete equations (2016 Prop 3.1, pp. 643–644; 2017 Lemma 3, pp. 20–21). No off-solution identity was found.
- **`face_flux = dE/dy` with oriented face-difference variables.** Not found, as detailed in §5.
- **Canonical stabilization/metric selection.** Not found. Multiple stabilizations are explicitly stated to satisfy (S1)–(S3) (2017 p. 13: (22), (23), "Yet another example"; 2016 variants `l=k-1,k,k+1`, (2.4), (2.10)); no unique rule selecting one from geometry/material data is given. The coefficients themselves (`kappa_F/h_F`, `kappa_TF/h_F`, `h_T^{-2}`, `h_F^{-1}`) are fixed once a stabilization is chosen.
- **Degree constraints and theorem gaps.** 2015: `alpha=1/2` (piecewise-constant `kappa`) or `alpha=1` (general), Remark 1 allows `alpha=0` under extra eigenvector/eigenvalue conditions (p. 33). 2016: `l in {k-1,k,k+1}`, `k=0` exceptions (Remark 2.1, p. 638); error estimates stated for `l=k` with "minor variations" for `l=k+/-1` (Theorem 2.3, p. 639); stability/approximation (2.7)/(2.9) not proved in the paper. 2017: Theorem 2 proof omitted (p. 24); Lemma 4 assumes stabilization (22) (p. 23); Theorem 1 covers any `s_T` satisfying (S1)–(S3). These are limitations of the sources, not extrapolations.
- **Source/version notes.** The 2017 input PDF is Di Pietro–Tittarelli, arXiv:1703.05136v2 (20 Apr 2017), despite the local filename `di-pietro-ern-2017`; the README attribution is correct. The 2015 note is only 4 pages, so several proof details are only sketched or referred to [7]. The 2016 paper refers to [17] for the `kappa`-dependence of `eta` in (2.7), which is not one of the three inputs.
- **Not extracted / out of scope here.** 2017's §4 p-Laplace and §5.2–5.4 advection–diffusion–reaction (other than §5.1 boundary form) and 2016's HDG comparison details are not part of the linear diffusion extraction; they were not used for the contract mapping.
