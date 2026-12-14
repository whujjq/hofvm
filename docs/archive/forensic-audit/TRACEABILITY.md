# Math-to-Code Traceability Matrix

Paper equations (§2–3) traced to `py/cim_fvm/` routines, with independent
verification result. "Independent" = verified by a from-scratch reference in
`scripts/audit/`, not by reusing the production routine.

| Paper eq. | File · function | What it does | Independent verification | Result |
|---|---|---|---|---|
| (2.1) model −∇·(Λ∇u)=f | `run_experiments.py::make_f` | `f = −tr(Λ·Hess(u))` | symbolic diff of each MMS (`common.py::check_analytic`) | PASS (u1/u2 Hessians correct) |
| (2.4) `N_k=(k+1)(k+2)/2` | `recovery.py::Recovery.__init__` `ndof` | moment count | `monomials_upto(k)` count | PASS |
| (2.5) recon p_K(ξ)=u_K+Σ(d_α/α!)(ξ^α−M_α) | `scheme.py::_mom_val/_mom_val_row` | mean-preserving Taylor | `common.py::recon_eval_grad` + T1 | PASS (repro 1e-14) |
| (2.6) mean preservation | `scheme.py` `mom_cent` (M_α via `poly_integral`) | `(1/|K|)∫p_K=u_K` | T1 exact reproduction incl. boundary cells | PASS |
| (2.7) LS recovery J_K | `recovery.py::_build` (`basis_avg`, `pinv`) | design matrix + LS | independent exact design + `lstsq` (T2) | PASS (B diff 1e-13) |
| (2.8) moments d_α=∂^α q(x_K) | `recovery.py::dof_map` (`fac·W/h^hp`) | scaled→physical conversion | T1 coefficient check | PASS (exact up to conditioning) |
| (2.9) flux F̂=−|σ|{{Λ∇p}}·n+|σ|η[p] | `scheme.py::_assemble` | face flux + 3-pt Gauss | independent assembly (T2) | PASS (A diff 1e-13) |
| (2.10) boundary one-sided flux | `scheme.py::_assemble` (cB<0 branch) + `rhs` (η g → RHS) | Dirichlet handling | T2 boundary rows + T1 boundary patches | PASS |
| (2.11) antisymmetry F̂_K+F̂_L=0 | `scheme.py::_assemble` (n flip) | sign structure | T2 + `face_fluxes` + conservation probe | PASS (1e-14) |
| (2.12) cell balance Σ F̂ = |K|f_K | `scheme.py::rhs` (∫_K f) | `A@u−b` residual, T3 | PASS (resid 1e-17) |
| Prop. conservation (telescoping) | structural | interior cancel | `(A·1)_interior` probe | PASS (1e-14) |
| (2.13) η_σ=η₀σ_max(Λ)/h_σ | `scheme.py::_h_sigma` + `smag` | penalty scale | — | PASS; note F-05/F-06 (h_σ=√area, global σ_max) |
| (3.1) energy norm ‖·‖_{1,h} | `diagnostics.py::h1_error_broken` (H¹ part only) | gradient seminorm | `common.py::h1_error` (Duffy-Gauss) | PASS (identical to 8 digits) |
| Theorem 1 (energy O(hᵏ)) | — | conditional | P2 H¹ EOC →2 reproduced | consistent |
| Theorem 2 (L² O(hᵏ)) | — | conditional | P2 L² EOC →2; **P3 →4 (superconvergent)** | F-02 (theory too pessimistic for odd k) |
| Prop. reproduction (PP_k-exact) | `redlights.py::A1` + T1 | exact on P_k | T1 P1–P4 | PASS |

## Key cross-checks not tied to a single equation

| Check | Result |
|---|---|
| Solver: sparse vs dense reference | 1e-15 (P2), 4e-14 (P3 tri) |
| Normalized residual ‖Au−b‖/(‖A‖‖u‖+‖b‖) | 1e-17 |
| Nonsymmetry |A−Aᵀ|/|A| | 0.12–0.16 (genuinely nonsymmetric) |
| λ_min(sym A) | <0 for P3 (indefinite ⇒ non-coercive, inf–sup framework correct) |
| Error-quadrature sensitivity ng=4/6/8/10 | identical to 8 digits |
| Superposition / permutation invariance | 0 / 2e-15 |
| Interior-flux cancellation | 1e-14 |
| MMS derivatives (gradient/Hessian/source/boundary) | analytic + finite-difference, PASS |
