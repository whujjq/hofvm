# Next construction brief: vertex-patch Q3 energy (design, not yet verified)

Date: 2026-12-15

## Aim

Make a small, explicit high-order extension of the SM-VFVM vertex-energy pattern. Keep vertex values as the only solution unknowns. Define one quadratic energy, obtain its Hessian from that energy, and obtain one shared dual-face flux by differentiating with respect to the directed edge differences. This is a construction proposal; it is not yet a locked candidate, a proven stable method, or a novelty claim.

## First scope

- Periodic Cartesian square grids first; constant SPD tensor \(\Lambda\).
- Vertex unknowns \(u_v\); directed horizontal/vertical primal edges \(e=(v_-,v_+)\) carry differences \(z_e=u_{v_+}-u_{v_-}\). These edges index faces between neighboring vertex control volumes.
- For each primal cell \(K\), use the 4-by-4 nodal patch with offsets \(\{-1,0,1,2\}^2\). Its tensor-product cubic interpolant \(R_K u\in Q_3(K)\) is the unique polynomial matching those 16 nodal values.
- Set the cell energy to the exact polynomial integral
  \[
  E_K(u)=\tfrac12\int_K (\nabla R_Ku)^T\Lambda\nabla R_Ku\,dx,
  \qquad E_h(u)=\sum_K E_K(u).
  \]
  No stabilization or fitted coefficient is introduced.

## Face-variable form

Let \(D_K\) be the incidence matrix of the 4-by-4 patch grid graph. On compatible data \(z_K=D_Ku_K\), recover the patch nodal values modulo constants by the unique zero-mean least-squares inverse \(D_K^+z_K\). Since \(R_K\) annihilates constants, this gives the same energy as the nodal formula. Define the patch face energy matrix
\[
  W_K=(D_K^+)^T P_K^T G_K P_K D_K^+,
\]
where \(P_K\) maps nodal values to the Q3 coefficients and \(G_K\) is the exact integrated gradient Gram matrix. Then \(E_K=\tfrac12 z_K^TW_Kz_K\), \(\phi_K=W_Kz_K=\partial E_K/\partial z_K\). Scatter each local edge component to its globally shared dual face; the global edge flux is the sum of its incident patch contributions. The vertex residual is \(D^T\widehat F\) by the chain rule, and the assembled vertex matrix is the Hessian \(D^TWD\).

The pseudoinverse is a fixed algebraic reconstruction, not a tunable stabilization. It must be checked that the resulting shared-face flux has a useful local stencil and that changing the patch's internal edge basis leaves the assembled energy and flux invariant. If either fails, stop before a convergence campaign.

## Expected gates and proof obligations

| Gate | Exact target | Failure condition |
|---|---|---|
| P0 | Lock this full definition, periodic domain, load pairing, and hash before comparing implementations | Any omitted mapping, edge orientation, or load rule |
| P1 | For every state, \(\nabla_uE_h=D^T\widehat F\); each dual face has one globally assembled flux and opposite signs in its two vertex balances | A flux depends on the receiving vertex, or the chain-rule factorization fails |
| P2 | Exact local Q3 energy Gram is positive on patch nodal values modulo constants; overlapping patches imply global \(\ker A_h=\mathrm{span}\{1\}\). Prove a mesh-independent comparison with the Cartesian graph H1 energy | Any nonconstant zero mode or a comparison constant that shrinks with grid size |
| P3a | Exact energy for every \(p,q\in Q_3\) on each cell | Any rational basis-pair defect |
| P3b | Define the global test/load basis induced by \(R_K\), then verify cell/dual-cell balance and polynomial consistency | Load uses a different test space from the energy variation |
| P3c | Report physical normal-flux accuracy separately; do not infer it from energy exactness | Flux claims exceed the tested polynomial degree |
| P3d | Manufactured periodic solutions on nested grids, L2/energy/flux rates separately | Observed order below the preregistered estimate or unstable spectral ratios |
| P4 | Empty free-parameter inventory; all integration and reconstruction maps fixed by geometry and degree | Any chosen penalty, fitted scale, or mesh-dependent coercivity factor |

## Lean path after exact numerical patch

1. Define the finite patch graph, incidence, zero-mean subspace, and rational Q3 interpolation map.
2. Prove the local Gram symmetric and positive definite modulo constants using a finite exact rank/Gram certificate.
3. Prove \(D_K^+D_Ku=u-\bar u\mathbf1\) for compatible edge data and show the energy is independent of the additive gauge.
4. Prove the global chain rule \(\nabla_uE_h=D^T\widehat F\) and the Hessian identity without adding hypotheses equivalent to positivity or consistency.
5. Prove local-to-global kernel and a uniform comparison bound. Only after that attempt the manufactured-solution error estimate.

## Boundary/load policy

This first patch is periodic only and therefore cannot be presented as a complete Dirichlet solver. Before a Dirichlet spec is locked, define boundary vertex lifting, ghost patch data, and the load functional as the dual pairing with the same reconstructed test functions. The `r3t-1b-v2` result shows these are construction data, not post-processing details.

## Status

Design only. No probe, exact certificate, Lean theorem, or convergence result has yet been produced. Novelty remains unassessed against high-order finite volume element, mimetic, and spline-based methods.
