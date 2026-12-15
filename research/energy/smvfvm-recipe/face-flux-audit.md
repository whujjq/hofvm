# SM-VFVM face-flux audit (2026-12-15)

**Question.** Does the SM-VFVM cell flux $F_{K,\sigma}=\partial E_K/\partial\delta_{K,\sigma}$
meet the project P1 gate (README §2): **one** numerical flux per shared interior face with
opposite outward signs in the two adjacent *cell* balances?

**Method.** Reproducible script:

```sh
~/miniconda3/envs/py312/bin/python research/energy/smvfvm-recipe/audit_face_flux.py
```

For each cell we assemble `F_{K,i}` from `smvfvm.energy.CellFlux` and compare the two cells
sharing an interior edge in canonical orientation: `s1*F1 + s2*F2`, where `s=+1` if the cell
traverses the canonical edge `a<b` and `-1` otherwise. We test random vertex values (arbitrary
DOFs) and the solved solution of `example2()` (constant rotated tensor). We also compare the
per-cell sum `sum_i F_{K,i}` with `int_K f`.

## Result (n=8)

| mesh | state | interior faces | max abs(s1 F1 + s2 F2) | flux scale | ratio | max cell-balance residual |
|---|---|---:|---:|---:|---:|---:|
| triangular | random | 176 | 1.463444e+01 | 8.015996e+00 | 1.826 | 1.134077e-01 |
| triangular | solved | 176 | 1.463400e+00 | 7.405501e-01 | 1.976 | 1.134077e-01 |
| sine | random | 112 | 3.819660e+01 | 2.013516e+01 | 1.897 | 1.460756e+01 |
| sine | solved | 112 | 3.041333e+00 | 1.664597e+00 | 1.827 | 3.965842e-01 |
| kershaw | random | 112 | 3.197338e+01 | 1.708798e+01 | 1.871 | 7.962115e+00 |
| kershaw | solved | 112 | 2.850467e+00 | 1.461123e+00 | 1.951 | 3.790652e-01 |

## Interpretation

1. **No single-valued face flux.** The two cell contributions on a shared edge do not cancel
   (mismatch is of the same order as the flux itself, ratio ≈ 1.8–2.0), for arbitrary vertex
   values and even at the discrete solution. Each cell has its own `F_{K,sigma}` because
   `E_K` depends on the whole cell's edge-difference vector through `g_K` and `varsigma_K`.
2. **What is actually true.** Within a cell, `delta_{K,i}=u_i-u_{i+1}` makes the two *edge
   endpoints* see the flux with opposite signs through `D_K^T F_K`; the vertex-centred weak
   equations telescope to a global balance. This is a vertex-balance/dual-cell energy-gradient
   structure, **not** a primal shared-face conservative flux.
3. **Cell balance is not satisfied either.** `sum_i F_{K,i}` differs from `int_K f` (table
   last column) because the scheme is formulated on vertex test functions, not cell balances.
4. **Documentation correction.** The phrases in `recipe.md` §3 ("每面一组数、两端反号自动成立")
   and `cheatsheet.md` row 16 refer to the two endpoints of one cell's edge difference, not to
   the two adjacent cells sharing a face. The route scorecard's P1=3 for SM-VFVM assumed the
   stronger property and is corrected to P1=1 (vertex-balance only) in
   `../route-assessment.md`.

**Consequence for the research program.** SM-VFVM remains a valid second-order reference for
the energy → gradient = derivative → symmetric Hessian mechanism, SPD/kernel structure, and
parameter-free construction. It cannot be cited as satisfying the project's P1 single-flux
gate, and an SM-VFVM vertex-energy extension would have to change the conservation structure
to meet P1.
