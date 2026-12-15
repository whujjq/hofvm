# hybrid-p1 — standard HHO strict off-solution P1 screen

**Evidence level:** E0 (exact rational algebra / minimal counterexample). **Scope:** one two-cell quadrilateral patch, degree `k=1`, constant `Lambda = I`. **Verdict:** standard HHO does **not** satisfy the project's strict off-solution P1 identity; its one-sided flux cancellation is a solution-level equation, not an identity in the DOFs. A minimal incidence-coupled face-difference energy does restore the identity algebraically, with remaining DOF/load/metric/boundary obligations.

## 0. Finding (short)

For the 2017 HHO method (Eqs. (16), (18), (22)/(23), (45)–(46)) the one-sided numerical traces `S_{TF}(u_T)` are well-defined local functions of `u_T`, but the opposite-sign cancellation `S_{T1,F}(u_{T1}) + S_{T2,F}(u_{T2}) = 0` (Eq. (46b)) follows only from the discrete face equation at the solution. On our minimal patch, the valid free-DOF vector `e[0]` (cell-1 constant coefficient = 1, all other DOFs 0) gives `S_{K1,F1} = (6,0)` and `S_{K2,F1} = (0,0)` in the canonical face basis, hence sum `(6,0) != 0`; the same witness works for both explicit stabilizations (22) and (23). The HHO energy has cell coefficients and **single-valued face-trace** coefficients as its only variables; there is no oriented face-difference variable, and at the exact discrete solution the face-trace gradient is `0` while the one-sided flux is nonzero — so `face_flux = dE/dy` fails for the natural face variable `y`. An incidence-coupled face-difference energy `E = 1/2 [D ubar; m]^T W [D ubar; m] - l^T x` makes the single-valued flux `F = dE/dy` and `r_mean = D^T F - l_ubar` an exact identity for arbitrary DOFs; the exact patch screen passes symmetry/SPD/kernel/moment-activity checks and the red-light mutations, but canonical `W`, consistent load pairing, boundary closure, and high-order consistency remain obligations.

## 1. Patch, DOFs, and exact implementation

### 1.1 Geometry

Two adjacent convex quadrilaterals (both CCW):

```text
K1: (0,0), (1,0), (1,1), (0,1)             area = 1,    h_K1^2 = 2    => h_K1^{-2} = 1/2
K2: (1,0), (8/5,4/5), (8/5,9/5), (1,1)     area = 3/5,  h_K2^2 = 18/5 => h_K2^{-2} = 5/18
```

All seven edges have length `1`, so every `h_F^{-1} = 1`. The shared interior face is
`F1: B=(1,0) -> C=(1,1)`; K1 traverses it as `B->C`, K2 traverses it as `C->B` (reversed). Boundary faces are `F0,F2,F3` (K1) and `F4,F5,F6` (K2). Canonical face bases are `[1, t_F]` on the canonically oriented edge. The local-to-canonical coefficient map on a reversed edge is `(y0,y1) -> (y0+y1, -y1)`; this orientation convention is used consistently in the assembly.

### 1.2 Global DOFs

`k=1`, so `P^1(T) = span{1,x,y}` and `P^1(F) = span{1,t}`:

```text
cell coefficients:  2 cells x 3 = 6        (indices 0..5; K1: 0,1,2; K2: 3,4,5)
face trace coeffs:  7 faces x 2 = 14      (indices 6..19; F_f: 6+2f, 7+2f)
total global DOFs: 20
```

A cell `P^1` coefficient vector is equivalent (by an invertible linear map) to the contract's cell mean plus two centered first moments; the implementation uses the paper's polynomial basis directly. A face DOF is a **single-valued trace coefficient vector**, not an oriented difference.

### 1.3 Implemented formulas

From Di Pietro–Tittarelli 2017, arXiv:1703.05136v2 (page locators in the literature note `research/energy/literature/notes/hho-fve.md`):

- local space `U_T^1 = P^1(T) x prod_{F in F_T} P^1(F)` (Eq. (13));
- potential reconstruction `p_T^2` via Eq. (16),

  ```text
  (grad p_T^2 v_T, grad w)_T = -(v_T, Delta w)_T
                              + sum_{F in F_T} (v_F, grad w . n_TF)_F   for all w in P^2(T),
  (p_T^2 v_T - v_T, 1)_T = 0;
  ```

- energy `a_T(u,v) = (grad p_T^2 u, grad p_T^2 v)_T + s_T(u,v)` (Eq. (18));
- stabilization Eq. (22),

  ```text
  s_T = h_T^{-2}(delta_T^1 u, delta_T^1 v)_T
        + sum_F h_F^{-1}(delta_{TF}^1 u, delta_{TF}^1 v)_F,
  ```

  and as a cross-check stabilization Eq. (23),
  `s_T = sum_F h_F^{-1}(delta_{TF}^1 u - delta_T^1 u, delta_{TF}^1 v - delta_T^1 v)_F`;
- face residual `R_{TF}^k` via Eq. (45):
  `-sum_F (R_{TF}^k v, alpha_F)_F = s_T((0, Delta_{dT} v), (0, alpha))`;
- one-sided numerical trace `S_{TF}(u_T) = -grad p_T^2 u_T . n_TF + R_{TF}^1 u_T`.

All local matrices, the global matrix, the exact solution, fluxes, and counterexamples are in `sympy` exact rational arithmetic (`QQ`); no floating-point arithmetic enters any reported identity. `h_T^2` is rational on this patch, so even `h_T^{-2}` is rational.

## 2. Paper identities verified at the exact discrete solution

With homogeneous Dirichlet face coefficients on the six boundary faces and `f = 1`, the exact solution of the 8 free DOFs is:

```text
cell K1 coeffs (1,x,y):   u[0] = 8599/339720,  u[1] = 926/14155,   u[2] = 0
cell K2 coeffs (1,x,y):   u[3] = 303859/1698600, u[4] = -926/8493, u[5] = 0
interior face F1 coeffs:  u[8] = -16/745,       u[9] = 492/2831
```

Exact checks (both cells, all three `P^1` test functions `[1,x,y]`):

| check | result |
|---|---|
| reconstruction `G*Pmap - H = 0` (Eq. (16)) | exact zero, both cells |
| mean closure `(p_T^2 v_T - v_T, 1) = 0` | exact zero, both cells |
| stabilization symmetric | exact, both cells |
| local balance (46a) residuals | `[0,0,0]`, both cells, both Eq. (22) and Eq. (23) |
| flux continuity (46b) at interior face | exact zero vector, both stabilizations |
| global free residual `A u - l` | exact zero |

Eq. (22), exact solution interior-face flux:

```text
S_{K1,F1} in canonical basis [1,t_c] = (31283/169860, -615/2831)
S_{K2,F1} = -(31283/169860, -615/2831)
```

Eq. (23), exact solution interior-face flux:

```text
S_{K1,F1} = (221843/1217060, -13203/60853)
S_{K2,F1} = -(221843/1217060, -13203/60853)
```

Thus at the solution both paper identities hold for both explicit stabilizations, and the one-sided flux is nonzero as a polynomial.

The exact algebraic off-solution identity underlying Lemma 3 also holds for all DOFs (verified as a matrix identity for Eq. (22)):

```text
a_T(u,v) = (grad p_T^2 u, grad v_T)_T - sum_F (S_{TF}(u_T), v_F - v_T)_F.
```

This is the precise sense in which the local energy form can be written with one-sided fluxes; it is **not** a single-valuedness identity.

## 3. Strict off-solution P1 counterexample

### 3.1 Minimal witness

Choose the free global DOF vector

```text
e[0] = 1   at cell K1 constant basis coefficient (index 0),
      0   at every other DOF (all face traces, including boundary and interior, are zero).
```

This is a valid DOF vector even under homogeneous Dirichlet boundary conditions and contains no source, load, or boundary input. On the interior face `F1`:

| one-sided flux | canonical coefficients `(c0,c1)` in `[1,t_c]` |
|---|---|
| `S_{K1,F1}` (Eq. (22)) | `(6, 0)` |
| `S_{K2,F1}` (Eq. (22)) | `(0, 0)` |
| sum (46b) | `(6, 0) != 0` |

The same witness gives `(6,0)` vs `(0,0)` for stabilization Eq. (23). Pointwise the two traces are the polynomials `6` and `0` on `F1`; they do not cancel and one side is not the negative of the other. There is no orientation convention under which a single scalar flux can account for both cell balances here.

All standard basis vectors were tested; every `e[j]` with a nonzero cell or boundary/interior trace produces a nonzero mismatch. The code chooses `e[0]` because it has support 1 and integer mismatch coefficients. The witness is off-solution (it is not a solution of the discrete equations; for `f=0` the cell residual of K1 is `24` while that of K2 is `0`).

### 3.2 Cell-residual decomposition and why a shared flux cannot exist

Using the scheme's one-sided traces on each cell and `f=0`:

```text
K1: interior-face contribution = 6, boundary contribution = 18, cell mean residual r_K1 = 24
K2: interior-face contribution = 0, boundary contribution = 0,  cell mean residual r_K2 = 0
```

For a single shared interior-face flux `F_I` the balances would need

```text
K1: + integral_{F1} F_I  + (K1 one-sided boundary flux) = r_K1 = 24,
K2: - integral_{F1} F_I  + (K2 one-sided boundary flux) = r_K2 = 0.
```

The scheme's one-sided boundary fluxes are fixed (`18` for K1, `0` for K2), so the first equation requires `integral F_I = 6` and the second requires `integral F_I = 0`; contradiction. One could of course dump the mismatch into an artificial boundary-face flux depending on all DOFs, but that would no longer be the scheme's one-sided boundary flux and would not be the project's P1 contract. The counterexample is exactly the failure of the face equation; off-solution there is no canonical single-valued flux.

### 3.3 What still holds off-solution

- The local energy form identity `a_T(u,v) = (grad p u, grad v_T) - sum_F (S_{TF}, v_F - v_T)` holds for **all** `u,v` (with one-sided `S_{TF}`).
- For arbitrary DOFs the integral cell balance with test `1` is `sum_F integral_F S_{TF} - integral_K f`; this equals `(A u - l)_{cell constant}`. It stays an identity with one-sided traces, not with one shared flux.
- The face component of the energy gradient is the **sum** of the two one-sided traces:

  ```text
  dE/du_F = -M_F (S_{T1,F} + S_{T2,F}),
  ```

  where `M_F` is the face `L^2` mass matrix. At the exact solution this is `0` while `S_{T1,F}` is nonzero. At the counterexample `e[0]`, the face gradient is `(-6,-3) = -M_F (6,0)`.
- Global conservation/telescoping holds at the solution: the summed cell residual is `0` and the summed source is `8/5`; interior contributions cancel because (46b) holds. Off-solution at `e[0]` with `f=0`, the summed residual is `24` (not `0`) because the interior traces do not cancel.

Thus standard HHO has a **solution-level** (not DOF-level) P1 identity: local balance and single-valued flux continuity are consequences of the discrete equations at the solution.

## 4. HHO energy variables and the `face flux = dE/dy` question

With `E_h(u) = 1/2 a_h(u,u) - l_h(u)`, the energy variables are:

```text
x_HHO = (cell coefficients for K1,K2; single-valued face-trace coeffs for F0..F6)
      = 6 cell DOFs + 14 face-trace DOFs = 20 DOFs.
```

There is **no** oriented face-difference variable among the HHO energy variables. The only face-difference object in the paper is the cell-local residual
`Delta_{TF}^1 v_T = v_F - v_T|_F` inside the stabilization (Eq. (42)/(44)); it is not a global variable of `E_h`.

Conclusions from exact checks:

1. For the natural face-trace variable `y = u_F`, `dE_h/dy` is the face gradient, i.e. `-M_F` times the sum of the one-sided traces. At the exact discrete solution it is `0` (face equation), but the one-sided flux is nonzero:
   `S_{K1,F1} = (31283/169860, -615/2831)` for Eq. (22). Therefore `face_flux = dE_h/dy_face` is false for the natural face-trace variable.
2. No other linear reparameterization of the free HHO variables can make a nonzero flux equal the gradient at a stationary point: at the discrete solution the energy gradient with respect to every free cell and interior-face DOF is zero, whereas the one-sided flux is generally nonzero. A face flux can only be a gradient with respect to an **independent** shared face-flux/flux-moment variable (as in mixed/complementary formulations) or with respect to an oriented face-difference variable that enters the energy independently (as in the modification below).
3. The paper itself provides only the bilinear form and the solution-level flux identities; it does not define an oriented face-difference energy coordinate or assert `face_flux = dE/dy`.

## 5. Bounded modification screen

### 5.1 Choice of modification

Screened: the incidence-coupled face-difference energy (option (b) of the task; the lead ansatz in `research/energy/possible-energy-definitions.md` §1):

```text
x = (ubar_1, ubar_2, m_{1x}, m_{1y}, m_{2x}, m_{2y})   (6 DOFs on the patch)
y = D ubar                                          (oriented face differences)
E(x) = 1/2 [y; m]^T W [y; m] - l^T x,
F    = dE/dy = H y + C m,                           one single-valued value per face.
```

Why this choice: P1 is a one-line algebraic identity (`r_mean = D^T F - l_ubar`) and cell moments `m` appear as genuine independent variables in the same energy; no explicit H(div) flux field or divergence map `B` needs to be constructed on the non-orthogonal quadrilateral patch. The complementary mixed-energy option (a) would additionally require choosing a flux space, a local H(div) realization, and a divergence pairing `B` before the same identity could be checked, so it was not screened here. This is a structural screen only: the prior `r3g-1`/`r3g-2` refutations (load-duality and forced-row Farkas obstructions for symmetric incidence Gram matrices) are not resolved by this screen.

### 5.2 Exact construction on the patch

With the canonical face orientations of §1.1 and outward-sign convention (`+1` if the cell's CCW edge agrees with the canonical face orientation):

```text
D_full (7 x 2), rows F0..F6:
  [1,0], [1,-1], [1,0], [1,0], [0,1], [0,1], [0,1]
D_int  (1 x 2) = [1,-1]   (interior face only, for the Neumann-like kernel test)
```

Illustrative exact rational blocks (not a canonical rule):

```text
C_N = (1/2, 1/3, 0, 1/4)        (face F1 coupled to m_{1x},m_{1y},m_{2x},m_{2y})
M   = 2 I_4
W_N = [[1, C_N], [C_N^T, 2 I_4]]                              (5 x 5, for D_int)
C_D = 7 x 4 matrix whose only nonzero row is row F1 = C_N
W_D = [[I_7, C_D], [C_D^T, 2 I_4]]                            (11 x 11, for D_full)
```

The energy gradient (Hessian in `x`) is

```text
H = [[D^T H_face D, D^T C], [C^T D, M]]
cell-mean residual = D^T F - l_ubar = D^T (H_face D ubar + C m) - l_ubar
moment residual    = C^T D ubar + M m - l_m.
```

### 5.3 Exact checks

| check | exact result |
|---|---|
| `W_N` SPD | yes; leading principal minors `1, 7/4, 59/18, 59/9, 227/18` |
| `W_D` SPD | yes; leading minors `1,1,1,1,1,1,1, 7/4, 59/18, 59/9, 227/18` |
| `H_N` symmetric/PSD with exactly constants in kernel | yes; nullspace dimension 1, vector `(1,1,0,0,0,0)`; all principal minors nonnegative |
| `H_D` symmetric/SPD (Dirichlet-like full incidence) | yes; nullspace dimension 0; all principal minors positive |
| `r_mean = D^T F - l_ubar` for arbitrary `x` | exact symbolic identity; recorded in `results.json` as `modified_incidence_cell_residual_identity` |
| exact solution with `f=1` load and `D_full` | `x = (3068/9885, 2204/9885, -72/3295, -48/3295, 0, -36/3295)` |
| face fluxes at that solution (F0..F6) | `(3068/9885, 227/3295, 3068/9885, 3068/9885, 2204/9885, 2204/9885, 2204/9885)` |
| cell-mean residuals / moment residuals | `(0,0)` / `(0,0,0,0)` exactly |

The face flux `F_F = (H_face D ubar + C m)_F` is a single-valued function per face; the interior-face contribution is `+F_F` in K1 and `-F_F` in K2 because row `F1` of `D` is `[1,-1]`. This is the strict P1 property for arbitrary `x`, including off-solution vectors, by construction. The cell moments are genuine: perturbing `m_{1x}` changes the flux and the cell-mean residual through `C` and `M` (see red-light below).

### 5.4 Red-light mutations

**M1 — drop the face–moment coupling (`C=0`).** At the witness `x_act = (0,0,1,0,0,0)` (`m_{1x}=1`, all means 0):

```text
flux original:            (0, 1/2, 0, 0, 0, 0, 0)
flux with C=0:            (0, 0, 0, 0, 0, 0, 0)
cell residual original:   (-1/2, -11/10)
cell residual with C=0:   (-1, -3/5)
```

So the moment-activity check can go red; the structural P1 identity itself remains true because it does not depend on `C`. This mutation verifies that the screened energy is genuinely moment-coupled, not a face-only construction.

**M2 — drop the shared interior incidence (one-sided fluxes).** Replace the interior row `[1,-1]` by two cell-local differences `y_{K1}=ubar_1`, `y_{K2}=ubar_2` and two one-sided fluxes `F_{K1}=y_{K1}`, `F_{K2}=y_{K2}`. At `x=(1,0,0,0,0,0)`:

```text
F_{K1} = 1,  F_{K2} = 0,  mismatch = 1 != 0.
```

Thus the P1 identity check goes red when the shared face incidence is removed, mirroring the standard-HHO failure.

### 5.5 Remaining obligations (not claimed)

1. **Canonical `W` rule.** The rational `W_N/W_D` above is only an SPD screen matrix. A full candidate needs a geometry/material-determined rule (e.g. two-stage max-stability/min-distance or an explicit mimetic Gram), with a mesh-independent stability proof and no hand-tuned parameter. The `W` feasibility problem of `possible-energy-definitions.md` §1 is not solved here.
2. **Consistency and load pairing.** No polynomial exactness/energy consistency rows were imposed. Prior `r3g-1`/`r3g-2` showed that symmetric incidence Gram matrices can be incompatible with a non-self-adjoint (non-dual) load pairing; the load duality `l* = T^{-T} l_0` and self-adjoint realization of moment rows remain open. The `f=1` load used here is illustrative and has zero centered-moment load.
3. **DOF spaces.** Need a declared cell-moment basis/normalization (contract §4), moment degree `k>=2` (this patch used only first moments), and a decision whether `y=D ubar` is a derived incidence variable or an independent face-difference DOF. On general meshes `D` has one row per interior face (and boundary rows for data); the patch here has only one interior face.
4. **Boundary treatment.** `D_full` used boundary rows `y_b = +-ubar_K`, which is only a homogeneous-Dirichlet-like closure, not a true nonhomogeneous Dirichlet/Neumann/mixed treatment. Affine Dirichlet rows, Neumann boundary fluxes, pure-Neumann compatibility and constant kernel, and the full boundary partition remain to be specified and verified.
5. **High-order and convergence.** No P3 consistency, order estimate, or Lean statement was attempted; the screen does not establish a usable scheme or a mesh-family theorem.
6. **Option (a) not screened.** The mixed complementary energy `E(q,m)=1/2 q^T W q - q^T B m + f^T m` with shared face flux moments `q` and cell multiplier moments `m` was not implemented; it would require an explicit flux-space/divergence construction on the quad patch. Its general P1 structure (single-valued `q`) is promising but was not verified here.

## 6. Limitations and open items

- This is E0 exact evidence on one `k=1`, `Lambda=I` two-cell patch, not a general theorem or a mesh-family result.
- HHO's own solution-level check used only homogeneous Dirichlet boundary faces, matching the three 2017/2016 papers; no HHO Neumann/mixed/nonhomogeneous closure was invented.
- The off-solution failure was established for both explicit stabilizations (22) and (23) on this patch. Other stabilizations satisfying (S1)–(S3) are expected to share the structural reason (a local one-sided `R_{TF}`), but were not exhausted.
- The exact solution values and counterexample depend on the chosen basis/normalization; the structural failure (equality `S_{T1,F}+S_{T2,F}=0` is not an algebraic identity) is basis-independent.
- No shared files, candidate specs, ledgers, or existing candidate code were modified. All outputs are in `probe/energy/hybrid-p1/`.

## 7. Next single gate

Before expanding to any full scheme, lock a P0 specification for the incidence-coupled face-difference modification with a declared canonical `W` rule and a declared self-adjoint load/moment pairing on this same patch, then solve the exact consistency-plus-load feasibility system. Require either an exact feasible witness satisfying energy/cell-residual exactness rows or a Farkas/infeasibility certificate; only after that gate consider numerical convergence or Lean formalization. Standard HHO should be recorded as **P1-limited (solution-level conservation only)** and not as satisfying the project's strict off-solution P1 contract.

## 8. Reproduce

```sh
cd /Users/jage/AI/hofvm/probe/energy/hybrid-p1
python3 hho_patch.py
```

Outputs: `results.json` (machine-readable checks), `run.log` (human-readable run), `hho_patch.py` (all exact rational arithmetic; requires `sympy`). The checks in `results.json` are `name / status / value / note`; the `modification_screen` block contains the exact `W`, Hessian, nullspace, solution, and mutation witnesses.
