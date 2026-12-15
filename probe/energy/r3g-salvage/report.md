# r3g-salvage — E0 exact feasibility screen

**Owned directory:** `probe/energy/r3g-salvage/` (only this directory was written).
**Command:** `python3 probe/energy/r3g-salvage/feas.py` (exact `sympy` Rational; writes `results.json`).
**Evidence files:** `feas.py`, `results.json`.

## Verdict

**E0 is infeasible for the locked symmetric-Gram requirement; the dual-load repair does not salvage it.**

1. On the **smallest 1D patch** (one interval, P2, Dirichlet, k=2), the corrected dual load
   `l* = T^{-T} l0` does make the linear row system `R_a + R_b (+ R_c^boundary)` exactly
   consistent (rank 9 = rank_aug 9; one free parameter). This confirms the prior 1e-15
   observation as an exact rational fact.
2. However, **every** symmetric solution on that patch has a **zero diagonal entry**
   `W[m2,m2] = 0` (forced directly by the energy row `Ra(0,0)` and independently by
   the residual row `Rb2(K0,m2,p=1)`). Hence `W` can never be positive definite. The
   best possible matrix has kernel containing the second-moment direction; for n=1 this
   is the constant-polynomial data direction `z_1=(0,0,0,1/12)`. The resulting Dirichlet
   operator `A_h = G^T W G` has a spurious zero mode `(0,0,1)` — the required
   `ker A_h = 0` (spec F2) fails. On n>=2 the forced kernel contains one independent
   pure-m2 direction per cell (nullity `n`), so even the weakest "PSD modulo global
   constant data" reading fails.
3. On the **smallest 2D patch** (one unit square, P2, Dirichlet on all four edges),
   the dual-load row system is **exactly inconsistent**: rank 39, rank_aug 40
   (`R_a + R_b`; adding all `R_c^boundary` rows leaves both ranks and the certificate
   unchanged). There is an explicit exact Farkas certificate with
   `y^T A = 0`, `y^T b = 1/6` (Section 5). No symmetric W exists at all, PD or PSD.
4. The 1D row-system feasibility is therefore a **1D artifact** (boundary faces are
   points, so face averages equal point values). In 2D the locked Dirichlet data
   `g_hat = face average` cannot carry the exact boundary trace pairing required by
   energy exactness + dual load; a polynomial `q` with zero face averages detects the
   contradiction.

**Not claimed:** any mesh-level convergence, stability, or format validation. This is
E0 patch-level feasibility only.

---

## 1. Locked definitions used (with prior references)

- Energy variable and ½ convention: `z=[D ubar; m]`, `E=1/2 z^T W z`,
  `W=[[H,C],[C^T,M]]=W^T`, `F_hat=(Wz)_face`, `r_mean=D^T F_hat`
  (`research/energy/candidates/r3g-1/spec.md:24`, `:44`, `:55`; also
  `research/energy/possible-energy-definitions.md` §1).
- Moment normalization:
  `m_{K,alpha} = h_K^{-|alpha|} |K|^{-1} int_K u(x)(x-x_K)^alpha dx`,
  `1<=|alpha|<=k` (`r3g-1/spec.md:44`). In particular, for the constant
  polynomial `u=1`, even moments are **nonzero** (`m2=1/12` in 1D on a unit
  interval; `m20=m02=1/12` on a unit square). This is the source of the structural
  PD failure below.
- Dirichlet row: `(D ubar)_sigma = g_hat_sigma - ubar_K`, `g_hat_sigma` the face
  average (`r3g-1/spec.md:47`).
- Forced rows: `R_a` energy exactness and `R_b` mean/moment residual
  (`r3g-1/spec.md:62`, `:162`, `:164-166`; r3g-2 `R_b` at
  `research/energy/candidates/r3g-2/spec.md:121`). `R_c^boundary` is optional in
  r3g-1 and mandatory in r3g-2 (`r3g-2/spec.md:55-59`); it was included in the
  tests and did not change any verdict.
- Sparse support `S_min`: `H` face-face sharing a cell, `C` face x adjacent-cell
  moments, `M` per-cell moment blocks (`r3g-1/spec.md` energy section).
- The previous raw-load obstruction and the dual-load diagnostic are in
  `probe/energy/r3g-1/findings.md:41-50`, `:88`, `:102` and
  `probe/energy/r3g-2/findings.md:27-30`, `:45-50`.

### Row system actually solved (exact Q)

For each polynomial basis state `p in P_2` let `z_p=(D ubar_p + g_p; m_p)`.
The unknowns are the upper-triangular entries of symmetric `W` on `S_min`.

```
Ra(p,q):   z_p^T W z_q = a(p,q) = sum_K int_K grad p . grad q
Rb1(K,p):  (D^T W z_p)_K = -int_K div(grad p)
Rb2(K,al,p): (W z_p)_{(K,al)} = l*_{K,al}(p)
RcB(f,p):  (W z_p)_f = int_f grad p . n_f        (boundary faces f)
```

`W=W^T` is imposed by parameterizing the upper triangle.

## 2. `T` and the corrected dual load

Let the per-cell data vector be `x_K=(ubar_K, (m_{K,alpha})_alpha)` and let the
Taylor/centered-monomial basis be `{t^alpha}_{|alpha|<=k}`, `t=x-x_K`. Define `T_K`
(row = data coordinate, column = Taylor coefficient) by

```
(T_K)_{ubar, alpha}    = |K|^{-1} int_K t^alpha dx
(T_K)_{(beta), alpha}  = h_K^{-|beta|} |K|^{-1} int_K t^{alpha+beta} dx.
```

For `f_p = -div(grad p)`, let `l0 = (int_K f_p, int_K f_p t_x, ..., int_K f_p t_y^2)`
in the Taylor basis. The load that is dual to the energy coordinates is

```
l* = T_K^{-T} l0          (per cell).
```

Then `sum_K l*(p)^T x_q = int f_p q` for all `q in P_2`, which is what the spec's
raw load (`l_{K,alpha}=h^{-|alpha|}|K|^{-1} int f (x-x_K)^alpha`,
`r3g-1/spec.md:108-109`) failed to satisfy. **`T` depends on the dimension, the
moment normalization (here `h_K=|K|^{1/d}`, the convention used by both prior
probes; the spec did not pin `h_K`), and the cell geometry (`|K|`, centered
moments up to degree 4); it is a per-cell matrix and does not depend on the
global patch beyond the cell coordinates.** A per-cell invertible change of moment
coordinates changes `T` and the load consistently.

### 1D, one unit interval, k=2

Rows `(ubar,m1,m2)`, columns `(1,t,t^2)`, `h=1`:

```
T_1d = [[1, 0,   1/12],
        [0, 1/12, 0  ],
        [1/12,0, 1/80]]         det(T_1d)=1/2160.
```

For `p=x^2` (`f=-2`), the load in data coordinates is
`l* = (-2h, 0, 0)` per cell (in 1D with `h=1`: `(-2,0,0)`); the raw load is
`(-2h,0,-1/6)`. For `p=1,x`, both are zero.

### 2D, one unit square, k=2

Rows `(ubar,m10,m01,m20,m11,m02)`, columns `(1,tx,ty,tx^2,tx ty,ty^2)`:

```
T_2d = [[1,    0,    0,    1/12, 0,    1/12],
        [0,    1/12, 0,    0,    0,    0   ],
        [0,    0,    1/12, 0,    0,    0   ],
        [1/12, 0,    0,    1/80, 0,    1/144],
        [0,    0,    0,    0,    1/144,0   ],
        [1/12, 0,    0,    1/144,0,    1/80]]
```

Dual loads for the six monomials `(1,x,y,x^2,xy,y^2)` are
`(0,0,0,(-2,0,0,0,0,0),0,(-2,0,0,0,0,0))`.

## 3. Prior obstruction reproduced exactly (raw load, 1D n=1)

Patch: single interval `[0,1]`, P2, Dirichlet at both ends, `h=1`, raw load.
Unknowns 10, rows `R_a` (6 pairs) + `R_b1` (3) + `R_b2` (6): rank 9, rank_aug 10,
inconsistent. Exact Farkas certificate from the nullspace of `A^T`:

```
  -12 * Ra(0,2) + 1 * Rb2(K0,m2,p2)
  y^T A = 0,  y^T b = -1/6.
```

(`Ra(0,2)` is the energy pair `(p,q)=(1,x^2)`; `Rb2(K0,m2,p2)` is the
`m2`-moment row of `p=x^2`.) This matches
`probe/energy/r3g-1/findings.md:41` and `probe/energy/r3g-2/findings.md:27-30`.

With the dual load on the same patch: rank 9, rank_aug 9, **consistent**
(`probe/energy/r3g-1/findings.md:48-50`; exact confirmation here).

## 4. Dual-load 1D exact results (R_a + R_b, with and without R_c)

Exact rank table (all `lambda=1`, `h=1/n`, `h_K=|K|=h`):

| patch | rows | unknowns | rank | rank_aug | nullity |
|---|---|---|---|---|---|
| 1D n=1 Dir, no R_c | 15 | 10 | 9 | 9 | 1 |
| 1D n=1 Dir, +R_c | 21 | 10 | 9 | 9 | 1 |
| 1D n=2 Dir, no R_c | 24 | 19 | 17 | 17 | 2 |
| 1D n=2 Dir, +R_c | 30 | 19 | 17 | 17 | 2 |
| 1D n=3 Dir, no R_c | 33 | 28 | 25 | 25 | 3 |
| 1D n=3 Dir, +R_c | 39 | 28 | 25 | 25 | 3 |
| 1D n=4 Dir, no R_c | 42 | 37 | 33 | 33 | 4 |
| 1D n=4 Dir, +R_c | 48 | 37 | 33 | 33 | 4 |

**There is no Farkas obstruction in 1D after the dual-load repair**; the
boundary flux rows `R_c^boundary` are redundant in all tested cases (they add no
rank and are consistent).

### 4.1 Forced-zero structure

For n=1 the entire affine solution family is (indices `(f0,f1,m1,m2)`):

```
W(tau) = [[4+tau/144,  2-tau/144,  tau/12,  0],
          [2-tau/144,  4+tau/144, -tau/12,  0],
          [tau/12,     -tau/12,    tau,     0],
          [0,           0,         0,       0]].
```

Free parameter: `tau=W[m1,m1]` (one per cell in general - the nullity is n=1,2,3,4).
**All entries involving any `m2` coordinate are forced zero** (exact, verified
n=1 and n=3 in `results.json`, and n=1,2,3,4 ranks). For n=1 the forced-zero
pairs are `(0,3),(1,3),(2,3),(3,3)`.

**Exact PD infeasibility certificate.** `Ra(0,0)` (the pair `p=q=1`) reads
`z_1^T W z_1 = (1/144) W[m2,m2] = a(1,1)=0`, hence `W[m2,m2]=0`; equivalently the
moment row `Rb2(K0,m2,p=1)` reads `(1/12) W[m2,m2] = l_{m2}(1)=0`. A positive
definite matrix must have a strictly positive diagonal entry in every coordinate,
so **no W satisfying the locked rows can be positive definite**. This is an exact
linear consequence, not a floating-point or eigenvalue claim.

**Weak PSD witness.** Taking `tau=1/100` gives a matrix which is PSD with kernel
`span{e_{m2}}` and is positive definite on the complement `(faces,m1)`; the exact
leading principal minors of the 3x3 complement block are
`57601/14400, 14401/1200, 3/25` (all positive). For n=1 `e_{m2}` is proportional
to the constant-polynomial data direction `z_1=(0,0,0,1/12)`, so this is the only
sense in which "PSD on nonconstant modes" can be read as feasible. It is **not**
the locked `W_h > 0` requirement. Moreover, for the homogeneous Dirichlet operator
`G=[[-1,0,0],[-1,0,0],[0,1,0],[0,0,1]]`,
`A_h=G^T W G` has **nullity 1** and annihilates the pure-m2 mode `(0,0,1)`
(checked exactly in `results.json`); hence the Dirichlet `ker A_h=0` claim of
spec F2 fails even with the PSD witness.

For n=3 (the prior 1e-15 witness patch): exact rank 25, augmented rank 25,
nullity 3, and all 12 pairs involving any of the three `m2` coordinates are
forced zero. The forced kernel is therefore at least 3-dimensional; even after
quotienting out the single global constant-data direction, 2 independent
spurious zero modes remain.

## 5. Smallest 2D patch: exact infeasibility certificate

Patch: one unit square `[0,1]^2`, P2 (6 monomials), Dirichlet on all four
edges, `lambda=1`, `h_K=1`, `S_min` support: 4 faces, 5 moments/cell, `z`-dim 9,
45 symmetric unknowns. Rows: `R_a` (21 pairs) + `R_b1` (6) + `R_b2` (30) =
57 rows; `R_c^boundary` adds 24 rows (81 total).

Exact status: **rank 39, rank_aug 40, inconsistent**, both with and without the
`R_c^boundary` rows. Explicit Farkas certificate (row coefficients):

```
(1/4)  Ra(0,4)  - (1/2) Ra(1,4) - (1/2) Ra(2,4) + 1*Ra(4,4)
      - (1/144) Rb2(K0, m11, p4)
y^T A = 0  (exact),   y^T b = 1/6  (exact).
```

Basis order: `p0=1, p1=x, p2=y, p3=x^2, p4=xy, p5=y^2`; moment order
`m0=(1,0), m1=(0,1), m2=(2,0), m3=(1,1), m4=(0,2)`. The same certificate has
zero coefficients on the `R_c^boundary` rows and still annihilates the enlarged
matrix (`yA_zero_with_Rc_rows=true` in `results.json`).

### Derivation of the certificate (independent of support/sign conventions)

Take the harmonic polynomial `p = xy` (`f=-Delta p=0`, so its dual load is 0)
and the test polynomial

```
q(x,y) = (x-1/2)(y-1/2) = xy - x/2 - y/2 + 1/4.
```

`q` has **zero average on every edge** (on vertical edges `(x-1/2)` is constant
and the mean of `(y-1/2)` is zero; symmetrically on horizontal edges). Hence
`g_q=0` in the locked Dirichlet data `z_q = G x_q + g_q`, so `z_q = G x_q`.

For any symmetric `W` satisfying `R_a` and `R_b`:

```
x_q^T G^T W z_p = x_q^T l*(p) = int f_p q
(R_b paired with x_q)
z_q^T W z_p = a(p,q)              (R_a)
```

But `z_q=G x_q` gives

```
0 = z_q^T W z_p - x_q^T G^T W z_p = a(p,q) - load(p)^T x_q.
```

For `p=xy`, `load(p)=0` (harmonic), while

```
a(xy,q) = int (grad xy).(grad q) = 1/6 != 0.
```

The left-hand side of the displayed identity is a linear combination of the
`R_a` rows (with the monomial coefficients of `q`) minus the `R_b` rows for
`p=xy` paired with `x_q`; its coefficient on the `m11` moment row is
`-x_q[m11]=-1/144` because `q=tx ty` has `m11=1/144` and zero other data.
This gives exactly the certificate above and the contradiction `1/6=0`.

**Why 1D did not see it:** in 1D a boundary face is a point, so face average =
point value; the functional `q -> int_partial q grad p.n` factors through the
single face value. In 2D the locked Dirichlet data stores only the face average
of `q`, and the exact boundary integral `int_f q (grad p.n)` does not factor
through it when the normal derivative varies along the edge.

## 6. Parameter freedom / canonical-selection assessment

- **1D after dual load:** the solution affine family has dimension `n` (one free
  per-cell parameter, identified on n=1 as `W[(K,m1),(K,m1)]`; the remaining
  entries are fixed rational functions of these parameters). There is no
  geometry/material rule in the locked definition that fixes these parameters;
  the two-stage `W_0` max-t*/min-distance program would be needed to choose a
  canonical member. But this is moot for E0 because the forced zero m2 diagonal
  makes every member non-PD regardless of the parameter choice.
- **2D after dual load:** the linear row system is inconsistent (45 unknowns,
  rank 39, augmented rank 40), so the feasible set is empty; there is no
  parameter freedom to assess and no `W_0`/SDP canonical rule can help.

## 7. Red-light mutations (all exact)

| # | Mutation | Result | Flips? |
|---|---|---|---|
| M1 | 1D n=1 raw load instead of dual load | ranks 9/10, inconsistent, Farkas `y^Tb=-1/6` | yes (consistent -> inconsistent) |
| M2 | 2D: delete the single `Rb2(K0,m11,xy)` row | ranks 39/39, consistent | yes (inconsistent -> consistent) |
| M3 | 2D: delete all `Rb2` rows of `p=xy` | ranks 36/36, consistent | yes (inconsistent -> consistent) |
| M4 | 1D n=1: delete the residual `m2` row | `Ra(0,0)` still forces `W[m2,m2]=0`; PD obstruction remains | expected non-flip (certificate is robust) |

Mutation M2/M3 also shows the verdict is not a solver artifact: removing the
specific moment row entering the certificate makes the exact rational system
consistent. All mutation outcomes are recorded in `results.json`.

## 8. Limitations and exact scope of the verdict

1. This is patch-level E0 only. No convergence, stability `t*`, reproduction of
   manufactured solutions, or full-mesh claim is made.
2. `h_K` was not pinned in the prior spec; both prior probes used
   `h_K=|K|^{1/d}`, which is also used here. Row exactness verdicts are
   independent of per-cell moment scaling, but a `W_0`-based canonical choice
   would depend on it.
3. The 2D obstruction is tied to the **locked** boundary data
   `g_hat_sigma = face average` and the locked row `R_b`/`R_a` pairing. Replacing
   the boundary data by face moments or a different quadrature defines a
   different constraint system and was not tested.
4. The weak PSD-on-the-complement witness on 1D n=1 is recorded honestly, but it
   does not satisfy the locked `W_h > 0` or Dirichlet `ker A_h=0`; it is not a
   validation of the candidate.
5. The forced-zero derivation uses `S_min`'s per-cell moment support. The PD
   impossibility on n=1 also follows directly from the energy row `Ra(0,0)` with
   full symmetric support; the 2D Farkas certificate is independent of support.

## 9. Next single gate

Stop here. Do **not** enlarge the patch or run a solver. The next gate is a
**definition repair**:

1. Remove the constant polynomial from the moment coordinates (e.g. use
   zero-mean moments of `u-ubar` or orthogonal moments excluding the constant),
   so that `a(1,1)=0` no longer forces a zero diagonal / zero row; and
2. Make the 2D boundary pairing compatible with face-averaged Dirichlet data
   (include boundary trace moments or use an exact boundary functional that
   represents `int_f q grad p.n`, not one value per face).

Only after those two changes should the smallest 1D and 2D patches be re-tested
exactly. The present salvage route (`r3g-1p` dual load + forced rows) has an
exact E0 infeasibility certificate in 2D and a forced non-PD moment kernel in 1D.
