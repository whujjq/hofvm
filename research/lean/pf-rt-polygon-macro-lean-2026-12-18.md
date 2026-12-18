# `pf-rt-polygon-macro` Lean bridge (2026-12-18): macro pressure Schur SPD transfer

- **Agent / task:** `lean-macro` (teammate), shared task `task-4`.
- **New Lean module:** `HOFVM/PFRTPolygonMacro/MacroPressureSchur.lean` (566 lines, 20 theorems/lemmas + 4 definitions).
- **Spec / implementation audited for alignment:** `research/energy/candidates/pf-rt-polygon-macro/spec.md` (§4–§5) and `py/fvm_research/adapters/pf_rt_polygon_macro.py` (+ `probe/energy/divmatch-rt/probe.py` for `Qmons` order).
- **Reused upstream API:** `HOFVM/PFRTTri/KktAlgebra.lean` (`QuadPosDef`, `schur`, `schur_quadPosDef`, `QuadPosDef.mulVec_eq_zero`); `Mathlib.Logic.Equiv.Fin.Basic` (`finProdFinEquiv`).
- **No `sorry`/`admit`/custom `axiom`/`native_decide`.** Axioms are only `[propext, Classical.choice, Quot.sound]`.
- **Not edited:** `docs/theorem-tree.md`, `docs/assumption-ledger.md`, proof-obligation manifest, `HOFVM.lean`, or other teammates' files. The Lead should integrate the module/ledger entries if desired.

## 1. Bottom line

One bounded, genuinely useful result is proved for the cell-centered polygon macro
RT/FVE format: **if the fine generalized pressure Schur complement is SPD and
the macro pressure transfer `T` is injective/full column rank, then the
assembled macro pressure Schur complement `A_macro = Tᵀ A_fine T` is SPD with
trivial kernel**.  The assembly identity `B_macro = B_fine * T` is proved to
imply the congruence identity `schur W B_macro = Tᵀ * schur W B_fine * T`, and
the macro load `f_macro = Tᵀ f_fine` makes the macro normal equation the
Galerkin projection of the fine one.

The macro transfer `T` is not an abstract toy: the module formalizes the
adapter's exact block structure (`owner τ` = original polygon owning auxiliary
triangle `τ`; `localBlock τ` = the `np × np` coefficient matrix expressing the
macro `P_r` pressure basis in the triangle reference `P_r` basis), proves
global injectivity from local triangle blocks + ownership surjectivity, and
gives the exact `r = 1, 2` local blocks assembled by the adapter.  For `r = 1, 2`
those local blocks are proved injective whenever the auxiliary triangle Jacobian
determinant and macro pressure scale are nonzero (and the block formulas were
checked numerically against the adapter's assembled `T` with max entry error
`0.0` on `nonconvex_l_hanging`, `hanging`, and `voronoi_mixed` meshes).

**What is not proved:** no convergence order, no mesh-uniform SPD/coercivity
constant, no inf-sup estimate, no approximation/consistency estimate, no
arbitrary-polygon theorem, no claim that the full KKT saddle matrix is SPD (it
is not; spec §5), and no Lean proof that ear clipping meets the geometric
hypotheses.  `W_ff` SPD, `B_f` column rank, `owner` surjectivity, and
triangle/scaling nondegeneracy remain explicit hypotheses (see §6).

## 2. Exact theorem statements and assumptions

All names live under namespace `HOFVM.PFRTPolygonMacro`.  `QuadPosDef A` means
`Aᵀ = A ∧ ∀ x ≠ 0, 0 < x ⬝ᵥ (A *ᵥ x)` (from `HOFVM.PFRTTri.KktAlgebra`).
`schur W B = Bᵀ * W⁻¹ * B` (also from `KktAlgebra`).

| # | Declaration (line) | Statement | Assumptions |
|---|---|---|---|
| 1 | `congruence_dotProduct` (85) | `x ⬝ᵥ (Tᵀ A T *ᵥ x) = (T *ᵥ x) ⬝ᵥ (A *ᵥ (T *ᵥ x))` | none |
| 2 | `congruence_symm` (96) | `(Tᵀ A T)ᵀ = Tᵀ A T` | `Aᵀ = A` |
| 3 | `congruence_quadPosDef` (103) | `QuadPosDef (Tᵀ * A * T)` | `QuadPosDef A`, `Injective T.mulVec` |
| 4 | `congruence_mulVec_eq_zero_iff` (117) | `(Tᵀ * A * T) *ᵥ x = 0 ↔ x = 0` | `QuadPosDef A`, `Injective T.mulVec` |
| 5 | `schur_macro_eq_congruence` (141) | `B_macro = B_fine * T → schur W B_macro = Tᵀ * schur W B_fine * T` | matrix dimensions only |
| 6 | `macro_schur_quadPosDef` (157) | `QuadPosDef (schur W (B_fine * T))` | `QuadPosDef W`, `Injective B_fine.mulVec`, `Injective T.mulVec` |
| 7 | `macro_schur_kernel_trivial` (169) | `(schur W (B_fine * T)) *ᵥ x = 0 → x = 0` | as #6 |
| 8 | `macro_reduced_equation` (181) | `f_macro = Tᵀ *ᵥ f_fine → A_fine *ᵥ (T *ᵥ u) = f_fine → (Tᵀ A_fine T) *ᵥ u = f_macro` | none (algebraic) |
| 9 | `blockTransfer_mulVec_apply` (213) | row `(τ,i)` of `blockTransfer owner localBlock` acting on `x` equals `(localBlock τ) *ᵥ (x ∘ (owner τ, ·))` at `i` | none |
| 10 | `blockTransfer_mulVec_injective` (234) | `Injective (blockTransfer owner localBlock).mulVec` | `∀ τ, Injective (localBlock τ).mulVec`, `Surjective owner` |
| 11 | `macroPressureTransfer_mulVec_apply` (274) | flattened row action of `macroPressureTransfer` in terms of `localBlock` | none |
| 12 | `macroPressureTransfer_mulVec_injective` (290) | `Injective (macroPressureTransfer owner localBlock).mulVec` | as #10 |
| 13 | `macro_blockTransfer_schur_quadPosDef` (325) | `QuadPosDef (schur W (B_fine * macroPressureTransfer owner localBlock))` | `QuadPosDef W`, `Injective B_fine.mulVec`, local-block injectivity, `Surjective owner`; `B_fine : Matrix (Fin nf) (Fin (nFine * np))` |
| 14 | `macro_blockTransfer_schur_kernel_trivial` (339) | kernel of the assembled macro Schur complement is trivial | as #13 |
| 15 | `transferBlockRT1` (368) / `transferBlockRT1_injective` (375) | `r=1` local block `!![1, b, a; 0, s, q; 0, r, p]`; `Injective` if `p*s - q*r ≠ 0` | explicit matrix only |
| 16 | `transferBlockRT1_injective_of_triangle` (413) | same, with `p = J00/h`, `q = J01/h`, `r = J10/h`, `s = J11/h` | `h ≠ 0`, `J00*J11 - J01*J10 ≠ 0` |
| 17 | `transferBlockRT2` (428) / `transferBlockRT2_injective` (440) | `r=2` local block (exact `Qmons` order, see §4); `Injective` if `p*s - q*r ≠ 0` | explicit matrix only |
| 18 | `transferBlockRT2_injective_of_triangle` (506) | same, with `p = J00/h`, … | `h ≠ 0`, `J00*J11 - J01*J10 ≠ 0` |
| 19 | `macroPressureTransfer_RT1_injective` (525) | flattened `r=1` global `T` is injective from per-triangle geometry | `Surjective owner`, `∀ τ, h τ ≠ 0`, `∀ τ, det J_τ ≠ 0`; `a=alpha_x`, `b=alpha_y` |
| 20 | `macroPressureTransfer_RT2_injective` (540) | flattened `r=2` global `T` is injective from per-triangle geometry | as #19 |

Abbreviations in the table: `nf` = number of fine flux DOFs/rows of `B_fine`;
`nFine` = number of auxiliary triangles; `nMacro` = number of original
polygon macro cells; `np` = pressure basis size per cell (`np = 3` for `r=1`,
`np = 6` for `r=2`); `W` may be the free-free block `W_ff` after essential
Neumann elimination and `B_fine` the corresponding free-row matrix (the
algebra is row-agnostic).  Note: `scripts/lean_verify.py check` prints
"20 unconditional, 0 conditional" because its heuristic conditional-binder list
does not include our binder names (`hW`, `hB`, `hT`, `hd`, `hblock`, `hsurj`,
`hh`, `hdet`); the hypotheses above are genuine.

## 3. Mathematical argument (independent of Lean)

**Congruence / kernel.**  Symmetry follows by transposing
`(Tᵀ A T)ᵀ = Tᵀ Aᵀ T`.  For `x ≠ 0`, injectivity of `T` gives `Tx ≠ 0`, hence
`xᵀ (Tᵀ A T) x = (Tx)ᵀ A (Tx) > 0` by `A` SPD.  If `(Tᵀ A T)x = 0`, then
`(Tx)ᵀ A (Tx) = 0`; SPD of `A` forces `Tx = 0`, and injectivity of `T` forces
`x = 0`.

**Schur assembly.**  With `A_fine = B_fineᵀ W⁻¹ B_fine` and `B_macro = B_fine T`,
`A_macro = (B_fine T)ᵀ W⁻¹ (B_fine T) = Tᵀ (B_fineᵀ W⁻¹ B_fine) T = Tᵀ A_fine T`.
Given `W` SPD, `schur_quadPosDef` (existing `KktAlgebra`) gives `A_fine` SPD;
congruence by injective `T` gives `A_macro` SPD and trivial kernel; `f_macro =
Tᵀ f_fine` gives the Galerkin-projected normal equation.

**Block transfer.**  The adapter builds `T` with rows `(fine_cid, i)` and columns
`(macro_cid, j)`: for triangle `τ` owned by macro cell `K = owner τ`, the block
`T[τ,i; K,j] = localBlock τ i j`, and all other macro-column blocks are zero.
Therefore `(T x)(τ,i) = (localBlock τ) *ᵥ (x(owner τ, ·))_i`.  If every local
block is injective, `T x = 0` forces `x(owner τ, ·) = 0` for every triangle
`τ`; if `owner` is surjective, every macro column block is killed, so `x = 0`.
Flattening via `finProdFinEquiv : Fin nFine × Fin np ≃ Fin (nFine * np)` maps
`(τ,i)` to `i + np*τ = τ*np + i`, matching the adapter's `fine_cid * nq + i`
and `macro_cid * nq + j`.

**Concrete `r=1,2` local blocks.**  The adapter's `Qmons` order (from
`probe/energy/divmatch-rt/probe.py`, `_q_monomials`) is
`[(a,b) for a in range(r+1) for b in range(r+1-a)]`: for `r=1`, `(0,0),(0,1),(1,0)`
(monomials `1, y, x`); for `r=2`, `(0,0),(0,1),(0,2),(1,0),(1,1),(2,0)`
(`1, y, y², x, xy, x²`).  With `alpha = (v0 - c_K)/h_K`, `beta = J/h_K`
(`J = [v1-v0, v2-v0]` columns), and `a,b,p,q,r,s` the components
`alpha_x, alpha_y, beta00, beta01, beta10, beta11`, the scaled macro coordinates
in reference coordinates `(ξ,η)` are `x/h_K = a + pξ + qη`, `y/h_K = b + rξ + sη`.
Substituting into the monomials gives exactly:

- `r=1` (`rows=[1,η,ξ]`, `cols=[1,y,x]`):
  `[[1, b, a], [0, s, q], [0, r, p]]`.  The lower-right 2×2 has determinant
  `p*s - q*r`; injectivity iff `p*s - q*r ≠ 0`.
- `r=2` (`rows=[1,η,η²,ξ,ξη,ξ²]`, `cols=[1,y,y²,x,xy,x²]`):
  ```
  [1, b,   b²,       a,   a*b,       a²    ]
  [0, s,   2bs,      q,   as+bq,     2aq   ]
  [0, 0,   s²,       0,   qs,        q²    ]
  [0, r,   2br,      p,   ar+bp,     2ap   ]
  [0, 0,   2rs,      0,   ps+qr,     2pq   ]
  [0, 0,   r²,       0,   pr,        p²    ]
  ```
  The determinant is `(p*s - q*r)⁴`.  Constructively, let `c₀,…,c₅` be the
  coefficient vector in the kernel and `d = p*s - q*r`.  Rows 5, 4, 2 are the
  `ξ², ξη, η²` coefficients `A, B, C` of the homogeneous quadratic part; the
  identities
  `A q² - B qp + C p² = d² c₂`,
  `A s² - B sr + C r² = d² c₅`,
  `4qs A - 2(ps+qr) B + 4pr C = -2 d² c₄`
  give `c₂ = c₅ = c₄ = 0` when `d ≠ 0`.  Then rows 1 and 3 reduce to
  `s c₁ + q c₃ = 0`, `r c₁ + p c₃ = 0`; combining gives
  `p h1 - q h3 = d c₁` and `s h3 - r h1 = d c₃`, so `c₁ = c₃ = 0`; row 0 gives
  `c₀ = 0`.  The Lean proof uses these exact certificates via
  `linear_combination`.
- Geometry: `p*s - q*r = (J00*J11 - J01*J10)/h² = det J / h²`, so nonzero
  triangle Jacobian and nonzero macro scale imply local block injectivity.

**Independent sanity check of the block formulas against the implementation.**
The following read-only Python check rebuilt the formulas above from
`alpha`, `beta` on all auxiliary triangles and compared them with the adapter's
assembled sparse `T` (including checking all cross-macro blocks are zero):

```python
import sys, numpy as np
sys.path.insert(0, 'py')
from fvm_research.polygon_meshes import nonconvex_l_hanging_mesh, hanging_polygon_mesh, voronoi_mixed_mesh
from fvm_research.adapters.pf_rt_polygon_macro import PFRTPolygonMacroAdapter
from fvm_research.quadrature import cell_diameter

def formula_block(r, a, b, beta):
    p, q, rr, s = beta[0,0], beta[0,1], beta[1,0], beta[1,1]
    if r == 1:
        return np.array([[1,b,a],[0,s,q],[0,rr,p]])
    return np.array([
        [1, b, b*b, a, a*b, a*a],
        [0, s, 2*b*s, q, a*s+b*q, 2*a*q],
        [0, 0, s*s, 0, q*s, q*q],
        [0, rr, 2*b*rr, p, a*rr+b*p, 2*a*p],
        [0, 0, 2*rr*s, 0, p*s+q*rr, 2*p*q],
        [0, 0, rr*rr, 0, p*rr, p*p],
    ])

for name, mesh in [('nonconvex_l_hanging', nonconvex_l_hanging_mesh()),
                   ('hanging(level=2)', hanging_polygon_mesh(2)),
                   ('voronoi_mixed(level=1)', voronoi_mixed_mesh(1))]:
    for r in (1, 2):
        ad = PFRTPolygonMacroAdapter(degree=r)
        aux = ad.auxiliary(mesh)
        T = aux['T'].toarray()
        geom = ad.fine._mesh_geom(aux['mesh'])
        np_ = ad.fine._reference()['nq']
        err = 0.0
        for fid, cid in enumerate(aux['fine_to_macro']):
            Vc = mesh.vertices[list(mesh.cells[cid])]
            c = Vc.mean(axis=0); h = cell_diameter(Vc)
            cell = geom['cells'][fid]
            a = (cell['v0']-c)/h; beta = cell['J']/h
            B = formula_block(r, a[0], a[1], beta)
            blk = T[fid*np_:(fid+1)*np_, cid*np_:(cid+1)*np_]
            err = max(err, float(np.max(np.abs(B - blk))))
            for cid2 in range(mesh.n_cells):
                if cid2 != cid:
                    err = max(err, float(np.max(np.abs(T[fid*np_:(fid+1)*np_, cid2*np_:(cid2+1)*np_]))))
        print(f'{name:24s} r={r} cells={mesh.n_cells:4d} aux_tri={aux["mesh"].n_cells:4d} max|T_formula-T_adapter|={err:.2e}')
```

Observed output:

```text
nonconvex_l_hanging      r=1 cells=   3 aux_tri=   9 max|T_formula-T_adapter|=0.00e+00
nonconvex_l_hanging      r=2 cells=   3 aux_tri=   9 max|T_formula-T_adapter|=0.00e+00
hanging(level=2)         r=1 cells= 160 aux_tri= 328 max|T_formula-T_adapter|=0.00e+00
hanging(level=2)         r=2 cells= 160 aux_tri= 328 max|T_formula-T_adapter|=0.00e+00
voronoi_mixed(level=1)   r=1 cells=  36 aux_tri= 122 max|T_formula-T_adapter|=0.00e+00
voronoi_mixed(level=1)   r=2 cells=  36 aux_tri= 122 max|T_formula-T_adapter|=0.00e+00
```

This is an implementation-alignment audit, not a Lean proof of the adapter
code; the Lean theorems take the block parameters and geometric hypotheses as
inputs.  (During development this check caught a coefficient error in the
initial `r=2` formula, which is why the mutation target below is meaningful.)

**Adapter correspondence (exact locations):**

- `py/fvm_research/adapters/pf_rt_polygon_macro.py`: pressure centroids/scales
  lines 178–184; `T` sparse assembly lines 213–237 (rows `fine_cid * nq + i`,
  columns `macro_cid * nq + j`, entries from `_poly_pow`/`_poly_mul` of
  `px`, `py`); `B = fctx["B"] @ T` line 265; `f_r = T.T @ fctx["f_r"]` line 266;
  `B_f = B[fctx["free"], :]` line 268; `W_ff` in the KKT block lines 271–284.
- `probe/energy/divmatch-rt/probe.py`: `_q_monomials` lines 131–137 (basis
  order).
- `research/energy/candidates/pf-rt-polygon-macro/spec.md`: §4 lines 75–106
  (macro pressure `P_r`, `T`, `B_macro = B_fine T`, `f_macro = Tᵀ f_fine`);
  §5 lines 108–121 (generalized Schur, SPD/kernel diagnostics).

## 4. Verification evidence

### 4.1 `lake build`

Command:

```bash
lake build HOFVM.PFRTPolygonMacro.MacroPressureSchur
```

Result (exit code 0): `[3138/3138] Built HOFVM.PFRTPolygonMacro.MacroPressureSchur (55s)`
and `Build completed successfully (3138 jobs).`  The only warning is the
benign module-system notice for the Mathlib import:
`warning: HOFVM/PFRTPolygonMacro/MacroPressureSchur.lean: imports Mathlib.Logic.Equiv.Fin.Basic from package mathlib, which is designed for use with the module system; consider adding module to the start of this file`.

Explicit `#print axioms` lines emitted by the build (lines 555–566 of the
module; all 12 are exactly `[propext, Classical.choice, Quot.sound]`):

```text
'HOFVM.PFRTPolygonMacro.congruence_quadPosDef' depends on axioms: [propext, Classical.choice, Quot.sound]
'HOFVM.PFRTPolygonMacro.congruence_mulVec_eq_zero_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
'HOFVM.PFRTPolygonMacro.schur_macro_eq_congruence' depends on axioms: [propext, Classical.choice, Quot.sound]
'HOFVM.PFRTPolygonMacro.macro_schur_quadPosDef' depends on axioms: [propext, Classical.choice, Quot.sound]
'HOFVM.PFRTPolygonMacro.macro_schur_kernel_trivial' depends on axioms: [propext, Classical.choice, Quot.sound]
'HOFVM.PFRTPolygonMacro.macro_reduced_equation' depends on axioms: [propext, Classical.choice, Quot.sound]
'HOFVM.PFRTPolygonMacro.macroPressureTransfer_mulVec_injective' depends on axioms: [propext, Classical.choice, Quot.sound]
'HOFVM.PFRTPolygonMacro.macro_blockTransfer_schur_quadPosDef' depends on axioms: [propext, Classical.choice, Quot.sound]
'HOFVM.PFRTPolygonMacro.transferBlockRT1_injective' depends on axioms: [propext, Classical.choice, Quot.sound]
'HOFVM.PFRTPolygonMacro.transferBlockRT2_injective' depends on axioms: [propext, Classical.choice, Quot.sound]
'HOFVM.PFRTPolygonMacro.macroPressureTransfer_RT1_injective' depends on axioms: [propext, Classical.choice, Quot.sound]
'HOFVM.PFRTPolygonMacro.macroPressureTransfer_RT2_injective' depends on axioms: [propext, Classical.choice, Quot.sound]
```

### 4.2 `lean_verify.py check` (placeholders + dynamic axiom sweep)

Command:

```bash
python3 scripts/lean_verify.py check HOFVM/PFRTPolygonMacro/MacroPressureSchur.lean
```

Observed output (final module, exit code 0):

```text
== HOFVM Lean Verification Report (Gemini) ==
  Overall status       : PASS (66.89s)
  Files audited        : 1
  Placeholders/axioms  : 0
  #print axioms sweep  : 20 theorems checked, 0 failures
  Theorems             : 20 total (20 unconditional, 0 conditional)
  Cross-file orphans   : 20 (theorems not referenced outside own file)

[i] theorem-tree.md sync: files=167, missing_files=[], unmatched=['fvm_convergence_l2_of_mean', 'fvm_end_to_end_energy', 'fvm_end_to_end_energy_order2', 'hofvm_energy_convergence', 'integral_pow', 'tendsto_zero']
```

The `theorem-tree.md sync` line's `unmatched` identifiers
(`fvm_convergence_l2_of_mean`, `fvm_end_to_end_energy`, …) are pre-existing
documentation tokens unrelated to this module; `missing_files=[]`.  We did not
edit `docs/theorem-tree.md`.

### 4.3 Mutation tests

**Primary mutation (statement-falsifying constant change; KILLED).**

Command:

```bash
python3 scripts/lean_verify.py mutate \
  --file HOFVM/PFRTPolygonMacro/MacroPressureSchur.lean \
  --find "p * s + q * r" --replace "p * s - q * r"
```

The pattern's first occurrence is the `(ξη)` coefficient of the `r=2` local
block (`transferBlockRT2`, line 433).  Result:

```text
MUTATION KILLED (expected failure on broken claim): HOFVM/PFRTPolygonMacro/MacroPressureSchur.lean
  /Users/jage/AI/hofvm/tmpgc76i8fb.lean:458:6: error: ring failed, ring expressions not equal
  a b p q r s : ℝ
  hd : p * s - q * r ≠ 0
  ...
  h2 : c 2 * s ^ 2 + c 4 * s * q + c 5 * q ^ 2 = 0
```

The proof fails at the `linear_combination` certificate for `c₂ = 0` because the
mutated `ξη` row no longer satisfies the homogeneous-quadratic identities.  The
mutated statement is also genuinely false: for the mutated block,
`det = (p*s - q*r)² (p²s² - 4pqrs - q²r²)`; choosing
`a = b = 0`, `p = q = r = 1`, `s = 2 + √5` gives `p*s - q*r = 1 + √5 ≠ 0` while
`p²s² - 4pqrs - q²r² = 0`, so the mutated block is singular (verified with
`sympy`: `det = 0`), contradicting the injectivity conclusion.  Thus this
mutation breaks both the statement and the proof.

**Note on the first attempted mutation (honest record).**

- `python3 scripts/lean_verify.py mutate --find "2 * a * q" --replace "2 * a * s"`
  was first attempted concurrently with `lean_verify.py check`; it hit the
  script's internal `timeout=120` because Lean startup on this host is ~57 s and
  disk I/O was contended (the script raised `subprocess.TimeoutExpired`; not a
  surviving mutant).
- Re-run alone, that mutation **survived**: `MUTATION SURVIVED (WARNING: assertion
  did not turn red!)`.  This is mathematically informative: the `2*a*q` entry is
  the `η`-coefficient of `x²` in row 1; the quadratic rows 2, 4, 5 already force
  `c₂ = c₄ = c₅ = 0` and the determinant remains `(p*s - q*r)⁴`, so the mutated
  theorem is still true and the proof (which only uses row 1 after `c₅ = 0`) still
  closes.  We therefore switched to the quadratic-row coefficient mutation above,
  which is a real statement-breaker.

## 5. Dependencies and reuse

- `HOFVM/PFRTPolygonMacro/MacroPressureSchur.lean` imports
  `HOFVM.PFRTTri.KktAlgebra` (one-directional; no cycle) and reuses
  `QuadPosDef`, `schur`, `schur_quadPosDef`, `QuadPosDef.mulVec_eq_zero`.
- The congruence SPD step generalizes the inline `QuadPosDef (Fᵀ * W * F)` argument
  in `HOFVM/PFRTTri/ReferenceReducedKKT.lean` (`reduced_kkt_bijective`), now as a
  reusable named theorem with the macro transfer notation `T`.
- The block transfer is the fibered (owner-dependent) rectangular-block analogue
  of `blockDiagRect`/`blockDiagRect_mulVec_injective` in
  `HOFVM/PFRTTri/ReferenceGlobalBlockAssembly.lean`; we did not import that large
  file, to keep the module's dependency footprint small.
- `HOFVM.lean` was not modified; the module builds directly via
  `lake build HOFVM.PFRTPolygonMacro.MacroPressureSchur` (Lake picks up the
  submodule under the `HOFVM` library).

## 6. Remaining proof obligations (honest gap list)

1. **`W_ff` (or `W`) SPD:** assumed as `hW : QuadPosDef W`; not linked here to
   the actual auxiliary RT mass matrices (`W` is the canonical sum of affine
   Piola RT mass matrices in the adapter).  Existing `PFRTTri` SPD results are
   for reference/triangular settings and have not been replayed on the
   ear-clipping auxiliary mesh.
2. **`B_f` full column rank:** assumed as `hB : Injective B_fine.mulVec`; a
   proof from the auxiliary RT constraint matrix and pressure mass/Gram map is
   open for this macro assembly (especially after free-row restriction and under
   pure-Neumann gauge).
3. **Geometry → block hypotheses:** `owner` surjectivity (each polygon produces
   at least one ear-clipping triangle; true because `len(triangles) = len(v)-2 ≥ 1`)
   and `det J_τ ≠ 0`, `h_K ≠ 0` are Python-verified geometric facts / assumptions
   in Lean, not formalized from the ear-clipping algorithm.  For `r ≥ 3`, only the
   abstract local-block injectivity hypothesis is available (the concrete block
   formulas are provided for `r=1,2`).
4. **Boundary conditions / gauge:** spec §5's Neumann elimination (`W_ff`, `B_f`),
   mixed partitions, and pure-Neumann zero-mean gauge are modeled only through
   the abstract SPD `W`/injective `B`; gauge algebra is not connected to this
   module.
5. **No convergence claim:** the local RT/Piola approximation, consistency,
   coercivity, discrete error equation, and `H¹`/`L²` rates remain unproved for
   the macro format.  In the SM-VFVM-style spine
   `R → S_local/linear/flux → SPD → coercivity → error → H1 → L2`, this module
   only supplies an algebraic/reduced-SPD node (fine SPD ⇒ macro SPD with
   trivial kernel under injective transfer) plus the assembly/projection
   identities; it does not supply coercivity, approximation, or error estimates.
6. **Full KKT matrix:** not SPD (spec §5); only the generalized pressure Schur
   complement is addressed.  KKT bijectivity for the macro block system is not
   proved here (it would follow algebraically from `W_ff` SPD + `B_f` injective +
   `T` injective, but that combination is not packaged as a separate Lean
   theorem in this module).

## 7. Suggested integration (for Lead)

- Add the module to `docs/theorem-tree.md` / `docs/assumption-ledger.md` under
  the `pf-rt-polygon-macro` spine with the assumptions listed in §2/§6, and to
  the proof-obligation manifest if appropriate.  We did not edit those files
  (out of our write scope).
- Consider importing `HOFVM.PFRTPolygonMacro.MacroPressureSchur` in `HOFVM.lean`
  only after reviewing build-time impact (~55 s incremental on this host).
