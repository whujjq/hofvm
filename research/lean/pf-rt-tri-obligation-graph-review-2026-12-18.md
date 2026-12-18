# Independent review: pf-rt-tri proof-obligation graph and theorem tree

- Date: 2026-12-18
- Scope: `research/lean/pf-rt-tri-proof-obligations.json`, `research/lean/pf-rt-tri-obligation-report.md`,
  `scripts/proof_obligation_tool.py`, `docs/figures/pf-rt-tri-imports.json`,
  `docs/figures/pf-rt-tri-global-coupled-decl-deps.json`,
  `research/lean/pf-rt-tri-closure-gap-audit-2026-12-18.md`, `docs/theorem-tree.md`,
  `docs/assumption-ledger.md`, tail/head of `docs/agent-handoff.md`, and the current
  `ReferenceDiscreteErrorEquation.lean`, `ReferenceMixedConvergenceInterface.lean`,
  `ReferenceInterpolationResidual.lean`, `ReferenceGlobalContinuityFirstLevelRT1.lean`,
  `ReferencePressureProjectionLebesgue.lean`.
- Workspace state reviewed: HEAD `b806245` plus uncommitted `HOFVM.lean` and three untracked Lean
  files (`ReferenceInterpolationResidual`, `ReferenceGlobalContinuityFirstLevelRT1`,
  `ReferencePressureProjectionLebesgue`). No Lean or other documentation file was edited by this
  review. No `lake build`/gate was run here; the three untracked files are therefore *unverified*
  from this review's point of view.

## 0. Verdict

The graph is **structurally valid but semantically mis-wired for P3/P4**. In the current manifest,
the minimal root-to-`L_P3` subgraph contains only **6 of 23 edges** and excludes the format root,
the mesh root, SPD, KKT, and boundary nodes. It is not "too connected" for convergence; it is
under-connected where convergence is concerned and over-fragmented as a spec-quality ledger.

Consequences:

1. The manifest currently says (by graph reachability) that `L_P3` can be reached from `R_model`
   and `R_spec` alone. A convergence theorem for the actual discrete scheme also depends on
   `R_format`, `R_mesh`, `I_W`/`L_SPD`, `I_K`/`L_P2`, `I_boundary`/`L_B`, and the global assembly.
2. The recent `open -> partial` transitions are **not all honest**:
   - `E_error_P3` was changed to `partial` on the strength of the abstract interface, but that
     interface *assumes* `StabilityEstimate`, `ApproximationEstimate`, `ResidualConsistency`,
     `MixedErrorEquation`, and `IsometricSubEmbedding`. It discharges none of the concrete P3
     acceptance criteria. This transition is not justified; revert it to `open` or explicitly mark
     it as "template only; 0/3 concrete acceptance".
   - `E_interp_error` was changed to `partial` before any interpolation-specific residual existed;
     the generic algebraic error equation does not use `I_interp`. The untracked
     `ReferenceInterpolationResidual.lean` now supplies a *reference-cell* algebraic instantiating
     theorem, so the transition becomes defensible only after that file is committed/verified and
     the manifest states the restricted scope. Even then it is not a global consistency result.
   - `L_P3` may remain `partial` only as "support artifacts exist"; its three acceptance items are
     not discharged at global level. Do not describe it as progress toward a proved root.
3. `L_P4` is still `partial` with no Lean theorem; "zero tuning parameters" cannot be partially
   proved before a global format exists. It should be `open` until the frozen global format is
   audited. Also note the label collision: `L_P3` is titled "P3/P4" while `L_P4` is specifically the
   zero-tuning obligation. Rename `L_P3` to P3/P4-convergence only if that matches the locked
   terminology; as written the report conflates convergence order with P4 zero-tuning.
4. The abstract interface is a **conditional triangle-inequality template**, not a convergence
   theorem: it is stated for a single `h` and `k`, has no mesh sequence, no `h -> 0` limit, and
   takes the three analytic estimates as hypotheses. It must not be cited as P3/P4 progress beyond
   "interface defined".

## 1. Current graph vs the minimal L_P3 subgraph

Manifest facts (`python3 scripts/proof_obligation_tool.py validate`):

- 21 nodes: 4 roots, 9 intermediates, 8 leaves.
- Node status: 2 proved (`I_P1b`, `L_P1b`), 1 assumption (`R_model`), 18 partial.
- 23 edges: 2 proved, 21 partial, 0 open.
- Graph is acyclic and every leaf is reachable from some root; this is a structural check only.

Computed ancestors of `L_P3` in the current graph:

```
roots:        R_model, R_spec
intermediates: I_global, I_interp, I_error
leaf:         L_P3
edges (6):    E_Rmodel_interp  (R_model -> I_interp)
              E_Rmodel_error   (R_model -> I_error)
              E_Rspec_global   (R_spec  -> I_global)
              E_interp_error   (I_interp -> I_error)
              E_global_error   (I_global -> I_error)
              E_error_P3       (I_error -> L_P3)
```

The other **17 of 23 edges** are outside the current L_P3 path:
`E_Rformat_P1b`, `E_Rformat_W`, `E_Rformat_K`, `E_Rmesh_incidence`, `E_Rspec_boundary`,
`E_P1b_leaf`, `E_W_leaf`, `E_K_leaf`, `E_global_P2`, `E_global_P5`, `E_incidence_P5`,
`E_boundary_P2`, `E_boundary_P5`, `E_Rformat_P4`, `E_P5_leaf`, `E_boundary_leaf_B`,
`E_P1b_leaf_L`.

Leaves outside the current L_P3 ancestry: `L_P1b`, `L_SPD`, `L_P2`, `L_P4`, `L_B`, `L_L`, `L_P5`.
Classification against the locked spec:

| Leaf | Needed to state/prove the convergence theorem? | Classification |
|---|---|---|
| `L_P1b` | It supplies moment/DOF definitions and real moment functionals used by interpolation. It is a definitional/support chain, not an independent analytic hypothesis. | support/definition |
| `L_SPD` | **Yes for a stability proof**: W SPD/coercivity on the actual free flux space, with an h-independent lower bound. | genuine mathematical dependency, but currently disconnected from `L_P3` |
| `L_P2` | **Yes for mixed stability/solvability**: global constraint injectivity/Schur SPD or equivalent inf-sup, including boundary rows. | genuine mathematical dependency, but currently disconnected from `L_P3` (and also from `L_SPD`) |
| `L_P3` | The target itself. | target leaf |
| `L_P4` | No logical dependency of the error estimate; it is a locked-spec design/quality constraint. The h-independence of constants belongs to the stability/consistency estimates. | spec quality gate |
| `L_B` | **Yes for the declared all-boundary theorem** (Dirichlet/Neumann/mixed/pure-Neumann rows, gauge, RHS shift). For a deliberately narrowed Dirichlet-only theorem it is not needed. | genuine for the locked scope; boundary rows also needed inside `I_global`/`I_error` |
| `L_L` | Not needed for an abstract algebraic convergence theorem once the operators are defined; it is the physical Piola/face-moment bridge required by the spec. | spec quality / physical interpretation |
| `L_P5` | Not needed for the algebraic error-order theorem; it is global physical conservation/all-moment gluing and final spec closure. It also overlaps `L_L`. | spec quality / final closure |

So the answer to "too broad?" is nuanced: **for `L_P3`, the graph is not over-connected — it is
missing essential edges. For the spec-quality side it is too broad and flat**, mixing theorem
dependencies, local implementation evidence, physical bridges, and zero-tuning audits in one
undifferentiated DAG. In particular, `L_P5` and `L_L` split the same physical-bridge acceptance
into two sinks without an edge `L_L -> L_P5`; `L_P2` has three incoming edges but no incoming
`L_SPD`/`I_W` edge despite global KKT requiring W SPD; `L_P4` is not a proof-dependent leaf at all.

## 2. Which subproblems are genuinely required?

For the actual `pf-rt-tri` convergence theorem, the genuine mathematical dependency groups are:

1. **Format/DOF/operator definition** (`R_format`, `I_P1b` support): RT spaces, face/interior DOFs,
   mass `W`, constraint/divergence `B`, load, assembly. This is needed to *state* the scheme;
   the long moment-chain file family is implementation/support, not a separate analytic theorem.
2. **Mesh and boundary family** (`R_mesh`, `R_spec`, `I_boundary`, `L_B`): finite mesh/incidence,
   orientation signs, shared-face all-moment gluing, the declared boundary partition, data lifts,
   pure-Neumann gauge/compatibility. This is required for a theorem over the declared families and
   for all four boundary classes; it is not optional machinery.
3. **Global interpolation and pressure projection** (`I_interp`): actual canonical RT flux
   interpolation and P_r pressure projection/L2 projection, single-valued global piecing,
   affine/Piola pullback, commuting divergence, and approximation estimates. The reference-cell
   pieces and the polynomial L2 bridge are partial ingredients; they are not the global operator.
4. **Discrete solution and error equation** (`I_error`, `I_global`): the actual global KKT/weak
   solution with boundary/continuity RHS shifts, and the error equation
   `a_h(e_q, v) + b_h(v, e_p) = R_flux(v)`, `b_h(e_q, chi) = R_pressure(chi)`.
   The current `ReferenceDiscreteErrorEquation.lean` proves the exact *algebraic* identity
   (`kkt_error_equation_gen`, and the block-diagonal RT1/RT2 source-RHS versions); it does not
   supply the physical global scheme or analytic residual bounds.
5. **Stability**: global W SPD/coercivity and stacked constraint injectivity/global inf-sup or
   Schur SPD with an h-independent constant, for the actual assembled boundary operator. This is
   a genuine prerequisite to pass from residual to error; it requires `I_W`/`L_SPD`,
   `I_K`/`L_P2`, `I_global`, and boundary rows. It is currently not an edge into `L_P3`.
6. **Consistency and approximation estimates**: `FluxApproxEstimate`/`PressureApproxEstimate` at
   declared order `r+1`, and `ResidualConsistency` bounds for load/divergence/boundary/quadrature
   residuals, with h-independent constants. Genuine analytic dependencies; the interface merely
   states them as parameters.
7. **Mesh-family convergence / root theorem**: declared `h_n -> 0`, shape regularity, solution
   regularity, explicit data assumptions, r=1/r=2 named root theorems with declared norms and
   orders, no LP assumption. This is the actual P3/P4 theorem; it does not exist yet.

Extra/quality or support obligations:

- `L_P4` zero-tuning audit: a spec requirement, not a mathematical dependency of the error bound.
- `L_L`/`L_P5` physical bridge and global physical conservation: spec-quality/interpretation and
  final closure, not part of the algebraic convergence estimate once the operators are defined.
- `I_incidence` and its depth-1/2 conservation/witness family: local dyadic geometry support. It does
  not unlock global assembly or the root theorem, and further depth-n/witness variants should be
  frozen unless a root-level lemma actually imports them.
- Reference-cell Taylor/dyadic/finite-patch convergence diagnostics and local mixed-boundary masks:
  useful estimate ingredients and sign checks, but not independent root obligations.
- `ReferenceInterpolationResidual.lean` and `ReferenceGlobalContinuityFirstLevelRT1.lean`: concrete
  local algebraic instances; they are evidence under `I_interp`/`I_global`, not new mathematical
  dependencies. Note that `ReferenceInterpolationResidual` uses arbitrary `fFlux`/`f` and arbitrary
  exact `q`/`p`; it does not impose the PDE relation `div q = f` or `f = ...`, so its "residual" is
  not the consistency residual of an exact solution. It proves the algebraic substitution, not
  analytic consistency.
- `ReferenceMixedConvergenceInterface.lean`: an interface/template whose hypotheses are the hard
  estimates; it is not a subproblem solved and should not count as P3 progress.

## 3. Missing or mis-ordered edges

### Concrete missing edges

1. **`R_format -> I_interp` and `R_mesh -> I_interp` are absent.** Actual RT/P interpolation and
   pressure projection depend on the RT space/DOF definition and the mesh/affine map. The current
   `I_interp` has only `E_Rmodel_interp` as an incoming edge; `R_format` and `R_mesh` are not
   ancestors of `I_interp` at all. Also consider `I_P1b -> I_interp` (real moment functionals).
2. **`I_W -> I_global` / `I_K -> I_global` or a new stability node is absent.** The global coupled
   KKT requires W SPD and stacked constraint injectivity; `I_global` currently has only
   `R_spec -> I_global`. Similarly `L_P2` receives no edge from `L_SPD`/`I_W`, even though KKT
   bijectivity requires both.
3. **`I_boundary -> I_global` and `I_boundary -> I_error` are absent.** Boundary rows, data lifts,
   weak-Dirichlet load, and pure-Neumann gauge are needed for the actual global scheme and its RHS
   shift. `I_boundary` currently feeds only `L_P2` and `L_P5`/`L_B`, not the global solution or
   error equation.
4. **`I_interp -> L_P3` (approximation) and a stability node -> `L_P3` are absent.** `L_P3` has
   only `E_error_P3` from `I_error`, yet its acceptance includes interpolation/projection and an
   h-independent stability estimate. As drawn, one could mark `L_P3` proved with neither the
   approximation estimate nor the stability estimate connected.
5. **`R_mesh` has no path to `L_P3`.** A convergence theorem over a mesh family requires shape
   regularity/`h_n -> 0`; the current graph reaches `L_P3` without the mesh root.
6. **`L_L -> L_P5` (or a merged physical-bridge node) is absent.** `L_P5` can currently be reached
   without the Piola/face-moment physical bridge `L_L`, although its acceptance assumes physical
   flux/pressure consistency.
7. **`I_global -> L_SPD` or `R_mesh -> I_W`/`L_SPD` is absent.** `L_SPD` acceptance is a *global*
   physical W SPD/coercivity result, but the graph reaches it only from `I_W`/`R_format`; the
   global assembly and physical geometry never enter that path.
8. **`I_P1b`/`R_format` should feed `I_interp`/`I_error` explicitly**, not only `L_L`. The P1b
   moment chain is used by the actual interpolation and residual definitions.

### Mis-ordered or over-weak edges

- **`E_interp_error` (`I_interp -> I_error`)**: the direction is defensible for instantiating a
  concrete residual from an interpolant, but the generic algebraic error equation does **not**
  depend on interpolation. Split it into:
  (a) `I_interp -> concrete interpolation residual` (reference-cell instantiation is now in the
  untracked `ReferenceInterpolationResidual.lean`; global residual still open), and
  (b) `I_interp -> L_P3` for approximation. The current acceptance text `"error equation"` is too
  weak and has been used to justify a `partial` transition prematurely.
- **`E_global_error` (`I_global -> I_error`)**: direction is correct, but the current
  `ReferenceDiscreteErrorEquation` global instances are block-diagonal RT1/RT2 source RHS systems
  without shared-face continuity or boundary/continuity RHS shifts. The edge should also depend on
  `I_boundary` and the global constraint/continuity assembly, and its acceptance should name the
  concrete global KKT error equation, not just "concrete scheme error equation".
- **`E_error_P3` (`I_error -> L_P3`)**: insufficient as the sole incoming acceptance edge. Add
  approximation (`I_interp`) and stability (`L_SPD`, `L_P2`, boundary) inputs, and state the root
  theorem explicitly. The current "abstract mixed convergence interface 已证" wording in `next` is
  misleading: the theorem is conditional on exactly the missing estimates.
- **`I_error` node description**: it should distinguish
  - done: algebraic exact error equation for arbitrary KKT, including block-diagonal RT1/RT2 source
    RHS instances;
  - open: actual physical global scheme with boundary/continuity RHS shift, global interpolation
    residual, analytic consistency/approximation, h-independent stability.
  The current one-line description blurs these levels and omits that the algebraic identity is not
  an analytic error equation.
- **`L_P3` title/scope**: the title "P3/P4：离散误差阶与根收敛" and `L_P4` "P4：零调优参数" conflict
  with the locked P4 terminology. Clarify whether `L_P3` is the P3 convergence-order leaf and
  `L_P4` is the zero-tuning leaf; do not let the combined title imply P4 convergence is discharged
  by the error estimate.
- **`E_Rformat_P4`**: zero-tuning depends on the complete global format (including boundary and
  constants in assembly), so it should depend on the frozen global format/mesh, not solely on the
  reference-cell format root.

### Recommended corrected minimal subgraph for the convergence root

A corrected DAG should separate proof-critical edges from quality gates. One adequate minimal shape:

```
R_format, R_mesh, R_model, R_spec, I_boundary
        |
        v
I_format_global  (mesh/incidence + DOF space + signed all-moment gluing
                  + physical W/B/load + boundary rows; split per boundary class)
   |        |                         |
   v        v                         v
I_interp   I_stability             I_error_concrete
(RT/P       (L_SPD + L_P2 +       (I_format_global + I_interp
 global      global C rank +        + I_boundary + R_model;
 operators)  h-independent          boundary/continuity RHS shift;
 + approx)   coercivity/inf-sup)    actual error equation)
   |              |                   |
   +--------------+-------------------+
                  v
                L_P3  (named r=1/r=2 root theorem;
                       mesh family h_n -> 0; no LP; no tuning)
```

Quality/spec leaves outside this proof-critical subgraph: `L_P4` (zero-tuning audit after the
global format is frozen), `L_L`/`L_P5` (physical bridge and global conservation; `L_L -> L_P5`),
and `L_B` (boundary completeness; its rows should also appear inside `I_format_global`). Keep them
in the spec ledger but do not require them as separate graph leaves purely to call the algebraic
error bound "P3 proved".

## 4. Tool and manifest honesty after the new files

`python3 scripts/proof_obligation_tool.py validate` reports `VALID`, but the tool only checks:
duplicate IDs, valid kinds/status values, edge endpoints/status, acyclicity, and generic reachability
from *some* root. It does **not** check:

- that a leaf has all semantically required roots/intermediate inputs (this is why the missing
  `R_mesh -> L_P3`, `I_W/I_K -> L_P3`, and `I_boundary -> I_error` edges are invisible to
  `validate`);
- that files named in `lean_files` exist, or that `next`/acceptance text is current;
- that a node's status matches its acceptance evidence, or that `proved` edges are actually
  theorem-backed;
- that the Markdown report is in sync with the JSON;
- that `priority` follows the current critical path. `next` currently puts P2/P5 edges
  (`E_Rspec_global`, `E_global_P2`, `E_global_P5`, `E_P5_leaf`, ...) ahead of `E_error_P3` by
  static priority, which is not the critical convergence path.

The generated Markdown report also omits all intermediate-node descriptions (it prints roots and
leaves, then links; the intermediate nodes' context is only visible in the JSON). The heading
"Links (highest priority first)" sorts by status first (`proved` last) and priority second, which
does not mean priority-first in the ordinary sense. These are tool/report limitations, not proof
errors, but they make the report easy to over-read.

### Specific status checks

- **`E_error_P3` open -> partial: not justified.** `mixed_declared_order_error`
  (`ReferenceMixedConvergenceInterface.lean:234`) takes `StabilityEstimate`,
  `ApproximationEstimate`, `ResidualConsistency`, `MixedErrorEquation`, and
  `IsometricSubEmbedding` as hypotheses. `MixedResidualStability`
  (`ReferenceMixedConvergenceInterface.lean:205`) quantifies over residuals with an explicit
  `h^k * D` bound; `MixedErrorEquation` (`:174`) and `ResidualConsistency` (`:185`) are the
  analytic inputs. It is a conditional composition, not a proof of any concrete `pf-rt-tri`
  estimate. It has no mesh family, no `h_n -> 0`, and no `tendsto`; it is a fixed-mesh a-priori
  template. Revert this edge to `open`, or retain `partial` only with an explicit
  `status_note: "template only; 0/3 concrete acceptance discharged"` and do not count it in the
  next queue.
- **`E_interp_error` open -> partial: only conditionally justifiable.** At HEAD, the algebraic
  equation in `ReferenceDiscreteErrorEquation.lean` is generic and does not use interpolation;
  therefore the transition was premature. The untracked `ReferenceInterpolationResidual.lean` now
  proves reference-cell RT1/RT2 algebraic instantiations using the interpolation/projection pairs
  (`referenceRT1_interpolation_error_equation`, line 188; RT2 line 368), but it is uncommitted, not
  in the theorem tree/gate, and uses arbitrary exact `q,p` and arbitrary source `f`; it does not
  derive the PDE consistency residual. If committed and verified, state the edge as
  "reference-cell algebraic residual done; global analytic residual open".
- **`L_P3` open -> partial: acceptable only as scaffolding.** The node description already says
  the concrete global stability/approximation/consistency instances and root theorem are not
  proved, which is honest. But the node's acceptance includes "真实插值/压力投影" and "离散误差方程
  与 h 无关稳定估计"; only reference-cell interpolation/projection and an algebraic error equation
  exist, and none of the three leaf acceptance items is globally discharged. Keep the caveat and
  do not report "P3/P4 progress" as if the analytic gap shrank.
- **`L_P4`**: no Lean theorem and no transition; still `partial` with only a spec path hint. For
  an audit obligation, `partial` is inflated. Set it to `open` until the global format is frozen
  and the no-parameter audit is stated as a Lean theorem/property.
- **New untracked files are not reflected in the manifest/report**: `I_global`/`E_global_P2` still
  say only two-cell RT1/RT2 instances, while `ReferenceGlobalContinuityFirstLevelRT1` proves a
  four-cell first-level RT1 all-six-face-moment continuity matrix injective and `firstLevelRT1`
  KKT bijective/exists-unique (lines 230, 262, 275). `E_Rmodel_interp` still lists "Lebesgue
  bridge" as missing, while `ReferencePressureProjectionLebesgue` proves the reference polynomial
  L2 bridge (`referenceL2Pairing_eq_triIntegralR`, line 98) and L2 normal equations (line 143).
  These are real advances but are uncommitted, un-gated here, and scoped to reference/first-level
  instances; update manifest only after commit/gate and with explicit scope. In particular,
  `ReferenceGlobalContinuityFirstLevelRT1` uses reference constant mass `rt1MassMatrix 1 0 1` and
  no physical Piola/boundary assembly, so it does not close global physical W/B.
- **Figure/data freshness**: `docs/figures/pf-rt-tri-imports.json` reports 125 modules / 237 edges
  but `HOFVM/PFRTTri/*.lean` now has 138 files; missing from the figure include
  `ReferenceDiscreteErrorEquation`, `ReferenceMixedConvergenceInterface`,
  `ReferenceGlobalContinuityRT1/RT2`, `ReferenceGlobalLoadAssembly`,
  `ReferenceInterpolationRT1/RT2`, `ReferencePhysicalLoad`, `ReferencePressureProjection`,
  `ReferenceRealMomentFunctional`, and the three untracked files. The global-coupled declaration
  figure has root `HOFVM.PFRTTri.global_coupled_kkt_exists_unique` only and predates the new
  continuity/error-equation declarations. Regenerate both after the next commit; do not use them as
  current dependency-completeness evidence.
- **Theorem tree/ledger/handoff**: they do not mention the three untracked files; the latest handoff
  gate claim (b806245) predates them. `HOFVM.lean` already imports them (dirty working tree), but
  no gate evidence covers them. Until committed and verified, they must not support any status
  upgrade.

## 5. Recommended priority order and explicit stopping criterion

### Priority order (critical path first)

1. **Global scheme/format node (highest priority).** Define a finite global mesh/face incidence
   with orientation signs and boundary predicate; global all-moment flux DOF space and signed
   shared-face gluing; assemble actual physical `W`, `B`, load, and boundary rows. Use the
   first-level four-cell RT1 instance as a concrete non-vacuity test only after extending it to
   all-moment RT2/general finite faces; do not add depth-3+ incidence or more local witnesses.
   This node must replace the block-diagonal/reference-only global assembly if the root theorem is
   to be scheme-level.
2. **Global interpolation/projection.** Finish the actual canonical global RT1/RT2 interpolation
   and P1/P2 pressure projection, single-valued global piecing, Piola pullback, commuting
   divergence, and reference/global L2 approximation estimates at the declared order. The
   reference polynomial Lebesgue bridge and reference-cell interpolation are inputs, not the
   global operator.
3. **Global KKT stability.** Connect `I_W`/`L_SPD`, `I_K`/`L_P2`, `I_global`, and `I_boundary` into
   an actual stability node: global W SPD/coercivity, stacked constraint injectivity/rank, Schur
   SPD or mixed inf-sup, with h-independent constants on the declared mesh family and boundary
   cases. This is the current missing link into `L_P3`.
4. **Concrete error equation and residual consistency.** Add boundary/continuity RHS shifts and
   the actual global KKT solution/error equation; prove residual consistency estimates from load/
   divergence/weak-Dirichlet/Neumann data. The algebraic identity is already present; do not
   re-prove it under a new name.
5. **Named P3/P4 root theorem.** State and prove `r=1` and `r=2` convergence roots for the
   declared mesh family `h_n -> 0`, exact norm choices, declared orders (`r+1`), and explicit
   solution/regularity assumptions, with no LP assumption and no tuning parameter. Then run
   gate/axiom/mutation/independent review and update tree/ledger/handoff.
6. **P4 zero-tuning and P5 physical closure.** After the global format is frozen, audit all
   parameters/constants; prove global all-moment physical conservation/boundary bridge (P5),
   merging `L_L` into the P5 chain rather than treating it as an unrelated sink. These are
   required for spec closure but must not block or be conflated with the convergence root.
7. **Housekeeping.** After each commit: regenerate both figure JSONs, update the obligation
   JSON/report with actual scope, add semantic validation for required dependency edges, and add a
   `status_note` for any conditional/template edge. Update handoff/theorem-tree/assumption-ledger
   for any new files.

### Explicit stopping criterion for calling P3/P4 unproved

Treat `P3`/`P4` as **not proved** unless all of the following hold; until then, keep `L_P3` at most
`partial` and do not write "convergence proved" in reports/handoffs:

1. A named global root theorem (for r=1 and r=2, or an explicitly documented scoped subset) exists
   for the actual assembled scheme on a declared global mesh family with `h_n -> 0` and explicit
   shape regularity, boundary class, and solution/data regularity hypotheses.
2. Its statement contains no LP hypothesis, no tuning parameter, and no assumption equivalent to
   the conclusion. In particular, `StabilityEstimate`, `ApproximationEstimate`,
   `ResidualConsistency`, `MixedErrorEquation`, and `IsometricSubEmbedding` are **not** passed as
   unproved binders; each must be discharged by a named theorem for the concrete scheme (or be an
   explicit, legitimate data/mesh-class hypothesis whose necessity is explained).
3. All concrete analytic pieces are discharged and linked in the DAG: global W SPD/coercivity,
   global constraint rank/Schur/inf-sup, actual global RT/P interpolation and pressure projection,
   approximation bounds at the declared order, actual discrete error equation, and residual
   consistency with h-independent constants.
4. The root theorem is verified by `lake build`, full gate with 0 placeholders/custom axioms,
   `#print axioms` only `[propext, Classical.choice, Quot.sound]`, mutation testing kills the
   conclusion, and independent review checks norm choices, constants, boundary semantics, and
   spec equivalence.
5. `L_P4` zero-tuning is proved as a property of the frozen global format (all constants/parameters
   geometry/material-derived, no empirical threshold/fit), not merely inferred from an empty
   parameter list in a numerical spec.
6. The obligation graph's semantic dependencies actually contain the format, mesh, SPD/KKT, and
   boundary paths into the root; `E_error_P3` is not marked `proved`, and the abstract
   `mixed_declared_order_error` template is not counted as a P3/P4 proof.

Any one of 1–6 failing means the honest status is: **P3/P4 open (at most partial scaffolding);
P5/global physical bridge open; final pf-rt-tri theorem not proved.**
