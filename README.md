# HOFVM: High-Order Conservative SPD Finite-Volume Schemes

This README is the English entry point for feasibility studies and implementation work. It records the target, the evidence-based route ranking, the canonical supporting materials, the numerical-test architecture, and the workflow for coordinating parallel research. The detailed proof and failure ledgers remain in their dedicated files; they are indexed below rather than copied here.

## 1. Research objective

Construct and verify a high-order finite-volume (FV) or finite-volume-element (FVE) method for elliptic diffusion that:

1. **Uses a genuine high-order solution mechanism.** Cell moments are one option, not a mandatory one. Any genuine added solution degrees of freedom or declared high-order mechanism may be used (cell/face/edge/flux/trace moments, RT/MFD/HHO unknowns, higher-degree spaces, or a justified high-order reconstruction). Information that exists only as post-processing or reconstruction scratch data does not satisfy this requirement. For a second-order baseline, linearity preservation plus stability and consistency may be used (LP is a sufficient diagnostic/tool, not a required hypothesis); a proved order above two needs the corresponding higher-order approximation and consistency.
2. **Is locally conservative in a declared control-volume sense.** Either (a) cell-centered: each interior face has one single-valued numerical flux with opposite outward signs in the two adjacent cell balances, or (b) dual-cell/vertex-centered: each dual control volume is in exact balance with shared face fluxes. In both cases boundary fluxes and source terms are included in the balance, and conservation must be structural rather than holding only at the computed solution.
3. **Has a symmetric positive energy/operator and a solvable, easy-to-solve system.** After essential Dirichlet data are imposed the matrix is SPD; for a pure Neumann problem it is positive semidefinite with exactly the constant solution mode as its kernel, subject to the usual compatibility condition. Solvability and ease of solution (symmetry, well-conditioned sparse/local system, static condensation where appropriate) are first-class goals.
4. **Has a proved high-order error estimate.** The target is at least third-order solution convergence in a predeclared norm, strictly above the second-order SM-VFVM reference. Polynomial degree and solution-error order must be reported separately.
5. **Does not rely on hand-tuned parameters.** No penalty parameters, stabilization amplitudes, weights, or empirical thresholds are allowed unless a strictly derived closed-form optimal/geometric estimate is given and proved; the default is zero tuning parameters. Every scaling must be fixed by the method, geometry, and coefficient data, or the candidate must be reported as not meeting this target.
6. **Treats general boundary partitions.** Dirichlet, Neumann, and mixed boundaries, including nonhomogeneous data, must be part of the method definition. Periodic tests are useful diagnostics but cannot be the only evidence.
7. **Connects formal proofs to the physical discrete operator.** Lean statements about a generic matrix identity do not complete the project until the actual finite-volume degrees of freedom, geometric maps, loads, boundary rows, and assembled matrix are connected to that identity.

The construction may start from an energy, a mixed weak form, a mimetic inner product, or a local reconstruction. A mixed derivation can still define an FVE method. Classification depends on the resulting cell balances and shared numerical flux, not on the derivation label.

The preferred energy contract is to state the complete discrete functional and its variables explicitly. For example, if `x` denotes solution DOFs and `y` denotes oriented face-difference variables, specify whether

```text
face_flux = dE/dy
residual  = dE/dx
matrix    = Hessian(E)
```

holds, and prove that the flux in this identity is the same single-valued flux used in the cell balances. If a valid FVE construction uses a different but consistent energy pairing, document it and compare it on its own terms; do not silently identify a mixed multiplier or cell residual with a physical face flux.

### Target scope

- **Meshes:** at least one shape-regular family of non-structured polygonal meshes in 2D. Structured Cartesian grids are diagnostic controls. 3D polyhedral generality is a later extension unless directly proved.
- **Boundary conditions:** Dirichlet, Neumann, mixed partitions, nonhomogeneous data, and pure-Neumann compatibility/kernel treatment. State exactly which subsets of the boundary carry each condition.
- **Diffusion tensor:** start with a clearly declared uniformly elliptic class. If the first result only covers constant isotropic or piecewise-constant coefficients, say so and extend one class at a time.
- **Polynomial degree and claimed order:** lock the degree, approximation space, error norm, and target rate before running convergence experiments.

## 2. Completion criteria

Report method validity and project-target attainment separately. A second-order or restricted method can be a useful `usable-in-scope` baseline while still failing the project target.

| Gate | Required definition/evidence | A red result means |
|---|---|---|
| **D0: high-order solution mechanism / added DOFs** | List independent DOFs and counts per cell/face or declare the high-order mechanism; prove the chosen DOFs/moments enter the assembled equations or energy; verify unisolvence for the claimed local space. Cell moments are optional. | Information is only reconstructed after solving, algebraically redundant, or cannot support the claimed degree |
| **P1: local conservation** | Declare cell-centered (one oriented interior-face flux, opposite signs in adjacent cell balances) or dual-cell/vertex-centered conservation; explicit one-sided boundary flux and complete source/boundary accounting; verify the balance identity for arbitrary DOFs | Flux cancellation holds only at the computed solution, the chosen control-volume notion is not met, or a boundary/load term is missing |
| **P2: SPD and kernel** | Symmetry of the actual operator; Dirichlet SPD; pure-Neumann PSD with exactly constants in the kernel; mesh-uniform stability lower bound in a stated reference norm | Hessian symmetry is mistaken for coercivity, a nonconstant null mode exists, or the lower bound decays under refinement |
| **P3: consistency and accuracy** | Separate polynomial reproduction, energy consistency, cell-balance residual, physical face-flux accuracy, load/boundary accuracy, and a proved solution-error estimate. Prefer a direct stability + approximation + consistency proof; linearity preservation is an optional consistency tool, not a required hypothesis. | Energy exactness or an observed slope alone is used to claim flux accuracy or a convergence theorem; an unproved LP/consistency binder is treated as proof |
| **P4: no tuning (hard rule)** | Enumerate all numerical constants; every constant must be a closed-form geometry/material/dimension quantity (or a proved optimal estimate); default is no parameter | A free penalty/stabilization/weight/threshold parameter remains, is selected empirically, or is not derived and proved |
| **B: boundary completeness** | Nonhomogeneous Dirichlet, Neumann, mixed boundary tests; pure-Neumann compatibility and constant kernel | Only periodic or only all-Dirichlet evidence exists |
| **L: formal/physical bridge** | Lean proves the actual scheme's conservation, kernel/stability, and selected consistency results; definitions match the locked numerical spec | The Lean result is only an abstract algebraic template with no physical mesh/DOF/assembly bridge |

Full completion requires all gates over the declared target scope, at least third-order solution convergence with a supporting error argument, a parameter audit, a completed Lean-to-operator bridge, and an independent literature comparison. Numerical evidence must not be reported as a general theorem.

### 2.1 Lean library separation and parameter-free policy (2026-12-16)

**Parameter-dependent and parameter-free methods are two separate directions and are
kept in separate Lean trees and contexts.**

- **Archived, parameter-dependent tree:** the former 67-module LS-recovery + penalty-SIPG
  proof tree (including `EndToEnd*`, `EnergyEndToEnd`, and its penalty parameters
  `ηs/η0/hbig/hηle/hηmin/C_grad`) was moved to
  [`archive/lean-penalty-sipg/`](archive/lean-penalty-sipg/README.md).  It is frozen,
  not built by `lake build`, not imported by the current library, and not cited as
  current proof, theorem-tree root, route score, or report evidence.  Its old theorem
  tree and assumption ledger are preserved there as `theorem-tree-legacy.md` and
  `assumption-ledger-legacy.md`.
- **Archived legacy tree:** the old `CMath/` tree (with `sorry` placeholders and legacy
  superconvergence claims) is moved to [`archive/lean-legacy/`](archive/lean-legacy/README.md).
  It is also frozen and not built.
- **Current parameter-free Lean library:** [`HOFVM/`](HOFVM/README.md) now contains only
  19 parameter-free modules (16 generic tools migrated after dependency cleaning + 3
  PFRTTri P0/P1 modules): abstract
  `EnergyInfSup`/`CoerciveInfSup` templates, boundary/global telescoping, energy Gram
  structure, moment-cancellation/reconstruction/recovery algebra, Taylor/Bramble–Hilbert
  approximation tools, and exact Gauss quadrature.  `lakefile.toml` defines only the
  `HOFVM` library; `HOFVM.lean` imports exactly these modules.
- **No scheme-level root theorem yet.** There is currently no Lean root theorem for a
  concrete parameter-free new scheme; the clean library only provides generic tools.
  The next Lean target is to define the chosen parameter-free scheme (cell moments are
  optional; any valid added solution DOFs/mechanism are allowed), prove its SPD/kernel/
  stability (or inf–sup), prove approximation and consistency/error equations, and
  derive the claimed convergence order directly **without linearity preservation as a
  hypothesis** (LP may be derived as a diagnostic/corollary).  No theorem statement in
  the current tree may contain a hand-tuned penalty, stabilization amplitude, weight,
  or empirical threshold.

## 3. Feasibility-ranked research directions

This is an initial work-order ranking, not a novelty ranking or a probability estimate. Detailed scoring and evidence paths are in [`research/energy/route-assessment.md`](research/energy/route-assessment.md). Re-score after exact patch evidence, then again after mesh-family and theorem evidence. A counterexample to a hard gate overrides a high score.

| Rank | Direction | Initial feasibility | Why it ranks here | Decisive first gate |
|---:|---|---|---|---|
| **1** | **High-order mechanism (cell moments optional, e.g. cell/face moments) + shared face/trace moments in a hybrid FVE/HHO energy** | Highest path to a valid high-order conservative SPD method | Cell polynomial DOFs are one option among valid added solution DOFs/mechanisms (cell moments are not mandatory); face DOFs give a natural common interface; local energy/reconstruction and static condensation have mature baselines. Standard HHO is not automatically the requested energy-gradient FVE and may use stabilization that misses P4. | Build one small non-structured patch and derive the numerical face flux from the same local energy used to assemble the symmetric operator; test mixed/nonhomogeneous boundary rows. |
| **2** | **Div-matched mixed RT/FVE** | High for a scoped usable FVE; medium-low for the full energy-gradient and general-boundary target | `divmatch-rt` established bounded structured triangle/quad results (`r=1/2`, weak all-Dirichlet plus homogeneous pure Neumann, abstract algebra assets). The new `pf-rt-tri` candidate extends the evidence to affine triangles triangulated from all three contract families, all four contract boundary partitions with nonhomogeneous data and pure-Neumann gauge, C1/C2/C3, five levels, parameter-free; observed E1 `r=1/2` orders ~2/~3. Remaining: general non-affine polygon/quadrilateral cells, physical RT/Piola/assembly Lean bridge, uniform stability proof, and the face-flux/energy-gradient identity. | Formalize the physical RT_r operator and direct convergence theorem in the clean parameter-free Lean tree (stability + approximation + consistency, not assuming LP); then extend to non-affine polygons and close the energy-gradient contract question. |
| **3** | **Arbitrary-order mixed MFD/mimetic Gram** | High as a theory/reference method; medium for the full project contract | Published arbitrary-order polygonal/polyhedral constructions provide consistency, stability, and convergence theory. The project-specific gaps are exact DOF interpretation, canonical parameter-free metric selection, boundary contract, and Lean bridge. | Reproduce one published local product and DOF set from the paper; compare its matrix and flux directly with the project contract. |
| **4** | **Incidence-coupled cell-moment Gram, `z=(D ū,m)`** | Medium-low; closest direct test of the cell-moment energy hypothesis | It makes the mean residual factor through face incidence and puts moments in the energy. Existing `r3g-1/r3g-2` exposed load-duality and forced-row incompatibilities, so a full implementation is premature. | Solve the smallest rational patch with complete load and boundary rows; require an exact feasible witness or a Farkas/rank obstruction before coding a solver. |
| **5** | **SM-VFVM vertex-energy extension** | Useful energy template; low fit to the requested first direction | SM-VFVM is a proven second-order energy-gradient reference. Vertex-only enrichment does not test the cell-moment plan. | Keep as control unless a version introduces independent cell moments into the actual solution system. |
| **Control only** | **Mean-only wide stencil / OP-1 examples** | Useful for comparison, not eligible as the requested target | Existing examples show that some mean-only high-order constructions are possible. They do not satisfy the user's requirement for genuinely added solution DOFs. | Use only as an ablation/control for measuring what cell moments contribute. |

The scorecard weights genuine cell DOFs, conservation, stability, accuracy, boundary/load completeness, parameter freedom, Lean/physical bridge, and reusable assets. See the detailed rubric and route-specific evidence in [`route-assessment.md`](research/energy/route-assessment.md). Novelty is judged separately and never inferred from a high feasibility score.

## 4. Work plan and sub-agent coordination

### 4.1 Ordered milestones

| Milestone | Main work | Deliverable | Exit gate |
|---|---|---|---|
| **M0: clean source map** | Identify canonical specs, results, literature, archived work, and current blockers; read relevant failure and proof ledgers before proposing another attempt | route assessment + source comparison notes | Each proposed direction points to exact primary sources and prior attempts; archived/superseded items are not described as current |
| **M1: common problem contract** | Fix PDE sign, coefficient class, mesh family, load integration, all boundary types, DOF degree/count, target norms and rates | `problem-contract.md` | A manufactured solution, source and boundary data can be generated consistently for every planned boundary case |
| **M2: literature and reference baseline** | Parallel extraction of HHO/FVE, MFD and RT/FVE papers; implement/reproduce one appropriate baseline | notes under `research/energy/literature/notes/`, reference probe | Actual DOFs, bilinear/energy form, flux, assumptions and boundary terms are traced to equations/theorems and page numbers |
| **M3: independent candidate designs** | Construct (A) hybrid cell+face moment energy and (B) incidence cell-moment Gram independently | separate versioned candidate specs | Each spec is executable on a small patch and includes loads, boundaries, hashes and falsifiable claims |
| **M4: exact feasibility and de-duplication** | Check dimension/rank/unisolvence, flux identities, load pairing, PSD/kernel, and matrix/Schur equivalence with HHO/MFD/DG/RT | exact patch reports and equivalence tables | No hard-gate contradiction; any failed candidate gets an exact counterexample/certificate and is stopped or explicitly re-specified |
| **M5: parallel numerical and Lean validation** | Run independent channels against one locked spec hash | raw numerical artifacts + Lean proof/audit artifacts | Results match hash; assertions have red-light mutations; theorem assumptions and proof axioms are audited |
| **M6: independent review and scope expansion** | Reviewer reconstructs mathematics; expand from patch to non-structured mesh families, boundary partitions, coefficient classes, then 3D | review handoff, convergence report, updated scorecard | No unresolved boundary/kernel/stability blocker; observed rates pass pre-registered checks; proof coverage stated honestly |
| **M7: closeout** | Literature novelty review; update evidence ledgers and this README | final candidate report and commit | Separate scheme validity, target attainment, evidence level and remaining limitations |

### 4.2 Recommended parallel assignments

Use at most three simultaneous workers when one coordinator occupies the fourth team slot. Keep tasks independent and outputs disjoint.

1. **Literature worker HHO/FVE:** extract local cell/face spaces, reconstructed gradient, energy/bilinear form, numerical flux, stabilization, boundary treatment, and theorem assumptions from the named papers.
2. **Literature worker MFD:** extract actual flux/scalar DOFs, local mimetic product, consistency/stability conditions, parameter choice, and convergence theorem.
3. **Literature worker RT/FVE or independent code audit:** trace `divmatch-rt` from physical basis and face DOFs to assembled equations, identify exactly which physical geometry and boundary bridges are absent.
4. After M0–M2, assign **Candidate A** and **Candidate B** constructors to separate directories. A third worker may independently attack a locked prior blocker; do not ask it to review an unlocked draft.
5. Only after the coordinator locks a specification/hash, launch **NumericalVerifier** and **LeanVerifier** in parallel. A separate **Refuter** starts from that same locked definition and independently checks core mathematics.
6. The **Judge/coordinator** reads artifacts and updates shared files. No worker directly changes README, AGENTS, common registries, shared JSONL ledgers or another worker's spec.

Every delegation follows the task card and write-isolation rules in [`docs/energy-format-workflow.md`](docs/energy-format-workflow.md) §10. Do not delegate broad tasks such as “prove stability”; specify one exact theorem, definition, scope, output path, success condition, and stop condition. Agents must read the handoff, registry, matching candidate reports, failure ledger, and proof-attempt memory before starting.

### 4.3 Candidate specification contract

Before numerical/Lean verification, every candidate must state:

- `spec_id`, version and SHA-256;
- PDE and sign convention, coefficient assumptions, mesh family and geometric regularity;
- separate interior, Dirichlet, Neumann, and mixed-boundary definitions;
- each independent cell/face/flux unknown, normalization, count, and polynomial unisolvence claim;
- reconstruction and discrete energy/bilinear form, including the source/load functional;
- exact map from energy derivatives to cell residuals and oriented physical face fluxes;
- quadrature/integration order and all stabilization/scaling constants;
- kernel, coercivity/stability claim and reference norm;
- predicted orders by error norm, falsifiable claims, failure modes and mutation checks.

If a formula changes, create a new spec version and invalidate verdicts for the old hash. Do not “fix” a failing locked candidate in place.

## 5. Python numerical-test architecture using abstract base classes

The goal of an abstract test harness is to write correctness tests **once** and run them against every candidate. Abstract base classes define a small, typed adapter boundary. They do not implement mathematics and should not hide candidate differences.

### 5.1 Suggested layers

1. **`DiffusionProblem`**: exact `u`, coefficient `Lambda`, derived source `f=-div(Lambda grad u)`, boundary classification/data, exact gradient and flux. Use symbolic differentiation or independent manufactured formulas; verify `f` separately.
2. **`MeshFamily`**: create a mesh at level `ell`, return actual `h`, shape metrics, boundary tags and a stable family identifier. Include at least one non-structured family.
3. **`SchemeAdapter`**: adapt one concrete scheme to the tests. Return its DOF map, assembled system/energy, solution, reconstructed field, and one canonical oriented value per face flux.
4. **`NumericalTestSuite`**: common test functions consume only the problem, mesh and adapter contracts. Candidate-specific code lives in a small adapter, not a copied test suite.
5. **`ResultObserver`**: append per-level errors, rates, DOFs, solver residuals, spectrum diagnostics, spec hash and configuration to CSV/JSON without changing the numerical path.

The repository already uses this style in `py/smvfvm/assembler.py` (`SPDAssembler`), `py/smvfvm/solvers.py` (`LinearSolver`), `py/smvfvm/observers.py` (`ConvergenceObserver`) and `py/smvfvm/tensors.py` (`DiffusionTensor`). Reuse or extend these seams only where their vertex-based assumptions fit; do not force a cell-moment method into an incompatible interface.

Illustrative contract (adapt names and return types to the actual mesh/data structures):

```python
from abc import ABC, abstractmethod
from dataclasses import dataclass
import numpy as np

@dataclass(frozen=True)
class ProblemCase:
    name: str
    exact_u: object        # callable x -> u(x)
    exact_flux: object     # callable x -> -Lambda(x) grad(u)(x)
    source: object         # callable x -> -div(Lambda grad u)(x)
    tensor: object         # callable x -> SPD matrix
    boundary_case: object  # Dirichlet / Neumann / mixed tags and data

class MeshFamily(ABC):
    @abstractmethod
    def generate(self, level: int, seed: int = 0) -> tuple[object, float]:
        """Return (mesh, actual maximum cell diameter h)."""
        ...

@dataclass(frozen=True)
class DiscreteSystem:
    matrix: object          # sparse Hessian/operator after documented constraints
    rhs: np.ndarray
    dof_map: object
    spec_hash: str

class SchemeAdapter(ABC):
    @property
    @abstractmethod
    def spec_hash(self) -> str: ...

    @abstractmethod
    def assemble(self, mesh, problem, boundary_case) -> DiscreteSystem: ...

    @abstractmethod
    def solve(self, system: DiscreteSystem) -> np.ndarray: ...

    @abstractmethod
    def discrete_energy(self, mesh, dofs: np.ndarray, problem, boundary_case) -> float: ...

    @abstractmethod
    def energy_gradient(self, mesh, dofs: np.ndarray, problem, boundary_case) -> np.ndarray: ...

    @abstractmethod
    def reconstruct(self, mesh, dofs: np.ndarray, points: np.ndarray) -> np.ndarray: ...

    @abstractmethod
    def oriented_face_fluxes(self, mesh, dofs: np.ndarray) -> np.ndarray: ...

    @abstractmethod
    def cell_residuals(self, mesh, dofs: np.ndarray, problem, boundary_case) -> np.ndarray: ...
```

Keep generic interfaces narrow: `assemble`, `solve`, `reconstruct`, `oriented_face_fluxes`, and `cell_residuals`. Put optional diagnostics such as moment extraction, energy evaluation, Schur condensation and flux-moment projection in separate capability interfaces. Avoid a “universal scheme” class with dozens of optional methods or `hasattr` branches. A test that requires a capability should declare that requirement and skip/fail explicitly; it must not silently substitute a different quantity.

Use parametrized tests over `(scheme adapter, mesh family, problem, boundary case, refinement level)`. Keep mesh/problem generation deterministic with recorded seeds. Cache exact polynomial moments and mesh geometry, but never cache an assembled matrix across a changed spec hash. Store raw per-level records; calculate rates in a separate report step.

## 6. Tests that establish genuine high-order convergence

An observed rate is evidence for the tested implementation and mesh family, not a convergence theorem. A credible high-order study needs all checks below, not only a final fitted slope.

### 6.1 Before refinement: operator and patch tests

1. **DOF count and unisolvence:** list cell means, each centered moment, face trace/flux moments, and constraints. Prove numerically/algebraically that the DOFs uniquely determine the declared local polynomial space. Verify moments are active by perturbing one moment while holding the mean fixed and confirming the assembled residual/energy changes.
2. **Polynomial reproduction:** use a basis spanning `P_k` (or the declared tensor-product space) on every cell family. Check reconstructed values/gradients and cell balances against exact integrals. Run with exact/rational quadrature where possible.
3. **Local conservation:** for arbitrary DOF vectors, not only solved vectors, compare the implemented cell residual with oriented face-flux sums and source integrals. Check each interior face appears once and cancels with opposite outward signs. Check boundary flux and global sum separately.
4. **Energy identity and symmetry:** compare assembled matrix with the Hessian/derivative definition; finite-difference the energy gradient on small examples; measure `||A-A.T||`; verify the face-flux derivative identity using the exact variable definition.
5. **Kernel and stability diagnostics:** check the expected nullity, test constant and high-frequency/checkerboard modes, and compute generalized eigenvalues against a mesh-scaled reference norm. Repeat over shapes and refinement levels; no one-mesh eigenvalue establishes a uniform bound.
6. **Loads and boundaries:** check manufactured source integrals, nonhomogeneous Dirichlet lifting, Neumann flux signs and compatibility, and mixed boundary partitions. Confirm a boundary datum enters exactly once.

### 6.2 Refinement study

- Use **at least four, preferably five or six, nested or systematically refined levels** in the asymptotic regime. Record the actual maximum cell diameter `h`, minimum quality metrics, cell count, total DOFs, moment DOFs, and solver residual at every level.
- Use at least **two geometrically distinct mesh families** for a general-mesh claim: e.g. triangles and perturbed/nonorthogonal polygons. Cartesian-only evidence supports only a Cartesian claim.
- Use a polynomial manufactured solution at the claimed exactness boundary and multiple smooth non-polynomial solutions (trigonometric or exponential). Derive `f=-div(Lambda grad u)` independently and set boundary data consistently.
- Test constant isotropic diffusion, rotated constant anisotropy, and smooth variable diffusion. Add an interface-aligned piecewise coefficient if it is within the claimed coefficient scope.
- Run Dirichlet, Neumann, and mixed boundary cases. For pure Neumann impose a documented mean constraint/gauge and check source/flux compatibility.
- Integrate errors with quadrature sufficiently higher order than the tested scheme. Repeat selected levels with raised quadrature order; error/rate changes must be negligible relative to discretization error.
- Solve tightly enough that algebraic residual/error is at least two orders of magnitude below the discretization error on the finest level. Verify with a second solver or a residual-based bound on selected cases.

### 6.3 Report orders by quantity

For each level `i`, report the pairwise experimental order

```text
p_i = log(E_i / E_(i+1)) / log(h_i / h_(i+1))
```

and a least-squares slope of `log(E)` versus `log(h)` over the finest asymptotic levels. Report separately:

- reconstructed solution `L2` and any claimed `L∞` error;
- energy/broken-`H1` error;
- cell-mean error and each cell-moment error (with the declared scaling);
- flux `L2` error and face-normal flux-moment error;
- cell-balance residual and global conservation defect;
- smallest nonzero generalized eigenvalue and condition number.

Pre-register the expected order for each quantity. To claim numerical evidence for target order `p`, require decreasing errors, no persistent sub-order pairwise rate on the final asymptotic levels, and a finest-level fitted slope consistent with `p` within a stated tolerance on each claimed mesh family/boundary class. Report every rate, including failures; do not select a favorable subset. Repeat with a refined quadrature and stricter linear-solver tolerance. **Only a stability/consistency/error proof establishes the order theorem.**

### 6.4 Ablations and regression checks

- Remove cell moments or set them to zero and rerun the same problem. This should expose whether the advertised high-order mechanism depends on those DOFs; if it does not, explain why they are present.
- Remove or alter each stabilization/Gram block and confirm the intended stability or accuracy assertion becomes red.
- Reverse one shared face orientation and confirm physical balances remain invariant after sign transformation.
- Perturb one boundary/load datum and confirm only the mathematically connected rows change.
- Keep reference baselines (SM-VFVM second order, `cm-sipg-p1` basis-equivalent SIPG, and selected HHO/MFD/RT reference) in the same harness.

The current `py/tests/test_scheme.py` includes useful second-order SM-VFVM checks, but its three-level rate check is **not sufficient evidence for this project's high-order target**. Extend a shared harness rather than treating that existing test as the target acceptance suite.

## 7. Current evidence and how to interpret it

- No candidate currently satisfies the full target across general polygonal meshes and Dirichlet/Neumann/mixed boundaries with a third-order theorem and Lean-to-physical-operator bridge.
- **`divmatch-rt`** is the strongest existing higher-order conservative FVE reference on its tested bounded structured triangle/parallelogram, constant-coefficient, `r=1/2` scope (weak all-boundary Dirichlet plus homogeneous pure Neumann; **not** periodic). It does not yet satisfy the required face-flux/energy-gradient identity or general boundary/formalization goals. Details: [`research/energy/divmatch-rt-closeout.md`](research/energy/divmatch-rt-closeout.md) and the asset audit [`research/energy/literature/notes/rt-divmatch.md`](research/energy/literature/notes/rt-divmatch.md); locked spec SHA-256 `c6de7013…150754b`.
- **`pf-rt-tri` (new, 2026-12-16)** is a parameter-free mixed RT/FVE candidate on affine triangular meshes (contract `triangular` plus diagonal triangulations of `kershaw`/`sine`). It uses shared `RT_r` face-flux moments, `P_r` cell pressure DOFs, canonical `W_K = ∫_K Λ⁻¹ φ_i·φ_j`, hard div-match constraints, and all four boundary partitions (nonhomogeneous Dirichlet/Neumann/mixed plus pure-Neumann compatibility/gauge). In its declared scope it passes exact flux reproduction (all boundaries, `r=1,2`; errors ~1e-14), exact `r=2` pressure reproduction (~1e-15), arbitrary-DOF balance and small-patch SPD/kernel checks; five-level E1 rates are second order for `r=1` and third order for `r=2` (pressure and flux) on all three meshes, all boundary partitions and smooth variable coefficient C3. It uses **no tuning parameters**. It is still **limited**: only affine triangles, no proved error theorem (E1 only), no mesh-uniform condition proof, no physical Lean bridge, and no novelty claim (standard mixed RT/FVE). Details and honest limitations: [`research/energy/candidates/pf-rt-tri/README.md`](research/energy/candidates/pf-rt-tri/README.md), [`probe/energy/pf-rt-tri/report.md`](probe/energy/pf-rt-tri/report.md), spec SHA-256 `056d7308…a544b`.
- **`pf-rt-quad` (new, 2026-12-16)** extends the same parameter-free mixed RT/FVE structure to **genuine non-affine quadrilateral meshes** (`kershaw`/`sine` true quads, no diagonal triangulation) by using tensor-product `RT_r(Q)=Q_{r+1,r}×Q_{r,r+1}`, pressure `Q_r=Q_{r,r}`, bilinear map + contravariant Piola, and canonical `W_K=∫_K Λ⁻¹ φ_i·φ_j`. It uses fixed tensor Gauss order `2r+8` (a function of `r` only), all four boundary partitions and pure-Neumann gauge, and no tuning parameters. Five-level E1 rates on kershaw/sine true quads are `r=1` about 2 and `r=2` about 3 (pressure and flux; fitted last-three `2.001–2.012` and `3.000–3.016`), including C3 `smooth_var`; exact flux reproduction all four boundaries, exact `r=2` pressure reproduction, small-patch SPD/kernel checks and 39 Python tests are green. Limitations: straight-sided convex quadrilaterals only (no general polygons/curved/3D/C4), non-affine quadrature is fixed high-order Gauss rather than exact, no theorem/inf-sup/condition proof, no physical Lean bridge, novelty not claimed. Details: [`research/energy/candidates/pf-rt-quad/README.md`](research/energy/candidates/pf-rt-quad/README.md), [`probe/energy/pf-rt-quad/report.md`](probe/energy/pf-rt-quad/report.md), spec SHA-256 `b48b1d08…870a`.
- **`pf-rt-vertex-dual` (new, 2026-12-18)** is the genuine vertex-centered companion: one centroid-dual control volume per original vertex, with tensor-product RT/Piola flux, `Q_r` pressure and genuine internal moment coordinates, no triangulation and no tuning parameters. On the declared kershaw/sine dual-quad families it passes 32 exact cases and 14 five-level convergence cases; r=1 pressure/flux tail fits are about 2 and r=2 about 3, with all four boundary partitions, C1–C3, finite-patch SPD/constant-kernel diagnostics and 45 Python tests green. `CentroidDualPatch.lean` proves only the explicit one-primal-cell four-dual-cell area/incidence/arbitrary-state balance identities (five theorems, standard axioms, mutation killed). It remains **limited**: no general-mesh coverage, mesh-uniform stability, full physical RT/Piola bridge or high-order convergence root theorem, and no independent agent review. Details: [`research/energy/candidates/pf-rt-vertex-dual/README.md`](research/energy/candidates/pf-rt-vertex-dual/README.md), [`probe/energy/pf-rt-vertex-dual/report.md`](probe/energy/pf-rt-vertex-dual/report.md), spec SHA-256 `15873fa8…227a71`. The cell-centered full five-level probe was not rerun in this wave; its historical report remains the source for those figures.
- **Compatible local flux-space study (2026-12-16)** ([`research/energy/compatible-flux-spaces/FINAL_RECOMMENDATION.md`](research/energy/compatible-flux-spaces/FINAL_RECOMMENDATION.md)): abstract minimal space exists (`d_min=n_e(r+1)+n_r-1`) but its energy is non-unique; classical RT fails boundary-moment capacity for `n_e>r+3`; moment-only enrichment works only with growing degree and loses strong `H(div)`; MFD-inspired spaces close the local polygon algebra but have a free `μ_E` conflicting with P4; standard HHO is hybrid and fails strict off-solution P1. Recommended next candidate: a locked-rule MFD-inspired `r=1` polygon method (or equivalent custom canonical energy), starting with an exact 2-cell patch and a uniform `(S1)` proof.
- **`cm-sipg-p1`** proves that cell-moment coordinates can be implemented and checked, but is a basis transform of SIPG(P1), uses a penalty parameter, and is not the requested energy-first high-order format. Keep it as a regression/equivalence baseline.
- **`r3g-1/r3g-2`** are concrete incidence-coupled cell-moment proposals, not successful formats. Their load-pairing/forced-row obstructions are useful feasibility evidence. Read their specs and exact failure records before designing another Gram completion.
- **SM-VFVM** is a valuable second-order energy→Hessian reference, but as implemented its per-cell flux is **not** a single-valued shared-face flux: the audit in [`research/energy/smvfvm-recipe/face-flux-audit.md`](research/energy/smvfvm-recipe/face-flux-audit.md) finds `max|s1 F1 + s2 F2|` of the order of the flux itself (also at the solution) and nonzero cell-balance residuals; only vertex-balance/telescoping holds. Its route score is corrected (P1 3→1). Vertex-only enrichment is not the current mainline.
- **Old LS-reconstruction + penalty-SIPG work is archived** in its numerical documentation and, as of 2026-12-16, its Lean tree is physically archived at [`archive/lean-penalty-sipg/`](archive/lean-penalty-sipg/README.md) (frozen, not built, not imported). The old `CMath/` legacy tree is at [`archive/lean-legacy/`](archive/lean-legacy/README.md). Only audited generic, parameter-free modules were migrated to the current [`HOFVM/`](HOFVM/README.md) library. Do not restart the penalty-SIPG method as the project target.

## 8. Supporting-material map for future feasibility studies

Use this map instead of searching the entire tree without a question. Prefer these canonical records; archived or candidate files are supporting evidence, not current instructions.

### Read first for every study

| Material | Use |
|---|---|
| [`AGENTS.md`](AGENTS.md) | Project invariants, Lean integrity, stop rules, verification commands, and required entry order |
| [`research/energy/problem-contract.md`](research/energy/problem-contract.md) | Locked common problem contract (`hofvm-problem-contract-v2`, 2026-12-16): PDE sign, coefficient classes, mesh families, boundary partitions, manufactured problems, high-order mechanism/DOF contract (cell moments optional), zero-tuning rule, norms and pre-registered orders |
| [`reports/hofvm-scheme-report-2026-12-16.pdf`](reports/hofvm-scheme-report-2026-12-16.pdf) ([LaTeX source](reports/hofvm-scheme-report-2026-12-16.tex)) / [中文版 PDF](reports/hofvm-scheme-report-2026-12-16-zh.pdf) ([中文 LaTeX 源码](reports/hofvm-scheme-report-2026-12-16-zh.tex)) |
| [`reports/hofvm-scheme-report-paramfree-2026-12-16-zh.pdf`](reports/hofvm-scheme-report-paramfree-2026-12-16-zh.pdf) ([LaTeX 源码](reports/hofvm-scheme-report-paramfree-2026-12-16-zh.tex)) | 过滤版中文报告（2026-12-16）：删除所有需要额外参数/非唯一参数选择的方案，仅保留 18 个无额外参数当前候选、3 个早期探针、1 项精确筛选和 SM-VFVM 参考；被删除方案及原因附后 | Comprehensive numerical-analysis-style report (16 Dec 2026) cataloging every scheme designed/developed in the repo: current energy-format candidates, exact screens, baselines, Lean status and archived historical methods; Chinese translation preserves all formulas, numbers, tables, labels and conclusions |
| [`docs/agent-handoff.md`](docs/agent-handoff.md) | Latest accepted direction, progress, active blockers and handoff |
| [`docs/energy-format-workflow.md`](docs/energy-format-workflow.md) | P0 spec locking, evidence levels, verdict contract, failure routing, sub-agent task cards and write isolation |
| [`research/energy/route-assessment.md`](research/energy/route-assessment.md) | Current feasibility scores, evidence behind scores, allocation decision and score-change template |
| [`research/energy/candidates/REGISTRY.md`](research/energy/candidates/REGISTRY.md) | Candidate IDs and family/equivalence warnings; it is a dated historical registry, so current status must be checked against the latest verdict/closeout |
| [`research/energy/candidates/README.md`](research/energy/candidates/README.md) | Candidate entry rules, minimum spec contents, and evidence locations |
| [`research/energy/candidates/pf-rt-tri/README.md`](research/energy/candidates/pf-rt-tri/README.md) | Current new parameter-free mixed RT/FVE candidate: spec, exact checks, E1 rates, SPD diagnostics, limitations |
| [`probe/energy/pf-rt-tri/report.md`](probe/energy/pf-rt-tri/report.md) | Numerical probe report for `pf-rt-tri` (E0+E1), with raw numbers, mutations and verdict JSON |
| [`research/lean/paramfree-tree-assumptions-study-2026-12-16.md`](research/lean/paramfree-tree-assumptions-study-2026-12-16.md) | Study of all current parameter-free Lean assumptions and the proof roadmap for `pf-rt-tri` (P0–P5) |
| [`research/lean/polygon-feasibility-audit-2026-12-16.md`](research/lean/polygon-feasibility-audit-2026-12-16.md) | Independent E0 audit of general-polygon extension: adapter arity gate, `V_r` capacity obstruction, MFD free-`μ` P4 conflict, triangulation-fallback limits |
| [`probe/energy/pf-rt-polygon/report.md`](probe/energy/pf-rt-polygon/report.md) | Reproducible exact polygon feasibility probe (E0; no E1 convergence claimed) |
| [`research/energy/candidates/pf-rt-quad/README.md`](research/energy/candidates/pf-rt-quad/README.md) | New parameter-free true-quadrilateral RT/FVE candidate: spec, E0/E1 results, SPD and limitations |
| [`probe/energy/pf-rt-quad/report.md`](probe/energy/pf-rt-quad/report.md) | Numerical report for `pf-rt-quad` (true non-affine quads, five levels, no triangulation) |
| [`research/energy/compatible-flux-spaces/FINAL_RECOMMENDATION.md`](research/energy/compatible-flux-spaces/FINAL_RECOMMENDATION.md) | Final research recommendation on compatible local flux spaces for arbitrary polygons (01–06 integrated; no new validated format claimed) |
| [`research/lean/pf-rt-tri-lean-status-2026-12-16.md`](research/lean/pf-rt-tri-lean-status-2026-12-16.md) | Current `pf-rt-tri` Lean verification inventory and remaining P2–P5 obligations (reference r=1/algebraic local closure; no full convergence claim) |

Recommended sequence: read the handoff and route assessment; search the registry and failure/proof ledgers for prior attempts; read the relevant primary paper and its candidate-specific closeout; only then create a new spec. For an active candidate, `research/energy/candidates/<id>/spec.md` is the construction record, `probe/energy/<id>/` holds validation/refutation artifacts, and the registry is the current status index. If two copies disagree, compare their spec IDs/hashes and use the locked version cited by the verdict; never merge results from different hashes.

### Mathematical and numerical evidence

| Material | Use it for | Authority/limitation |
|---|---|---|
| [`research/energy/literature/README.md`](research/energy/literature/README.md) and local PDFs | Primary-paper comparison for HHO, HHO–HDG fluxes, arbitrary-order mixed MFD, and mixed polyhedral formulations | Use paper equations/theorems and page numbers; do not infer details from abstracts |
| [`research/energy/mfd-survey/report.md`](research/energy/mfd-survey/report.md) | MFD/DEC/SBP landscape and novelty boundary | Survey/planning note; verify each claim against primary papers |
| [`research/energy/smvfvm-recipe/recipe.md`](research/energy/smvfvm-recipe/recipe.md) | SM-VFVM energy→flux→Hessian structure and high-order design issues | Second-order source model, not evidence that a high-order extension works |
| [`research/energy/possible-energy-definitions.md`](research/energy/possible-energy-definitions.md) | Candidate energy menus, including incidence-coupled cell moments | Proposal menu; not a validated scheme |
| [`research/energy/reliable-construction.md`](research/energy/reliable-construction.md) | Cross-candidate lessons and reliable mixed/FVE construction principles | Read with divmatch closeout and newer user direction |
| [`research/energy/op1-hunt/report.md`](research/energy/op1-hunt/report.md) | Mean-only stencil counterexamples and exact limitations | A control result; not permission to omit required cell DOFs |
| [`docs/numerical-experiments.md`](docs/numerical-experiments.md) | Chronological measured outcomes and precise test scopes | Historical ledger; the latest status is in the handoff/registry and route assessment |
| [`docs/FAILURES-hofvm.md`](docs/FAILURES-hofvm.md), [`research/lean/proof_attempts.jsonl`](research/lean/proof_attempts.jsonl) | Known counterexamples, failed proof attempts and anti-repetition memory | Must be searched before another candidate or proof attempt |

### Formalization and historical assets

| Material | Use |
|---|---|
| [`docs/theorem-tree.md`](docs/theorem-tree.md) | Current parameter-free Lean library status, generic templates and missing scheme-level root theorem (old tree points to archive) |
| [`docs/assumption-ledger.md`](docs/assumption-ledger.md) | Current generic-template assumptions and unresolved scheme-level obligations (old ledger in archive) |
| [`HOFVM/README.md`](HOFVM/README.md) | Current parameter-free Lean library: module list, policy, next direct-convergence target |
| [`archive/lean-penalty-sipg/README.md`](archive/lean-penalty-sipg/README.md) | Frozen LS+SIPG penalty-parameter Lean tree: exclusion policy, old root/theorem-tree/assumption-ledger pointers |
| [`archive/lean-legacy/README.md`](archive/lean-legacy/README.md) | Frozen legacy CMath tree |
| [`docs/pi-lean-workflow.md`](docs/pi-lean-workflow.md) | Lean check, audit, gate and mutation-test commands |
| [`docs/archive/README.md`](docs/archive/README.md) | Index of superseded LS/SIPG designs, audits and old plans |
| [`probe/energy/`](probe/energy/) | Per-candidate specs/findings/refutations; use only with registry and verdict context |
| [`research/energy/candidates/`](research/energy/candidates/) | Versioned construction specs; distinguish proposed specs from validated reports |

**Do not use as current marching orders:** archived roadmap/design documents; old candidate specs marked refuted/invalid; any periodic-only result generalized to mixed boundaries; old workflow text that conflicts with this README or the latest handoff. Preserve these artifacts as audit evidence so future agents do not repeat failed approaches. The standalone scratch files formerly in `py/scratch/` were removed; reusable diagnostics belong in a named module/test with provenance.

## 9. Python and numerical-code map

- `py/fvm_research/`: implemented M1 common harness (`contract.py`, `quadrature.py`, `meshes.py`, `problems.py`, `schemes.py`, `testkit.py`, `observers.py`) with mesh families, 4 manufactured problems × 4 boundary cases, narrow adapter ABCs, generic checks and CSV/JSONL observers; tests in `py/tests/test_fvm_research.py`.
- `py/smvfvm/`: second-order energy→Hessian reference implementation (per-cell flux, not a single-valued shared face flux; see `research/energy/smvfvm-recipe/face-flux-audit.md`); useful patterns for assemblers, solver strategies, problem factories and observers.
- `py/tests/`: existing unit/regression tests; current convergence test is second-order and three levels, so it is only a smoke/reference test.
- `py/fvm_lab/`: reusable scheme/mesh/flux diagnostics framework; inspect API fit before extending.
- `scripts/fvm_dev.py`: developer CLI for the older `fvm_lab` branch.
- `py/cim_fvm/`, `scripts/audit/`, and many old experiments: archived LS/recovery/SIPG evidence and counterexamples; preserve for reproducibility, do not treat as the active candidate implementation.
- New shared high-order tests should live under `py/tests/` or a clearly named `py/fvm_research/` package and depend on a small adapter ABC. Candidate implementations should not copy/paste test suites.
- `scripts/workflows/` is the reviewable canonical source for workflow scripts; `.pi/workflows/` contains runner mirrors. Update the source first, synchronize the mirror, and compare hashes rather than editing both copies independently.

## 10. Workspace hygiene and status updates

- Keep one canonical current-status source per concern: `agent-handoff` for handoff, `route-assessment` for route ranking, `REGISTRY` for candidate status, numerical experiments for measured results, failure ledger for counterexamples, theorem tree and assumption ledger for Lean.
- Do not duplicate full findings across README and ledgers. This README describes goals, workflow, and where to find evidence; detailed data belong in those canonical files.
- Historical candidates and proofs stay available but must be visibly labelled `historical`, `refuted`, `limited`, or `open`. Never delete a failure artifact merely because its method is no longer active.
- Every completed validation wave updates numerical/failure/theorem/assumption ledgers as applicable, the route scorecard, this README campaign log, then commits the reviewed changes.
- Clean disposable debug/scratch files only after confirming they have no references and no unique evidence. Keep a cleanup note in the change summary.

## 11. Campaign log

| Date | Update | Outcome / lesson |
|---|---|---|
| 2026-12-15 | User clarified that cell moments are the first high-order DOF direction and FVE/mixed derivations remain in scope; boundary scope cannot be limited to periodic or all-Dirichlet cases | Vertex-only patch design downgraded to comparison material; cell-moment hybrid and incidence-Gram routes prioritized |
| 2026-12-15 | Reviewed `divmatch-rt` as a finite-volume-element reference | Scoped numerical evidence exists; physical RT bridge, full boundary coverage, and face-flux/energy-gradient contract remain open |
| 2026-12-15 | Round-3 incidence-Gram candidates reviewed | `r3g-1/r3g-2` are not validated formats; load duality and forced-row conflicts must be tested before further SDP/solver work |
| 2026-12-15 | Downloaded five open papers and created local bibliography/checksums | HHO, HHO–HDG, arbitrary-order mixed MFD, and mixed polyhedral design references are now locally indexed |
| 2026-12-15 | Workspace cleanup | Removed five unreferenced `py/scratch/dbg*.py` debug files and the unreferenced standalone `py/probe_p2.py`; retained archived methods and failed candidates because they are reproducibility evidence |
| 2026-12-15 | M1 common problem contract locked (`hofvm-problem-contract-v1`) + shared harness implemented under `py/fvm_research/` | PDE/flux convention (Neumann weak-form sign fixed and tested), C1–C4 coefficients, 3 mesh families × 5 levels, 4 manufactured problems (SymPy-derived source verified by FD divergence and divergence-theorem compatibility), 4 boundary partitions, DOF/degree rules, norms/orders, adapter ABCs and generic checks; 20 harness tests + 12 existing tests green; manifest SHA-256 locked |
| 2026-12-15 | M2 literature extraction completed (HHO/FVE, MFD, RT/divmatch) | Notes with page/equation locators: HHO gives cell+face `P^k` DOFs and symmetric energy but conservation only at solution, stabilization form non-unique, homogeneous Dirichlet only, no `dE/dy`; MFD has genuine cell moments (D0 pass) but free `mu_E`/assumed stability, Dirichlet only, no condensation/`dE/dy`; divmatch evidence is bounded structured all-Dirichlet + homogeneous Neumann (not periodic), locked spec synced to `c6de7013…` |
| 2026-12-15 | Audits: SM-VFVM face-flux check + divmatch scope/spec reconciliation | SM-VFVM per-cell flux fails the single-valued shared-face-flux P1 gate (mismatch ~ flux scale, also at solution; route P1 3→1, total 31→25). divmatch "periodic" wording corrected in README/closeout/registry/assumption/numerical ledgers; candidate spec synced to probe spec hash; Lean physical RT1 bridge blocked by interface cardinality mismatch (7/9 flux, 2 multiplier rows vs physical 8/12, 3/4) |
| 2026-12-15 | Exact strict-P1 screen of standard HHO (`probe/energy/hybrid-p1/`) | E0 counterexample on a two-quad `k=1` patch: one-sided traces do not cancel off-solution (`e[0]`: `(6,0)` vs `(0,0)`), and at the solution the face-trace gradient is 0 while the one-sided flux is nonzero. HHO conservation/flux continuity is solution-level only; `face_flux=dE/dy` fails for face traces. Route 1 P1 3→1 (total 46→40); incidence-coupled face-difference modification restores the identity structurally but W/load/boundary remain open |
| 2026-12-15 | Incidence-Gram bounded feasibility screen (`probe/energy/r3g-salvage/`, exact Q) | Dual-load repair makes 1D n=1 rows consistent but forces `W[m2,m2]=0` (never PD; Dirichlet `A_h` nullity 1); 2D one-square P2 unit patch is inconsistent (`rank 39/40`, exact Farkas `y^TA=0`, `y^Tb=1/6`). Raw-load obstruction reproduced exactly. Route 4 P2 1→0, P3 2→1, B 1→0 (total 31→24); stop per allocation rule — only definition repair (exclude constant from moments; exact face-function boundary pairing) can reopen |
| 2026-12-16 | Parameter-free filtered Chinese report written (`reports/hofvm-scheme-report-paramfree-2026-12-16-zh.pdf`, 21 pages) after removing all schemes with extra/non-unique parameters; retained 18 current candidates + 3 early probes + r3g-salvage screen + SM-VFVM reference; excluded list with reasons in Appendix A |
| 2026-12-16 | Lean theorem-tree separation executed | Old 67-module LS+SIPG penalty Lean tree (`HOFVM/`, including `EndToEnd*`/`EnergyEndToEnd` with `ηs/η0/hbig/...`) moved to `archive/lean-penalty-sipg/`; legacy `CMath/` moved to `archive/lean-legacy/`; current `HOFVM/` recreated with 16 audited parameter-free generic modules and new `HOFVM/README.md`; `lakefile.toml` builds only `HOFVM`; `docs/theorem-tree.md` and `docs/assumption-ledger.md` rewritten for current tree with old snapshots archived; README states parameter-dependent and parameter-free directions are separate, cell moments optional, LP optional, zero tuning parameters |
| 2026-12-16 | New candidate `pf-rt-tri` created, implemented and verified | Spec SHA-256 `056d7308…`; parameter-free mixed RT/FVE on affine triangles; 36 py tests green; exact flux reproduction all four boundaries, r=2 pressure exact, E1 r=1/r=2 orders ~2/~3 across 3 meshes, 5 levels, C2/C3 and all boundary partitions; SPD/kernel small-patch checks; sparse direct residual 1.42e-13; limitations: affine triangles only, E1 only, no uniform condition proof, no physical Lean bridge, no novelty claim |
| 2026-12-16 | Common problem contract upgraded to `hofvm-problem-contract-v2` | D0 now accepts any genuine high-order mechanism/added solution DOFs (cell moments optional); P4 zero-tuning rule; LP optional diagnostic not proof hypothesis; local conservation must declare cell-centered or dual-cell/vertex-centered balance; PDE/meshes/problems/boundaries/orders unchanged from v1; manifest SHA-256 `60dc3d59…fe56`; py suite re-run green |
| 2026-12-16 | Lean assumptions studied; first P0 algebra proved | Study note `research/lean/paramfree-tree-assumptions-study-2026-12-16.md`; current tree has no geometry/RT/boundary/convergence root; added `HOFVM/PFRTTri/KktAlgebra.lean` proving Schur SPD and KKT injectivity under explicit `W` PD + `B` injective assumptions (standard axioms only); geometric discharge of W/B and RT_1 P1 next |
| 2026-12-16 | General-polygon E0 feasibility audit completed | `pf-rt-tri` rejects non-triangles at an arity gate; polynomial `V_r` capacity requires `n_e≤r+3` (pentagon r=1 rank 8/10; hexagon r=1,2 rank 8/12, 15/18); MFD local algebra closes on pentagon/hexagon but free `μ_E` conflicts with P4 (both `tr(M0)` and `2tr(M0)` SPD/consistent/different); triangulated fallback is not a polygon-cell P_r format. No E1 polygon convergence data yet; next is locked-μ MFD 2-cell patch |
| 2026-12-16 | `pf-rt-quad` true non-affine quadrilateral extension verified | Tensor-product RT/Piola on kershaw/sine true quads (no triangulation), r=1/2, C1/C2/C3, all four boundary partitions + pure-Neumann gauge; r=2 E1 pressure/flux orders 3.000–3.016 (r=1 2.001–2.012); exact flux reproduction and SPD/kernel checks; no tuning parameters; 39 py tests green; limitations: straight convex quads only, no theorem/Lean physical bridge, fixed Gauss quadrature, novelty not claimed |
| 2026-12-16 | Compatible local flux-space research task completed (six subagents) | Exact polygon rank/SPD audits: RT capacity obstruction `n_e>r+3`; moment-only enrichment degree grows; strict H(div) fixed-trace saturation; MFD local algebra closes but free `μ_E` conflicts with P4; HHO is hybrid and fails strict P1; abstract minimal `X_min` exists but energy non-unique. Recommendation: locked MFD-inspired `r=1` candidate + 2-cell exact patch + uniform `(S1)` proof; no existing implementation modified; see `research/energy/compatible-flux-spaces/FINAL_RECOMMENDATION.md` |
| 2026-12-16 | Comprehensive scheme report written ([`reports/hofvm-scheme-report-2026-12-16.pdf`](reports/hofvm-scheme-report-2026-12-16.pdf), 35 pages; Chinese version [`hofvm-scheme-report-2026-12-16-zh.pdf`](reports/hofvm-scheme-report-2026-12-16-zh.pdf), 35 pages) | Catalog of 26 energy-format candidates, 3 early probes, 2 exact screens, reference baselines and archived historical methods; 8 tables (catalog, convergence, exact certificates, gates, Lean status, route scores, artifact map, manifest); exact certificates and failure taxonomy consolidated from on-disk artifacts; also corrected route-score arithmetic (route 1 total 40/54, route 5 25/54, route 4 24/54) |
| 2026-12-18 | 新增顶点型 `pf-rt-vertex-dual-v1`，与既有单元型 `pf-rt-quad-v1` 配对；质心对偶网格、数值 E0/E1 与一原胞 Lean E2 完成 | 真正原始顶点持有对偶胞；r=1 末三层压力/通量拟合约 1.97–2.01/1.98–2.00，r=2 约 2.94–2.98/2.95–2.98；四边界、C1–C3、SPD/常数核有限 patch 诊断、零调参、45 tests 全绿。Lean 仅证明显式四胞面积、共享面反号及任意状态边界平衡，变异 KILLED。经验阶不等于收敛根定理；一般网格稳定性、物理 RT/Piola 全桥、独立审查仍开放。边界扇区角排序的 `atan2` 分支错误与长探针超时已分别用无参循环排序和逐例落盘续跑解决 |
| 2026-12-18 | cell-centered 一般多边形宏胞 `pf-rt-polygon-macro-v1`（无固定胞形/边数；固定 ear-clipping 辅助三角化；参数表为空）完成数值 E0/E1 + Lean 代数桥；多代理团队（Lead + 4 teammates）并行交付 | 12/12 probe sections（partial=false，101s），16 unittest OK（expected failure=1），独立审计 `research/lean/pf-rt-polygon-macro-audit-2026-12-18.md`；r=2 精确性/守恒/SPD 有限 patch 通过；**两条预注册红行**：r=1 二次压力通量 exactness 不可达（宏观 P1 压力不足，24/24 红），通量 E1 观测阶 r（压力 r+1；9/9 flux 红），共形细 RT 对照 r+1/r+1。报告已按网格分类为 `h—L2—H1—收敛阶`；新增压力破片 H1 诊断阶 r（r=1 ~1.00、r=2 ~2.00）。Lean `MacroPressureSchur.lean` 20 theorems 证明条件性 Schur SPD/核、块转移与 r=1,2 几何单射（标准三公理，变异 KILLED），但 hW/hB/几何/boundary-gauge 未 discharge；结论 `usable-in-scope / target limited`，不得写成 E1 通过或收敛根定理 |
