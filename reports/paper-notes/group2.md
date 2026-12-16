# Paper notes — group 2: second/third-wave and repair schemes

Scope: 14 schemes — mix-1, mix-2, dual-1, dual-2, lsf-1, lsf-2, cart-1, cart-2, wex-1, anq-1, cm-sipg-p1, wg-stab, hdg-schur, r3t-1 (plus r3t-1b-v2, the spec-v2 locked version of r3t-1). Extraction only; no new experiments.

Gate / status vocabulary used below (docs/energy-format-workflow.md §2, §2.1; README.md §2):
- Gates: P1 local conservation (identity-level `r = D_h^T F̂`), P2 kernel/SPD + mesh-uniform stability, P3 consistency/accuracy (separately: reconstruction, energy, cell residual, physical face flux, load/boundary, error rate), P4 no hand-tuned parameters; D0 added DOFs; B boundary completeness; L Lean/physical bridge. Evidence levels E0 exact algebra/minimal counterexample, E1 mesh numerical family, E2 discrete theorem, E3 convergence theorem.
- `schemeStatus` ∈ {usable-in-scope, conditional, invalid, open}; `targetStatus` ∈ {met, limited, not-met, open}. A finite patch alone is only patch-level; numerical pass and Lean pass are not merged into "scheme pass."
- Second-wave registry rows (mix/dual/lsf/cart) are marked 待验证; the audit (`reports/energy-workflow-audit-2026-12-14.md` §1) records the whole second batch as **未验证** (no probe artifacts). `probe/energy/{mix-1,mix-2,dual-1,dual-2,lsf-1,lsf-2,cart-1,cart-2}/` do not exist on disk. Therefore "verdict" for those is *not tested*, except cart-1 (independent exact spot check) and the design-level structural objection to lsf-1/2. Absence of a probe is not evidence of pass.

---

## mix-1 — mixed unknowns, 3 DOF (mean + first gradient moments)

1. **id / family**: `mix-1`; mixed-unknown cell-moment family (mean + first-order gradient moments directly global), broken-P1 energy plus SIPG face terms.
2. **Formulation** (research/energy/candidates/mix-1/spec.md §energy, §variables):
   - Per cell K: `ū_K = (1/|K|)∫_K u` (1 DOF, conservation quantity) and `g_K = M_K^{-1}(1/|K|)∫_K (x−x_K)u dx` (2 DOFs), `M_K = (1/|K|)∫ (x−x_K)⊗(x−x_K)`; total **3 DOFs/cell**. Reconstruction `v|_K = ū_K + g_K·(x−x_K)` (P1), discontinuous; bijection `P1 → (ū,g)` by `diag(|K|, |K|M_K) ≻ 0`.
   - Energy:
     `E = Σ_K ½|K| g_K^T Λ_K g_K + Σ_σ η_σ/(2h_σ)∫_σ [v]_σ² ds − Σ_σ ∫_σ {Λ∇v·n}_σ [v]_σ ds`,
     with `[v]_σ = v|_K − v|_{K'}` and `{Λ∇v·n}_σ = n̂_σ·½(Λ_K g_K + Λ_{K'} g_{K'})`.
   - Face flux (identity-level single-valued): `F_σ = (η_σ/h_σ)∫_σ [v]_σ ds − ∫_σ {Λ∇v·n}_σ ds = −∂e_σ/∂ū_{K'}`; `∂E/∂ū_K = Σ_{σ∈∂K} ε_{Kσ}F_σ`. Moment equations are PDE tests on `(x−x_K)`, not conservation laws.
   - Stabilization: `η_σ = ĥ·C_inv(K,σ)·σ_max(Λ)`, `ĥ ≥ ĥ₀`; **one free parameter ĥ** (P4 explicitly nonempty). Quadrature: cell degree ≥2, face degree ≥2 (≥1 for `[v]`; stated thresholds in spec).
   - Boundary/load: not specified (no explicit Dirichlet/Neumann closure or load functional in the spec; only the interior-face flux identity is written).
3. **Claims / scope** (§consistency, §falsifiable): affine patch test exact (`F_σ` matches `−|σ|n̂Λ∇u`); P2 reproduction impossible (`dim P2 = 6 > 3`); energy order `O(h)`, L2 `O(h²)`; kernel = constants only (no rigid modes); Dirichlet SPD; **algebraically equivalent to SIPG-DG(1)** (`A_mix = T^T A_SIPG T`), so no method novelty claimed; target P1/limited order only. Precision truth: P1 exact, not higher.
4. **Actual verdict / evidence**: **unverified (spec only; no probe artifacts)**. REGISTRY status 待验证; audit §1 lists second batch as not validated. No gates run; no minimum counterexample, no rates/matrix numbers available. Claims P1/patch/equivalence/kernel/rates remain prospective.
5. **Lean status**: not found (no Lean artifact for mix-1).
6. **Artifacts**: `research/energy/candidates/mix-1/spec.md`; REGISTRY row; no `probe/energy/mix-1/`.

## mix-2 — mixed unknowns, 6 DOF (mean + first + second central moments)

1. **id / family**: `mix-2`; full-moment 6-DOF broken-P2 energy family; = Taylor-basis DG(P2) energy reading.
2. **Formulation** (spec.md §energy, §variables, §fluxRule):
   - Per cell: `ū_K` (1), `g_K` (2), and 3 second-moment DOFs `q_j = ∫_K ψ_j u dx` with `{ψ_j}` L²-orthogonal to `span{1,x,y}`; **6 DOFs/cell**. Reconstruction `v|_K = ū_K + g_K·(x−x_K) + Σ_{j=1}^3 q_j ψ_j`. Bijection on P2. Note `c₀ = u(x_K) ≠ ū` in Taylor basis (warning in spec).
   - Energy: `E = Σ_K ½∫_K ∇v·Λ_K∇v dx + Σ_σ η_σ/(2h_σ)∫_σ [v]² ds − Σ_σ ∫_σ {Λ∇v·n}[v] ds`.
   - Flux: same single-valued `F_σ = (η_σ/h_σ)∫_σ[v] − ∫_σ{Λ∇v·n} = −∂e_σ/∂ū_{K'}`; `∂E/∂ū_K = Σ_σ εF_σ`. Moment equations include `∂e_σ/∂g_K` and `∂e_σ/∂q_j^K` explicitly.
   - Stabilization: `η_σ = ĥ C_inv σ_max(Λ)`, **one free ĥ** (P4 nonempty). Quadrature: cell degree ≥4 (constant Λ; degree 2), face ≥4.
   - Boundary/load: not specified beyond the general face-flux statement.
3. **Claims / scope**: P2 exact reproduction; energy `O(h²)`, L2 `O(h³)`; P3 impossible; kernel = constants; **exactly SIPG-DG(P2) up to invertible basis transform**; no new method (judged to die if novelty required); target higher order (limited to P2).
4. **Actual verdict / evidence**: **unverified (spec only; no probe artifacts)**. REGISTRY 待验证. No gates run; no numbers. (Spec's self-declared weak point: method novelty = 0; c₀≠ū pitfall on non-parallelogram cells.)
5. **Lean status**: not found.
6. **Artifacts**: `research/energy/candidates/mix-2/spec.md`; REGISTRY row; no `probe/energy/mix-2/`.

## dual-1 — Delaunay–Voronoi box energy (cotan/TPFA energy)

1. **id / family**: `dual-1`; dual-mesh box energy family; unknown is box average `u_a = ū_{D_a}` (1 per Delaunay vertex/box); no other global DOFs.
2. **Formulation** (spec.md §energy–§parameters):
   - Delaunay triangulation with Voronoi dual boxes; for edge e=[x_a,x_b], dual flux edge e*⊥e, `τ_δ = λ_e|e*|/|e| = λ_e·½(cot α_e + cot β_e)`, `δ_e = u_b−u_a`.
   - Base energy `E = ½Σ_e τ_δ δ_e² = ∫_Ω |∇(I₁u)|²_Λ` (exact cotan identity; `I₁` = P1 interpolant).
   - Enrichment (curvature moment): `E₂ = E + ½Σ_e (λ_e/(12h_e)) m_e²`, `m_e` = curvature moment (second difference / `Δ²u`-type, affine-zero, quadratic `= h²p''`); explicitly not a free Dirichlet bubble.
   - Flux: `F_{ab} = ∂E/∂u_a = τ_δ(u_a−u_b)` = classical box flux through e*; single-valued; `F_ab = −F_ba` and `Σ_a ∂E/∂u_a ≡ 0`.
   - Parameters: **zero numerical parameters**; `τ_δ` from geometry; enrichment coefficient `1/(12h)` from 1D anchor; scope Λ=λ(x)I or mesh-matched orthogonal anisotropy; Delaunay orthogonality assumed.
   - Boundary/load: only box balance `Σ_b τ_δ(u_a−u_b) = |D_a|f_a` stated; finite-domain boundary treatment not specified.
3. **Claims / scope**: base exactly P1 in energy and flux; P2 energy exact only after enrichment on balanced meshes; 2nd-order format; explicitly not k≥3. 1D anchor: for `p=x²/2`, energy gap `−h²/12` (exact rational), enrichment brings gap to `O(h⁴)`. Bubble enrichment proven ineffective (claim).
4. **Actual verdict / evidence**: **unverified (spec only; no probe artifacts)**. REGISTRY 待验证. No gates run; design claims (P1, kernel, enrichment, zero-parameter) untested. Stated self-risk: curvature-moment enrichment coefficient generality and Delaunay assumption.
5. **Lean status**: not found.
6. **Artifacts**: `research/energy/candidates/dual-1/spec.md`; REGISTRY row; no `probe/energy/dual-1/`.

## dual-2 — median-dual box energy + anchored cross terms (general polygons)

1. **id / family**: `dual-2`; median-dual box energy on general star-shaped polygons (no Delaunay assumption); unknown is cell average `ū_K` only.
2. **Formulation** (spec.md §energy–§parameters):
   - `Δ_σ = ū_L−ū_K` single-valued face jumps; `d_n = (x_L−x_K)·n_σ`, `d_t = (x_L−x_K)·t_σ`.
   - `E = ½Σ_σ T_σ Δ_σ² + Σ_{(σ,σ')∈P} γ_{σσ'}Δ_σΔ_{σ'}`, `T_σ = λ_σ|σ|/d_n` (series resistance; equivalent `|σ|n^TΛn/d_n`).
   - `γ = γ^⊥ + γ^curv`; `γ^curv = +1/(12h)` (1D curvature anchor); `γ^⊥ = −λ|σ|·d_t/(d_n·Δx_t)` for non-orthogonality (geometry-anchored).
   - Flux: `F_{K,σ} = ε_{Kσ}∂E/∂Δ_σ = ε_{Kσ}F_σ`; `F_σ = T_σΔ_σ + Σ γ_{σσ'}Δ_{σ'}`; single face coefficient (not cell-side split).
   - Parameters: **zero fitted parameters** (T, γ geometry/1D anchor); restrictions: star-shaped + chunkiness, small non-orthogonality `|ψ| ≤ ψ₀`, Λ=λI or N*-matched anisotropy.
   - Boundary/load: cell balance `Σ_{σ⊂∂K}F_{K,σ} = |K|f_K`; explicit boundary/load construction not developed.
3. **Claims / scope**: P1 identity-level antisymmetry (`F_{K,σ} = −F_{L,σ}` from single-valued jumps); P2 kernel=constants for the two-point part, but **positive definiteness of the cross-term perturbation is an open conjecture** (self-declared biggest risk); P1 flux reproduction after γ^⊥; P2 **energy-level** reproduction only (1D anchor gap `−h²/12` closed by curvature term); no face-flux P2 precision; 2nd order; explicitly not k≥3. 2D general-polygon full γ closure is an open engineering item.
4. **Actual verdict / evidence**: **unverified (spec only; no probe artifacts)**. REGISTRY 待验证. No gates run; no spectral positivity check; no patch tests. Note spec's `γ^⊥` formula contains `D_r`-type structure; no numbers beyond 1D anchors.
5. **Lean status**: not found.
6. **Artifacts**: `research/energy/candidates/dual-2/spec.md`; REGISTRY row; no `probe/energy/dual-2/`.

## lsf-1 — pure strong-form LSFEM residual energy + face jump term

1. **id / family**: `lsf-1`; residual-energy family (PDE residual squared, not gradient energy); unknowns after static condensation: cell means `ū_K` (1/cell). Auxiliary `p_K∈P_k` per cell with mean constraint `(1/|K|)∫ p_K = ū_K`; no face DOFs. Requires **k≥2** (k=1 residual is `−f` independent of p).
2. **Formulation** (spec.md §energy, §variables, §fluxRule):
   - `E(u) := min_{p∈A(u)} \hat E(p)`, `A(u) = {p: p_K∈P_k, (1/|K|)∫_K p_K = ū_K}`;
   - `\hat E = Σ_K ∫_K (∇·(Λ_K∇p_K)−f)² dx + Σ_σ a_σ∫_σ[p]_σ² ds + Σ_σ b_σ∫_σ[q·n̂]_σ² ds + BC term`, `q := −Λ∇p`; default `b_σ=0`; `b>0` tightens kernel but breaks P3 reproduction at material interfaces.
   - Flux via envelope/Lagrange multiplier `μ_K`: `∂E/∂ū_K = μ_K = Σ_{σ⊂∂K} ε_{Kσ}F_σ`, `F_σ = 2a_σ∫_σ[p]_σ* ds` (boundary `2a_σ∫(p_K*−g_D)`).
   - Boundary/load: BC penalty terms referenced; Dirichlet boundary jump `[p] = p_K−g_D`; load enters through `f` in the residual.
   - Parameters: **P4 nonempty** — `a_σ ≈ \hatα max(Λ_K,Λ_L)/h_σ` (`\hatα = Θ(1)`, not proved), `b_σ = \hatβ h_σ/Λ_σ` (default 0), BC weights; condition number `κ=O(h^{-4})`.
3. **Claims / scope**: P3(k) exact for `u_ex∈P_k` (single global polynomial, piecewise-constant Λ aligned with material interfaces, `b=0` or `[Λ]=0`); P3(k+1) explicitly not claimed (`u_ex=x^{k+1}` has positive residual lower bound; zero-energy reproduction degree exactly k). P1 structural (identity-level single-valued defect flux, face-local) vs **physical flux dead**: at exact data `[p]*=0 ⇒ F_σ≡0` while physical flux ≠ 0; `F` is a defect flux. Kernel `= \overline{D_h}` with `dim ≥ 2k+1` (for constant Λ and b>0, dim = 2k+1; k=2 gives 5); with b=0 and material interfaces, extra kink modes (≥6 for k=2). Because kernel contains linears, `Σ∇u` is invisible to the energy.
4. **Actual verdict / evidence**: **unverified (spec only; no probe artifacts)**; REGISTRY 待验证（预期证伪）. Audit §1 records a **construction-level structural refutation** (constant blindness: residual/balance terms are invariant under cellwise constant shifts, so only the `[p]` term sees u; physical-flux reading fails and kernel is fat) but explicitly "待机器确认" (not machine-confirmed). No gates run; no numerical minimum counterexample recorded.
5. **Lean status**: not found.
6. **Artifacts**: `research/energy/candidates/lsf-1/spec.md`; REGISTRY row; audit §1; no `probe/energy/lsf-1/`.

## lsf-2 — conservative-residual enhancement: independent face flux + hard balance constraint

1. **id / family**: `lsf-2`; residual-energy family with **single-valued face flux** `q̂_σ∈P_r(σ)` and hard cell balance multiplier `ν_K∈ℝ` (saddle-point). Nominal cell mean `ū_K` (1/cell), auxiliary `p_K∈P_k`, `q̂_σ`, `ν_K`.
2. **Formulation** (spec.md §energy, §variables, §fluxRule):
   - `L(p,q̂,ν) = Σ_K∫_K(∇·(Λ_K∇p_K)−f)² + Σ_σΣ_{K∈{σ±}} c_σ∫_σ(q̂_σ+Λ_K∇p_K·n_σ)² + Σ_K ν_K(Σ_{σ⊂∂K}s_{Kσ}∫_σ q̂_σ + ∫_K f) + BC`;
   - `E(u) := min_{p∈A(u)} min_{q̂} max_ν L`; `s_{Kσ}=+1` if `n̂_σ` is outward of K.
   - **Constant-blindness lemma**: `p_K→p_K+c_K` leaves every term invariant (residual, recovery, balance, BC) ⇒ `∂E/∂ū_K ≡ 0` for all u,K (spec fluxRule boxed).
   - Constraint layer: `Σ_σ s_{Kσ}∫_σ q̂_σ = −∫_K f` gives true physical local conservation; shared `q̂` gives definition-level antisymmetry.
   - Parameters: `c_σ ≈ Λ_σ/h_σ` (F-1 open), `ν_K` free multiplier, BC weights; residual condition number `O(h^{-4})`.
3. **Claims / scope**: P3(k) exact for `u_ex∈P_k` in the `(p,q̂)` layer; zero-energy reproduction degree exactly k; P1 structural physical conservation in the constraint layer; but **energy-derivative layer dead**: `F = ∂E/∂u ≡ 0` identically and u-layer kernel = all u-space (`nullity = N_cell`). Declared structural dichotomy: in residual-energy family, (i) u-layer activity, (ii) F = physical flux, (iii) face-local antisymmetry cannot all hold — lsf-1 gets (i)(iii), lsf-2 gets (ii) via constraints and loses (i). Not an OP-1 energy format. No novelty beyond this structural conclusion.
4. **Actual verdict / evidence**: **unverified (spec only; no probe artifacts)**; REGISTRY 待验证（预期证伪）. Audit §1: construction-level structural refutation (constant blindness), pending machine confirmation. No gates run; no numerical values.
5. **Lean status**: not found.
6. **Artifacts**: `research/energy/candidates/lsf-2/spec.md`; REGISTRY row; audit §1; no `probe/energy/lsf-2/`.

## cart-1 — Cartesian equidistant compact 4th-order energy

1. **id / family**: `cart-1`; Cartesian structured-grid compact energy family (Hermitian/compact 4th order); **only** cell averages `ū_{ij}` as unknowns; no added DOFs.
2. **Formulation** (spec-canonical.md §1–§2; spec.md §energy):
   - 1D: `E = (1/(10080 h)) Σ_iΣ_{s,t=−2}^{2} Ã_{s,t} ū_{i+s} v̄_{i+t}` with symmetric 5×5 integer kernel `Ã` (row `s=−2`: 82, −685, 219, 449, −65; central structure listed in spec). 2D: `E = S_x⊗M_y + M_x⊗S_y`, `M` = 1D exact mass type built from `D_r` moment formula.
   - Face flux: `F_{i+1/2} = (1/h)Σ_{m=0}^{3} c_m(ū_{i−m}−ū_{i+m+1})`, `c = (259/288, 5/32, −119/1440, 13/2016)`; 2D flux uses transverse mass `M^y` (5-point); `r = D_h^T F̂` exact (`κ_m=γ_m−γ_{m+1}`).
   - Symbol: `ρ(θ) = t(1260+420t−189t²−65t³)/630`, `t=1−cosθ ∈ [0,2]`; `q(t)>0` on [0,2] (simple bound `q ≥ 740 > 0`); kernel = constants. 2D symbol `K=ρ(θ)m(φ)+m(θ)ρ(φ) ≥ 0`, zero only (0,0); mass symbol `m(θ) ≥ 1`.
   - Parameters: **empty**; all coefficients are unique rational solutions + h scaling. P4 uniqueness: w=1 infeasible, w=2 unique.
   - Boundary/load: **OPEN** sections in spec-canonical (§5 Load, §6 Boundary) — no construction/evidence; only periodic symbol is proved. Scope: Cartesian equidistant tensor grids, Λ=I (diagonal constant trivially; rotated anisotropy excluded; non-equidistant/non-orthogonal/variable coefficients outside).
3. **Claims / scope**: Q4 per-cell exact in 1D (15 monomial pairs) and 2D via rank-1; order 4; sharpness: P5/P6 residual nonzero ((5,1),−4; (5,5),697/63; (6,1),−12); zero parameters; kernel=constants; expected 4th-order (high-order claimed, novelty limited to compact construction on Cartesian grids).
4. **Actual verdict / evidence**: **partial** (audit §5; REGISTRY "待验证（独立抽查绿；裁决 partial）"). Independent exact rational spot check (`reports/evidence/cart1_spotcheck.{py,out}`) verifies: symmetry of Ã; `Toeplitz(Ã)/10080` coefficients; symbol closed form and positivity sampling (`q` on [0,2], min values 1260/824/1441.8); 1D flux divergence identity `κ(γ(c))=κ(Ã)`; P4 per-cell exactness (15 monomial pairs all zero); sharpness; 2D mass symbol `m(t)≥1` (sampled, min=1 at t=0). Still OPEN: finite-domain boundary closure, load functional compatibility, Λ class (only Λ=I; no mixed derivative term), 2D energy rank-1 argument, uniform spectral bound in generalized norm; no numerical convergence run recorded. Evidence level **E0** (exact spot check).
5. **Lean status**: not found (no Lean artifact).
6. **Artifacts**: `research/energy/candidates/cart-1/spec-canonical.md`, `spec.md`; `reports/evidence/cart1_spotcheck.{py,out}`; `reports/energy-workflow-audit-2026-12-14.md` §3, §5, §6; REGISTRY row.

## cart-2 — Cartesian equidistant compact 6th-order energy

1. **id / family**: `cart-2`; same Cartesian compact pipeline at P6; only cell averages; 7-point kernel (half-width 3).
2. **Formulation** (spec.md §energy, §fluxRule, §kernel):
   - 1D: `E = (1/(119750400 h)) Σ_iΣ_{s,t=−3}^{3} Ẽ_{s,t} ū_{i+s}v̄_{i+t}` with symmetric 7×7 integer kernel (e.g. Ẽ_{0,0}=83216440, Ẽ_{±1,±1}=93893400, Ẽ_{±1,0}=−46568040; full table in spec). 2D: `E = S_x⊗M_y + M_x⊗S_y`, `M` = P6-exact mass type from `D_0..D_6`.
   - Flux: `F_{i+1/2} = (1/h)Σ_{m=0}^{5} c_m(ū_{i−m}−ū_{i+m+1})`, `c = (300361/259200, 172429/1814400, −488137/3628800, 415999/10886400, −50747/10886400, 34301/119750400)`; derived by `κ_m=γ_m−γ_{m+1}`.
   - Symbol: `ρ(θ) = t(3742200+1247400t+436590t²−265320t³−90453t⁴−34301t⁵)/1871100`, `q(t) = (3742200−265320t³)+t(1247400−90453t³)+t²(436590−34301t³) ≥ 1619640+523776t+162182t²>0`; `ρ(π)=6631840/1871100 ≈ 3.5444`; hence kernel=constants. Mass symbol `m(θ)` with `m(0)=1`, `m(π)≈1.0627`, `m≥1` (sampled).
   - Parameters: empty (all rational constants, unique solution; w=3; w=2 incompatible). Scope: Cartesian equidistant tensor only; non-equidistant/non-orthogonal/variable coefficients out.
   - Boundary/load: no construction/evidence stated (same OPEN issues as cart-1).
3. **Claims / scope**: Q6/P6 per-cell exact (28 monomial pairs), order 6; sharpness P7×P7 fails ((7,1),(7,7),(8,1)); kernel=constants; zero parameters; wider stencil (1D half-width 6, 2D face patch 12×7) is the declared cost. Unique kernel; positive symbol proved by grouping inequality.
4. **Actual verdict / evidence**: **unverified (spec only; no probe artifacts)**. REGISTRY status 待验证. No exact spot check or numerical run on disk; P6 exactness, uniqueness, positivity sample are design claims only.
5. **Lean status**: not found.
6. **Artifacts**: `research/energy/candidates/cart-2/spec.md`; REGISTRY row; no `probe/energy/cart-2/`.

## wex-1 — face-jump cross energy designed in W space (SDP)

1. **id / family**: `wex-1`; face-face cross-term family, reparameterized by face weights `W`; unknowns cell averages `ū_K`; face variables `z=G_h u` (oriented jumps; Dirichlet `z_σ = ū_K−ĝ_σ`, `ĝ_σ = (1/|σ|)∫_σ g`). No auxiliary variables.
2. **Formulation** (spec.md §energy–§parameters):
   - `E(u) = ½ z^T W z`, `W=W^T`; `φ = ∂E/∂z = Wz`, `r=G_h^Tφ`, `F̂_σ = −φ_σ`; P1 identity `r=D_h^T F̂`. **W not hand-written**: two-stage convex design on a face patch: (i) energy rows for all P2 pairs (`Σ_{σ,τ} z_σ(p_a)W_{στ}z_τ(p_b)=Σ_K∫∇p_a·Λ∇p_b`), plus flux rows `Σ_τ W_{στ}z_τ(p_j) = −∫_σ λ∇p_j·n` (adaptive degradation if infeasible); (ii) `c* = max{c: W ⪰ c W_ref}`, `W_ref=diag(|σ|/d_σ)`, then `W = argmin||W||_F` at `c=c*`.
   - 1D anchor `W = (1/(6h))tridiag(1,4,1)`; 2D Cartesian anchor `W^{xx}=W^{1D}(h_x)⊗M̂^y`, `M̂ = (h_y/120)[[148,−41,13],[−41,202,−41],[13,−41,148]]` (spec text; probe notes literal matrix is not Toeplitz and uses "middle-row stencil" reading — fog). Parameters claimed empty (all determined by design/geometry; `c*` is output, not knob). Dirichlet boundary uses single-sided `z_σ=ū_K−ĝ_σ`; load is cell-integral quadrature.
3. **Claims / scope**: P2 **energy exact** for all admissible grids (21 rows); P2 flux exact only on locally width-balanced class; P3 flux/residual graded; P1 identity-level; kernel=constants (topological, free); uniform stability certificate `A_h ⪰ c A_ref` with c h-independent; zero tuning parameters. Test scope: shape-regular polygons (tri/quad/pentagon, perturbed, narrow strips), piecewise-constant `Λ=λ_K I` aligned with faces; full tensor Λ belongs to anq-1.
4. **Actual verdict / evidence**: **refuted** (REGISTRY; `docs/numerical-experiments.md` wave 2; numerical verdict 64 green / 24 red, evidence E0+E1).
   - **P1 literal boundary formula false**: spec's `F̂_σ = −ε_{Kσ}φ_σ` on Dirichlet boundary contradicts `r=D_h^T F̂`; gap `r−D^T F̂ = ±2φ_∂ ≠ 0` (Lean `wex1_p1_mismatch_identity`, `wex1_p1_boundary_flux_formula_false`; 1D 3-cell u=0, ĝ=(1,0,0,0) gives −4/3). Fixed sign `F̂=+εφ` makes it identity (`wex1_p1_corrected_green`).
   - **P3 flux vs energy incompatible**: 2D `(xy,xy)` on width-balanced Cartesian: if P2 flux rows hold, E is pinned to `∫|∇xy|² − h²/6`; forced energy row gives mismatch `−h²/6`: n=4 −0.010416667, n=8 −0.002604167 (Lean `wex1_p3_flux_energy_incompatible`, `wex1_p3_pinned_gap`). Therefore balance-class P2 face-flux claim false; flux level must degrade to P1. Feasible degraded design rows: `energy P2 + residual P2 + flux P1` all ≤8e-15 on 4×4 Cartesian/perturbed checks; `c*=0.879–0.957`, cond(W)=2.7–3.5.
   - **Other red**: 1D anchor reproduction fails (max|ū_h−p̄| = 1.0, 1.0, 0.833 at n=4; 1.0, 1.25, 1.208 at n=8); 1D manufactured-solution rates L2 −1.065 (energy 1.992 green, flux 1.822 red); W-space no-go not reproduced (gentle asymmetry gap ~2e-15), triggering spec F4 scope redraw; M̂ literal ambiguity. P2 kernel/stability green: periodic 1D n=3,4,5 nullity=1; Dirichlet nullity=0 (λmin 1.318669, 1.162967); 2D Dirichlet SPD (2×2 λmin 6.0; 3×3 2.4241); generalized stability lower bounds h-independent: equidist 1/3, narrow-r2 0.2917, narrow-r4 0.1458 (slope 0.000); bare Euclidean λmin decays as expected and is not used. Evidence level E0+E1. `schemeStatus` invalid/refuted; target not met.
5. **Lean status**: `probe.lean` compiles (53 theorem declarations; 23 axiom-print lines all `[propext, Classical.choice, Quot.sound]`; 0 sorry per file/notes); `refute.lean` has `wex1_p1_mismatch_identity`, `wex1_p1_witness_values`, `wex1_p1_witness_mismatch`, `wex1_p1_boundary_flux_formula_false`, `wex1_p1_grad_witness`, `wex1_p1_corrected_green`, `wex1_p3_pinned_value`, `wex1_p3_pinned_gap`, `wex1_p3_flux_energy_incompatible`; 0 sorry, only standard three axioms (lake-lean-output.txt).
6. **Artifacts**: `research/energy/candidates/wex-1/spec.md`; `probe/energy/wex-1/{spec.md,probe.py,probe.lean,refute.lean,findings.md,findings-summary.md,verdict-num.json,results.csv,lake-lean-output.txt,mutation.log}`; `docs/numerical-experiments.md` wave-2 rows; REGISTRY row.

## anq-1 — full-tensor Λ Q_k tensor energy with mixed blocks

1. **id / family**: `anq-1`; structured-grid Q_k tensor energy via a uniform Gauss-gradient construction; global unknowns cell averages `ū_{ij}`; face variables `z=G_h u` (x/y jumps); no auxiliary DOFs.
2. **Formulation** (spec.md §energy–§parameters):
   - Reconstruction `R_K u` is a Q2 tensor polynomial on a 3×3 cell window: per-direction `a_0 = ū−δ²ū/24`, `a_1 = Δ_wū/(2h)`, `a_2 = δ²ū/(2h²)` (tensor products).
   - `E(u) = Σ_K 𝔊_K[(∇R_K u)^T Λ (∇R_K u)]`, `Λ=[[a,b],[b,c]]≻0`; exact per-cell polynomial moments `∫_K (x−x̄)^{2i}(y−ȳ)^{2j} = h_x^{2i+1}h_y^{2j+1}/(4^{i+j}(2i+1)(2j+1))`; expands as `aE_xx+2bE_xy+cE_yy`; mixed block `W^{xy}` arises automatically; `E=½z^T Wz` (spec has a factor-2 display conflict; probe adopts `E:=½z^T Wz`).
   - `φ=∂E/∂z=Wz`, `F̂_σ=−φ_σ=−(Wz)_σ`, `r=G_h^Tφ=D_h^T F̂`; boundary single-sided `z_σ=ū_K−ĝ_σ`.
   - 1D anchor `W^{1D}=(1/(6h))tridiag(1,4,1)`, `M̂=(h/120)[[148,−41,13],[−41,202,−41],[13,−41,148]]`. Parameters empty (Λ data, k family index); quadrature claimed k+1 Gauss (literal (spec) k-point rule later fails at k=3).
   - Scope: Cartesian tensor grids (1D equidistant; 2D separately equidistant), constant full tensor Λ including rotations; periodic/Dirichlet; Q_k, k=2 anchor, k≥3 same rule. Boundary: `ĝ_σ` face average; load `b_K=∫_K f` quadrature.
3. **Claims / scope**: Q_k/Q2 **energy exact** (including mixed derivative term), Q2 flux exact, Q2 residual exact, kernel=constants, generalized eigenvalue bracket `[λ_min(Λ), λ_max(Λ)]` h-independent, `(A_I,A_ref)` lower bound h-independent, zero hand parameters, k≥3 family by quadrature `deg≤2k−2`.
4. **Actual verdict / evidence**: **partial numerically / refuted as claimed full P3** (probe: status partial, 31 green / 13 red; REGISTRY: both wex-1/anq-1 refuted with Lean counterexamples; evidence E0+E1).
   - **F2 Q2 flux false**: 7 of 9 monomials exact, containing full P2; missing `x^a y²` (a=1,2): for Λ=(2,1,3), (1,2) defect 5/6, (2,2) defect 15/2; for Λ=(3,−2,5) (2,2) defect 12. Lean `«anq-1_p3_false»`, `«anq-1_p3_residual_exact_false»`, `«anq-1_p3_isotropic_false»`; flux degraded to P2+; residual consistency-4 defect 5/3 (Λ=(2,1,3), p=x²y²) or 2/3 (Λ=I).
   - **Boundary red**: Dirichlet 9×9 boundary row 4441.8; boundary reaction flux missing 5804.5; row distance 1 polluted 30.9; even with oracle ghost, boundary row still missing 4103 (half-weight D2 defect); reproduction global max 2919. Boundary closure judged a construction gap, not claimed.
   - **k=3 red**: literal k-point Gauss fails `xy³` energy by −1/2800; fixing to `deg≤2k` (4-point / 16×16) gives exact 0; Lean `«anq-1_F6_false»`, `F6_defect_value`. Factor-2 display discrepancy (spec `E=Σ𝔊` vs `½z^TWz`) recorded separately.
   - **Surviving**: P1 `r=D^T F̂` exact periodic+Dirichlet; kernel nullity periodic 1/1/1, Dirichlet rank 9/9; generalized eigenvalue excursion 0.000e+00 over θ×contrast; (A_I,A_ref) lower bound 1/3 at N=8/16/32; energy Q2 81 pairs ×3 Λ exact; periodic rates L2 2.007, energy 2.004, flux 1.998 (N=8..64); M1–M6 mutations killed (e.g., b→0 gap −2, quadrature −1/3, a_0 defect 1/48, M4 18 face antisym break, M6 0.112, load 2% perturbation 2.01→0.41).
5. **Lean status**: `probe.lean` 27 theorems, `lake env lean` exit 0, all 27 `#print axioms` only `[propext, Classical.choice, Quot.sound]`, 0 sorry/admit/axiom/opaque; `refute.lean` has `«anq-1_p3_false»`, `«anq-1_p3_residual_exact_false»`, `«anq-1_p3_isotropic_false»`, `«anq-1_F6_false»`, `F6_defect_value` (0 sorry, standard axioms); 2D tensor-product Q_k closure left as B-type formalization gap (not a mathematical obstruction).
6. **Artifacts**: `research/energy/candidates/anq-1/spec.md`; `probe/energy/anq-1/{spec.md,probe.py,probe.lean,refute.lean,findings.md,findings-lean.md,verdict-num.json,results.csv,lean-build.log}`; `docs/numerical-experiments.md` wave-2 rows; REGISTRY row.

## cm-sipg-p1 — cell-moment SIPG(P1) baseline

1. **id / family**: `cm-sipg-p1`; cell-moment coordinate baseline for SIPG(P1); spec_id `cm-sipg-p1-v1`, SHA-256 `2ea6702633ed571339e15ee2118cb022b9f01966269b0ee64531bfd7f14ae9d1`; scope periodic unit square, uniform Cartesian squares, scalar Λ=I, exact face integrals. Global unknowns: 3 physical cell moments per cell.
2. **Formulation** (spec.md §Cell moments, §Energy):
   - `m_K^0 = h^{-2}∫_K u`, `m_K^x = 12h^{-4}∫_K(x−x_K)u`, `m_K^y = 12h^{-4}∫_K(y−y_K)u`; reconstruction `p_K = m_K^0 + m_K^x(x−x_K) + m_K^y(y−y_K)` (unisolvent for P1 on a square; local determinant 1/16).
   - `a_h(p,v)=Σ_K∫_K∇p·∇v − Σ_σ∫_σ({∂_n p}[v]+{∂_n v}[p]) + (4/h)Σ_σ∫_σ[p][v]`, `E_h=½a_h(p(m),p(m))`, `[p]=p_K−p_L`, `{∂_n p}=½(∇p_K+∇p_L)·n_σ`.
   - Numerical flux `F̂_σ = −{∂_n p} + (4/h)[p]`; single-valued by definition; cell balance from constant test function with SIPG consistency terms retained.
   - Penalty **fixed at 4/h** (not derived); load functional exists in v1 but explicit load assembly excluded from scope (periodic).
3. **Claims / scope**: P1 design claim (single-valued face flux, orientation sign); P2 symmetry immediate, coercivity of penalty 4 open (no mesh-uniform proof); P3 affine fields exact, expected second order, no high-order claim; P4 **not passed** (4 treated as explicit design parameter); novelty none (invertible local basis change of SIPG(P1)).
4. **Actual verdict / evidence** (report.md; verdict-num.json; HANDOFF.md):
   - E0 exact rational 2×2 periodic patch (12 unknowns, penalty 4): symmetry exact; constant kernel; rank 11/12, kernel dim 1; mean-zero principal block 11 positive exact LDL pivots, min 273/544; cell-mean residual equals oriented face-flux balance; orientation reversal leaves matrix invariant; **mutation penalty 4→0 kills the patch assertion**.
   - E1 manufactured periodic `u=sin(2πx)sin(2πy)`, load `8π²u`, n=4,6,8,10,12,16,20: L2 errors 0.19265, 0.12085, 0.08050, 0.05649, 0.04144, 0.02471, 0.01627; observed rates 1.150, 1.412, 1.587, 1.700, 1.797, 1.873 (trend to 2, not asymptotic proof).
   - Report verdict: finite-patch algebra passes; periodic uniform-grid numerical study consistent with second order; **general coercivity/convergence and P4 remain open; no novelty**. No schemeStatus/targetStatus fields recorded; status = validated baseline / `open` general claims (P4 not passed). Evidence E0+E1.
5. **Lean status**: not found (no Lean formalization).
6. **Artifacts**: `research/energy/candidates/cm-sipg-p1/{spec.md,report.md,verdict-num.json,HANDOFF.md,verify_patch.py,convergence.py}`; `docs/numerical-experiments.md` cm-sipg-p1 rows; REGISTRY baseline row.

## wg-stab — weak-Galerkin weak-gradient energy + geometrically scaled convex stabilization

1. **id / family**: `wg-stab`; weak-Galerkin (WG/DDR family) weak-gradient energy with convex jump stabilization; unknowns after exact static condensation: face trace moments `v_{b,σ}^i`, `i=0..k` (shared single-valued, `k+1` per face); cell variables `v_K∈P_k(K)` condensed exactly. Not in the OP-1 cell-average class.
2. **Formulation** (spec.md §energy, §variables, §fluxRule):
   - Weak gradient: `(∇_w v|_K,φ)_K = −(v_K,div φ)_K + ⟨v_b, φ·n_K⟩_{∂K}` for all `φ∈(P_k(K))^d`.
   - `E(v) = Σ_K ½∫_K Λ∇_w v·∇_w v dx + Σ_KΣ_{σ⊂∂K} ½ρ_σ∫_σ(v_K|_σ−v_{b,σ})² ds`, **`ρ_σ = (n̂_σ·Λ_σ n̂_σ)/|σ|`** (dimension-forced geometry scaling, no free multiplier).
   - Face flux `F̂_{K,σ} = ⟨Λ∇_w v_K·n_K,μ⟩_σ + ρ_σ(v_{b,σ}−v_K|_σ,μ)_σ`; face equation on solution gives `F̂_{K,σ}=−F̂_{L,σ}`; **antisymmetry only on the solution, not identity-level** (spec's declared first death point).
   - Boundary/load: Dirichlet face values substituted; boundary face treatment for Neumann unstated; load via `(f,·)`.
   - Parameters: `ρ` geometric only (P4 empty apart from it); no stability window.
3. **Claims / scope**: P1 only solution-level face equations (honest downgrade if identity required); P2 kernel filled by stabilization: `ρ>0` kernel=constants for any `ρ>0` (τ-independent), `ρ=0` fat kernel; P_k reproduction; nominal energy norm order k, L2 order k (conservatively; observed L2 k+1); P4 empty (geometry-only `ρ`); novelty not claimed (WG/DDR family).
4. **Actual verdict / evidence**: **refuted** (aggregate `probe/energy/_aggregate/verdicts.json`; report.md; FAILURES; numerical 58 green / 14 red / 4 n.a. plus red identity-level rows).
   - **P1 identity-level antisymmetry false** (minimum counterexample): k=0 two-unit-square patch, 7 faces, shared face f3, `u=e₃` gives `F̂_K0+F̂_K1 = 7/2 ≠ 0` (single sides 7/4 each); k=1 witness 115/16; green control: solution-state antisymmetry = 0. Lean theorem `«wg-stab_p1_false»`; flux sum equals the face-equation residual `∂Ê/∂u₃`. Solution-level max flux sums 4.4e-15 (quad k1), etc. green.
   - **P2 passes**: `ρ>0` kernel=1 for quad/tri k=1,2 (λmin values e.g. quad k1 6.25e-15, quad k2 −2.465e-15, tri k1 5.5e-17, tri k2 4.27e-15 — near numerical zero); `ρ=0` kernel explodes: 41 (quad k1), 57 (quad k2), 65 (tri k1), 97 (tri k2); λ₂ slopes recorded: quad k1 1.135, quad k2 −0.043, tri k1 1.326, tri k2 0.000.
   - **P3 passes**: P0–P3 reproduction max ≤2.3e-14; L2 rates quad k=1 1.996, k=2 3.003, k=3 4.004; tri k=1 2.002, k=2 3.002, k=3 4.002; energy rates 1.005/2.006/3.006 (quad) and 1.005/2.004/3.004 (tri). **P4 passes** (`{}` after ρ scaling, ρ scale test 3.8e-16). Mutations M1/M2/M5 etc killed; M6a under-integration not red (Gauss bandwidth) honestly noted.
   - **Conflict ruling**: numeric pass self-reported under weaker "solution-level" wording, but contract P1 requires identity-level; refuted. Evidence E0+E1. schemeStatus (implied) invalid/refuted.
5. **Lean status**: historical `probe.lean` **fails deterministically** (EXIT=1, 55 errors: missing `noncomputable`, untyped binder, `*ᵥ` elaboration; error-recovery produced `sorryAx`; 22/25 `#print axioms` contain sorryAx; lake-lean-output.txt). `refute.lean` compiles exit 0, 4/4 axioms only standard three, 0 sorry; contains `fluxSum_eq`, `fluxSum_uStar : fluxSum uStar = 7/2`, `«wg-stab_p1_false» : ¬(∀ u, fluxSum u = 0)`, `fluxSum_uSol : fluxSum uSol = 0`.
6. **Artifacts**: `research/energy/candidates/wg-stab/spec.md`; `probe/energy/wg-stab/{spec.md,probe.py,report.md,findings.csv,probe.lean,refute.lean,probe.log,lake-lean-output.txt}`; `probe/energy/_aggregate/verdicts.json` (verdict/wave); `docs/FAILURES-hofvm.md` wg-stab entry; `docs/numerical-experiments.md` repair-trio rows; REGISTRY row.

## hdg-schur — HDG face-trace energy + exact static condensation (Schur)

1. **id / family**: `hdg-schur`; hybridizable DG energy + exact Schur/static condensation (repair of aug-cond's projection defect); global unknowns after condensation: face trace moments `λ_σ^i`, `i=0..k` per face (shared single-valued); cell `(q_K,w_K)∈(P_k)^d×P_k` condensed exactly.
2. **Formulation** (spec.md §energy, §variables, §fluxRule):
   - Local block: `(Λ^{-1}q_K,r)_K = (w_K,div r)_K − ⟨λ_σ,r·n_K⟩_{∂K}`, `(div q_K,v)_K = (f,v)_K` for r in (P_k)^d (or RT_k, fog M1), v∈P_k.
   - Cell energy `E_K(q_K,w_K;λ) = ½∫_K Λ^{-1}q_K·q_K + ½Σ_{σ⊂∂K} τ_σ∫_σ(w_K−λ_σ)² − ∫_K f w_K`; `Ê(λ)=Σ_K min_{local block} E_K` (exact convex quadratic minimum, not projection); `S=∂²Ê/∂λ²` = Schur complement (symmetric by construction; PSD from convexity — claimed).
   - Flux `q̂ = Λ∇w_K·n_K + τ_σ(w_K−λ_σ)`; `F̂_σ = ∫_σ q̂·n_σ`; spec claims envelope identity `∂Ê/∂λ_σ` equals face moment of `Στ(w−λ)` (fog M2; later refuted as literal pairing).
   - Parameters: `τ_σ = (n̂_σ·Λ_σ n̂_σ)/|σ|` (geometry-forced, no free constant); P4 otherwise empty. Boundary Dirichlet trace substitution / Neumann natural (not wired in probe details).
   - Declared domain: local block (P_k)^d×P_k (fog M1), quad/tri n=8..64.
3. **Claims / scope**: P1 cell balance identity via div-matching and solution-level single-valued flux; P2 symmetry/PSD "free", kernel=constants τ-independent; P3 P_k reproduction, nominal L2 k+1 / energy k; repair of aug-cond projection death (`recon<1e-9`, regression target); P4 empty; no novelty beyond HDG/hybrid.
4. **Actual verdict / evidence**: **refuted** (aggregate verdicts.json; evidence E0+E1).
   - **Literal envelope identity false** (A-type): 1D single cell K=[0,1], Λ=f=τ=1, q∈P1, w∈P0, λ⁰=(0,0): block solution q*=x−1/2, w*=1/12; true `∂Ê/∂λ = −1/2`, spec literal `τ(w*−λ)=1/12`, defect −7/12; `∇_xE≠0` (δq coefficient 1/12, δw −5/6); block solution is not a stationary point of E_K; Lean `«hdg-schur_p1_false»`, `«hdg-schur_p1_grad_mismatch»`, `«hdg-schur_p1_false_2x2»`, `«hdg-schur_p1_not_localmin»`.
   - **P2 symmetry not free**: actual assembled matrix antisymmetric residual 5.32e-3 (quad) / 5.34e-3 (tri).
   - **P3 rates fail under τ scaling**: L2 final slope k=1 ≈0, k=2 = 2.00, k=3 = 2.00 (nominal k+1); control τ=|σ| restores 3.99 ⇒ death cause is τ geometric scaling (kills order) alongside literal envelope pairing. Reproduction (P3 first half) green: aug-cond regression tri k=2 p=x² recon=3.304e-13, global=9.314e-13 (aug-cond was 9.5e-4/3.1e-2); all tri/quad k=1..3 ≤1e-9.
   - **Surviving**: kernel=1 for τ=1, Λ/h, 10^6Λ/h (τ-independent); mutation τ=0 did not turn red as predicted (kernel dimension still 1 — prediction corrected); P4 parameters empty; partial binders hDT, hstab, CellKernelConst, hexact.
   - Evidence E0+E1; schemeStatus invalid/refuted.
5. **Lean status**: `probe.lean` exit 0, 21/21 axioms only standard three, 0 sorry; `refute.lean` exit 0, 9/9 axioms standard, 0 sorry; binders (hDT, hstab, CellKernelConst, hexact) are in-theorem assumptions, not placeholders; refute theorems listed above.
6. **Artifacts**: `research/energy/candidates/hdg-schur/spec.md`; `probe/energy/hdg-schur/{spec.md,probe.py,findings.md,results.csv,verdict-lean.json,probe.lean,refute.lean,lean-build.log,mutation1-schur-sign.txt,mutation2-antisym-const.txt}`; aggregate verdicts.json; FAILURES hdg-schur entry; numerical-experiments repair-trio rows; REGISTRY row.

## r3t-1 / r3t-1b-v2 — full-tensor Λ Q_k tensor energy with boundary redesign

1. **id / family**: `r3t-1`, with locked implementation `r3t-1b-v2` (spec-v2, specHash `08e1fd0da8738e4d9d4dab478c192c07112afabb7755d03f932d91f473509e86`); Cartesian full-tensor Λ Q_k tensor energy (anq-1 orthodox successor), global unknowns cell averages `ū_{ij}`, face variables `z=G_h u`; no auxiliary DOFs.
2. **Formulation** (candidates/r3t-1/spec.md; spec-v2.md §energy–§BOUNDARY):
   - Reconstruction Q_k: k=2 explicit `a_0=ū−δ²ū/24`, `a_1=Δ_wū/(2h)`, `a_2=δ²ū/(2h²)`; **E := ½z^TWz = ½Σ_K 𝔊_K[(∇R_K u)^TΛ(∇R_K u)] = ½a_h(u,u)** (½ convention forced; M7 mutation).
   - Quadrature: per-direction **k+1-point Gauss–Legendre, moments exact deg ≤ 2k** (fixes anq-1 k=3 −1/2800 defect); W blocks `[[W^{xx},W^{xy}],[W^{yx},W^{yy}]]` with mixed block from the same rule; anchors `W^{1D}=(1/(6h))tridiag(1,4,1)`, `M̂=(h/120)[[148,−41,13],[−41,202,−41],[13,−41,148]]`.
   - `φ=∂E/∂z=Wz`, internal `F̂_σ=−φ_σ=−(Wz)_σ`, `r=D_h^T F̂` identity; boundary:
     - **B2 main line**: `E_total=E+E_∂`, `E_∂=½z^TW_∂z` with support on boundary slots, coefficients required by (i) exact bilinear on boundary windows and (ii) boundary conjugate = exact one-sided flux; unique solvability or Farkas certificate required.
     - **B1 backup**: E unchanged; boundary flux row `F̂_σ := −2φ_σ + q_σ(ĝ)` (c=2 unique; q from Q2 consistency); P1-boundary only **definition-level**.
     - D1/D3 data separation: face slot `ĝ_σ`=face average, ghost cell average = cell average, corner ghost explicit cell average; no "average of two ĝ".
   - Parameters: empty (inherited anq-1; B1 c=2 unique; boundary stencil from Q2 consistency unique; quadrature k+1 points rule; ½ not a parameter). Load `b_K=∫_K f` quadrature (perturbation test for mutation).
   - Scope: Cartesian tensor equidistant grids, constant full tensor Λ, periodic/Dirichlet.
3. **Claims / scope**: P3a energy exact Q_k; P3b residual balance measured separately; P3c flux exact only P2+ (7/9 monomials incl. full P2), not Q_k; P1 interior identity, B1 boundary definition-level; P2 kernel=constants and generalized stability `[λ_min,λ_max]` mandatory (B2 W̃ recheck required); Dirichlet construction target; zero hand parameters; pre-registered rates period 2.0/2.0/2.0, Dirichlet-B1 2.0/2.0/2.0, Dirichlet gradient 1.0±0.4.
4. **Actual verdict / evidence** (`verdict-num.json`, closeout, FAILURES r3t-1b-v2 entry; evidence E0 patch checks + E1 periodic rates; **status = open**, `schemeStatus = open`, `targetStatus = not-met`):
   - Raw aggregate **53 green / 19 red**. B2 feasibility: 1D minimal support `S_min` Farkas infeasible (`rank(A)=3<rank([A|b])=4`, `y^Tb=1/2`); 1D enlarged support feasible but nullity=5; 2D 3×3 strip underdetermined **nullity=168** (300 unknowns) ⇒ B2 has no unique parameter-free stencil on tested patches; B1 is the locked boundary route. Lean refute theorems `r3t1_b2_farkas_witness`, `r3t1_b2_min_infeasible`, `r3t1_b2_min_not_unique`, `r3t1_b2_patch_two_sols`, `r3t1_b2_patch_x1_ne_x2`, `r3t1_b2_patch_not_unique`, `r3t1_p4_b2_unique_false` (0 sorry, standard axioms).
   - P1 interior energy derivative / incidence identity passes on exact finite assembled patches. **Dirichlet boundary strict energy-gradient contract not met**: B1 boundary flux is independently reconstructed, not the boundary component of the energy gradient (definition-level; `p1b_d2_rescale_defect`: `2×one-sided − exact = (2/3)a₂h ≠ 0`).
   - Periodic convergence (manufactured `sin(2πx)cos(2πy)`, Λ=(2,1,3), N=8..64): L2 **2.007**, energy **2.004**, flux RMS **1.998** (matches pre-registered 2.0). **Dirichlet B1 convergence**: L2 **0.845**, energy **0.830**, flux **0.662** at final refinement (N=8..32), missing the pre-registered second-order target; gradient diagnostic 0.414. This is independently visible and sufficient to close the route as a complete scheme. P3a local energy exactness (Q2, three tensors, interior/boundary/corner windows, exact rational) passes. P3c interior 7/9 with residual defects; P3c boundary B1 Q2 row 9/9 exact. P2 sampled checks pass: periodic 3×3, 4×3, 4×4 and Dirichlet 3×3; kernel/PSD/bracket; tested tensor/mesh scalings, not a general theorem. P4 no free tuning knob in registered formula; boundary B1 uniquely fitted to Q2 data.
   - Closeout decision: keep `r3t-1b-v2` as a **useful periodic Cartesian energy prototype / boundary obstruction record**, not the current complete route; full target open (does not prove every boundary-energy extension impossible).
   - Lean (probe): `probe.lean` 43 theorems, EXIT=0, all 43 `#print axioms` only standard three, 0 sorry; mutation h²/3→h²/4 killed. Binders explicitly listed (W.IsSymm/PSD/PosDef, p3_repro_2d_cond hX/hY, p4_gamma_unique); 2D full tensor-product Q_k assembly still a B-type formalization gap.
5. **Lean status**: see above; failure counterexamples in `refute.lean`; 0 sorry, standard axioms noted in artifacts. Earlier round-3 verdict was "conditional" but latest locked closeout (`research/energy/r3t-1b-v2-closeout.md`, FAILURES 2026-12-15) updates to open / target not met.
6. **Artifacts**: `research/energy/candidates/r3t-1/{spec.md,spec-v2.md}`; `probe/energy/r3t-1/{spec.md,probe.py,probe_core.py,probe.lean,refute.lean,probe.log,results.csv,verdict-num.json,findings.md,findings-lean.md,PREDICTED_ORDERS.md,proof-sketch.md,lean-build.log}`; `research/energy/r3t-1b-v2-closeout.md`; `docs/FAILURES-hofvm.md` r3t-1b-v2 entry; REGISTRY round-3 row.

---

## Summary table

| id | family | key feature | verdict | decisive evidence (short) | evidence level |
|---|---|---|---|---|---|
| mix-1 | mixed unknowns (3 DOF) | broken P1 + SIPG face terms; = SIPG-DG(1) | unverified (spec only) | no probe; REGISTRY 待验证; P2 reproduction impossible (`dim P2=6>3`), P4 ĥ free | none |
| mix-2 | mixed unknowns (6 DOF) | broken P2 + SIPG face terms; = SIPG-DG(P2) | unverified (spec only) | no probe; method novelty 0; c₀≠ū pitfall | none |
| dual-1 | Delaunay–Voronoi box | `E=½Στδ²` = P1 energy; curvature-moment enrichment | unverified (spec only) | no probe; 1D anchor gap −h²/12, enrichment +1/(12h); Delaunay-only | none |
| dual-2 | median-dual box (general polygons) | series Tσ + γ^⊥+γ^curv cross terms | unverified (spec only) | no probe; cross-term PD open; 2D γ closure open | none |
| lsf-1 | residual-energy LSFEM | `E=min ∫(divΛ∇p−f)² + a[p]²` | unverified; design-level refutation (audit) | constant blindness; F is defect flux (0 at exact data); kernel ≥2k+1 | design only |
| lsf-2 | residual-energy + face flux + hard balance | saddle `L`; physical flux only in constraint layer | unverified; design-level refutation (audit) | `∂E/∂ū≡0` identically; u-layer nullity=N_cell; no probe | design only |
| cart-1 | Cartesian compact 4th order | 5-point kernel, Q4 exact, flux c; zero params | **partial** | exact spot check: P4 15 pairs zero, flux identity, symbol positive; boundary/load/Λ OPEN | E0 |
| cart-2 | Cartesian compact 6th order | 7-point kernel, Q6 exact, unique; zero params | unverified (spec only) | no probe/spot check; symbol closed form and sharpness design claims | none |
| wex-1 | face-jump cross energy in W space | two-stage SDP W design; `F̂=−Wz` | **refuted** | P1 literal boundary sign gap 2φ∂; (xy,xy) flux/energy −h²/6 mismatch; rates fail | E0+E1 |
| anq-1 | Q_k tensor energy, full Λ mixed blocks | uniform Gauss-gradient construction; mixed W^xy automatic | **refuted** (NUM partial) | Q2 flux only 7/9 (defects 5/6, 15/2); boundary 4441.8; k=3 −1/2800 | E0+E1 |
| cm-sipg-p1 | cell-moment SIPG(P1) baseline | 3 moments, penalty 4/h, = SIPG(P1) | validated baseline / general claims open (P4 fail) | 2×2 exact patch rank 11/12, min pivot 273/544; rates 1.15→1.87 | E0+E1 |
| wg-stab | weak Galerkin + convex stabilization | `ρ=(n̂Λn̂)/|σ|`; fills kernel; P1 solution-level only | **refuted** | k=0 identity counterexample F̂₀+F̂₁=7/2; k=1 115/16; probe.lean EXIT=1 sorryAx | E0+E1 |
| hdg-schur | HDG trace energy + Schur | exact condensation fixes aug-cond projection | **refuted** | literal envelope false (−1/2 vs 1/12, −7/12); matrix asym 5.3e-3; τ rates k1≈0 | E0+E1 |
| r3t-1 / r3t-1b-v2 | full-Λ Q_k tensor, boundary redesign | ½ convention, deg≥2k, B2→B1, three-way P3 | **open** (periodic prototype; target not-met) | periodic 2.007/2.004/1.998; Dirichlet 0.845/0.830/0.662; B2 Farkas/nullity | E0+E1 |

Missing data / provenance gaps: no `probe/energy/{mix-1,mix-2,dual-1,dual-2,lsf-1,lsf-2,cart-1,cart-2}/` artifacts; no numerical verdict JSON or Lean files for those (lsf design-level refutation is audit text only); cart-1 has only the E0 independent spot check (no convergence run); cart-2 has no validation of any kind. For wex-1 there is no `verdict-lean.json` (Lean status read from `lake-lean-output.txt` and `refute.lean`); for anq-1 `verdict-num.json` has `status: partial` with no schemeStatus/targetStatus keys; wg-stab and hdg-schur have no candidate-level schemeStatus/targetStatus JSON (verdicts come from the aggregate report); cm-sipg-p1 records only E0/E1 and open obligations, no schemeStatus/targetStatus; r3t-1 numerical verdict is against locked `r3t-1b-v2` (specHash 08e1fd0d…), not the earlier unlocked `r3t-1` draft.
