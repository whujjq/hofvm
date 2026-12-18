# pf-rt-polygon-macro v1 — independent read-only audit (T2)

- **Auditor:** `polygon-auditor` (independent read-only; no adapter/spec/mesh/test/probe files edited).
- **Task:** shared task `task-2` (T2); date 2026-12-18 (Asia/Shanghai); final snapshot audited 23:48–23:50 CST.
- **Scope:** `research/energy/candidates/pf-rt-polygon-macro/spec.md`,
  `py/fvm_research/adapters/pf_rt_polygon_macro.py`,
  `py/fvm_research/polygon_meshes.py`,
  `py/tests/test_pf_rt_polygon_macro.py`, plus inherited
  `pf_rt_tri.py` / `quadrature.py` / `meshes.py` / `testkit.py` / `contract.py`;
  final T3 outputs `probe/energy/pf-rt-polygon-macro/*`; T4 outputs
  `HOFVM/PFRTPolygonMacro/MacroPressureSchur.lean` and
  `research/lean/pf-rt-polygon-macro-lean-2026-12-18.md`.
- **Read-only statement:** all independent scripts were written in `/tmp`; the only workspace writes by this
  auditor are this report and `.mimo-team/outbox/polygon-auditor.md`. The candidate was edited concurrently by
  `numeric-probe` (T3) and Lean assets by `lean-macro` (T4); the audit targets numeric-probe's declared stable
  snapshot (hashes below) and distinguishes preliminary in-flight findings in §6.

## 0. TL;DR（中文）

**裁决（final snapshot）：数值证据包与 Lean bridge 都已交付且内部诚实、结构代数 correctness 强；但按当前锁定
spec 的预注册目标不能给“通过”：存在两条数学/规范层面的 hard blocker，且均已在 T3 verdict 中如实标红。
建议 Lead 采纳 `targetStatus: limited`，并在归档前修订 spec §7.3/§7.6 或明确记录预注册目标 miss。**

1. **结构代数、守恒与 r=2 精确性通过独立复算。** `T`、`B_macro=B_fine*T`、`f_macro=T^T f_fine`、压力
   Gram、常数行（原始面关联 ±1、辅助内对角线严格 0、非空检查 True）、宏胞平衡=细三角平衡聚合、
   `gvec=M·1`、任意状态 incidence 均到 `1e-14`–`1e-16`。r=2 `poly2_iso/aniso` 三族 × 四边界
   24 行全部通过：通量 `4.2e-13`–`6.5e-12`、压力 `2.2e-15`–`1.3e-13`、cell balance `<=1.26e-11`、
   KKT `<=2.5e-13`。
2. **Blocker B1：spec §7.3 要求 r=1 通量接近机器精度，但该宏观构造数学上不可达。** 精确通量
   `q*` 在辅助 `RT_1` 空间且满足宏约束（`B_macro^T c_exact−f_macro≈1e-13`），但 r=1 精确压力是二次
   多项式，不在宏 `P_1(K)` 中；离散驻值条件需要 `u_h` 对 `u*` 的 `L2` 投影一致，故 `q_h≠q*`。
   实测三族 × 四边界的 24 行 r=1 通量全部红：`nonconvex_l_hanging` `0.589–1.518`、`hanging`
   `0.284–0.522`、`voronoi_mixed` `0.351–0.454`；r=1 压力投影误差 `~1e-2`（允许）。T3 已如实记录
   24 红行与 `poly1` 诊断（线性精确解 48 行全部 `≈1e-14`–`1e-12`）并解释机制；但 **spec 文字未改**。
3. **Blocker B2：spec §7.6 的 E1 目标 `pressure/flux order r+1 within 0.25` 对通量在两个阶都不成立。**
   独立五层 `hanging`（L0–L4）与四层 `voronoi_mixed`（L0–L3）实测：
   - r=1：压力拟合阶 `1.984`（hanging）/`1.958`（voronoi）通过；**通量 `0.990`/`0.983`，目标 2，差 1.0**。
   - r=2：压力 `3.013`/`3.024` 通过；**通量 `2.004`/`1.991`，目标 3，差 1.0**。
   - `smooth_var`、其余三种边界、`graded_hanging` 同向；9 个非分级 series 通量全部红，压力全部绿。
   机制：误差恒等式 `(Λ⁻¹(q_h−q*),v)=(u_h−u*,div v)`；宏 `P_r(K)` 对光滑 `u` 的 `L2` 误差 `O(h^{r+1})`，
   但 `||div v||/||v||~h⁻¹`，通量一致性项为 `O(h^r)`；同一辅助网格上的共形细网格 RT 诊断给
   `r+1/r+1`（r=1 拟合 `1.972/1.954`，r=2 `2.967/2.973`），支持“宏观压力空间导致通量降一阶”的归因。
   **未调参、未删失败层；T3 verdict 已标红并把目标保持锁定；Lead 必须决定修订目标或改格式。**
4. **守恒/SPD/核/参数纯度：通过（有限 patch 诊断）。** 守恒 16 行全过、变异翻边界通量符号
   `3.3e-12→0.955` 红；`W_ff` 正定（nonconvex r=2 条件数 `2.14e5`，hanging r=2 `3.55e4`；
   我方独立测得 `voronoi_mixed` L2 r=2 `W_ff` 条件数 `1.6e8`，最小三角角 L3 仅 `0.05°`）；
   Dirichlet/mixed Schur 正定，纯 Neumann 恰一零模 + 常压力核 + gauge `~1e-16`；压力 Gram 块 SPD；
   最高模态扰动破坏 r=2 精确性；构造器仅 `(degree, spec_hash)`，`quadrature_extra` 被拒，`+4` 仅诊断
   helper；`+4` 灵敏度最大 `dP_sol=2.74e-6`、`dQ_sol=5.87e-5`（smooth r=2），poly2 对照 `~1e-14`/`1e-13`，
   默认路径不受影响 `0.0`。
5. **T3/T4 交付状态（final）。** T3：`probe.py`（2287 行）、`results.json`、`report.md`、
   `verdict-num.json`、`probe.log` 全部到位；`partial=False`、`errors=0`、12/12 sections ok、运行
   `92.0s`；我方独立复算与 probe 数值一致。T4：`HOFVM/PFRTPolygonMacro/MacroPressureSchur.lean`
   （566 行、20 theorems/lemmas + 4 defs，无 sorry/admit/custom axiom/native_decide）及证据文档到位；
   我方独立跑 `scripts/lean_verify.py check` 为 **PASS（66.87s，20 theorems，0 axiom failures）**；
   `transferBlockRT1/RT2` 与适配器 `T` 逐块误差 `0.0`。仍然缺失/待 Lead 集成：candidate `README.md`、
   spec 头显式 SHA-256/合同引用、T1 manifest 的 `Q_quadrature` 旧表述、T4 入 theorem-tree/assumption-ledger
   （以及可选 `HOFVM.lean` import）。
6. **Context/API 曾发现真实 bug，已在 final 修复并加回归测试（详见 §6）：** 组装多算例后 `solve(system)`
   误用 last ctx（差 `1.033`）；同 mesh 多 context `oriented_face_fluxes` 静默取 last（flux 差 `0.248`）；
   中间版 `_ctx_for` 的 `if self._last_ctx in matches` 对含 numpy 数组的 dict 做相等比较，触发 probe
   exactness 失败；T3 已改为 per-system token + stored-u 匹配 + 同解多边界 Raise，并加
   `test_ambiguous_identical_solution_contexts_are_rejected`。我方 final 复验：`solve(stale)` 差 `0.0`、
   auto vs explicit `0.0`、随机 dofs 拒绝、poly1 同解多边界拒绝（`RuntimeError`）；测试 15 项全绿
   （`expected failures=1`，即 r=1 预注册红行）。
7. **测试与证据质量（final）：** 15 tests，`OK (expected failures=1)`（我方 `5.75s`；T3 `6.29s`）；
   覆盖 Vornoi L3、poly1 诊断、r=1 红行为、守恒/变异红、源项求积口径、SPD/Gram/内部活性、参数纯度、
   stale/ambiguous context、scope controls。剩余弱点见 M4：T 系数检验仍只取 2 点；`test_exactness` 仅
   `nonconvex_l_hanging`（probe 覆盖三族）；最高模态扰动对 r=1 的“破坏精确性”基线本身已不精确；
   probe 依赖适配器私有 API 且无 schema 测试。Pytest 未安装，统一用 `unittest` 等价运行。
8. **建议 Lead：** (i) 在归档/commit 前修订 spec §7.3（r=1 通量记录为 expected red/consistency error，
   或改格式）与 §7.6（E1 压力 `r+1` / 通量 `r`，或明确 target miss）；(ii) 采纳 `targetStatus: limited`、
   `schemeStatus` 红行说明，不得写成 E1 通过；(iii) 补 candidate README/spec 元数据、刷新 T1
   `Q_quadrature`、把 T4 纳入 theorem-tree/assumption-ledger；(iv) 修 §4/§5 与 `graded_hanging` 措辞；
   (v) 不要把无关 untracked Lean 文件带入 commit。

## 1. Final snapshot, hashes and reproducibility

Numeric-probe declared this snapshot stable (message 23:48 CST). Hashes were recomputed by the auditor
and match numeric-probe's message except where noted.

| file | lines/bytes | mtime (CST) | SHA-256 |
|---|---:|---|---|
| `py/fvm_research/adapters/pf_rt_polygon_macro.py` | 869 | 23:39:18 | `ff00364cb23a9cf782431495b3164d664041be3ac1ec976ee5c4ebcee4c2efc5` |
| `py/fvm_research/polygon_meshes.py` | 257 | 23:30:50 | `8c4a7e81d2e358312805f8c68bed606d2bee9956c285334cb9c73e021111de87` |
| `py/tests/test_pf_rt_polygon_macro.py` | 570 | 23:39:35 | `732024c3c0d49240e036f394d6d07f7cfc9d4ea805a79812405037372a58c695` |
| `research/energy/candidates/pf-rt-polygon-macro/spec.md` | 198 | 23:32:25 | `0c150109f5f6e422a30d8f37ce76cce202c64cbd4e4cc04d8805c340a66ae12c` |
| `probe/energy/pf-rt-polygon-macro/spec.md` | 198 | 23:32:25 | identical to candidate (`diff -q` empty) |
| `probe/energy/pf-rt-polygon-macro/probe.py` | 2287 | 23:46:02 | `3b285d27121de54b54ead6729e6257c85fd9b6bbaf2f99622a70d38aa5c4f11c` |
| `probe/energy/pf-rt-polygon-macro/results.json` | 608021 B | 23:47:37 | `c9571e5002ef504f2f4bd8af90f936f670b25a4dc80e55027642b78d7d332023` |
| `probe/energy/pf-rt-polygon-macro/report.md` | 439 | 23:47:37 | `b43dd95d26f7b2eb7239a48bbb575d75a1da48ca69f1de1c2ba5e2727a77a615` |
| `probe/energy/pf-rt-polygon-macro/verdict-num.json` | 7820 B | 23:47:37 | `5fba2239e00d0b7c2099431daafe76b81ef2c093335e77696ef1d2019ef4430f` |
| `probe/energy/pf-rt-polygon-macro/probe.log` | 21983 B | 23:47:37 | `135fb48be6487d024710ffa37292320fac2c2c36276d4e0424313c8e369a3a79` |
| `HOFVM/PFRTPolygonMacro/MacroPressureSchur.lean` | 566 | 23:43:20 | `98534de419e0a6c341786854cc5e3f3ba7c6595a7a3ec126cc16818633e802ab` |
| `research/lean/pf-rt-polygon-macro-lean-2026-12-18.md` | 23016 B | 23:47:21 | `75839cd78012f290b5fa82034c83a4d2cc64eea71876e5ae6ece7adee18c472e` |

**Test command (pytest is not installed in the repo env; `python -m pytest` → `No module named pytest`):**

```sh
cd /Users/jage/AI/hofvm
PYTHONPATH=py ~/miniconda3/envs/py312/bin/python -m unittest py.tests.test_pf_rt_polygon_macro -v
# final: Ran 15 tests in 5.754s — OK (expected failures=1)
# numeric-probe reports 6.291s, same 15 tests / 1 expected failure.
```

The environment (`~/miniconda3/envs/py312`) has numpy 2.5.2, scipy 1.18.0, sympy; `/usr/bin/python3`
lacks scipy; uv cache lacks pytest. `resume`/`--resume` is not implemented in probe; a full probe run takes
`92.0s` and writes incrementally with `partial=True`.

**Probe command (run by T3, verified outputs; not rerun by auditor to avoid rewriting T3 artifacts):**

```sh
cd /Users/jage/AI/hofvm
~/miniconda3/envs/py312/bin/python probe/energy/pf-rt-polygon-macro/probe.py
```

**Lean independent check (rerun by auditor in background; 66.87s):**

```sh
cd /Users/jage/AI/hofvm
python3 scripts/lean_verify.py check HOFVM/PFRTPolygonMacro/MacroPressureSchur.lean
# Overall status: PASS (66.87s); Placeholders/axioms: 0;
# #print axioms sweep: 20 theorems checked, 0 failures;
# Theorems: 20 total (20 unconditional, 0 conditional); exit 0.
# (theorem-tree sync unmatched tokens are pre-existing docs tokens; missing_files=[])
```

**Evidence package status:** probe.py, results.json, report.md, verdict-num.json, probe.log present;
T4 module + evidence + outbox present. **Missing at final snapshot:** candidate
`research/energy/candidates/pf-rt-polygon-macro/README.md`; explicit spec SHA-256 / contract reference in
the candidate spec header (probe/results/verdict record `spec_hash` and `CONTRACT_ID`, but spec itself only
has spec_id/version/date); T1 manifest `Q_quadrature` is stale; T4 not yet integrated into
`docs/theorem-tree.md` / `docs/assumption-ledger.md` / `HOFVM.lean`. These are Lead/integration items
(see M3), not missing numerical evidence.

## 2. Severity-ranked findings

### BLOCKERS (under the currently locked spec targets)

**B1. r=1 flux exactness is required by spec §7.3 and asserted by the pre-registered red test, but is
mathematically unattainable for the declared macro construction.**
- Spec: `research/energy/candidates/pf-rt-polygon-macro/spec.md:160-163` — “Flux must be reproduced near
  solver precision; `r=2` quadratic pressure must be exact. The nonzero `r=1` quadratic-pressure
  projection error is not a failure.”
- Independent exactness (§4.1): r=1 flux errors are `0.589–1.518` on `nonconvex_l_hanging`,
  `0.284–0.522` on `hanging`, `0.351–0.454` on `voronoi_mixed` (all 24 rows red); r=1 pressure errors
  `0.013–0.134` (allowed P1 projection error). r=2 runs pass: flux `4.2e-13–6.5e-12`, pressure
  `2.2e-15–1.3e-13`, cell balance `<=1.26e-11`, KKT `<=2.5e-13`.
- Math: the exact pair `(q*,u*)` with `q*∈RT_1(aux)` and `u*` quadratic satisfies the macro constraints
  (`B_macro^T c_exact − f_macro ≈ 1e-13`; T3 tests also assert this in
  `test_r1_red_mechanism_macro_feasible_but_not_stationary`, `py/tests/test_pf_rt_polygon_macro.py:276-294`),
  but the reduced KKT first equation with `u_h∈P_1(K)` per polygon requires
  `(u*−u_h, div v)=0` for all `v∈V_h`; since `div(V_h)` is piecewise `P_1` on auxiliary triangles and
  `u*` is quadratic, this fails, so `q_h` is macro-feasible but not stationary. For r=2, `u*` is quadratic
  and lies in both `P_2(K)` and `div(V_h)`, so exactness holds.
- T3 final state: `test_exactness_r2_and_poly1_diagnostic_and_r1_red_behavior` explicitly asserts
  `flux_err>1e-2` for r=1 and `flux_err<2e-8` only for r=2 (`tests:210-257`);
  `test_pre_registered_r1_quadratic_flux_exactness_red` remains an `expectedFailure` (`tests:258-274`);
  probe records 24 red rows, 48 poly1 diagnostic rows all pass (max P `5.54e-14`, max Q `2.65e-12`), and
  `verdict.preRegisteredDeviations[0]` states the mechanism. **This is honest and good, but the spec still
  says the target applies; the candidate cannot be called "passing §7.3".**
- Fix options: (i) Recommended: amend §7.3 to require r=2 exactness (flux+pressure) and record r=1 flux as
  an expected consistency-error/red row (keep the r=1 pressure projection note); or (ii) change the pressure
  space/pairing (e.g., auxiliary per-triangle pressure or a richer macro pressure space) and re-lock spec —
  changes the declared macro format. Do not leave spec §7.3 unqualified while T3 marks r=1 red.

**B2. E1 flux-order target `r+1` fails for both r=1 and r=2; observed flux order is `r`, while pressure
is `r+1`; this is a structural property of the macro pressure space, not a solver or reconstruction bug.**
- Spec: `spec.md:170-175` — “The E1 target is pressure/flux order `r+1` within `0.25` on these two
  non-graded families”.
- T3 final (independent reproduction matches, §4.2):
  - `hanging` L0–L4 `trig_aniso` Dirichlet: r=1 pressure fit `1.984`, flux `0.990`; r=2 pressure `3.013`,
    flux `2.004`.
  - `hanging` L0–L4 `smooth_var`: r=1 P `1.965`, Q `0.985`; r=2 P `3.023`, Q `2.016`.
  - `hanging` r=2 other boundaries: neumann P `3.017`/Q `1.955`; mixed_lr P `3.017`/Q `1.975`;
    mixed_bl P `3.016`/Q `1.991`.
  - `voronoi_mixed` L0–L3 `trig_aniso`: r=1 P `1.958`, Q `0.983`; r=2 P `3.024`, Q `1.991`.
  - `graded_hanging` L0–L3 (stress, no order guarantee): r=1 P `2.127`, Q `1.109`; r=2 P `3.385`,
    Q `2.152`.
  - Probe `e1_summary`: `pressure_all_pass=True`; `flux_all_pass=False`; 9 non-graded flux series red
    (`verdict.mainResults.e1_flux_red_series`). Max KKT residual across all convergence rows `1.30e-12`.
- Attribution: conforming fine `RT_r/P_r` on the same auxiliary triangulation gives r+1 for both
  (probe: r=1 P/Q fit `1.972/1.954`; r=2 `2.967/2.973`; independent triangular-mesh control gives
  `2.00/2.00` and `3.00/3.00`). Mechanism: standard mixed error bound
  `||q−q_h|| <= inf_{v_h}||q−v_h|| + sup_{v_h}(u−u_h,div v_h)/||v_h||`; with `u_h∈P_r(K)` per macro
  polygon, `||u−u_h||_L2=O(h^{r+1})` but `||div v_h||/||v_h||~h^{-1}`, giving `O(h^r)` flux consistency.
  This matches every observed rate.
- T3 verdict (`verdict-num.json`): `targetStatus="limited"`; `schemeStatus` explicitly says RED on r=1
  exactness and flux order r+1; `preRegisteredDeviations[1]` states target miss; report §7 keeps targets
  locked. **Spec §7.6 remains unchanged; any "E1 pass" claim would be false.**
- Fix options: revise §7.6 E1 target to pressure `r+1` / flux `r` (and label target-limited), or enrich the
  macro pressure space/flux reconstruction (changes the candidate). Observed rates alone are numerical
  evidence, not a convergence theorem.

### MAJOR

**M1. Context/API hazards — real bugs found during audit, fixed in final snapshot; residual caveats remain.**
- Preliminary [A/B] hazards (verified then): `solve(system)` ignored the passed system and used
  `_last_ctx`; `sD=assemble(dirichlet); sN=assemble(neumann); solve(sD)` differed from the correct
  dirichlet solve by `1.033`. `oriented_face_fluxes(mesh,dofs)` silently used `_last_ctx` when multiple
  contexts were cached (max flux difference `0.248`); `testkit.check_balance_identity` then returned
  `0.189`. `cell_residuals` used `min_degree=8` plus wrong context.
- Final fix verified (`adapter:554-602`, `:531-552`, `:616-656`): `solve` resolves context by per-system
  `system_token` (`extra={"ctx_key":..., "system_token": token}`); `cell_residuals` /
  `conservation_residual` use the resolved `ctx` and `_flux_for_ctx`; `oriented_face_fluxes` accepts
  optional `problem/boundary`, otherwise matches `u` against stored solved vectors and rejects arbitrary
  or ambiguous (multi-case same-u) dofs. Independent final checks: stale `solve(sD)` diff `0.0`;
  auto vs explicit flux `0.0`; random dofs → `RuntimeError`; r=1 poly1 shared-u auto →
  `RuntimeError("multiple cached cases share this pressure vector; pass problem and boundary")`;
  explicit context works; `check_balance_identity` on unique-context cases passes; probe's `_measure_case`
  evaluates the testkit convention with the matching flux context (`probe.py:231-293`).
- Residual caveats: (a) `testkit.check_balance_identity` itself cannot pass problem/boundary, so it raises
  when a cached mesh has multiple boundary cases with identical `u` (poly1 diagnostic; r=2 exact cases
  can in principle have near-identical u on other meshes) — documented in `report.md` §5.3 and covered by
  `test_ambiguous_identical_solution_contexts_are_rejected` (`tests:501-543`); (b) context-free
  `oriented_face_fluxes` resolution is a stored-u heuristic (`atol=1e-13`), not a design-level identity;
  explicit context is safer for probes; (c) `reconstruct` uses `_ctx_for(mesh)` without dofs (last ctx),
  which is safe because pressure geometry is mesh-only, but should stay documented; (d) intermediate
  snapshot bug `if self._last_ctx in matches:` compared dicts containing numpy/sparse arrays and raised
  `ValueError`, breaking the first T3 probe exactness run — fixed to raise on `len(matches)>1` without dict
  equality; regression test added. Keep this record; no remaining action needed for numerical correctness.

**M2. Auxiliary triangle quality/conditioning and Voronoi spectral coverage.**
- Ear clipping (no quality optimization, as required by spec) produces very skinny auxiliary triangles on
  Voronoi meshes: min triangle angle `0.85°` (L0), `0.35°` (L1), `0.10°` (L2), `0.05°` (L3); min triangle
  area `8.6e-4 → 7.7e-7`; Voronoi max edge ratio `48.8 → 714.4`; `d²/A` max `2.4–2.5` for Voronoi but
  `7.1 → 63.0` for `graded_hanging` (min tri angle `0.91°` at L3). All 28 topology/aux audits pass
  (`report.md` §3.2; max area mismatch `1.22e-15`).
- `W_ff` conditioning (probe SPD rows, nonconvexL/hanging): r=1 dir `2.30e3 / 4.34e2`; r=2 dir
  `2.14e5 / 3.55e4`. Independent audit additionally measured `voronoi_mixed`: r=1 L2 `W_ff` cond `1.3e5`;
  r=2 L1 `3.1e6`, **L2 `1.6e8`** (min eig `9.66e-4`, max `1.5e5`, size 5493). Probe's SPD section
  (`probe.py:956-1101`) covers only `nonconvex_l_hanging` and `hanging`; Voronoi W_ff spectra/conditioning
  are not in `results.json` (only auxiliary triangle quality via topology).
- r=2 `poly2` exactness flux error grows to `~6.5e-12` (voronoi0) and `~3.8e-11` (voronoi L3 independent);
  still well below `2e-8`, and KKT residual `~1e-12`–`1e-13`; but "near solver precision" is looser on
  Voronoi than hanging (`~1e-13`–`1e-12`). `graded_hanging` r=2 cell balance reaches `3.3e-11` at L3.
  No mesh-uniform condition bound is claimed (spec §8), and spec forbids diagonal optimization; this is
  acceptable as stress evidence, but probe/README should report Voronoi W_ff conditioning or explicitly
  state it was not measured, and avoid "machine-precision flux on Voronoi" wording.
- Exactness threshold `2e-8` and KKT residual `2e-8` pass on all tested rows; loss of flux rate is B2,
  not conditioning.

**M3. Integration/completeness gaps at final snapshot (not missing numerical evidence).**
- `research/energy/candidates/pf-rt-polygon-macro/` still contains only `spec.md`; prior candidates
  (`pf-rt-tri`, `pf-rt-vertex-dual`) carry a `README.md` with spec SHA-256, contract id/hash, verdict,
  results summary, Lean boundary, and reproduction commands. Current spec header lacks explicit spec
  SHA-256 and `hofvm-problem-contract-v2` hash (`contract.py:12-16`: `60dc3d59df036faf8705c8695d02f74d63ff2273c36d05dadddaf09c28f6fe56`);
  probe/results/verdict do record `spec_hash` and `CONTRACT_ID`, and mirror equality is verified.
- T1 manifest `research/lean/pf-rt-tri-proof-obligations.json` was replanned at 23:29 but still says in
  `Q_quadrature`: “当前适配器仍有构造字段，须由数值任务清理/标注为仅供诊断” — final adapter removed
  `quadrature_extra` from the constructor (`adapter:225`; probe parameter audit rejects it); refresh
  `Q_quadrature`/`Q_P4` wording and statuses after T3/T4. `Q_P4` remains `open`; `R_mesh` open etc.
- T4 is delivered (`MacroPressureSchur.lean`, evidence, outbox) but not yet integrated into
  `docs/theorem-tree.md` / `docs/assumption-ledger.md` / obligation manifest / optional `HOFVM.lean`.
  Probe's `verdict.uncoveredObligations` still lists “Lean formalization ... (separate T4 bridge only)”;
  verdict should be reconciled with T4's bounded bridge (which does **not** discharge convergence or
  mesh-uniform SPD; it assumes `W_ff` SPD/B_f injective/geometry nondegeneracy).
- Untracked unrelated files present: `HOFVM/PFRTTri/ReferenceGlobalMeanZeroGauge.lean` (lacks `.olean`,
  previously broke full Lean gate) and `tmp6yywgiwz.lean`; exclude from the candidate commit.
- `Q_scope_controls`/T1 report statuses may need refresh; T1's stale drawio/PNG note is Lead/docs work.

**M4. Residual test/probe weaknesses (non-blocking; all currently non-vacuous overall).**
- `test_auxiliary...` validates `T` only at two sample points `xi = [[0.2,0.3],[0.1,0.6]]`
  (`tests:180-191`); for r=2 six monomials, 2 scalar points cannot determine all coefficients. Independent
  audit checked `>=6` generic points on every fine cell: max error `<=2.5e-16` on
  nonconvexL/hanging0/voronoi0, and the Lean local-block formulas match every `T` block with error `0.0`.
  Recommend coefficient-level or `>=nq`-point comparison in the test.
- `test_exactness...` covers only `nonconvex_l_hanging` (`tests:210-257`); spec §7.3 requires all three
  families, but probe covers 48 poly2 rows across `nonconvex_l_hanging`, `hanging`, `voronoi_mixed`, both
  poly2 problems, four boundaries, r=1,2 (`results.json exact_tests`); tests are a subset, acceptable with
  probe as evidence but worth noting.
- Highest-mode perturbation (`tests:374-429`): perturbs only the last basis coefficient of the last macro
  cell (`(n_cells-1)*nq+(nq-1)`) by `1e-2`; it is highest-degree in that cell, not a normalized global
  mode. For r=2 it asserts `base_flux<2e-8`, `changed_flux>1e-6`; for r=1 it asserts changed flux >0 and
  flux change >1e-8 but does not claim exactness (honest, since r=1 baseline is red). Probe's
  `internal_activity` records r=1 `exactness_destroyed=False` and r=2 `True` (`results.json`).
- Probe relies on private adapter helpers/attributes (`_measure_case`, `_flux_for_ctx`,
  `_assembled_cell_sources`, `_flux_from_pressure`, `_fine_quadrature`, `_macro_chi`, `_fine_flux_values`,
  `_ctx_for`, `_last_ctx`, `_voronoi_cell`); no schema/unit test of `probe.py` exists. This is fragile if
  adapter internals are renamed; a small `test_probe_schema` or restricting to public API would help.
- Probe/test schema bugs caught during audit runs (both fixed before final): `_measure_case` rows lacked
  `r`/`family` (causing `KeyError: 'r'` in exactness/poor_quality/report; final rows have both), and
  `conservation_quadrature_convention` mapped `harness_testkit_default8` to the assembled harness instead
  of `harness_identity_testkit_default8` (final report §5.3 now shows the correct default8 gaps: nonconvex
  trig `3.39e-5`, smooth `5.13e-4`; hanging `1.37e-7`, `5.80e-7`; poly2 `~1e-16`). No regression tests for
  probe schema; final results were manually validated by the auditor.
- `solve`/context tests now cover stale and identical-u ambiguity; good. `oriented_face_fluxes` auto match
  at `atol=1e-13` is still heuristic; explicit context is recommended in future probes.

**M5. Spec wording precision (separate from B1/B2 target contradictions).**
- §4 `spec.md:111-113`: “The constant macro-pressure row contains only original boundary faces because
  the auxiliary internal face terms cancel in pairs.” As written this is misleading/incorrect if
  “boundary” means domain boundary: the constant pressure column of `B_macro` has ±1 entries on **all
  original faces of that macro cell**, including internal original faces shared with another macro cell;
  only auxiliary internal diagonals cancel. Verified `constant_mode_incidence`: `auxiliary_max=0.0`,
  `original_max=0.0`, `nonvacuous=True`, `n_original_entries==n_expected_original_entries` on
  nonconvexL/hanging0/graded0/voronoi0/voronoi3. Recommend wording: “only faces of the original polygon
  (never auxiliary internal diagonals); for pure Neumann the internal macro-face terms cancel in pairs
  across cells so the global constant vector is unconstrained except by the gauge.”
- §5 `spec.md:124-127`: defines SPD of `A=B_f^T W_ff^{-1}B_f` “after essential Neumann elimination”; for
  pure Neumann the reduced Schur complement still has a 1D constant kernel (observed e0 `-1.3e-14` to
  `2.8e-11` absolute, `~1e-16` relative), removed only by the gauge. §5 later states the zero mode, so
  internally resolvable; recommend “SPD for Dirichlet/mixed; PSD with exact constant kernel for pure
  Neumann before the gauge.”
- §2 `spec.md:45-48` says “fixed coordinate grading `s -> s^2` from each outer/inner interface”; the
  implementation applies the global tensor map `(x,y)->(x²,y²)` after constructing topology
  (`polygon_meshes.py:95-113`), so the interface moves from `x=0.5` to `x=0.25` and topology is preserved
  (verified: graded and regular cells identical at L2; `d²/A` max `7.1 → 63.0`, edge ratio `7 → 63`).
  If “from each interface” meant separate subdomain maps with interface fixed at 0.5, wording should be
  clarified; the stress behavior is the same in spirit and no scheme target depends on it.
- §7.3/§7.6 contradictions are tracked as B1/B2; §8’s “No Lean convergence claim...” is consistent with
  T4 scope.

### MINOR

- **Minor 1 (report precision):** `report.md` §Conclusion says r=2 flux/pressure `~1e-12–1e-14` and poly1
  “通量与压力均 ~1e-14”; exact maxima are r=2 flux `6.49e-12`, cell balance `1.26e-11` (voronoi0) and
  poly1 flux `2.65e-12` (pressure `5.54e-14`). Still far below `2e-8`; state exact ranges in the README.
- **Minor 2 (dead code):** `voronoi_mixed_mesh` has a dead first `sites = np.array([...])` assignment at
  `polygon_meshes.py:220-226`, overwritten at `:228-234`; remove for clarity.
- **Minor 3 (Voronoi canonicalization hidden tolerance):** fixed 12-decimal vertex-identity key
  (`polygon_meshes.py:240-257`; spec lines 55-60) merges numerically identical clip intersections. Final
  audit: L0–L2 bit-identical to 13-decimal; L3 old 13-decimal fails (`boundary face midpoint [0.41975296
  0.23180798] ...`), new builds 576 cells, unique vertices `1156→1154`; L3 min nonzero vertex distance
  `5.83e-5`; L0–L2 have no distinct pair within `1e-4`. Hidden assumption: distinct Voronoi vertices
  remain `>~1e-12` apart; verified only L0–L3 (L4+ untested; spec requires at least four levels). Not a
  scheme parameter; correctly documented as mesh-generator canonicalization.
- **Minor 4 (sensitivity control):** `+4` changes only `_ref_rule` (loads and variable-tensor mass;
  constant-tensor mass uses exact `local_W`). Poly2 control differences are roundoff:
  `||du||~1.0e-12`, `dP~4.3e-15`, `dQ~2.2e-13` (r=2); non-vacuous cases are trig/smooth (`smooth_var`
  r=2 `|dP|=8.49e-7`, `|dQ|=8.12e-6`; probe sensitivity solution diffs max `dP=2.74e-6`, `dQ=5.87e-5`;
  default path unaffected `0.0`). Probe selects nonpoly cases; good; README should label poly2 as control.
- **Minor 5 (graded_hanging r=2 rates):** r=2 pressure fit `3.385` (>3) and flux `2.152`; r=1 pressure
  `2.127`; stress family has no order guarantee; solver residuals tiny (`kkt<=2.59e-13`, cell balance
  `<=3.32e-11`). No hidden stabilization; no failed levels deleted. Report/fits are present.
- **Minor 6 (proof-obligation status):** `Q_P4` remains `open`; T1 manifest nodes/edges all `partial`/`open`
  except auxiliary `Q_P1b` proved; after T4, `L_SPD` can be refreshed to reflect bounded algebraic bridge
  (still not mesh-uniform SPD); do not mark convergence nodes proved.
- **Minor 7 (probe report title/date):** report says 2026-12-18; fine. Probe runtime `92.0s`; reproducible.

## 3. Pass / refute checklist (task items 1–7)

### 1. Admissible original polygons / ear clipping — **PASS (within declared class)**
- `_validate_simple_ccw` (`adapter:57-75`) rejects repeated geometric vertices, nonpositive signed area,
  zero-length edges, self-intersections; out-of-scope bowtie/CW/repeated/self-touch examples rejected with
  `ValueError`; straight simple CCW class accepted.
- `ear_clip_polygon` (`adapter:77-136`): deterministic first admissible CCW ear in current cyclic order;
  rejects cross product `<=0`; rejects any remaining vertex in/on candidate triangle via three
  `>=0` orientation tests; final triangle positive; area check `rel_tol=1e-12, abs_tol=1e-14`; no
  tolerance/relaxation parameter; raises `ValueError` if no ear; triangles `n-2`; ownership preserved.
- Required families all triangulate: `hanging` L0–L4 (`10/40/160/640/2560` cells, hist `{4,5}`,
  collinear=true hanging=`2/4/8/16/32`, areas 1.0), `graded_hanging` L0–L3 (same topology; `d²/A` max
  `7.1→63.0`, edge ratio `7→63`), `voronoi_mixed` L0–L3 (`9/36/144/576` cells, hist 4–8 edges,
  collinear/hanging 0), `nonconvex_l_hanging` (3 cells `4,4,7`; 1 collinear T = 1 true hanging; 270°
  reflex; 9 aux triangles).
- Independent fuzz: 704 valid simple polygons (convex with inserted collinear points, orthogonal
  staircases, star-shaped) all clipped with area checks; 10 failures were invalid (self-intersecting/CW)
  inputs rejected by validation, not ear-clipping failures. No hidden assumption beyond declared
  straight-sided simple CCW class and exact floating-point orientation; out-of-scope geometry not
  auto-repaired.
- Determinism is w.r.t. input vertex ordering; cyclic rotation changes the triangulation (on the concave
  L cell all six cyclic shifts gave valid but different triangle lists). Spec §3 defines “first admissible
  CCW ear in current cyclic order”, so this is declared partition dependence, not a bug; recorded in M5/m3.

### 2. Auxiliary RT/Piola discretization — **PASS (structure, algebra, implementation)**
- Auxiliary mesh from ear clipping on existing vertices only; `build_mesh` validates CCW/positive
  detJ/total area; `aux["audit"]`: all 28 audits (families × levels × r=1,2) pass; max area mismatch
  `1.22e-15`; zero boundary/incidence/ownership/triangle-count mismatch; zero nonmanifold aux faces;
  original faces mapped by endpoint pairs; explicit fine→macro ownership.
- Repository exact reference `RT_r` (`_DM.build_reference("tri",r)`), affine contravariant Piola,
  canonical inverse-diffusion mass (constant-tensor exact `local_W`; variable-tensor fixed quadrature
  `max(10,2r+6)`); no stabilization/penalty; RT interior moments free. `_assemble_fine_B`
  (`adapter:158-192`) independently reproduces fine `B`; final `aux["B"]` equals `fctx["B"]@T` to `0.0`.
- `T` (`adapter:290-303`): every fine cell/block verified; independent `>=6`-point evaluation error
  `<=2.5e-16`; Lean local blocks `transferBlockRT1/RT2` match every adapter `T` block with error `0.0`
  (independent Python reconstruction on nonconvexL/hanging0/voronoi0, r=1,2). `T` full column rank on
  tested patches (`nonconvexL` r=2 54×18 rank 18, min sv 0.191; `hanging0` r=2 132×60, 0.260;
  `voronoi0` r=2 156×54, 0.178); probe SPD rows `T_rank=n/n` for nonconvex/hanging r=1,2.
- Internal cancellation: `constant_mode_incidence` (`adapter:780-855`) checks all expected original-face
  entries, auxiliary-diagonal/internal-moment entries, and non-vacuity; final `auxiliary_max=0.0`,
  `original_max=0.0`, `nonvacuous=True` on tested families. Macro balance equals aggregated fine-triangle
  balance to `0`–`2.8e-14`; arbitrary-state `cell_residuals` equals `(B^T c−f_r)` at macro constant rows
  to `0`–`1.4e-14` (independent) and probe arbitrary identity `0.0`.
- Hidden assumptions: only declared admissible polygons; original edges preserved (audited); auxiliary
  internal diagonals are not conservation centers; `T` block injection relies on nonzero `detJ` and
  `h_K>0` (hypotheses in Lean; verified finite geometry).

### 3. Pressure transfer — **PASS for identities and r=2 exactness; REFUTE r=1 exactness / E1 flux order**
- `B_macro=B_fine*T`, `f_macro=T^T f_fine` match `0.0` error; independently assembled `B_fine`; constant
  row: original macro-cell faces incidence ±1, aux diagonals zero, interior-moment rows zero, no
  non-incident original entries; non-vacuous. Wording ambiguity in spec §4 (M5).
- Pressure Gram `M=Σ detJ T^T Mq T` SPD (min eig `2.08e-3` r1 nonconvexL, `2.78e-5` r2 nonconvexL,
  `8.65e-5` r2 hanging0, `5.62e-5` r2 voronoi0) and equals independent high-order polygon quadrature to
  `5.6e-17`–`6.7e-16`; probe checks full M and per-cell Gram blocks SPD. `gvec=M·1_macro` to `~2.8e-17`;
  gauge `<=2.1e-14`; pure-Neumann constant null vector `A@1 ~1e-14`–`2.8e-11` and cosine to constant
  `>1-1e-9`; exactly one zero mode; second eigenvalue `~7.5–7.8`.
- Exactness: r=2 `poly2_iso/aniso` all four boundaries on three families (`24/24` pass; §4.1); r=1 flux
  `24/24` red (B1); r=1 pressure projection error allowed; `poly1` diagnostic `48/48` pass (max P
  `5.54e-14`, max Q `2.65e-12`); conforming fine RT diagnostic supports attribution (B2).
- Convergence: pressure r+1 passes all 9 non-graded series; flux order r fails 9/9 (B2); graded stress no
  guarantee (M/minor 5). Solver residuals KKT `<=1.30e-12`; macro balance (assembled load) `<=4.87e-11`
  across all convergence rows; symmetry `0.0`.

### 4. SPD / kernel diagnostics — **PASS as finite-system diagnostics; coverage caveat**
- Full KKT is symmetric saddle (not SPD); `check_symmetry=0.0`; solver uses `spsolve`.
- `W_ff` SPD on tested patches; probe SPD (12 rows, `probe.py:956-1101`, `results.json spd_checks`):
  min eig positive; conditions nonconvex r1 `1.78e3–2.30e3`, r2 `1.99e5–2.14e5`; hanging r1
  `3.43e2–4.34e2`, r2 `3.18e4–3.55e4`. Generalized Schur `(A,M)`: Dirichlet/mixed positive min
  (`6.12e1`, `3.70e1`, `3.83e1`, `3.38e1`); pure Neumann one zero mode (`-1.28e-14`..`-3.37e-13`),
  second `7.45–7.83`; Gram SPD/block SPD; `T` full column rank. Independent audit adds Voronoi:
  W_ff cond `1.3e5` (r1 L2), `3.1e6` (r2 L1), `1.6e8` (r2 L2); Schur Dirichlet min `~33.4` and Neumann
  zero mode `~2.8e-11` (relative `~1e-16`) on voronoi2 (schur e1 ~7.48), so the finite-patch SPD/kernel
  picture extends; conditioning caveat M2.
- Finite-system only: no mesh-uniform coercivity/SPD/condition bound; probe/verdict/spec explicitly say
  so; T4 abstract bridge also assumes `W_ff` SPD/B_f injective; no convergence theorem. Tests'
  `W_ff>1e-10`, `eig1>1e-8`, `|eig0|<1e-8*eigmax` are finite checks; probe reports raw eigenvalues in
  `results.json` and report §6.1; tests check Gram SPD, T rank, null-vector cosine/gauge, r=2 perturbation.

### 5. Parameter purity — **PASS (scheme path empty; fixed formulas; diagnostic-only +4)**
- Default constructor `(degree=1, spec_hash=...)` (`adapter:225`); calling `quadrature_extra` raises
  `TypeError`; probe parameter audit confirms `parameter_registry=[]`, default rule degree `10` for r=1,2;
  diagnostic helper `quadrature_sensitivity_adapter(degree)` → rule `14`; default dof_map
  `quadrature_diagnostic_path=False`, diagnostic `True`; default path unaffected (`0.0` difference).
- Fixed formulas: auxiliary triangle `max(10,2r+6)`; boundary edges `max(12,2r+4)`; error integration
  `2r+8`; residual load = constant row of `f_macro`; ear order; pressure center = arithmetic mean of
  original polygon vertices, scale = max vertex pairwise distance; pure-Neumann gauge `∫u=0`; no penalty/
  stabilization/weights/thresholds/diagonal optimization; no result-dependent retuning.
- Mesh-definition fixed rules (not scheme): Voronoi seed 1729, jitter ±0.18/n, 12-decimal vertex-identity
  key; graded `(x,y)->(x²,y²)`; hanging topology; `mesh_quality` collinear tolerance 1e-11 (diagnostic);
  `build_mesh` area tolerance 1e-9; ear area validation 1e-12/1e-14; `_locate_points` tol 1e-10
  (reconstruct diagnostic). No tuning observed in code/probe; sensitivity uses nonpoly cases.
- `_local_W` constant-tensor fast path uses vertices+centroid check (`pf_rt_tri.py:186-192`) and exact
  `local_W`; inherited, not a new macro parameter. `+4` affects only load/variable-tensor mass; poly2
  control near roundoff (minor 4).

### 6. Test quality / non-vacuity / mutations — **PASS with minor gaps (final)**
- Final: 15 tests, `OK (expected failures=1)` (5.75s ours; 6.29s T3); pytest unavailable, unittest run.
- Good coverage: mesh/T-junction/Voronoi L3; auxiliary topology/audit/non-vacuous P0 incidence/B_fine T;
  exactness r=2 all 4 boundaries/poly2 iso+aniso; r=1 red behavior + explicit `expectedFailure`;
  `poly1` diagnostic; macro-feasible-but-not-stationary mechanism; conservation/mutation red; source
  quadrature convention; SPD/Gram/T rank/Neumann null+gauge/highest-mode perturbation; parameter-free
  constructor/diagnostic helper; stale/ambiguous context incl. identical-u poly1 rejection; scope controls
  for 3 meshes × 3 old tools + macro success.
- Non-vacuity: scope controls assert actual `ValueError`; mutation flipping boundary flux sign changes
  balance `3.3e-12→0.955`; `W_ff`/Schur/Gram eigen checks fail if matrices wrong; r=2 exactness/conservation
  catches implementation errors; P0 incidence asserts counts/nonvacuous; context tests trigger real cache
  ambiguity; r=1 red tests assert nonzero error rather than passing silently.
- Residual weaknesses M4: T evaluated at 2 points only; exactness test only nonconvexL (probe covers all);
  perturbation is one cell/last coeff (r=1 baseline red so exactness-destroy is not claimed); probe absence
  of schema test/private-API coupling; no test for `reconstruct`; no direct voronoi/hanging SPD test
  (probe covers nonconvex/hanging SPD; our audit covers Voronoi spectra); no explicit test of testkit
  default8 gap for hanging (nonconvex gap tested; probe records both).
- Mutations: boundary flux sign red (test+probe); probe `internal_activity` r=2 exactness destroyed;
  T3 mutation/parameter rejection; our audit suggests also T coefficient/monomial-order mutation and
  W scaling mutation for future hardening.

### 7. Completeness vs spec §7 / Lean / claims boundaries — **COMPLETE for T3/T4 evidence; pending Lead integration**
- Spec §7.1 scope controls: probe section `scope_controls` records exact type/message/traceback for
  `PFRTTriAdapter`, `PFRTQuadAdapter`, `centroid_dual_quad_mesh` on nonconvexL/hanging0/voronoi0, plus new
  macro behavior. §7.2 topology: probe `mesh_topology` 28 audits all pass; quality metrics/aux geometry in
  `results.json`/report §3. §7.3 exactness: 48 poly2 rows + 48 poly1 rows; r=1 red retained; r=2 pass.
  §7.4 conservation: 16 rows solution/arbitrary/aux cancellation/incidence; mutation red; harness
  convention gap recorded in §5.3. §7.5 SPD: 12 rows + internal activity; Gram blocks; highest mode.
  §7.6 convergence: 11 series (hanging 5 levels trig/smooth r1/2 + r2 other boundaries; voronoi 4 levels;
  graded 4 levels), all adjacent rates + last-three fits; E1 pressure pass/flux red. §7.7 poor quality:
  graded 4 levels, residuals, exact patch. §7.8 sensitivity: locked vs +4; nonpoly + poly2 control.
  §7.9 incremental: partial=True during run, final `partial=False`, errors=0; report says runtime 92.0s.
- Report/verdict claims boundaries: `verdict.scopeNote` distinguishes (a)–(d); no Lean convergence/
  mesh-uniform/universal/novelty claim; `uncoveredObligations` lists gaps; `targetStatus=limited`;
  `schemeStatus` names red targets; `preRegisteredDeviations` states both deviations.
- Missing/needed (M3): candidate `README.md`; spec SHA-256/contract header; T1 `Q_quadrature`/status
  refresh; T4 integration into theorem-tree/assumption-ledger/obligation manifest and optional
  `HOFVM.lean`; probe verdict's "Lean ... uncovered" line reconcile with T4 bounded bridge; exclude
  unrelated untracked files.
- T4 Lean evidence: module 566 lines; 20 theorems/lemmas + 4 defs; imports existing
  `HOFVM.PFRTTri.KktAlgebra`; no sorry/admit/custom axiom/native_decide; build PASS (3138 jobs, 55s);
  independent `lean_verify check` PASS 66.87s (0 placeholders; 20 theorems; 0 axiom failures); 12 explicit
  `#print axioms` all `[propext, Classical.choice, Quot.sound]`; mutation `p*s+q*r → p*s−q*r` KILLED and
  statement falsified at `p=q=r=1, s=2+√5`; first attempted mutation `2*a*q→2*a*s` survived and is
  honestly explained (still true statement; quadratic rows force c₂=c₄=c₅=0). Theorem scope: congruence
  SPD/kernel; `schur W (B_fine*T)=T^T schur W B_fine T`; macro normal equation; block transfer injectivity
  from local blocks+owner surjectivity; concrete r=1,2 blocks injective from `detJ≠0,h≠0`; global
  `T` injective from geometry. Explicit hypotheses: `W_ff` SPD, `B_f` injective, owner surjective, detJ/h
  nonzero; not proved: mesh-uniform/coercivity/convergence, ear-clipping geometry, pure-Neumann gauge
  algebra, full KKT bijectivity. This is exactly the bounded T4 bridge requested and does not overclaim.

## 4. Independent evidence tables

All numbers below were independently reproduced on final hashes (unless marked probe-only), and match
`probe/energy/pf-rt-polygon-macro/results.json`. Full machine-readable rows are in that file; probe report
is `report.md`.

### 4.1 Exactness (probe final; independent subset matches)

| family | r | rows | flux L2 range | pressure L2 range | red | max cell balance | max KKT |
|---|---:|---:|---|---|---:|---:|---:|
| nonconvex_l_hanging | 1 | 8 | `5.89e-01–1.52e+00` | `6.88e-02–1.34e-01` | 8 | `2.19e-13` | `7.36e-15` |
| nonconvex_l_hanging | 2 | 8 | `4.20e-13–1.69e-12` | `8.96e-15–8.83e-14` | 0 | `3.31e-12` | `4.92e-14` |
| hanging | 1 | 8 | `2.84e-01–5.22e-01` | `2.04e-02–3.12e-02` | 8 | `6.48e-14` | `1.17e-15` |
| hanging | 2 | 8 | `7.15e-14–3.88e-13` | `2.19e-15–3.14e-14` | 0 | `6.37e-13` | `2.06e-14` |
| voronoi_mixed | 1 | 8 | `3.51e-01–4.54e-01` | `1.31e-02–2.12e-02` | 8 | `1.99e-13` | `1.41e-14` |
| voronoi_mixed | 2 | 8 | `1.69e-12–6.49e-12` | `2.00e-14–1.33e-13` | 0 | `1.26e-11` | `2.46e-13` |

`poly1` diagnostic: 48 rows, 0 red, max pressure `5.54e-14`, max flux `2.65e-12` (all three families, four
boundaries, r=1,2). Additional independent checks: `nonconvexL` r=1 flux `0.589–1.518`; `hanging0` r=1
flux `0.522`, r=2 `3.84e-13`; `voronoi0` r=1 flux `0.454`, r=2 `4.08e-12`; `voronoi L3` r=2 flux
`3.6e-11–3.8e-11`, pressure `1.7e-14–5.0e-14`; all match probe/range.

### 4.2 Convergence and E1 (probe final; independent reproduction identical to shown precision)

| series | r | levels | P rates | P fit | Q rates | Q fit | E1 P | E1 Q |
|---|---:|---:|---|---:|---|---:|---|---|
| hanging trig_aniso dirichlet | 1 | 5 | 1.768, 1.911, 1.974, 1.995 | 1.984 | 0.894, 0.950, 0.984, 0.997 | 0.990 | pass | **fail** |
| hanging trig_aniso dirichlet | 2 | 5 | 3.058, 3.043, 3.018, 3.007 | 3.013 | 1.896, 1.981, 2.002, 2.005 | 2.004 | pass | **fail** |
| hanging smooth_var dirichlet | 1 | 5 | 1.713, 1.848, 1.944, 1.986 | 1.965 | 0.880, 0.932, 0.976, 0.994 | 0.985 | pass | **fail** |
| hanging smooth_var dirichlet | 2 | 5 | 3.133, 3.072, 3.034, 3.012 | 3.023 | 2.062, 2.027, 2.019, 2.013 | 2.016 | pass | **fail** |
| hanging trig_aniso neumann | 2 | 5 | 2.873, 3.011, 3.021, 3.012 | 3.017 | 1.792, 1.882, 1.939, 1.972 | 1.955 | pass | **fail** |
| hanging trig_aniso mixed_lr | 2 | 5 | 2.954, 3.038, 3.024, 3.010 | 3.017 | 1.813, 1.910, 1.964, 1.986 | 1.975 | pass | **fail** |
| hanging trig_aniso mixed_bl | 2 | 5 | 3.027, 3.047, 3.022, 3.009 | 3.016 | 1.861, 1.956, 1.986, 1.996 | 1.991 | pass | **fail** |
| voronoi_mixed trig_aniso dirichlet | 1 | 4 | 1.739, 1.998, 1.919 | 1.958 | 0.808, 1.017, 0.949 | 0.983 | pass | **fail** |
| voronoi_mixed trig_aniso dirichlet | 2 | 4 | 3.157, 3.040, 3.008 | 3.024 | 1.984, 2.003, 1.979 | 1.991 | pass | **fail** |
| graded_hanging trig_aniso dirichlet | 1 | 4 | 2.003, 2.140, 2.115 | 2.127 | 1.046, 1.131, 1.089 | 1.109 | n/a | n/a |
| graded_hanging trig_aniso dirichlet | 2 | 4 | 3.923, 3.532, 3.251 | 3.385 | 2.783, 2.227, 2.083 | 2.152 | n/a | n/a |

- E1 target `r+1 ± 0.25`: 9/9 non-graded pressure pass; **9/9 non-graded flux fail** by ~1.0.
- Conforming fine RT diagnostic (same auxiliary mesh, hanging L0–L3): r=1 P/Q fit `1.972/1.954`;
  r=2 `2.967/2.973`; independent triangular-mesh control: r=1 `2.00/2.00`, r=2 `3.00/3.00`.
- Max KKT residual across exact+convergence rows `1.30e-12`; max assembled-load cell balance across
  convergence rows `4.87e-11` (hanging neumann r=2 L4); exactness max `1.26e-11`.
- `graded_hanging` no order guarantee; rates and solver residuals reported; no mesh/stabilization repairs.

### 4.3 SPD / kernel / conditioning (probe final rows; independent Voronoi additions)

| family | r | bc | W_ff cond | W_ff min | Schur e0 | Schur e1 | M min | T rank | zeros |
|---|---:|---|---:|---:|---:|---:|---:|---|---:|
| nonconvex_l_hanging | 1 | dirichlet | 2.30e3 | 2.36e-2 | 6.12e1 | 9.34e1 | 2.08e-3 | 9/9 | 0 |
| nonconvex_l_hanging | 1 | mixed_lr | 2.16e3 | 2.51e-2 | 3.23e1 | 3.29e1 | 2.08e-3 | 9/9 | 0 |
| nonconvex_l_hanging | 1 | neumann | 1.78e3 | 3.03e-2 | -1.28e-14 | 7.45 | 2.08e-3 | 9/9 | 1 |
| nonconvex_l_hanging | 2 | dirichlet | 2.14e5 | 1.19e-2 | 3.70e1 | 1.03e2 | 2.78e-5 | 18/18 | 0 |
| nonconvex_l_hanging | 2 | mixed_lr | 2.06e5 | 1.24e-2 | 2.36e1 | 4.15e1 | 2.78e-5 | 18/18 | 0 |
| nonconvex_l_hanging | 2 | neumann | 1.99e5 | 1.28e-2 | 9.18e-15 | 7.83 | 2.78e-5 | 18/18 | 1 |
| hanging | 1 | dirichlet | 4.34e2 | 3.99e-2 | 3.83e1 | 8.42e1 | 2.60e-3 | 30/30 | 0 |
| hanging | 1 | mixed_lr | 4.13e2 | 4.19e-2 | 2.37e1 | 3.43e1 | 2.60e-3 | 30/30 | 0 |
| hanging | 1 | neumann | 3.43e2 | 5.05e-2 | 1.94e-14 | 7.74 | 2.60e-3 | 30/30 | 1 |
| hanging | 2 | dirichlet | 3.55e4 | 2.30e-2 | 3.38e1 | 6.90e1 | 8.65e-5 | 60/60 | 0 |
| hanging | 2 | mixed_lr | 3.41e4 | 2.39e-2 | 2.38e1 | 3.22e1 | 8.65e-5 | 60/60 | 0 |
| hanging | 2 | neumann | 3.18e4 | 2.57e-2 | -3.37e-13 | 7.49 | 8.65e-5 | 60/60 | 1 |

Independent Voronoi additions (not in probe SPD section): `voronoi1` r=2 dir W_ff cond `3.1e6`, min
`6.75e-3`; `voronoi2` r=1 cond `1.3e5`, r=2 cond `1.6e8` (min `9.66e-4`, max `1.5e5`, size 5493);
`voronoi2` r=2 dir Schur min `33.37`; neumann e0 `2.76e-11`, e1 `7.48`; `A@1` residual `~3e-14`,
gauge `5.7e-16`. Probe `spd_summary` all True; 28 topology audits all True.

### 4.4 Conservation, mutation, quadrature convention

- 16 solution rows (nonconvexL/hanging × r=1,2 × 4 boundaries): max cell balance `3.31e-12`, global
  `3.44e-12`, assembled harness `6.63e-12`; arbitrary-state harness `0.0`; arbitrary global identity
  `<1e-12`; auxiliary cancellation max macro/fine difference `8.88e-16`, internal-face imbalance
  `~1e-16`; P0 incidence all pass; mutation flip boundary flux sign `3.32e-12 → 0.955` (red).
- Probe §5.3 convention gap (`harness testkit default8` = `cell_residuals` − polygon deg8 balance, matched
  context): nonconvexL trig `3.39e-5`, smooth `5.13e-4`; hanging trig `1.37e-7`, smooth `5.80e-7`;
  poly2 `~1e-16` (both conventions agree). Cell balance with assembled load remains `~1e-13` for
  trig/smooth. Direct `testkit.check_balance_identity` on single-context poly2 passes; on multi-case
  shared-u caches it raises by design (M1), documented in report §5.3.
- Exactness/convergence KKT residuals `<=1.30e-12`; symmetry `0.0`; solver residuals tiny on graded
  (`max KKT 2.59e-13`, cell balance `<=3.32e-11`).

### 4.5 Sensitivity (probe final + independent)

- Probe 7 cases: max pressure solution difference L2 `2.743e-6`, max flux solution difference L2
  `5.868e-5` (smooth_var r=2 nonconvex); polynomial control max P `2.23e-14`, Q `8.75e-13`; default path
  unaffected `0.0`. Cases: nonconvexL r1 trig, r2 trig/smooth/poly2; hanging0 r2 trig; hanging1 r2 trig;
  voronoi0 r2 trig.
- Independent (error differences): poly2 r1 `|dP|=1.7e-16, |dQ|=8.9e-16`; r2 `|dP|=4.3e-15,
  |dQ|=2.2e-13`; trig r1 `|dP|=1.8e-10, |dQ|=7.5e-10`; trig r2 `1.7e-8, 4.1e-8`; smooth r1 `3.9e-8,
  1.6e-6`; smooth r2 `8.5e-7, 8.1e-6`. `+4` diagnostic only; non-vacuous on trig/smooth.

### 4.6 Scope-control exceptions (final; recorded verbatim in probe results)

- `nonconvex_l_hanging`: tri → `ValueError: pf-rt-tri requires triangular cells`; quad →
  `ValueError: pf-rt-quad requires quadrilateral cells; cell 0 has 7 vertices`; centroid →
  `ValueError: centroid vertex dual requires a pure quadrilateral primal mesh`.
- `hanging(0)`: tri same; quad `... cell 0 has 5 vertices`; centroid same.
- `voronoi_mixed(0)`: tri same; quad `... cell 1 has 6 vertices`; centroid same.
- New macro adapter assembles/solves same three meshes (r=1,2); e.g., nonconvexL r=2 P `1.19e-14`, Q
  `4.20e-13`.

### 4.7 Geometry and auxiliary quality (probe report §3; independent checks agree)

| family | cells (L0..) | edge hist range | d²/A max | edge ratio max | collinear / hanging | aux min tri angle (last) | aux min area (last) |
|---|---|---|---:|---:|---|---:|---:|
| hanging | 10,40,160,640,2560 | `{4,5}` | 2.0 | 2.0 | `2/2,4/4,8/8,16/16,32/32` | 18.43° | 2.44e-4 |
| graded_hanging | 10,40,160,640 | `{4,5}` | 7.1→63.0 | 7→63 | `2/2,4/4,8/8,16/16` | 0.91° | 7.63e-6 |
| voronoi_mixed | 9,36,144,576 | 4–8 | 2.42–2.51 | 48.8→714.4 | 0 / 0 | 0.05° | 7.72e-7 |
| nonconvex_l_hanging | 3 | `{4:2,7:1}` | 2.67 | 4.0 | 1 / 1 | 7.13° | 6.25e-2 |

All areas `1.0` (to 1e-15); 28/28 aux audits pass; min detJ equals min triangle area*2; hanging L4 has
5152 aux triangles, 2592 internal faces.

### 4.8 Lean (T4) independent verification

- Module `HOFVM/PFRTPolygonMacro/MacroPressureSchur.lean`: 566 lines; 20 theorems/lemmas + 4 defs; imports
  `HOFVM.PFRTTri.KktAlgebra` and `Mathlib.Logic.Equiv.Fin.Basic`; no `sorry`/`admit`/custom axiom/
  `native_decide` (grep only a comment at line 554).
- Independent `python3 scripts/lean_verify.py check ...`: **PASS (66.87s)**; placeholders/axioms 0;
  `#print axioms sweep: 20 theorems checked, 0 failures`; exit 0. Lean-macro's recorded build:
  `[3138/3138] Built ... (55s)`, `Build completed successfully (3138 jobs)`; 12 explicit `#print axioms`
  standard `[propext, Classical.choice, Quot.sound]`.
- Mutation: `p*s+q*r → p*s−q*r` KILLED (proof fails at quadratic-row certificate; statement falsified at
  `p=q=r=1, s=2+√5` with det 0); first attempted `2*a*q→2*a*s` survived and is honestly explained
  (mutated statement still true; quadratic rows force c₂=c₄=c₅=0).
- Formula alignment: our independent Python reconstruction of `transferBlockRT1/RT2` matches every adapter
  `T` block with `max=0.00e+00` on nonconvexL/hanging0/voronoi0, r=1,2; also matches Lean-macro's claim
  (which used hanging L2/voronoi L1).
- Scope: abstract congruence SPD/kernel; `schur W (B_fine*T)=T^T schur W B_fine T`; Galerkin normal
  equation; block transfer injectivity from local block injectivity + owner surjectivity; concrete r=1,2
  local blocks injective from `detJ≠0,h≠0`; global T injective. Explicit hypotheses `W_ff` SPD, `B_f`
  injective, owner surjective, `detJ/h` nonzero; no convergence/mesh-uniform/ear-clipping/gauge proof.
  `scripts/lean_verify.py check`'s “20 unconditional” heuristic ignores binder names `hW/hB/...`; evidence
  doc correctly lists hypotheses as genuine (not a gap, just heuristic).

## 5. Prioritized fixes

### Numeric side (T3 is complete; remaining items for Lead/next round)
1. **P0 — target/spec reconciliation (B1/B2).** Either amend spec §7.3/§7.6/§8 to state the achievable
   targets and expected red rows (recommended for this numeric wave), or redesign the macro pressure space
   / flux reconstruction to recover r=1 exactness and r+1 flux order (changes the candidate and must be
   re-locked). Do not report E1 pass under current targets; keep `targetStatus: limited` and red rows.
2. **P1 — integrate evidence/claims.** Add candidate `README.md` with spec SHA-256, contract id/hash,
   verdict, headline numbers, red rows, Lean bridge scope, reproduction commands; reconcile
   `verdict.uncoveredObligations` with T4; update T1 `Q_quadrature`/`Q_P4`/statuses; put T4 in
   `docs/theorem-tree.md` / `docs/assumption-ledger.md` (module/assumptions/status); decide optional
   `HOFVM.lean` import after build-time review; exclude unrelated untracked Lean files.
3. **P1 — report Voronoi conditioning / SPD coverage.** Add `voronoi_mixed` W_ff spectra/conditioning to
   probe SPD (or explicitly state untested) and report aux min-angle/min-area + W_ff cond in README; avoid
   “machine precision” wording for Voronoi r=2 flux (observed `~6.5e-12`/`3.8e-11`, still `<2e-8`).
4. **P2 — tests/probe hardening.** T coefficient check at `>=nq` points or exact coefficients; add
   `reconstruct` test; add single- vs multi-context harness test for a nonpolynomial poly2-like source or
   probe schema check; keep `probe.py` helper usage documented or reduce private API coupling; label
   poly2 sensitivity as control; clean dead `sites` assignment; refresh report “~1e-14” wording to exact
   maxima (Minor 1).
5. **P2 — spec wording precision.** Fix §4 constant-row wording (M5/m1), §5 SPD/PSD sentence (m2),
   §2 graded map wording (m3), and ensure both spec mirrors remain identical.

### Lean side (T4 delivered; Lead integration)
1. Integrate `HOFVM/PFRTPolygonMacro/MacroPressureSchur.lean` + assumptions into theorem-tree/
   assumption-ledger/obligation manifest; record it as bounded reduced-SPD/assembly bridge only (no
   convergence/coercivity/approximation). Do not alter theorem statements; theorem-tree status should
   reflect “proved algebraic node, geometric hypotheses open”.
2. If continuing Lean: discharge `W_ff` SPD for the actual auxiliary RT mass (existing PFRTTri assets may
   help), `B_f` full column rank, ear-clipping geometry/owner surjectivity, and pure-Neumann gauge
   algebra; then approximation/consistency/error estimates. Do not add hypotheses equivalent to the
   conclusion; keep `hW/hB` explicit until proved.
3. Preserve standard-axioms evidence and mutation record; rerun `lean_verify.py check/mutate` if module or
   dependencies change; ensure full `lake build`/gate state is reported honestly (prior full-gate issue
   from untracked `ReferenceGlobalMeanZeroGauge.lean` should not be included in candidate).

### Lead
1. Decide verdict: recommend **`usable-in-scope / target limited`** (matching T3 `targetStatus=limited`)
   with explicit E1 flux-target miss and r=1 flux red; do not claim high-order flux r+1 or §7.3 pass.
2. Before commit: add candidate README; update spec §4/§5/§7.3/§7.6/§8 if approved (or record deviations
   in commit message); refresh T1 manifest; integrate T4 files/ledger; remove/exclude untracked unrelated
   Lean temp files; verify final diff/test counts/probe artifacts.
3. If the user's requirement is strict r+1 flux high-order convergence, this macro format does not meet
   it; treat as a documented negative result for the macro pressure-space pairing, not a tuning failure.

## 6. Snapshot evolution (preliminary → final)

- **A (initial read, 23:24; adapter 534 lines, meshes 251, tests 178, spec 180):** `quadrature_extra` in
  scheme constructor; `constant_mode_incidence` required assemble (test ERROR); `cell_residuals` used
  `min_degree=8` + stale context; Voronoi L3 failed due to 13-decimal vertex identity; r=1 exactness 4
  test failures; r=2 exactness passed; no probe/Lean. Test run: 7 tests, 4 failures + 1 error.
- **B (23:30–23:36; adapter 720–823 lines, meshes 257, spec 198):** numeric-probe added fixed auxiliary
  rule/diagnostic helper and removed `quadrature_extra`; Voronoi 12-decimal identity (L3 builds 576 cells);
  `constant_mode_incidence` from auxiliary non-vacuous; residual load assembled; context-aware residual
  helpers; probe/Lean in progress. Remaining at B: `solve(system)` ignored passed system; same-mesh
  `oriented_face_fluxes` silently picked last context; tests old (r=1 red 4 failures); probe/Lean missing.
- **C (23:39–23:47; final):** context fixes (`system_token`, stored-u matching, ambiguous same-u raise);
  tests updated to 15 including poly1 diagnostic, red expectedFailure, conservation/mutation, source
  quadrature convention, SPD/Gram/T-rank, parameter purity, stale/ambiguous context, identical-u
  regression; spec mirror synced (Voronoi canonicalization + assembled-load convention + +4 diagnostic);
  probe.py rewritten to 2287 lines with all §7 sections; T4 Lean module + evidence delivered; T3 probe
  completed 92s, partial=False/errors=0.
- **Bugs caught & fixed during audit (record):** (i) `_ctx_for` `if self._last_ctx in matches` compared
  dicts containing numpy/sparse arrays → `ValueError`, failing first probe exactness run; fixed to
  matches>1 raise; regression `test_ambiguous_identical_solution_contexts_are_rejected` added.
  (ii) probe `_measure_case` rows lacked `family`/`r` → `KeyError: 'r'` in exactness/poor_quality/report;
  fixed by adding keys. (iii) probe `conservation_quadrature_convention` mapped `harness_testkit_default8`
  to assembled harness; fixed to `harness_identity_testkit_default8`; report §5.3 now shows the true
  default8 gaps. Audit verified all three fixes in final outputs; no regression test for probe schema
  (recommend minor M4).
- **Remaining after final:** target/spec contradictions B1/B2 (decision needed), candidate README/spec
  metadata, T1 manifest refresh, T4 integration, Voronoi conditioning/SPD coverage, minor test hardening.
  `research/lean/pf-rt-polygon-macro-audit-2026-12-18.md` (this file) and
  `.mimo-team/outbox/polygon-auditor.md` are the auditor's only writes.

## 7. Final file:line map (key evidence)

- Spec: `research/energy/candidates/pf-rt-polygon-macro/spec.md`
  - §2 Voronoi canonicalization `:55-60`; graded wording `:45-48`; families/metrics `:39-65`.
  - §3 ear clipping `:67-76` (ear rule in adapter `:77-136`, validation `:57-75`).
  - §4 pressure/T/B/f `:85-102`; conservation/`constant macro-pressure row` `:104-113`; load convention
    `:115-120`.
  - §5 SPD/Neumann `:122-135`.
  - §6 quadrature/parameter registry `:137-152` (exact numerals `max(10,2r+6)`, `max(12,2r+4)`, `2r+8`).
  - §7.1 scope `:155-156`; §7.2 topology `:157-159`; §7.3 exactness `:160-163`; §7.4 conservation/mutation
    `:164-166`; §7.5 SPD/kernel `:167-169`; §7.6 convergence/E1 `:170-175`; §7.7 poor quality `:176-179`;
    §7.8 sensitivity `:180-181`; §7.9 incremental `:182-183`.
  - §8 boundaries/thresholds `:185-198`.
- Adapter: `py/fvm_research/adapters/pf_rt_polygon_macro.py`
  - ear clipping/validation `:34-136`; `_triangle_quality` `:138-156`; `_assemble_fine_B` `:158-192`;
    `_FineTriAdapter` `:194-205`; `_DiagnosticPlus4FineTriAdapter` `:207-220`;
    `PFRTPolygonMacroAdapter` `:222-236`; `auxiliary`/audit/T/B/quality `:242-445`; `assemble`/token
    `:447-529`; `solve` `:531-552`; `_ctx_for` `:554-602`; `_flux_from_pressure`/`_flux_for_ctx`
    `:604-619`; `oriented_face_fluxes` `:621-632`; `_assembled_cell_sources` `:634-645`;
    `cell_residuals` `:647-654`; `conservation_residual` `:656-670`; `pressure_l2_error`,
    `flux_l2_error`, `pressure_mass_matrix`, `constant_pressure_vector`, `constant_mode_incidence`,
    `quadrature_sensitivity_adapter` `:672-869`.
- Meshes: `py/fvm_research/polygon_meshes.py`: `mesh_quality` `:54-92`; `hanging_polygon_mesh` `:95-142`;
  `nonconvex_l_hanging_mesh` `:145-164`; `_voronoi_cell` `:191-209`; `voronoi_mixed_mesh` `:212-257`
  (dead `sites` `:220-226`; 12-decimal `vid` key `:240-256`).
- Tests: `py/tests/test_pf_rt_polygon_macro.py`: mesh tests `:97-161`; auxiliary/T/incidence `:164-208`;
  exactness r2/poly1/r1-red `:210-257`; expectedFailure `:258-274`; red mechanism `:276-294`; conservation/
  mutation `:297-350`; source quadrature `:352-372`; SPD/Gram/activity `:374-429`; parameter/quadrature
  `:431-469`; stale context `:471-499`; identical-u ambiguity `:501-543`; scope controls `:545-570`.
- Probe: `probe/energy/pf-rt-polygon-macro/probe.py`: `_measure_case` `:231-293`; `section_parameters`
  `:355`; scope `:437`; topology `:525`; Voronoi identity `:621`; exactness `:665`; conservation `:785`;
  SPD `:956`; internal activity `:1102`; convergence `:1240`; fine diagnostic `:1361`; poor quality
  `:1416`; sensitivity `:1463`; `build_verdict` `:1589` (schemeStatus `:1636`, targetStatus `:1645`,
  deviations `:1706`); `write_report` `:1803`; `main` `:2163`.
  Final outputs: `results.json` (`partial=false`, 12/12 sections, errors `[]`), `report.md` (§0 summary,
  §3 geometry, §4 exactness, §5 conservation/§5.3 convention, §6 SPD, §7 E1, §8 graded, §9 sensitivity,
  §10 incremental, §11 boundaries), `verdict-num.json` (`targetStatus=limited`),
  `probe.log` (hash above).
- Lean: `HOFVM/PFRTPolygonMacro/MacroPressureSchur.lean`: congruence `:85-130`; Schur assembly
  `:141-190`; block transfer `:205-320`; concrete RT1/RT2 blocks `:368-460`; local injectivity
  `:375-522`; global T injectivity `:525-552`; `#print axioms` `:555-566`.
  Evidence: `research/lean/pf-rt-polygon-macro-lean-2026-12-18.md` (theorems §2, math §3, verification
  §4, gaps §6, integration §7); outbox `.mimo-team/outbox/lean-macro.md`.
- Manifest: `research/lean/pf-rt-tri-proof-obligations.json` `Q_quadrature` (stale re `quadrature_extra`);
  `Q_P4` open; T1 report `research/lean/pf-rt-tri-obligation-report.md`.

## 8. Audit scripts (read-only; `/tmp` only)

- `/tmp/audit_geom.py`, `/tmp/audit_geom2.py`, `/tmp/audit_fuzz2.py`, `/tmp/audit_voronoi.py`
  (ear clipping, fuzz, Voronoi levels/root cause; preliminary snapshot evidence).
- `/tmp/audit_exact.py`, `/tmp/audit_cons.py`, `/tmp/audit_cons2.py`, `/tmp/audit_algebra.py`,
  `/tmp/audit_checks2.py`, `/tmp/audit_T_rank.py`, `/tmp/audit_ctx3.py` (exactness, conservation,
  T/B/f, constant rows, context, T rank; preliminary/in-flight).
- `/tmp/audit_spd.py`, `/tmp/audit_conv.py`, `/tmp/audit_hangL4.py`, `/tmp/audit_graded.py`,
  `/tmp/audit_tri_conv.py`, `/tmp/audit_bc.py`, `/tmp/audit_vor3.py` (SPD, convergence, fine control,
  boundaries, Voronoi L3).
- `/tmp/final_verify.py` → `/tmp/final_verify.log` (all key checks rerun on final hashes; exactness,
  convergence, algebra/T/Lean blocks, context, SPD/conditioning, sensitivity, probe artifacts).
- Independent Lean check log: `/tmp/audit_lean_check.log`.
Run with `PYTHONPATH=py ~/miniconda3/envs/py312/bin/python` from `/Users/jage/AI/hofvm`.

## 9. Lead post-audit verification rerun (2026-12-18)

After the audit snapshot, the Lead reran the full probe (`python3
probe/energy/pf-rt-polygon-macro/probe.py`, exit 0, `partial=False`, `errors=0`,
`total runtime 92.9s`) and independently reran
`python3 scripts/lean_verify.py check HOFVM/PFRTPolygonMacro/MacroPressureSchur.lean`
(PASS, 66.0 s, 20 theorems, 0 axiom failures). The verdict and all numerical/
theorem results are unchanged. The rerun regenerated `results.json`, `report.md`
and `probe.log`, so their hashes in §1 are superseded by the post-rerun files:

- `results.json`: `39f77751f56d82ff263623fd861ded38dcc0e52110a9b8d460fec7e654f296d1`
- `report.md`: `29d3612f830ec483ec5184c5b828d60e7f0b87819eafdfb5c6e1988e017a6bc4`
- `probe.log`: `3c988336c6b7aee71905ea35681d3a1744f2f4e174d0681d78ee1207bcccbbea`
- `verdict-num.json`, spec, adapter, meshes, tests, Lean module and Lean evidence
  hashes in §1 are unchanged.

## 10. Post-audit user-requested H1 report update (2026-12-19)

The user requested that the numerical report be organized directly by mesh family
with columns `h — L2 error — H1 error — convergence order`. The Lead added
`pressure_h1_errors` (broken H1 norm of the macro pressure, `sqrt(||p_h-p||_L2^2 +
||grad(p_h-p)||_L2^2)`) to the adapter, recorded it in the probe/results, rewrote
report §7 by mesh family, and added a non-vacuous H1 regression test. This is a
reporting/diagnostic addition only: no scheme definition, parameter registry,
pre-registered target, or conservation/SPD result changed. The new pressure H1
fitted orders are r=1 ≈1.00 and r=2 ≈2.00 (non-graded hanging/voronoi), i.e. order
r, while pressure L2 remains r+1. The full probe rerun finished with
`partial=False`, `errors=0` in 100.6 s; tests are now 16 (`expected failures=1`).

Hashes after this post-audit change (superseding the corresponding §1 rows):

- adapter `py/fvm_research/adapters/pf_rt_polygon_macro.py`:
  `004b69a32da4d2c1505999ea62120400a7fb06a0ef33c6b35f338f1a55cf9b62`
- tests `py/tests/test_pf_rt_polygon_macro.py`:
  `f3bd02b1bc725907d050ee5c821cd3be0130a59a540a80e1afdb5c37ba2c6f4c`
- probe `probe/energy/pf-rt-polygon-macro/probe.py`:
  `d6cad0559c7a9f30957eb39caf7e8c55635bf5c1a6ab40b876554c01a75fc207`
- results: `25f456eea98d201dd12cc6871f10803465e80037896cb6cb65c2118bc0be6778`
- report: `6c491c086df3f36cce93802f101b882cbb4f3cb9eca9d47e5f4abaec35b1e6a0`
- verdict-num: `a2d4f908d5d790acddac35aa718615fa6c34f3dbaf945627fd0d8a675778e2e7`

The independent audit itself was not rerun on the H1 addition; the Lead reran the
16 tests and the full probe. The original B1/B2 verdict is unchanged.
