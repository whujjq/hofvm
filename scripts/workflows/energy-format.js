export const meta = {
  name: 'energy-format',
  description: 'HOFVM 高阶 SPD 能量格式：构造 →（数值 ∥ Lean）双通道验证 → 失败 Lean 证反 → 裁决',
  phases: [
    { title: 'Construct', detail: '构造可证伪的能量形式候选（P1–P4 义务写清）' },
    { title: 'Verify', detail: '每候选：数值实验 ∥ Lean 形式化（双通道并行）' },
    { title: 'Refute', detail: '验证失败 → Lean 证反（¬P 反例定理）或最小数值反例' },
    { title: 'Judge', detail: '合并双通道裁决，产账本行与下一轮建议' },
  ],
}

// ---- 常量（仓库约定；勿在此放时间戳/随机数，经 args 传入） ----
const REPO = '/Users/jage/AI/hofvm'
const PROBE = 'probe/energy'

// ---- schemas ----
const CAND_SCHEMA = {
  type: 'object',
  properties: {
    candidates: {
      type: 'array',
      items: {
        type: 'object',
        properties: {
          id: { type: 'string', description: 'kebab 短 id，如 ring-hi1' },
          name: { type: 'string' },
          energy: { type: 'string', description: '能量 E 的显式公式（面基变量上的二次型）' },
          variables: { type: 'string', description: '面基变量定义（如边差分 δ=D u）' },
          fluxRule: { type: 'string', description: 'F=∂E/∂u 的预期面通量形式' },
          conservation: { type: 'string', description: 'P1 守恒机制（为何两端反号）' },
          kernel: { type: 'string', description: 'P2 核/稳定项设计' },
          consistency: { type: 'string', description: 'P3 高阶一致性论证' },
          parameters: { type: 'string', description: 'P4 手调参数清单（应为空或几何定标）' },
          mathSketch: { type: 'string', description: '脱离 Lean 的数学论证（规则1 先于形式化）' },
          falsifiable: { type: 'string', description: '可证伪陈述（什么观测判死）' },
          mutation: { type: 'string', description: '变异点：改坏什么应使哪条断言变红' },
        },
        required: ['id', 'name', 'energy', 'variables', 'fluxRule', 'conservation', 'kernel', 'mathSketch', 'falsifiable'],
      },
    },
  },
  required: ['candidates'],
}

const NUM_SCHEMA = {
  type: 'object',
  properties: {
    candidateId: { type: 'string' },
    status: { type: 'string', enum: ['pass', 'fail', 'partial', 'not-run'] },
    checks: {
      type: 'array',
      items: {
        type: 'object',
        properties: {
          name: { type: 'string', description: 'P1-face-locality / P2-lambda-min / P3-rates / P3-reproduction / P4-params' },
          redLight: { type: 'string', description: '一条可跑的断言命令 + 阈值' },
          result: { type: 'string', enum: ['red', 'green', 'n.a.'] },
          value: { type: 'string', description: '实测值（不裁剪，如实记）' },
        },
        required: ['name', 'redLight', 'result', 'value'],
      },
    },
    mutationTested: { type: 'boolean', description: '是否在故意改坏的变体上先见过红' },
    rates: { type: 'string', description: '收敛阶摘要（quad/tri，末段斜率）' },
    findingsFile: { type: 'string', description: '落盘证据路径（probe.py 输出/CSV）' },
    notes: { type: 'string' },
  },
  required: ['candidateId', 'status', 'checks', 'mutationTested', 'findingsFile'],
}

const LEAN_SCHEMA = {
  type: 'object',
  properties: {
    candidateId: { type: 'string' },
    status: { type: 'string', enum: ['proved', 'partial', 'blocked', 'refuted', 'not-run'] },
    theorems: {
      type: 'array',
      items: {
        type: 'object',
        properties: {
          name: { type: 'string' },
          statement: { type: 'string' },
          status: { type: 'string', enum: ['proved', 'binder', 'blocked', 'counterexample'] },
          failureClass: { type: 'string', enum: ['A', 'B', 'C', 'D', 'E', ''], description: '规则3 失败分类，仅 blocked/counterexample 时填' },
        },
        required: ['name', 'statement', 'status'],
      },
    },
    mutationTested: { type: 'boolean' },
    axiomsOk: { type: 'boolean', description: '#print axioms 仅标准三公理' },
    findingsFile: { type: 'string', description: 'probe.lean 路径 + lake env lean 输出落盘' },
    blocker: { type: 'string', description: '快照模板（THEOREM/CURRENT GOAL/.../NEXT ATTEMPT），blocked 时必填' },
  },
  required: ['candidateId', 'status', 'theorems', 'mutationTested', 'axiomsOk', 'findingsFile'],
}

const REFUTE_SCHEMA = {
  type: 'object',
  properties: {
    candidateId: { type: 'string' },
    refuted: { type: 'boolean' },
    refutation: { type: 'string', description: '反例构造或不可证论证（数学层面）' },
    leanFile: { type: 'string', description: 'refute.lean 路径（¬P 定理；无则写 none 并给数值反例路径）' },
    classification: { type: 'string', enum: ['A', 'B', 'C', 'D', 'E', 'counterexample', ''] },
    salvageable: { type: 'string', description: '该候选可救部分/修补方向（可为空）' },
  },
  required: ['candidateId', 'refuted', 'refutation', 'leanFile', 'classification'],
}

const JUDGE_SCHEMA = {
  type: 'object',
  properties: {
    verdicts: {
      type: 'array',
      items: {
        type: 'object',
        properties: {
          candidateId: { type: 'string' },
          verdict: { type: 'string', enum: ['pass', 'refuted', 'open', 'iterate'] },
          rationale: { type: 'string' },
          nextAction: { type: 'string', description: '唯一下一步，一句话' },
        },
        required: ['candidateId', 'verdict', 'rationale', 'nextAction'],
      },
    },
    ledgerRows: { type: 'string', description: 'docs/numerical-experiments.md 待追加行（实验|配方|关键指标|与断言比较|红绿|排除什么），每行一条' },
    failureRows: { type: 'string', description: 'docs/FAILURES-hofvm.md / proof_attempts.jsonl 待追加行（Lean 失败）' },
    summary: { type: 'string' },
  },
  required: ['verdicts', 'ledgerRows', 'summary'],
}

// ---- prompts（自包含：子代理无本会话上下文） ----
function constructPrompt(round) {
  return [
    '你是 HOFVM 项目的【能量格式构造者】。工作目录 ' + REPO + '。本轮 round=' + round + '。',
    '',
    '背景（先读，勿全读，用 grep 定位）：README.md §1-3；docs/numerical-scheme-spec.md（现行格式口径）；',
    'docs/hofvm2-design-study.md §1-3（W1-W10 弱点 + Direction A/B/C）；docs/small-eta-coercivity.md（罚脆弱）；',
    '参考实现 ~/AI/SM-VFVM-cm/README.md §1.3（SM-VFVM：能量→通量=能量梯度→矩阵=Hessian 的范例，四门全过）。',
    '',
    '目标：构造【高阶 + SPD】的能量格式候选。设计第一原理：能量建在面基变量上，',
    '通量 := ∂E/∂u（离散变分导数），矩阵 := Hessian ⇒ 对称白送；凸 + 核=常数 ⇒ 正定。',
    '每个候选必须过四义务：P1 面局部单值守恒通量（随链式法则免费出现）；',
    'P2 核恰为常数或被凸稳定项填掉、常数对 h 一致；P3 多项式复现 ⇒ 高阶一致性；P4 无手调参数（几何/Λ 定标）。',
    '',
    '要求：',
    '1. 产出 2-4 个候选，角度互异（例：环三角形高阶梯度能量 / 增广能量+静态凝聚 / mimetic 基能量；不限于此）。',
    '2. 每候选先写【脱离 Lean 的数学论证】（规则1）：能量公式、面基变量、∂E/∂u 的推导、守恒机制、核分析。',
    '3. 每候选给【可证伪陈述】：什么观测/反例判它死刑；给【变异点】：改坏哪个量应使哪条断言变红。',
    '4. 每候选落盘 spec.md：mkdir -p ' + PROBE + '/<id> 并写入 ' + PROBE + '/<id>/spec.md。',
    '5. 诚实标注不确定处（雾区：IC/求积/边界处理），不要为了让候选好看而弱化义务。',
    '',
    '用 StructuredOutput 返回；candidates[].id 用 kebab 短名。',
  ].join('\n')
}

function numPrompt(c) {
  return [
    '你是 HOFVM 项目的【数值验证者】。工作目录 ' + REPO + '。候选 ' + c.id + '（' + c.name + '）。',
    '候选规格见 ' + PROBE + '/' + c.id + '/spec.md（先读它）。能量：' + c.energy,
    '变量：' + c.variables + '；通量规则：' + c.fluxRule + '；可证伪陈述：' + c.falsifiable,
    '',
    '任务：实现 ' + PROBE + '/' + c.id + '/probe.py（纯 NumPy/SciPy/sympy，轻量，Mac 可跑，n≤64），',
    '验证 P1-P4 红灯断言并出具裁决。纪律：',
    '1. 【先变异后断言】：每条断言先在故意改坏的变体上确认见红（改法参考 spec 的 mutation 字段），红绿都记录。',
    '2. 检查项（checks[]）：P1-face-locality（sympy 对 E 求 ∂E/∂u 系数，非面局部项必须为 0，',
    '   并验 F̂(K,σ)+F̂(L,σ)=0 机器精度）；P2-lambda-min（装配小网格矩阵，最小特征值>0 除常数模；',
    '   搜核模/棋盘模）；P3-reproduction（多项式场复现 <1e-9）；P3-rates（光滑制造解 u1=sin(πx)sin(πy)、',
    '   quad/tri 两族 n=8..64，L² 末段斜率阈值=候选声明的名义阶-0.15）；P4-params（参数清单为空/几何定标）。',
    '3. 一次只动一个变量；数值收敛阶如实记账不裁剪。',
    '4. 账本行格式（写进 notes）：实验|配方|关键指标|与断言比较|红/绿|排除了什么。',
    '5. 证据落盘：probe.py 可复跑；输出/CSV 写入 ' + PROBE + '/' + c.id + '/（findingsFile 填实际路径）。',
    '',
    '用 StructuredOutput 返回 NUM 裁决；红灯如实报 red——红不是你的失败，是候选的裁决。',
  ].join('\n')
}

function leanPrompt(c) {
  return [
    '你是 HOFVM 项目的【Lean 形式化验证者】。工作目录 ' + REPO + '。候选 ' + c.id + '（' + c.name + '）。',
    '候选规格见 ' + PROBE + '/' + c.id + '/spec.md（先读它）。能量：' + c.energy + '；通量规则：' + c.fluxRule,
    '',
    '任务：把候选的 P1-P4 写成 Lean 定理并证明/判定。目标文件 ' + PROBE + '/' + c.id + '/probe.lean',
    '（import Mathlib 或 HOFVM.* 均可；命名空间自定）。硬性要求：',
    '1. 【开跑前】grep research/lean/proof_attempts.jsonl 同类 goal/策略，勿重复已记录的死路。',
    '2. 【规则1】先在 spec 的 mathSketch 上补全数学论证，再动手；禁随机策略试探。',
    '3. 【规则2】先 exact?/apply?/rw?/simp? 搜 Mathlib；建议显式写入最终证明。',
    '4. 三个核心方向：P1 能量梯度=单值面通量 + 两胞反对称（结构恒等式，最便宜，先做）；',
    '   P2 核刻画/条件正定（可带显式 binder 假设，禁止把结论当假设）；P3 多项式复现（reproduction）。',
    '5. probe.lean 必须存在且 `lake env lean ' + PROBE + '/' + c.id + '/probe.lean` exit 0：',
    '   0 sorry/admit/axiom；定理用 variable binder 呈现假设；#print axioms 仅 [propext, Classical.choice, Quot.sound]。',
    '6. 【变异测试】改坏一个常数确认目标定理变红且指对位置，再改回。',
    '7. 【反停滞】同一错误 3 次停下精读 goal；同一论证 2 次换策略；5 次不成功出快照 blocker',
    '   （THEOREM/CURRENT GOAL/LOCAL CONTEXT/MATHEMATICAL MEANING/PREVIOUS ATTEMPTS/CURRENT BLOCKER(A-E)/NEXT ATTEMPT/SUCCESS CRITERION）；',
    '   10 次停止自主重试。失败分类：A 数学障碍/B 形式化/C 证明工程/D 缺库引理/E 计算极限。',
    '8. 若判定候选性质为【假】：不要硬证，把反例方向写进 verdict（status=refuted + failureClass=A），',
    '   留给证反代理正式造反例。',
    '9. 失败记录一行追加到 research/lean/proof_attempts.jsonl（schema 见 research/lean/README.md）。',
    '',
    '用 StructuredOutput 返回 LEAN 裁决；findingsFile 填 probe.lean 路径与 lake 输出落盘路径。',
  ].join('\n')
}

function refutePrompt(r) {
  const c = r.c
  const numStr = r.num ? ('数值裁决 status=' + r.num.status + '，红灯：' + JSON.stringify(r.num.checks || [])) : '数值通道无结果'
  const leanStr = r.lean ? ('Lean 裁决 status=' + r.lean.status + '，theorems=' + JSON.stringify(r.lean.theorems || []) + '，blocker=' + (r.lean.blocker || '')) : 'Lean 通道无结果'
  return [
    '你是 HOFVM 项目的【证反者】。工作目录 ' + REPO + '。候选 ' + c.id + '（' + c.name + '）验证失败。',
    '候选规格：' + PROBE + '/' + c.id + '/spec.md。能量：' + c.energy + '；可证伪陈述：' + c.falsifiable,
    '失败证据 —— ' + numStr + '；' + leanStr,
    '',
    '任务：把失败升格为【机器可查的反例】。仓库先例（学它们的形态）：',
    'HOFVM/NstarCounterexample.lean（几何反例 norm_num 求值）、HrowBridge 的 hrow_general_form_false、',
    'NormBridge.no_l2_energyNorm_equivalence（常数场反例）。',
    '',
    '1. 造【最小反例】：最小 patch/最小网格 + 显式数据（能 ℚ 上求值就 ℚ），指出是 P1-P4 哪一门死。',
    '2. 在 Lean 证否：写 ' + PROBE + '/' + c.id + '/refute.lean，形如 `theorem ' + c.id + '_p1_false : ¬ (…)`，',
    '   0 sorry，`lake env lean ' + PROBE + '/' + c.id + '/refute.lean` exit 0，#print axioms 仅标准三公理。',
    '   数值反例则固化成可复跑红灯回归（probe.py 保持报红）。',
    '3. 失败分类填 A-E（通常反例=A/counterexample）；若候选仍有可救部分（如仅 P2 死、P1/P3 活），',
    '   在 salvageable 写修补方向。',
    '4. 一句话回答：这个候选【为什么】死——给构造者的信息要精确到"哪个假设/哪一步不成立"。',
    '',
    '用 StructuredOutput 返回 REFUTE 裁决；leanFile 填 refute.lean 路径（无数值反例时填 none 并给数值路径）。',
  ].join('\n')
}

function judgePrompt(results) {
  const digest = results.map(function (r) {
    return {
      candidate: r.c ? { id: r.c.id, name: r.c.name, falsifiable: r.c.falsifiable } : null,
      num: r.num || null,
      lean: r.lean || null,
      refutation: r.refutation || null,
    }
  })
  return [
    '你是 HOFVM 项目的【裁决者】。工作目录 ' + REPO + '。',
    '',
    '本轮双通道结果（JSON 摘要）：',
    JSON.stringify(digest, null, 2),
    '',
    '任务：',
    '1. 【只认磁盘证据】逐候选读 ' + PROBE + '/<id>/ 下的 verdict-*.json 与输出文件核对摘要；',
    '   不一致处以磁盘为准并标注。',
    '2. 逐候选裁决（verdicts[]）：pass（四义务全绿+双通道互证）/ refuted（有反例定理或确凿红灯）/ ',
    '   open（binder 挂起，性质未判死）/ iterate（可修，指出改什么）。rationale 引用具体红灯/定理名；',
    '   nextAction 给【唯一下一步】一句话。',
    '3. ledgerRows：按账本行格式（实验|配方|关键指标|与断言比较|红/绿|排除了什么）给数值实验行，',
    '   供主代理审后并入 docs/numerical-experiments.md。',
    '4. failureRows：Lean 失败/反例给 docs/FAILURES-hofvm.md 与 research/lean/proof_attempts.jsonl 的待追加行。',
    '5. summary：表格化总结（宁少勿多），指出候选间共享的失败根因（若有）。',
    '',
    '用 StructuredOutput 返回 JUDGE 裁决。',
  ].join('\n')
}

// ---- flow ----
const argsIn = (typeof args === 'object' && args) ? args : {}
const round = argsIn.round || 1
const ts = argsIn.timestamp || 'undated'

phase('Construct')
let cands = argsIn.candidates || null
if (!cands || !cands.length) {
  const r = await agent(constructPrompt(round), { label: 'construct', phase: 'Construct', schema: CAND_SCHEMA, effort: 'high' })
  cands = (r && r.candidates) ? r.candidates : []
  log('Construct: ' + cands.length + ' 个候选（round=' + round + '，' + ts + '）')
}
if (!cands.length) {
  return { round: round, judged: { verdicts: [], ledgerRows: '', summary: '构造阶段无候选，未进入验证' }, raw: [] }
}

phase('Verify')
const results = (await pipeline(cands,
  (c) => parallel([
    () => agent(numPrompt(c), { label: 'num:' + c.id, phase: 'Verify', schema: NUM_SCHEMA }),
    () => agent(leanPrompt(c), { label: 'lean:' + c.id, phase: 'Verify', schema: LEAN_SCHEMA, gate: 'cd ' + REPO + ' && lake env lean ' + PROBE + '/' + c.id + '/probe.lean' }),
  ]).then(function (vs) {
    return { c: c, num: vs[0], lean: vs[1] }
  }),
  (r, c) => {
    if (!r) return null
    const numBad = !r.num || r.num.status !== 'pass'
    const leanBad = !r.lean || r.lean.status !== 'proved'
    if (!numBad && !leanBad) {
      r.refutation = null
      return r
    }
    if (typeof agentError === 'function') {
      const e1 = agentError('num:' + c.id)
      const e2 = agentError('lean:' + c.id)
      if (e1) r.numError = e1
      if (e2) r.leanError = e2
    }
    return agent(refutePrompt(r), {
      label: 'refute:' + c.id, phase: 'Refute', schema: REFUTE_SCHEMA, effort: 'high',
      gate: 'cd ' + REPO + ' && lake env lean ' + PROBE + '/' + c.id + '/refute.lean',
    }).then(function (ref) {
      r.refutation = ref
      return r
    })
  }
)).filter(Boolean)

log('Verify/Refute 完成：' + results.length + '/' + cands.length + ' 候选有完整裁决')

phase('Judge')
const judged = await agent(judgePrompt(results), { label: 'judge', phase: 'Judge', schema: JUDGE_SCHEMA, effort: 'high' })

return {
  round: round,
  candidates: cands.map(function (c) { return c.id }),
  judged: judged,
  raw: results,
}
