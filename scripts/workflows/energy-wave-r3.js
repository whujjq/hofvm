export const meta = {
  name: 'energy-format',
  description: 'HOFVM 高阶 SPD 能量格式：构造 →（数值 ∥ Lean）双通道验证 → 仅在具体反例时证反 → 磁盘证据裁决',
  phases: [
    { title: 'Construct', detail: '构造可证伪候选（去重 + P1–P4 义务 + 适用域声明）' },
    { title: 'Verify', detail: '每候选：数值 ∥ Lean 双通道并行（批量 2–3，写候选本地文件）' },
    { title: 'Refute', detail: '仅当出现具体可复现红灯/反例时证反（blocked 走 blocker，不强证）' },
    { title: 'Judge', detail: '磁盘证据机械验收（pass 门槛硬清单）+ 聚合共享写入' },
  ],
}

// ---- 常量（仓库约定；时间戳经 args 传入，脚本内禁 Date/Math.random） ----
const REPO = '/Users/jage/AI/hofvm'
const PROBE = 'probe/energy'

// ---- 数学契约（贯穿所有 prompt；见审查 Part C）----
//   z = G_h u      ：有向面变量映射
//   φ = ∂E/∂z      ：面变量共轭（= W_h z）
//   r = ∇_u E = G_h^T φ ：单元残差
//   P1 义务 = 证 r = D_h^T F̂ ：残差恰为单值面通量的有向和（面局部 + 两端反号 + 边界面单侧项）。
//   禁止把「面通量 = ∂E/∂u」——除非 u 字面上就是有向面变量。
const CONTRACT = [
  '【数学契约（全程一致，勿用旧口径）】z=G_h u（有向面变量）；φ=∂E/∂z（面共轭）；r=∇_u E=G_h^Tφ（单元残差）。',
  'P1 义务 = 显式构造 F̂ 并证 r=D_h^T F̂（面局部单值、两端反号、边界面单侧项）——链式法则本身不给出这个分解。',
  'SPD 口径：A_h=G_h^T W_h G_h；对称=W_h 对称，半正定=W_h 半正定；严格正定须核刻画 ker A_h=ker G_h=常数',
  '（周期/Neumann=PSD+常数核；Dirichlet/零均值商空间上才谈 SPD）。均匀稳定=对参考离散 H1/Gram 的广义特征值',
  '下界对 h 一致——禁止拿裸欧氏 λ_min 代替。',
].join('\n')

// ---- schemas ----
const CAND_SCHEMA = {
  type: 'object',
  properties: {
    candidates: {
      type: 'array',
      items: {
        type: 'object',
        properties: {
          id: { type: 'string', description: 'kebab 短 id；新 id 必须与 REGISTRY/probe 不冲突' },
          name: { type: 'string' },
          energy: { type: 'string', description: '能量 E 的显式公式（写清变量 z=G_h u）' },
          variables: { type: 'string', description: '全局未知 u、面变量 z、辅助变量（若有）' },
          fluxRule: { type: 'string', description: 'F̂ 公式 + r=D_h^T F̂ 分解（不是 ∂E/∂u！）' },
          conservation: { type: 'string', description: 'P1：incidence 恒等式 + 边界面处理' },
          kernel: { type: 'string', description: 'P2：ker 刻画 + 均匀稳定口径（PSD/SPD 分清）' },
          consistency: { type: 'string', description: 'P3：分开写多项式复现、能量精确、cell residual 精确、物理面通量精确、荷载/边界；注明核心主张与目标层级' },
          parameters: { type: 'string', description: 'P4：全部系数与定标依据' },
          scope: { type: 'string', description: '适用域：网格族/系数类/边界条件/多项式空间（测试矩阵据此生成）' },
          novelty: { type: 'string', description: '与 REGISTRY 现有候选/已有方法的差异点（重命名的已证伪候选不算新）' },
          mathSketch: { type: 'string', description: '脱离 Lean 的数学论证（规则1）' },
          falsifiable: { type: 'string', description: '可证伪陈述' },
          mutation: { type: 'string', description: '变异点' },
        },
        required: ['id', 'name', 'energy', 'variables', 'fluxRule', 'conservation', 'kernel', 'consistency', 'parameters', 'scope', 'novelty', 'mathSketch', 'falsifiable'],
      },
    },
  },
  required: ['candidates'],
}

const NUM_SCHEMA = {
  type: 'object',
  properties: {
    candidateId: { type: 'string' },
    status: { type: 'string', enum: ['pass', 'fail', 'partial', 'blocked', 'not-run'] },
    checks: {
      type: 'array',
      items: {
        type: 'object',
        properties: {
          name: { type: 'string' },
          redLight: { type: 'string', description: '一条可跑命令 + 阈值' },
          result: { type: 'string', enum: ['red', 'green', 'n.a.'] },
          value: { type: 'string', description: '实测值（red 必填——红必须可复现）' },
          scope: { type: 'string', description: '该检查在其声明适用域内/外' },
        },
        required: ['name', 'redLight', 'result', 'value'],
      },
    },
    mutationTested: { type: 'boolean' },
    predictedOrders: { type: 'string', description: 'L2/能量H1/通量 各范数的预测阶（跑之前写下）' },
    rates: { type: 'string' },
    findingsFile: { type: 'string', description: '落盘证据（probe.py 输出/CSV/日志）' },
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
          failureClass: { type: 'string', enum: ['A', 'B', 'C', 'D', 'E', ''] },
        },
        required: ['name', 'statement', 'status'],
      },
    },
    mutationTested: { type: 'boolean' },
    axiomsOk: { type: 'boolean' },
    placeholdersOk: { type: 'boolean', description: '无 sorry/admit/自定义 axiom（grep 日志）' },
    buildLog: { type: 'string', description: 'lake env lean 输出落盘路径（必填）' },
    findingsFile: { type: 'string' },
    blocker: { type: 'string', description: '快照模板（blocked 时必填）' },
  },
  required: ['candidateId', 'status', 'theorems', 'mutationTested', 'axiomsOk', 'placeholdersOk', 'buildLog', 'findingsFile'],
}

const REFUTE_SCHEMA = {
  type: 'object',
  properties: {
    candidateId: { type: 'string' },
    refuted: { type: 'boolean' },
    evidenceType: { type: 'string', enum: ['lean-counterexample', 'numerical', 'both'], description: '数值反例不得冒充形式化证否' },
    refutation: { type: 'string' },
    leanFile: { type: 'string', description: 'refute.lean 路径；无数值反例时写 none' },
    classification: { type: 'string', enum: ['A', 'B', 'C', 'D', 'E', 'counterexample', ''] },
    salvageable: { type: 'string' },
  },
  required: ['candidateId', 'refuted', 'evidenceType', 'refutation', 'leanFile', 'classification'],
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
          verdict: { type: 'string', enum: ['pass', 'refuted', 'blocked', 'partial'] },
          schemeStatus: { type: 'string', enum: ['usable-in-scope', 'conditional', 'invalid', 'open'] },
          targetStatus: { type: 'string', enum: ['met', 'limited', 'not-met', 'open'] },
          evidenceLevel: { type: 'string', enum: ['E0', 'E1', 'E2', 'E3'], description: '禁止跨级推断：E0 有限 patch / E1 网格族数值 / E2 离散定理 / E3 收敛定理+文献' },
          specHash: { type: 'string', description: 'P0 规格锁 SHA-256（与 spec.md 顶部一致；不一致=未锁规格）' },
          rationale: { type: 'string' },
          nextAction: { type: 'string' },
        },
        required: ['candidateId', 'verdict', 'schemeStatus', 'targetStatus', 'evidenceLevel', 'specHash', 'rationale', 'nextAction'],
      },
    },
    acceptanceChecklist: { type: 'string', description: '逐候选双轴审查：scheme validity（定义/守恒/可解/稳定）与 target attainment（阶数/参数/Lean/新颖性）；逐项列变异和 binder' },
    ledgerRows: { type: 'string' },
    proofAttemptsRows: { type: 'string', description: 'proof_attempts 待追加 JSONL 行（聚合输出，勿直接改共享账本）' },
    summary: { type: 'string' },
  },
  required: ['verdicts', 'acceptanceChecklist', 'proofAttemptsRows', 'summary'],
}

// ---- prompts ----
// 精简 args 兼容：候选详情可只写在盘上 spec.md（防 args 超 16KiB 被丢弃——2026-12-14 事故教训）
function fld(c, k) {
  return (c && c[k]) ? c[k] : '（详见 ' + PROBE + '/' + (c ? c.id : '?') + '/spec.md）'
}

function constructPrompt(round) {
  return [
    '你是 HOFVM 项目的【能量格式构造者】。工作目录 ' + REPO + '。本轮 round=' + round + '。',
    CONTRACT,
    '',
    '背景（按序读，这是唯一现行口径）：AGENTS.md §0-1；docs/agent-handoff.md（决策链+进度）；',
    'docs/energy-format-workflow.md；README.md §1-4；research/energy/candidates/REGISTRY.md（现有候选全表）；',
    'research/lean/README.md。历史材料只经 docs/archive/ 实际路径引用并标注"历史"——',
    'docs/archive/numerical-scheme-spec.md、docs/archive/hofvm2-design-study.md 等均为已封存旧方向，不是现行规格。',
    '',
    '【去重义务】新候选前必须对照 REGISTRY + probe/energy/ + research/energy/ + docs/FAILURES-hofvm.md：',
    '能量 ansatz/DOF/通量分解/核论证/一致性空间/适用域逐项比较，写明 mathematically new 的确切点；',
    '已证伪候选的重命名/微调不算新候选。',
    '【P0 规格锁（docs/energy-format-workflow.md §2.0）】spec.md 顶部必须有 spec_id + 版本 + SHA-256（对正文计算），',
    '含自由度向量/重构映射/能量（含荷载项）/残差与面通量/求积/适用域/待证已证清单——缺字段只做设计审查不进验证；',
    '边界闭合+荷载泛函=一等公民章节（wex-1/anq-1/cart-1 三案死因）；均匀稳定证书（广义特征值、h 一致）=P2 强制项。',
    '',
    '要求：1-2 个候选（宁缺毋滥）；每候选字段含 scope（网格族/系数类/边界/多项式空间——测试矩阵据此生成）与 novelty；',
    '先写脱离 Lean 的数学论证（规则1）；P1 的 r=D_h^T F̂ 分解必须显式推导（链式法则不自动给出）；',
    'P2 区分 PSD+常数核 vs 约束空间 SPD；P3 区分 P_k/Q_k 并把复现/能量精确/cell residual 精确/物理通量精确/荷载/边界分开陈述，',
    '标明哪些是方法核心、哪些是目标阶层；物理面通量精确不得默认等同于守恒或 cell-balance consistency；',
    'P4 列全部系数。落盘 ' + PROBE + '/<id>/spec.md。',
    '',
    '用 StructuredOutput 返回。',
  ].join('\n')
}

function numPrompt(c) {
  return [
    '你是 HOFVM 项目的【数值验证者】。工作目录 ' + REPO + '。候选 ' + c.id + '（' + c.name + '）。',
    CONTRACT,
    '候选规格：' + PROBE + '/' + c.id + '/spec.md（先读）。能量：' + fld(c, 'energy') + '；通量规则：' + fld(c, 'fluxRule'),
    '声明适用域（scope）：' + fld(c, 'scope') + '——【测试矩阵严格按声明域生成】：Cartesian-only 候选不测三角形/畸变网格，',
    '声明什么测什么，域外测试只能作为旁记、不得计入红绿。',
    '',
    '漏斗顺序（便宜的先，P1 死了就停贵的）：',
    'G1 P1 面局部分解：sympy 精确有理算术对 E 求 r=∇_uE 并找 r=D_h^T F̂ 分解；非面局部项≠0 即红，',
    '   若面局部分解失败且是该方法的核心守恒机制，则最小化反例后停止昂贵测试；若只是可选的高阶物理通量精确度失败，保留其他通道以裁决受限方案是否仍可用；',
    'G2 P2 核/谱：最小 patch 精确秩/核维数（ker A=ker G=常数？）；再做细化谱研究——',
    '   【均匀稳定=对参考离散 H1/Gram 的广义特征值下界】（均值零商空间），禁用裸欧氏 λ_min 代替；PSD/SPD 分开报；',
    'G3 P3/P4：逐项分开测——复现（完整单项式基）、双线性能量精确、cell residual 精确、物理面通量精确、荷载/边界闭合；',
    '物理面通量精度单列，不得从能量精确或局部守恒推得；',
    '   求积扰动变异；制造解最后跑；L2/能量H1/通量 三范数分开报，【跑之前写下预测阶】；',
    'G4 变异：每条断言先在改坏变体上见红。',
    '',
    '纪律：一次只动一个变量；如实记账不裁剪；只写 ' + PROBE + '/' + c.id + '/ 本地文件',
    '（verdict-num.json + findings + 日志）；【禁止写共享账本】（proof_attempts/FAILURES/REGISTRY 由聚合者合并）。',
    '红灯如实报 red（可复现：redLight 命令 + value 实测值必填）。',
    '用 StructuredOutput 返回。',
  ].join('\n')
}

function leanPrompt(c) {
  return [
    '你是 HOFVM 项目的【Lean 形式化验证者】。工作目录 ' + REPO + '。候选 ' + c.id + '（' + c.name + '）。',
    CONTRACT,
    '候选规格：' + PROBE + '/' + c.id + '/spec.md（先读）。能量：' + fld(c, 'energy') + '；通量规则：' + fld(c, 'fluxRule'),
    '',
    '任务：把候选实际方程（不是简化替身）的 P1-P4 写成 Lean 定理。目标 ' + PROBE + '/' + c.id + '/probe.lean。硬性要求：',
    '1. 开跑前 grep research/lean/proof_attempts.jsonl 与 agent_handoffs/ 同类 goal/策略。',
    '2. 规则1：先在 mathSketch 上补全数学论证再动手。',
    '3. 核心方向：P1 的 r=D_h^T F̂ incidence 分解（结构恒等式，先做）；P2 的 ker A_h=ker G_h=常数（binder 显式）；',
    '   P3 复现定理。定理命名与陈述用契约口径（z/G_h/φ/r/D_h），禁用「F=∂E/∂u」。',
    '4. probe.lean 必须 `lake env lean ' + PROBE + '/' + c.id + '/probe.lean` exit 0；0 sorry/admit/自定义 axiom；',
    '   #print axioms 仅标准三项；假设一律 variable binder——binder 即条件定理，不许当无条件 pass 上报。',
    '5. 变异测试一个常数确认目标定理变红，日志落盘。',
    '6. 反停滞：同错 3 次停；同论证 2 次换；5 次出快照 blocker（THEOREM/CURRENT GOAL/…/NEXT ATTEMPT）；10 次停。',
    '7. 失败分类 A 数学/B 形式化/C 工程/D 缺库/E 计算极限。判定命题为【假】时 status=refuted+failureClass=A，',
    '   反例方向写明，留给证反代理。',
    '8. 【共享写入序列化】失败记录写 ' + PROBE + '/' + c.id + '/proof_attempts.local.jsonl（schema 见 research/lean/README.md），',
    '   【禁止直接追加 research/lean/proof_attempts.jsonl】——由 Judge 聚合、主代理单点合并。',
    '9. buildLog 必填（lake env lean 输出落盘路径）；placeholdersOk 需 grep 证据。',
    '用 StructuredOutput 返回。',
  ].join('\n')
}

function refutePrompt(r) {
  const c = r.c
  const numStr = r.num ? ('数值裁决 status=' + r.num.status + '，红灯：' + JSON.stringify((r.num.checks || []).filter(x => x.result === 'red'))) : '数值通道无结果'
  const leanStr = r.lean ? ('Lean 裁决 status=' + r.lean.status + '，theorems=' + JSON.stringify(r.lean.theorems || []) + '，blocker=' + (r.lean.blocker || '')) : 'Lean 通道无结果'
  return [
    '你是 HOFVM 项目的【证反者】。工作目录 ' + REPO + '。候选 ' + c.id + '（' + c.name + '）出现【具体可复现红灯/反例】。',
    CONTRACT,
    '候选规格：' + PROBE + '/' + c.id + '/spec.md。可证伪陈述：' + fld(c, 'falsifiable'),
    '失败证据 —— ' + numStr + '；' + leanStr,
    '',
    '任务：若核心方法主张为假，把失败升格为机器可查的反例。若只有目标阶/可选通量精度未达，提出降阶/限域 salvage 与新 spec 版本，不自动宣布底层方案无效。先例：HOFVM/NstarCounterexample.lean、hrow_general_form_false、',
    'NormBridge.no_l2_energyNorm_equivalence。',
    '1. 最小反例（最小 patch + 显式数据，ℚ 上求值），指出 P1-P4 哪门死、在其声明适用域内。',
    '2. 能在 Lean 证否则写 ' + PROBE + '/' + c.id + '/refute.lean（形如 `theorem ' + c.id + '_p?_false : ¬(…)`，0 sorry，',
    '   lake env lean exit 0）→ evidenceType=lean-counterexample 或 both；',
    '   只有数值反例时如实标 evidenceType=numerical、leanFile=none——【数值反例不得冒充形式化证否】。',
    '3. 分类 A-E（反例通常 A/counterexample）；可救部分写 salvageable。',
    '4. 一句话回答候选为什么死（精确到哪条假设/哪步不成立）。',
    '用 StructuredOutput 返回。',
  ].join('\n')
}

function judgePrompt(results) {
  const digest = results.map(function (r) {
    return {
      candidate: r.c ? { id: r.c.id, name: r.c.name, scope: r.c.scope, falsifiable: r.c.falsifiable } : null,
      num: r.num || null,
      lean: r.lean || null,
      refutation: r.refutation || null,
      blocker: r.blocker || null,
    }
  })
  return [
    '你是 HOFVM 项目的【裁决者/聚合者】。工作目录 ' + REPO + '。',
    CONTRACT,
    '本轮结果摘要：',
    JSON.stringify(digest, null, 2),
    '',
    '任务：',
    '1. 【只认磁盘证据】逐候选读 ' + PROBE + '/<id>/ 的 verdict-*.json、findings、buildLog、mutation 日志核对摘要；不一致以磁盘为准并标注。',
    '2. 【双轴裁决】verdict 只能取 pass/refuted/blocked/partial，同时必须填 schemeStatus 与 targetStatus。',
    '   schemeStatus=usable-in-scope：规格完整，声明域内实际离散问题可解，守恒及支撑求解的稳定性有匹配证据；',
    '   conditional：依赖明确未证假设；invalid：核心定义/守恒/可解/稳定主张有域内反例；open：证据不足。',
    '   targetStatus=met/limited/not-met/open：分别说明阶数、参数自由度、Lean 认证和新颖性达成情况。',
    '   pass 只表示项目目标所需层级全部达成；partial 可同时为 schemeStatus=usable-in-scope，意为有效但低阶/限域/未达新颖目标。',
    '   只有核心方法性质被证伪才 refuted；物理面通量精度不是默认硬门，若非核心项未达，应单列目标缺口并评估新规格降阶。',
    '   变异实际运行、未杀死项如实列出，预期证据文件全部存在；pass 还要求 Lean lake env lean exit 0、标准三公理、无 sorry/admit、无未 discharge binder；',
    '   partial 的 Lean/数值证据按其声称范围标级；有未 discharge binder 就列为 conditional/open，不把条件结论记成无条件有效。',
    '   refuted 仅当锁定规格的核心主张有可复现反例（Lean ¬P 或数值反例且 evidenceType 如实）；目标层精度属性失败须按是否核心分别裁决，并提供新规格 salvage；blocked=证明/工具/资源阻碍未判真假；',
    '   partial=方法可能可用但目标层级未全达或仍有开放义务。',
    '3. acceptanceChecklist：逐候选逐项打勾表（含 specHash 与 spec.md 顶部一致性核对）。',
    '4. ledgerRows：账本行（实验|配方|关键指标|与断言比较|红/绿|排除什么），供主代理合并。',
    '5. proofAttemptsRows：把各候选 proof_attempts.local.jsonl 的行聚合输出（JSONL 文本）——',
    '   【你也不许直接改 research/lean/proof_attempts.jsonl】。',
    '6. summary：表格化，跨候选共享失败根因。',
    '用 StructuredOutput 返回。',
  ].join('\n')
}

// ---- flow ----
const argsIn = { round: 4, timestamp: "2026-12-14", batchSize: 2, candidates: [
  { id: "r3g-1", name: "incidence-coupled Gram·基线", scope: "形状正则多边形（宣称）；最小补丁稀疏模式", falsifiable: "强制行组在最小稀疏/畸变 patch Farkas 不可行" },
  { id: "r3g-2", name: "incidence-coupled Gram·边界能量项", scope: "形状正则多边形（宣称）；W_∂ 单侧设计", falsifiable: "边界通量行+对称 W_∂ 联立不可行" },
  { id: "r3t-1", name: "Cartesian 全张量 Λ 张量积", scope: "Cartesian/张量积等距（宣称），全 Λ 含混合块", falsifiable: "B2 边界能量项 Farkas 证死" },
] }
const round = argsIn.round || 1
const ts = argsIn.timestamp || 'undated'
const BATCH = Math.max(1, Math.min(3, argsIn.batchSize || 2)) // W5：并发预算，默认 2 候选/批

phase('Construct')
let cands = argsIn.candidates || null
if (!cands || !cands.length) {
  const r = await agent(constructPrompt(round), { label: 'construct', phase: 'Construct', schema: CAND_SCHEMA, effort: 'high' })
  cands = (r && r.candidates) ? r.candidates : []
  log('Construct: ' + cands.length + ' 个候选（round=' + round + '，' + ts + '，batch=' + BATCH + '）')
}
if (!cands.length) {
  return { round: round, judged: { verdicts: [], acceptanceChecklist: '', proofAttemptsRows: '', summary: '构造阶段无候选，未进入验证' }, raw: [] }
}

phase('Verify')
const results = []
for (let bi = 0; bi < cands.length; bi += BATCH) {
  const batch = cands.slice(bi, bi + BATCH)
  log('Verify 批次 ' + (bi / BATCH + 1) + '：' + batch.map(function (c) { return c.id }).join(', '))
  const batchResults = (await pipeline(batch,
    (c) => parallel([
      () => agent(numPrompt(c), { label: 'num:' + c.id, phase: 'Verify', schema: NUM_SCHEMA }),
      () => agent(leanPrompt(c), {
        label: 'lean:' + c.id, phase: 'Verify', schema: LEAN_SCHEMA,
        // W4：编译 + 无占位符 双条件 gate
        gate: 'cd ' + REPO + ' && lake env lean ' + PROBE + '/' + c.id + '/probe.lean && ! grep -nE "\\bsorry\\b|\\badmit\\b" ' + PROBE + '/' + c.id + '/probe.lean',
      }),
    ]).then(function (vs) {
      return { c: c, num: vs[0], lean: vs[1] }
    }),
    (r, c) => {
      if (!r) return null
      if (typeof agentError === 'function') {
        const e1 = agentError('num:' + c.id)
        const e2 = agentError('lean:' + c.id)
        if (e1) r.numError = e1
        if (e2) r.leanError = e2
      }
      // ---- W2 状态安全路由：只有具体可复现红灯/反例才进 Refuter ----
      const numRed = !!(r.num && (r.num.checks || []).some(function (x) { return x.result === 'red' && x.value }))
      const leanCE = !!(r.lean && (r.lean.status === 'refuted' || (r.lean.theorems || []).some(function (x) { return x.status === 'counterexample' })))
      const toolFailure = !!((r.numError && !r.num) || (r.leanError && !r.lean))
      if (numRed || leanCE) {
        return agent(refutePrompt(r), {
          label: 'refute:' + c.id, phase: 'Refute', schema: REFUTE_SCHEMA, effort: 'high',
          // W3：条件化 gate——refute.lean 不存在时视为通过（数值反例合法，不得强造 Lean 文件）
          gate: 'cd ' + REPO + ' && (test ! -f ' + PROBE + '/' + c.id + '/refute.lean || lake env lean ' + PROBE + '/' + c.id + '/refute.lean)',
        }).then(function (ref) {
          r.refutation = ref
          return r
        })
      }
      const bothGreen = r.num && r.num.status === 'pass' && r.lean && r.lean.status === 'proved'
      if (!bothGreen) {
        // blocked/partial/not-run/tool 失败：不强证反，记 blocker
        r.refutation = null
        r.blocker = {
          route: 'blocked-not-refuted',
          numStatus: r.num ? r.num.status : 'missing',
          leanStatus: r.lean ? r.lean.status : 'missing',
          reason: toolFailure ? 'tool/agent failure（见 numError/leanError）' : '未出现具体可复现红灯/反例——证明或验证阻碍，不作证否',
        }
      } else {
        r.refutation = null
      }
      return r
    }
  )).filter(Boolean)
  results.push.apply(results, batchResults)
}

log('Verify/Refute 完成：' + results.length + '/' + cands.length + ' 候选有完整记录')

phase('Judge')
const judged = await agent(judgePrompt(results), { label: 'judge', phase: 'Judge', schema: JUDGE_SCHEMA, effort: 'high' })

return {
  round: round,
  batchPolicy: BATCH,
  candidates: cands.map(function (c) { return c.id }),
  judged: judged,
  raw: results,
}
