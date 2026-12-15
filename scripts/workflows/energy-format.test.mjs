// energy-format.js 分支测试（审查 W2/W3/W4/W5/W6 修复的回归覆盖）。
// 打桩 workflow 运行时（agent/pipeline/parallel/phase/log/agentError/args），
// 用合成场景驱动脚本控制流，断言路由与 gate 行为。运行：node scripts/workflows/energy-format.test.mjs
import { readFileSync } from 'node:fs'

const src = readFileSync(new URL('./energy-format.js', import.meta.url), 'utf8')
const body = src.replace('export const meta', 'const meta')

let failures = 0
function check(name, cond, detail) {
  if (cond) { console.log('PASS', name) }
  else { failures++; console.log('FAIL', name, detail ?? '') }
}

function makeRunner(scenario) {
  const calls = []
  const pipelineCalls = []
  const agent = async (prompt, opts) => {
    calls.push({ label: opts.label, prompt, opts })
    const l = opts.label
    if (l === 'construct') return { candidates: scenario.candidates }
    if (l.startsWith('num:')) return scenario.num(l.slice(4))
    if (l.startsWith('lean:')) return scenario.lean(l.slice(5))
    if (l.startsWith('refute:')) return scenario.refute ? scenario.refute(l.slice(7)) : { candidateId: l.slice(7), refuted: true, evidenceType: 'lean-counterexample', refutation: 'x', leanFile: 'y', classification: 'A' }
    if (l === 'judge') return { verdicts: [], acceptanceChecklist: 'ok', proofAttemptsRows: '', summary: 'ok' }
    throw new Error('unexpected label ' + l)
  }
  const pipeline = async (items, ...stages) => {
    pipelineCalls.push(items.map((i) => i.id))
    const out = []
    for (const item of items) {
      let prev = item
      try {
        for (let s = 0; s < stages.length; s++) prev = await stages[s](prev, item, s)
        out.push(prev)
      } catch { out.push(null) }
    }
    return out
  }
  const parallel = async (thunks) => Promise.all(thunks.map((t) => t().catch(() => null)))
  const run = new Function('agent', 'pipeline', 'parallel', 'phase', 'log', 'agentError', 'args',
    `return (async () => {\n${body}\n})()`)
  return {
    calls, pipelineCalls,
    exec: (args) => run(agent, pipeline, parallel, () => {}, () => {}, () => undefined, args),
  }
}

const GREEN_NUM = (id) => ({ candidateId: id, status: 'pass', checks: [{ name: 'P1', redLight: 'x', result: 'green', value: '0' }], mutationTested: true, findingsFile: 'f' })
const PROVED_LEAN = (id) => ({ candidateId: id, status: 'proved', theorems: [{ name: 't', statement: 's', status: 'proved' }], mutationTested: true, axiomsOk: true, placeholdersOk: true, buildLog: 'b', findingsFile: 'f' })
const CAND = (id) => ({ id, name: id, energy: 'E', variables: 'z', fluxRule: 'F', conservation: 'c', kernel: 'k', consistency: 'i', parameters: '', scope: 'cartesian', novelty: 'n', mathSketch: 'm', falsifiable: 'f' })

// S1 双绿：不进 Refuter，无 blocker
{
  const r = makeRunner({ candidates: [CAND('a1')], num: GREEN_NUM, lean: PROVED_LEAN })
  await r.exec({ round: 1, timestamp: 't' })
  check('S1 pass 路径不触发 Refuter', !r.calls.some((c) => c.label.startsWith('refute:')))
  check('S1 judge 被调用', r.calls.some((c) => c.label === 'judge'))
}

// S2 数值具体红灯：进 Refuter，gate 条件化
{
  const r = makeRunner({
    candidates: [CAND('a2')],
    num: (id) => ({ candidateId: id, status: 'fail', checks: [{ name: 'P1', redLight: 'cmd', result: 'red', value: '1.2e-3' }], mutationTested: true, findingsFile: 'f' }),
    lean: PROVED_LEAN,
  })
  await r.exec({ round: 1, timestamp: 't' })
  const ref = r.calls.find((c) => c.label.startsWith('refute:'))
  check('S2 数值红灯触发 Refuter', !!ref)
  check('S2 Refuter gate 条件化（test ! -f）', !!ref && ref.opts.gate.includes('test ! -f'), ref && ref.opts.gate)
}

// S3 Lean blocked + 数值 partial：不进 Refuter，走 blocker
{
  const r = makeRunner({
    candidates: [CAND('a3')],
    num: (id) => ({ candidateId: id, status: 'partial', checks: [{ name: 'P1', redLight: 'c', result: 'green', value: '0' }], mutationTested: true, findingsFile: 'f' }),
    lean: (id) => ({ candidateId: id, status: 'blocked', theorems: [{ name: 't', statement: 's', status: 'blocked', failureClass: 'D' }], mutationTested: false, axiomsOk: true, placeholdersOk: true, buildLog: 'b', findingsFile: 'f', blocker: 'snap' }),
  })
  const res = await r.exec({ round: 1, timestamp: 't' })
  check('S3 blocked 不触发 Refuter', !r.calls.some((c) => c.label.startsWith('refute:')))
  check('S3 blocker 路由已记录', res.raw[0].blocker && res.raw[0].blocker.route === 'blocked-not-refuted')
}

// S4 Lean 反例：进 Refuter
{
  const r = makeRunner({
    candidates: [CAND('a4')],
    num: GREEN_NUM,
    lean: (id) => ({ candidateId: id, status: 'refuted', theorems: [{ name: 't', statement: 's', status: 'counterexample', failureClass: 'A' }], mutationTested: true, axiomsOk: true, placeholdersOk: true, buildLog: 'b', findingsFile: 'f' }),
  })
  await r.exec({ round: 1, timestamp: 't' })
  check('S4 Lean 反例触发 Refuter', r.calls.some((c) => c.label.startsWith('refute:')))
}

// S5 批量：5 候选 batchSize=2 → pipeline 3 批
{
  const r = makeRunner({ candidates: ['b1', 'b2', 'b3', 'b4', 'b5'].map(CAND), num: GREEN_NUM, lean: PROVED_LEAN })
  await r.exec({ round: 1, timestamp: 't', batchSize: 2 })
  check('S5 批量 2：pipeline 调用 3 批', r.pipelineCalls.length === 3, JSON.stringify(r.pipelineCalls))
  check('S5 批量大小受控', r.pipelineCalls.every((b) => b.length <= 2))
}

// S6 源码卫生：无陈旧路径；本地写入；条件 gate
{
  check('S6 无已封存文档的现行引用', !/docs\/numerical-scheme-spec|docs\/hofvm2-design-study|docs\/small-eta-coercivity/.test(body))
  check('S6 引用 docs/archive/ 标注历史', body.includes('docs/archive/'))
  check('S6 proof_attempts 本地化', body.includes('proof_attempts.local.jsonl'))
  check('S6 Refuter gate 条件化', body.includes('test ! -f'))
  check('S6 Lean gate 查编译器输出而非源码文本', body.includes('uses .sorry.') && !body.includes('grep -nE'), '注释误杀已修')
  check('S6 数学契约口径', body.includes('r = ∇_u E = G_h^T φ') || body.includes('r=∇_u E=G_h^Tφ'))
}

console.log(failures === 0 ? 'ALL TESTS PASSED' : failures + ' TEST(S) FAILED')
process.exit(failures === 0 ? 0 : 1)
