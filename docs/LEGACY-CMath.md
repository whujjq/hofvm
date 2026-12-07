# CMath 遗留树证据边界（2026-12-06 复核）

`CMath/` 是旧二阶/超收敛树，不属于当前路线 A 的 `HOFVM/` 主链。
`lake build` 成功只表示 Lean 接受带占位的文件，不表示主定理已证。

## 不得作为完成证据的文件

- `CMath/Approximation/Interpolation.lean`：含 `sorry`，已撤回“无 sorry/已证”表述；
- `CMath/Approximation/BrambleHilbert.lean`：依赖上游占位，已改为归约框架；
- `CMath/Approximation/BHGeneral.lean`：`affine_interp_exists` 仍为占位；
- `CMath/Superconvergence/HUH2.lean`：`recovery_stability` 仍为占位；
- `CMath/Superconvergence/Residual.lean`：`hsplit_derived`、`hEK_derived` 裸陈述已被文件自评为假；
- `CMath/Superconvergence/SuperComplete.lean`：调用上述占位/假命题，继承 `sorryAx`，不得作为完整超收敛证明。

## 使用纪律

1. 当前路线 A 只能引用 `HOFVM/` 中经 `#print axioms` 核验的定理；
2. 旧 CMath 的“已证”字样必须由逐定理公理输出支持，不能凭文件注释或构建成功；
3. 修复顺序：先补 `affine_interp_exists` 与 `interp_error_bound`，再检查下游；Residual 两条假命题须改陈述而不是补 sorry；
4. 详细失败史见 `docs/FAILURES.md` 与 `docs/FAILURES-hofvm.md`。
