import Mathlib

/-!
# probe/energy/wex-1/refute.lean —— wex-1 反例（机器可查，ℚ 显式数据）

候选规格：`probe/energy/wex-1/spec.md`。本文件把数值裁决的红灯**升格为 Lean 反例**，
两处死点均在候选**声明适用域内**（Cartesian 控制族 + Dirichlet 单侧闭合都在 scope 内）：

1. **P1 门（spec fluxRule §4 字面公式）死**：spec「统一写法：F̂_σ = −ε_{Kσ}φ_σ 于边界面」
   （配 §2 的 ε_{Kσ}=+1（n_σ 出 K）约定）在 Dirichlet 边界面符号滑移：
   链式法则给 r_K ⊃ +φ_σ（z_σ = ū_K −ĝ_σ ⇒ ∂z_σ/∂ū_K = +1），
   而字面公式的贡献是 ε_{Kσ}F̂_σ = −φ_σ，缺口 **r − D^T F̂ = 2φ_∂ ≠ 0**（逐项恒等式
   `wex1_p1_mismatch_identity`；ℚ 反例 `wex1_p1_boundary_flux_formula_false`）。
   取 W = spec 自己的 1D 锚 (1/6)tridiag(1,4,1)（对称、正定、面邻域支撑），
   1D Dirichlet 3 胞链、u=0、ĝ=(1,0,0,0)：缺口 = −4/3 = 2φ_0。
   **绿灯对照**（变异测试纪律）：修正版 F̂_σ = +ε_{Kσ}φ_σ 于边界面
   （sgn=[+1,−1,−1,+1]）使 r = D^T F̂ **恒等式级成立**（`wex1_p1_corrected_green`）
   ——红灯能变绿，修一符即闭合；但字面合同（统一 F̂=−εφ）确实是假命题。

2. **P3 门（consistency-3：平衡类承载 P₂ 逐面通量精确）死**：2D Cartesian 1×1（n=1，
   宽度比 1 ∈ [1/2,2] 属局部宽度平衡类）p=xy 的 ℚ 显式实例上，通量行（Wz = f，
   f_σ = −∫_σ ∇p·n_out，spec 通量行 RHS）一旦成立，(xy,xy) 能量行被钉在
   z·f = 1/2，而一致性主张的目标是 ∫_{[0,1]²}|∇xy|² = 2/3 —— 缺口 **−1/6 = −h²/6**
   （h=1/n，与 probe.py g3 在 n=4/8 的实测闭式逐位一致）。
   `wex1_p3_flux_energy_incompatible`：对**任意** W 矩阵（线性与否、对称与否都无关），
   通量行 × 能量行 (xy,xy) 不可联立 ⇒ spec consistency-2（能量行强制，一切 admissible
   网格）与 consistency-3（平衡类 P₂ 通量行）在声明域内矛盾，设计程序必须按合同把
   通量行降级 P₂→P₁（probe 实测：能量 P₂ + 残差 P₂ + 通量 P₁ 精确可行 1e-15）。

未在本文件内证否（数值证据，见 verdict-num.json / mutation.log）：
F4 负对照触发——γ 空间 Farkas no-go 的 D₁ 缺口在 W 空间未复现（温和不对称链缺口
2.2e-15=0），按 spec F4 自己的判死条款「测成 0 = 我读错 no-go 边界，scope 须改写」。

红灯纪律：本文件 0 sorry、无自定义 axiom；`lake env lean probe/energy/wex-1/refute.lean`
退出 0；`#print axioms` 仅标准三项。
-/

namespace Wex1.Refute

open intervalIntegral

/-! ## 一、P1 门：spec fluxRule §4 边界字面公式 F̂_σ = −ε_{Kσ}φ_σ 的反例

实例：1D Dirichlet 3 胞链（probe.py g1 同款）。
面 0 = 左边界（ε_{0,0}=+1，n 出 cell 0），面 1 = cell0|cell1，面 2 = cell1|cell2，
面 3 = 右边界（ε_{2,3}=+1）。ε 关联（D 行）：
D = [[1,0,0],[1,−1,0],[0,1,−1],[0,0,1]]；跳跃映射 G = −D 于内部行，边界面
G[f,k]=+1（z_σ = ū_K −ĝ_σ）。W = spec 1D 锚 (1/6)tridiag(1,4,1)。 -/

/-- 跳跃映射 z = G u −ĝ：z_0 = u_0 −ĝ_0；z_1 = u_1 −u_0；z_2 = u_2 −u_1；z_3 = u_2 −ĝ_3。 -/
def wz (u : Fin 3 → ℝ) (g : Fin 4 → ℝ) : Fin 4 → ℝ :=
  ![u 0 - g 0, u 1 - u 0, u 2 - u 1, u 2 - g 3]

/-- 面共轭 φ = W z，W = (1/6)tridiag(1,4,1)（spec 1D 锚；对称正定，支撑 |f−g|≤1）。 -/
noncomputable def wphi (u : Fin 3 → ℝ) (g : Fin 4 → ℝ) : Fin 4 → ℝ :=
  ![(4 * wz u g 0 + wz u g 1) / 6, (wz u g 0 + 4 * wz u g 1 + wz u g 2) / 6,
    (wz u g 1 + 4 * wz u g 2 + wz u g 3) / 6, (wz u g 2 + 4 * wz u g 3) / 6]

/-- 单元残差 r = ∇_u E = G^T φ（链式法则；`wex1_p1_grad_witness` 以能量一阶展开佐证）：
r_0 = φ_0 −φ_1；r_1 = φ_1 −φ_2；r_2 = φ_2 + φ_3。 -/
noncomputable def wresid (u : Fin 3 → ℝ) (g : Fin 4 → ℝ) : Fin 3 → ℝ :=
  ![wphi u g 0 - wphi u g 1, wphi u g 1 - wphi u g 2, wphi u g 2 + wphi u g 3]

/-- spec 字面通量公式（fluxRule §4 统一写法）：F̂_σ = −ε_{Kσ}φ_σ，边界面 ε_{Kσ}=+1
（n_σ 出 K，spec §2 约定）⇒ F̂ = −φ 全部面。 -/
noncomputable def flit (u : Fin 3 → ℝ) (g : Fin 4 → ℝ) : Fin 4 → ℝ :=
  ![-wphi u g 0, -wphi u g 1, -wphi u g 2, -wphi u g 3]

/-- 修正版（probe.py s_fix）：F̂_σ = +ε_{Kσ}φ_σ 于边界面（sgn=[+1,−1,−1,+1]）。 -/
noncomputable def ffix (u : Fin 3 → ℝ) (g : Fin 4 → ℝ) : Fin 4 → ℝ :=
  ![wphi u g 0, -wphi u g 1, -wphi u g 2, wphi u g 3]

/-- (D^T F)_K = Σ_σ ε_{Kσ} F_σ（spec §2：D_h^T F|_K = Σ_{σ∈∂K} ε_{Kσ}F_σ）。 -/
def dtF (F : Fin 4 → ℝ) : Fin 3 → ℝ := ![F 0 + F 1, -F 1 + F 2, -F 2 + F 3]

/-- E(u) = ½ z^T W z（W=1D 锚展开：E=(1/12)(4z₀²+2z₀z₁+4z₁²+2z₁z₂+4z₂²+2z₂z₃+4z₃²)）。 -/
noncomputable def wenergy (u : Fin 3 → ℝ) (g : Fin 4 → ℝ) : ℝ :=
  (1 / 12 : ℝ) * (4 * wz u g 0 ^ 2 + 2 * wz u g 0 * wz u g 1 + 4 * wz u g 1 ^ 2
    + 2 * wz u g 1 * wz u g 2 + 4 * wz u g 2 ^ 2 + 2 * wz u g 2 * wz u g 3
    + 4 * wz u g 3 ^ 2)

/-- 反例数据：u = 0，ĝ = (1,0,0,0)。 -/
def uW : Fin 3 → ℝ := ![0, 0, 0]
def gW : Fin 4 → ℝ := ![1, 0, 0, 0]

/-- 沿 e₀ 的单参数族（u_T = t·e₀）。 -/
def uT (t : ℝ) : Fin 3 → ℝ := ![t, 0, 0]

/-! ### 1a. 逐项恒等式：字面公式的缺口恰为边界 2φ_∂（probe.py g1 符号红值的定理级形态） -/

/-- **缺口恒等式**：r −D^T F̂_字面 = (2φ_0, 0, 2φ_3) —— 边界胞恰差 ±2φ_∂，
内部胞为 0（内部面 F̂=−φ 没错，死点只在边界面符号）。对一切 u、ĝ、（该支撑的）W 形态成立。 -/
theorem wex1_p1_mismatch_identity (u : Fin 3 → ℝ) (g : Fin 4 → ℝ) :
    wresid u g - dtF (flit u g) = ![2 * wphi u g 0, 0, 2 * wphi u g 3] := by
  funext K
  fin_cases K <;> simp [wresid, dtF, flit, wphi, wz, Pi.sub_apply] <;> ring

/-! ### 1b. ℚ 反例（W = spec 自己的 1D 锚） -/

/-- 反例见证的精确取值：r_0 = −1/2，(D^T F̂_字面)_0 = 5/6。 -/
theorem wex1_p1_witness_values :
    wresid uW gW 0 = -1 / 2 ∧ dtF (flit uW gW) 0 = 5 / 6 := by
  norm_num [wresid, dtF, flit, wphi, wz, uW, gW]

/-- 缺口 = −4/3 = 2φ_0 ≠ 0（与 probe.py g1 的 ±2φ_∂ 红值逐位一致）。 -/
theorem wex1_p1_witness_mismatch :
    wresid uW gW 0 - dtF (flit uW gW) 0 = -4 / 3 := by
  norm_num [wresid, dtF, flit, wphi, wz, uW, gW]

/-- **P1 门反例**：spec fluxRule §4 字面公式（统一 F̂_σ = −ε_{Kσ}φ_σ，边界面 ε=+1）
使 r = D^T F̂ **不成立**——1D Dirichlet 3 胞链、W=1D 锚、u=0、ĝ=(1,0,0,0) 上边界胞缺口 −4/3。
（Dirichlet 单侧闭合在 scope「边界」条内，适用域内反例。） -/
theorem wex1_p1_boundary_flux_formula_false :
    ¬ ∀ (u : Fin 3 → ℝ) (g : Fin 4 → ℝ), wresid u g = dtF (flit u g) := by
  intro h
  have h0 := congrFun (h uW gW) 0
  norm_num [wresid, dtF, flit, wphi, wz, uW, gW] at h0

/-- r_0 确实是能量方向导数：E(t·e_0) = 1/3 − t/2 + t²/2，一次项系数 −1/2
（= wresid uW gW 0），不是 5/6 —— 链式法则侧无歧义，死点只在 F̂ 公式符号。 -/
theorem wex1_p1_grad_witness :
    ∀ t : ℝ, wenergy (uT t) gW = 1 / 3 - t / 2 + t ^ 2 / 2 := by
  intro t
  simp [wenergy, wz, uT, gW]
  ring

/-! ### 1c. 绿灯对照（变异测试纪律：修正一符即闭合，红灯可变绿） -/

/-- **绿灯**：修正版 F̂_σ = +ε_{Kσ}φ_σ 于边界面（sgn=[+1,−1,−1,+1]）⇒ r = D^T F̂
恒等式级成立（一切 u、ĝ）。故 P1 分解本身可救，死的是 spec 的字面统一公式。 -/
theorem wex1_p1_corrected_green (u : Fin 3 → ℝ) (g : Fin 4 → ℝ) :
    wresid u g = dtF (ffix u g) := by
  funext K
  fin_cases K <;> simp [wresid, dtF, ffix, wphi, wz] <;> ring

/-! ## 二、P3 门：consistency-3（平衡类 P₂ 逐面通量精确）与能量行不可联立

实例：2D Cartesian 1×1（n=1，h=1，单胞 [0,1]²，4 边界面：左/底/右/顶），
p = xy（∈ P₂）。宽度比恒为 1 ∈ [1/2,2]，属 spec 声明的**局部宽度平衡类**；
Cartesian 控制族在 scope 网格族内。全部数据 ℚ。 -/

/-- 胞平均 ū = ∫_{[0,1]²} xy。 -/
noncomputable def uBar : ℝ := ∫ x in (0:ℝ)..1, ∫ y in (0:ℝ)..1, x * y

/-- ĝ_σ = 面平均 of p=xy（左 x=0 ⇒ 0；底 y=0 ⇒ 0；右 x=1 ⇒ ∫y；顶 y=1 ⇒ ∫x）。 -/
noncomputable def ghat : Fin 4 → ℝ := ![0, 0, ∫ y in (0:ℝ)..1, y, ∫ x in (0:ℝ)..1, x]

/-- z_σ = ū_K −ĝ_σ（Dirichlet 单侧，probe.py grad_moments n=1 同款约定）。 -/
noncomputable def zxy : Fin 4 → ℝ := ![uBar - ghat 0, uBar - ghat 1, uBar - ghat 2, uBar - ghat 3]

/-- 通量行 RHS f_σ = −∫_σ ∇p·n_out ds（λ=1，∇p=(y,x)；spec 通量行
Σ_τ W_{στ}z_τ = −∫_σ λ∇p·n）：左 n=(−1,0) ⇒ +∫y；底 n=(0,−1) ⇒ +∫x；
右 n=(1,0) ⇒ −∫y；顶 n=(0,1) ⇒ −∫x。 -/
noncomputable def fxy : Fin 4 → ℝ :=
  ![∫ y in (0:ℝ)..1, y, ∫ x in (0:ℝ)..1, x,
    -(∫ y in (0:ℝ)..1, y), -(∫ x in (0:ℝ)..1, x)]

/-- 能量行 (xy,xy) 目标：Σ_K ∫_K |∇p|² = ∫_{[0,1]²}(x²+y²)
（连续被积函数，迭代积分 = 二重积分，Fubini）。 -/
noncomputable def energyTarget : ℝ := ∫ x in (0:ℝ)..1, ∫ y in (0:ℝ)..1, y ^ 2 + x ^ 2

/-- Fin 4 上的 ℓ² 配对 Σ_σ a_σ b_σ（= z^T W z 中的收缩，Wz=f 时 = z·f）。 -/
def dot4 (a b : Fin 4 → ℝ) : ℝ := a 0 * b 0 + a 1 * b 1 + a 2 * b 2 + a 3 * b 3

/-! ### 2a. 数据的精确求值（ℚ，全部由积分引理推出） -/

/-- ∫₀¹ t dt = 1/2（左 x=0 面平均 0、右 x=1 面平均 ∫y、顶 y=1 面平均 ∫x 共用）。 -/
theorem integral_id_01 : (∫ t in (0:ℝ)..1, t) = 1 / 2 := by
  rw [show (fun t : ℝ => t) = (fun t => t ^ 1) from
      funext fun t => (pow_one t).symm, integral_pow]
  norm_num

theorem uBar_eq : uBar = 1 / 4 := by
  simp only [uBar]
  have h : ∀ x : ℝ, (∫ y in (0:ℝ)..1, x * y) = x * (1 / 2) := by
    intro x
    rw [integral_const_mul]
    simp
  simp_rw [h]
  rw [integral_mul_const, integral_id_01]
  norm_num

theorem ghat_eval : ghat = ![0, 0, 1 / 2, 1 / 2] := by
  simp only [ghat, integral_id_01]

theorem zxy_eval : zxy = ![1 / 4, 1 / 4, -1 / 4, -1 / 4] := by
  rw [zxy, uBar_eq, ghat_eval]
  norm_num

theorem fxy_eval : fxy = ![1 / 2, 1 / 2, -1 / 2, -1 / 2] := by
  simp only [fxy, integral_id_01]
  norm_num

theorem energyTarget_eq : energyTarget = 2 / 3 := by
  simp only [energyTarget]
  have h1 : ∀ x : ℝ, (∫ y in (0:ℝ)..1, y ^ 2 + x ^ 2) = 1 / 3 + x ^ 2 := by
    intro x
    rw [integral_add]
    · rw [integral_pow, integral_const]
      norm_num
    · exact intervalIntegrable_pow 2
    · exact intervalIntegrable_const
  simp_rw [h1]
  rw [integral_add]
  · rw [integral_const, integral_pow]
    norm_num
  · exact intervalIntegrable_const
  · exact intervalIntegrable_pow 2

/-! ### 2b. 死点：通量行把 (xy,xy) 能量行钉死在 1/2，目标是 2/3 -/

/-- **钉死恒等式**：z·f = 1/2（probe.py g3 的 pinned 值；n=1）。 -/
theorem wex1_p3_pinned_value : dot4 zxy fxy = 1 / 2 := by
  rw [zxy_eval, fxy_eval]
  norm_num [dot4]

/-- **缺口闭式**：z·f −∫|∇xy|² = −1/6 = −h²/6（h=1/n=1；probe g3 在 n=4/8 实测
−0.010416667 / −0.002604167 = −1/96 / −1/384 = −h²/6 逐位同款）。 -/
theorem wex1_p3_pinned_gap : dot4 zxy fxy - energyTarget = -1 / 6 := by
  rw [wex1_p3_pinned_value, energyTarget_eq]
  norm_num

/-- **P3 门反例**：spec consistency-2（能量行 (xy,xy) = ∫|∇p|²，一切 admissible 网格）
与 consistency-3（平衡类逐面 P₂ 通量行 Wz = f）不可联立——对**任意** W 矩阵：
通量行 W.mulVec zxy = fxy 一旦成立，能量行 z^T W z 被钉在 z·f = 1/2 ≠ 2/3。
Cartesian 1×1 在声明适用域内（宽度平衡类 + Cartesian 控制族）。
（对称性都不需要：z^T(Wz) = z·f 直接由 Wz=f 给出。） -/
theorem wex1_p3_flux_energy_incompatible :
    ¬ ∃ (W : Matrix (Fin 4) (Fin 4) ℝ),
      W.mulVec zxy = fxy ∧ dot4 zxy (W.mulVec zxy) = energyTarget := by
  rintro ⟨W, hW, hE⟩
  rw [hW] at hE
  rw [wex1_p3_pinned_value, energyTarget_eq] at hE
  norm_num at hE

end Wex1.Refute

-- 红灯断言：应仅列标准三项公理（propext, Classical.choice, Quot.sound），无 sorryAx
#print axioms Wex1.Refute.wex1_p1_mismatch_identity
#print axioms Wex1.Refute.wex1_p1_boundary_flux_formula_false
#print axioms Wex1.Refute.wex1_p1_corrected_green
#print axioms Wex1.Refute.wex1_p3_pinned_gap
#print axioms Wex1.Refute.wex1_p3_flux_energy_incompatible
