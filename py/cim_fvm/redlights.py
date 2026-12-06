"""红灯断言 A1–A4（规格 §4）。跑前必须见红/见绿；失败即 RedLight。

A1 二次场 reproduction（最大误差 < 1e-9）
A2 逐面反对称 < 1e-12 * 尺度
A3l 局部方程残差 max|Au-b| < 1e-10*尺度；A3g 全局质量残差 |Σ(Au-b)| < 1e-10*尺度（L0.2 分列验收）
A4 unisolvency：σ_min(相对) > 1e-10，扩圈率有记录
"""
import numpy as np
from .mesh import structured_quad, structured_tri
from .scheme import Scheme
from .quadrature import cell_average


class RedLight(Exception):
    pass


def check(cond, msg):
    if not cond:
        raise RedLight(msg)
    print(f"  GREEN  {msg}")


def quad_field(x):
    """非调和二次场：u = x² + 2xy + 3y²（Δu = 8 ≠ 0，能测出平均保持修正）。"""
    return x[0]**2 + 2 * x[0] * x[1] + 3 * x[1]**2


def quad_grad(x):
    return np.array([2 * x[0] + 2 * x[1], 2 * x[0] + 6 * x[1]])


def quad_f(Lam):
    """f = -div(Lam ∇u)，u 二次 ⇒ f 常数（Λ 常）。H = [[2,2],[2,6]]。"""
    def f(x):
        H = np.array([[2.0, 2.0], [2.0, 6.0]])
        return -float(np.trace(Lam @ H))
    return f


def run_redlights(Lam=None, n=8, eta0=10.0, verbose=True):
    Lam = np.eye(2) if Lam is None else np.asarray(Lam, float)
    print(f"== 红灯 A1-A4  n={n}  Λ={Lam.tolist()}  η0={eta0} ==")
    mesh = structured_quad(n)
    sch = Scheme(mesh, Lam, eta0=eta0)
    f = quad_f(Lam)
    ub = quad_field

    u = sch.solve(f, ub)

    # A1 二次场 reproduction
    err = max(abs(u[k] - cell_average(mesh, k, quad_field)) for k in range(mesh.nc))
    check(err < 1e-9, f"A1 二次场 reproduction  max|u_K - ubar_K| = {err:.3e} < 1e-9")

    # A2 逐面反对称
    scale = max(1.0, float(np.abs(u).max()))
    worst = 0.0
    for (fi, K, L, FK, FL) in sch.face_fluxes(u, ub=ub):
        if FL is not None:
            worst = max(worst, abs(FK + FL))
    check(worst < 1e-12 * scale, f"A2 面反对称  max|F_K + F_L| = {worst:.3e} < {1e-12 * scale:.3e}")

    # A3 局部方程残差（L0.2 更名：这不是全局质量守恒，全局质量见 A3g）
    resid = np.abs(sch.A @ u - sch.rhs(f, ub)).max()
    check(resid < 1e-10 * scale, f"A3 局部方程残差  max|Au - b| = {resid:.3e} < {1e-10 * scale:.3e}")
    # A3g 全局质量残差（残差求和，望远镜和/边界失配量）
    r = sch.A @ u - sch.rhs(f, ub)
    gmass = abs(r.sum())
    check(gmass < 1e-10 * scale, f"A3g 全局质量残差  |Σ(Au - b)| = {gmass:.3e} < {1e-10 * scale:.3e}")

    # A4 unisolvency
    smin = sch.rec.smin.min()
    nexp = int((sch.rec.expanded > 0).sum())
    check(smin > 1e-10, f"A4 unisolvency  min σ_rel = {smin:.3e} > 1e-10；扩圈胞数 = {nexp}/{mesh.nc}")
    return True


def run_ablation_redlight(n=4):
    """红灯 A6（L0.1 修订版，2026-12-06 审计整改二轮）：P1 与 P2 的**梯度**诊断必须不同。

    变异目标 = **消融空转**（degree 被忽略、P1 实际按 P2 跑）→ P1≡P2、比值=1 → **报红**
    （已变异验证）；修复后 P1 缺 Hessian、梯度误差 O(h) 非零 → 比值 ≫ 100 → 报绿。

    ⚠️ 诚实边界：**截断 bug 不是本断言的抓手**——bug 下 P1 解本身已差、梯度误差
    仍 ≫ P2，比值照样巨大（实测 6.8e12，变异存活）；诊断路径 bug 由 A6b 抓
    （`pipeline == H=0 截断参考`，变异验证报红）。旧版 L2 比对是空断言，已作废。
    证据署名不得互混（FAILURES「A6 断言无区分度」条）。"""
    from .run_experiments import run_one
    print(f"== 红灯 A6  P1/P2 消融相异性（梯度诊断，抓消融空转）  n={n} ==")
    r1 = run_one("quad", n, "u3", "I", 10.0, degree="P1")
    r2 = run_one("quad", n, "u3", "I", 10.0, degree="P2")
    h1, h2 = r1["H1_broken"], r2["H1_broken"]
    ratio = h1 / max(h2, 1e-16)
    print(f"  P1 grad err = {h1:.6e}   P2 grad err = {h2:.6e}   ratio = {ratio:.1f}")
    check(ratio > 100.0,
          f"A6 P1/P2 梯度诊断相异  P1/P2 = {ratio:.1f} > 100（消融空转变异下比值=1 → 报红）")
    return True


def run_truncation_redlight(n=4):
    """红灯 A6b（L0.1 真 bug 抓手）：P1 的重构诊断必须与「H=0 截断」一致。

    bug 形态：诊断走完整 `sch.rec.recover(u)`（H 由最小二乘非零），P1 的 L2_recon
    既不是 P1（H=0）也不是 P2（精确 H），口径混乱。断言：流水线报的 P1 L2_recon
    == 用同一 u、H 强制清零后的参考值。旧代码必须报红。"""
    from .mesh import structured_quad
    from .diagnostics import l2_error_reconstruction
    from .run_experiments import run_one
    print(f"== 红灯 A6b  P1 诊断截断一致性  n={n} ==")
    mesh = structured_quad(n)
    Lam = np.eye(2)
    sch = Scheme(mesh, Lam, eta0=10.0, degree="P1")
    u = sch.solve(quad_f(Lam), quad_field)
    rec_full = sch.rec.recover(u)
    rec_trunc = rec_full.copy()
    rec_trunc[:, 3:] = 0.0
    e_ref = l2_error_reconstruction(mesh, rec_trunc, quad_field)
    e_pipe = run_one("quad", n, "u3", "I", 10.0, degree="P1")["L2_recon"]
    print(f"  pipeline P1 L2_recon = {e_pipe:.6e}   H=0 参考 = {e_ref:.6e}")
    check(abs(e_pipe - e_ref) <= 1e-12 * max(1.0, e_ref),
          f"A6b P1 诊断 == H=0 截断参考  |diff| = {abs(e_pipe - e_ref):.3e}")
    return True


if __name__ == "__main__":
    run_redlights()
    run_ablation_redlight()
    run_truncation_redlight()
    print("ALL REDLIGHTS GREEN (A1-A4, A3g, A6, A6b)")
