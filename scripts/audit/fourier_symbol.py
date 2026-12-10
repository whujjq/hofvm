"""P2 内部矩格式 Fourier 符号的数值验证（审计脚本，只读，不改生产代码）。

独立核对合作者推导的符号
    λ(θx,θy) = (2/9)·[ 9s − 12p + μ(3s² + 6p − 2ps) ],
    s = qx + qy,  p = qx·qy,  qx = 1 − cos θx,  qy = 1 − cos θy,
其中 μ = η0（h_K = √|K|）。

方法：在 uniform Cartesian 网格（structured_quad，n×n）上构建 Scheme(degree="P2")
的**消去算子** A_h；取一个足够内部单元的整行作为平移不变 3×3-恢复得到的 5×5
stencil，对 Fourier 模式 u_ij = e^{i(iθx+jθy)} 做 stencil Fourier 求和得到符号，
再与公式逐点比较。内部单元远离边界 ⇒ 行 = 周期网格的平移不变算子。
"""
import os
import sys

import numpy as np

sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", ".."))
from py.cim_fvm.mesh import structured_quad
from py.cim_fvm.scheme import Scheme


def symbol_from_code(n, mu):
    """返回 code 侧符号函数 λ_code(θx, θy)（n×n uniform 网格，Lam=I，eta0=mu）。"""
    mesh = structured_quad(n)
    scheme = Scheme(mesh, np.eye(2), eta0=float(mu), degree="P2")
    A = scheme.A
    i = n // 2
    j = n // 2
    k = i * n + j
    row = np.asarray(A[k].toarray()).ravel()
    nz = np.nonzero(row)[0]
    stencil = {}
    for c in nz:
        ii = c // n
        jj = c % n
        stencil[(ii - i, jj - j)] = row[c]

    def lam(thx, thy):
        return sum(v * np.exp(1j * (ox * thx + oy * thy))
                   for (ox, oy), v in stencil.items())

    return lam


def formula(thx, thy, mu):
    """合作者声称的符号公式（实数，h 无关）。"""
    qx = 1.0 - np.cos(thx)
    qy = 1.0 - np.cos(thy)
    s = qx + qy
    p = qx * qy
    return (2.0 / 9.0) * (9.0 * s - 12.0 * p + mu * (3.0 * s * s + 6.0 * p - 2.0 * p * s))


def main():
    np.set_printoptions(precision=15, suppress=True)
    n = 24  # 内部单元远离边界；stencil 支撑 ±2，n=24 绰绰有余

    # 抽查点（含使 p>0、s 各异的点，避开常数模式）
    sample = [
        (0.3, 0.7), (1.0, 2.0), (1.5, 0.5), (2.5, 1.25),
        (np.pi / 2, np.pi / 2), (np.pi, np.pi), (2.0, 2.0),
    ]

    print("=" * 78)
    print("P2 内部矩格式 Fourier 符号审计  (n=%d, Lam=I, h=1/%d)" % (n, n))
    print("=" * 78)

    # 细网格扫 max 差异（实数域）
    grid = np.linspace(0.0, 2.0 * np.pi, 49)
    for mu in (1.0, 4.0):
        lam = symbol_from_code(n, mu)
        max_diff = 0.0
        max_pt = None
        for thx in grid:
            for thy in grid:
                c = lam(thx, thy)
                f = formula(thx, thy, mu)
                if abs(c.imag) > 1e-12:
                    raise AssertionError("symbol not real: %r" % (c,))
                d = abs(c.real - f)
                if d > max_diff:
                    max_diff = d
                    max_pt = (thx, thy, c.real, f)
        print("\nμ = %.1f" % mu)
        print("  网格 49×49 最大 |λ_code − λ_formula| = %.3e" % max_diff)
        print("  最差点 (θx,θy) = (%.6f, %.6f)  code=%.15f  formula=%.15f"
              % (max_pt[0], max_pt[1], max_pt[2], max_pt[3]))

        # 抽查表
        print("  %-10s %-18s %-18s %-12s %-12s" %
              ("θx,θy", "λ_code", "λ_formula", "|diff|", "λ−(14/9)s"))
        for (thx, thy) in sample:
            c = lam(thx, thy).real
            f = formula(thx, thy, mu)
            s = (1 - np.cos(thx)) + (1 - np.cos(thy))
            print("  (%.2f,%.2f) %-18.12f %-18.12f %-12.3e %-12.3e"
                  % (thx, thy, c, f, abs(c - f), c - (14.0 / 9.0) * s))

        # λ > 0 抽查（非常数模式）
        bad = []
        for thx in grid:
            for thy in grid:
                s = (1 - np.cos(thx)) + (1 - np.cos(thy))
                if s < 1e-12:  # 常数模式（含 θ≡0 mod 2π 的别名）
                    continue
                if lam(thx, thy).real <= 0.0:
                    bad.append((thx, thy, lam(thx, thy).real))
        print("  非常数模式 λ > 0 抽查：%s（%d 个违例）"
              % ("通过" if not bad else "失败", len(bad)))
        if bad:
            print("    违例样例:", bad[:5])

    print("\n完成。")


if __name__ == "__main__":
    main()
