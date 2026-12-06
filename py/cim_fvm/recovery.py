"""最小二乘矩恢复（规格 §1.3.2）：一圈邻域单元平均 → (m_K, H_K)。

关键点：
- 比较对象是 q 的**单元平均**（非点值），二次场精确（引理 R2 同型）；
- unisolvency：设计矩阵秩 6，σ_min 阈值；不足则自适应扩圈（1-ring → 2-ring），
  仍不满秩报红（RedLight），不静默伪逆；
- 恢复对 {u_L} 线性：显式 pinv 矩阵 W_K，供装配直接使用。
"""
import numpy as np
from .quadrature import basis_avg


class RankError(Exception):
    pass


def vertex_ring(mesh, k, vmap=None):
    """1-ring：与 K 共顶点的所有胞（含 K）。"""
    if vmap is None:
        vmap = {}
        for kk, cell in enumerate(mesh.verts):
            for v in cell:
                vmap.setdefault(int(v), []).append(kk)
    s = set()
    for v in mesh.verts[k]:
        s.update(vmap.get(int(v), []))
    return sorted(s)


def patch_cells(mesh, k, rings=1, vmap=None):
    p = {k}
    for _ in range(rings):
        q = set()
        for kk in p:
            q.update(vertex_ring(mesh, kk, vmap))
        p |= q
    return sorted(p)


class Recovery:
    """预计算每个胞的恢复算子：d_K = (u_K, m_K, hxx, hxy, hyy) 对 {u_j} 的线性映射。

    d_K = S @ c，c 为 P2 基系数 [c0..c5]：
      u_K = c0, m = (c1, c2), hxx = 2c3, hxy = c4, hyy = 2c5。
    W_K = pinv(A_K) (6 × #patch)，A_K[i, j] = φ_j 在 patch[i] 的单元平均。
    """

    def __init__(self, mesh, tol=1e-10):
        self.mesh = mesh
        self.tol = tol
        self.nc = mesh.nc
        self.W = []        # 每胞 (6, #patch)
        self.patch = []    # 每胞 patch 胞号列表
        self.smin = np.zeros(self.nc)
        self.expanded = np.zeros(self.nc, dtype=int)
        self.vmap = {}
        for kk, cell in enumerate(mesh.verts):
            for v in cell:
                self.vmap.setdefault(int(v), []).append(kk)
        for k in range(self.nc):
            self._build(k)

    def _build(self, k):
        mesh = self.mesh
        xK = mesh.centroids[k]
        hK = mesh.h_cell(k)
        for rings in (1, 2, 3):
            pat = patch_cells(mesh, k, rings, self.vmap)
            A = np.zeros((len(pat), 6))
            for i, L in enumerate(pat):
                for j in range(6):
                    A[i, j] = basis_avg(mesh, L, xK, j, hK)
            s = np.linalg.svd(A, compute_uv=False)
            if len(s) >= 6 and s[-1] > self.tol * s[0]:
                self.W.append(np.linalg.pinv(A))
                self.patch.append(pat)
                self.smin[k] = s[-1] / s[0]
                self.expanded[k] = rings - 1
                return
        raise RankError(f"cell {k}: design matrix rank-deficient even at 3 rings")

    def dof_map(self, k):
        """返回 (idx, B)：d_K[idx[i]] = u 的线性组合，B 形状 (6, #patch)。

        行序：u, mx, my, hxx, hxy, hyy。
        """
        W = self.W[k]                      # (6, #patch) c = W u_patch
        pat = self.patch[k]
        hK = self.mesh.h_cell(k)
        B = np.zeros((5, len(pat)))        # (m, hxx, hxy, hyy) 由尺度化 c1..c5 组合
        # m = (c1/hK, c2/hK)；hxx = 2c3/hK²，hxy = c4/hK²，hyy = 2c5/hK²
        B[0] = W[1] / hK
        B[1] = W[2] / hK
        B[2] = 2 * W[3] / hK**2
        B[3] = W[4] / hK**2
        B[4] = 2 * W[5] / hK**2
        return pat, B

    def recover(self, u):
        """从全局 u 恢复每胞 (u_K, m, H)。u_K 直接取 u[K]。"""
        d = np.zeros((self.nc, 6))
        for k in range(self.nc):
            pat, B = self.dof_map(k)
            d[k, 0] = u[k]
            d[k, 1:] = B @ u[pat]
        return d
