"""多边形网格族 + 几何量（规格 §0/§1.4）。

约定：胞腔顶点逆时针；面法向 n = (e_y, -e_x)/|e| 对 CCW 胞为外法向；
内面由两个胞共享，法向反向自动成立（对应 Lean `integratedNormal` 反向性）。
"""
import numpy as np


class Mesh:
    def __init__(self, points, cells):
        self.points = np.asarray(points, dtype=float)          # (Np, 2)
        self.cells = [np.asarray(c, dtype=int) for c in cells]  # CCW 顶点环
        self.nc = len(self.cells)
        self._build_geometry()

    def _build_geometry(self):
        P = self.points
        self.centroids = np.zeros((self.nc, 2))
        self.areas = np.zeros(self.nc)
        self.verts = self.cells
        for k, v in enumerate(self.cells):
            x = P[v]
            cr = x[:, 0] * np.roll(x[:, 1], -1) - x[:, 1] * np.roll(x[:, 0], -1)
            a = 0.5 * cr.sum()
            self.areas[k] = a
            if not np.isfinite(a) or a <= 0.0:
                raise ValueError(f"degenerate cell {k}: area={a} (inverted/near-zero polygon)")
            self.centroids[k] = ((x + np.roll(x, -1, axis=0)).T * cr).sum(axis=1) / (6 * a)
        # 面：边字典 {(min,max): [(cell, v0, v1), ...]}
        edges = {}
        for k, v in enumerate(self.cells):
            m = len(v)
            for i in range(m):
                v0, v1 = int(v[i]), int(v[(i + 1) % m])
                key = (min(v0, v1), max(v0, v1))
                edges.setdefault(key, []).append((k, v0, v1))
        self.faces = []          # (cA, cB or -1, v0, v1, mid, length, nA)
        self.cell_faces = [[] for _ in range(self.nc)]
        for key, occ in edges.items():
            if len(occ) == 1:
                (k, v0, v1), = occ
                cB = -1
            elif len(occ) == 2:
                (k, v0, v1), (kB, w0, w1) = occ
                cB = kB
            else:
                raise ValueError(f"non-manifold edge {key}")
            e = P[v1] - P[v0]
            ln = float(np.hypot(*e))
            mid = 0.5 * (P[v0] + P[v1])
            nA = np.array([e[1], -e[0]]) / ln
            fi = len(self.faces)
            self.faces.append((k, cB, v0, v1, mid, ln, nA))
            self.cell_faces[k].append(fi)
            if cB >= 0:
                self.cell_faces[cB].append(fi)

    def face(self, fi):
        return self.faces[fi]

    def outward_normal(self, fi, k):
        """面 fi 对胞 k 的外法向（对共享面自动取反）。"""
        cA, cB, _, _, _, _, nA = self.faces[fi]
        return nA if k == cA else -nA

    def xi(self, k, x):
        return x - self.centroids[k]

    def h_cell(self, k):
        return float(np.sqrt(self.areas[k]))


def structured_quad(n, stretch=1.0, graded=False):
    """n×n 四边形；stretch 拉伸 x 向；graded=True 时 x 向几何分级。"""
    if graded:
        r = 0.75
        xs = np.array([ (1 - r**i) / (1 - r**n) for i in range(n + 1)])
    else:
        xs = np.linspace(0.0, 1.0, n + 1)
    ys = np.linspace(0.0, 1.0, n + 1)
    xs = 0.5 + (xs - 0.5) * stretch
    xs[0], xs[-1] = 0.0, 1.0
    idx = lambda i, j: i * (n + 1) + j
    pts = [(xs[i], ys[j]) for i in range(n + 1) for j in range(n + 1)]
    cells = []
    for i in range(n):
        for j in range(n):
            cells.append([idx(i, j), idx(i + 1, j), idx(i + 1, j + 1), idx(i, j + 1)])
    return Mesh(pts, cells)


def structured_tri(n, perturb=0.0, seed=0):
    """n×n 方格每格两三角（对角线交替），perturb 扰动内部顶点。"""
    pts = []
    for i in range(n + 1):
        for j in range(n + 1):
            pts.append([i / n, j / n])
    pts = np.array(pts)
    if perturb > 0.0:
        rng = np.random.default_rng(seed)
        for i in range(1, n):
            for j in range(1, n):
                k = i * (n + 1) + j
                pts[k] += perturb / n * (rng.random(2) - 0.5) * 2
    idx = lambda i, j: i * (n + 1) + j
    cells = []
    for i in range(n):
        for j in range(n):
            a, b, c, d = idx(i, j), idx(i + 1, j), idx(i + 1, j + 1), idx(i, j + 1)
            if (i + j) % 2 == 0:
                cells.append([a, b, c]); cells.append([a, c, d])
            else:
                cells.append([a, b, d]); cells.append([b, c, d])
    return Mesh(pts, cells)


def kershaw_tri(n):
    """Kershaw 型各向异性三角网格：x 向密集、y 向稀疏的分级拉伸。"""
    xs = 0.5 * (1 - np.cos(np.pi * np.arange(n + 1) / n))   # 两端密
    ys = np.linspace(0, 1, n + 1)
    pts = [(xs[i], ys[j]) for i in range(n + 1) for j in range(n + 1)]
    idx = lambda i, j: i * (n + 1) + j
    cells = []
    for i in range(n):
        for j in range(n):
            a, b, c, d = idx(i, j), idx(i + 1, j), idx(i + 1, j + 1), idx(i, j + 1)
            cells.append([a, b, c]); cells.append([a, c, d])
    return Mesh(pts, cells)
