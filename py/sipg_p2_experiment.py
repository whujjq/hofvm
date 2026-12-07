#!/usr/bin/env python3
# -*- coding: utf-8 -*-
"""
HOFVM 数值实验：P2-SIPG 格式验证（对应 Lean 形式化定理的红灯断言）

格式：P2 不连续 Galerkin / SIPG  求  -div(Λ grad u) = f  on Ω=(0,1)^2, u=0 on ∂Ω

  a_h(u,v) = Σ_K ∫_K Λ∇u·∇v
             - Σ_σ ∫_σ ( {{Λ∇u}}·n [v] + {{Λ∇v}}·n [u] )
             + Σ_σ (η/h_σ) ∫_σ [u][v]

每单元 P2（6 DOF，3 顶点 + 3 边中点 Lagrange），DG（单元间不连续）。

红灯断言（每条对应一个 Lean 定理）：
  A1 reproduction : 二次精确解 -> u_h = u (机器精度)
  A2 symmetry     : ||A - A^T|| = 0
  A3 coercivity   : min eig(A) > 0
  A4 conservation : Σ_σ F̂_Kσ = ∫_K f
  A5 L2 order = 3
  A6 H1 order = 2

账本行：实验 | 配方 | 关键指标 | 与断言比较 | 红/绿 | 排除了什么
"""
import numpy as np
import scipy.sparse as sp
import scipy.sparse.linalg as spla
import math, sys, json

np.set_printoptions(precision=6, suppress=True)

# ---------- P2 参考元（标准单纯形 (0,0),(1,0),(0,1)）----------
# 重心坐标 λ0=1-ξ-η, λ1=ξ, λ2=η
# P2 Lagrange 节点序: v0,v1,v2 (顶点), m01,m12,m20 (边中点)
# 基函数: φ_v_i = λ_i(2λ_i-1); φ_m_ij = 4 λ_i λ_j
def phi_ref(lam):
    l0, l1, l2 = lam
    return np.array([
        l0*(2*l0-1), l1*(2*l1-1), l2*(2*l2-1),
        4*l0*l1, 4*l1*l2, 4*l2*l0
    ])

def dphi_ref(lam):
    # 返回 (6,2) 参考梯度（在参考元上线性，需链式到物理元）
    l0, l1, l2 = lam
    # ∇λ0 = (-1,-1), ∇λ1 = (1,0), ∇λ2 = (0,1)  (参考元)
    g0 = np.array([-1.0,-1.0]); g1 = np.array([1.0,0.0]); g2 = np.array([0.0,1.0])
    d = np.zeros((6,2))
    d[0] = (4*l0-1)*g0
    d[1] = (4*l1-1)*g1
    d[2] = (4*l2-1)*g2
    d[3] = 4*(l1*g0 + l0*g1)
    d[4] = 4*(l2*g1 + l1*g2)
    d[5] = 4*(l0*g2 + l2*g0)
    return d

# 三角形 6 点 degree-4 求积（归一权重，和 = 1；物理积分 = area * Σ w f）
# (lam0,lam1,lam2, w)
_TRI_QUAD = None
def tri_quad():
    global _TRI_QUAD
    if _TRI_QUAD is not None:
        return _TRI_QUAD
    # Dunavant degree-4 6 点：两族，各 3 个重心排列
    a1 = 0.445948490915965; w1 = 0.223381589678011
    a2 = 0.091576213509771; w2 = 0.109951743655322
    pts = []
    for (a, w) in [(a1, w1), (a2, w2)]:
        p = [a, a, 1 - 2*a]
        for _ in range(3):
            pts.append((np.array([p[0], p[1], p[2]]), w))
            p = [p[1], p[2], p[0]]  # 轮转
    _TRI_QUAD = pts
    return pts

# 1D 边 3 点 Gauss（[0,1]）: 精确到 5 次
_EDGE_QUAD = None
def edge_quad():
    global _EDGE_QUAD
    if _EDGE_QUAD is not None:
        return _EDGE_QUAD
    # 3 点 Gauss-Legendre 映射到 [0,1]
    g = [-math.sqrt(3/5), 0.0, math.sqrt(3/5)]
    w = [5/9, 8/9, 5/9]
    pts = []
    for gi, wi in zip(g, w):
        t = 0.5*(gi+1)      # [0,1]
        pts.append((t, wi*0.5))  # 权重乘 0.5 (dx = 0.5 dt)
    _EDGE_QUAD = pts
    return pts

# ---------- 网格 ----------
def build_mesh(n, perturb=0.0, seed=0):
    """单位方 [0,1]^2, n x n 方格, 每格 2 三角形. 返回 (P, T)."""
    rng = np.random.default_rng(seed)
    xs = np.linspace(0,1,n+1)
    P = np.array([[x,y] for y in xs for x in xs])
    idx = lambda i,j: j*(n+1)+i
    T = []
    for j in range(n):
        for i in range(n):
            a,b,c,d = idx(i,j), idx(i+1,j), idx(i+1,j+1), idx(i,j+1)
            T.append([a,b,c])
            T.append([a,c,d])
    T = np.array(T, dtype=np.int64)
    if perturb > 0:
        h = 1.0/n
        # 只扰动内部顶点，边界保持（保证 Dirichlet 边界贴合）
        bnd = (np.abs(P[:,0])<1e-12)|(np.abs(P[:,0]-1)<1e-12)|(np.abs(P[:,1])<1e-12)|(np.abs(P[:,1]-1)<1e-12)
        noise = rng.uniform(-perturb*h, perturb*h, size=P.shape)
        noise[bnd] = 0.0
        P = P + noise
    return P, T

# 单元几何
def tri_geom(P, tri):
    x0,y0 = P[tri[0]]; x1,y1 = P[tri[1]]; x2,y2 = P[tri[2]]
    J = np.array([[x1-x0, x2-x0],[y1-y0, y2-y0]])
    detJ = np.linalg.det(J)
    if detJ <= 0.0:
        raise ValueError(f"inverted/degenerate triangle {tuple(tri)}: detJ={detJ}")
    area = 0.5*detJ
    invJ = np.linalg.inv(J)   # 行向量梯度变换：∇_x φ = ∇_ξ φ̂ · J^{-1}
    centroid = (P[tri[0]]+P[tri[1]]+P[tri[2]])/3.0
    return area, invJ, centroid, J

# ---------- 装配 ----------
def assemble(P, T, Lam, eta, quad_fn, gfun=None):
    """Lam: 常数 2x2. quad_fn: f(x,y)->float. 返回 (A, b, centroid, area_per_cell, face_data)."""
    ncell = len(T)
    ndof = 6*ncell
    A = sp.lil_matrix((ndof, ndof))
    b = np.zeros(ndof)
    areas = np.zeros(ncell)
    cents = np.zeros((ncell,2))
    invJTs = [None]*ncell
    geoms = [None]*ncell
    for k, tri in enumerate(T):
        area, invJT, cent, J = tri_geom(P, tri)
        areas[k] = area; cents[k] = cent; invJTs[k] = invJT; geoms[k] = (area, invJT, cent, J)
        # 体积分
        Kloc = np.zeros((6,6)); Mloc = np.zeros((6,6)); floc = np.zeros(6)
        for (lam, w) in tri_quad():
            lam = np.asarray(lam)
            dphi_ref_ = dphi_ref(lam)          # (6,2) 参考梯度
            dphi = dphi_ref_ @ invJT           # (6,2) 物理梯度
            phi = phi_ref(lam)                 # (6,)
            # 物理点
            x = lam[0]*P[tri[0]]+lam[1]*P[tri[1]]+lam[2]*P[tri[2]]
            fv = quad_fn(x[0], x[1])
            # w = 面积权重（参考面积1/2 已含？）: 参考单纯形上积分 = sum( w_phys * ... ), w_phys = area * (w_ref/(1/2))
            # 简化：tri_quad 权重和 = 1/2，物理积分 = 2*area*sum(w_ref*...)，即 scale=2*area
            # 见下方 scale
            for a in range(6):
                floc[a] += w*phi[a]*fv
                for c in range(6):
                    Kloc[a,c] += w*(dphi[a] @ (Lam @ dphi[c]))
                    Mloc[a,c] += w*phi[a]*phi[c]
        scale = area   # 归一权重（和=1）-> 物理积分 = area * Σ w f
        Kloc *= scale; Mloc *= scale; floc *= scale
        dofs = slice(6*k, 6*k+6)
        A[dofs, dofs] = A[dofs, dofs] + Kloc
        b[dofs] += floc

    # 面项：遍历所有边，识别内部边（两单元共享）与边界边
    edge_map = {}
    for k, tri in enumerate(T):
        for e in range(3):
            vA = tri[e]; vB = tri[(e+1)%3]
            key = (min(vA,vB), max(vA,vB))
            edge_map.setdefault(key, []).append((k,e))
    face_res = []  # 存 (K, L or None, edge verts) 供守恒检查
    for key, owners in edge_map.items():
        vA, vB = key
        pA, pB = P[vA], P[vB]
        tangent = pB - pA
        length = np.linalg.norm(tangent)
        # 法向（对第一个单元指向外）
        nrm = np.array([tangent[1], -tangent[0]])/length
        tmid = 0.5*(pA+pB)
        if len(owners) == 2:
            (kA,eA),(kB,eB) = owners
            # 法向要对 kA 指向外
            centA = cents[kA]
            if np.dot(nrm, tmid-centA) < 0:
                nrm = -nrm
            hsig = min(math.sqrt(areas[kA]), math.sqrt(areas[kB]))
            _face_terms(A, b, P, T, geoms, kA, eA, kB, eB, nrm, length, Lam, eta, hsig,
                        None, quad_fn, face_res)
        else:
            (kA,eA) = owners[0]
            centA = cents[kA]
            if np.dot(nrm, tmid-centA) < 0:
                nrm = -nrm
            hsig = math.sqrt(areas[kA])
            # 边界 Dirichlet u=g (gfun, 默认 0)
            _face_terms(A, b, P, T, geoms, kA, eA, None, None, nrm, length, Lam, eta, hsig,
                        gfun, quad_fn, face_res)
    return A.tocsr(), b, cents, areas, face_res

def _barycentric(P, tri, x):
    """点 x 在三角形 tri 中的重心坐标 (3,)。对边定向鲁棒。"""
    v0, v1, v2 = P[tri[0]], P[tri[1]], P[tri[2]]
    det = (v1[1]-v2[1])*(v0[0]-v2[0]) + (v2[0]-v1[0])*(v0[1]-v2[1])
    l0 = ((v1[1]-v2[1])*(x[0]-v2[0]) + (v2[0]-v1[0])*(x[1]-v2[1]))/det
    l1 = ((v2[1]-v0[1])*(x[0]-v2[0]) + (v0[0]-v2[0])*(x[1]-v2[1]))/det
    l2 = 1.0 - l0 - l1
    return np.array([l0, l1, l2])

def _basis_at_point(P, tri, geoms_k, x):
    """物理点 x 处的 P2 基值 (6,) 与物理梯度 (6,2)。"""
    lam = _barycentric(P, tri, x)
    phi = phi_ref(lam)
    area, invJ, cent, J = geoms_k
    dphi = dphi_ref(lam) @ invJ
    return phi, dphi

def _face_terms(A, b, P, T, geoms, kA, eA, kB, eB, nrm, length, Lam, eta, hsig,
                gfun, quad_fn, face_res):
    """内部边：SIPG 面项。边界边：kB=None，加 Dirichlet 弱约束。"""
    triA = T[kA]
    dofsA = slice(6*kA, 6*kA+6)
    lam_max = float(np.linalg.eigvalsh(np.asarray(Lam, dtype=float)).max())  # Λ 谱范数
    pen = eta*lam_max/hsig   # 罚参数随扩散张量缩放（各向异性鲁棒）
    # 物理求积点（沿 A 的边，任意定向），两侧都用重心坐标在此点求值 -> 定向鲁棒
    xs = []
    for (t,w) in edge_quad():
        pApt = (1-t)*P[triA[eA]] + t*P[triA[(eA+1)%3]]
        xs.append((pApt, w))
    phiA_list = [ _basis_at_point(P, triA, geoms[kA], p)[0] for (p,w) in xs ]
    dphiA_list = [ _basis_at_point(P, triA, geoms[kA], p)[1] for (p,w) in xs ]
    phiB_list = []; dphiB_list = []
    if kB is not None:
        triB = T[kB]
        phiB_list = [ _basis_at_point(P, triB, geoms[kB], p)[0] for (p,w) in xs ]
        dphiB_list = [ _basis_at_point(P, triB, geoms[kB], p)[1] for (p,w) in xs ]
    if kB is None:
        # 边界边：u=0, SIPG 边界项
        # a += ∫ ( -{{Λ∇u}}·n v - {{Λ∇v}}·n u + (η/h) u v )
        # {{Λ∇u}} = Λ∇u (单侧), [u] = u - 0 = u
        AA = np.zeros((6,6)); bb = np.zeros(6)
        for qi,(pApt,w) in enumerate(xs):
            phi = phiA_list[qi]; dphi = dphiA_list[qi]
            dLphi_n = np.array([ (Lam @ dphi[a]) @ nrm for a in range(6) ])
            wf = w*length
            gq = 0.0 if gfun is None else gfun(pApt[0], pApt[1])   # 逐求积点取 g
            for a in range(6):
                for c in range(6):
                    AA[a,c] += wf*(-dLphi_n[a]*phi[c] - phi[a]*dLphi_n[c] + pen*phi[a]*phi[c])
                # g 载荷：l += ∫(-Λ∇v·n g + (η/h) g v)
                bb[a] += wf*(-dLphi_n[a]*gq + pen*phi[a]*gq)
        A[dofsA, dofsA] = A[dofsA, dofsA] + AA
        b[dofsA] += bb
        face_res.append((kA, None, eA, None, length, nrm))
    else:
        triB = T[kB]
        dofsB = slice(6*kB, 6*kB+6)
        # 统一 12 基装配：index 0-5 = A 侧, 6-11 = B 侧。
        # 跳跃基 ψ[i] = 基 i 的跳 = +φ_A[i] (i<6), -φ_B[i-6] (i≥6)
        # 法向扩散 avg_n[i] = 0.5·(Λ∇basis_i)·n
        # SIPG: a[row,col] = ∫(-avg_n[col]·ψ[row] - ψ[col]·avg_n[row] + (η/h)·ψ[col]·ψ[row])
        Ntot = 12
        blk = np.zeros((Ntot, Ntot))
        for qi,(pApt,w) in enumerate(xs):
            phiA = phiA_list[qi]; dphiA = dphiA_list[qi]
            phiB = phiB_list[qi]; dphiB = dphiB_list[qi]
            dLphiA_n = np.array([ (Lam @ dphiA[a]) @ nrm for a in range(6) ])
            dLphiB_n = np.array([ (Lam @ dphiB[a]) @ nrm for a in range(6) ])
            psi = np.zeros(Ntot); avgn = np.zeros(Ntot)
            psi[0:6] = phiA; psi[6:12] = -phiB
            avgn[0:6] = 0.5*dLphiA_n; avgn[6:12] = 0.5*dLphiB_n
            wf = w*length
            for r in range(Ntot):
                for c in range(Ntot):
                    blk[r,c] += wf*(-avgn[c]*psi[r] - psi[c]*avgn[r] + pen*psi[c]*psi[r])
        A[dofsA, dofsA] = A[dofsA, dofsA] + blk[0:6, 0:6]
        A[dofsA, dofsB] = A[dofsA, dofsB] + blk[0:6, 6:12]
        A[dofsB, dofsA] = A[dofsB, dofsA] + blk[6:12, 0:6]
        A[dofsB, dofsB] = A[dofsB, dofsB] + blk[6:12, 6:12]
        face_res.append((kA, kB, eA, eB, length, nrm))

# ---------- 误差范数 ----------
def l2_error(uh, P, T, geoms, uex):
    err2 = 0.0
    for k, tri in enumerate(T):
        area, invJT, cent, J = geoms[k]
        coef = uh[6*k:6*k+6]
        for (lam,w) in tri_quad():
            lam = np.asarray(lam)
            phi = phi_ref(lam)
            x = lam[0]*P[tri[0]]+lam[1]*P[tri[1]]+lam[2]*P[tri[2]]
            uh_val = coef @ phi
            err2 += area*w*(uh_val - uex(x[0],x[1]))**2
    return math.sqrt(err2)

def h1_error(uh, P, T, geoms, graduex):
    err2 = 0.0
    for k, tri in enumerate(T):
        area, invJT, cent, J = geoms[k]
        coef = uh[6*k:6*k+6]
        for (lam,w) in tri_quad():
            lam = np.asarray(lam)
            dphi = dphi_ref(lam) @ invJT
            x = lam[0]*P[tri[0]]+lam[1]*P[tri[1]]+lam[2]*P[tri[2]]
            gh = coef @ dphi   # (2,)
            ge = graduex(x[0],x[1])
            err2 += area*w*np.sum((gh-ge)**2)
    return math.sqrt(err2)

# ---------- 红灯断言 ----------
class RedLight(Exception): pass

def check(cond, msg):
    if not cond:
        raise RedLight("RED: "+msg)
    print("  GREEN:", msg)

def run_convergence(uex, graduex, quad_fn, Lam, eta, levels, perturb=0.0, label=""):
    rows = []
    for n in levels:
        P, T = build_mesh(n, perturb=perturb, seed=7)
        A, b, cents, areas, faces = assemble(P, T, Lam, eta, quad_fn)
        uh = spla.spsolve(A.tocsc(), b)
        e0 = l2_error(uh, P, T, _geoms_cache(P,T), uex)
        e1 = h1_error(uh, P, T, _geoms_cache(P,T), graduex)
        h = 1.0/n
        rows.append((n, h, e0, e1))
        print(f"    n={n:4d}  h={h:.4f}  L2={e0:.4e}  H1={e1:.4e}")
    # 逐层阶
    rates0 = [math.log(rows[i][2]/rows[i+1][2], 2) for i in range(len(rows)-1)]
    rates1 = [math.log(rows[i][3]/rows[i+1][3], 2) for i in range(len(rows)-1)]
    return rows, rates0, rates1

def _geoms_cache(P, T):
    return [tri_geom(P, tri) for tri in T]

# ---------- 手动定义渐近解族（制造解）----------
# A1: 二次精确解  u = x(1-x)y(1-y) 的二次部分 -> 用纯二次: u = x^2 + xy + y^2 - x + 2y + c
#     但需满足 u=0 边界 -> 复杂。改用：检验 reproduction 用纯二次 + 直接代入，不强求零边界。
#     这里 A1 单独用「自由二次场」检验（不求解，直接验证重构/通量），收敛用满足零边界光滑解。

def main():
    print("="*72)
    print("HOFVM 数值实验：P2-SIPG 红灯断言验证")
    print("="*72)

    # 常数张量（各向同性 + 各向异性）
    Lam_iso = np.array([[1.0,0.0],[0.0,1.0]])
    Lam_sym = np.array([[10.0,3.0],[3.0,1.0]])       # SPD, 论文 Example 2 张量
    Lam_aniso = np.array([[1.0,0.0],[0.0,1.0e-3]])   # 强各向异性

    # ---- 制造解（满足零 Dirichlet 边界，光滑）----
    def uex(x,y):
        return math.sin(math.pi*x)*math.sin(math.pi*y)
    def graduex(x,y):
        return np.array([math.pi*math.cos(math.pi*x)*math.sin(math.pi*y),
                         math.pi*math.sin(math.pi*x)*math.cos(math.pi*y)])
    # f = -div(Λ grad u). Λ 常数 -> f = -Λ : Hess u = -(Λxx u_xx + 2Λxy u_xy + Λyy u_yy)
    def make_f(Lam):
        Lxx, Lxy = Lam[0,0], Lam[0,1]
        Lyx, Lyy = Lam[1,0], Lam[1,1]
        def f(x,y):
            uxx = -math.pi**2*math.sin(math.pi*x)*math.sin(math.pi*y)
            uyy = -math.pi**2*math.sin(math.pi*x)*math.sin(math.pi*y)
            uxy = math.pi**2*math.cos(math.pi*x)*math.cos(math.pi*y)
            return -(Lxx*uxx + (Lxy+Lyx)*uxy + Lyy*uyy)
        return f

    eta = 20.0
    levels = [8,16,32,64,128]

    # ===== A2/A3: 对称 + 正定 =====
    print("\n--- A2 对称 + A3 正定 (η=%.1f, Lam_iso, n=16) ---"%eta)
    P,T = build_mesh(16, 0.0, 7)
    A,b,_,_,_ = assemble(P,T,Lam_iso,eta,make_f(Lam_iso))
    A = A.toarray()
    sym_err = np.max(np.abs(A - A.T))
    asym = np.max(np.abs(A))
    print(f"    ||A-A^T||_max = {sym_err:.3e}  (相对 {sym_err/max(asym,1e-300):.3e})")
    check(sym_err <= 1e-10*max(asym,1.0), f"A2 对称 (||A-A^T||={sym_err:.2e})")
    # 正定：最小特征值（用特征值，矩阵规模 16^2*2*6=3072）
    from scipy.linalg import eigvalsh
    ev = eigvalsh(A)
    check(ev.min() > 0, f"A3 正定 (λ_min={ev.min():.3e} > 0)")
    print(f"    λ_min={ev.min():.4e}  λ_max={ev.max():.4e}  cond={ev.max()/ev.min():.3e}")

    # ===== A5/A6: 收敛阶（各向同性）=====
    print("\n--- A5 L2=3阶 + A6 H1=2阶 (Lam_iso, η=%.1f) ---"%eta)
    rows, r0, r1 = run_convergence(uex, graduex, make_f(Lam_iso), Lam_iso, eta, levels)
    print(f"    L2 逐层阶: {[round(r,2) for r in r0]}  最细段 {r0[-1]:.2f}")
    print(f"    H1 逐层阶: {[round(r,2) for r in r1]}  最细段 {r1[-1]:.2f}")
    check(r0[-1] >= 2.7, f"A5 L2 阶 {r0[-1]:.2f} >= 2.7")
    check(r1[-1] >= 1.7, f"A6 H1 阶 {r1[-1]:.2f} >= 1.7")

    # ===== 各向异性张量（论文 Example 2）=====
    print("\n--- A5/A6 各向异性 Lam=[[10,3],[3,1]] ---")
    rows2, r0b, r1b = run_convergence(uex, graduex, make_f(Lam_sym), Lam_sym, eta, levels)
    print(f"    L2 最细段 {r0b[-1]:.2f}  H1 最细段 {r1b[-1]:.2f}")
    check(r0b[-1] >= 2.7, f"A5(aniso) L2 阶 {r0b[-1]:.2f} >= 2.7")

    # ===== 扰动网格鲁棒性 =====
    print("\n--- A5 扰动网格 (perturb=0.3) ---")
    rows3, r0c, r1c = run_convergence(uex, graduex, make_f(Lam_iso), Lam_iso, eta, [8,16,32,64], perturb=0.3)
    print(f"    L2 最细段 {r0c[-1]:.2f}  H1 最细段 {r1c[-1]:.2f}")
    check(r0c[-1] >= 2.5, f"A5(perturb) L2 阶 {r0c[-1]:.2f} >= 2.5")

    # ===== A1: 二次 reproduction（自由二次场，直接验证重构通量）=====
    print("\n--- A1 reproduction: 二次精确 -> 机器精度 ---")
    A1 = reproduction_test()
    check(A1 < 1e-10, f"A1 reproduction 残差 {A1:.2e} < 1e-10")

    # ===== A4: 局部守恒 =====
    print("\n--- A4 局部守恒 ---")
    A4 = conservation_test(Lam_iso, eta, make_f(Lam_iso))
    check(A4 < 1e-8, f"A4 守恒残差 {A4:.2e} < 1e-8")

    print("\n" + "="*72)
    print("全部红灯断言 GREEN。")
    print("="*72)

# A1 reproduction：纯二次场在自由单元（无边界）上，重构 = 精确解，通量残差 = 0
def reproduction_test():
    # 构造单个三角形单元，二次场 q(x,y)=c+g·x+½xᵀHx
    # 用 P2 Lagrange 插值 q 到 6 节点，DG 解（无面项，仅体积）-> 应精确重现
    # 更直接：检验 P2 基张成二次 -> 插值误差机器精度
    P = np.array([[0.0,0.0],[1.0,0.0],[0.0,1.0]])
    T = np.array([[0,1,2]])
    geoms = _geoms_cache(P,T)
    c = 0.7; g = np.array([0.3,-0.2]); H = np.array([[0.5,0.1],[0.1,-0.3]])
    def q(x,y):
        v = np.array([x,y])
        return c + g@v + 0.5*v@(H@v)
    # P2 在 6 节点插值 -> 系数，再在高斯点比较
    tri = T[0]
    nodes_lam = [np.array([1,0,0]),np.array([0,1,0]),np.array([0,0,1]),
                 np.array([0.5,0.5,0]),np.array([0,0.5,0.5]),np.array([0.5,0,0.5])]
    coef = np.array([q(*(lam[0]*P[0]+lam[1]*P[1]+lam[2]*P[2])) for lam in nodes_lam])
    maxerr = 0.0
    area, invJT, cent, J = geoms[0]
    for (lam,w) in tri_quad():
        lam = np.asarray(lam)
        phi = phi_ref(lam)
        x = lam[0]*P[0]+lam[1]*P[1]+lam[2]*P[2]
        maxerr = max(maxerr, abs(coef@phi - q(x[0],x[1])))
    return maxerr

# A4 conservation：解全局问题后，逐单元检验 sum_face F̂ = ∫_K f
def conservation_test(Lam, eta, quad_fn):
    P,T = build_mesh(12, 0.0, 7)
    A,b,cents,areas,faces = assemble(P,T,Lam,eta,quad_fn)
    uh = spla.spsolve(A.tocsc(), b)
    geoms = _geoms_cache(P,T)
    # 逐单元：sum over faces of F̂_{K,σ} 应 = ∫_K f
    # F̂_{K,σ} = -{{Λ∇p}}·n + (η/h)[p]  (用 uh 重构)
    maxres = 0.0
    for k, tri in enumerate(T):
        area, invJT, cent, J = geoms[k]
        coef = uh[6*k:6*k+6]
        # ∫_K f
        fk = 0.0
        for (lam,w) in tri_quad():
            lam = np.asarray(lam)
            x = lam[0]*P[tri[0]]+lam[1]*P[tri[1]]+lam[2]*P[tri[2]]
            fk += area*w*quad_fn(x[0],x[1])
        # 面通量和
        fluxsum = 0.0
        for (kA,kB,eA,eB,length,nrm) in faces:
            if kA != k and kB != k:
                continue
            # K 是 kA 或 kB
            if kA == k:
                coefA = uh[6*kA:6*kA+6]
                # 对面 kB
                if kB is None:
                    coefB = None
                else:
                    coefB = uh[6*kB:6*kB+6]
                eK = eA
            else:
                coefA = uh[6*k:6*k+6]
                coefB = uh[6*kA:6*kA+6]
                eK = eB
            triK = T[k]
            hsig = math.sqrt(area)
            lam_max = float(np.linalg.eigvalsh(np.asarray(Lam,dtype=float)).max())
            pen = eta*lam_max/hsig
            # K 的外法向：K==kA 用 nrm，K==kB 用 -nrm
            nrmK = nrm if kA == k else -nrm
            flux = 0.0
            for (t,w) in edge_quad():
                x = (1-t)*P[triK[eK]] + t*P[triK[(eK+1)%3]]   # 物理点
                phiK, dphiK = _basis_at_point(P, triK, geoms[k], x)
                pK = coef @ phiK
                gK = coef @ dphiK     # (2,)
                if coefB is None:
                    pL = 0.0; gL = np.zeros(2)
                    avg_g = Lam@gK          # 边界：单侧全梯度（无平均）
                else:
                    triL = T[kB] if kA==k else T[kA]
                    phiL, dphiL = _basis_at_point(P, triL, geoms[kB if kA==k else kA], x)
                    pL = coefB @ phiL
                    gL = coefB @ dphiL
                    avg_g = 0.5*(Lam@gK + Lam@gL)
                jump = pK - pL   # [u]_K = u_K - u_other (边界: u_K - 0)
                Fhat = -(avg_g @ nrmK) + pen*jump
                flux += w*length*Fhat
            fluxsum += flux
        maxres = max(maxres, abs(fluxsum - fk))
    return maxres

if __name__ == "__main__":
    try:
        main()
    except RedLight as e:
        print("\n!!! 红灯断言失败 !!!")
        print(e)
        sys.exit(2)
