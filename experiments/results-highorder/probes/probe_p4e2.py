"""P4 诊断探针 5b（rec 分解复测 × η0）：probe_p4e 的 η0 参数化版本。
回答：η0=1 时 rec1–4 是否仍欠阶。
- 腿：只动 η0 ∈ {1, 10}，其余配置与 probe_p4e 冻结一致（quad、u1、Λ=I、P4、n=8/16/32）。
- 行定义与 probe_p4e 完全一致：flux_*/pen_*/jump/rec1-4 全部用**精确平均**恢复；
  另加 recS1-4（用**解出的 u** 恢复）与 L2avg/Linf 解误差，用于看实际计算中的恢复精度。
- 回归校验：η0=10 的精确平均行必须复现 /tmp/probe_p4e.out 的数字。
运行：cd /Users/jage/AI/hofvm/py && ~/miniconda3/envs/py312/bin/python /tmp/probe_p4e2.py > /tmp/probe_p4e2.out 2>&1
"""
import sys, math, time
import numpy as np
sys.path.insert(0, "/Users/jage/AI/hofvm/py")
from cim_fvm.mesh import structured_quad
from cim_fvm.scheme import Scheme, _monomials, _mom_val, _mom_grad
from cim_fvm.quadrature import cell_average
from cim_fvm.run_experiments import CASES, make_f

Lam = np.eye(2)
uex, uexg, uxx = CASES["u1"]
f = make_f(uex, uexg, uxx, Lam)

def d_u1(x, a, b):
    def s(t, k):
        return [math.sin(math.pi*t), math.cos(math.pi*t),
                -math.sin(math.pi*t), -math.cos(math.pi*t),
                math.sin(math.pi*t)][k % 4]
    return (math.pi**(a+b)) * s(x[0], a) * s(x[1], b)

def rates(vals, ns):
    return [np.log(vals[i]/vals[i+1]) / np.log(ns[i+1]/ns[i]) for i in range(len(vals)-1)]

ns = [8, 16, 32]
for eta0 in (1.0, 10.0):
    print(f"===== eta0={eta0}（quad, u1, Λ=I, P4，精确平均分解 + 解恢复对照） =====", flush=True)
    rows = {k: [] for k in ("flux_int", "flux_bnd", "pen_int", "pen_bnd", "jump",
                            "rec1", "rec2", "rec3", "rec4",
                            "recS1", "recS2", "recS3", "recS4", "l2avg", "linf")}
    for n in ns:
        t0 = time.time()
        mesh = structured_quad(n)
        sch = Scheme(mesh, Lam, eta0=eta0, degree="P4")
        u = sch.solve(f, uex)
        ubar = np.array([cell_average(mesh, k, uex) for k in range(mesh.nc)])
        e = u - ubar
        rows["l2avg"].append(float(np.sqrt(sum(mesh.areas[k] * e[k]**2 for k in range(mesh.nc)))))
        rows["linf"].append(float(np.abs(e).max()))
        rec = sch.recover(ubar)          # 精确平均恢复（与 probe_p4e 同）
        recS = sch.recover(u)            # 解出的 u 恢复（实际计算中的恢复精度）
        mons = sch.mons
        r_flux = np.zeros(mesh.nc)
        r_pen = np.zeros(mesh.nc)
        jump_max = 0.0
        for (cA, cB, v0, v1, mid, ln, nA) in mesh.faces:
            eta = sch.eta0 * sch.smag / sch._h_sigma(cA, cB)
            gpts = sch._face_pts(v0, v1)
            if cB >= 0:
                for (K, L, nn) in ((cA, cB, nA), (cB, cA, -nA)):
                    cf = cp = 0.0
                    for x, w in gpts:
                        xiK = mesh.xi(K, x); xiL = mesh.xi(L, x)
                        gK = _mom_grad(mons, rec[K], xiK); gL = _mom_grad(mons, rec[L], xiL)
                        vK = _mom_val(mons, rec[K], xiK, sch.mom_cent[K])
                        vL = _mom_val(mons, rec[L], xiL, sch.mom_cent[L])
                        gex = uexg(x)
                        flux_ex = -float((Lam @ gex) @ nn)
                        flux_h = -float((Lam @ (0.5*(gK+gL))) @ nn)
                        cf += w * (flux_h - flux_ex)
                        cp += w * eta * (vK - vL)
                    r_flux[K] += cf; r_pen[K] += cp
                jump_max = max(jump_max, max(
                    abs(_mom_val(mons, rec[cA], mesh.xi(cA, x), sch.mom_cent[cA])
                        - _mom_val(mons, rec[cB], mesh.xi(cB, x), sch.mom_cent[cB]))
                    for x, _ in gpts))
            else:
                K = cA; nn = nA
                cf = cp = 0.0
                for x, w in gpts:
                    xiK = mesh.xi(K, x)
                    gK = _mom_grad(mons, rec[K], xiK)
                    vK = _mom_val(mons, rec[K], xiK, sch.mom_cent[K])
                    flux_ex = -float((Lam @ uexg(x)) @ nn)
                    flux_h = -float((Lam @ gK) @ nn)
                    cf += w * (flux_h - flux_ex)
                    cp += w * eta * (vK - uex(x))
                r_flux[K] += cf; r_pen[K] += cp
        bnd = set()
        for (cA, cB, *_ ) in mesh.faces:
            if cB < 0: bnd.add(cA)
        interior = np.array([k for k in range(mesh.nc) if k not in bnd])
        boundary = np.array(sorted(bnd))
        rec_err = {1: 0.0, 2: 0.0, 3: 0.0, 4: 0.0}
        recS_err = {1: 0.0, 2: 0.0, 3: 0.0, 4: 0.0}
        for k in range(mesh.nc):
            xK = mesh.centroids[k]
            for j, (a, b) in enumerate(mons):
                if j == 0: continue
                err = abs(rec[k, j] - d_u1(xK, a, b))
                rec_err[a+b] = max(rec_err[a+b], err)
                errS = abs(recS[k, j] - d_u1(xK, a, b))
                recS_err[a+b] = max(recS_err[a+b], errS)
        v = lambda arr, idx: float(np.abs(arr[idx]).max()) if len(idx) else 0.0
        rows["flux_int"].append(v(r_flux, interior)); rows["flux_bnd"].append(v(r_flux, boundary))
        rows["pen_int"].append(v(r_pen, interior));  rows["pen_bnd"].append(v(r_pen, boundary))
        rows["jump"].append(jump_max)
        for o in (1, 2, 3, 4):
            rows[f"rec{o}"].append(rec_err[o]); rows[f"recS{o}"].append(recS_err[o])
        print(f"n={n:3d} done {time.time()-t0:.0f}s", flush=True)
    for k in rows:
        print(f"{k:10s} " + " ".join(f"{v:.3e}" for v in rows[k])
              + "   rates " + " ".join(f"{x:.2f}" for x in rates(rows[k], ns)), flush=True)
print("DONE", flush=True)
