"""P4 网格族交叉验证：tri / kershaw 上 η0∈{1,2,10} 收敛（一条腿只动网格族与 η0）。
配置与 probe_p4d 冻结一致：u1、Λ=I、P4、L2avg/Linf/resid 同口径；n=8/16/32。
红灯断言：末段（16→32）L2avg rate ≥ 3.8 为绿（n=64 超 3 分钟门槛，不加）。
运行：cd /Users/jage/AI/hofvm/py && ~/miniconda3/envs/py312/bin/python /tmp/probe_p4g.py tri > /tmp/probe_p4g_tri.out 2>&1
     （kershaw 同理，输出 /tmp/probe_p4g_kershaw.out）
"""
import sys, time
import numpy as np
sys.path.insert(0, "/Users/jage/AI/hofvm/py")
from cim_fvm import mesh as cmesh
from cim_fvm.scheme import Scheme
from cim_fvm.quadrature import cell_average
from cim_fvm.run_experiments import CASES, make_f

fam = sys.argv[1]
MFUN = {"tri": cmesh.structured_tri, "kershaw": cmesh.kershaw_tri}[fam]
Lam = np.eye(2)
uex, uexg, uxx = CASES["u1"]
f = make_f(uex, uexg, uxx, Lam)

def rates(vals, ns):
    return [np.log(vals[i]/vals[i+1]) / np.log(ns[i+1]/ns[i]) for i in range(len(vals)-1)]

ns = [8, 16, 32]
print(f"===== P4 {fam} 网格 × eta0∈{{1,2,10}}（u1, Λ=I） =====", flush=True)
for eta0 in (1.0, 2.0, 10.0):
    rows = {k: [] for k in ("l2", "linf", "resid")}
    for n in ns:
        t0 = time.time()
        mesh = MFUN(n)
        sch = Scheme(mesh, Lam, eta0=eta0, degree="P4")
        u = sch.solve(f, uex)
        ubar = np.array([cell_average(mesh, k, uex) for k in range(mesh.nc)])
        e = u - ubar
        l2 = float(np.sqrt(sum(mesh.areas[k] * e[k]**2 for k in range(mesh.nc))))
        linf = float(np.abs(e).max())
        resid = float(np.abs(sch.A @ ubar - sch.rhs(f, uex)).max())
        smin = float("nan")
        if mesh.nc <= 3000:
            s = np.linalg.svd(sch.A.toarray(), compute_uv=False)
            smin = float(s.min())
        rows["l2"].append(l2); rows["linf"].append(linf); rows["resid"].append(resid)
        print(f"  eta0={eta0:5.1f} n={n:3d} nc={mesh.nc:5d}  L2avg={l2:.4e}  Linf={linf:.4e}  "
              f"resid={resid:.4e}  smin(A)={smin:.3e}  {time.time()-t0:.0f}s", flush=True)
    r = rates(rows["l2"], ns)
    rl = rates(rows["linf"], ns)
    rr = rates(rows["resid"], ns)
    print(f"[eta0={eta0}] L2 rates " + " ".join(f"{x:.2f}" for x in r)
          + " | Linf rates " + " ".join(f"{x:.2f}" for x in rl)
          + " | resid rates " + " ".join(f"{x:.2f}" for x in rr), flush=True)
    flag = "绿" if r[-1] >= 3.8 else "红"
    print(f"[eta0={eta0}] 末段 16->32 L2 rate = {r[-1]:.2f}  红灯(≥3.8) {flag}", flush=True)
print("DONE", flush=True)
