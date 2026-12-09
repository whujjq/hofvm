"""P4 诊断探针 4（η0 下扫，一条腿只动 η0）：η0 ∈ {1,2,5,10}，P4 quad u1，其余配置冻结。
红灯断言：P4 末段 L2 rate ≥ 3.8 为绿。
运行：cd /Users/jage/AI/hofvm/py && ~/miniconda3/envs/py312/bin/python /tmp/probe_p4d.py
"""
import sys, time
import numpy as np
sys.path.insert(0, "/Users/jage/AI/hofvm/py")
from cim_fvm.mesh import structured_quad
from cim_fvm.scheme import Scheme
from cim_fvm.quadrature import cell_average
from cim_fvm.run_experiments import CASES, make_f

Lam = np.eye(2)
uex, uexg, uxx = CASES["u1"]
f = make_f(uex, uexg, uxx, Lam)

def rates(vals, ns):
    return [np.log(vals[i]/vals[i+1]) / np.log(ns[i+1]/ns[i]) for i in range(len(vals)-1)]

def run(eta0, n):
    mesh = structured_quad(n)
    sch = Scheme(mesh, Lam, eta0=eta0, degree="P4")
    t0 = time.time()
    u = sch.solve(f, uex)
    ubar = np.array([cell_average(mesh, k, uex) for k in range(mesh.nc)])
    e = u - ubar
    l2 = float(np.sqrt(sum(mesh.areas[k] * e[k]**2 for k in range(mesh.nc))))
    linf = float(np.abs(e).max())
    resid = float(np.abs(sch.A @ ubar - sch.rhs(f, uex)).max())
    # 稳定性监测：A 的稠密最小奇异值（n<=32）/ 近似（n=64 跳过）
    smin = float("nan")
    if n <= 32:
        Ad = sch.A.toarray()
        s = np.linalg.svd(Ad, compute_uv=False)
        smin = float(s.min())
    print(f"  eta0={eta0:5.1f} n={n:3d}  L2avg={l2:.4e}  Linf={linf:.4e}  "
          f"resid={resid:.4e}  smin(A)={smin:.3e}  {time.time()-t0:.0f}s", flush=True)
    return l2, linf, resid

print("===== eta0 下扫（P4, quad, u1, Λ=I） =====", flush=True)
for eta0 in (10.0, 5.0, 2.0, 1.0):
    rows = {k: [] for k in ("l2", "linf", "resid")}
    ns = [8, 16, 32]
    for n in ns:
        l2, linf, resid = run(eta0, n)
        rows["l2"].append(l2); rows["linf"].append(linf); rows["resid"].append(resid)
    print(f"[eta0={eta0}] L2 rates " + " ".join(f"{x:.2f}" for x in rates(rows["l2"], ns))
          + " | Linf rates " + " ".join(f"{x:.2f}" for x in rates(rows["linf"], ns))
          + " | resid rates " + " ".join(f"{x:.2f}" for x in rates(rows["resid"], ns)), flush=True)

print("\n===== 最优 eta0 加 n=64 拿 32→64 末段 rate（与 m7 的 3.60 对比） =====", flush=True)
for eta0 in (5.0, 2.0):
    l2s = []
    for n in (32, 64):
        l2, _, _ = run(eta0, n)
        l2s.append(l2)
    print(f"[eta0={eta0}] 32->64 L2 rate = {np.log(l2s[0]/l2s[1])/np.log(2):.2f}", flush=True)
print("DONE", flush=True)
