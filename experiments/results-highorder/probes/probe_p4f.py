"""补充腿：eta0=1 P4 quad u1 加 n=64，拿 32→64 末段 rate（红灯断言 ≥3.8）。
另测 eta0=1 下 A 的稳定性与 P3 对照（P3 不回归）。"""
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

for deg in ("P4", "P3"):
    l2s = []
    for n in (32, 64):
        t0 = time.time()
        mesh = structured_quad(n)
        sch = Scheme(mesh, Lam, eta0=1.0, degree=deg)
        u = sch.solve(f, uex)
        ubar = np.array([cell_average(mesh, k, uex) for k in range(mesh.nc)])
        e = u - ubar
        l2 = float(np.sqrt(sum(mesh.areas[k] * e[k]**2 for k in range(mesh.nc))))
        l2s.append(l2)
        print(f"[{deg} eta0=1 n={n}] L2avg={l2:.4e}  {time.time()-t0:.0f}s", flush=True)
    print(f"[{deg} eta0=1] 32->64 L2 rate = {np.log(l2s[0]/l2s[1])/np.log(2):.2f}", flush=True)
print("DONE", flush=True)
