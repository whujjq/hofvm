import numpy as np, math
import sipg_p2_experiment as S
Lam=np.array([[1.,0],[0,1.]])
def make_f(Lam):
    def f(x,y):
        uxx=-math.pi**2*math.sin(math.pi*x)*math.sin(math.pi*y)
        uyy=-math.pi**2*math.sin(math.pi*x)*math.sin(math.pi*y)
        uxy=math.pi**2*math.cos(math.pi*x)*math.cos(math.pi*y)
        return -(Lam[0,0]*uxx+(Lam[0,1]+Lam[1,0])*uxy+Lam[1,1]*uyy)
    return f
for eta in [20.0]:
    r=S.conservation_test(Lam,eta,make_f(Lam))
    print(f"eta={eta}: A4 守恒残差 = {r:.3e}")
