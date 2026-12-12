"""Non-rigorous: Newton search for equal-area stationary H's from many starts (exploration only)."""
import numpy as np, random
from scipy.optimize import fsolve
from flint import arb, acb
from hgeom import areas
def F(v):
    s, x, y = v
    if not (0 < s < 0.999 and x*x + y*y < 0.98): return [10, 10, 10]
    a = areas(arb(s), acb(x, y))
    if a is None: return [10, 10, 10]
    return [float((a[i] - arb.pi()/4).mid()) for i in range(3)]
random.seed(0); sols = []
for t in range(1500):
    v0 = [random.uniform(0.001, 0.95), random.uniform(-0.9, 0.9), random.uniform(-0.9, 0.9)]
    if v0[1]**2 + v0[2]**2 > 0.9: continue
    v, info, ier, msg = fsolve(F, v0, full_output=True)
    if ier == 1 and max(abs(np.array(F(v)))) < 1e-10:
        v = np.round(v, 7)
        if not any(np.allclose(v, s_, atol=1e-5) for s_ in sols):
            sols.append(v); print('solution', v, flush=True)
print('distinct solutions:', len(sols))
