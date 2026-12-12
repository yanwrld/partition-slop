import numpy as np, sys
from scipy.optimize import minimize
from kfun import Kx
Ls = 3.9457029672671857; q=np.pi/4
mu = float(sys.argv[1]) if len(sys.argv)>1 else 2.0
def inner(a, T, n=3, rng=np.random.default_rng(0)):
    am = a - T
    def f(x):
        x = np.abs(x)
        return sum(Kx(x[i], am[i]) for i in range(4)) + sum(Kx(x[4+i], T[i]) for i in range(4) if T[i] > 0)
    best = np.inf
    for k in range(n):
        x0 = np.concatenate([np.full(4, np.pi/2*0.97), np.full(4, 0.03*np.pi/2)])
        if k: x0 = rng.dirichlet(np.ones(8))*2*np.pi
        r = minimize(f, x0, constraints=[{'type':'eq','fun':lambda x: np.abs(x).sum()-2*np.pi}], method='SLSQP', bounds=[(0,2*np.pi)]*8)
        best = min(best, r.fun)
    return best
def value(a, T):
    D = np.abs(a - q).sum()/2
    return inner(a, T)/2 + mu*D
rng = np.random.default_rng(2)
for Ttot in [0.01, 0.02, 0.03, 0.04, 0.05, 0.07]:
    best = (np.inf,None)
    for k in range(60):
        split = rng.dirichlet(np.ones(4)*rng.choice([0.1,1,10]))*Ttot
        a = q + rng.normal(0, 0.03, 4); a -= (a.sum()-np.pi)/4
        v = value(a, split)
        if v < best[0]: best = (v, np.round(split,4), np.round(a,3))
    # also deterministic: all strays in one region, equal areas
    v1 = value(np.full(4,q), np.array([Ttot,0,0,0]))
    print(f'T={Ttot}: min found {best[0]:.4f} (split {best[1]}), one-region equal-areas {v1:.4f}, L* {Ls:.4f}')
