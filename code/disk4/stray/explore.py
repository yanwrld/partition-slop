import numpy as np
from scipy.optimize import minimize
from kfun import K, capI
L2 = 2*3.9457029672671857; q = np.pi/4
def mincost(T):
    # variables: theta main (4), theta stray (4); sum = 2pi
    n=len(T)
    def f(x):
        th = np.abs(x)
        return sum(K(th[i], q-T[i]) for i in range(4)) + sum(K(th[4+i], T[i]) for i in range(4) if T[i]>0)
    best=None
    for start in range(6):
        x0 = np.concatenate([np.full(4, np.pi/2), np.zeros(4)])
        if start: x0 = np.abs(x0 + np.random.rand(8)*0.3); x0 *= 2*np.pi/x0.sum()
        cons = {'type':'eq','fun':lambda x: np.abs(x).sum()-2*np.pi}
        r = minimize(f, x0, constraints=[cons], method='SLSQP', bounds=[(0,2*np.pi)]*8)
        if best is None or r.fun < best.fun: best = r
    return best.fun, np.abs(best.x)
print('T=0:', mincost([0,0,0,0]))
for t in [0.02,0.05,0.08,0.1,0.12,0.15,0.2]:
    c1,_ = mincost([t,0,0,0]); c4,_ = mincost([t/4]*4); c2,_=mincost([t/2,t/2,0,0])
    print(f'T={t}: one {c1:.4f}  two {c2:.4f}  four {c4:.4f}  vs 2L* {L2:.4f}')
