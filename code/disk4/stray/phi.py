import numpy as np
from scipy.optimize import minimize
from kfun import Kx, K
Ls = 3.9457029672671857; q = np.pi/4
def Phi(a, KK=Kx, n=8):
    m = len(a); best = np.inf
    rng = np.random.default_rng(0)
    for k in range(n):
        x0 = np.full(m, 2*np.pi/m) if k == 0 else rng.dirichlet(np.ones(m))*2*np.pi
        f = lambda x: sum(KK(abs(x[i]), a[i]) for i in range(m))
        r = minimize(f, x0, constraints=[{'type':'eq','fun':lambda x: np.abs(x).sum()-2*np.pi}], method='SLSQP', bounds=[(0,2*np.pi)]*m)
        best = min(best, r.fun)
    return best
if __name__ == '__main__':
    print('Phi(equal)/2 =', Phi([q]*4)/2)
    dirs = {'one up one down':[1,-1,0,0], 'one up':[1,-1/3,-1/3,-1/3], 'one down':[-1,1/3,1/3,1/3], 'two/two':[1,1,-1,-1]}
    for name, v in dirs.items():
        v = np.array(v, float); v = v / (np.abs(v).sum()/2)   # D = t
        row = []
        for t in [0.05,0.1,0.2,0.3,0.5,0.7]:
            a = q + t*v
            if a.min() < 0: break
            row.append((t, round(Phi(a)/2,4)))
        print(name, row)
