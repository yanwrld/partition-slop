import numpy as np, sys
from phi import Phi
Ls = 3.9457029672671857; q=np.pi/4
mu = float(sys.argv[1]) if len(sys.argv)>1 else 2.0
rng = np.random.default_rng(1)
res=[]
for k in range(1500):
    # random area vector: mix of near-equal and far ones
    w = rng.dirichlet(np.ones(4)*rng.choice([0.3,1,5,30]))
    a = w*np.pi; D = np.abs(a-q).sum()/2
    v = Phi(a, n=3)/2 + mu*D
    res.append((D, v, a))
res.sort(key=lambda r:r[1])
for D,v,a in res[:8]: print(round(D,4), round(v,4), np.round(a,3))
# smallest D with v <= L*
bad=[r for r in res if r[1] <= Ls]
print('max D with V<=L*:', max([r[0] for r in bad], default=None), 'count', len(bad))
