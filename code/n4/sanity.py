import numpy as np, verify as V, F as Fm
from flint import arb
rng=np.random.default_rng(7); bad=0
for t in range(300):
    c=rng.uniform(0,1,4); w=rng.choice([0.2,0.05,0.01,0.002])
    b=[(max(0,x-w/2),min(1,x+w/2)) for x in c]
    lb=V.half_direct(b[0],b[1])+V.half_direct(b[2],b[3])+V.mindist(b)
    tb=V.taylor(b)
    pts=[[rng.uniform(lo,hi) for lo,hi in b] for _ in range(6)]+[[lo for lo,hi in b],[hi for lo,hi in b]]
    gmin=min(Fm.G(p) for p in pts)
    for L in [lb]+([tb] if tb is not None else []):
        if float(L.lower())>gmin+1e-9: bad+=1; print('VIOLATION',b,float(L.lower()),gmin)
print('violations',bad)
