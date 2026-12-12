import numpy as np
from kfun import Kx
q=np.pi/4
TH=np.linspace(0,2*np.pi,241)
def e(T):
    best=1e9;arg=None
    for th in TH:
        base=Kx(th,q)
        for f in np.linspace(0,1,41):
            ts=f*th
            v=Kx(th-ts,q-T)+Kx(ts,T)-base
            if v<best: best=v;arg=(th,ts)
    return best,arg
for T in [0.005,0.01,0.02,0.03,0.05,0.08,0.12]:
    b,a=e(T); print(T,round(b,4),a, 2*np.sqrt(np.pi*T))
