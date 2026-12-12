import numpy as np
from kfun import Kx
q=np.pi/4; Ls=3.9457029672671857
TH=np.linspace(0,2*np.pi,2001)
def M(a,lam):
    return min(Kx(t,a)+lam*t for t in TH)
for lam in [0.0,0.1,0.2,0.25,0.3,0.35,0.4,0.5]:
    mq=M(q,lam); print('lam',lam,'dual equal', 4*mq-2*np.pi*lam)
