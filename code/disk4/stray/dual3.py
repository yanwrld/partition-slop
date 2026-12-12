import numpy as np
from kfun import Kx
q=np.pi/4; Ls=3.9457029672671857
TH=np.linspace(0,2*np.pi,3001)
def M(a,lam): return min(Kx(t,a)+lam*t for t in TH)
lam=0.4
mq=M(q,lam); base=4*mq-2*np.pi*lam
print('base',base,'need extra', 2*Ls-base)
for T in [0.005,0.01,0.02,0.03,0.04,0.05,0.07,0.1,0.15,0.2,0.25]:
    h=M(q-T,lam)+M(T,lam)-mq
    print(T, round(h,5), 'one-region total', round(base+h,5), '>2L*' if base+h>2*Ls else '')
