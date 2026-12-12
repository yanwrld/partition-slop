import numpy as np, sys
from kfun import Kx
q=np.pi/4; Ls=3.9457029672671857; lam=0.4; mu=float(sys.argv[1])
TH=np.linspace(0,2*np.pi,1201)
cache={}
def M(a):
    a=round(a,6)
    if a<=0: return 0.0
    if a not in cache: cache[a]=min(Kx(t,a)+lam*t for t in TH)
    return cache[a]
Mq=M(q); need=2*Ls-(4*Mq-2*np.pi*lam); print('need',need)
xs=np.round(np.linspace(-q,np.pi-q,321),6)
# window: u(x)/|x|
u=[(x,(M(q+x)+mu*abs(x)-Mq)) for x in xs if abs(x)>1e-9]
print('min u/|x|', min(v/abs(x) for x,v in u))
def W(T):
    return min(M(q+x-T)+M(T)+mu*abs(x)-Mq for x in xs if q+x-T>=0)
for T in [0.01,0.02,0.03,0.05,0.07,0.1,0.15,0.3,0.6,1.0,1.5,2.0]:
    w=W(T); print(T, round(w,4), round(w/T,3))
