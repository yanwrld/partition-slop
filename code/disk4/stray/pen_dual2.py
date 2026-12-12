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
xs=np.round(np.linspace(-q,np.pi-q,641),6)
h=1e-3; print('M slope at q', (M(q+h)-M(q-h))/(2*h))
for nu in [float(v) for v in sys.argv[2].split(",")]:
    u=[(M(q+x)+nu*x+mu*abs(x)-Mq)/abs(x) for x in xs if abs(x)>1e-9]
    def W(T): return min(M(q+x-T)+M(T)+nu*x+mu*abs(x)-Mq for x in xs if q+x-T>=0)
    print('nu',nu,'min u/|x|',round(min(u),3), [ (T,round(W(T),3)) for T in [0.02,0.05,0.07,0.1,0.2,0.4,0.8,1.5]])
