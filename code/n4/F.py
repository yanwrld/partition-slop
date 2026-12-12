import numpy as np
from scipy.optimize import brentq, minimize_scalar, minimize
import mpmath as mp
mp.mp.dps=30
c=mp.cos(5*mp.pi/12); s=mp.sin(5*mp.pi/12)
K=1+(1-s)/c+(mp.pi/12-mp.sin(mp.pi/12))/c**2
u=1/(2*mp.sqrt(K)); a=mp.mpf(1)/2-u
P0=mp.sqrt(2)-2*mp.sqrt(2)*u+mp.pi*u/(3*c)
print('K',K,'u',u,'a',a,'P0',P0)
def g(t): return 1.0 if abs(t)<1e-9 else t/np.sin(t)
def h(t): return t/6 if abs(t)<1e-6 else (2*t-np.sin(2*t))/(8*np.sin(t)**2)
def theta_of(r):  # h(theta)=r, r>=0
    if r<=0: return 0.0
    return brentq(lambda t:h(t)-r,0,np.pi-1e-12,xtol=1e-15)
def phi(c,S):  # min length curve chord c area |S|
    S=abs(S)
    if c<1e-14: return 2*np.sqrt(np.pi*S)
    return c*g(theta_of(S/c**2))
def F(p,q):
    S=(1-4*p*q)/2
    if abs(S)<1e-15: return p+q
    f=lambda t: (phi(2*p,S*t)+phi(2*q,S*(1-t)))/2
    best=min((f(t),t) for t in np.linspace(0,1,201))
    r=minimize_scalar(f,bounds=(max(0,best[1]-0.01),min(1,best[1]+0.01)),method='bounded',options={'xatol':1e-12})
    return min(r.fun,best[0])
def G(d):
    d1,d2,d3,d4=d
    return F(d1,d2)+F(d3,d4)+np.hypot(1-d1-d3,1-d2-d4)
if __name__=='__main__':
    uu=float(u)
    print('F(u,u)',F(uu,uu),'G*',G([uu]*4))
