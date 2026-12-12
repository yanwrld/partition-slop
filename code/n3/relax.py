# Numerical exploration of the Dido relaxation for the main Y case (not part of the proof).
import numpy as np
from scipy.optimize import brentq, minimize
def h(t): return (t-np.sin(t)*np.cos(t))/np.sin(t)**2
def phi(c,A):
    A=abs(A)
    if A==0: return c
    if c<=1e-14: return 2*np.sqrt(np.pi*A)
    k=4*A/c**2
    t=brentq(lambda t:h(t)-k,1e-12,np.pi-1e-12) if k<h(np.pi-1e-9) else np.pi-1e-9
    return c*t/np.sin(t)
def Phi(v):
    x,y,cb=v
    if not(0<=x<=1 and 0<=y<=1): return 10
    cl=1/3-x*y-cb; cr=1/3-(1-x)*y+cb
    return phi(x,cl/2)+phi(1-x,cr/2)+phi(y,cb/2)
Lstar=2/3+np.pi/6+np.sqrt(3)/4
yJ=2/3-np.pi/6+np.sqrt(3)/4
print('L*',Lstar,'Phi(cand)',Phi([.5,yJ,0]))
rng=np.random.default_rng(0); best=[]
for s in range(400):
    v0=[rng.random(),rng.random(),rng.uniform(-.4,.4)]
    r=minimize(Phi,v0,method='Nelder-Mead',options={'xatol':1e-10,'fatol':1e-12,'maxiter':4000})
    best.append((r.fun,tuple(np.round(r.x,6))))
best.sort(); 
seen=[]
for f,x in best:
    if all(abs(f-g)>1e-6 for g,_ in seen): seen.append((f,x))
print(seen[:12])
