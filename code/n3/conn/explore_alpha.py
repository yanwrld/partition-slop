# floating-point exploration (not proof): min of Psi over x,y,b,d1,d2 for K=1.4, D=0.092
import numpy as np, math
from scipy.optimize import minimize, brentq
def h(t): return (t-math.sin(t)*math.cos(t))/math.sin(t)**2 if abs(t)>1e-8 else 2*t/3
def phi(c,A):
    A=abs(A)
    if c<=1e-12: return 2*math.sqrt(math.pi*A)
    k=4*A/c**2
    if k==0: return c
    t=brentq(lambda t:h(t)-k,1e-12,math.pi-1e-12); return c*t/math.sin(t)
K,D=1.4,0.092; Ls=2/3+math.pi/6+math.sqrt(3)/4
def Psi(v):
    x,y,b,d1,d2=v
    if not(0<x<1 and 0<y<1 and abs(d1)<=D and abs(d2)<=D and abs(d1+d2)<=D): return 10
    return phi(x,(1/3+d1-x*y-b)/2)+phi(1-x,(1/3+d2-(1-x)*y+b)/2)+phi(y,b/2)+K*(abs(d1)+abs(d2)+abs(d1+d2))
rng=np.random.default_rng(1); best=[]
for _ in range(300):
    v0=[rng.uniform(0.05,0.95),rng.uniform(0.05,0.95),rng.uniform(-0.5,0.5),rng.uniform(-D,D)/2,rng.uniform(-D,D)/2]
    r=minimize(Psi,v0,method='Nelder-Mead',options=dict(xatol=1e-10,fatol=1e-12,maxiter=20000))
    best.append((r.fun,tuple(np.round(r.x,5))))
best.sort(); print('L*',Ls); print(best[:3])
