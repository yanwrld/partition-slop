# Exploration (not part of the proof): the Lagrange identity
#   Phi - L* = D(x,a_l) + D(1-x,a_r) + [phi(y,|b|/2) - y] - K(x)
# with a_l = 1/3 - x y - b, a_r = 1/3 - (1-x) y + b (so a_l + a_r = 2/3 - y),
# F(c,a) = phi(c,|a|/2) - a, Fmin(c) = int_0^c sqrt(1-t^2) dt, D = F - Fmin,
# K(x) = 2 Fmin(1/2) - Fmin(x) - Fmin(1-x) >= 0.
import numpy as np, sys
import os; sys.path.insert(0, os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
from scipy.optimize import brentq
def h(t): return (t-np.sin(t)*np.cos(t))/np.sin(t)**2
def phi(c,A):
    A=abs(A)
    if A==0: return c
    if c<=1e-14: return 2*np.sqrt(np.pi*A)
    k=4*A/c**2
    t=brentq(lambda t:h(t)-k,1e-12,np.pi-1e-12) if k<h(np.pi-1e-9) else np.pi-1e-9
    return c*t/np.sin(t)
def Fmin(c): return 0.5*(np.arcsin(c)+c*np.sqrt(1-c*c))
def astar(c): t=np.arcsin(c); return (2*t-np.sin(2*t))/4
Lstar=2/3+np.pi/6+np.sqrt(3)/4
def Phi(x,y,b): return phi(x,(1/3-x*y-b)/2)+phi(1-x,(1/3-(1-x)*y+b)/2)+phi(y,b/2)
rng=np.random.default_rng(1); err=0
for _ in range(2000):
    x,y,b=rng.random(),rng.random(),rng.uniform(-1,1)
    al=1/3-x*y-b; ar=1/3-(1-x)*y+b
    D=lambda c,a: phi(c,a/2)-a-Fmin(c)
    K=2*Fmin(.5)-Fmin(x)-Fmin(1-x)
    rhs=D(x,al)+D(1-x,ar)+(phi(y,b/2)-y)-K
    err=max(err,abs(Phi(x,y,b)-Lstar-rhs))
print('identity max error',err)
print(' x      y(x)    b(x)   stem penalty  K(x)   ratio')
for x in [0.5,0.45,0.4,0.3,0.2,0.1,0.05,0.01]:
    al,ar=astar(x),astar(1-x); y=2/3-al-ar; b=((1-2*x)*y-(al-ar))/2
    pen=phi(y,b/2)-y; K=2*Fmin(.5)-Fmin(x)-Fmin(1-x)
    print(f'{x:5.2f} {y:7.4f} {b:7.4f} {pen:10.5f} {K:8.5f} {pen/K if K>0 else float("nan"):7.2f}')
