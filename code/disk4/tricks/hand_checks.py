"""Numerical checks backing HFAMILY_HAND.md (floats; not interval-rigorous)."""
import numpy as np
from hfloat import *
from jac import press
from moments import pts
def rho(z1,z2):
    A=np.array([[z1.real,z1.imag],[z2.real,z2.imag]])*2; rhs=np.array([abs(z1)**2+1,abs(z2)**2+1])
    if abs(np.linalg.det(A))<1e-12: return np.inf
    c=complex(*np.linalg.solve(A,rhs)); return np.sqrt(abs(c)**2-1)
print('== (A) pressure differences = wall curvatures (magnitudes)')
for x in [(SSTAR,0,0),(0.09,0.05,0.03),(0.17,0.08,0.02),(0.06,0.02,0.09)]:
    p,d,J=press(x); th,W,Jp,Jm=pts(*x)
    k={'R|T':1/rho(W[0],Jp),'R|B':1/rho(W[3],Jp),'T|L':1/rho(W[1],Jm),'B|L':1/rho(W[2],Jm),'T|B':(1/rho(Jm,Jp) if rho(Jm,Jp)<1e9 else 0.)}
    dp={'R|T':p[0]-p[1],'R|B':p[0]-p[3],'T|L':p[1]-p[2],'B|L':p[3]-p[2],'T|B':p[1]-p[3]}
    print(x); print('  |dp| ',{a:round(abs(b),6) for a,b in dp.items()}); print('  curv ',{a:round(b,6) for a,b in k.items()})
print('== (B) closed form leg curvature at b=0: k(s)=2 s sin(g)/(1-2 s cos g+s^2)')
for s in (0.05,0.08,SSTAR,0.15,0.2):
    g=gamma(s); kk=2*s*sin(g)/(1-2*s*cos(g)+s*s); p,d,J=press((s,0,0)); print(' s=%.4f k(s)=%.6f  p_R-p_T=%.6f'%(s,kk,p[0]-p[1]))
print('== (C) 1-D: f(s), e0(s), L(s) at b=0')
S=np.linspace(0.04,0.21,341); a,L=H(S,0*S,0*S); f=a[0]; e0=f-Q
print(' f decreasing:',np.all(np.diff(f)<0),' f(0.04..0.21)=',f[0],f[-1])
kk=lambda s:2*s*sin(gamma(s))/(1-2*s*cos(gamma(s))+s*s)
print(' k(s) increasing:',np.all(np.diff(kk(S))>0),' k range',kk(S).min(),kk(S).max())
m=S>SSTAR
print(' kappa0 = sup_{s>s*} (L*-L(s))/|e0| =',((LSTAR-L[m])/np.abs(e0[m])).max(),' bound 2*k(s_hi)=',2*kk(S[-1]))
m2=S<SSTAR
print(' s<s*: min (L-L*) =',(L[m2]-LSTAR).min(),'(>=0 expected)')
print(' dL/ds = 2 k f'' check at s=0.15:',(H(0.15+1e-6,0,0)[1]-H(0.15-1e-6,0,0)[1])/2e-6, 2*kk(0.15)*(H(0.15+1e-6,0,0)[0][0]-H(0.15-1e-6,0,0)[0][0])/2e-6)
