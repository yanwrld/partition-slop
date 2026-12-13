"""New reduction: dL/dtau = e' P_e + d1' P_1 + d2' P_2 (exact). Constants on D=[slo,shi]x[0,ru]x[0,rv] and resulting coefficients (float, numerical)."""
import numpy as np, sys
from hfloat import *
from pdiff import P3
def consts(slo,shi,ru,rv,n=21,h=1e-6):
    s=np.linspace(slo,shi,2*n); u=np.linspace(0,ru,n); v=np.linspace(0,rv,n)
    S,U,V=np.meshgrid(s,u,v,indexing='ij')
    def ev(a,b,c):
        A,L=H(a,b,c); return 0.5*(A[0]+A[2])-Q, 0.5*(A[0]-A[2]), 0.5*(A[1]-A[3])
    def part(k,w):
        d=[0,0,0]; d[w]=h
        return (ev(S+d[0],U+d[1],V+d[2])[k]-ev(S-d[0],U-d[1],V-d[2])[k])/(2*h)
    R={}
    R['c1']=part(1,1).min(); R['c2']=part(2,2).min()
    R['Eu']=np.abs(part(0,1)).max(); R['Ev']=np.abs(part(0,2)).max()
    R['D1u']=np.abs(part(1,1)).max(); R['D1v']=np.abs(part(1,2)).max()
    R['D2u']=np.abs(part(2,1)).max(); R['D2v']=np.abs(part(2,2)).max()
    pe=np.zeros(S.shape);p1=pe.copy();p2=pe.copy()
    for i in range(S.shape[0]):
      for j in range(S.shape[1]):
        for k in range(S.shape[2]):
          if U[i,j,k]==0 and V[i,j,k]==0: continue
          a,b,c,_=P3(S[i,j,k],U[i,j,k],V[i,j,k]); pe[i,j,k]=abs(a);p1[i,j,k]=abs(b);p2[i,j,k]=abs(c)
    R['Pe']=pe.max();R['P1']=p1.max();R['P2']=p2.max()
    return R
def coeffs(R,mu=2.2,kap=0.76):
    out=[]
    for th in np.arange(0.18,0.6,0.02):
        if 2*mu*th<kap: continue
        cu=mu*(1-th)*R['c1']-2*mu*th*R['Eu']-R['Pe']*R['Eu']-R['P1']*R['D1u']-R['P2']*R['D2u']
        cv=mu*(1-th)*R['c2']-2*mu*th*R['Ev']-R['Pe']*R['Ev']-R['P1']*R['D1v']-R['P2']*R['D2v']
        out.append((min(cu,cv),th,cu,cv))
    return max(out)
if __name__=='__main__':
    for (slo,shi,ru,rv) in [(0.04,0.21,0.11,0.11),(0.04,0.21,0.15,0.15),(0.02,0.25,0.2,0.2),(0.02,0.30,0.25,0.25)]:
        R=consts(slo,shi,ru,rv); print((slo,shi,ru,rv),{k:round(float(x),3) for k,x in R.items()}); print('  best (min coeff, theta, cu, cv)',coeffs(R,kap=2*np.sqrt(3)*shi/(1-shi**2)))
