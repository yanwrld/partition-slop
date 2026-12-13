import numpy as np
from hfloat import *
n=161
s=np.linspace(0.005,0.4,n); u=np.linspace(0,0.65,n); v=np.linspace(0,0.65,n)
S,U,V=np.meshgrid(s,u,v,indexing='ij')
a,L=H(S,U,V)
D=0.5*np.sum(np.abs(a-Q),axis=0)
ok=(U**2+V**2<=0.65**2)
F=L+MU*D-LSTAR
d=np.maximum.reduce([np.abs(S-SSTAR),U,V])
Fw=np.where(ok&(d>0.003),F,9)
i=np.unravel_index(np.argmin(Fw),Fw.shape); print('min F-L* excluding nbhd',Fw[i],s[i[0]],u[i[1]],v[i[2]],a[:,i[0],i[1],i[2]])
r=np.where(ok&(D>1e-3),(L-LSTAR)/np.maximum(D,1e-9),9)
i=np.unravel_index(np.argmin(r),r.shape);print('min (L-L*)/D',r[i],s[i[0]],u[i[1]],v[i[2]],a[:,i[0],i[1],i[2]])
print('frac F<0', (ok&(F<0)).sum())
for ss in (0.005,0.02,0.05):
    print(ss, a[:, 0 if ss==0.005 else int((ss-0.005)/0.395*(n-1)),0,0])
