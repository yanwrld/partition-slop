import numpy as np
from hfloat import *
n=161
s=np.linspace(0,0.4,n); u=np.linspace(0,0.65,n); v=np.linspace(0,0.65,n)
S,U,V=np.meshgrid(s,u,v,indexing='ij')
a,L=H(S,U,V)
D=0.5*np.sum(np.abs(a-Q),axis=0)
win=np.all((a>=W1)&(a<=W2),axis=0)&(U**2+V**2<=0.65**2)
F=L+MU*D
print('window pts',win.sum(), 'of', win.size)
Fw=np.where(win,F-LSTAR,np.inf)
i=np.unravel_index(np.argmin(Fw),Fw.shape); print('min F-L*',Fw[i],s[i[0]],u[i[1]],v[i[2]])
# ratio (L-L*)/D
r=np.where(win&(D>1e-3),(L-LSTAR)/D,np.inf)
i=np.unravel_index(np.argmin(r),r.shape); print('min (L-L*)/D',r[i],s[i[0]],u[i[1]],v[i[2]], a[:,i[0],i[1],i[2]])
# L-L* min over window
Lw=np.where(win,L-LSTAR,np.inf); i=np.unravel_index(np.argmin(Lw),Lw.shape); print('min L-L*',Lw[i],s[i[0]],u[i[1]],v[i[2]],D[i])
# range of s in window
print('s range in window',S[win].min(),S[win].max(),'|b| max',np.sqrt(U**2+V**2)[win].max())
