import numpy as np
from hfloat import *
n=121
s=np.linspace(0,0.4,n); u=np.linspace(0,0.65,n); v=np.linspace(0,0.65,n)
S,U,V=np.meshgrid(s,u,v,indexing='ij')
a,L=H(S,U,V)
D=0.5*np.sum(np.abs(a-Q),axis=0)
win=np.all((a>=W1)&(a<=W2),axis=0)&(U**2+V**2<=0.65**2)
dx=np.maximum.reduce([np.abs(S-SSTAR),U,V])
m=win&(dx>1e-3)
print('min Delta/|x-x*|inf',(D[m]/dx[m]).min(), 'at', np.unravel_index(np.argmin(np.where(m,D/np.maximum(dx,1e-9),9)),D.shape))
print('max |L-L*|/|x-x*|inf',(np.abs(L-LSTAR)[m]/dx[m]).max())
print('min (L-L*)/|x-x*|inf',((L-LSTAR)[m]/dx[m]).min())
# gradient of L
h=1e-5
gs=(H(S+h,U,V)[1]-H(S-h,U,V)[1])/(2*h); gu=(H(S,U+h,V)[1]-H(S,U-h,V)[1])/(2*h); gv=(H(S,U,V+h)[1]-H(S,U,V-h)[1])/(2*h)
for nm,g in (('dL/ds',gs),('dL/du',gu),('dL/dv',gv)):
    print(nm,g[win].min(),g[win].max())
print('Lambda',sum(np.abs(g[win]).max() for g in (gs,gu,gv)))
