import numpy as np
from hfloat import *
n=61
rb=0.11
s=np.linspace(0.04,0.21,n); u=np.linspace(0,rb,n); v=np.linspace(0,rb,n)
S,U,V=np.meshgrid(s,u,v,indexing='ij')
ok=(U**2+V**2<=rb**2)
h=1e-6
def part(f,which):
    d=[0,0,0]; d[which]=h
    return (f(S+d[0],U+d[1],V+d[2])-f(S-d[0],U-d[1],V-d[2]))/(2*h)
def ev(s_,u_,v_):
    a,L=H(s_,u_,v_); return (0.5*(a[0]+a[2])-Q), 0.5*(a[0]-a[2]), 0.5*(a[1]-a[3]), L
E=lambda *x: ev(*x)[0]; D1=lambda *x: ev(*x)[1]; D2=lambda *x: ev(*x)[2]; LL=lambda *x: ev(*x)[3]
def rng(name,f,w):
    g=part(f,w)[ok]; print('%-10s min %.4f max %.4f'%(name,g.min(),g.max()))
for nm,f in (('e',E),('d1',D1),('d2',D2),('L',LL)):
    for w,wn in enumerate('suv'): rng('d%s/d%s'%(nm,wn),f,w)
g=part(E,1); idx=np.unravel_index(np.argmax(np.where(ok,np.abs(g),0)),g.shape); print(idx, s[idx[0]],u[idx[1]],v[idx[2]],g[idx])
print(ev(s[idx[0]],u[idx[1]]+1e-6,v[idx[2]]),ev(s[idx[0]],u[idx[1]]-1e-6,v[idx[2]]))
