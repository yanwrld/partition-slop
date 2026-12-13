import numpy as np, sys
from hfloat import *
def run(slo,shi,rb,n=41):
    s=np.linspace(slo,shi,n); u=np.linspace(0,rb,n); v=np.linspace(0,rb,n)
    S,U,V=np.meshgrid(s,u,v,indexing='ij'); ok=(U**2+V**2<=rb**2)
    h=1e-6
    def ev(s_,u_,v_):
        a,L=H(s_,u_,v_); return (0.5*(a[0]+a[2])-Q), 0.5*(a[0]-a[2]), 0.5*(a[1]-a[3]), L
    def part(k,w):
        d=[0,0,0]; d[w]=h
        return ((ev(S+d[0],U+d[1],V+d[2])[k]-ev(S-d[0],U-d[1],V-d[2])[k])/(2*h))[ok]
    r={}
    r['c1']=part(1,1).min(); r['c2']=part(2,2).min()
    r['e_u']=np.abs(part(0,1)).max(); r['e_v']=np.abs(part(0,2)).max()
    r['e_s_max']=part(0,0).max()   # most negative? want <0
    r['d1v']=np.abs(part(1,2)).max(); r['d2u']=np.abs(part(2,1)).max()
    r['Lu']=np.abs(part(3,1)).max(); r['Lv']=np.abs(part(3,2)).max()
    return r
for args in [(0.04,0.21,0.11),(0.02,0.3,0.2),(0.01,0.4,0.3),(0.01,0.4,0.65)]:
    print(args,{k:round(float(x),3) for k,x in run(*args).items()})
