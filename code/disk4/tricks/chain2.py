import numpy as np
from hfloat import *
rb=0.11; sig=0.63
worst=9; maxratio=1; cnt=0
for s in np.linspace(0.04,0.21,35):
    a0,L0=H(s,0,0)
    for u in np.linspace(0,rb,17):
        for v in np.linspace(0,rb,17):
            if u*u+v*v>rb*rb or (u==0 and v==0): continue
            taus=np.linspace(0,1,41)
            A=np.array([H(s,t*u,t*v)[0] for t in taus]); a=A[-1]
            TV=np.abs(np.diff(A,axis=0)).sum(); net=np.abs(a-a0).sum()
            maxratio=max(maxratio,TV/net)
            L=H(s,u,v)[1]
            Delta=0.5*np.abs(a-Q).sum()
            Qv=L0-sig/2*TV+MU*Delta-LSTAR   # uses true TV
            if Qv<worst: worst=Qv; wx=(s,u,v)
            cnt+=1
print(cnt,'max TV/net',maxratio,'min Q with true TV',worst,wx)
