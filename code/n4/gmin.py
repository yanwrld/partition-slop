from F import *
import numpy as np
rng=np.random.default_rng(1)
res=[]
for k in range(60):
    x0=rng.uniform(0,1,4)
    r=minimize(G,x0,method='Nelder-Mead',options={'xatol':1e-9,'fatol':1e-12,'maxiter':4000})
    x=np.clip(r.x,0,1); res.append((G(x),tuple(np.round(x,5))))
res.sort()
for v in res[:8]: print(v)
print('worst',res[-1])
