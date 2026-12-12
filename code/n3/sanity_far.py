# Cross-check (not part of the proof): certified lower bounds never exceed sampled values of Phi.
import sys, numpy as np
import os; sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import cert_far as C
from relax import Phi
rng=np.random.default_rng(1); bad=0; worst=1e9
for t in range(400):
    x0=rng.uniform(0,.5); y0=rng.uniform(0,1); b0=rng.uniform(-1.1,1.1)
    w=10**rng.uniform(-3,-0.7)
    box=(x0,min(x0+w,.5),y0,min(y0+w,1),b0,min(b0+w,1.1))
    lb=C.direct_lb(box); m=C.mv_lb(box)
    L=max(float(lb.mid()), float(m.mid()) if m is not None else -9)
    vals=[Phi([rng.uniform(box[0],box[1]),rng.uniform(box[2],box[3]),rng.uniform(box[4],box[5])]) for _ in range(30)]
    vals+= [Phi([a,b,c]) for a in box[:2] for b in box[2:4] for c in box[4:6]]
    gap=min(vals)-L; worst=min(worst,gap)
    if gap< -1e-9: bad+=1; print('BAD',box,L,min(vals))
print('bad',bad,'smallest (sample min - bound)',worst)
# target raised: must fail near the candidate
C.LSTAR = C.LSTAR + C.arb('0.02')
r,f=C.run(0.05, maxdepth=22)
print('with L*+0.02: failures', len(f))
