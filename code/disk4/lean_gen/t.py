from common import *
lam=mpf(9)/20; beta=acos(-lam)
t=pi-mpf(13)/200
for e in ['0.1','0.05','0.02','0.01']:
    print(e, tau(beta,pi-mpf(e)), t, tau(beta,pi-mpf(e))>t)
print(tau(beta,mpf(2)))
