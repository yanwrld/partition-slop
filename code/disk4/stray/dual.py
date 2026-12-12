import numpy as np
from scipy.optimize import minimize_scalar
from kfun import Kx, capI
Ls = 3.9457029672671857; q = np.pi/4
TH = np.linspace(0, 2*np.pi, 4001)
def m(x, lam):
    v = np.array([Kx(t, x) for t in TH]) - lam*TH
    return v.min()
for lam in [0.2,0.25,0.3,0.35,0.4]:
    print(lam, 2*np.pi*lam + 4*m(q, lam), ' (Phi equal = 7.30273)')
