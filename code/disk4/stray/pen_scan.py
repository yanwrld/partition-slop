import numpy as np, sys, pickle, os
from kfun import Kx
q=np.pi/4; Ls=3.9457029672671857
TH=np.linspace(0,2*np.pi,601)
AS=np.linspace(0,np.pi,401)
fn='kx_grid.pkl'
if os.path.exists(fn): G=pickle.load(open(fn,'rb'))
else:
    G=np.array([[Kx(t,a) if a>0 else 0.0 for t in TH] for a in AS]); pickle.dump(G,open(fn,'wb'))
dA=AS[1]-AS[0]
def Mvec(lam): return (G+lam*TH[None,:]).min(axis=1)
iq=int(round(q/dA))  # nearest grid area to q
for lam in [0.3,0.4,0.5]:
  Mv=Mvec(lam); Mq=np.interp(q,AS,Mv); need=2*Ls-(4*Mq-2*np.pi*lam)
  for mu in [2.0,2.5,3.0]:
    for nu in [-2.0,-1.6,-1.3,-1.0]:
      x=AS-q
      u=(Mv+nu*x+mu*abs(x)-Mq); k=np.min(u[abs(x)>0.02]/abs(x[abs(x)>0.02]))
      # W(T): region area A=AS[j], stray T=AS[k]<=A
      W={}
      for T in [0.05,0.07,0.1,0.2,0.4,0.8,1.2,2.0]:
          kT=int(round(T/dA)); best=1e9
          for j in range(kT,len(AS)):
              v=Mv[j-kT]+Mv[kT]+nu*(AS[j]-q)+mu*abs(AS[j]-q)-Mq
              best=min(best,v)
          W[T]=round(best,3)
      print(f'lam {lam} mu {mu} nu {nu} need {need:.3f} kappa {k:.3f} W {W}')
