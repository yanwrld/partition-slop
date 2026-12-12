# numeric Hessian of Phi near candidate (exploration)
import numpy as np, sys
import os; sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from relax import Phi, Lstar, yJ
v0=np.array([.5,yJ,0.]); e=1e-4
H=np.zeros((3,3))
for i in range(3):
  for j in range(3):
    ei=np.eye(3)[i]*e; ej=np.eye(3)[j]*e
    H[i,j]=(Phi(v0+ei+ej)-Phi(v0+ei-ej)-Phi(v0-ei+ej)+Phi(v0-ei-ej))/(4*e*e)
print(H); print(np.linalg.eigvalsh(H))
# how far does PD persist
for d in [0.02,0.05,0.1,0.15,0.2]:
  mins=[]
  for t in range(200):
    v=v0+np.random.uniform(-d,d,3)
    Hl=np.zeros((3,3))
    for i in range(3):
      for j in range(3):
        ei=np.eye(3)[i]*e; ej=np.eye(3)[j]*e
        Hl[i,j]=(Phi(v+ei+ej)-Phi(v+ei-ej)-Phi(v-ei+ej)+Phi(v-ei-ej))/(4*e*e)
    mins.append(np.linalg.eigvalsh(Hl)[0])
  print(d,min(mins))
