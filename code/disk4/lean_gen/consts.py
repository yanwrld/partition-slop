from common import *
lam = mpf(9)/20
beta = acos(-lam)
k=25
bl=fl(beta,k); bu=bl+1
s0=sqrt(1-lam**2)
sl=fl(s0,k); su=sl+1
print("bl",bl,"bu",bu)
print("sl",sl,"su",su)
