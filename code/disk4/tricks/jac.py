import numpy as np
from hfloat import *
def jac(x,h=1e-6):
    x=np.array(x,float); Ja=np.zeros((4,3)); gL=np.zeros(3)
    for j in range(3):
        e=np.zeros(3); e[j]=h
        ap,Lp=H(*(x+e)); am,Lm=H(*(x-e))
        Ja[:,j]=(ap-am)/(2*h); gL[j]=(Lp-Lm)/(2*h)
    return Ja,gL
def press(x):
    Ja,gL=jac(x)
    # L(x) differential = p . da, with p defined up to constant; solve with p4=0 -> use 3 areas R,T,L (drop B)
    # da_B = -(da_R+da_T+da_L).  dL = sum_{i<3} (p_i-p_B) da_i
    M=Ja[:3,:]
    pp=np.linalg.solve(M.T,gL)       # M^T pp = gL
    p=np.array([pp[0],pp[1],pp[2],0.0])
    return p,np.linalg.det(M),Ja
if __name__=='__main__':
    x=[SSTAR,0,0]; p,d,Ja=press(x); print(p,d); print(Ja)
    n=41
    best=[]
    s=np.linspace(0.02,0.4,n); u=np.linspace(0,0.65,n); v=np.linspace(0,0.65,n)
    mx=0;mind=9;
    for si in s:
      for ui in u:
        for vi in v:
          if ui*ui+vi*vi>0.65**2: continue
          a,L=H(si,ui,vi)
          if not np.all((a>=W1)&(a<=W2)): continue
          p,d,Ja=press((si,ui,vi))
          sp=p.max()-p.min()
          mx=max(mx,sp); mind=min(abs(d),mind) if True else 0
          best.append((sp,d,si,ui,vi))
    print('window pts',len(best),'max spread',mx)
    ds=[b[1] for b in best]; print('det range',min(ds),max(ds))
    print(max(best)[:5])
