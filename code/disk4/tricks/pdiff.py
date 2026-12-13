"""Pressure differences from Poisson arc angles: p_X-p_Y = cot(Theta'_X/2), Theta' = int_arc P_r. Check vs jac.press; spreads/P_e,P_1,P_2."""
import numpy as np
from hfloat import *
from jac import press
def poisson_arc(a,b,r,phi):
    K=(1+r)/(1-r)
    F=lambda t: 2*np.arctan(K*np.tan((t-phi)/2))
    # unwrap: integrate length b-a (<2pi) using continuous branch
    n=int(np.floor((b-phi+np.pi)/(2*np.pi)))-int(np.floor((a-phi+np.pi)/(2*np.pi)))
    return F(b)-F(a)+2*np.pi*n
def geo(s):
    rho=(1-s*s)/(np.sqrt(3)*s); psi=-np.arctan((1-s*s)/(np.sqrt(3)*(1+s*s)))
    return np.arctan(rho)+psi, psi-np.arctan(rho)   # g, g'
def P3(s,u,v):
    r=np.hypot(u,v); phi=np.arctan2(v,u)
    g,gp=geo(s); c=lambda a,b:1/np.tan(poisson_arc(a,b,r,phi)/2)
    pRT=c(gp,g); pRB=c(-g,-gp); pLT=c(np.pi-g,np.pi-gp); pLB=c(np.pi+gp,np.pi+g); pTB=c(0,np.pi)
    Pe=pRT+pLB; P1=pRT-pLT; P2=pTB
    return Pe,P1,P2,(pRT,pRB,pLT,pLB,pTB)
if __name__=='__main__':
    for x in [(0.09,0.05,0.03),(0.17,0.08,0.02),(0.06,0.02,0.09),(SSTAR,0.0,0.0)]:
        p,d,J=press(x); Pe,P1,P2,w=P3(*x)
        print(x,'direct',p[0]+p[2]-p[1]-p[3],p[0]-p[2],p[1]-p[3],' arcs',Pe,P1,P2)
