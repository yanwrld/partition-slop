"""Check: da_i/du = 4/(1-r^2) Re M_i, da_i/dv = 4/(1-r^2) Im M_i, M_i = int_{R_i} z dA, and dL = sum p_i da_i."""
import numpy as np
from hfloat import *
def pts(s,u,v):
    g=gamma(s); cg,sg=cos(g),sin(g)
    th=[theta(cg,sg,g,u,v),theta(-cg,sg,pi-g,u,v),theta(-cg,-sg,g+pi,u,v),theta(cg,-sg,2*pi-g,u,v)]
    W=[complex(cos(t),sin(t)) for t in th]
    Jp=complex(*mob(s,u,v)); Jm=complex(*mob(-s,u,v))
    return th,W,Jp,Jm
def arc_geod(z1,z2,n=400):
    # circle orthogonal to unit circle through z1,z2: center c, |c|^2=1+rho^2
    A=np.array([[z1.real,z1.imag],[z2.real,z2.imag]])*2
    rhs=np.array([abs(z1)**2+1,abs(z2)**2+1])
    if abs(np.linalg.det(A))<1e-12:
        t=np.linspace(0,1,n); return z1+(z2-z1)*t
    c=complex(*np.linalg.solve(A,rhs)); rho=np.sqrt(abs(c)**2-1)
    a1=np.angle(z1-c); a2=np.angle(z2-c); d=(a2-a1+pi)%(2*pi)-pi
    t=np.linspace(0,1,n); return c+rho*np.exp(1j*(a1+d*t))
def circ(t1,t2,n=400):
    t=np.linspace(t1,t2,n); return np.exp(1j*t)
def moment(path):
    # closed polyline ccw: int z dA : x: 1/2 oint x^2 dy ; y: -1/2 oint y^2 dx
    x=path.real;y=path.imag
    dx=np.diff(x);dy=np.diff(y);xm=(x[1:]+x[:-1])/2;ym=(y[1:]+y[:-1])/2
    return complex(0.5*np.sum(xm**2*dy), -0.5*np.sum(ym**2*dx))
def regions(s,u,v):
    th,W,Jp,Jm=pts(s,u,v)
    th0=th[3]-2*pi
    cat=np.concatenate
    R=cat([circ(th0,th[0]),arc_geod(W[0],Jp),arc_geod(Jp,W[3])])
    T=cat([circ(th[0],th[1]),arc_geod(W[1],Jm),arc_geod(Jm,Jp),arc_geod(Jp,W[0])])
    Lf=cat([circ(th[1],th[2]),arc_geod(W[2],Jm),arc_geod(Jm,W[1])])
    B=cat([circ(th[2],th[3]),arc_geod(W[3],Jp),arc_geod(Jp,Jm),arc_geod(Jm,W[2])])
    return [moment(P) for P in (R,T,Lf,B)]
if __name__=='__main__':
    for x in [(SSTAR,0,0),(0.09,0.05,0.03)]:
        s,u,v=x; M=regions(*x); h=1e-6
        a0,L0=H(*x)
        du=(H(s,u+h,v)[0]-H(s,u-h,v)[0])/(2*h); dv=(H(s,u,v+h)[0]-H(s,u,v-h)[0])/(2*h)
        r2=u*u+v*v
        print(x,'sum M',sum(M))
        print(' du fd',du); print(' du mom',[4/(1-r2)*m.real for m in M])
        print(' dv fd',dv); print(' dv mom',[4/(1-r2)*m.imag for m in M])
