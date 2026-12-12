"""Curved-wall network in the unit square: vertices + circular arcs, equal-area cells.
Edge (u,v) with half-angle th: th>0 means the arc bulges to the RIGHT of u->v.
Cell area = shoelace(vertex cycle) + sum s*seg, s=+1 if the cell (CCW) runs u->v."""
import numpy as np
from scipy.optimize import minimize

def onside(p,tol=1e-9):
    s=[]
    if abs(p[0])<tol: s.append('L')
    if abs(p[0]-1)<tol: s.append('R')
    if abs(p[1])<tol: s.append('B')
    if abs(p[1]-1)<tol: s.append('T')
    return s

class Net:
    def __init__(self, C, tol=1e-7):
        V=[]; cyc=[]
        def vid(p):
            for k,q in enumerate(V):
                if np.linalg.norm(p-q)<tol: return k
            V.append(p.copy()); return len(V)-1
        for P in C:
            c=[vid(p) for p in P]
            c2=[x for k,x in enumerate(c) if x!=c[k-1]]
            cyc.append(c2)
        self.n=len(C); self.V0=np.array(V)
        self.kind=[]   # 'I' interior, 'B' boundary(side), 'C' corner
        for p in V:
            s=onside(p,1e-7)
            self.kind.append('C' if len(s)>=2 else ('B'+s[0] if s else 'I'))
        # edges
        cnt={}
        for i,c in enumerate(cyc):
            for k in range(len(c)):
                u,v=c[k],c[(k+1)%len(c)]
                cnt.setdefault(frozenset((u,v)),[]).append((i,u,v))
        self.E=[]; self.Eleft=[]; self.Eright=[]
        for key,lst in cnt.items():
            if len(lst)==2:
                (i,u,v),(j,_,_)=lst
                self.E.append((u,v)); self.Eleft.append(i); self.Eright.append(j)  # cell i runs u->v (CCW => i on left)
            elif len(lst)>2: raise ValueError('bad edge')
        self.cyc=cyc
        self.iv=[k for k,t in enumerate(self.kind) if t=='I']
        self.bv=[k for k,t in enumerate(self.kind) if t[0]=='B']
        self.ne=len(self.E)
        # orientation table for cell areas
        eidx={(u,v):(e,1) for e,(u,v) in enumerate(self.E)}
        eidx.update({(v,u):(e,-1) for e,(u,v) in enumerate(self.E)})
        self.cellE=[[eidx[(c[k],c[(k+1)%len(c)])] for k in range(len(c)) if (c[k],c[(k+1)%len(c)]) in eidx] for c in cyc]
        self.Ea=np.array([u for u,v in self.E]); self.Eb=np.array([v for u,v in self.E])
    def x0(self):
        z=[self.V0[k] for k in self.iv]
        z=list(np.ravel(z))+[self.V0[k][1] if self.kind[k][1] in 'LR' else self.V0[k][0] for k in self.bv]
        return np.array(z+[0.0]*self.ne)
    def nvar(self): return 2*len(self.iv)+len(self.bv)
    def verts(self,z):
        V=self.V0.copy() if not hasattr(z,'dtype') or z.dtype!=object else np.array(self.V0,dtype=object)
        ni=len(self.iv)
        for a,k in enumerate(self.iv): V[k]=z[2*a],z[2*a+1]
        for a,k in enumerate(self.bv):
            t=z[2*ni+a]; s=self.kind[k][1]
            V[k]={'L':(0,t),'R':(1,t),'B':(t,0),'T':(t,1)}[s]
        return V
    def unpack(self,z):
        return self.verts(z), z[self.nvar():]
    def geom(self,z):
        V,th=self.unpack(z)
        d=V[self.Eb]-V[self.Ea]; c=np.hypot(d[:,0],d[:,1])
        s=np.sin(th); small=np.abs(th)<1e-4
        g=np.where(small,1+th**2/6,th/np.where(small,1,s))
        h=np.where(small,th/6+th**3/30*0, (th-s*np.cos(th))/(4*np.where(small,1,s)**2))
        # exact series for h: theta/6 + theta^3/90*... keep small threshold tiny
        return V,th,c,c*g,c*c*h
    def length(self,z): return self.geom(z)[3].sum()
    def areas(self,z):
        V,th,c,L,seg=self.geom(z); A=[]
        for i,cy in enumerate(self.cyc):
            P=V[cy]; x,y=P[:,0],P[:,1]
            a=0.5*np.sum(x*np.roll(y,-1)-np.roll(x,-1)*y)
            for e,sg in self.cellE[i]: a+=sg*seg[e]
            A.append(a)
        return np.array(A)
    def optimize(self,z=None,iters=500,ftol=1e-13):
        z=self.x0() if z is None else z; n=self.n
        cons={'type':'eq','fun':lambda z:self.areas(z)[:-1]-1.0/n}
        bnd=[(-0.05,1.05)]*(2*len(self.iv))+[(0,1)]*len(self.bv)+[(-2.8,2.8)]*self.ne
        r=minimize(self.length,z,method='SLSQP',constraints=[cons],bounds=bnd,options={'maxiter':iters,'ftol':ftol})
        return r
    def minedge(self,z): return self.geom(z)[2].min()

def arcpts(P,Q,th,m=24):
    """points along arc from P to Q bulging right of P->Q by half-angle th"""
    d=Q-P; c=np.hypot(*d); t=np.linspace(0,1,m)
    if abs(th)<1e-9: return P+t[:,None]*d
    R=c/(2*np.sin(th)); r=np.array([d[1],-d[0]])/c
    O=(P+Q)/2-r*R*np.cos(th); a0=np.arctan2(P[1]-O[1],P[0]-O[0]); rad=np.hypot(*(P-O))
    ang=a0+2*th*t
    return O+rad*np.c_[np.cos(ang),np.sin(ang)]

def cellpolys(N,z,m=24):
    V,th=N.unpack(z); out=[]
    for i,cy in enumerate(N.cyc):
        pts=[]
        for k in range(len(cy)):
            u,v=cy[k],cy[(k+1)%len(cy)]
            e=[(e,s) for e,s in N.cellE[i] if (N.E[e]==(u,v) and s==1) or (N.E[e]==(v,u) and s==-1)]
            if e:
                e,s=e[0]
                seg=arcpts(V[u],V[v],th[e]*s,m)
            else: seg=np.array([V[u],V[v]])
            pts.append(seg[:-1])
        out.append(np.vstack(pts))
    return out

def valid(N,z,tol=1e-6):
    from shapely.geometry import Polygon
    from shapely.ops import unary_union
    P=[Polygon(p) for p in cellpolys(N,z,64)]
    if not all(p.is_valid for p in P): return False
    if abs(unary_union(P).area-1)>1e-3: return False
    for p in P:
        if not p.buffer(-1e-9).within(Polygon([(0,0),(1,0),(1,1),(0,1)]).buffer(1e-6)): return False
    return True

def _gh(th):
    s=np.sin(th); c=np.cos(th); sm=np.abs(th)<1e-4; ss=np.where(sm,1.0,s)
    g=np.where(sm,1+th**2/6,th/ss); gp=np.where(sm,th/3,(ss-th*c)/ss**2)
    Nn=th-s*c
    h=np.where(sm,th/6+th**3/45,Nn/(4*ss**2)); hp=np.where(sm,1/6+th**2/15,0.5-Nn*c/(2*ss**3))
    return g,gp,h,hp

def _vmap(N):
    """for each vertex: (var index for x or -1, var index for y or -1)"""
    m=np.full((len(N.V0),2),-1); ni=len(N.iv)
    for a,k in enumerate(N.iv): m[k]=(2*a,2*a+1)
    for a,k in enumerate(N.bv):
        if N.kind[k][1] in 'LR': m[k,1]=2*ni+a
        else: m[k,0]=2*ni+a
    return m

def fast(N):
    vm=_vmap(N); nv=N.nvar(); ne=N.ne; n=N.n
    Ea,Eb=N.Ea,N.Eb
    def scatter(G):  # G: (nV,2) -> (nv,)
        out=np.zeros(nv)
        for j in range(2):
            mask=vm[:,j]>=0; np.add.at(out,vm[mask,j],G[mask,j])
        return out
    def L(z):
        V,th=N.unpack(z); d=V[Eb]-V[Ea]; c=np.hypot(d[:,0],d[:,1]); g,gp,h,hp=_gh(th)
        return (c*g).sum()
    def dL(z):
        V,th=N.unpack(z); d=V[Eb]-V[Ea]; c=np.hypot(d[:,0],d[:,1]); g,gp,h,hp=_gh(th)
        G=np.zeros((len(N.V0),2)); u=(g/c)[:,None]*d
        np.add.at(G,Eb,u); np.add.at(G,Ea,-u)
        return np.r_[scatter(G),c*gp]
    cyc=[np.array(c) for c in N.cyc]
    ce=[(np.array([e for e,s in l],int),np.array([s for e,s in l],float)) for l in N.cellE]
    def A(z):
        V,th=N.unpack(z); d=V[Eb]-V[Ea]; c2=(d**2).sum(1); g,gp,h,hp=_gh(th); seg=c2*h
        out=np.empty(n)
        for i in range(n):
            P=V[cyc[i]]; x,y=P[:,0],P[:,1]
            out[i]=0.5*np.sum(x*np.roll(y,-1)-np.roll(x,-1)*y)+(ce[i][1]*seg[ce[i][0]]).sum()
        return out
    def dA(z):
        V,th=N.unpack(z); d=V[Eb]-V[Ea]; c2=(d**2).sum(1); g,gp,h,hp=_gh(th)
        J=np.zeros((n,nv+ne))
        for i in range(n):
            cy=cyc[i]; P=V[cy]; x,y=P[:,0],P[:,1]
            G=np.zeros((len(N.V0),2))
            np.add.at(G[:,0],cy,0.5*(np.roll(y,-1)-np.roll(y,1)))
            np.add.at(G[:,1],cy,0.5*(np.roll(x,1)-np.roll(x,-1)))
            es,ss=ce[i]
            if len(es):
                u=(2*h[es]*ss)[:,None]*d[es]
                np.add.at(G,Eb[es],u); np.add.at(G,Ea[es],-u)
                J[i,nv+es]+=ss*c2[es]*hp[es]
            J[i,:nv]=scatter(G)
        return J
    return L,dL,A,dA

def optimize_fast(N,z=None,iters=2000,ftol=1e-15):
    from scipy.optimize import minimize
    L,dL,A,dA=fast(N); n=N.n
    z=N.x0() if z is None else z
    cons={'type':'eq','fun':lambda z:A(z)[:-1]-1.0/n,'jac':lambda z:dA(z)[:-1]}
    bnd=[(-0.05,1.05)]*(2*len(N.iv))+[(0,1)]*len(N.bv)+[(-2.8,2.8)]*N.ne
    return minimize(L,z,jac=dL,method='SLSQP',constraints=[cons],bounds=bnd,options={'maxiter':iters,'ftol':ftol})
