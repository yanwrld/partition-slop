"""Exact equilibrium equations for a curved network, solved to high precision.
Unknowns: free vertex coords, edge half-angles th, pressures p_0..p_{n-2} (p_{n-1}=0).
Equations: areas=1/n (n-1), curvature 2 sin(th)/c = p_left-p_right (one per edge),
force balance at interior vertices (2 each), zero tangential force at side vertices (1 each)."""
import numpy as np, math, mpmath as mp

class Lib:  # scalar math backend
    def __init__(s,m): s.sin=m.sin; s.cos=m.cos; s.sqrt=m.sqrt
F64=Lib(math); MP=Lib(mp)

def verts(N,z,lib):
    V=[[float(a),float(b)] if lib is F64 else [mp.mpf(a),mp.mpf(b)] for a,b in N.V0]
    ni=len(N.iv)
    for a,k in enumerate(N.iv): V[k]=[z[2*a],z[2*a+1]]
    for a,k in enumerate(N.bv):
        t=z[2*ni+a]; s=N.kind[k][1]
        V[k]={'L':[0*t,t],'R':[0*t+1,t],'B':[t,0*t],'T':[t,0*t+1]}[s]
    return V

def seg(c,th,lib):
    if abs(th)<1e-30: return 0*th
    s=lib.sin(th); return c*c*(th-s*lib.cos(th))/(4*s*s)

def resid(N,y,lib):
    nv=N.nvar(); ne=N.ne; n=N.n
    z=y[:nv]; th=y[nv:nv+ne]; p=list(y[nv+ne:])+[0*y[0]]
    V=verts(N,z,lib); R=[]
    E=N.E; c=[]; d=[]
    for (u,v) in E:
        dx=V[v][0]-V[u][0]; dy=V[v][1]-V[u][1]; cc=lib.sqrt(dx*dx+dy*dy); c.append(cc); d.append((dx/cc,dy/cc))
    # areas
    for i in range(n-1):
        cy=N.cyc[i]; a=0*y[0]
        for k in range(len(cy)):
            P=V[cy[k]]; Q=V[cy[(k+1)%len(cy)]]; a+=(P[0]*Q[1]-Q[0]*P[1])/2
        for e,sg in N.cellE[i]: a+=sg*seg(c[e],th[e],lib)
        R.append(a-mp.mpf(1)/n if lib is MP else a-1.0/n)
    # curvature
    for e in range(ne):
        R.append(2*lib.sin(th[e])/c[e]-(p[N.Eleft[e]]-p[N.Eright[e]]))
    # forces
    F={k:[0*y[0],0*y[0]] for k in range(len(V))}
    for e,(u,v) in enumerate(E):
        dx,dy=d[e]; t=th[e]; cs=lib.cos(t); sn=lib.sin(t)
        # at u: rotate d by -t ; at v: rotate -d by +t
        F[u][0]+=dx*cs+dy*sn; F[u][1]+=-dx*sn+dy*cs
        F[v][0]+=-dx*cs+dy*sn; F[v][1]+=-dx*sn-dy*cs
    for k in N.iv: R+= F[k]
    for k in N.bv: R.append(F[k][1] if N.kind[k][1] in 'LR' else F[k][0])
    return R

def pressures_ls(N,z):
    """least-squares pressures from SLSQP solution (to start Newton)"""
    nv=N.nvar(); th=z[nv:]; V=N.verts(z[:nv] if False else z)
    V,_=N.unpack(z); d=V[N.Eb]-V[N.Ea]; c=np.hypot(d[:,0],d[:,1])
    A=np.zeros((N.ne,N.n)); 
    for e in range(N.ne): A[e,N.Eleft[e]]+=1; A[e,N.Eright[e]]-=1
    k=2*np.sin(th)/c
    p=np.linalg.lstsq(A[:,:-1],k,rcond=None)[0]
    return p, np.abs(A[:,:-1]@p-k).max()

def newton64(N,y,it=30):
    y=np.array(y,float)
    for _ in range(it):
        r=np.array(resid(N,y,F64)); 
        if np.abs(r).max()<1e-14: break
        h=1e-7; J=np.empty((len(r),len(y)))
        for j in range(len(y)):
            yp=y.copy(); yp[j]+=h; ym=y.copy(); ym[j]-=h
            J[:,j]=(np.array(resid(N,yp,F64))-np.array(resid(N,ym,F64)))/(2*h)
        y=y-np.linalg.solve(J,r)
    return y,J,np.abs(np.array(resid(N,y,F64))).max()

def newton_mp(N,y,J,dps=40,it=12):
    mp.mp.dps=dps; Ji=np.linalg.inv(J)
    Y=[mp.mpf(float(v)) for v in y]
    for _ in range(it):
        r=resid(N,Y,MP); m=max(abs(x) for x in r)
        if m<mp.mpf(10)**(-dps+5): break
        rf=np.array([float(x) for x in r]); # correction with approx inverse in extended way
        # use mp for accuracy: delta = Ji @ r computed in mp
        Y=[Y[i]-mp.fsum(mp.mpf(float(Ji[i,j]))*r[j] for j in range(len(r))) for i in range(len(Y))]
    return Y,max(abs(x) for x in resid(N,Y,MP))

def length_mp(N,Y):
    nv=N.nvar(); z=Y[:nv]; th=Y[nv:nv+N.ne]; V=verts(N,z,MP); L=mp.mpf(0)
    for e,(u,v) in enumerate(N.E):
        c=mp.sqrt((V[v][0]-V[u][0])**2+(V[v][1]-V[u][1])**2); t=th[e]
        L+= c if abs(t)<mp.mpf(10)**(-mp.mp.dps) else c*t/mp.sin(t)
    return L

def angles(N,z):
    """junction angles (deg) at interior vertices and wall-side angles at side vertices"""
    V,th=N.unpack(z); out_i=[]; out_b=[]
    tang={k:[] for k in range(len(V))}
    for e,(u,v) in enumerate(N.E):
        d=(V[v]-V[u]); d=d/np.hypot(*d); t=th[e]
        rot=lambda w,a: np.array([w[0]*np.cos(a)-w[1]*np.sin(a),w[0]*np.sin(a)+w[1]*np.cos(a)])
        tang[u].append(rot(d,-t)); tang[v].append(rot(-d,t))
    for k in N.iv:
        T=tang[k]; a=sorted(np.degrees(np.arctan2(w[1],w[0]))%360 for w in T)
        out_i.append([ (a[(i+1)%len(a)]-a[i])%360 for i in range(len(a))])
    for k in N.bv:
        for w in tang[k]:
            nrm={'L':(1,0),'R':(-1,0),'B':(0,1),'T':(0,-1)}[N.kind[k][1]]
            out_b.append(np.degrees(np.arccos(np.clip(w@np.array(nrm),-1,1))))
    return out_i,out_b
