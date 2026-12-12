"""Independent topology discovery: multiphase Modica-Mortola phase field (Oudet-style)
on an M x M grid, Neumann boundary, equal-mass constraint. L_interior ~ (3/2)*E_eps."""
import numpy as np
from scipy.fft import dctn, idctn

def simplex_proj(U):
    # project each pixel vector (axis 0) onto probability simplex
    n=U.shape[0]; X=U.reshape(n,-1).T
    S=-np.sort(-X,axis=1); css=np.cumsum(S,1)-1; k=np.arange(1,n+1)
    cond=S-css/k>0; r=n-1-np.argmax(cond[:,::-1],axis=1)
    tau=css[np.arange(len(X)),r]/(r+1)
    return np.maximum(X-tau[:,None],0).T.reshape(U.shape)

def project(U,target,it=30):
    for _ in range(it):
        U=simplex_proj(U)
        m=U.mean(axis=(1,2)); U=U+(target-m)[:,None,None]
    return simplex_proj(U)

def energy(U,eps,h):
    gx=np.diff(U,axis=1)/h; gy=np.diff(U,axis=2)/h
    return (eps*((gx**2).sum()+(gy**2).sum())+ (U**2*(1-U)**2).sum()/eps)*h*h

def run(n,M=128,seed=0,steps=3000,eps=None,tau=None):
    rng=np.random.default_rng(seed); h=1.0/M; eps=eps or 2.0*h; tau=tau or 0.5*eps
    # random init: Voronoi labels of random points, smoothed by noise
    S=rng.random((n,2)); g=(np.arange(M)+0.5)*h; X,Y=np.meshgrid(g,g,indexing='ij')
    lab=np.argmin((X[None]-S[:,0,None,None])**2+(Y[None]-S[:,1,None,None])**2,axis=0)
    U=np.stack([(lab==i).astype(float) for i in range(n)])+0.3*rng.random((n,M,M))
    U=project(U,1.0/n)
    k=np.pi*np.arange(M); lam=-(k[:,None]**2+k[None,:]**2)  # Laplacian eigenvalues on [0,1] Neumann
    den=1-tau*eps*lam*2   # dE/du = -2 eps Lap u + W'/eps
    for s in range(steps):
        Wp=2*U*(1-U)*(1-2*U)
        R=U-tau*Wp/eps
        U=np.stack([idctn(dctn(R[i],norm='ortho')/den,norm='ortho') for i in range(n)])
        U=project(U,1.0/n,10)
    return U,1.5*energy(U,eps,h)
