"""Equal-area power diagrams clipped to the unit square (topology generator)."""
import numpy as np
SQ = np.array([[0,0],[1,0],[1,1],[0,1]],float)

def clip(P, a, b):
    out=[]; m=len(P)
    if m==0: return P
    for k in range(m):
        p=P[k]; q=P[(k+1)%m]
        fp=a@p-b; fq=a@q-b
        if fp<=0: out.append(p)
        if fp*fq<0:
            t=fp/(fp-fq); out.append(p+t*(q-p))
    return np.array(out) if out else np.zeros((0,2))

def area(P):
    if len(P)<3: return 0.0
    x,y=P[:,0],P[:,1]
    return 0.5*np.sum(x*np.roll(y,-1)-np.roll(x,-1)*y)

def cells(S, w):
    n=len(S); C=[]
    for i in range(n):
        P=SQ.copy()
        for j in range(n):
            if j==i: continue
            a=2*(S[j]-S[i]); b=S[j]@S[j]-S[i]@S[i]-w[j]+w[i]
            P=clip(P,a,b)
            if len(P)==0: break
        C.append(P)
    return C

def shared(S, w, C):
    n=len(S); L=np.zeros((n,n))
    for i in range(n):
        P=C[i]; m=len(P)
        for j in range(n):
            if j==i or m<2: continue
            a=2*(S[j]-S[i]); b=S[j]@S[j]-S[i]@S[i]-w[j]+w[i]; na=np.linalg.norm(a)
            for k in range(m):
                p=P[k]; q=P[(k+1)%m]
                if abs(a@p-b)<1e-10*na+1e-12 and abs(a@q-b)<1e-10*na+1e-12:
                    L[i,j]+=np.linalg.norm(q-p)
    return L

def equal_area(S, w=None, tol=1e-13, it=200):
    n=len(S); w=np.zeros(n) if w is None else w.copy(); t=np.full(n,1.0/n)
    C=cells(S,w); A=np.array([area(P) for P in C]); r=np.abs(A-t).max()
    for _ in range(it):
        if r<tol: break
        L=shared(S,w,C); D=np.linalg.norm(S[:,None]-S[None],axis=2)+np.eye(n)
        H=-L/(2*D); np.fill_diagonal(H,0); H[np.diag_indices(n)]=-H.sum(1)
        try: dw=np.zeros(n); dw[:-1]=np.linalg.solve(H[:-1,:-1],(t-A)[:-1])
        except np.linalg.LinAlgError: dw=np.zeros(n); dw[:-1]=np.linalg.lstsq(H[:-1,:-1],(t-A)[:-1],rcond=None)[0]
        s=1.0
        while s>1e-8:
            w2=w+s*dw; C2=cells(S,w2); A2=np.array([area(P) for P in C2])
            r2=np.abs(A2-t).max()
            if A2.min()>0.5*min(A.min(),1/n)*0 + 1e-6 and r2<(1-s/2)*r: break
            s/=2
        w,C,A,r=w2,C2,A2,r2
    return w,C,r

def perim(C):
    return (sum(np.sum(np.linalg.norm(np.roll(P,-1,0)-P,axis=1)) for P in C)-4)/2
