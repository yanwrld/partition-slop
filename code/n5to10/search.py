import numpy as np,pd,net,sys,pickle,time,warnings
warnings.filterwarnings("ignore")
from multiprocessing import Pool
def lloyd(S,k):
    w=None
    for _ in range(k):
        w,C,r=pd.equal_area(S,w)
        S=np.array([centroid(P) for P in C])
    return S
def centroid(P):
    x,y=P[:,0],P[:,1]; cr=x*np.roll(y,-1)-np.roll(x,-1)*y; A=cr.sum()/2
    return np.array([((x+np.roll(x,-1))*cr).sum(),((y+np.roll(y,-1))*cr).sum()])/(6*A)
def sig(N,z):
    V,th=N.unpack(z); out=[]
    for i,cy in enumerate(N.cyc):
        ni=len(N.cellE[i]); nb=len(cy)-ni
        out.append((ni,sum(1 for k in cy if N.kind[k]=='C'),nb))
    return tuple(sorted(out))
def run(args):
    n,seed=args; rng=np.random.default_rng(seed)
    mode=seed%3
    S=rng.random((n,2))*0.98+0.01
    if mode==1: S=lloyd(S,int(rng.integers(3,12)))
    if mode==2: S=lloyd(S,int(rng.integers(1,4)))
    try:
        w,C,r=pd.equal_area(S)
        N=net.Net(C); R=net.optimize_fast(N)
        R2=net.optimize_fast(N,R.x)
        z=R2.x; A=np.abs(N.areas(z)-1/n).max()
        return dict(n=n,seed=seed,L=N.length(z),aerr=A,ok=bool(net.valid(N,z)) and A<1e-9,me=N.minedge(z),sig=sig(N,z),z=z,C=C)
    except Exception as e:
        return dict(n=n,seed=seed,L=np.inf,err=repr(e))
if __name__=='__main__':
    n=int(sys.argv[1]); M=int(sys.argv[2]); off=int(sys.argv[3]) if len(sys.argv)>3 else 0
    t=time.time()
    with Pool(4) as p: res=p.map(run,[(n,off+s) for s in range(M)],chunksize=1)
    pickle.dump(res,open(f'runs/n{n}_{off}.pkl','wb'))
    good=sorted([r for r in res if r.get('ok')],key=lambda r:r['L'])
    print('n',n,'time',time.time()-t,'ok',len(good),'/',M)
    seen=[]
    for r in good:
        if any(abs(r['L']-s)<1e-7 for s in seen): continue
        seen.append(r['L']); print('%.10f me=%.4f'%(r['L'],r['me']),r['sig'],r['seed'])
        if len(seen)>=8: break
