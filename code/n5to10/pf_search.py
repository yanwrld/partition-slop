"""Phase-field starts -> centroids -> equal-area power diagram -> exact arc optimization."""
import numpy as np,pf,pd,net,search,sys,pickle,warnings
warnings.filterwarnings('ignore')
from multiprocessing import Pool
def one(args):
    n,seed=args
    U,Lpf=pf.run(n,M=80,seed=seed,steps=1200)
    lab=U.argmax(0); M=lab.shape[0]; g=(np.arange(M)+0.5)/M; X,Y=np.meshgrid(g,g,indexing='ij')
    S=np.array([[X[lab==i].mean(),Y[lab==i].mean()] for i in range(n)])
    out=[]
    for k in [0,2]:
        try:
            S2=search.lloyd(S,k) if k else S
            w,C,r=pd.equal_area(S2); N=net.Net(C); R=net.optimize_fast(N); R=net.optimize_fast(N,R.x)
            z=R.x; A=np.abs(N.areas(z)-1/n).max()
            out.append(dict(n=n,seed=seed,Lpf=Lpf,L=N.length(z),ok=bool(net.valid(N,z)) and A<1e-9,me=N.minedge(z),sig=search.sig(N,z),z=z,C=C))
        except Exception as e: pass
    return out
if __name__=='__main__':
    n=int(sys.argv[1]); M=int(sys.argv[2])
    with Pool(4) as p: res=sum(p.map(one,[(n,s) for s in range(M)],chunksize=1),[])
    pickle.dump(res,open(f'runs/pf_n{n}.pkl','wb'))
    good=sorted([r for r in res if r['ok']],key=lambda r:r['L']); seen=[]
    print('n',n,'phase-field starts',M,'ok',len(good))
    for r in good:
        if any(abs(r['L']-s)<1e-7 for s in seen): continue
        seen.append(r['L']); print('%.10f Lpf=%.4f'%(r['L'],r['Lpf']),r['sig'])
        if len(seen)>=5: break
