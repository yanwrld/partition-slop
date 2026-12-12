"""Collect all runs, polish the best distinct layouts to 30 digits, check angles, draw pictures."""
import numpy as np,pickle,glob,json,net,kkt,mpmath as mp,warnings,sys
warnings.filterwarnings('ignore')
import matplotlib; matplotlib.use('Agg'); import matplotlib.pyplot as plt
LIT={4:11.951,5:14.539,6:16.999,7:19.263,8:21.490,9:23.703,10:26.025}  # Cox & Flikkema 2010, Table 1 (incl. boundary, unit-area cells)
def load(n):
    R=[]
    for f in glob.glob(f'runs/n{n}_*.pkl')+glob.glob(f'runs/pf_n{n}.pkl'):
        R+=[dict(r,src='pf' if 'pf_' in f else 'random') for r in pickle.load(open(f,'rb')) if r.get('ok') and r.get('me',0)>1e-4 and len(r['C'])==n]
    return sorted(R,key=lambda r:r['L'])
def draw(ax,N,z,title):
    P=net.cellpolys(N,z,60)
    cols=plt.cm.tab10(np.arange(N.n)%10)
    for i,p in enumerate(P): ax.fill(p[:,0],p[:,1],color=cols[i],alpha=0.35,lw=0)
    V,th=N.unpack(z)
    for e,(u,v) in enumerate(N.E):
        a=net.arcpts(V[u],V[v],th[e],60); ax.plot(a[:,0],a[:,1],'k',lw=1.6)
    ax.plot([0,1,1,0,0],[0,0,1,1,0],'k',lw=2.2)
    ax.set_aspect('equal'); ax.axis('off'); ax.set_title(title,fontsize=10)
def symmetry(N,z):
    V,th=N.unpack(z); pts=np.vstack([net.arcpts(V[u],V[v],th[e],7) for e,(u,v) in enumerate(N.E)])
    G={'id':lambda p:p,'rot90':lambda p:np.c_[1-p[:,1],p[:,0]],'rot180':lambda p:1-p,'rot270':lambda p:np.c_[p[:,1],1-p[:,0]],
       'flip_x':lambda p:np.c_[1-p[:,0],p[:,1]],'flip_y':lambda p:np.c_[p[:,0],1-p[:,1]],'diag':lambda p:p[:,::-1],'antidiag':lambda p:1-p[:,::-1]}
    keep=[]
    for k,g in G.items():
        q=g(pts); d=np.sqrt(((q[:,None]-pts[None])**2).sum(2)).min(1).max()
        if d<1e-7: keep.append(k)
    return keep
out={}
for n in range(5,11):
    R=load(n); dist=[]
    for r in R:
        if all(abs(r['L']-d['L'])>1e-7 for d in dist): dist.append(r)
        if len(dist)>=4: break
    hits=[sum(1 for r in R if abs(r['L']-d['L'])<1e-7) for d in dist]
    res=[]
    for d,h in zip(dist,hits):
        N=net.Net(d['C']); z=d['z']; p,_=kkt.pressures_ls(N,z)
        y,J,r64=kkt.newton64(N,np.r_[z,p]); Y,rmp=kkt.newton_mp(N,y,J,dps=40)
        L=kkt.length_mp(N,Y); zz=y[:N.nvar()+N.ne]
        ai,ab=kkt.angles(N,zz)
        dev_i=max(abs(a-120) for v in ai for a in v) if ai else 0; dev_b=max(ab) if ab else 0
        res.append(dict(L=mp.nstr(L,32),L_float=float(L),hits=h,src=d['src'],sig=str(d['sig']),
            interior_junctions=len(N.iv),side_junctions=len(N.bv),walls=N.ne,
            symmetries=symmetry(N,zz),max_dev_from_120deg=dev_i,max_dev_from_90deg=dev_b,resid=float(rmp),N=N,z=zz))
    E=(res[0]['L_float']+4)*np.sqrt(n)
    out[n]=dict(best=res[0]['L'],E_cox_units=E,lit=LIT[n],layouts=[{k:v for k,v in r.items() if k not in('N','z')} for r in res],total_ok_runs=len(R))
    fig,axs=plt.subplots(1,len(res),figsize=(3.2*len(res),3.5))
    for ax,r,k in zip(np.atleast_1d(axs),res,range(9)):
        draw(ax,r['N'],r['z'],('best ' if k==0 else f'#{k+1} ')+'%.10f'%r['L_float'])
    fig.suptitle(f'{n} equal areas: least total wall length (unit square)',fontsize=12); fig.tight_layout()
    fig.savefig(f'n{n}.png',dpi=130); plt.close(fig)
    fig,ax=plt.subplots(figsize=(5,5)); draw(ax,res[0]['N'],res[0]['z'],f'n = {n}:  L = {res[0]["L"][:16]}'); fig.savefig(f'n{n}_best.png',dpi=160); plt.close(fig)
    pickle.dump([(r['N'].__dict__,r['z']) for r in res],open(f'n{n}_layouts.pkl','wb'))
    print(n,res[0]['L'],'hits',hits,'E',E,'lit',LIT[n],'dev',res[0]['max_dev_from_120deg'],res[0]['max_dev_from_90deg'],'resid',res[0]['resid'],res[0]['symmetries'],[r['L'][:14] for r in res])
json.dump(out,open('results.json','w'),indent=1,default=str)
