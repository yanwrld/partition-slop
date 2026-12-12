"""Local convexity check, centered (mean-value) form for each Hessian entry:
   e(X) is enclosed by e(c) + e_p(X)(P-c_p) + e_q(X)(Q-c_q).  Entries e are the closed-form
   second derivatives of beta (see local3.py); their gradients are taken symbolically."""
import sys, sympy as sp
from flint import arb, ctx
ctx.prec=80
import verify as V
from local3 import SIG
p,q,Rs,us,s=sp.symbols('p q R u s')
k=1/Rs+s*(p+q-2*us)
tp=sp.asin(k*p); tq=sp.asin(k*q)
D=lambda t: t-sp.sin(t)*sp.cos(t)
Bpp=-k*sp.tan(tp); Bqq=-k*sp.tan(tq); Bpq=-k
Bpk=-q-p*sp.tan(tp); Bqk=-p-q*sp.tan(tq)
Bkk=(D(tp)+D(tq))/k**3-(p*sp.sin(tp)**2/sp.cos(tp)+q*sp.sin(tq)**2/sp.cos(tq))/k**2
E=[Bpp+2*s*Bpk+s*s*Bkk, Bpq+s*(Bpk+Bqk)+s*s*Bkk, Bqq+2*s*Bqk+s*s*Bkk]
mods=[{'asin':lambda z: z.asin(),'sqrt':lambda z: z.sqrt(),'sin':lambda z:z.sin(),'cos':lambda z:z.cos(),'tan':lambda z:z.tan()}]
args=(p,q,Rs,us,s)
fE=[sp.lambdify(args,e,modules=mods) for e in E]
fG=[[sp.lambdify(args,sp.diff(e,v),modules=mods) for v in (p,q)] for e in E]
def enclose(i,P,Q,pc,qc,cst):
    val=fE[i](pc,qc,*cst)
    return val+fG[i][0](P,Q,*cst)*(P-pc)+fG[i][1](P,Q,*cst)*(Q-qc)
def check(delta,kk):
    sA=arb(SIG); cst=(V.R,V.u,sA); worst=1e9
    for i in range(kk):
        for j in range(kk):
            lo=-delta+2*delta*i/kk; hi=-delta+2*delta*(i+1)/kk
            lo2=-delta+2*delta*j/kk; hi2=-delta+2*delta*(j+1)/kk
            pc=V.u+arb((lo+hi)/2); qc=V.u+arb((lo2+hi2)/2)
            P=V.u+V.iv(lo,hi); Q=V.u+V.iv(lo2,hi2)
            kb=1/V.R+sA*(P+Q-2*V.u); S=1-4*P*Q
            assert kb>0 and S>0 and kb*P<1 and kb*Q<1 and kb*kb*S<V.PI/2   # r=1/kappa admissible on box
            a,b,c=[enclose(t,P,Q,pc,qc,cst) for t in range(3)]
            det=a*c-b*b
            if not (a>0 and det>0): return False,(i,j,a,b,c,det)
            worst=min(worst,float(det.lower()))
    return True,worst
if __name__=='__main__':
    d=float(sys.argv[1]); kk=int(sys.argv[2])
    print('rigorous',d,kk,check(d,kk),flush=True)

def check_adaptive(delta,kk,maxdepth=12):
    sA=arb(SIG); cst=(V.R,V.u,sA); worst=1e9; nbox=0; deepest=0
    stack=[]
    for i in range(kk):
        for j in range(kk):
            stack.append((-delta+2*delta*i/kk,-delta+2*delta*(i+1)/kk,-delta+2*delta*j/kk,-delta+2*delta*(j+1)/kk,0))
    while stack:
        lo,hi,lo2,hi2,dep=stack.pop(); nbox+=1
        pc=V.u+arb((lo+hi)/2); qc=V.u+arb((lo2+hi2)/2)
        P=V.u+V.iv(lo,hi); Q=V.u+V.iv(lo2,hi2)
        kb=1/V.R+sA*(P+Q-2*V.u); S=1-4*P*Q
        assert kb>0 and S>0 and kb*P<1 and kb*Q<1 and kb*kb*S<V.PI/2
        a,b,c=[enclose(t,P,Q,pc,qc,cst) for t in range(3)]
        det=a*c-b*b
        if a>0 and det>0:
            worst=min(worst,float(det.lower())); continue
        if dep>=maxdepth: return False,(lo,hi,lo2,hi2,a,b,c,det)
        deepest=max(deepest,dep+1)
        m1=(lo+hi)/2; m2=(lo2+hi2)/2
        for (x0,x1) in ((lo,m1),(m1,hi)):
            for (y0,y1) in ((lo2,m2),(m2,hi2)):
                stack.append((x0,x1,y0,y1,dep+1))
    return True,dict(boxes=nbox,deepest=deepest,min_det_lower=worst)
