"""Rigorous check (Arb) of the unequal-area bounds for every layout except the main one.
Areas x_i = 1/4 + delta_i with |delta_i| <= A, sum delta_i = 0, sum|delta_i| <= 2A.
Claim: every case bound >= P0 - LAM * sum|delta_i|  (all role assignments)."""
import itertools, time, math
from flint import arb, ctx
ctx.prec=80
import verify as V
PI=V.PI; P0=V.P0
A=arb('0.1384'); Af=math.nextafter(0.1384, math.inf)  # float above 0.1384, so the boxes cover the domain
LAM=arb('0.79')
def lo(x): return x.lower()
def mx(*a):
    b=lo(a[0])
    for t in a[1:]:
        if lo(t)>b: b=lo(t)
    return b
def mn(*a):
    b=lo(a[0])
    for t in a[1:]:
        if lo(t)<b: b=lo(t)
    return b
ONE=arb(1)
def cor(x): return (PI*x).sqrt()
def side(x): return (2*PI*x).sqrt()
def G(x): return mn(cor(x),ONE)
def F(x): return mn(cor(x),cor(1-x),ONE)
def bk(k,x): return [side(x),cor(x),ONE,cor(1-x),side(1-x)][k]
pats=[p for p in itertools.product(range(5),repeat=4) if sum(p)==4 and p!=(1,1,1,1)]
perms=list(itertools.permutations(range(4)))
def case_lb(x):
    """lower bound of min over all cases/roles of the bound on L"""
    best=None
    def upd(v):
        nonlocal best
        v=lo(v)
        if best is None or v<best: best=v
    for perm in perms:
        a,b,c,d=[x[i] for i in perm]
        # Lemma G with unequal areas: P(R) >= min(F(x_R), F(smallest other area))
        # (W is a union of other regions with area w, min_other <= w <= 1 - x_R, and
        #  F(w) >= min(F(min_other), F(x_R)); taking min over all F(o) is weaker, still valid.)
        def Gp(y,others):
            return mn(F(y),*[F(o) for o in others])
        # one island (or one-point trace) a: two valid bounds, take the larger.
        # (i) 2L = sum of region perimeters.  (ii) merge a into the neighbour j with the
        # longest shared wall (>= P(a)/3 >= 2cor(a)/3); the rest is a connected 3-split.
        b1=(2*cor(a)+Gp(b,[a,c,d])+Gp(c,[a,b,d])+Gp(d,[a,b,c]))/2
        def L3(y):   # lower bound for a connected 3-split with no island, areas y[0..2]
            # either every trace is one arc (2L3 >= sum F), or one region R has two
            # trace arcs and the other two are cut off by walls on dR (L3 >= F + F).
            f=[F(t) for t in y]
            return mn((f[0]+f[1]+f[2])/2, f[0]+f[1], f[0]+f[2], f[1]+f[2])
        b2=mn(L3([a+b,c,d]),L3([b,a+c,d]),L3([b,c,a+d]))+2*cor(a)/3
        upd(mx(b1,b2))
        upd(2*cor(a+b)); upd(2*cor(a+b+c))         # two / three islands
        upd(F(a)+F(b)+F(c))                        # three cross-walls, star
        upd(F(a)+F(d)+F(a+b))                      # three cross-walls, path
        upd(F(d)+(F(a)+F(b)+F(c+d))/2)             # Y + cross-wall
    for (k1,k3,k2,k4) in pats:
        for perm in perms:
            x1,x3,x2,x4=[x[i] for i in perm]
            P1,P2,P3,P4=bk(k1,x1),bk(k2,x2),bk(k3,x3),bk(k4,x4)
            upd(mx(P1+P2,(P1+P2+P3+P4)/2))         # H (R1,R2 without the cross segment)
            # X with cyclic order (R1,R3,R2,R4): opposite pairs (R1,R2),(R3,R4)
            upd(mx(P1+P2,P3+P4))
    return best
def run():
    stack=[[(-Af,Af)]*3]; n=0; worst=10.0; t0=time.time(); skipped=0
    while stack:
        b=stack.pop(); n+=1
        d=[V.iv(*t) for t in b]; d4=-(d[0]+d[1]+d[2]); d.append(d4)
        if lo(abs(d4))>A or lo(sum(abs(t) for t in d))>2*A: skipped+=1; continue
        x=[arb('0.25')+t for t in d]
        l1=sum(lo(abs(t)) for t in d)
        val=case_lb(x)-P0+LAM*l1
        if val>0: worst=min(worst,float(val)); continue
        i=max(range(3),key=lambda k:b[k][1]-b[k][0]); a_,c_=b[i]; mid=(a_+c_)/2
        if c_-a_<1e-6: print('stuck',b,float(val)); return False
        b1=list(b); b2=list(b); b1[i]=(a_,mid); b2[i]=(mid,c_); stack+= [b1,b2]
    print('boxes',n,'infeasible skipped',skipped,'smallest margin',worst,'time',round(time.time()-t0))
    return True
if __name__=='__main__': print('RESULT',run())
