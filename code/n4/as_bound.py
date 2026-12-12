"""Rigorous bound on the total area A_S of non-largest components (Arb).
If L <= P0 and each cell C has wall length >= sqrt(pi*|C|), then sum_i h(s_i) <= 2P0 - 2 sqrt(pi),
where s_i = area of region i outside its largest component and
 h(s) = sqrt(pi)*max( sqrt(1/4-s)+sqrt(s) [s<=1/8],  1/(4 sqrt(1/4-s)) ) - sqrt(pi)/2.
We check h(s) >= c*s on [0,1/4) with c = 8 h(1/8), hence A_S <= (2P0-2sqrt(pi))/c."""
from flint import arb, ctx
ctx.prec=80
import verify as V
PI=V.PI; P0=V.P0; sq=PI.sqrt()
def h_lo(a,b):   # lower bound of h on [a,b] (as arb lower endpoint)
    s=V.iv(a,b); vals=[]
    if b<=0.125: vals.append(((arb(0.25)-s).sqrt()+s.sqrt())*sq)
    if b<0.25: vals.append(sq/(4*(arb(0.25)-s).sqrt()))
    v=max(x.lower() for x in vals)
    return v - sq/2
c = 8*((arb(0.25)-arb(0.125)).sqrt()*2*sq - sq/2)/1   # 8*h(1/8)
c = 8*(2*arb(0.125).sqrt()*sq - sq/2)
cl=c.lower()
# h concave on [0,1/8] with h(0)=0 => h(s)>=c s there (exact argument); check [1/8,1/4) numerically-rigorously
ok=True; n=0
a=0.125; N=200000; step=(0.25-0.125)/N
for i in range(N-1):           # up to 1/4 - step; last piece handled below
    lo_,hi_=0.125+i*step,0.125+(i+1)*step
    if not (h_lo(lo_,hi_) >= cl*arb(hi_)): ok=False; print('fail',lo_,hi_); break
    n+=1
# last piece [1/4-step,1/4): h >= sqrt(pi)/(4 sqrt(step)) - sqrt(pi)/2 which is huge
last = sq/(4*arb(step).sqrt()) - sq/2
ok = ok and (last >= cl*arb(0.25))
B = 2*P0 - 2*sq
AS = B/c
print('c =',c,' budget =',B,' A_S <=',AS.upper(),' pieces',n,' OK',ok)
