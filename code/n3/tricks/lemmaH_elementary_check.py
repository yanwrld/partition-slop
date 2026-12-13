"""Numerical sanity check (not a proof) of the elementary Lemma H':
a connected open C in Q, area b<=1/2:  P(C;int Q) >= min(sqrt(pi b),1), with the case split
 trace in <=2 adjacent sides -> sqrt(pi b) (Lemma C);  trace has positive length on two opposite sides -> >=1 (projection argument).
Random unions of disks/rectangles + hill climbing on the ratio P/bound."""
import random, math
from shapely.geometry import box, Point, LineString
from shapely.ops import unary_union
Q = box(0,0,1,1); QB = Q.boundary
def shape(par):
    parts=[]
    for kind,x,y,w,h in par:
        parts.append(Point(x,y).buffer(w,quad_segs=24) if kind==0 else box(x-w,y-h,x+w,y+h))
    return unary_union(parts).intersection(Q)
def comps(g):
    return list(g.geoms) if g.geom_type=='MultiPolygon' else ([g] if g.geom_type=='Polygon' else [])
def stats(poly):
    b=poly.area
    onside=poly.boundary.intersection(QB).length
    P=poly.boundary.length-onside
    # which sides carry positive length
    sides=[LineString([(0,0),(0,1)]),LineString([(1,0),(1,1)]),LineString([(0,0),(1,0)]),LineString([(0,1),(1,1)])]
    t=[poly.boundary.intersection(s.buffer(1e-9)).length>1e-6 for s in sides]
    return b,P,t
def case(t):
    L,R,B,T=t
    if (L and R) or (B and T): return 'opposite'
    return 'adjacent<=2'
worst={'opposite':9,'adjacent<=2':9}; rng=random.Random(1)
def rnd(): return (rng.randint(0,1),rng.random(),rng.random(),rng.uniform(.02,.5),rng.uniform(.02,.5))
for trial in range(4000):
    n=rng.randint(1,4); par=[rnd() for _ in range(n)]
    def score(par):
        bestr=9
        for c in comps(shape(par)):
            b,P,t=stats(c)
            if b>0.5 or b<1e-3: continue
            r=P/min(math.sqrt(math.pi*b),1.0)
            bestr=min(bestr,r)
            k=case(t); worst[k]=min(worst[k],r)
        return bestr
    s=score(par)
    for it in range(25):  # hill climb
        q=[(k,x+rng.gauss(0,.03),y+rng.gauss(0,.03),max(.01,w+rng.gauss(0,.03)),max(.01,h+rng.gauss(0,.03))) for k,x,y,w,h in par]
        s2=score(q)
        if s2<s: par,s=q,s2
print("min P/min(sqrt(pi b),1) over cells found, by trace type:",worst)
