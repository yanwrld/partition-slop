from ivq import *
import sys, json
mp.dps=120
sstar=mpf('0.12201015667671759164398812269422407047213005980')
k=20
s1=F(int(floor(sstar*mpf(10)**k)),10**k); s2=s1+F(1,10**k)
print(s1,s2)
res={}
for name,S in [('s1',Iv(s1,s1)),('s2',Iv(s2,s2)),('S',Iv(s1,s2))]:
    cert,Area,Len=build(S,14)
    res[name]=(cert,Area,Len)
    print(name,'Area',float(Area.lo-mpf(pi)/4 ) if False else '', 'width',float(Area.hi-Area.lo),'Len',float(Len.lo),float(Len.hi), 'width',float(Len.hi-Len.lo))
    print('  area-pi/4 lo',mpf(Area.lo.numerator)/Area.lo.denominator-pi/4,'hi',mpf(Area.hi.numerator)/Area.hi.denominator-pi/4)
json.dump({n:{'cert':{kk:(str(v) if isinstance(v,F) else v) for kk,v in c.items()},'Len':[str(L.lo),str(L.hi)],'Area':[str(A.lo),str(A.hi)]} for n,(c,A,L) in res.items()},open('cert.json','w'))
