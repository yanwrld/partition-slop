from fractions import Fraction as F
from math import factorial
from mpmath import mp, mpf, atan, floor, ceil, pi
mp.dps = 120
class Iv:
    def __init__(s, lo, hi): s.lo=F(lo); s.hi=F(hi)
    def __add__(a,b): return Iv(a.lo+b.lo, a.hi+b.hi)
    def __sub__(a,b): return Iv(a.lo-b.hi, a.hi-b.lo)
    def __mul__(a,b):
        p=[a.lo*b.lo,a.lo*b.hi,a.hi*b.lo,a.hi*b.hi]
        return Iv(min(p),max(p))
    def inv(a): return Iv(1/a.hi, 1/a.lo)
    def __truediv__(a,b): return a*b.inv()
    def sq(a): return a*a
    def __repr__(s): return "[%s,%s]"%(float(s.lo),float(s.hi))
def pt(q): return Iv(q,q)
def sinIv(r,n):
    r=F(r)
    p=sum((-1)**k*r**(2*k+1)/factorial(2*k+1) for k in range(n))
    e=r**(2*n+1)/factorial(2*n+1)
    return Iv(p-e,p+e)
def cosIv(r,n):
    r=F(r)
    p=sum((-1)**k*r**(2*k)/factorial(2*k) for k in range(n+1))
    e=r**(2*n+2)/factorial(2*n+2)
    return Iv(p-e,p+e)
def sinR(I,n):
    m=(I.lo+I.hi)/2; w=(I.hi-I.lo)/2
    s=sinIv(m,n); return Iv(s.lo-w,s.hi+w)
def cosR(I,n):
    m=(I.lo+I.hi)/2; w=(I.hi-I.lo)/2
    s=cosIv(m,n); return Iv(s.lo-w,s.hi+w)
def tofrac(x,k):  # mpf -> floor / ceil at k digits
    return None
def atan_lo(x,k): 
    v=atan(mpf(x.numerator)/mpf(x.denominator)); return F(int(floor(v*mpf(10)**k)),10**k)
def atan_hi(x,k):
    v=atan(mpf(x.numerator)/mpf(x.denominator)); return F(int(ceil(v*mpf(10)**k)),10**k)
from mpmath import sqrt as msqrt
def sqrt_lo(x,k):
    v=msqrt(mpf(x.numerator)/mpf(x.denominator)); return F(int(floor(v*mpf(10)**k)),10**k)
def sqrt_hi(x,k):
    v=msqrt(mpf(x.numerator)/mpf(x.denominator)); return F(int(ceil(v*mpf(10)**k)),10**k)
R3=Iv(F(1732050807568877293527446341505,10**30),F(1732050807568877293527446341506,10**30))
def hfIv(X,S,C): return (X-S*C)/(pt(4)*S.sq())
def gfIv(X,S): return X/S
K=25
def build(S, n=14):
    X1=(R3/pt(2))/(pt(F(1,2))+S)
    X2=(S*(R3/pt(2)))/(pt(1)+S/pt(2))
    a1=(atan_lo(X1.lo,K),atan_hi(X1.hi,K))
    a2=(atan_lo(X2.lo,K),atan_hi(X2.hi,K))
    G=Iv(a1[0],a1[1])-Iv(a2[0],a2[1])
    Sg=sinR(G,n); Cg=cosR(G,n)
    C2=(pt(1)-pt(2)*(S*Cg))+S.sq()
    X3=(S*Sg)/(pt(1)-S*Cg)
    b=(atan_lo(X3.lo,K),atan_hi(X3.hi,K))
    B=Iv(*b)
    SB=sinR(B,n); CB=cosR(B,n)
    c=(sqrt_lo(C2.lo,K),sqrt_hi(C2.hi,K))
    Area=(G-S*Sg)+pt(2)*(C2*hfIv(B,SB,CB))
    Len=((pt(4)*Iv(*c))*gfIv(B,SB))+pt(2)*S
    cert=dict(a1l=a1[0],a1h=a1[1],a2l=a2[0],a2h=a2[1],bl=b[0],bh=b[1],cl=c[0],ch=c[1],n=n)
    return cert, Area, Len
