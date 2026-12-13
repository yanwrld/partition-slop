from common import *
from mpmath import atan, sqrt
r3=sqrt(3)
def gam(s): return atan((r3/2)/(mpf(1)/2+s)) - atan(s*(r3/2)/(1+s/2))
def parts(s):
    g=gam(s); c2=1-2*s*cos(g)+s*s; be=atan(s*sin(g)/(1-s*cos(g)))
    return g,c2,be
def areaEnd(s):
    g,c2,be=parts(s); return g - s*sin(g) + 2*c2*hf(be)
def wallLen(s):
    g,c2,be=parts(s); return 4*sqrt(c2)*gf(be)+2*s
s0=mpf('0.12201015667671759164')
print(areaEnd(s0)-pi/4, wallLen(s0))
for s in [mpf('0.12201015667671759160'), mpf('0.122')]:
    print(s, areaEnd(s)-pi/4)
