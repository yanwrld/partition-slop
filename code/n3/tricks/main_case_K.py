"""Smallest K with p1*d1+p2*d2 + K(|d1|+|d2|+|d1+d2|) >= 0 for all d, as a function of x (p1=2(1-x), p2=1/(2(1-x))). Numerical."""
import numpy as np
th=np.linspace(0,2*np.pi,200001); d1=np.cos(th); d2=np.sin(th)
S=abs(d1)+abs(d2)+abs(d1+d2)
for x in (0.5,0.4,0.3,0.2,0.1,0.01,0.0):
    p1=2*(1-x); p2=1/(2*(1-x))
    print(f"x={x}: p=({p1:.3f},{p2:.3f}) K_needed={np.max(-(p1*d1+p2*d2)/S):.4f}  (max p/2={max(p1,p2)/2:.3f})")
