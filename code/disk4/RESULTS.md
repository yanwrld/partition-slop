# disk4 results (2026-12-12)
- krawczyk.log: RESULT True  (unique zero of (A,B,C)-pi/4 in X=[s*±0.0101]x[±0.0101]^2; d=0.002 direct, d=0.01 with 6^3 Jacobian hull)
- bb_final.log: RESULT True  (no zero in s in [0,0.99], px,py in [0,0.95], |p|<=0.95, outside N=[s*±0.01]x[0,0.01]^2; 3154 boxes, 0 fails)
  fix that made it finish: central wall e0 integrated as (1/2)Im(conj P Q)+(k/8) d2^{3/2} G(k^2 d2/4) (smooth at J1=J2)
- constants.log, budget.log: rigorous constants (L*, s*, I(pi/4), topology bounds)
Rerun: python3 constants.py; python3 krawczyk.py; python3 bb.py 0.01; python3 budget.py
- stray/stray_thm_006.log: RESULT True  (Theorem C: total stray area < 0.06; ~100 s). Rerun: cd stray; python3 stray_thm.py 0.06
- paper/disk4.tex, disk4.pdf: short note on all disk results (Theorems A, B, C, the open gap)
