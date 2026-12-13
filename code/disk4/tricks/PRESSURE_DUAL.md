# Pressure duality for the disk into 4: it does not help (negative result)

Status: **numerical** (`pressure_dual_disk.py`, log `pressure_dual_disk.log`); the reasoning in Section 2 is a sketch.

## 1. What the computer still does in papers/disk4.tex
Constants s*, L* (Prop. 3.1, high-precision bisection); 19 explicit inequalities (S1)-(S6), (M), (W), (L1)-(L8), (H1)-(H3), each a
comparison of closed-form numbers (no branching); and one search, the inner part of the H-family proposition (label prop:H, subsection "The H family at unequal areas") (H family at unequal areas),
702 boxes in (s,u,v), plus a local Lipschitz argument near x* with pressure 0.21452126 on the two end regions.
Only the 702-box search is a candidate for the trick; the rest is already finite or high-precision arithmetic.

## 2. The decomposition and why it fails
Exact splitting: L - sum p_i a_i, with p = (pi_e, 0, pi_e, 0) on (end, middle, end, middle). Walls of the H family are
hyperbolic geodesics (circular arcs orthogonal to the circle), so a wall-by-wall Dido bracket (len - dp * cap area >= F_min(dp c)/dp)
would give a global lower bound, but only as a function of the 7 free coordinates of (J1, J2, q1..q4), worse than the 3 parameters
(s,u,v) the paper already searches. So test the cleanest version first: the family itself, with the optimum's pressure.

Numbers (script):
* G(x) = L - 0.21452126 (a_R + a_L) has gradient 0 at x* = (s*,0,0) but **Hessian eigenvalues -7.29, -6.84, -3.62** in (s,u,v):
  x* is a local maximum of G on the family. The value function of the equal-area problem is concave in the areas
  (the usual picture), so a tangent-plane (constant-pressure) lower bound is false.
* Inside the paper's area window [0.64, 0.93]: min G - G* = -0.0197, e.g. at (s,u,v) = (0.120, 0.060, 0.063), areas
  (0.907, 0.893, 0.673, 0.668), where L - L* = -0.0177 and Delta = 0.230. Only the term mu*Delta (mu = 2.2) gives F >= L*.
Hence the linear area penalty (not a position-dependent pressure) is what proves the H-family statement, and the n = 3 mechanism
("pressures as explicit functions of the position, bound valid at fixed areas") has no analogue: for n = 3 / n = 4 square the
area constraint is carried exactly by the pressure, and the optimum is a minimum of the pressured energy; here, with the area
constraint dropped for the penalized problem, the optimum is a maximum of the pressured energy along the family.
A position-dependent p(x), linear in (s,u,v), could repair the Hessian, but this just re-expresses the local Lipschitz argument
of the paper, and I did not find a global closed form for it.

## 3. Verdict
No computer check is removed in the disk. The remaining checks are the high-precision constants, 20 closed-form comparisons,
and a 3-dimensional, 702-box search; a hand proof of the latter would need a different idea (e.g. monotonicity of the area map
(s,u,v) -> (a_i) to reduce to a finite number of one-parameter families), not pressure duality. Not attempted.
