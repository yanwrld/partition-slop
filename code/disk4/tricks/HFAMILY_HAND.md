# The inner H-family inequality: attempt at a hand proof

Scope: Proposition `prop:H`, "Inner part", of `papers/disk4.tex`. Claim: on the H family `x=(s,u,v)`, `b=u+iv`, `u,v>=0`,
`F = L + mu*Delta >= L*` (`mu = 2.2`, `Delta = (1/2) sum_i |a_i - pi/4|`) when all four areas lie in `[0.64, 0.93]`.
Nothing in `papers/` or the repo code was edited. All numbers below come from my own float port `hfloat.py` of `v2/hgeo.py`;
they are **numerical, not interval-rigorous**. Status tags: [proven] = derived here by hand and spot-checked numerically,
[numerical] = observed on grids only, [open] = not proven.

(Side remark: my first float port had a wrong small-argument series for `hh` (`b/3` instead of `b/6`); fixed in `hfloat.py`.
The repository code `v2/ia.py` uses the right series and is unaffected.)

## 0. Bottom line

* No complete computer-free proof. The 3-parameter search is **not** needed in the form of a branch and bound: it can be replaced by
  (i) an exact first-variation identity, (ii) a hand bound on wall curvatures, (iii) three one-variable facts, (iv) a handful of
  first-moment constants for the four regions, (v) a localisation of the window preimage. (i)-(iii) are provable by hand; (iv) reduces
  to explicit one-variable functions of `s` plus perturbation in `b`, not yet written out; (v) is still the output of the search.
* The inequality has a lot of room, which is what makes a crude hand proof plausible. On the window preimage
  `K = {s in [0.0525, 0.1975], |b| <= 0.1063}`: `min (L-L*)/Delta = -0.297` (needed: `> -2.2`); `L - L* >= -1.126 |x-x*|_inf` and
  `Delta >= 1.81 |x-x*|_inf`. Even on the whole inner box `s in [0.005,0.4]`, `|b| <= 0.65`, with **no area window at all**,
  `F - L* > 0` on a 161^3 grid and `min (L-L*)/Delta = -1.006`. So the window is only a computational device, and `mu = 2.2` has
  a factor `>= 2.2` of slack everywhere.
* The earlier "pressure duality" failure (G has a local max at x*) is circumvented: one does not use constant pressures. One uses the
  exact position-dependent pressures (= wall curvatures), see section 1.

## 1. Exact first variation along the family [proven]

For every point of the family the walls are geodesics, hence circle arcs of constant Euclidean curvature, and (C1)-(C2) hold, so
`dL = sum_i p_i da_i` for any smooth path in `(s,b)`, with `p_i - p_j = +-k_ij`, `k_ij` the Euclidean curvature of the wall between
regions `i`, `j` (junction relation: signed curvatures at a junction sum to 0). Checked numerically to 6 digits at four points
(`hand_checks.py`, section A): `|p_i - p_j|` solved from the gradient equals the circle-fit curvature of each of the five walls.

At `b = 0` the curvature of a leg has the closed form

    k(s) = 2 s sin(g) / (1 - 2 s cos g + s^2),  g = gamma(s)            [proven: circle orthogonal to the unit circle at e^{ig} through s]

(`k(s*) = 0.2145 = varpi`, `k` increasing, `0.087` at `s=0.05`, `0.361` at `s=0.2`), and `dL/ds|_{b=0} = 2 k(s) f'(s)` with
`f(s) = a_R(s,0,0)` (checked: `-1.0102521530` vs `-1.0102521536`).
General formula for any wall with leaf `e^{i t}` and junction `J`: `|k| = 2|Im(J e^{-it})| / |e^{it}-J|^2`.

## 2. Area derivatives in `b` are first moments [proven]

Let `M_i = int_{R_i} z dA` (complex first moment of region `i` in the current configuration). Moving `b` by `delta` moves the tree by
the field `zdot = [-(1+conj(b) z) delta + z (z+b) conj(delta)]/(1-|b|^2)`, tangent to the circle, with divergence `4 Re(conj(delta) z)/(1-|b|^2)`. Hence

    da_i/du = 4 Re M_i /(1-r^2),   da_i/dv = 4 Im M_i /(1-r^2),   r = |b|.

Verified by Green-theorem quadrature at two points (`moments.py`; 5-6 digits). Equivalent form: `a_i(s,b) = (1-r^2)^2 int_{R_i^0(s)} |1-conj(b) w|^{-4} dA(w)`
on the *fixed* regions `R_i^0(s)` of `H_s`, a power series in `b` with coefficients `(m+1)(n+1) int_{R_i^0} w^m conj(w)^n dA`, all elementary
boundary integrals along explicit arcs; so every `b`-dependent constant below is an explicit one-variable function of `s` plus an `O(r)` tail.

Consequently `L_u = 4/(1-r^2) sum_i p_i Re M_i`, `L_v = 4/(1-r^2) sum_i p_i Im M_i`.

## 3. The reduction (the pressure-path argument) [proven modulo section 5 constants]

Coordinates: `e = (a_R+a_L)/2 - q`, `d1 = (a_R-a_L)/2`, `d2 = (a_T-a_B)/2`, `q = pi/4`. Then
`a = (q+e+d1, q-e+d2, q+e-d1, q-e-d2)` and exactly

    Delta = max(|e|,|d1|) + max(|e|,|d2|).

By the reflection symmetries, `d1 = 0` on `u=0`, `d2 = 0` on `v = 0`.

Path: fix `s`, go from `(s,0,0)` to `x=(s,u,v)` along the ray `tau b`. Then with `sigma` an upper bound of the spread
`max p - min p` along the ray (Sum da = 0, so shift p freely): `|L(x) - L(s,0,0)| <= (sigma/2) TV`, `TV = sum_i int |da_i|`.
If every `a_i` is monotone along the ray, `TV = sum_i |a_i(x) - a_i(s,0,0)| = 2[max(|eps|,|d1|) + max(|eps|,|d2|)]`, `eps = e - e0(s)`, `e0(s)=e(s,0,0)`.
Therefore

    F(x) - L* >= [L(s,0,0) - L*] + mu*Delta(x) - sigma [max(|eps|,|d1|) + max(|eps|,|d2|)].

Numerics (`chain.py`, `chain2.py`): on `s in [0.04,0.21]`, `|b| <= 0.11` (a superset of the window preimage), using the **true** TV along the ray
(the `a_T` coordinate is not exactly monotone: `TV/net <= 1.0205`, `a_T` dips by `<= 1e-4` for large `u`, small `v`), with `sigma = 0.63`:
`min (RHS)/Delta = 1.29`. Break-even `sigma` (largest for which RHS >= 0 on that region) = **1.92**; with `sigma = 1.4` and `TV = 1.0205*net`:
`min RHS/Delta = 0.50`. The actual pressure spread on that region is `<= 0.625` (`<= 0.41` on the window preimage).

Reduction of the remaining inequality to scalars. With `theta in [0,1]`, `max(|e|,|d|) >= theta(|e0|-|eps|) + (1-theta)|d|`,
`max(|eps|,|d|) <= |eps|+|d|`, `|eps| <= eps'(|d1|+|d2|)` where `eps' = max(e_u/c1, e_v/c2)`:

    RHS >= (2 mu theta - kappa0)|e0| + (|d1|+|d2|) [ mu(1-theta) - sigma - (2 mu theta + 2 sigma) eps' ],

with `L(s,0,0) - L* >= -kappa0 |e0(s)|`. Needed scalars and their numerical values on the region `s in [0.04,0.21]`, `|b|<=0.11`:

| quantity | meaning | value (numerical) |
|---|---|---|
| `sigma` | pressure spread | `0.625` actual; `1.4` by hand (below) |
| `c1 = min d_u d1`, `c2 = min d_v d2` | growth of the asymmetries | `1.622`, `1.464` |
| `e_u = max |d_u e|`, `e_v = max|d_v e|` | `e` depends on `b` only to 2nd order | `0.355`, `0.306` |
| `kappa0` | 1-D slope bound | `0.589` (hand: `2 k(s_hi) = 0.76`) |
| `eps'` | | `0.219` |
| `|d_u d2|, |d_v d1|` | cross terms | `<= 0.041, 0.035` |

With `theta = 0.4`, `sigma = 0.63`: bracket `= 0.35 > 0`, `2 mu theta - kappa0 = 1.17 > 0`. With the hand bound `sigma = 1.4` one needs
`theta` about `0.2` and the bracket is `0.01`: barely positive, so a tighter hand curvature bound (or the sign information
`d_u e >= 0`, `d_v e <= 0`) is advisable.

## 4. What is provable by hand [proven unless stated]

1. **Curvature bound, hence sigma.** The wall `W` of `M_b(H_s)` has the image of the ideal endpoints of the corresponding wall of `H_s`;
   curvature `= cot(phi)` with `2 phi` the angular separation. At `b=0` legs have `cot phi0 = k(s) <= 0.38` for `s<=0.21` (so `phi0 >= 1.21`),
   the central wall is a diameter (`phi0 = pi/2`). `M_b` acts on angles with `Theta' = P_r in [(1-r)/(1+r),(1+r)/(1-r)] = [0.80,1.25]` for `r<=0.11`,
   so `phi in [0.8 phi0, 1.25 phi0]` and `|k| <= cot(0.96) = 0.69` for legs, `<= cot(1.26)=0.32` for the center. Any two regions are joined
   by at most two walls, so `sigma <= 2*0.69 = 1.4` [proven, with that k(s) bound which is a one-variable monotone function]. True value `<= 0.63`.
2. **One-variable facts at `b = 0`:** `k(s)` increasing [numerically increasing; closed form], `f(s)` decreasing and `L(s) - L* >= -kappa0 |e0(s)|`:
   for `s <= s*`, `L(s) >= L*` since `dL = 2 k df`, `k>0`, `f'<0`; for `s > s*`, `L - L* >= -2 k(s) |f - f(s*)|`, `kappa0 <= 2 k(s_hi)`.
   `f'<0`: [numerical on 341 points; `f = g - s sin g - 2 c^2 h(beta)` is an explicit one-variable function, derivative sign is a one-variable check, not done].
3. **Why `mu = 2.2` is generous:** break-even `sigma = 1.92 > 1.4 > 0.63`.

## 5. What is not done

* **Moment constants (c1, c2, e_u, e_v, TV/monotonicity).** These are bounds on `Re/Im M_i(s,b)`, first moments of the four regions, on
  `s in [0.04,0.21]`, `|b|<=0.11`. By the series of section 2 they reduce to explicit functions `m1(s)=Re M_R^0`, `m2(s)=Im M_T^0` (e.g. `4 m1(s*) = 1.949`,
  `4 m2(s*) = 1.811`) and the next order terms times `r`. I did not write these closed forms, so this step is [open] as a hand proof; it is a
  one-parameter family of explicit integrals, no search over three variables. The margins (`c` bracket `0.35`, 1.29 overall) leave room for crude bounds.
* **Localisation.** The chain needs `s` and `|b|` in a known compact set. On the window the actual set is `s in [0.0525,0.1975]`, `|b| <= 0.106`. I have no hand argument
  that the window forces this: the obvious one (`d1 + d2` increases along rays, `<= 0.29` in the window) needs constants valid to `|b| ~ 0.2`, where they degrade
  (`c1=1.23,c2=1.29,e_u=0.64,e_v=0.56` on `s in [0.02,0.3]`, `|b|<=0.2`; at `|b|<=0.65` `c1=0.22`). Currently this is exactly what the 531 "window" boxes of the search do.
  (Without the window, the pure inequality `F>=L*` still holds numerically on the whole inner box, but the chain's constants do not.)
* **Equal-area uniqueness.** Not needed by the chain (the reference points are `(s,0,0)` and `x*`), good: the chain gives `F(x) >= L* + c Delta` with `c>1.2` directly,
  which would also replace the separate "near `H_{s*}`" lemma and the `G` test.

## 6. Ideas tried that do not help

* **Constant-pressure calibration / pressure duality:** fails (see `PRESSURE_DUAL.md`; `G` Hessian `-7.29,-6.84,-3.62`); the position-dependent pressure of section 3 is what works because it is used along a path and paired with the exact area variation.
* **Area-map monotone flow** (`xdot = -J^{-1}(a-q)`): valid in principle (Jacobian determinant on the window `-14.6 ... -12.4`, nonzero; `d_s e in [-2.2,-1.7]`, `d_u d1 in [1.62,2.2]`, `d_v d2 in [1.46,2.07]`), gives the same inequality
  `d(L+mu Delta)/dt <= (sigma-mu) Delta <= 0`, but requires the flow to stay in the domain and to end at an equal-area H (uniqueness) and a global inverse of the area map: strictly more than the ray argument.
* **Lipschitz in `x` (paper's route extended over the whole window):** `L - L* >= -Lambda |x-x*|_inf`, `Lambda = sum sup|dL/dx_j| = 2.018`, `Delta >= 1.81 |x-x*|_inf`, giving `F-L* >= (2.2 - 1.116) Delta`:
  correct numerically on the window preimage, but needs sup bounds of three derivatives of `L` and an inverse-Lipschitz bound for the area map there, which are 3-D estimates again (`dL/ds in [-1.25,-0.40]`, `dL/du in [-0.40,0]`, `dL/dv in [-0.37,0]`).
* **Region-dependent penalties:** unnecessary; the slack in `mu` is a factor `>= 2.2` even over the whole inner box.
* **One-wall bounds (Lemma 4.8 of `square3.tex`):** not tried beyond the observation that the pressure of each wall is its own curvature; the first variation identity above already does the job along the family and avoids the 12-coordinate wall-by-wall parametrisation.

## 7. Files (next to this note)

`hfloat.py` (float port), `land.py`/`nowin.py` (landscape, with and without window), `crude.py` (Lipschitz constants),
`jac.py` (Jacobian, pressures), `moments.py` (first-moment formula check), `hand_checks.py` (curvature = pressure jump, `k(s)`, 1-D facts),
`consts.py`/`consts2.py` (derivative ranges), `chain.py`/`chain2.py` (the pressure-path inequality). Logs: `hfamily_*.log`.

## 8. Update (continuation session): status of (iii), (iv), (v)

All numbers are floats (hfloat.py) unless stated; **no interval arithmetic was run in this session**, so numerical items are [numerical], not rigorous.

### 8.1 New exact reduction, replaces the sigma/TV argument [proven by hand, checked numerically]
Pressure differences are closed-form Poisson-arc cotangents: for a wall whose ideal endpoints bound the arc A on the side of region X,
`p_X - p_Y = cot(Theta'(A)/2)`, `Theta'([a,c]) = int P_r(t-phi) dt = 2[atan(K tan((c-phi)/2)) - atan(K tan((a-phi)/2))]` (branch-unwrapped), `K=(1+r)/(1-r)`.
Arcs at b=0 (`g=gamma(s)`, `g'=psi-atan(rho)`, `psi=-atan((1-s^2)/(sqrt3(1+s^2)))`, `rho=(1-s^2)/(sqrt3 s)`): R|T `[g',g]`, R|B `[-g,-g']`, L|T `[pi-g,pi-g']`, L|B `[pi+g',pi+g]`, T|B `[0,pi]`.
`pdiff.py` reproduces the pressures obtained from the Jacobian to 1e-9 (`hfamily_pdiff.log`). With `P_e=p_R+p_L-p_T-p_B`, `P_1=p_R-p_L`, `P_2=p_T-p_B`,
`dL/dtau = e' P_e + d1' P_1 + d2' P_2` exactly along any path, and `P_1=P_2=0` at b=0 (symmetry). Also `|P_2| = |cot(Theta'[0,pi]/2)| <= tan(2 artanh r)` [by hand: `|Theta'-pi| <= 4 artanh r`].
So the spread sigma (and the 1.4 hand bound, and ray monotonicity/TV) is not needed: only `|P_e|,|P_1|,|P_2|` (P_1, P_2 are O(r)) and upper bounds of |partials|.
Sufficient condition (theta in (0,1), `2 mu theta >= kappa0`): coefficient of u
`mu(1-theta)c1 - 2 mu theta E_u - Pe E_u - P1 D1u - P2 D2u > 0`, same for v with `c2,E_v,D1v,D2v`.
Numerics (`chain3.py`, `hfamily_chain3.log`; sup constants on grids; kappa0=2k(s_hi)): s in [0.04,0.21], box |b|-box 0.11: coefficients 1.40 / 1.66 (theta 0.18); box 0.15: 0.73 / 1.17; box 0.2 (s in [0.02,0.25]): negative with crude sup constants (needs sub-boxes or the fact that P_1 grows linearly along the ray). Sup values on box 0.11: Pe 0.80, P1 0.43, P2 0.23. [numerical]

### 8.2 (iii) one-variable facts [closed by hand]
* `k(s)=sqrt3 s/(1-s^2)`, increasing [proven by hand: the leg circle passes through s with tangent direction 60 degrees and is orthogonal to the unit circle, so `rho=(1-s^2)/(sqrt3 s)`]. Equals the old formula to 3e-16 (`closed_forms.py`, `hfamily_closed_forms.log`).
* `g(s)=atan(rho)-atan((1-s^2)/(sqrt3(1+s^2)))`, `f(s)=g - s sin g + rho^2(psi - sin psi)`, `psi=2(pi/3-arg(e^{ig}-s))`; agrees with hfloat to 3e-15 [numerical check of the closed form].
* `f' <= 0` [proven by hand]: R_s is the hyperbolic sector of angle 120 degrees at J=s opening along the real geodesic. For s'>s the boundary rays from s' cannot meet those from s (that would give a triangle with angles 60 and 120 degrees, impossible in H^2), so R_{s'} is contained in R_s and f is strictly decreasing. Hence dL/ds=2k f' <= 0: L(s)>=L* for s<=s*, and `L(s)-L* >= -2k(s)|e0(s)|`, i.e. kappa0 <= 2k(s_hi) = 0.76 at s_hi=0.21.

### 8.3 (iv) moment constants [open as a hand proof; numerical values only]
Worked-out plan, not implemented: moments `int_{R_i^0(s)} w^m conj(w)^n dA` are elementary in s by Green (legs: circle centre `s+rho e^{-i pi/6}`, radius rho; unit arcs; central segment). With
`g=(1-r^2)^2 sum (m+1)(n+1) conj(b)^m b^n w^m conj(w)^n`, `d1=int_{R^0} g_odd`, `d2=(1/2) int_{T^0}[g(w,b)-g(w,conj b)]`, the constants are a polynomial of degree N in (u,v) with moment coefficients plus a tail `<= Area * sum_{k>N} k C(k+3,3) r^{k-1}` (about 0.15 at N=3, r=0.11; 0.01 at N=5). Since the margin in 8.1 is large (coefficient 1.4), N=3 suffices. Numerical values on s in [0.04,0.21], box 0.11 (not rigorous): c1=1.622, c2=1.464, E_u=0.355, E_v=0.306, D1u=2.2, D1v=0.07, D2u=0.083, D2v=2.073.
Not done: arb moment tables, tail bookkeeping, s-subdivision.

### 8.4 (v) localisation [open]
No complete argument. Observations: (a) the window gives |d1|,|d2|,|e| <= 0.1454; with `d1>=c1 u`, `d2>=c2 v` a bootstrap gives u,v <= 0.1454/c, and then |e0(s)| <= 0.145 + E_u u + E_v v bounds s; this needs c1,c2>0 on the whole inner box (numerically c1>=0.22, c2>=0.34 for |b|<=0.65, unproven). (b) M_b is a hyperbolic isometry, so each region's shape is fixed and its Euclidean area is at most a lens-area function of its image arc angle Theta' (end regions: the paper's hcap; for T, B one would need the hypercycle width at b=0, a one-variable function of s); this should give a coarse localisation (|b| of order 0.3), not carried out. (c) The reduction works numerically up to box 0.15; the window preimage is s in [0.0525,0.1975], |b|<=0.106 only numerically.

### 8.5 Verdict
The 702-box search cannot yet be removed: (iii) closed by hand; (iv) reduced to explicit one-variable moment tables with ample margin but not implemented (numerical only); (v) open. No HFAMILY_SECTION.tex was drafted since not everything closes. New files: `pdiff.py`, `chain3.py`, `closed_forms.py`, logs `hfamily_pdiff.log`, `hfamily_chain3.log`, `hfamily_closed_forms.log`.
