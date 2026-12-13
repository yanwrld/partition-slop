# Connectedness (Sections 9-10 of the long version of square3.tex (Sections 8-9 of the condensed paper)) with the main case at K = 1

> Numbering note: the section, lemma and theorem numbers in this note are those of the long version of `papers/square3.tex` (git commit `6ca82d6~1`). In the condensed revision 5: Sections 9-10 are Sections 8-9, Theorem 9.1 is Theorem 8.1, Lemma 10.2 (Lemma H) is Lemma 9.1, Steps 1-3 of Section 10 are Steps 1-3 of Proposition 9.2, Lemma 4.3 is Lemma 3.3, Section 4 is Section 3. Lemma E, C, A keep their letters.

Labels: **proven** (complete argument written here), **sketched**, **numerical** (floating point), **open**.
Scripts and logs in this directory: `connectedness_constants.py/.log`, `main_case_K.py/.log`, `lemmaH_elementary_check.py/.log`.
Notation: L* = 2/3 + pi/6 + sqrt3/4 = 1.6232781, S = sum |delta_i|, A_S = total stray area, e(a) = min(sqrt(pi a), 1, sqrt(pi(1-a))).

## 1. What K the pieces need

* Main case (pressure duality): needs p1 d1 + p2 d2 + K(|d1|+|d2|+|d1+d2|) >= 0 with p = (2(1-x), 1/(2(1-x))). **numerical** (`main_case_K.log`) and
  elementary: the exact minimal K is 1-x for x <= 1/2. So K = 1 is the sharp value for the uniform-in-x statement (x -> 0), and K = 1/2 would suffice
  only at the centred Y. **Proven** (four sign cases) that K = 1 works for all delta. A K < 1 would need a separate argument excluding small x (**open**; not needed).
* Easy cases, all with K = 1, hand argument, **proven** modulo the table of Lemma E:
  - islands, two cross-walls: L >= 2 sqrt(pi*0.2413) = 1.741 > L*, no K needed (valid for any alpha_i >= L*^2/(4 pi) = 0.2097, i.e. |delta| <= 0.1236).
  - Y with two ends on one side: 2L >= 3.4472 - 2.552|d_A| - 1.805(|d_B|+|d_C|) (slopes on [0.2413, 0.4253], as in the paper).
    Need >= 2L* - 2K S = 3.2466 - 2K S. Difference with K = 1: 0.2006 - 0.552|d_A| + 0.195(|d_B|+|d_C|) >= 0.2006 - 0.552*0.0919 = 0.150 > 0.
    The paper's remark "slopes 2.552, 1.805 against 2K" is too pessimistic: S contains all three |d_i| and the unfolded bound has 0.2006 of slack at delta = 0.
    So with K = 1 the easy cases hold for |d_i| <= 0.0919 with a one-line check (the crude slope argument works up to |d_A| <= 0.2006/0.552 = 0.363, but alpha >= 0.2413 was assumed in the slopes).
* Exact (not slope-based) easy-case optimum, **numerical** (`connectedness_constants.log`, grid 401^2 on the hexagon |d_i| <= D):
  smallest K allowed by the easy cases: 0 for D <= 0.05, 0.0405 at D = 0.0919, 0.185 at D = 0.12, 0.35 at D = 0.15, 0.82 at D = 0.2.
  Largest D for given K: K = 0.5 -> 0.164, K = 0.75 -> 0.191, **K = 1 -> 0.223**, K = 1.4 -> 0.276.
  So the easy cases do not constrain K at all at D = 0.0919; the binding constraint on K is the main case, K >= 1 (uniform in x).

## 2. Constant chain of Section 10 with K = 1 (numerical values, each a one-variable inequality)

| Item | paper (K = 1.4) | K = 1 |
|---|---|---|
| Step 1 slope c = 6(2 sqrt(pi/6) - 1) | 2.6832 | same |
| stray budget A_S <= (2L*-3)/c | 0.091888 | same (needs only L <= L*) |
| Step 3 gain test sqrt(pi b)/2 > 2K b, i.e. b < pi/(16K^2) | b < 0.1002 (margin 1.09x at b = A_S) | **b < 0.1963 (2.14x)** |
| largest K the Step 3 test tolerates at b = A_S | 1.4618 | 1.4618 |
| range of delta where easy cases hold (exact) | 0.2756 | **0.2231 (2.4x the 0.0919 needed)** |
| Step 2 needs b < 1/pi (so I(b) = sqrt(pi b)) | 0.318 | same |

Consequences (**proven** given the tabulated inequalities, **numerical** for the exact D ranges):
1. With K = 1 every threshold has a factor >= 2 of room (A_S = 0.0919 against 0.196 and 0.223). In the paper the Step 3 test has only 9% room (0.0919 vs 0.1002).
2. Because of that room, Step 1 can be cruder: any linear bound Gamma(s) >= c' s with c' > (2L*-3)/0.1963 = 1.256 (instead of 2.683) closes the chain. So the
   concavity/chord argument for Gamma, and the exact c, are not needed in full; e.g. a weaker I or a coarser treatment of cells with b_k close to m is affordable.
   (Not needed to be carried out; **sketched**.)
3. Theorem 9.1 can be stated with K = 1: L >= L* - sum|delta_i| for |delta_i| <= 0.0919 (indeed <= 0.2 for the easy cases; main case all delta), and in Step 3 the final line
   becomes L >= L* + sum_k (sqrt(pi b_k)/2 - 2 b_k) > L*, using sum|delta_i| <= 2 sum b_k.
4. Remaining caveat: Theorem 9.1's easy cases use alpha in [0.2413, 0.4253]; the main case via pressure duality needs the areas only through the linear term (PRESSURE_DUAL.md section 4).

## 3. Can Lemma H (HHM torus profile) be replaced by something elementary?  **Yes.**

Lemma H' (same statement as Lemma H, **proven** below, elementary): a cell C (connected component of a region of a class A' split), area b <= 1/2, has P(C) >= min(sqrt(pi b), 1).

Proof. Let T be the trace of C on dQ (finite union of arcs and points). Ignore the points.
* T inside two adjacent closed sides: the reflection proof of Lemma C applies verbatim to a cell (its boundary in int Q is a union of walls; the reflected copies glue along T; remaining boundary points are finitely many). Gives P >= sqrt(pi b) (one side: sqrt(2 pi b); finite trace: 2 sqrt(pi b); all >= sqrt(pi b)).
* Otherwise T has positive length on two opposite sides, say left and right (three or four sides always contain an opposite pair). C is connected and open, so every vertical line {t} x [0,1], 0<t<1, meets C.
  Let N_v(t) = number of points of dC in int Q on that line. If the line is not contained in C it contains a point of C and a point not in C, hence a boundary point in int Q: N_v >= 1.
  Let sigma_v be the measure of the set of t with the line contained in C (Fubini: sigma_v <= b). Projection is 1-Lipschitz, so P >= int N_v >= 1 - sigma_v.
  - sigma_v = 0: P >= 1.
  - sigma_v > 0: C contains full vertical segments, so T also has positive length on top and bottom, every horizontal line meets C, and in the same way P >= 1 - sigma_h.
    If sigma_h = 0 then P >= 1. If both are positive, C contains a vertical and a horizontal family of full lines, so b >= sigma_v + sigma_h - sigma_v sigma_h, which gives sigma_v + sigma_h <= 2(1 - sqrt(1-b)) <= 2 - sqrt2 for b <= 1/2.
    Since |tau_x| + |tau_y| <= sqrt2 along a curve, P >= (int N_v + int N_h)/sqrt2 >= (2 - sigma_v - sigma_h)/sqrt2 >= 1.   QED.

(Equality: the strip along a side gives P = 1; the corner quarter-disk gives sqrt(pi b).) **Numerical** cross-check `lemmaH_elementary_check.log`: random unions of disks/rectangles with hill climbing
found min P/min(sqrt(pi b),1) = 1.0000 (opposite-side cells) and 1.0002 (cells in two adjacent sides); no violation.

So the heavy citation [HHM] is replaceable by the Lemma C reflection plus a half-page projection argument. Needs only: class A' cells have rectifiable boundary and finite trace structure (already in Section 4).

Where each step uses H and what is really required (K = 1):

| Use | needs | cell position -> elementary bound | verdict |
|---|---|---|---|
| Step 2: P(C) >= 4Kb = 4b for b <= A_S = 0.0919 (so that the half shared with one neighbour, >= P(C)/2, beats 2Kb) | any bound >= 1.213 sqrt(b) for K = 1 (>= 1.46 sqrt b is the limit K) | interior 2 sqrt(pi b) = 3.54 sqrt b; one side sqrt(2 pi b) = 2.51 sqrt b; two adjacent sides sqrt(pi b) = 1.77 sqrt b (Lemma C); opposite / three / four sides: 1 - b >= 0.908 (one-direction projection, no sigma_h needed), which is >= 4b | **proven**; even the weak one-direction bound min(sqrt(pi b), 1-b) suffices for Step 2 (it equals sqrt(pi b) for b <= 0.2015) |
| Step 1, stray cells b_k <= m | I(b_k) = min(sqrt(pi b), 1) used in P(R_i) >= I(m) + sum I(b_k) | same table; for b_k > 0.2015 the opposite-side case needs the two-direction argument above | **proven** with H' |
| Step 1, main cell m ~ 1/3 | P >= 1 (within ~0.08 of exact; slack in total is only 2L*-3 = 0.2466) | interior 2.05, one side 1.45, adjacent sides sqrt(pi m) >= 1.02 at m = 1/3 (all >= 1); opposite sides: needs the **two-direction** argument (one direction gives only 1 - m = 0.667 and the chain fails) | **proven** with H'; this is the only place where the sharper argument is essential |

The one-direction bound min(sqrt(pi b), 1-b) is NOT enough for the main cell; the sigma_v/sigma_h argument (or HHM) is.

## 4. Pressure duality as a direct connectedness proof (Question 2)

* The absorption argument already is a pressure argument: Theorem 9.1 says the minimal length is K-Lipschitz (K = max p / 2 = 1, pressure <= 2) in the areas, and Steps 2-3 say a stray cell of area b buys
  at least sqrt(pi b)/2 of wall while changing the areas by at most 2b, costing at most 2K b = 2b. The break-even is b = pi/16 = 0.196. With K = 1 this is comfortable.
* A direct calibration for a stray cell's walls (bypassing Theorem 9.1 and Step 2): **open**. Pressure duality (PRESSURE_DUAL.md) is derived for the Y topology (three arcs to three sides, areas entering linearly through the unfolded
  Dido terms). For a class A' split with arbitrary topology there is no unfolded three-term formula to dualise, so the dual bound P(R_i) - p_i(|R_i| - 1/3) >= ... would have to be proved for an arbitrary disconnected region, and the stray cell's
  term is just P(C) - p b >= sqrt(pi b) - p b, i.e. the same absorption inequality with the roles of Step 2 reversed. No saving seen: sketched reason, not a theorem.
* What the pressure view does give (**sketched**): Step 1 can be dropped or made much cruder, because the only role of A_S < 0.0919 is to keep delta inside the easy-case range, and with K = 1 that range is 0.223 and the
  Step 3 range 0.196. A route "no Step 1": show directly that for all area vectors (not only near 1/3) L >= L* - sum|delta_i| for class A splits. That needs the easy cases for all alpha (the exact bounds e(alpha), 2 sqrt(pi alpha)
  degrade as alpha -> 0, e.g. alpha = (eps, ~1/2, ~1/2) needs L >= 0.957 + 2 eps) and the main case for all delta, which pressure duality provides; the easy cases for large delta are **open** (not checked).

## 5. Recommendations
1. Take K = 1 in Theorem 9.1 (main case: pressure duality; easy cases: one-line slope check above). Drop the 5-variable computer search.
2. Replace the HHM citation in Lemma H by Lemma H' with the projection proof (Section 3), possibly with Step 2 using the weaker 1-b form.
3. Keep Step 1 as is (it is short) or coarsen it; thresholds now have a factor 2 of room.
4. Then Sections 9-10 become computer-free and the status "computer-assisted" for Theorem 9.1 disappears.
