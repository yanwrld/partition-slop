# Referee report: disk4.tex, Step 3 of Thm A and Sec. "Connectedness via a penalized problem"

Scope: I read the new tex (Step 3, Def pen to proof of Thm D) and step3.py, arcs.py, hpen.py (with hgeom.py and hgeom_ad.py), window.py, layouts_pen.py, stray/pen_stray.py and stray/rkx.py, plus the logs. I re-derived each reduction by hand. I re-ran step3.py: same results as the log. I ran a numerical spot-check of Lemma hcap: 3000 random (s,b), and area <= hcap(theta) held for every end region, max excess -1.4e-8 in a degenerate corner. I did not run pen_stray.py or hpen.py.

Note: the tex was updated while I was reviewing, and the hpen part now matches the code: |b| >= 0.7, threshold 1.262, 348 boxes, hcap <= 0.63485, inner region |b| <= 0.7, 60,946 boxes. The HPENSTATS placeholder is gone. hpen.log, timestamped after the last hpen.py edit, shows RESULT True.

## FATAL
None found. Each logical reduction I checked holds:
- the dual bound with Phi~ = min_theta(max{K, I} + lam*theta);
- the rho/(a)/(b) argument;
- the case split of (a) into (a1)-(a3), including x >= q, x = q-d with T >= d and T < d, and x < q-delta with x < T;
- the merge lemma (cluster boundary only touches main components, saving >= I(T)/4, Delta' <= Delta + T);
- the window derivation from the dual bound;
- the unequal-area layout bounds over all labelings;
- Lemma hcap (the perpendicular from J bisects the 120 deg angle by the reflection symmetry swapping q+ and q-; cosh d = 1/sin 60; the hypercycle meets the circle at 120 deg; psi = 4pi/3 - theta);
- the quadrant reduction by reflections;
- coverage of (s,b) by outer (a), outer (b), inner and N;
- the local lemma, which uses one R0 and the hull Jacobian over all of N, so the MVT plus convexity argument is valid. N is convex and contains x*.

## NEEDS FIX

1. **Thm D's unconditional claim vs. Lemma K's conditional status.** Lemma K is marked "proven, assuming (C4) for sets of finite perimeter", and the Remark after it says no reference was checked. Prop penstray, and therefore Cor penconn, the window, and Thm D, all depend on Lemma K. Yet Thm D, the intro bullet and the table say "This settles/proves Problem 1".
   - A second gap sits in the same proof: it asserts that circular symmetrization preserves the BV trace measure theta on dD. The circle |z|=1 is a null set, so this needs a sentence, e.g. the trace is the L^1 limit of slice lengths l(r) as r -> 1, and those lengths are preserved.
   - Fix: cite a finite-perimeter version of Polya-Szego circular (cap) symmetrization and add the trace argument, or label Thm D "conditional on (C4) in this form" everywhere it is stated.

2. **Stale docs inside code, `code/disk4/hpen.py`.**
   - The docstring (lines 7-10) still says "|b| >= 0.95 ... one end arc < THMIN" and "Inner part ... |b| <= 0.95". The code uses R_OUT = 0.7 and TH_W = 1.262. Update it.
   - The defaults are A_MIN = 0.50 and A_MAX = 1.10 (same in layouts_pen.py). Run with no arguments, hpen's outer (b) fails, because hcap <= 0.6348 is not below 0.50.
   - Fix: make the defaults 0.635 and 0.939, or make the arguments mandatory.

3. **`code/disk4/step3.py` and `step3.log` are out of sync.**
   - step3.py (mtime 19:08) is newer than step3.log (18:22). Re-running it gives the same numbers but a different line format: "part (b), r >= 0.95, s <= 0.99, threshold ...". Regenerate the log.
   - The line `c = part_b(ends_only=True)  # used by hpen.py` is no longer true: hpen now calls part_b with thr=1.262, r_lo=0.7, s_hi=0.5. Either drop it from RESULT or relabel it.

4. **Rounding in the Phi~ table is ulp-level, not directed.** In `stray/pen_stray.py` M_lower_signed and in `stray/rkx.py` M_lower:
   - `box_lo = Kx_lower(...) + lam*x` (or lam*y) is computed in round-to-nearest floats;
   - the returned `ub - tol` and lip_bound's `U = max(U, I_hi_q) + LAM*th0` and the "kept" test are also plain floats.
   - Each table entry phi_lo can therefore be about 1e-16 too high, and these entries feed m0, B, eta, (b), window.py and the merge constant. The margins (0.03 at the smallest, in (b)) make this harmless. Still, the paper says "checked in ball arithmetic".
   - Fix: wrap with `lo(arb(Kx_lower) + arb(lam)*arb(x))`, or subtract 1e-12 from each phi_lo entry before use.
   - A related point: rkx.g_lo picks its endpoint using float(PI.mid()) < pi, which leaves a 1e-16 window around pi. It is harmless, but worth noting.

## MINOR

5. **Prop penstray, definition of rho: "... - m0 >= 0" is asserted but not shown at that point.** For T > 0 it follows only from (a) and (b). For T = 0 it follows from m0 <= min psi. Say so, or drop ">= 0". Also, in "In these two cases x >= T and so rho >= T(eta~(T) - Lambda)", the inequality is for the bracketed term at that x minus m0, not rho itself; "hence rho >= ..." comes after all three cases.

6. **Prop penH, notation clashes.**
   - `g` means gamma(s) in the outer part and max p~ - min p~ in the local part.
   - `gamma` means the arc function gamma(s), the geodesic in Lemma hcap, and sum_j sup|d_j G| in the local part.
   - "three end and middle areas" is unclear. The code uses A, B (ends) and C (upper middle). State that, and that p~_C = p~_D = 0.

7. **`hpen.py` excluded(): `A[i] = A[i].intersection(mv) if A[i].overlaps(mv) else mv`.** Two correct enclosures of the same range always overlap, so the else branch can only signal a bug, and it silently trusts mv. Replace it with an assertion.

8. **Prop penH and Lemma hcap: the hypothesis theta <= 2pi/3 is only implicitly checked in outer (b).** TH_W = 1.262 < 2pi/3 is obvious, but outer (a) checks it explicitly and (b) does not. Add the check for symmetry.

9. **Lemma penbasic: regularity (C1)/(C2) for a minimizer with some a_i = 0.** Such a minimizer is really a 3-partition. The window lemma rules it out a posteriori, but the stray and merge steps use (C1) before that. Add one sentence: (C1) and (C2) hold for the partition into the non-empty regions, and the dual bound with psi(0) = pen(0) handles the empty one.

10. **Margins worth stating.**
    - hcap <= 0.634843 on [0, 1.262] vs A_MIN = 0.635 is a margin of 1.6e-4. The true hcap(1.262) is 0.63237; the gap is subdivision overestimate.
    - The window lower end 0.635068 is only 6.8e-5 above 0.635.
    - Both are rigorous, but any future change to m0 or B could break the chain silently. Have hpen.py read the window from window.log or pen_table.json instead of command-line constants.

11. **Remark after Thm D.** "numerically lambda in [0.3,0.5], mu in [2,2.7], nu in [-1.8,-1.2] all give a stray bound below 0.055" is unsupported by any listed script. Point to stray/pen_scan.py and a log, or drop it.

## Checked and consistent (no action)
- **Constants** in the tex match the logs:
  - m0 2.45383501, B 0.589340, Lambda 1.99621, eta 12.01701;
  - (a1) 10.0208 > 9.8223; (a2) 0.17076 >= 0.09623; (b) 303,659 cells, margin 0.0303;
  - merge 2.44271; window [0.635068, 0.938796], Delta <= 0.1534; layouts 49 boxes;
  - local constants 0.6774, 1.1095, 0.4280, 1.3137, 1.9855; outer (a) 0.8839 / 0.3820.
- **Step 3 Poisson bounds:** the angular-distance lower bounds for arcs A, B, C, D (pi-g-phi, phi-g, g-phi clamped at 0, phi+g) are correct for phi in [0, pi/2]. The 2g/cos^2 g identity is correct. Box covers are contiguous, and the end points use nextafter.
- **Lambda envelope argument:** the kept theta-boxes provably contain every minimizer for t in [q-delta, q], since U >= Phi~ on J via theta = 1.5 and I(q) <= cap_len(1.4474). kappa = sqrt((psi - sin psi)/(2D)) is the correct dt K, and the I'-slope bound uses concavity correctly.
- **Eta:** the I(t)/t bound below T1 plus the cell prefix minima are valid. In (b), eta(min(Th, b)) is correctly monotone. Cells cover [0, pi], with the last edge above pi.
- **Window:** the window.py float handling is conservative (top = float(PI.upper()) = 3.1415926535897936 > pi).
