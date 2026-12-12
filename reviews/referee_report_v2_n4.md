# Referee report, second pass: four-region paper v2

File: `square/proof/paper/v2/square_four.tex` (1,247 lines) and its PDF. Referee: the same independent
Claude session as the first report. Date: 2026-12-12. Scratch work: `square/verify/v2_n4_checks.py`.

## Verdict

**Verified.** The new calibration and cutting arguments are correct; I checked every step by hand and
the geometry numerically. All four fixes from the first report are in. One computer check remains, it
covers every case it has to, and it reruns with the logged result. I found no error that changes a
result; the items below are small.

## The four fixes from the first report

1. Lemma 6.1 (corner region) now defines G_R = min{sqrt(pi alpha), 1} and proves it from the one-arc
   lemma with k = 1. Matches the code. Done.
2. "Islands first" (Section 4): z is now the number of islands, handled before the count, and a closed
   wall with no junction is covered. Correct. Done.
3. Regularity Step 3 (Section 6) is rewritten and self-contained, with the symmetric hull of an
   off-axis ball. I checked it line by line: the folding inequality, the choice of the cheapest quarter,
   the factor 4C, the passage from the hull to B, and the exterior-chamber step giving Lambda = 16C are
   all right. Done.
4. Appendix B says 41 Lean theorems, which matches `lean/axioms.log`. Done.

## New material, checked line by line

**Lemma 10.1, area of W.** The boundary description is right (cos 15 = sin 15 + 1/sqrt2), the quarter
area theta0 - c sin theta0 is right, and |W| = pi/3 - sqrt3 + 1 = k^2. Recomputed by quadrature and by
an independent grid count of the four-disk intersection (0.315146 vs 0.3151467).

**Lemma 10.2, calibration.** Correct.
- The vectors have length 1/2 and v_i . nu_Q = c/2 on the two sides at each region's corner.
- The flux identity: the sum over walls of the jump flux is -sum_i (wall integral of v_i . nu_i) =
  (c/2) * (total trace length 4) = sqrt2. Sign conventions check.
- The jumps: R3-R4 walls have |z| = 1; every other wall has z in {+-c e1, +-c e2}, and -z is the centre
  of one of the four disks, so W + z lies in the unit disk. Checked numerically: max |w + z| over the
  boundary of W is 1.000000 for all four z.
- Wulff step: reflection keeps h because W has both mirror symmetries, and the bound gives k sqrt|R1|.
**Corollary 10.3.** Equal areas give sqrt2 + k = P0. Unequal: 1/2 - sqrt(1/4 + delta) <= |delta|/(1/2 +
sqrt 0.11165) for delta in [-0.13835, 0), and k/(1/2 + 0.334141) = 0.6730 < 0.674 <= 0.79. Correct.

**Lemma 10.4, cutting bound.** Correct. Per(E) < 1 gives a vertical and a horizontal segment missing the
boundary; the cross lies in E or in the open complement; the other set Y has closure missing the cross
(I checked both cases); the four reflected pieces satisfy the isoperimetric inequality; their wall
lengths add to at most Per(E); subadditivity of sqrt finishes it. The two consequences are right:
Per(R) >= F(x_R) (stronger than Lemma 3.7) and the one-cell bound for b <= 1/pi, since
sqrt(pi(1 - b)) >= sqrt(pi - 1) > 1. The torus citation is no longer needed.

**Which computer checks remain.** With Section 10, the main case of Theorem 3.1 and of Theorem 7.2 is
proved by hand. The only check still needed is `alpha_cases.py` (Theorem 7.2, all layouts except the
main one). I re-read it against the v2 text: it covers islands (z = 1 with both bounds, z = 2, z = 3),
one-point traces, three cross-walls (star and path), Y with a cross-wall, and every H/X corner pattern
except (1,1,1,1), over every assignment of the four areas, so together with Corollary 10.3 every case is
covered. It uses only bounds the paper proves (Lemmas 3.6 and 3.7 as stated, which remain valid).

**Rerun.** `alpha_cases.py`, copied fresh from `square/repo/code/n4/`: 23,933 boxes, 787 skipped,
smallest margin 3.3389e-7, RESULT True, 135 s. Matches the log. The five scripts in `repo/code/n4/` are
byte-identical to the ones I reran in the first pass, so those results (Lemma 9 Parts 1 and 2, and the
main-case alpha check, now optional) also stand.

**Constants.** k = 0.5613793224, P0 = sqrt2 + k, R k = 1, the identity N(sqrt6 + sqrt2) = 4K, |W| = k^2,
0.6730: all recomputed and all agree (errors below 1e-40).

## Small items, most serious first

1. LOW. Lemma 10.2, "Flux": "Each region is bounded by a closed rectifiable Jordan curve" needs one line
   of justification (in an H or X with one corner per region and no islands, each region's boundary is
   its trace arc plus two or three simple walls). Green's theorem for rectifiable Jordan curves then
   gives the zero flux.
2. LOW. Lemma 10.2, "Wulff": Figalli-Maggi-Pratelli state the inequality for an open bounded convex K
   containing the origin; W is closed. Say "the interior of W" (same support function). I confirmed the
   statement is Theorem 2.3 in their revised preprint, with integrand sup{x . nu : x in K} as used here.
3. LOW. Step 2 of Section 6 now relies on the companion three-region preprint for the volume-fixing
   lemma, while that paper relied on this one for the reflection step. The logic is not circular, but
   each paper leans on an unrefereed sibling. Consider including the short spanning-tree argument here.
4. LOW. The Maggi citations in Lemma 10.4 (Prop. 3.62, Thm. 14.1) could not be checked at the source
   (the book isn't reachable here); the statements quoted are the standard ones.

## Not done

- I did not recompile the .tex (pdflatex is not installed). The supplied PDF matches the .tex and its
  text has no unresolved references.
- Lean not rebuilt (no toolchain here).
- Cicalese-Leonardi-Maggi Theorem 5.2 still not read at the source (same as the first report).
