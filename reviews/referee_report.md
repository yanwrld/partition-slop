# Referee report: the two square-partition papers

Referee: an independent Claude session (no shared code with the authors). Date: 2026-12-12.
Scratch work: `square/verify/constants_check.py`, rerun outputs in `square/verify/rerun_logs/` (my own mpmath recomputation of every constant).
Reruns were done from fresh copies of the code outside the project folder, with python-flint 0.9.0.

## Paper 1: three equal areas (`square/n3/paper/square3.tex`)

**Verdict: verified, with one medium gap in exposition and small fixes.** I found no error that
changes a result.

Computer checks, rerun from a clean copy (all match the logs exactly):
- Lemma G away from the Y: 1,870 boxes passed, 31 inside N, 0 failures, least margin 2.0427e-6.
- Lemma G near the Y: 32,768 boxes, 0 failures, least minors 22.655 / 167.425 / 1227.63.
- Theorem alpha main case: 93,573 boxes (16,989 direct, 24,006 mean value, 5,719 anchor, 73 skipped), 0 failures, margin 4.142e-7.
- constants.py: all comparisons true.

Code read critically: gradients, Hessian entries, series remainders for h, theta bounds, coverage of
[0,1/2]x[0,1]x[-1.1,1.1] minus N, and the anchor logic in cert_alpha.py are correct; the local box
covers N with a 1e-12 margin.

Every constant recomputed independently (L*, y*, 0.7100552, table values, 1.7236, 3.8944, 1.6290,
c = 2.683215, A_S < 0.0919, 0.10018, 0.8707, 1.7414, slopes 2.552 and 1.804, 3.4472 > 3.2466): all agree.

Errors and gaps, most serious first:
1. MEDIUM. Section "Reflection, regularity, corners": the reflection and corner steps of the regularity
   argument are only cited to the unrefereed four-region note (its Section 7). The argument is short;
   write it out. The four-region paper's Step 3 (Section "Existence, and no walls at the corners")
   already does, including the exterior-chamber point for CLM's competitors, and can be adapted.
2. LOW. Around line 263: the arc over a chord of length 1/2 with half-angle 30 degrees has radius 1/2,
   not 1 (the doubled wall has radius 1). The derivative values stated there are right.
3. LOW. Lemmas C and E assume the trace lies in one side "up to finitely many points"; state how
   pinch points of the complement's trace are handled. Harmless in every place the lemmas are used.
4. LOW. Euler count: "add the four corners as vertices" double-counts a corner where a wall ends.
   E = V + 2 is unaffected; reword.
5. LOW (code). `dido.sin_max` takes Python `max()` of Arb balls, which is not rigorous when balls overlap
   (effect about 1e-24, far below every margin); use `arb.union(...).upper()`. Several scripts insert the
   project folder into `sys.path`, so a "clean copy" still imports the project's `dido.py`.

Citations: Howards-Hutchings-Morgan Section 7 checked at the source: for any flat torus with shortest
closed geodesic a, discs are optimal for area up to a^2/pi (credited to Howards' thesis); this is what
the paper uses. Cicalese-Leonardi-Maggi Theorem 5.2: the copy I could open stops in Section 4, so I could
not read the theorem itself; its definition (1.15) is stated for clusters in R^n, and the papers apply
it near a point, which needs the local (open-set) version. Maggi's book: not reachable here.

## Paper 2: four equal areas (`square/proof/paper/square_four.tex`)

**Verdict: verified, with small fixes only.** I found no error that changes a result.

Computer checks, rerun from a clean copy:
- Lemma 9 Part 1: 393,175 boxes, 1,241 inside N, margin 1.390127e-8, smallest width 1/256. Matches.
- Lemma 9 Part 2 (local4): True, 35,544 boxes, deepest 2, least determinant 0.003521926. Matches.
- Theorem alpha, all non-main layouts: 23,933 boxes, 787 skipped, margin 3.3389e-7, True. Matches.
- Theorem alpha, main case: check_N true (kappa in [0.39321, 0.72955]), 713,621 boxes, 1,066 inside N, margin 1.3573e-9, smallest width 1/512, True. Matches.

Code read critically: the dual-Dido bound, admissibility checks, centred forms, the closed-form Hessian
in local3/local4, the penalty bound B^alpha_r + 0.79|delta| >= B^{1/4}_r - (1/r - 0.79)^+ A, and every
case bound in alpha_cases.py are correct; coverage of [0,1]^4 minus N is complete (no dyadic gap near
u +/- 0.02); the code's area range (0.1384, 0.2768) contains the paper's (0.13835, 0.2767).

Hand checks: Dido and dual-Dido lemmas, reflection, crossing, one-arc and every-region lemmas, the Euler
count and the four layouts, every row of the H/X table (including that the listed patterns are all the
cases), the corner-region lemma, Phi(c*) = P0 with zero gradient, dB/dr = 0 being exactly K u^2 = 1/4,
Steps 1-3 of connectedness, the transcendence argument, and the regularity steps.

Every constant recomputed independently (K and both closed forms, a, u, R, P0, the short form of P0,
N^2 = 4K(1+t-sqrt3), |TL| = 1/4, B_R(u,u) = pi R/6, 1.2533, 0.8862, 2.1395, 2.0129, 2.2156, 2.5066,
3.0700, 2.6587, 2.7725, 2.2725, c = 2.936697, A_S < 0.13835, 0.13983): all agree.

Errors and gaps, most serious first:
1. LOW (text vs code). Lemma "corner region" says G_R is the bound of Lemma "every region". With unequal
   areas that lemma gives min(F(x_R), F(x_min)), but verify_alpha.py uses min(sqrt(pi alpha), 1). The code
   is right, because a main-case corner region has a one-arc trace with exactly one corner, so Lemma
   "one-arc trace" (k = 1) gives sqrt(pi alpha). Fix the text to cite that lemma.
2. LOW. Euler count: islands are defined as bounded faces of the junction graph, which misses an island
   bounded by a single closed wall with no junction. The island bounds use only area and empty trace,
   so define z as the number of regions whose closure misses the boundary and treat them first.
3. LOW. Regularity Step 3: spell out the case of a ball B not centred on the mirror lines (the symmetric
   hull is then up to four balls); the argument goes through as written.
4. LOW. Section "Cited results": "All 39 theorems" but `lean/axioms.log` lists 41, all with only the
   three standard axioms. I could not rebuild the Lean files (no Lean toolchain here).

Citations: as for paper 1 (Howards-Hutchings-Morgan confirmed; CLM Theorem 5.2 text not reachable).

## Not done
- pdflatex is not installed, so neither .tex file was recompiled (not installed, as asked).
- Lean was not rebuilt (no toolchain).
