# Referee report: three-region paper, v2 (square3.tex, 858 lines, 20 pages)

Referee pass of square/n3/paper/v2/square3.tex and the code in square/n3/,
done from a fresh copy (a scratch folder). Papers and code were not edited.

## Verdict
Verified. All five points from the first report are fixed, and the fixes are correct. The new Section 8 material
(volume fixing, almost-minimality with holes, the mirror-line lemma, the reflection proposition, the use of
CLM Theorem 5.2 in an open set, and the corner and side argument) checks out line by line. Every computer check
reruns from a fresh copy with results identical to the paper and the logs. Nothing found needs a v3; the items
below are one-sentence clarifications.

## First-pass points: status
1. (was MEDIUM) Reflection and corner steps only cited: now written out in 8.4 to 8.6. Checked, correct (details below).
2. (LOW) Radius wording in the main case: fixed. Side terms are arcs of radius 1/2 on chord x in the unfolded
   bound, which is radius 1 for the doubled wall; the proof of Theorem (Tidy splits) now says exactly this.
3. (LOW) Pinch points in Lemmas C, D, E: fixed ("apart from finitely many points", pinch-point paragraph added).
4. (LOW) Euler corner double count: fixed. b counts distinct wall ends or corners, a corner with a wall end once,
   so dQ has b edges and (V+b)-(E+b)+4=2 gives E=V+2. Correct (b>=1 always holds).
5. (LOW) Code: sin_max now compares the exact upper end points of two radius-zero balls (rigorous; the pi/2 case
   returns 1). All scripts import dido.py from their own folder; no /mnt path remains in any .py file.

## Section 8, checked line by line
- Existence (8.1): fine.
- Lemma (Volume fixing): Step 1 connectivity via P(G;intQ)=0 in a connected open set: correct. Step 3:
  (1/r) times the integral of div T over E_j tends to +1, -1, 0, using that psi is radial so its integral over any
  line through 0 is 1; columns sum to 0; reduced tree incidence matrix has determinant +-1: correct. Step 4:
  |f_t(F_j)| = |F_j| + V_j(t) - 1/3 since f_t maps each disk onto itself and F=E there: correct. Step 5: the
  stretch bound; f_t fixes the disk boundaries pointwise so nothing is lost on the circles: correct.
- Almost-minimality and competitors with a hole (8.3): a disk of radius r0<d0/2 cannot meet both families;
  localisation of P(E)<=P(F)+C sum|F_i delta E_i| to B: correct. Giving the hole to F_1 deletes only the F_0|F_1
  interface: correct.
  CLM normalisation now confirmed at the source (arXiv 1409.6652, eqs. (1.12), (1.15), (1.16)): the cluster
  perimeter is (1/2) sum_{h=0}^N P(E(h);F) and d = (1/2) sum |E(h) delta F(h)|. So the inequality in the paper,
  divided by 2, says E is (Lambda, r0)-minimizing, not just (2 Lambda, r0). The paper's hedge "the constant only
  improves" is therefore right; see L1.
- Lemma (No length on the mirror lines): g_*T has div(g_*T)(z) = div T(gz) because g is a symmetric
  orthogonal involution; symmetrised field has T1=0 on x=0 and T2=0 on y=0; cutoff terms bounded by 2M on strips
  of width 4 eps, so dominated convergence applies; mollification inside the quadrants: correct.
- Proposition (reflection at the corners): removing the hole, folding each image into Q, applying the almost-minimality inequality in g(B), and summing
  over the four g: correct, including disks centred off the mirror lines (each fold changes E only in g(B)).
  The conclusion (2 Lambda, r0)-minimizing in W is correct and, with CLM's normalisation, can be sharpened to Lambda.
- Regularity (8.5): Theorem 5.2 and Definition 5.1 now checked in the authors' accepted manuscript
  (iris.unitn.it/bitstream/11572/228714/8/1409.6652.pdf): "If E is a (Lambda, r0)-minimizing cluster in
  A subset R^2, then E is a C^{1,1}-cluster in A", with curvature bound Lambda, triple junctions at 120 degrees and
  the diameter statement. The paper's quotation matches. Squares of side 0.55 at the corners are compact in
  W=(-0.6,0.6)^2 and cover Q, so finitely many curves: correct.
- Corners and sides (8.6): interior-of-curve case (tangent line is an axis, then the other reflection swaps the
  two sides of the curve while fixing each chamber) and junction case (each involution of the three rays fixes
  one, giving rays along both axes, at 90 not 120 degrees): correct. Sides: right angles, no junction on a side,
  no wall along a side: correct. Every side point is within 1/2 of a corner on that side, so its W applies.

## Rest of the paper
Sections 4 to 7 and 9 to 12 reread. The main-case critical point (partial_y Phi = 2(-1/4)+2(-1/4)+1 = 0) and the
Step 1 function h(s) (both branches, value c/6 at 1/6, slope sqrt(6 pi)=4.34 > c) recomputed by hand and in
constants_check.py. Step 2 bounds (|delta_i| <= A_S, sum|delta_i| <= 2 sum b_k) and Step 3 (b < pi/(16*1.4^2) =
0.10018) correct. HHM Section 7 rechecked at the source: on a flat torus with shortest closed geodesic a the
minimizers are a disc, a band with geodesic boundary of perimeter 2a, or the complement of a disc. Lemma (One cell)
uses the disc and band cases, and both are there (my first report mentioned only the disc case; the band case is
also in the source).

## Low items (wording only)
- L1. Section 8.3/8.4: since CLM's perimeter and distance both carry the factor 1/2, E (and D) is
  (Lambda, r0)-minimizing; the paper may state this instead of "2 Lambda, and if their perimeter carries 1/2 the
  constant only improves". Also, CLM say the minimality (1.15) "can be easily localized to a given open set" but
  never write the localised version; the paper's reading (balls compactly inside A, radius below r0) is the
  natural one and could be said in one sentence as the authors' convention.
- L2. Lemma (Volume fixing): C_1 comes from the inverse function theorem for one family; take the larger of the two
  families' constants. One phrase.
- L3. Mirror-line lemma, proof: "P(D_i; .) is a measure, so it suffices..." assumes finite perimeter, which the argument
  itself proves (the supremum is bounded by sum_g P(D_i; W n g(intQ)) <= 4 P(E_i; intQ)). Reorder or add a clause.
- L4. Section 9 Step 2: say that the merged region is the interior of the closure of C union R_j, so the deleted
  walls become interior points and N_f is in class A (same in v1).

## Computer checks rerun from a fresh copy (a scratch folder, logs in rerun_logs/v3_*)
- cert_far.py 0.02: 1870 passed, 31 inside N, 0 fail, least margin 2.042698559678549e-06. Matches far_run.log and the paper.
- cert_local.py 0.02: 32768 boxes, 0 fails, least minors 22.6554, 167.4254, 1227.6337. Matches.
- conn/constants.py: all True (c, A_S bound 0.0918884, 0.10018, 1.74146, slopes 2.5512 and 1.8040, 3.4472 > 3.2466).
- conn/cert_alpha.py 1.4 0.092: 93573 boxes (16989 direct, 24006 mean value, 5719 anchor, 73 skipped), 0 fail,
  least margin 4.1420841646877156e-07, 53.5 s. Matches alpha_run.log and the paper.
- The sin_max fix leaves every count and margin unchanged, as expected.

## Not done, or not reachable
- pdflatex is not installed, so the .tex was not recompiled (not installed, as asked). The supplied PDF (20 pages,
  same timestamp as the .tex) has no "??"; every \ref has a \label and every \cite a \bibitem.
- Maggi's book could not be checked at the source (Ch. 12, Thm 15.5, Props 17.1 and 17.8, Ch. 29); these are
  standard and used as stated.
