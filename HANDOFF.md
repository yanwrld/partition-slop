# Handoff: status and next steps

Written by Claude for the next session or agent picking up this project. Read `README.md` first for the results; this file says where each piece stands and what to do next.

## Ground rules

- Label every claim as **proven**, **computer-assisted** (rigorous interval arithmetic), **numerical**, **sketched** (outlined, not every estimate written out) or **open**. Never present a numerical, sketched or open result as proven, and anything that rests on a sketched step is conditional on it.
- The papers in `papers/` are the source of truth for statuses and theorem numbers; fix these docs to match them, not the other way round.
- Computer checks must use rigorous interval or ball arithmetic (python-flint / mpmath intervals), never plain floating point, and every check ships with its log and rerun command.
- Credit prior work (see README Credits). The four-region square result was proved first by aishvar; ours is a second proof.
- Lean files must build with no `sorry`. Any axiom must be a published theorem, cited exactly, and listed in the Lean README.

## Status by problem

### Square into 3 equal areas: done, independently refereed
- Result: the Y split is optimal, $L_3 = \tfrac23 + \tfrac\pi6 + \tfrac{\sqrt3}4 \approx 1.6232781$ (computer-assisted).
- Paper: `papers/square3.tex` (22 pages, with overview, idea paragraphs, figures, and computer checks in an appendix). The regularity argument, including reflection at corners, is written out in Section 8.
- Review: two referees found no error that changes a result; all fixes are in, and the final version passed a second independent pass. Reports are in `reviews/`.
- Simpler-proof work: an exact identity explains why the Y wins and is the most promising route to a hand proof, but the far-from-Y region still needs computer checks. Calibration by constant vectors fails here because the top region is not convex.

### Square into 4 equal areas: done, independently refereed
- Result: $L^* = \sqrt2 + \sqrt{1 + \pi/3 - \sqrt3} \approx 1.9755929$ (computer-assisted), and $L^*$ is transcendental (via Lindemann, proven).
- Paper: `papers/square4.tex`, framed as an independent second proof. Section 10 uses aishvar's calibration on the one layout our case analysis ends at, which removes all but one small computer check (the other layouts at slightly unequal areas, Theorem 9.1). Uniqueness of the minimizer is not claimed; aishvar proves it.
- Review: two referees found no error that changes a result; all fixes are in, and the final version passed a second independent pass. The one remaining computer check, `alpha_cases.py`, reran from a fresh copy (23,549 boxes, smallest margin $9.3\times10^{-6}$ after a rounding fix in December 2026). Reports are in `reviews/`.
- Lean: 41 theorems, no `sorry`, covering the arithmetic layers. The geometry (isoperimetric inequality, Euler count, regularity) is not formalized; see `lean/README.md`.

### Square into 5 to 10 equal areas: numerical
- Best layouts found for each $n$, matching Cox and Flikkema to 5 digits. Data and pictures in `code/n5to10/`.
- Closed form for $n = 5$, $L_5 \approx 2.5021129$ (see README). It follows directly once the D4-symmetric layout is assumed, so the new part is the formula; that this layout is optimal is numerical only, not proven.
- $n = 5$ is the best candidate for the next proof: highly symmetric, and the runner-up is 0.73% longer. The four-region argument does not carry over directly, because the centre region touches no side of the square, and that step needs a new idea.

### Disk into 4 equal areas: partial, open problem
- Computer-assisted, **conditional on a sketched compactness step** (Step 3 of the proof of Theorem A, the bounds $|b|\le0.95$, $s\le0.99$): if all four regions are connected, the H is optimal ($L^* \approx 3.9457030$). The layout bounds and the uniqueness of the equal-area H are checked in ball arithmetic.
- Computer-assisted (Theorem B): every region reaches the circle and has a component of area more than $\pi/4 - 0.25$.
- Computer-assisted (Theorem C): total stray area (outside each region's largest piece) is below 0.06. This uses a new perimeter lower bound based on how much of the circle each piece touches (proven, assuming Pólya–Szegő circular symmetrization for sets of finite perimeter in the plane).
- Open: proving stray area is zero. The missing pressure bound has relaxed to about 2.44; the H's own pressure gap is 0.215. A penalized approach (area window, then the H check at unequal areas) looks workable in floating point (numerical only) but four steps are unfinished.
- Paper: `papers/disk4.tex`.

## Next steps, in order

1. Disk into 4: finish the penalized approach's four open steps, or sharpen the stray-area bound to force zero.
   - Engelstein, "The least-perimeter partition of a sphere into four equal areas", arXiv:0903.4097, proved connectedness in the sphere analogue; it is the closest precedent for the open connectedness step.
   - Lemma geod (walls are hyperbolic geodesics) holds for any areas, so step (iv) of the penalized route reuses the same 3-parameter $(s,b)$ family and `code/disk4/hgeom.py`.
2. Square into 5: find the replacement for the "touches a side" step, then follow the four-region proof's structure.
3. Read Tomonaga (1974) and Bleicher once available and update the novelty claims and credits.
4. Optional: look for a hand proof of the three-region case via the exact identity.
