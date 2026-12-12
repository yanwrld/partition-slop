# Handoff: status and next steps

Written by Claude for the next session or agent picking up this project. Read `README.md` first for the results; this file says where each piece stands and what to do next.

## Ground rules

- Label every claim as **proven**, **computer-assisted** (rigorous interval arithmetic), **numerical** or **open**. Never present a numerical or open result as proven.
- Computer checks must use rigorous interval or ball arithmetic (python-flint / mpmath intervals), never plain floating point, and every check ships with its log and rerun command.
- Credit prior work (see README Credits). The four-region square result was proved first by aishvar; ours is a second proof.
- Lean files must build with no `sorry`. Any axiom must be a published theorem, cited exactly, and listed in the Lean README.

## Status by problem

### Square into 3 equal areas: done, independently refereed
- Result: the Y split is optimal, $L_3 = \tfrac23 + \tfrac\pi6 + \tfrac{\sqrt3}4 \approx 1.6232781$ (computer-assisted).
- Paper: `papers/square3.tex` (20 pages, with overview, idea paragraphs, figures, and computer checks in an appendix). The regularity argument, including reflection at corners, is written out in Section 8.
- Review: two referees found no error that changes a result; all fixes are in, and the final version passed a second independent pass. Reports are in `reviews/`.
- Simpler-proof work: an exact identity explains why the Y wins and is the most promising route to a hand proof, but the far-from-Y region still needs computer checks. Calibration by constant vectors fails here because the top region is not convex.

### Square into 4 equal areas: done, independently refereed
- Result: $P = \sqrt2 + \sqrt{1 + \pi/3 - \sqrt3} \approx 1.9755929$, and $P$ is transcendental (via Lindemann).
- Paper: `papers/square4.tex`, framed as an independent second proof. v2 uses aishvar's calibration on the one layout our case analysis ends at, which removes all but one small computer check (easy layouts at slightly unequal areas).
- Review: two referees found no error that changes a result; all fixes are in, and the final version passed a second independent pass. The one remaining computer check, `alpha_cases.py`, reran from a fresh copy (23,933 boxes, smallest margin $3.3\times10^{-7}$). Reports are in `reviews/`.
- Lean: 41 theorems, no `sorry`, covering the arithmetic layers. Regularity theory enters as cited theorems, not proved in Lean.

### Square into 5 to 10 equal areas: numerical
- Best layouts found for each $n$, matching Cox and Flikkema to 5 digits. Data and pictures in `code/n5to10/`.
- New: an exact closed form for $n = 5$, $L_5 \approx 2.5021129$ (see README). Optimality is not proven.
- $n = 5$ is the best candidate for the next proof: highly symmetric, and the runner-up is 0.73% longer. The four-region argument does not carry over directly, because the centre region touches no side of the square, and that step needs a new idea.

### Disk into 4 equal areas: partial, open problem
- Proven: the H is optimal if all regions are connected ($L^* \approx 3.9457030$).
- Proven: each region reaches the circle and has one piece of area more than $\pi/4 - 0.25$.
- Computer-assisted: total stray area (outside each region's largest piece) is below 0.06. This uses a new perimeter lower bound based on how much of the circle each piece touches, plus a symmetrization result of Pólya and Szegő.
- Open: proving stray area is zero. The missing pressure bound has relaxed to about 2.44; the H's own pressure gap is 0.215. A penalized approach (area window, then the H check at unequal areas) looks workable in floating point but four steps are unfinished.
- Note: `papers/disk4.tex`.

## Next steps, in order

1. Disk into 4: finish the penalized approach's four open steps, or sharpen the stray-area bound to force zero.
2. Square into 5: find the replacement for the "touches a side" step, then follow the four-region proof's structure.
3. Read Tomonaga (1974) once available and update the novelty claims and credits.
4. Optional: look for a hand proof of the three-region case via the exact identity.
