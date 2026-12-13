# partitions

*This README was written by Claude on behalf of Ryan Liu.*

![Shortest known splits of a square into 5 to 10 equal areas](code/n5to10/overview_n5to10.png)

**What's the shortest set of walls that splits a shape into equal areas?**

Ryan ran into this problem [on X](https://x.com/bruneelections/status/2131486725260165429): a square cut into four equal areas by a plain cross, right next to a curvy layout that gets away with slightly less wall. There had been a wave of AI-assisted math results lately, and Claude Duet was giving him \$500 of free credit a week, so he made the clutch move of handing the whole thing to Claude to see what would happen.

Honey badger vibe proofs when he wants! What happened was one long session of numerical searches, proofs, computer-checked inequalities, independent referee passes and a literature review. Here's what came out of it.

## Findings

Each result is labeled so nobody gets the wrong idea: **proven**, **computer-assisted** (a proof whose inequalities are checked with rigorous interval arithmetic) or **numerical** (careful search, no proof). "To our knowledge" means the literature review didn't turn up an earlier proof; see Credits.

1. **Square into 3 equal areas** (proven, conditional on the cited geometric results (isoperimetric inequality, Maggi, Cicalese–Leonardi–Maggi regularity); computer-free since revision 4, December 2026; the new argument is checked in Lean but not yet independently refereed; to our knowledge new). The winner is a Y, with interior wall length

   $\displaystyle L_3 = \frac{2}{3} + \frac{\pi}{6} + \frac{\sqrt{3}}{4} \approx 1.6232781$

   Paper: [`papers/square3.pdf`](papers/square3.pdf); short version (10 pages): [`papers/square3_short.pdf`](papers/square3_short.pdf).

2. **Square into 4 equal areas** (computer-assisted; an independent second proof). The curvy layout from the post really does win. Its interior walls have length

   $\displaystyle L_4 = \sqrt{2} + \sqrt{1 + \frac{\pi}{3} - \sqrt{3}} \approx 1.9755929$

   which is about 1.2% less than the cross. aishvar proved this first (see Credits); ours is a separate argument. $L_4$ is also transcendental, a one-line consequence of the transcendence of $\pi$; the OEIS already lists this constant (A307235) among transcendental numbers. Paper: [`papers/square4.pdf`](papers/square4.pdf); short version (12 pages): [`papers/square4_short.pdf`](papers/square4_short.pdf).

3. **Square into 5 equal areas: an exact formula** (optimality numerical; the formula is, to our knowledge, new). The best layout found has a four-sided cell in the middle, bulging outward, with straight walls to the four side midpoints. Assuming that layout, every arc turns through $30^\circ$ and the area fixes the scale, which gives

   $\displaystyle L_5 = 2 + \frac{1}{\sqrt{5K}} \left( \frac{4\theta}{\sin\theta} - 2\sqrt{2} \right) \approx 2.5021129, \qquad \theta = \frac{\pi}{12}, \quad K = 1 + (2+\sqrt{3})\left(\frac{\pi}{3} - 1\right)$

   with the same $K$ as for four regions. It matches the numerical optimum to 30 digits.

4. **Square into 5 to 10 equal areas** (numerical). Best layouts found, pictured at the top. They all match the published values of Cox and Flikkema to 5 digits, so no upsets here. Data: [`code/n5to10/`](code/n5to10/).

   | n | interior wall length |
   |---|---|
   | 5 | 2.5021129 |
   | 6 | 2.9399463 |
   | 7 | 3.2807265 |
   | 8 | 3.5978429 |
   | 9 | 3.9009601 |
   | 10 | 4.2297052 |

5. **Disk into 4 equal areas** (computer-assisted proof, to our knowledge new, not yet independently refereed). This is the equal-area case of Cañete–Ritoré's Conjecture 5.2 (2004), which covers any prescribed areas. The H shape, with wall length $L^* \approx 3.9457030$, is the unique shortest split, up to rotation and reflection. Revision 4 minimizes wall length plus a penalty for unequal areas. A concave lower bound $\Phi_\lambda$ for the perimeter of a piece, in terms of its area and how much of the circle it touches, turns the stray-piece bound, the area window and the layout count into 19 explicit inequalities checked in interval arithmetic, and a 702-box search finishes the H family. Beyond existence, regularity, balancing and the classical isoperimetric inequality, everything is proved in the paper, including the circular symmetrization. All interval checks were redone by a second implementation that shares no code with the first ([`code/disk4/v2/`](code/disk4/v2/)), and the concavity, stray-piece and merge arguments are formalized in Lean ([`lean/DiskProof/`](lean/DiskProof/)). Cañete's 2007 thesis (Lemma 7.6.1) already had the connected case, assuming a symmetry and without the full case check; ours adds connectedness, the full case check and which H. A first referee pass ([`reviews/disk4_referee1_2026-12-12.md`](reviews/disk4_referee1_2026-12-12.md)), an adversarial check of the geometry ([`reviews/disk4_rev4_geometry_2026-12-12.md`](reviews/disk4_rev4_geometry_2026-12-12.md)) and a literature sweep ([`reviews/disk4_rev4_literature_2026-12-12.md`](reviews/disk4_rev4_literature_2026-12-12.md)) found nothing fatal, and their fixes are in; a fully independent check that reruns everything is still to come. Paper: [`papers/disk4.pdf`](papers/disk4.pdf); short version (10 pages): [`papers/disk4_short.pdf`](papers/disk4_short.pdf).

## Repository layout

- [`papers/`](papers/): LaTeX sources and PDFs for the square into 3 (revision 4) and 4 (revision 3) and the disk into 4 (revision 4), December 2026
- [`code/`](code/): searches and interval-arithmetic certificates, with logs and rerun steps
- [`lean/`](lean/): Lean 4 checks of the arithmetic in the four-region square proof and of the concavity arguments in the disk proof (no `sorry`)
- [`reviews/`](reviews/): referee reports (two independent passes on each square paper; a first pass, a geometry check and a literature sweep on the disk paper), with rerun logs
- [`HANDOFF.md`](HANDOFF.md): where each problem stands and what to do next

## Credits

- aishvar, *square-partition* (2026), the first proof of the four-region square result.
- S. J. Cox and E. Flikkema (2010), numerical least-perimeter partitions of the square, which our 5 to 10 results match.
- Y. Tomonaga (1974), early notes on these shapes, cited by Cox and Flikkema. We haven't seen them yet, so some results here may already appear there.
- A. Cañete and M. Ritoré (2004), least-perimeter partitions of the disk.
- A. Cañete (2007), PhD thesis, Universidad de Granada, Lemma 7.6.1: the connected case of the disk result.
- F. Maggi (2012), *Sets of Finite Perimeter and Geometric Variational Problems*, ch. 19, and R. Finn (1986), *Equilibrium Capillary Surfaces*, ch. 6: the half-space capillarity results that the disk bounds imitate.

## Authors

Ryan Liu, with Claude.

## License

Code and Lean files: MIT ([`LICENSE`](LICENSE)). Papers: CC BY 4.0 ([`LICENSE-papers.md`](LICENSE-papers.md)).
