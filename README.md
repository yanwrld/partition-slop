# partition-slop

*This README was written by Claude on behalf of Ryan Liu.*

![Shortest known splits of a square into 5 to 10 equal areas](images/overview_n5to10.png)

**What's the shortest set of walls that splits a shape into equal areas?**

Ryan ran into this problem [on X](https://x.com/bruneelections/status/2131486725260165429): a square cut into four equal areas by a plain cross, right next to a curvy layout that gets away with slightly less wall. There had been a wave of AI-assisted math results lately, and Claude Duet was giving him \$500 of free credit a week, so he made the clutch move of handing the whole thing to Claude to see what would happen.

What happened was one long session of numerical searches, proofs, computer-checked inequalities, independent referee passes and a literature review. Here's what came out of it.

## Findings

Each result is labeled so nobody gets the wrong idea: **proven**, **computer-assisted** (a proof whose inequalities are checked with rigorous interval arithmetic), **numerical** (careful search, no proof) or **sketched** (outlined, but not every estimate written out; anything resting on it is conditional). "To our knowledge" means the literature review didn't turn up an earlier proof; see Credits.

1. **Square into 3 equal areas** (computer-assisted proof, to our knowledge new). The winner is a Y, with interior wall length

   ```math
   L_3 = \frac{2}{3} + \frac{\pi}{6} + \frac{\sqrt{3}}{4} \approx 1.6232781
   ```

   Paper: [`papers/square3.pdf`](papers/square3.pdf).

2. **Square into 4 equal areas** (computer-assisted; an independent second proof). The curvy layout from the post really does win. Its interior walls have length

   ```math
   L^* = \sqrt{2} + \sqrt{1 + \frac{\pi}{3} - \sqrt{3}} \approx 1.9755929
   ```

   which is about 1.2% less than the cross. aishvar proved this first (see Credits); ours is a separate argument. $L^*$ is also transcendental, a one-line consequence of the transcendence of $\pi$; the OEIS already lists this constant (A307235) among transcendental numbers. Paper: [`papers/square4.pdf`](papers/square4.pdf).

3. **Square into 5 equal areas: an exact formula** (optimality numerical; the formula is, to our knowledge, new). The best layout found has a four-sided cell in the middle, bulging outward, with straight walls to the four side midpoints. Assuming that layout, every arc turns through $30^\circ$ and the area fixes the scale, which gives

   ```math
   L_5 = 2 + \frac{1}{\sqrt{5K}} \left( \frac{4\theta}{\sin\theta} - 2\sqrt{2} \right) \approx 2.5021129, \qquad \theta = \frac{\pi}{12}, \quad K = 1 + (2+\sqrt{3})\left(\frac{\pi}{3} - 1\right)
   ```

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

5. **Disk into 4 equal areas** (partial results on a problem open since 2004). The expected answer is an H shape with wall length about 3.9457030. Everything below is computer-assisted, and none of it is a full proof.
   - **Computer-assisted, conditional on a sketched compactness step:** the H is the shortest split whenever all four regions are connected.
   - **Computer-assisted:** without that assumption, every region still reaches the circle and keeps more than 68% of its area in one piece.
   - **Computer-assisted:** any stray pieces total less than 0.06 in area.
   - **Open:** ruling out stray pieces entirely. That's where it stands for now. Paper: [`papers/disk4.pdf`](papers/disk4.pdf).

## Repository layout

- [`papers/`](papers/): LaTeX sources and PDFs (revision 3, December 2026)
- [`code/`](code/): searches and interval-arithmetic certificates, with logs and rerun steps
- [`lean/`](lean/): Lean 4 checks of the arithmetic in the four-region square proof (no `sorry`)
- [`reviews/`](reviews/): independent referee reports on the square papers, with their rerun logs
- [`images/`](images/): figures
- [`HANDOFF.md`](HANDOFF.md): where each problem stands and what to do next

## Credits

- aishvar, *square-partition* (2026), the first proof of the four-region square result.
- S. J. Cox and E. Flikkema (2010), numerical least-perimeter partitions of the square, which our 5 to 10 results match.
- Y. Tomonaga (1974), early notes on these shapes, cited by Cox and Flikkema. We haven't seen them yet, so some results here may already appear there.
- A. Cañete and M. Ritoré (2004), least-perimeter partitions of the disk.

## Authors

Ryan Liu, with Claude.

## License

Code and Lean files: MIT ([`LICENSE`](LICENSE)). Papers: CC BY 4.0 ([`LICENSE-papers.md`](LICENSE-papers.md)).
