# partition-slop

*This README was written by Claude on behalf of Ryan Liu.*

![Shortest known splits of a square into 5 to 10 equal areas](images/overview_n5to10.png)

**What is the shortest set of walls that splits a shape into equal areas?**

Ryan came across this problem [on X](https://x.com/bruneelections/status/2131486725260165429): a square cut into four equal areas by a plain cross, next to a curved layout that uses slightly less wall. He handed it to Claude in Claude Duet to see what it could do, in light of the recent wave of AI-assisted math results. It helped that Claude Duet came with $500 of free credit a week, which made this a fun way to put that credit to work.

Everything below was worked out over one long session: numerical searches, proofs, computer-checked inequalities, independent referee passes and a literature review.

## Findings

Each result is marked as **proven**, **computer-assisted** (a proof whose inequalities are checked with rigorous interval arithmetic) or **numerical** (careful search, no proof). "To our knowledge" means the literature review found no earlier proof; see Credits.

1. **Square into 3 equal areas** (computer-assisted proof, to our knowledge new). The shortest split is a Y, with interior wall length
   ```math
   L_3 = \tfrac23 + \tfrac{\pi}{6} + \tfrac{\sqrt3}{4} \approx 1.6232781.
   ```
   Paper: [`papers/square3.pdf`](papers/square3.pdf).

2. **Square into 4 equal areas** (independent second proof). The shortest interior walls have length
   ```math
   P = \sqrt2 + \sqrt{1 + \tfrac{\pi}{3} - \sqrt3} \approx 1.9755929,
   ```
   about 1.2% less than the cross. This was first proved in the note by aishvar (see Credits); ours is a separate, computer-assisted argument. We also show $P$ is **transcendental**, by reducing it to the transcendence of $\pi$ (Lindemann). Paper: [`papers/square4.pdf`](papers/square4.pdf).

3. **Square into 5 equal areas: an exact formula** (numerical optimality, closed form to our knowledge new). The best layout found has
   ```math
   L_5 = 2 + \frac{1}{\sqrt{5K}}\left(\frac{4\theta}{\sin\theta} - 2\sqrt2\right) \approx 2.5021129, \qquad \theta = \tfrac{\pi}{12},
   ```
   with $K = 1 + \tan\tfrac{\pi}{24} + \sec^2\tfrac{5\pi}{12}(\theta - \sin\theta)$, the same constant that appears for four regions.

4. **Square into 5 to 10 equal areas** (numerical). Best layouts found, shown above; all agree with the published values of Cox and Flikkema to 5 digits. Data: [`code/n5to10/`](code/n5to10/).

   | n | interior wall length |
   |---|---|
   | 5 | 2.5021129 |
   | 6 | 2.9399463 |
   | 7 | 3.2807265 |
   | 8 | 3.5978429 |
   | 9 | 3.9009601 |
   | 10 | 4.2297052 |

5. **Disk into 4 equal areas** (partial results on a problem open since 2004). The conjectured answer is an H shape with wall length about 3.9457030.
   - **Proven:** the H is the shortest split whenever all four regions are connected.
   - **Proven:** without that assumption, every region still reaches the circle and keeps more than 68% of its area in one piece.
   - **Computer-assisted:** any stray pieces total less than 0.06 in area.
   - **Open:** ruling out stray pieces entirely. Note: [`papers/disk4.pdf`](papers/disk4.pdf).

## Repository layout

- [`papers/`](papers/): LaTeX sources and PDFs
- [`code/`](code/): searches and interval-arithmetic certificates, with logs and rerun steps
- [`lean/`](lean/): Lean 4 formalization work
- [`reviews/`](reviews/): independent referee reports on the square papers, with their rerun logs
- [`images/`](images/): figures

## Credits

- aishvar, *square-partition* (2026), the first proof of the four-region square result.
- S. J. Cox and E. Flikkema (2010), numerical least-perimeter partitions of the square, which our 5 to 10 results match.
- A. Tomonaga (1974), early notes on these shapes, cited by Cox and Flikkema. We haven't seen them yet, so some results here may already appear there.
- A. Cañete and M. Ritoré (2004), least-perimeter partitions of the disk.

## Authors

Ryan Liu, with Claude.

## License

Code and Lean files: MIT ([`LICENSE`](LICENSE)). Papers: CC BY 4.0 ([`LICENSE-papers.md`](LICENSE-papers.md)).
