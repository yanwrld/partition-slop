# Handoff: status and next steps

Written by Claude for the next session or agent picking up this project. Read `README.md` first for the results; this file says where each piece stands and what to do next.

## Goal

**Make new discoveries.** The square into 3 and 4 is done; polishing it further is low value. Spend effort on results nobody has: first a full proof of the disk into 4 equal areas (Cañete–Ritoré Conjecture 5.2, open since 2004), then a proof for the square into 5 (Cox–Flikkema's candidate). Supporting work (rigor fixes, cleanup) is worth doing only when it unblocks one of these. When a side observation could itself be new (a closed form, a sharper bound, a lemma that generalizes), note it here with its status label.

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

1. **Disk Step 3, make it rigorous (small, do first).** It is the only thing keeping Theorem A conditional. Idea: each region is hyperbolically convex, so its boundary arc has angle $\theta_i\in[\theta_{\min},\theta_{\max}]\approx[0.486,1.933]$. Either reparametrize the H by its four ideal endpoints (arc angles in a compact window give a compact parameter set directly), or run a rigorous branch and bound on the harmonic-measure arc angles (`arcs.py`) over the complement of $s\le0.99$, $|b|\le0.95$, handling $|b|\to1$, $s\to1$ by a compactification or explicit limits. Then update `disk4.tex` (Theorem A, Table 1, Step 3), README and this file.
2. **Disk connectedness via the penalized route** (minimize $L+\mu\Delta$, $\mu\approx2.5$; see `disk4.tex` Section 7, item 3). Suggested order:
   - (iv) H at unequal areas: Lemma geod holds for any areas (leaf walls meet the circle at $90^\circ$, hence are geodesics whatever the pressures), so every stationary H is still $e^{i\alpha}M_b(H_s)$. Step (iv) is a 3-parameter branch and bound of $L+\mu\Delta$ over $(s,b)$ with `hgeom.py`/`hgeom_ad.py`, plus a mean-value argument near $H_{s^*}$ (pressure gap 0.215, so $\mu>0.43$ suffices locally).
   - (i) stray bound for penalized minimizers: with multiplier $\nu$ for $\sum a_i=\pi$ the dual bound splits region by region into a 2-variable rigorous search in $(a_i,T_i)$, reusing `stray/rkx.py`.
   - (ii) area window and (iii) layout bounds at unequal areas: bookkeeping.
   - Cheap structural lemma (standard sliding trick): rotating about the origin preserves the disk, so a stray piece on the circle bordering one other piece slides at zero cost until it hits a wall, giving an irregular minimizer; same for an island inside one piece (translate) and a lens on a circular wall (rotate about its centre). Rules out the simplest stray pieces.
   - Precedent: Engelstein, "The least-perimeter partition of a sphere into four equal areas", arXiv:0903.4097, proves connectedness in the sphere analogue. Read it first.
3. Square into 5: find the replacement for the "touches a side" step (the centre cell is an island); a calibration in aishvar's style may fit better than reflection plus Dido.
4. Read Tomonaga (1974) and Bleicher once available and update the novelty claims and credits. A quick web search (Dec 2026) found no proof of the square-3 or disk-4 results.
5. Optional: hand proof of the three-region case via the exact identity (note: the identity's side brackets are only locally nonnegative).

## Session log, 2026-12-12 (cleanup pass)

Everything below is committed on branch `claude/sharp-ritchie-tvz24r`.

- **Docs:** this file previously called disk Theorems A and B "proven"; now matches `disk4.tex`. READMEs use current theorem numbers, stale paths removed, $n=5$ uses $K=1+(2+\sqrt3)(\pi/3-1)$ and says the formula follows once the D4 layout is assumed. Lean comments renumbered (comments only).
- **Papers:** `square3` remark after Prop. 12.1 wrongly called the identity's brackets nonnegative (they go negative for large $|a|$, e.g. $\mathcal F(0.98,1.5)<\mathcal F_{\min}(0.98)$); reworded, never used in the proof. Slope bound 1.804 to 1.805; timings matched to logs. `disk4`: certificate uses $\Phi\ge\sqrt{\pi t}$ only for $t\le0.02$. `square4`: wording. All PDFs rebuilt (TeX Live installed via apt; build with `latexmk -pdf`).
- **Certificates:** float domain endpoints (0.99, 0.95 in `bb.py`; 0.1384 in `alpha_cases.py`; 0.092 in `cert_alpha.py`) and `rkx.lo/hi` now round outward (effects were ~1e-16, below every margin). All checks rerun and pass except `n4/verify_alpha.py` (30 min, original route only). New counts: `alpha_cases` 23,549 boxes, margin $9.3\times10^{-6}$; `cert_alpha` 93,597 boxes, margin $4.1\times10^{-7}$; disk checks identical.
- **Removed:** `n4/gmin.py`, ten unused explorations in `disk4/stray/`, duplicate `images/` (README shows `code/n5to10/overview_n5to10.png`).
- **Known, left as is:** ball-arithmetic code assumes monotonicity of `cap_area` (`budget.I_bounds`) and of $D(\psi)$ (`rkx.py`), justified in the paper but not checked in code. `n3/conn/constants.py` prints values, not only booleans.
- **Setup for a fresh session:** `pip install python-flint==0.9.0 mpmath scipy sympy numpy shapely matplotlib`; for PDFs, `apt-get install texlive-latex-recommended texlive-latex-extra texlive-pictures latexmk lmodern`.
