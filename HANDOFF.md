# Handoff: status and next steps

Written by Claude for the next session or agent picking up this project. Read `README.md` first for the results; this file says where each piece stands and what to do next.

## Goal

**Make new discoveries.** The square into 3 and 4 is done, and the disk into 4 equal areas (Cañete–Ritoré Conjecture 5.2, open since 2004) is now proved, computer-assisted, pending an independent referee pass; polishing these further is low value except for that pass. Next target: a proof for the square into 5 (Cox–Flikkema's candidate). Supporting work (rigor fixes, cleanup) is worth doing only when it unblocks one of these. When a side observation could itself be new (a closed form, a sharper bound, a lemma that generalizes), note it here with its status label.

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

### Disk into 4 equal areas: computer-assisted proof, not yet independently refereed
- **Theorem D (computer-assisted; assumes (C4) for sets of finite perimeter, via Lemma K):** the H partition is the unique least-perimeter partition of the disk into 4 equal areas ($L^* \approx 3.9457030$), i.e. Cañete–Ritoré Conjecture 5.2. To our knowledge new. Lemma K (trace-constrained isoperimetric bound) assumes Pólya–Szegő circular symmetrization for sets of finite perimeter (C4); that is a cited fact, not proved here.
- Theorem A (computer-assisted, no longer conditional): if all regions are connected, the H is optimal. Step 3 (compactness, $s\le0.99$, $|b|\le0.95$) is now rigorous (`step3.py`, `step3.log`). Theorem B (regions reach the circle, largest component more than $\pi/4-0.25$) and Theorem C (stray area below 0.06) are computer-assisted.
- Method for Theorem D: minimize $F=L+\mu\Delta$ with $\mu=2.2$, $\Delta=\tfrac12\sum|a_i-\pi/4|$. Stray area of $F$-minimizers is below 0.06; the merge lemma then gives connected regions since $I(0.06)/0.24\ge2.4427>2.2$; areas lie in the window $[0.635,0.939]$; non-H layouts are excluded; the H family at unequal areas has $F\ge L^*$ with equality only at the H.
- Paper: `papers/disk4.tex`. Remaining risk: no one but the authors has checked Section 7 or the code.

## Next steps, in order

1. **Remove the (C4) caveat.** Theorem D assumes that circular symmetrization does not increase perimeter for arbitrary planar sets of finite perimeter (and keeps the trace on the circle; the trace argument is now in Lemma K's proof). Unverified leads from a web search (arXiv was blocked from the session, so nothing was read): M. Perugini, *Perimeter inequality under circular and Steiner symmetrisation: geometric characterisation of extremals*, arXiv:2311.17818; F. Cagnetti, M. Perugini, D. Stöger, *Rigidity for perimeter inequality under spherical symmetrisation*, Calc. Var. (2020), arXiv:1908.04865. Check whether either states the inequality for n = 2 and sets of finite perimeter; if so, cite it in (C4) and drop the caveat everywhere (README, disk4.tex abstract, Theorem D, status table).
2. **Independent referee pass of `disk4.tex` Section 7** (and the rest of the paper). A first agent pass found no fatal issue (`reviews/disk4_referee1_2026-12-12.md`, fixes applied) and all new checks were rerun from a fresh clone; still wanted: a fully independent pass that reruns everything (commands in `code/README.md`; `pen_stray.py` takes about 5 min and must run before `window.py`). Check in particular the use of (C4) in Lemma K for sets of finite perimeter, the monotonicity assumptions listed under "Known, left as is" below, and the hypercycle-lens lemma.
3. **Square into 5:** find the replacement for the "touches a side" step (the centre cell is an island); a calibration in aishvar's style may fit better than reflection plus Dido. The penalized-minimization idea from the disk proof may also help with connectedness.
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

## Session log, 2026-12-12 (disk proof)

- **Step 3 made rigorous:** `step3.py` / `step3.log` (under 1 s). Two cases: $s\ge0.99$ (end arc angle at most $2g/\cos^2 g\le0.0145<\theta_{\min}$) and $s\le0.99,\ |b|\ge0.95$ (256 boxes). Theorem A is no longer conditional. `bb.py` box count is 3152 (the paper previously said 3154).
- **Theorem D, penalized route** (`disk4.tex` Section 7, $\mu=2.2$):
  - `stray/pen_stray.py 2.2 -1.4 0.06` (log `stray/pen_stray.log`, about 5 min, writes `stray/pen_table.json`): stray area of $F$-minimizers below 0.06.
  - Merge lemma: needs $\mu<I(0.06)/0.24$, and $I(0.06)/0.24\ge2.4427>2.2$; so penalized minimizers have connected regions.
  - `window.py` (log `window.log`, after `pen_stray.py`): area window $[0.635068,0.938796]$, used as $[0.635,0.939]$.
  - `layouts_pen.py 2.2 0.635 0.939` (log `layouts_pen.log`): non-H layouts excluded (49 boxes, 0 fails).
  - `hpen.py 2.2 0.635 0.939` (log `hpen.log`, under a minute): $F\ge L^*$ on the H family at unequal areas. Outer region via an end-arc bound plus the hypercycle-lens lemma (Lemma 7.9 in `disk4.tex`); local lemma near $H_{s^*}$ (pressure gap 0.215, $\gamma\le0.6774$, $|G-G^*|\le1.3137\Delta<1.9855\Delta$); inner branch and bound 60,946 boxes, none unresolved.
- **Status:** Theorem D is computer-assisted and uses Lemma K, which assumes (C4) for sets of finite perimeter. It is not yet independently refereed. The old penalized-route TODO list is gone: all four steps are done.
- **Docs touched:** `README.md` (Finding 5), `HANDOFF.md`, `code/README.md` (Disk section and table), `code/disk4/RESULTS.md`.
