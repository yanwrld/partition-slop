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
- Never upload external materials to GitHub (Ryan, 2026-12-12): no scans, other people's papers, book pages or figures, and nothing copied from them. Cite them and paraphrase in our own words instead; keep any copies in the private project folder only.

## Status by problem

### Square into 3 equal areas: proven, conditional on cited geometric results; new argument checked in Lean, not yet independently refereed
- Result: the Y split is optimal, $L_3 = \tfrac23 + \tfrac\pi6 + \tfrac{\sqrt3}4 \approx 1.6232781$ (proven, computer-free since revision 4 of 2026-12-13; the papers were condensed in revision 5, and the long versions are in git history, commit `6ca82d6~1`; numbers below are those of the condensed paper unless marked "long version").
- Paper: `papers/square3.tex` (11 pages, revision 5, condensed; the 28-page revision 4 with overview, discussion and the exact-identity section is in git history, commit `6ca82d6~1`). Lemma 6.1 and Theorem 8.1 are proved by pressure duality (Lemmas 3.5-3.6; long version: Lemma 7.1, Theorem 9.1, Lemmas 4.7-4.8); Lemma 9.1 (one cell; long version Lemma 10.2) is proved by reflection and projection, no HHM citation. The regularity argument, including reflection at corners, is written out in Section 7 (long version Section 8).
- Review: revisions 1-3 (computer-assisted) passed two independent referee passes (reports in `reviews/`). Revision 4 replaced the proofs of Lemma 6.1, Theorem 8.1 (main case) and Lemma 9.1 (one cell) by new hand arguments. Lemma 6.1 and Theorem 8.1 are checked in Lean (`lean/Sq3Proof/LemmaG.lean`: `lemmaG_hand`, `alpha_main`) and had one adversarial AI referee pass; Lemma 9.1 (elementary projection proof, `code/n3/tricks/CONNECTEDNESS_NOTES.md`, which uses long-version numbers) is not fully in Lean: its arithmetic (`LemmaHArith.lean`) and projection core (`GeomProj.lean`) are checked, but the full lemma is hand-proved only (the Lean Stray file still assumes the HHM profile as a hypothesis). All **not yet independently refereed by a human**. Cited geometric results (isoperimetric inequality, Maggi, CLM regularity) remain cited. Update 2026-12-13: `lean/Sq3Proof/Dido.lean` now proves the equality case of the isoperimetric inequality for C^1 constant-speed closed curves (`isoperimetric_const_speed_eq`), a piecewise-C^1 version (`isoperimetric_pw`, `concat_isoperimetric`) and Dido's inequality (`dido`, Lemma 3.2) for C^1 constant-speed arcs; with `Isoperimetric.lean` and `IsoperimetricGeneral.lean`, Lemmas 3.1 and 3.2 are Lean-checked for C^1 curves. Not formalized: the general rectifiable case, the equality clause of Lemma 3.2, reflection Lemma 3.3, Jordan/Euler, existence and regularity.
- The exact identity (Prop. 12.1 of the long version, git commit `6ca82d6~1`; not in the condensed paper) is the p1 = p2 = 1 case of the pressure splitting; its Section 12.2 explains why unequal pressures remove its deficit Theta(x). The old ball-arithmetic checks (`code/n3/cert_far.py`, `cert_local.py`, `conn/cert_alpha.py`) are kept only as numerical confirmation.
- **Pressure duality** (2026-12-13, `code/n3/tricks/PRESSURE_DUAL.md`): now written into the paper as a hand proof (**proven**, Lean-checked, see above). Calibration by constant vectors still fails (the top region is not convex).

### Square into 4 equal areas: done, independently refereed
- Result: $L^* = \sqrt2 + \sqrt{1 + \pi/3 - \sqrt3} \approx 1.9755929$ (computer-assisted), and $L^*$ is transcendental (via Lindemann, proven).
- Paper: `papers/square4.tex`, framed as an independent second proof. The condensed paper (revision 4, 13 pages) proves the main case by aishvar's calibration (Lemma 6.2 and Corollary 6.3, restored from Section 10 of the long version, git commit `6ca82d6~1`), with no computer; the only computer-assisted step is Theorem 8.1, cases (1)-(5), for the other layouts (`alpha_cases.py`). Our Dido-route check of the main case (Lemma 6.4 = `verify.py` + `local4.py`, and case (6) = `verify_alpha.py`) is kept only as an independent alternative. Uniqueness of the minimizer is not claimed; aishvar proves it.
- Review: two referees found no error that changes a result; all fixes are in, and the final version passed a second independent pass. The one remaining computer check, `alpha_cases.py`, reran from a fresh copy (23,549 boxes, smallest margin $9.3\times10^{-6}$ after a rounding fix in December 2026). Reports are in `reviews/`.
- Lean: 41 theorems, no `sorry`, covering the arithmetic layers. The geometry (isoperimetric inequality, Euler count, regularity) is not formalized; see `lean/README.md`.

### Square into 5 to 10 equal areas: numerical
- Best layouts found for each $n$, matching Cox and Flikkema to 5 digits. Data and pictures in `code/n5to10/`.
- Closed form for $n = 5$, $L_5 \approx 2.5021129$ (see README). It follows directly once the D4-symmetric layout is assumed, so the new part is the formula; that this layout is optimal is numerical only, not proven.
- $n = 5$ is the best candidate for the next proof: highly symmetric, and the runner-up is 0.73% longer. The four-region argument does not carry over directly, because the centre region touches no side of the square, and that step needs a new idea.

### Disk into 4 equal areas: computer-assisted proof, not yet independently refereed
- (Labels: Theorem D is Theorem 1.1 of the condensed `papers/disk4.tex`; Theorems A-C are labels of earlier revisions, now roughly Corollary 5.6, Proposition 5.4 and Proposition 5.10. The condensed paper has no table of statuses or code section; see `code/README.md`.)
- **Theorem D (computer-assisted):** the H partition is the unique least-perimeter partition of the disk into 4 equal areas ($L^* \approx 3.9457030$), i.e. Cañete–Ritoré Conjecture 5.2. To our knowledge new. Lemma K (trace-constrained isoperimetric bound) is proved in the condensed revision 5 via Lemma sym (circular symmetrization proved directly for arc-bounded sets); no symmetrization theorem is cited there (the earlier route cited Cagnetti–Perugini–Stöger).
- Theorem A (computer-assisted, no longer conditional): if all regions are connected, the H is optimal. Step 3 (compactness, $s\le0.99$, $|b|\le0.95$) is now rigorous (`step3.py`, `step3.log`). Theorem B (regions reach the circle, largest component more than $\pi/4-0.25$) and Theorem C (stray area below 0.06) are computer-assisted.
- Method for Theorem D: minimize $F=L+\mu\Delta$ with $\mu=2.2$, $\Delta=\tfrac12\sum|a_i-\pi/4|$. Stray area of $F$-minimizers is below 0.06; the merge lemma then gives connected regions since $I(0.06)/0.24\ge2.4427>2.2$; areas lie in the window $[0.635,0.939]$; non-H layouts are excluded; the H family at unequal areas has $F\ge L^*$ with equality only at the H.
- Paper: `papers/disk4.tex`. Remaining risk: no one but the authors has checked Section 5 or the code.

## Next steps, in order

1. **Independent referee pass of `disk4.tex` Section 5** (and the rest of the paper). A first agent pass found no fatal issue (`reviews/disk4_referee1_2026-12-12.md`, fixes applied) and all new checks were rerun from a fresh clone; still wanted: a fully independent pass that reruns everything (commands in `code/README.md`; `pen_stray.py` takes about 5 min and must run before `window.py`). Check in particular the monotonicity assumptions listed under "Known, left as is" below, and the hypercycle-lens lemma.
   - Open items from the standalone-read pass (2026-12-12, see session log): rename clashing symbols ($\Delta$, $\psi$, $\rho$, $\delta$, $I$, $B$, $\gamma$); pin the repository citation (commit or archive DOI); write out the cell lower bound in part (b) of Prop. penstray (a few lines); Lemma hcap hypothesis should read $\theta<4\pi/3$; give an exact theorem for (C1); commit a log for the 1500-start `numsearch.py` run or drop the count.
2. **Square into 5:** find the replacement for the "touches a side" step (the centre cell is an island); a calibration in aishvar's style may fit better than reflection plus Dido. The penalized-minimization idea from the disk proof may also help with connectedness.
3. Read Tomonaga (1974) and Bleicher once available and update the novelty claims and credits. A quick web search (Dec 2026) found no proof of the square-3 or disk-4 results.
4. Optional: hand proof of the three-region case via the exact identity (note: the identity's side brackets are only locally nonnegative).

## Session log, 2026-12-12 (cleanup pass)

Everything below is committed on branch `claude/sharp-ritchie-tvz24r`.

- **Docs:** this file previously called disk Theorems A and B "proven"; now matches `disk4.tex`. READMEs use current theorem numbers, stale paths removed, $n=5$ uses $K=1+(2+\sqrt3)(\pi/3-1)$ and says the formula follows once the D4 layout is assumed. Lean comments renumbered (comments only).
- **Papers:** `square3` (long version) remark after Prop. 12.1 wrongly called the identity's brackets nonnegative (they go negative for large $|a|$, e.g. $\mathcal F(0.98,1.5)<\mathcal F_{\min}(0.98)$); reworded, never used in the proof. Slope bound 1.804 to 1.805; timings matched to logs. `disk4`: certificate uses $\Phi\ge\sqrt{\pi t}$ only for $t\le0.02$. `square4`: wording. All PDFs rebuilt (TeX Live installed via apt; build with `latexmk -pdf`).
- **Certificates:** float domain endpoints (0.99, 0.95 in `bb.py`; 0.1384 in `alpha_cases.py`; 0.092 in `cert_alpha.py`) and `rkx.lo/hi` now round outward (effects were ~1e-16, below every margin). All checks rerun and pass except `n4/verify_alpha.py` (30 min, original route only). New counts: `alpha_cases` 23,549 boxes, margin $9.3\times10^{-6}$; `cert_alpha` 93,597 boxes, margin $4.1\times10^{-7}$; disk checks identical.
- **Removed:** `n4/gmin.py`, ten unused explorations in `disk4/stray/`, duplicate `images/` (README shows `code/n5to10/overview_n5to10.png`).
- **Known, left as is:** ball-arithmetic code assumes monotonicity of `cap_area` (`budget.I_bounds`) and of $D(\psi)$ (`rkx.py`), justified in the paper but not checked in code. `n3/conn/constants.py` prints values, not only booleans.
- **Setup for a fresh session:** `pip install python-flint==0.9.0 mpmath scipy sympy numpy shapely matplotlib`; for PDFs, `apt-get install texlive-latex-recommended texlive-latex-extra texlive-pictures latexmk lmodern`.

## Session log, 2026-12-12 (disk proof)

- **Step 3 made rigorous:** `step3.py` / `step3.log` (under 1 s). Two cases: $s\ge0.99$ (end arc angle at most $2g/\cos^2 g\le0.0145<\theta_{\min}$) and $s\le0.99,\ |b|\ge0.95$ (256 boxes). Theorem A is no longer conditional. `bb.py` box count is 3152 (the paper previously said 3154).
- **Theorem D, penalized route** (`disk4.tex` Section 5, $\mu=2.2$):
  - `stray/pen_stray.py 2.2 -1.4 0.06` (log `stray/pen_stray.log`, about 5 min, writes `stray/pen_table.json`): stray area of $F$-minimizers below 0.06.
  - Merge lemma: needs $\mu<I(0.06)/0.24$, and $I(0.06)/0.24\ge2.4427>2.2$; so penalized minimizers have connected regions.
  - `window.py` (log `window.log`, after `pen_stray.py`): area window $[0.635068,0.938796]$, used as $[0.635,0.939]$.
  - `layouts_pen.py 2.2 0.635 0.939` (log `layouts_pen.log`): non-H layouts excluded (49 boxes, 0 fails).
  - `hpen.py 2.2 0.635 0.939` (log `hpen.log`, under a minute): $F\ge L^*$ on the H family at unequal areas. Outer region via an end-arc bound plus the hypercycle-lens lemma (Lemma 5.11 in `disk4.tex`); local lemma near $H_{s^*}$ (pressure gap 0.215, $\gamma\le0.6774$, $|G-G^*|\le1.3137\Delta<1.9855\Delta$); inner branch and bound 60,946 boxes, none unresolved.
- **Status:** Theorem D is computer-assisted. In revision 4 Lemma K used (C4), cited to Cagnetti–Perugini–Stöger (Calc. Var. 2020, Thm 1.1, n = 2); the condensed revision 5 proves symmetrization directly (Lemma sym) and no longer cites it. Only `code/disk4/v2/` checks the numbers of revision 5 (lambda = 0.45, t0 = 0.065, window [0.64, 0.93]); the scripts of this session log (lambda = 0.4, t0 = 0.06, window [0.635, 0.939]) are an earlier route. It is not yet independently refereed. The old penalized-route TODO list is gone: all four steps are done.
- **Docs touched:** `README.md` (Finding 5), `HANDOFF.md`, `code/README.md` (Disk section and table), `code/disk4/RESULTS.md`.

## Session log, 2026-12-13 (referee 2 fixes)

- `reviews/disk4_referee2_2026-12-13.md` applied to `papers/disk4.tex` (Lemma hcap symmetry and lens containment, citation scope of (C1), (C2), Lemma sym/geod/window clarifications, uniqueness of the two-junction tree, mu remark) and to the code docs. `v2/hfam.py` local-lemma sub-boxes now round outward and `v2/explicit.py` fixes its precision (120 bits) after importing constants; both reran with unchanged results (logs regenerated). `code/README.md` no longer claims the old route checks the paper's inequalities.

## Session log, 2026-12-12 (standalone pass on disk4.tex)

- **(C4) resolved:** read Cagnetti–Perugini–Stöger (Calc. Var. 59 (2020), Paper 139) Thm 1.1 with n = 2 and Perugini arXiv:2311.17818 Thm 1.3 with k = 2; both give the perimeter inequality under circular symmetrization for planar sets of finite perimeter, in every annulus (so also the relative version in the disk). Cited in (C4); the caveat is gone everywhere.
- **Three Sonnet checks:** (1) fresh-clone rerun of all 11 disk checks: identical to committed logs (pen_table.json byte-identical); (2) numbers vs logs: ~55 claims OK, 8 quoted on the wrong side of rounding (all fixed, none near a margin); `window.py` now checks its window instead of printing True unconditionally; (3) standalone read: no fatal issues.
- **Added to the paper:** H geometry (gamma(s), why every tree is e^{ia}M_b(H_s), Green's-theorem area and length formulas), explicit I, Lemma K details (psi well defined, K(theta,0)=theta, complement symmetry, AFP and Banchoff–Pohl citations), Euler count in Step 1, Step 3 bound up to |b|=1, Thm C small-t bound now via I (17.27 > 12.53 used), Section 7 dependencies stated correctly; removed the unused T≲0.23 remark and uncited numerical asides.
- Remaining small items are listed under next step 1.


## Session log, 2026-12-13 (wrap-up)
- **Square into 3:** computer-free proof (pressure duality); papers condensed (`square3` 11 pp). Lean `theorem_1_1_walls`: all length bounds derived from chains of C¹ arcs; remaining hypotheses are existence/regularity, the layout classification with the area equations, and connectedness bookkeeping (Jordan, Euler, GMT not in Mathlib). Literature: Cox–Flikkema (2010) call the square cases conjectures; OEIS A307234 a claim; Tomonaga (1974, Zbl 0277.50002) unseen.
- **Disk into 4:** second independent referee with full code rerun (no fatal error; fixes in). Literature: no earlier proof; OEIS A307238 a claim; Cañete thesis §7.6 (pp. 159–160) read: connected, symmetric competitor, case check asserted. Lean now proves s*, L* and S1–S6, M, L1–L8 (`lean/DiskProof/Explicit.lean`, `Const.lean`); (W) and (H1)–(H3) still Python only. Hand proof of the 702-box H-family search: partial (`code/disk4/tricks/HFAMILY_HAND.md`; moment constants numerical, localisation open).
- **Next:** (W) and (H1)–(H3) in Lean; the H-family localisation; a human referee; Tomonaga's booklet.
