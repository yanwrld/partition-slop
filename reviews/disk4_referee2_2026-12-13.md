# Referee report 2: disk4.tex (condensed revision 5), Section 5 and Lemma K / Phi_lambda, plus code

Date: 2026-12-13. Paper: `papers/disk4.tex` (380 lines). Code: fresh clone of HEAD (6013249) in
`/tmp/claude-0/s/714792448411/scratchpad/disk4ref/repo`. Nothing in the repo was edited or committed.

## Verdict

No fatal error found. I re-derived every step of Lemma sym, Lemma K, Proposition cap, Lemma dual, Proposition stray,
Lemma merge, Corollary conn, Lemma window, Lemma geod, Lemma topo, Proposition layout, Lemma hcap and Proposition H by
hand and found each to be correct as stated. All 20 inequalities of `explicit.py` and the 702-box search
reproduce, and I re-evaluated the inequalities with a separate script I wrote (mpmath at 40 digits, no shared code). The
issues below are gaps in exposition (an unstated symmetry, unverified citation pinpoints, one-sentence omissions),
stale documentation that contradicts the paper, and rigor remarks about the tooling. The only item I would call
important is G1 (Lemma hcap uses a symmetry it does not state) together with the status of the cited pinpoints (G3).

## What I checked and found correct (so the authors know what has been covered)

Hand derivations, each confirmed by an independent numerical test (mpmath, 30 to 40 digits):

* Definition K and Prop cap. The identities dK/da|_t = 2cos(a+b), dK/dt|_a = sin b / sin a, dt/da along a+b=c, g0' = 2 sin x h',
  h(a)+h(pi-a) = pi/(4 sin^2 a), and Phi'(tau(a)) = sin(beta0-a)/sin a all hold to 28 digits. A brute-force minimisation of
  K(theta,t)+lambda theta over theta (my own bisection for b) equals the closed-form V(a) to 20 digits for
  lambda in {0, 0.45} and t in {0.065, 0.3, pi/4, 2, 3}; the minimiser a agrees. Phi(pi/4) = 2.5316783622705030443 and
  B = 0.59212587368317316513. A 20000-point second-difference test shows Phi_0.45 is concave.
* Lemma sym: the convexity step (Minkowski for the vectors (1, r|phi_k'|)), parity of crossings, jump at r0 bounded by the wall
  angle, and m(r) -> theta as r -> 1 are all fine.
* Lemma K: the winding-number/cycle inequality (the count "an arc of net multiplicity j lies in at most |j| of the U_k"
  is right, including mixed signs), the additivity identity Gamma+tau = (Gamma+chi)-(sigma+chi)+(sigma+tau), and the
  cases theta = 0, 2pi, b = 0.
* Prop stray: Step 1 (both cases), Step 2 (concavity on [0,q], [q,pi]; the cases a >= 2 t0 and a < 2 t0 with endpoint
  values exactly (S1),(S3),(S4),(S4),(S5),(S6)), Step 3.
* Lemma window: the polytope-vertex argument. A brute-force grid over (a1,a2,a3) with a1 <= 0.64 or >= 0.93 never goes
  below the vertex minimum. The nu-term cancels because sum(a_i - q) = 0.
* Lemma topo and Prop layout: the forest count sum(l_k - 1) = 3, the four kinds, and the inequalities (L1)-(L8), including
  the chord-slope lemma used for (L5)-(L8).
* Lemma geod: curvature is linear in n, so the third wall is a geodesic; the induction from leaves is fine.
* Lemma hcap numerically: for 4000 random (s,u,v) every end region with theta <= 2pi/3 has area <= hcap(theta); the worst
  excess is -4.4e-8 (the bound is sharp in a limit). hcap is monotone on (0, 2pi/3].
* Prop H, outer parts: Poisson-kernel algebra (the "(sin g - r)^2 + r^2 cos^2 g" identity), dP_r/dr sign, G'(psi) <= 0, and
  theta_B(0.65, pi/3) = 1.2257006.
* Prop H, near part: the derivation F - L* >= (mu - varpi) Delta - |G(x) - G(x*)| and the contraction argument. On 3000
  random points of N the actual ratio (F-L*)/Delta is >= 1.96 (claimed bound 1.3532), and the identity-level inequality
  F - L* >= (G-G*) + (mu-varpi) Delta holds to 5e-16.
* The geometry code (`hgeo.py`) against an independent construction: I built the four regions of e^{i alpha} M_b(H_s) by
  mapping dense polylines and applying the shoelace formula. Areas and total length agree with `hfamily` to 1e-8 or better
  on 6 random (s,b), and at s = s*, b = 0 the areas are pi/4 and L = 3.945702967263 (discretisation 4e-12).

## Part (b): reruns

All reruns reproduce the committed logs (diff after stripping timings and the `time` lines).

| Command | Time here | Result |
|---|---|---|
| `v2/constants.py` | 0.8 s | identical to `v2/logs/constants.log` |
| `v2/explicit.py` | 9 s | identical (20 checks, ALL OK; margins as in the paper, (W) 0.0193 and 0.0161) |
| `v2/hfam.py` | 10 s (4 procs) | identical: kappa <= 0.4676, ||R0|| <= 1.1094, delta <= 0.1795, c >= 1.3532; 702 boxes (531 window, 66 F, 8 G, 96 outer, 1 near), 0 unresolved |
| old route: `stray/pen_stray.py 2.2 -1.4 0.06` | 7 min (4 cores) | identical to `stray/pen_stray.log` |
| old: `window.py`, `layouts_pen.py 2.2 0.635 0.939`, `hpen.py 2.2 0.635 0.939`, `constants.py`, `krawczyk.py`, `bb.py 0.01`, `budget.py`, `step3.py` | seconds to 30 s | all identical to committed logs |

Nothing was skipped for time. Not rebuilt: the Lean files (no `lake` available), and `code/disk4/tricks/` (not part of any claim).
I used python-flint (for the old route) and mpmath 1.4.1 (the v2 README says 1.3.0; output identical).

Independent re-evaluation (my own script `/tmp/claude-0/s/714792448411/scratchpad/chk/m.py`, non-rigorous, 40 digits, own Phi by bisection):
(S1)-(S6) 0.2958 / 2.1807 / 0.5822 / 0.8002 / 0.0975 / 2.7510, (M) 0.1419, (W) 0.0193 / 0.0161 (vertex enumeration redone from
scratch), (L1)-(L8) 1.0524 / 0.9623 / 1.2943 / 0.3103 / 0.0977 / 1.4148 / 2.8090 / 0.5007, (H1)-(H3) 0.0232 / 0.0479 / 0.0332. These
equal the numbers in the paper.

## Code soundness (what I inspected)

* Outward rounding. `ia.py` is mpmath `iv` throughout. I verified that `iv.mpf('0.64')` and `iv.mpf(['0.3','0.4'])` from
  strings give enclosures of the exact decimals (checked with exact rationals), that endpoints printed by `str(mpf(...))`
  for box splitting round-trip (so adjacent boxes share an endpoint and the cover of s in [0,0.4], u,v in [0,0.65] is
  contiguous), and that the small-argument series for sinc/h/g0' (alternating, decreasing terms, remainder between 0 and the
  next term) are valid enclosures: I tested `hh, gg, dhh, dgg` on 11 points and 4 intervals against high-precision values (the
  one apparent failure at x = 1e-9 was my reference computation losing digits, not the enclosure).
* Bisection in `cap.bracket`: the invariant t(lo) < t < t(hi) is decided with intervals; the "break" on overlap leaves a valid
  bracket. Phi, I are then V over the bracket: valid.
* `explicit.py` checks the paper's inequalities exactly (same constants and signs; (W) special cases chi(0), chi(q), chi(pi)
  are right; the Imin/I2min are min of lower endpoints, conservative). Matching: lines 197, 271, 292-295, 314-316.
* `hfam.py`: the tests are the paper's. `window`: some area enclosure disjoint from [w1,w2]; `F`: (L + mu Delta_lo).a > L*.b;
  `G`: L* + (G - G*) + (mu - varpi) Delta_lo > L* (derivation verified: Sum p_i (a_i - q) >= -varpi Delta since
  sum(a_i-q) = 0). Mean-value forms use gradients over the whole box and a thin midpoint: valid. Local lemma: kappa is the
  sum of sup|dG/dx_j| over N, the matrix E = I - R0 M is computed with interval entries (hull of Jacobians over 512
  cells), norms taken at upper endpoints: valid.
* Domain coverage matches the paper: s in [0,0.4] x u,v in [0,0.65] with the outer part (|b| >= 0.65 on the whole box, and
  s >= 0.4 by hand) excluded.

## FATAL

None.

## GAP (should be fixed before the paper is called checked)

G1. **Lemma hcap, proof (l. 305): the reflection symmetry is used but not stated.** "The perpendicular from J to gamma splits
the triangle J q+ q- into two right triangles ... angle 60 deg at J" is true only if the perpendicular bisects the 120 deg
angle. For a general geodesic triangle with apex angle 120 deg and two ideal vertices, the distance d from J to gamma is not
determined by the apex angle. It holds here because the legs of an end region are swapped by the reflection of the
hyperbolic plane that fixes J and the central wall's geodesic (an isometry image of the symmetry z -> conj z of H_s). Fix:
add "By the symmetry of H_s under conjugation (transported by the isometry), the reflection in the geodesic through J and
the other junction swaps q+ and q- and fixes gamma, so the foot of the perpendicular is on its axis and the axis bisects the
120 deg angle", and say in the statement "an end region of e^{i alpha} M_b(H_s)" rather than "of a stationary H". Also add
two sentences that R lies in the lens: the boundary of R lies in K = (cap of gamma) union (strip of width d beyond gamma);
the complement of K in D is connected and reaches the part of the circle outside the arc, which R does not touch, so R
cannot meet it. Also the hypotheses theta <= 2pi/3 of (H1) and (H3) are not checked in `explicit.py`; they hold
(1.2399, 1.2257 < 2.094), say so in the text (l. 314, 316).

G2. **Citation pinpoints cannot be verified from the repo and are load-bearing.** (C1) is cited as
"Cañete-Ritoré Thm 1.7 and proof" and (C2) as "Prop 1.2(i),(iii) and (1.5)"; the CR paper's title is "three regions".
The paper applies (C1) to partitions into four regions, and to partitions with some empty regions dropped (Lemma penbasic,
l. 192). I could not open CR offline. Fix: state in a sentence exactly which part of CR (or Morgan 1994 Thm 2.3 / Morgan's
book, or another reference for partitions with free boundary) gives regularity for N = 4 regions of arbitrary positive areas in the disk with free boundary, and
that the same holds when the minimizer has fewer than four non-empty regions. Same for Maggi Thms 19.8, 19.15, 19.21 and
Finn Thm 6.10, (6.38) (l. 57): "analogues" is fine as a remark, but the page/theorem numbers should be re-read against the
books before the paper is circulated. (Note the paper no longer cites Cagnetti-Perugini-Stöger; the prompt and
`code/README.md` still do, see M3.)

G3. **Lemma sym (l. 116-119): proof needs four small sentences.** (i) State the convention at r in R0 (m is defined for
a.e. r; at r0 in R0 the jump is the difference of one-sided limits) and that the finite set R0 also contains the radii of
junctions and the radius of walls through the origin (walls through 0 give two branches phi, phi + pi, which is fine, but
say so). (ii) "jump of m is at most the angle alpha of walls of C on |z| = r0": say that the net jump equals the signed sum
of the angles of walls of C on that circle, whence at most alpha in absolute value. (iii) State that over a component J
the functions phi_k are real-analytic, so m is analytic and boundary(C^o) over J is a finite union of analytic arcs (needed
for "finite union of rectifiable arcs"; finiteness of the number of arcs at the radii R0 is clear). (iv) Say that the
relative boundary of C^o over J consists of the two graphs phi = +-m/2 even when m is close to 2 pi (the slit {phi = pi} is
interior to the closure). None changes the conclusion.

G4. **Lemma geod (l. 278).** Say that the wall and the geodesic circle agree because two circular arcs (or a segment and
a line) with the same point, tangent and signed curvature lie on the same circle; and fix the sign convention once
(the formula 2 x.n/(1-|x|^2) is the signed curvature of the geodesic with respect to n up to a global sign that must match the
convention of (C2)). Harmless, but a referee will ask.

G5. **Section 5.3, l. 298 and l. 72: "Every such tree is e^{i alpha} M_b(H_s)".** The uniqueness of the two-junction
120-degree geodesic tree with prescribed junction distance, and the reduction to u, v >= 0, are asserted. Add: the three legs
at each junction are determined by the direction of the central segment (two choices, swapped by the reflection), so the
tree is determined by the junction distance; M_b(-z) = -M_{-b}(z) and conj give b -> -b (rotation by pi) and b -> conj b
(a reflection of the plane, which preserves F). Also note why no extra rotation on the right is needed (every disk
automorphism is e^{i alpha} M_b).

G6. **Reproducibility status of the "independent" implementations.** `code/README.md` (l. 77-83) says Theorem 1.1 uses the v2
checks "and, as an earlier implementation of the same inequalities, most of the checks below". That is not true: the
old route uses lambda = 0.4, t0 = 0.06, window [0.635, 0.939], |b| >= 0.7 and s >= 0.5 for the outer part and a 303,659-cell
Phi-table, whereas the paper uses lambda = 0.45, t0 = 0.065, window [0.64, 0.93], |b| >= 0.65, s >= 0.4 and explicit
inequalities (S1)-(S6). The old scripts therefore corroborate the method, not the paper's inequalities; the only code that checks
the paper's numbers is `v2/` (written, per its README, by the same authors from the paper). I re-derived the numbers myself
(above), which closes this for me, but the README should say so. Fix: reword the paragraph; keep the old table under
"earlier route (different constants)"; or re-run the old route with the new constants.

## MINOR

M1. l. 316: "G'(psi) <= 0 on [0, pi]" is true but the proof only needs [pi/2, pi] (psi = pi - phi, phi in [0, pi/2]); say
"hence for psi in [pi/2, pi] the angle is at most G(pi/2) = theta_B(r,g)".

M2. l. 271 (Lemma window): say rho_i = chi(a_i) + nu (a_i - q) and that the nu terms sum to zero; currently chi is
introduced without nu and a reader must reconstruct why sum rho_i = sum chi(a_i). Also say that the 63 and 49 counts
come from the conservative interval filter in `explicit.py` (exact vertices may be fewer; the minimum is unaffected).

M3. `code/README.md` l. 77-80 still says Lemma K "uses circular symmetrization for sets of finite perimeter,
Cagnetti-Perugini-Stöger, Calc. Var. 2020, Theorem 1.1 with n = 2". The condensed paper proves Lemma sym directly for
arc-bounded sets and cites no symmetrization theorem. Update. Same README table lists `pen_stray.py` as "Proposition 5.4";
in the paper Proposition 5.4 (stray) is now proved from (S1)-(S6) without a table, so the 7-minute script is no longer
the check of that proposition.

M4. l. 180 and l. 195: B is written with 8 digits; it is used with margins down to 0.0161 (W) and 0.0975 (S5, S6 aside);
all fine. But the four smallest margins are (W) 0.0161, (H1) 0.0232, (S5) 0.0975, (L5) 0.0977, and (L5)
has chord slope 2.1023 versus mu = 2.2. Not an error; mention in the paper that mu = 2.2 is essentially forced by (L5) and
(M) (mu > 2.1023 and mu < 2.34).

M5. `v2/hfam.py local_lemma`: sub-box endpoints are `lo + (hi-lo)*t/k` in 80-bit nearest rounding, so the top endpoint of N can
fall short of N's upper endpoint by one ulp (1e-25) and N is covered only up to that. Use the exact endpoints for t = 0 and t = k.
Immaterial for the result (the margin is 1.35 versus 0.4676 x 1.109 / 0.82), but it is the one place where "outward rounding"
is not literally true.

M6. `v2/explicit.py` imports `constants`, which resets the global precision to 160 bits after `explicit.py` set 120
(l. 12 versus constants.py l. 9). Harmless (higher precision), but the printed "prec 120" intent is not what runs. Also
`SSTAR` in `hfam.py` is a typed 40-digit constant, not read from `constants.certify()`; it only needs x* in N (true by
1e-40), but reading it from `certify()` would remove the question.

M7. mpmath `iv` is the only arithmetic base for all of v2. It is directed-rounding interval arithmetic but not a verified
library (no formal proof of its transcendental-function enclosures). The paper's wording "checked in interval arithmetic" is
accurate; consider adding that the second implementation uses mpmath 1.3/1.4 `iv`, and that the first used Arb (python-flint),
which is the stronger statement and is already true of the old route.

M8. Lean (`lean/DiskProof/`): the committed `DiskProof.lean` imports only `Trig` and `Concave`; `Iv.lean`, `Profile.lean`,
`Taylor.lean` are untracked in the working tree, and the l. 334 list (Steps 1-3 of Prop stray, Cor conn, (L5)-(L8) linearization,
near-H arithmetic) should be matched to what `Concave.lean` contains at HEAD. I did not build Lean.

M9. l. 57: "the case n_boundary = 3 of Proposition layout proves this" proves it for minimizers of F in the window, which is the
equal-area claim attributed to Cañete-Ritoré's p. 17 numerics; fine, but add "at equal areas".

M10. Typos/format: `prop:const` is never referenced; `Three` and `Four` are cited in one `\cite{Three,Four}` only (fine);
the bibliography URL of the repository (`github.com/yanwrld/partitions`) should be confirmed to be the public location.

## Suggested minimal edits (in order of importance)

1. G1: add the symmetry sentence and the "R in K" sentence to Lemma hcap; change the statement to "end region of e^{i alpha} M_b(H_s)".
2. G2: re-read CR Thm 1.7 / Prop 1.2, Maggi 19.x, Finn 6.10 and put the exact scope (N = 4, positive areas, empty regions) in (C1).
3. G6/M3: fix `code/README.md` (stale CPS sentence; "earlier implementation of the same inequalities").
4. G3-G5, M1-M2: one-line additions in the proofs.
5. M5-M6: tighten the two code nits.
