# Pressure duality for the square into 4: Lemma 7.2 by hand, and the last computer check by concavity

> Numbering note: the section, lemma and theorem numbers in this note are those of the long version of `papers/square4.tex` (git commit `6ca82d6~1`). In the condensed revision 4: Lemma 7.1 (corner lemma) is Lemma 6.1, Lemma 7.2 is Lemma 6.2, Theorem 9.1 is Theorem 8.1, Theorem A (3.2) is Theorem 2.1, Sections 6, 7, 9 are Sections 5, 6, 8. Section 10 (calibration route) and Figure 7 do not exist in the condensed paper.

Status: **sketched hand proofs** (argued here, not refereed) for (A) Lemma 7.2 and (B) the main case of Theorem 9.1 for
s >= 0.655; **numerical** for the rest of (B); **sketched** for (C). `pressure_dual.py` (log `pressure_dual.log`)
re-checks every constant and inequality below in floating point, and (C) once more in mpmath interval arithmetic.
Notation as in `papers/square4.tex`, Sections 7 and 9; sigma = sin 15 deg, s = p + q.

Context. The paper already has a computer-free main case (Section 10, calibration), so (A) is a second, Euclidean-Dido
proof of Lemma 7.2, not a new result about Theorem A. What is new for the *paper's computer budget* is (C): the only check
the final proof still needs, `alpha_cases.py` (23,549 boxes), reduces to 13 evaluations.

## A. Lemma 7.2 (four variables) = one two-variable inequality, proved by AM-GM

Phi(d) = beta(d1,d2) + beta(d3,d4) + |w|, w = (1-d1-d3, 1-d2-d4).

**Step 1 (pressure on the middle wall).** |w| >= (w1+w2)/sqrt2 (Cauchy-Schwarz, fixed direction (1,1)/sqrt2, the direction
at the candidate). Hence Phi(d) >= [beta(d1,d2) - (d1+d2)/sqrt2] + [beta(d3,d4) - (d3+d4)/sqrt2] + sqrt2: **separable**.
With b0 = beta(u,u) = pi R/6 and the tangent plane T(p,q) = b0 + (p+q-2u)/sqrt2, Lemma 7.2 follows from

  (*) beta(p,q) >= T(p,q) for all (p,q) in [0,1]^2        (2*b0 + sqrt2(1-2u) = 2b0 + 2 sqrt2 a = L*).

(Numerically (*) holds with D = beta - T >= 0.17 |(p,q)-(u,u)|^2; the weakest direction is p - q, Hessian eigenvalues of D
about 8.8 along (1,1) and 0.4 along (1,-1).) Fixing the direction loses only second order in (w1-w2), and (*) turns out to survive that loss.

**Step 2 (pressure on the corner walls: r proportional to p+q).** Write k = 1/r and F = F_min(t) = (arcsin t + t sqrt(1-t^2))/2.
Since m_r(x) = 2r F(x/r),

  B_r(p,q) = [F(kp) + F(kq)]/k + k |1/4 - pq|.

Cases for (*), with s1 = 0.856359 (where T(s1) = sqrt(pi)/2 = G(1/4)) and s2 = 0.958334 (where T = s):
 * s <= s1: beta >= G(1/4) = sqrt(pi)/2 >= T (T is increasing in s).
 * s >= s2: beta >= p+q >= T.
 * s1 < s < s2: take **k = 2 sigma / s**, i.e. r = (p+q)/(2 sin 15 deg), the n=3 analogue of p1 = 2(1-x). Admissible
   (r >= 1.9 s >= p, and pi r^2/2 >= 4 > |S|). Here pq <= s^2/4 < 1/4.
   (i) *B_r increases with d = |p-q| at fixed s, k.* With p = (s+d)/2, q = (s-d)/2, dB/dd = (kd/2)(1 - ks/Sigma),
   Sigma = sqrt(1-k^2p^2) + sqrt(1-k^2q^2) >= 2 sqrt(1 - (ks)^2) > 1.7 > ks = 2 sigma = 0.518. So B_r(p,q) >= B_r(s/2,s/2).
   (ii) *On the diagonal, p = q = t = s/2*: kt = sigma, and a one-line computation gives
   B - sqrt2 t = A t + C/t, A = (pi/12)/sigma + cos15 - sigma - sqrt2, C = sigma/4.
   Identities (checked in the log to 1e-16): A = sigma K (this is cos15 - sin15 = sqrt2/2 plus the definition of K),
   so C/A = 1/(4K) = u^2, and 2 sqrt(AC) = sigma sqrt K = sigma/(2u) = b0 - sqrt2 u (this is the formula for L*).
   **AM-GM: A t + C/t >= 2 sqrt(AC) = b0 - sqrt2 u, equality iff t = u.** That is (*) on the strip.

Why this beats the fixed radius: r = R is concave near the candidate (Figure 7 of the paper), but r proportional to s is the
exact "equal angle" choice kp = kq = sin 15 deg, for which the diagonal bound is A t + C/t, convex in t with minimum at u.
Equality in Phi >= L* forces s = 2u, p = q (strict monotonicity in d), then t = u: d = (u,u,u,u).

Numbers (log): min over a 401x401 grid of (explicit bound - T) = 6.7e-7 (grid point next to (u,u)), B_k alone on the strip also
6.7e-7, AM-GM function >= 1.1e-9 on a grid, zero non-monotone steps in d.
Remaining to formalize: admissibility of r in Lemma 7.1 (corner lemma) and the F_min arithmetic; no search anywhere.

## B. Theorem 9.1, main case (6), unequal areas

Per corner with area alpha = 1/4 + delta we need beta^alpha(p,q) + 0.79|delta| >= T(p,q) (the other three regions' deltas only
add to the penalty).
 * s >= s2: p+q >= T, no area dependence.
 * 0.6552 <= s < s2 (**by hand**): same k = 2 sigma/s. |alpha - pq| >= |1/4 - pq| - |delta| gives
   B^alpha >= B^{1/4} - k|delta|, and k = 2 sigma/s <= 0.79 exactly when s >= 2 sigma/0.79 = 0.6552. So B^alpha + 0.79|delta| >= B^{1/4} >= T by A.
   (admissibility with area alpha: |S| <= 0.78, pi r^2/2 >= 2.5.)
 * s < 0.6552 (**numerical only**): with k = min(2 sigma/s, 0.79) the explicit bound max{G(alpha), p+q, B_k} + 0.79|delta| - T has
   minimum 1.1e-4 over 200,000 random points (smallest margins ~0.015 around s = 0.55-0.65, delta = -0.138). G alone fails at
   s ~ 0.65, delta < 0 (G drops with slope 1.77), so B_k is genuinely needed there. No hand proof yet.
 The true beta needs only lambda ~ 0.67 (random search); 0.79 has room.

## C. The remaining check, `alpha_cases.py` (cases (1)-(5)): concavity, 13 points

This is not pressure duality (no junction variables), but the same spirit: a bound that is convex/concave in the right
variable replaces box subdivision. Every case bound is a function of the areas x_i = 1/4 + delta_i built from
sqrt(pi x), sqrt(2 pi x), sqrt(pi(1-x)), sqrt(2 pi(1-x)), 1 by sums and minima, hence **concave in delta**. Two max's in the
checker are replaced by weaker concave surrogates: island: max{b1,b2} >= b2; H and X: max{P1+P2, ...} >= (P1+P2+P3+P4)/2.
On each of the 16 orthants of delta the penalty 0.79 sum|delta_i| is linear, and the domain {sum delta = 0, |delta_i| <= 0.1384,
sum|delta_i| <= 0.2768} cut by an orthant is a polytope whose vertices are 0 and the 12 points 0.1384 (e_i - e_j). A concave
function on a polytope is smallest at a vertex, so it suffices to check 13 points x 24 role assignments x the case list.
Result (float, and mpmath intervals for the tightest case): all surrogate margins >= 0; smallest = **0.00145** (island, delta = 0), then
0.0373 (H/X, delta = 0). This replaces 23,549 Arb boxes. (The paper's smallest box margin 9.3e-6 is a box artifact; the true
smallest margin of the original bound over random delta is ~0.024.) The role of the case list (that these are all the bounds
Section 6 and Theorem 9.1's proof give) is unchanged and not re-argued here.

## What is not claimed
* (*) is proved by hand for equal areas, and for unequal areas only for s >= 0.6552; nothing here touches the disk (see code/disk4/tricks).
* The constants s1, s2, 0.6552 are decimals of closed forms; interval verification is a few lines but not done here.
* Lemma 7.1 (the corner lemma itself) is used unchanged.
