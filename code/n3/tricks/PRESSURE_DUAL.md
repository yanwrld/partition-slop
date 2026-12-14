# A computer-free route to Lemma 7.1 and Theorem 9.1 (square into 3): pressure duality

> Numbering note: the section, lemma and theorem numbers in this note are those of the long version of `papers/square3.tex` (git commit `6ca82d6~1`). In the condensed revision 5 of the paper: Lemma 7.1 is Lemma 6.1, Theorem 9.1 is Theorem 8.1, Section 7 is Section 6, Lemma 10.2 is Lemma 9.1, Proposition 10.1 is Proposition 9.2, Section 10 is Section 9. Proposition 12.1 (the exact identity) and Section 12 exist only in the long version.

Status: **proven, checked in Lean** (`lean/Sq3Proof/Bracket.lean`, `BracketStrict.lean`, `Pressure.lean`, `LemmaG.lean`:
`lemmaG_hand`, `alpha_main`; no sorry, standard axioms only). Not yet independently refereed by a human; one adversarial
AI referee pass (2026-12-13) found no error and three typos, fixed below. Section 5 proves the two one-variable inequalities by hand;
`pressure_dual.py` (log `pressure_dual.log`) is a numerical cross-check only.
If it holds up, the three ball-arithmetic checks for n = 3 (1,870 + 32,768 + 93,597 boxes) are no longer needed.

Notation as in `papers/square3.tex`, Section 7: a_l = 1/3 − xy − b, a_r = 1/3 − (1−x)y + b,
Φ(x,y,b) = φ(x,|a_l|/2) + φ(1−x,|a_r|/2) + φ(y,|b|/2), and F_min(t) = ∫₀ᵗ √(1−s²) ds = ½(arcsin t + t√(1−t²)).

## 1. Exact splitting with two pressures
For any reals p₁, p₂, since p₁a_l + p₂a_r = (p₁+p₂)/3 − (p₁x + p₂(1−x))y − (p₁−p₂)b,

  Φ = [φ(x,|a_l|/2) − p₁a_l] + [φ(1−x,|a_r|/2) − p₂a_r] + [φ(y,|b|/2) − (p₁−p₂)b] + (p₁+p₂)/3 − (p₁x + p₂(1−x))y.

Prop. 12.1's identity is the case p₁ = p₂ = 1. That choice loses Θ(x) because it ignores that the two bottom regions
may push with different pressures when the junction is off-center.

## 2. One wall, one pressure (bracket lemma)
Scaling φ(c/p, a/p²) = φ(c,a)/p reduces φ(c,|a|/2) − p·a to pressure 1. With c' = pc ∈ [0,1) and the arc half-angle θ:
∂_a = sin θ / c' − 1, so the bracket decreases for θ ≤ arcsin c', increases on [arcsin c', π − arcsin c'], and decreases after.
Also for a ≤ 0 it is ≥ φ ≥ c ≥ F_min(c') / p. Hence **either**
  φ(c,|a|/2) − p·a ≥ F_min(pc)/p   (minimum at the arc of radius 1/(2p) in unfolded units, Prop. 12.1(1)),
**or** the wall is longer than the arc at θ = π − arcsin c', of length (π − arcsin(pc))/p.
Prop. 12.1(1) is already in Lean (`sideF_strictAntiOn`, `sideF_strictMonoOn`); the extension to θ ∈ [π/2, π − arcsin c'] is the same computation.

## 3. The bound
Two cheap reductions: Φ ≥ x + (1−x) + y = 1 + y (as φ(c,A) ≥ c), so assume y ≤ Y₀ := L₃ − 1 ≈ 0.6233;
and by the symmetry Φ(1−x,y,−b) = Φ(x,y,b), assume x ≤ 1/2. Choose

  **p₁ = 2(1−x),  p₂ = 1/(2(1−x)),  q = p₁ − p₂ ≥ 0**

(the right wall's best arc keeps the Y's 30° half-angle: p₂(1−x) = 1/2). Then p₁x, p₂(1−x), qY₀ ∈ [0,1], and unless a bracket
fails, Φ ≥ G(x,y), where

  G(x,y) = F_min(p₁x)/p₁ + F_min(p₂(1−x))/p₂ + F_min(qy)/q + (p₁+p₂)/3 − (p₁x + p₂(1−x))y.

If a bracket fails, L ≥ (failure length) + (the other two chords) ≥ 2.289 > L₃ (numerical minimum over x; see the log).

**G is concave in y** (F_min is concave; the rest is linear in y), so on [0, Y₀] it is smallest at y = 0 or y = Y₀.
Lemma 7.1 therefore reduces to two one-variable inequalities on (0, 1/2]:

  (I₀) G(x, 0) ≥ L₃,   (I₁) G(x, Y₀) ≥ L₃,

with equality only at x = 1/2. Numerically both are decreasing on (0, 1/2), with G − L₃ ≥ 0.666(x−½)² and ≥ 1.473(x−½)².
At x = 1/2 the pressures are (1,1) and G ≡ L₃; equality in Φ ≥ L₃ then forces each bracket to its minimum,
i.e. b = 0, both side arcs of radius 1, and y = y*: the Y.

## 4. Theorem 9.1 for free
With areas 1/3 + δᵢ only the linear term changes: Φ_δ ≥ G + p₁δ₁ + p₂δ₂ (the brackets do not see the areas;
the cut y ≤ Y₀ and the failure case still give L > L₃). Since pᵢ ≤ 2,
  p₁δ₁ + p₂δ₂ + K(|δ₁| + |δ₂| + |δ₁+δ₂|) ≥ 0  whenever K ≥ max pᵢ / 2 = 1
(check the four sign cases). So the main case of Theorem 9.1 holds with K = 1.4 and in fact with any K ≥ 1, for all δ,
with no five-variable search. The easy cases of Theorem 9.1 are unchanged.

## 5. Hand proof of (I₀) and (I₁), and of the bound for every y at once
Two facts about F_min suffice: (a) concavity with F_min(0) = 0 gives the chord bound F_min(t) ≥ 2t·F_min(1/2) for
0 ≤ t ≤ 1/2; (b) √(1−r²) ≥ 1 − r² gives F_min(s) ≥ s − s³/3 for 0 ≤ s ≤ 1. Put u = 1 − x ∈ [1/2, 1), so
p₁x = 2u(1−u) ≤ 1/2, p₂u = 1/2, q = (2u−1)(2u+1)/(2u) ≤ 3/2 and qy ≤ 0.94. Then F_min(p₁x)/p₁ ≥ 2(1−u)F_min(1/2) by (a),
F_min(p₂u)/p₂ = 2u·F_min(1/2), and F_min(qy)/q ≥ y − q²y³/3 by (b). With 2F_min(1/2) + 2/3 = L₃,
1/2 − 2u(1−u) = (2u−1)²/2 and 2u + 1/(2u) − 2 = (2u−1)²/(2u), everything collapses to

  G(x,y) − L₃ ≥ (1−2x)² · [ 1/(6u) + y/2 − (2u+1)²y³/(12u²) ].

The bracket times 12u² is 2u + 6u²y − (2u+1)²y³, increasing in u for y ≤ 0.79 (its u-derivative (2 − 4y³) + u(12y − 8y³) is positive), and at u = 1/2 it is 1 + 1.5y − 4y³ > 0 for y ≤ 0.79 (we need only y ≤ 0.6234, where it is ≈ 0.97). So **G ≥ L₃ for all y ≤ L₃ − 1, with
equality only at x = 1/2**: no concavity-in-y step and no computer. Long-wall cases: arcsin(p₁x) ≤ π/6 gives
L ≥ 5π/12 + 1/2 = 1.809; the right wall gives ≥ 5π/6; the stem gives L ≥ 1 + π/3. All exceed L₃.

## What is left to make this a proof
1. ~~(I₀), (I₁)~~: done by hand in Section 5.
2. ~~Long-wall bounds~~: done in Section 5.
3. ~~Bracket lemma on [π/2, π − arcsin c']~~: `sideF_ge_Fmin`, `bracket` in Lean. The junction is interior, so 0 < x, y and no chord is 0. At x = 1/2, q = 0 and the stem bound is just φ ≥ y.
4. ~~Equality case~~: `lemmaG_eq_iff` in Lean.
5. An independent check of this note, then a revision of `papers/square3.tex` (Lemma 7.1, Theorem 9.1, Appendix).
