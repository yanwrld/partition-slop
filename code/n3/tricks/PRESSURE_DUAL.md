# A computer-free route to Lemma 7.1 and Theorem 9.1 (square into 3): pressure duality

Status: the reduction below is **sketched** (argued here, not refereed). The two one-variable
inequalities it ends with are **numerical** (`pressure_dual.py`, log `pressure_dual.log`).
If both are made rigorous, the three ball-arithmetic checks for n = 3 (1,870 + 32,768 + 93,597 boxes) are no longer needed.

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

## What is left to make this a proof
1. Rigorous proofs of (I₀), (I₁): one-variable, elementary (arcsin and square roots), double root at x = 1/2.
   A derivative-sign argument should do; this is also the route to Lean.
2. The failure-case bound: one-variable, large margin (2.289 vs 1.623).
3. The bracket lemma on [π/2, π − arcsin c'] and the edge x → 0 (chord 0: φ(0,A) = 2√(πA)).
