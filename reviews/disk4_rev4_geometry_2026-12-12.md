# Adversarial check of the geometric steps: disk into four equal areas, revision 4

Source read: `papers/disk4.tex` (commit `1f6c5f5`, 603 lines), with `code/disk4/v2/` (explicit.py, cap.py, hfam.py, hgeo.py and their logs) and `lean/DiskProof/Concave.lean`.
Scope: every geometric and topological step, every case split, the use of the cited facts, and whether each coded inequality is the one the argument needs. The arithmetic itself was not redone.
Date: 2026-12-12.

*Note added at push: all fixes listed below are in revision 4 as published. Cañete–Ritoré's Figure 6 was checked afterwards: configuration (1) is the H, so the paper says "the equal-area case" of Conjecture 5.2.*

## Summary

No step is broken. The proof chain (minimizer → stationary → connected regions → area window → H layout → geodesic H → H at s\*) is complete, and every case split covers the degenerate cases. Five places need a fix before submission. One is about what the paper claims, and the other four are local gaps in wording or definitions. None of them changes a constant or a conclusion.

| # | Step | Verdict |
|---|---|---|
| 1 | What is proved vs. Cañete–Ritoré Conj. 5.2 | **Overclaim in the abstract and Problem 1** (the math is unaffected) |
| 2 | Cycle isoperimetric inequality (inside Lemma 4.3) | Holds, with a fixable gap: the counting inequality is false as written |
| 3 | Circular symmetrization (Lemma 4.2) | Holds, with a fixable gap: the slit when m(r) = 2π |
| 4 | Deduction of Theorem 1.2 from Theorem 5.2 | Holds, with a fixable gap: an inequality points the wrong way |
| 5 | Dual bound (Lemma 4.6) | Holds as used; the statement is too general |
| 6 | Citations (C1), (C2) | Hold within their hypotheses; the reference numbers need adjusting |
| 7 | Cosmetic items | "23 inequalities" vs 20 checks; a sign typo; two small unstated facts |
| — | All other steps | Hold (details below) |

---

## 1. What is proved vs. Cañete–Ritoré Conjecture 5.2 — overclaim

The abstract says "We prove ... a conjecture of Cañete and Ritoré (2004)", and Problem 1.1 is attributed to "[CR, Conj. 5.2]" as a statement about four regions of area π/4.

In arXiv math/0307207v1, Conjecture 5.2 concerns four regions of **prescribed areas**, and conjectures that the minimizer is configuration (1) of their Figure 6. It covers arbitrary areas. The surrounding text mentions equal areas only for the Surface Evolver estimates. The paper proves only the case a₁ = … = a₄ = π/4.

**Fix.** Say "the equal-area case of Conjecture 5.2" in the title block, the abstract, Problem 1.1 and the sentence after Theorem 1.2. The penalized method does not obviously extend to unequal areas, because the window, the layouts and the H search are all centered at q = π/4.

Caveat: I read CR through a text-extraction tool. I could not see Figure 6, so I could not confirm that configuration (1) is the H. The authors should check the conjecture's wording and the figure in the PDF.

## 2. Cycle isoperimetric inequality (proof of Lemma 4.3) — fixable gap

As written, U_k = {w ≥ k} is defined off Z, so it is an open set that excludes Z. Its topological boundary then contains every point of Z that touches {w ≥ k}, not only the points where w jumps across k. The sentence "that arc lies in ∂U_k for at most |j| values of k, and Σ_k length(∂U_k) ≤ length(Z)" is false for these sets.

**Counterexample.** Let Z be two counterclockwise circles of radii 1 and 1/2. Then length(Z) = 3π, w = 2 on the small disk and 1 on the annulus. With U_1 = {w ≥ 1} off Z, ∂U_1 is both circles (3π), and ∂U_2 is the small circle (π). The sum is 4π > 3π. This situation does occur in the application: Γ + τ generally has regions with w = 2.

**Fix.** Take U_k = int cl{w ≥ k} (and U_{−k} = int cl{w ≤ −k}). The areas are unchanged, and ∂U_k is exactly the set of arcs where w jumps across k, so the counting and (C3) apply as stated. The final inequality length(Z) ≥ 2√(π|∫w|) is true, and the rest of Lemma 4.3 is correct (see §8).

## 3. Circular symmetrization (Lemma 4.2) — fixable gap

C° = {re^{iφ} : |φ| < m(r)/2} with m(r) = 2π is the annulus minus the ray φ = π. Its topological relative boundary then contains a slit, and the claim "total length at most P(C; D)" is false for that boundary.

**Counterexample.** C = {0.3 < |z| < 0.6}. Then P(C) = 1.8π, and ∂C° is the two circles plus the slit [−0.6, −0.3], so its length is 1.8π + 0.3.

In Lemma 4.3 the slit is traversed once in each direction and cancels, so nothing downstream breaks.

**Fix.** Define C° as int cl of that set, or count the boundary with multiplicity.

Also worth one sentence: n is even on each J, because the crossings alternate between entering and leaving C. This holds since C = int cl C, so no wall has C on both sides. The proof uses n ∈ {0} ∪ [2, ∞) without saying why n ≠ 1.

The rest of the lemma holds:
- R₀ is finite, since a non-centered circle or a line has finitely many critical points of |z|.
- |m′| ≤ Σ|φ_k′| holds.
- The Minkowski step √(n² + r²S²) ≥ 2√(1 + r²m′²/4) holds for n ≥ 2.
- The jump of m at a radius in R₀ is bounded by the angle of the concentric walls there.
- m(r) → θ holds.

## 4. Deduction of Theorem 1.2 from Theorem 5.2 — fixable gap

The text says: "F(E) = L(E) ≤ L(H\*) = F(H\*), and min F ≤ L\*, so E minimizes F". The second inequality points the wrong way to give the conclusion.

**Fix.** By Lemma 5.3 a minimizer exists, and by Theorem 5.2 it is H\*, so min F = L\*. Then F(E) ≤ min F, so E is a minimizer, and Theorem 5.2 gives E = H\*. The same two lines also show that H\* is least-perimeter among equal-area partitions: for any such E′, L(E′) = F(E′) ≥ min F = L\*.

## 5. Dual bound (Lemma 4.6) — holds as used

The proof uses 2L = Σ_C P(C; D). That identity needs no wall to have the same region on both sides, which Section 2 proves only for minimizers. Every use of the lemma (Prop. 5.4, Lemma 5.7) is for a minimizer.

**Fix.** State the lemma for minimizers, or for stationary partitions in which no wall has the same region on both sides.

## 6. Cited facts (C1), (C2) — hold within their hypotheses; adjust references

**(C1) is [CR, Thm 1.7].** It is stated for any n and allows disconnected regions. Interior regularity (curves of constant curvature meeting in threes at 120°) and boundary regularity (walls meet ∂D one at a time and orthogonally) are in the statement. "Finitely many components" is in its proof.

Three consequences matter here:
- The n = 3 or fewer case, used when a region of an F-minimizer is empty, is covered.
- Junctions on the circle are excluded, because walls arrive one at a time.
- Two walls cannot end at the same boundary point.

Suggest citing the proof for the finiteness claim.

**(C2).** [CR, Prop. 1.2(iii)] is the vertex condition h_ij + h_jk + h_ki = 0. The pressures with h_ij = p_i − p_j are eq. (1.5), built from (iii) and from 1.2(i) (constant curvature on each C_ij).

**Fix.** Cite "Prop. 1.2(i),(iii) and (1.5)".

The pressures are defined per region even when a region is disconnected (CR allows nonconnected regions from §1.1). This is what the stray argument needs, and it is satisfied, because an F-minimizer is a least-perimeter partition for its own areas. Lemma 5.8 (geodesic walls) uses exactly (1.3).

## 7. Cosmetic items

- The abstract, §1 ("What changed"), the code table in §6 and the v2 README say **23** explicit inequalities. The paper's table lists 19 items (S1–S6, M, W, L1–L8, H1–H3), and `explicit.log` has **20** "ok" lines (W counts twice). Make the count consistent.
- Prop. 5.12, outer part: "∂_r P_r has the sign of 2r − (1+r²)cos x" is reversed. ∂_r P_r = 2[(1+r²)cos x − 2r]/(1+r²−2r cos x)², so it has the sign of (1+r²)cos x − 2r. The conclusion that the angle decreases in r when cos x < 2r/(1+r²) is right.
- (L1) is stated for n_∂ ≤ 2, but the bound uses exactly two islands. For n_∂ = 1 there are three islands, which is fine because 2√(π w₁) ≈ 2.84 > I_min. One clause would say so.
- Prop. 5.12, |b| ≥ 0.65: "φ ↦ ∫_{−g}^{g} P_r(t−φ)dt is decreasing on [0, π]" describes the right end arc. The argument is about the left end arc, whose angle depends on π − φ. The conclusion (maximum at φ = π/2) is right, but write the integral for the left arc.

---

## 8. Steps that hold (what I checked)

**Lemma 4.3 (trace bound K), apart from §2.**
- The orientations of Γ, A, χ, σ, τ are consistent.
- The chain identity (Γ+χ) − (σ+χ) + (σ+τ) = Γ+τ holds.
- The cases b = 0, θ = 0 and θ = 2π are right. The bound holds even when σ leaves the disk or is a major arc.
- The parametrization was rederived: radius sin a / sin b, arc length 2 sin a · g₀(b), segment area 4 sin²a · h(b), and seg(θ) = 4 sin²a · h(a).

**Prop. 4.5 (concavity of Φ_λ).**
- The level set lies in 0 < a+b < π, because h(b) ∈ (h(−a), h(π−a)).
- t is increasing in both a and c along the lines a+b = c, so a+b decreases along a level set.
- d/da(K + 2λa) = 2(cos(a+b) + λ) has a single sign change, so the minimizer is unique.
- K tends to 2√(πt) and 2√(π(π−t)) at the endpoints.
- The envelope step gives V′/τ′ = ∂K/∂t = sin b / sin a, and its derivative is −sin β₀ / sin² a < 0.
- Φ(π) = 2πλ is the limit of V.

**Prop. 5.4 (stray area), Steps 1–3.** Every inequality was rechecked:
- the direction of each inequality;
- the interval on which each function is concave;
- the endpoint values against (S1)–(S6), with pen(a) = (μ−ν)(q−a) for a ≤ q;
- both subcases of a < 2t₀;
- ρ ≥ 0 when T = 0.

The Lean hypotheses S1–S6 in `Concave.lean` match the paper's (S2 and S6 with Φ(P) = 2πλ and P − q = 3q), and so do the coded lines in `explicit.py`.

**Lemma 5.5 and Cor. 5.6 (merging).**
- A cluster's boundary consists only of walls to main components, by maximality.
- The shared wall is at least ¼P, since there are at most four main components. P(int cl G) ≥ I(g) holds.
- Subadditivity of I applies.
- Σ|a′−a| ≤ 2T holds.
- The merged regions are connected.
- I(T) ≥ (T/t₀)I(t₀) > 4μT for T < t₀.

Empty regions and clusters made of components of several regions were also checked: the merge is still valid.

**Lemma 5.7 (area window).**
- Σχ ≤ B is derived correctly.
- The 2³ choices of interval for a₂, a₃, a₄ are covered.
- On each choice the sum is concave on the polytope, and every vertex has three coordinates at endpoints.
- The code enumerates every choice of free coordinate (including a₁) and keeps doubtful points conservatively.
- Empty regions are the vertex χ(0).

**Lemma 5.8 (geodesic walls).**
- The curvature of a geodesic is 2x·n/(1−|x|²) (rederived from |c|² = 1 + R²).
- The three normals sum to 0, and the curvatures sum to 0 by (1.3).
- Induction on the leaves of the internal tree works.

**Lemma 5.9 (layouts).** The hostile cases were each checked:
- A cycle of walls encloses a whole region, since a connected region cannot cross the Jordan curve, so n_∂ = 4 gives a forest.
- Degree-2 vertices are impossible, since the same pressure pair gives the same circle.
- A tree with ℓ boundary leaves splits one face into ℓ, so Σ(ℓ_k − 1) = 3. Trees with ℓ = 1 are impossible.
- The four kinds are exhaustive, and the H has a unique combinatorial type.
- Empty regions are excluded by the window.
- A region with trace 0 cannot touch ∂D at a point, by the boundary regularity in (C1).
- A wall with the same region on both sides is impossible for minimizers.

**Prop. 5.10 (L1–L8).**
- Each lower bound uses only perimeters of regions or of unions of adjacent regions (star, path, Y + chord).
- The Y + chord bound adds the three inequalities correctly.
- The linearization for n_∂ = 3 needs only the two one-sided chord slopes. The logged checks are exactly those (L5–L7), and (L5)'s margin 0.0977 matches my hand value of 2.2 − 2.1025.

**Lemma 5.11 (hypercycle lens).**
- The isosceles ideal triangle gives cosh d = 1/sin 60°, and the hypercycle angle is φ = 30°, from sinh d = tan φ.
- The interior angle is 120°.
- ψ = 4π/3 − θ, and ρ is right.
- R = cap ∪ triangle, and the triangle lies inside the convex d-neighborhood of γ.
- The lenses are nested.

**Numerical test.** 4000 random H partitions (s ∈ [0, 0.95], |b| < 0.97, any direction of b), with geodesic walls drawn by sampling. Every end region with arc ≤ 2π/3 satisfied area/hcap(θ) ≤ 0.852. The bound arc ≤ 2g/cos²g held for every sample with s ≥ 0.4 and φ ∈ [0, π/2] (worst slack 3.6·10⁻⁴). (The test script was not kept.)

**Prop. 5.12 (H family).**
- The reduction to u, v ≥ 0 holds: b ↦ b̄ and b ↦ −b̄ come from the reflection symmetries of H_s.
- The arc angle is the Poisson integral.
- The boundary formula t − 2 arctan(...) and the central-wall length were rederived.
- Outer part s ≥ 0.4: cos(t−φ) ≤ sin g on the left arc, and the difference is (sin g − r)² + r²cos²g.
- Outer part |b| ≥ 0.65: the condition 2r/(1+r²) > cos(π/6) holds for all r ≥ 0.65, since 2r/(1+r²) is increasing.
- The three parts cover all (s, b): s ≥ 0.4; s < 0.4 with |b| ≥ 0.65; and s < 0.4 with u, v < 0.65.

The local lemma holds:
- the weighted-pressure bound −ϖΔ;
- the mean-value bound with one intermediate point per row;
- ‖(R₀M)⁻¹‖ ≤ 1/(1−δ);
- max|a_i − q| ≤ Δ.

`hfam.py` matches the paper on every point:
- the rows are the right end, upper middle and left end regions;
- the pressures sit on both end regions;
- G(x\*) = L\* − 2p̃q;
- the window test uses all four areas;
- the F and G tests use a lower bound of Δ;
- "outer" requires |b| ≥ 0.65 on the whole box;
- "near" requires the box to lie inside N.

**Theorem 5.2.** Each step of the chain from a minimizer to H\* is justified, and Lemma 5.3 covers minimizers with empty regions via (C1) for fewer regions.

## 9. Not covered by this check
- The arithmetic of the 20 logged inequalities, the 702 boxes and the enclosures of s\* and L\*. These are covered by the two implementations and Lean.
- Whether CR's Figure 6, configuration (1), is the H. The figure was not visible to me.
- The internals of the cited regularity theory beyond reading the statements.
