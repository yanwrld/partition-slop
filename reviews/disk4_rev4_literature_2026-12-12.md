# Disk into four equal areas: literature sweep (2004 to Dec 2026)

Written 2026-12-12 for the disk4 rev4 paper (`papers/disk4.tex`).

## Verdict

Nobody has published a proof that the least-perimeter partition of the unit disk into four equal areas is the H
(Cañete–Ritoré 2004, Conjecture 5.2). Every survey and recent paper I found still lists it as open, and the
newest one is Headley–Cox 2019, where only n = 3 is proven in the disk.

There is one important partial precedent, which the paper must cite. Antonio Cañete's PhD thesis
(Granada, 2007, advisor Ritoré), §7.6, Lemma 7.6.1, proves a weaker statement. If the four regions are connected,
the minimizer for areas near π/4 has the H's combinatorial type and not the "triangle island" type.
- Its case reduction is asserted as easy, without the case check. That gives two candidate types.
- It assumes, as a natural guess, that the triangle type is 3-fold symmetric.
- It does not prove connectedness.
- It does not identify which H (no symmetry or uniqueness inside the H family).

So the unconditional theorem, connectedness, and the exact symmetric H with L* = 3.9457029672… still appear to be new.
The conditional step "connected implies H-type" is partly in print, in the thesis.

## What was searched

- **Primary papers:**
  - Cañete–Ritoré, Indiana Univ. Math. J. 53 (2004) 883–904 (arXiv math/0307207). §5 has only Surface Evolver
    numerics and a heuristic for n = 4. Lemma 2.1 says the highest-pressure region has at most n−1 nonhexagonal
    components.
  - Paolini–Tamagnini (arXiv 1612.00178), and the cvgmt "minimal cluster" listing.
- **Citing and related work 2004–2026:**
  - Headley–Cox (arXiv 1901.00319, 2019)
  - Cox's cluster pages (which describe most disc minimizers as conjectural)
  - Cox–Flikkema 2010
  - Bogosel–Oudet (arXiv 1606.02873, 1609.01467, 2102.02891; numerics only)
  - Milman's multi-bubble survey (arXiv 2510.07078)
  - Milman–Neeman on connectedness of cluster boundaries (arXiv 2512.15403)
  - Novaga–Paolini–Tortorelli (arXiv 2312.13709, 2507.14112)
  - Alama–Bronsard–Vriend (arXiv 2307.12200)
  - Cañete–Fernández–Márquez (arXiv 2311.13882)
  - Engelstein's sphere n = 4 (arXiv 0903.4097, DCG 2010)
- **Spanish-language sources:**
  - the Granada repository (digibug)
  - Cañete's Sevilla profile, which lists a 2004 RSME conference paper "Least-perimeter partitions of the disk"
    solving n = 2, 3 only
  - the 2007 thesis above
- **Capillarity sources:**
  - Maggi, *Sets of Finite Perimeter…*, ch. 19 (full chapter read)
  - Wang–Xia (arXiv 1708.06861)
  - Xia–Zhang, "Uniqueness for volume-constraint local energy-minimizing sets in a half-space or a ball"
    (arXiv 2106.14780, Adv. Calc. Var., DOI 10.1515/acv-2022-0106). Volume-constrained local minimizers of
    P(E;B) − β P(E;∂B) in a ball are spherical caps at angle arccos β. No profile formula or concavity.
  - Goldman–Novaga–Prade (arXiv 2603.24483)
  - capillary isoperimetry outside convex sets (arXiv 2406.19011, 2509.10200)
  - Caldiroli (arXiv 1411.7541; parametric surfaces in R³, no profile concavity)
- **Limits:**
  - The OpenAlex API was blocked from this session, and Google Scholar refuses automated reads. So I did not get
    a full forward-citation list of Cañete–Ritoré or Paolini–Tamagnini; I covered them through web and arXiv
    searches instead.
  - zbMATH and Semantic Scholar were reached only through search results.
  - A paper that cites Cañete–Ritoré without mentioning "disk" or "four" in its abstract could have been missed.

## The thesis in detail

A. Cañete, *Problemas isoperimétricos en superficies*, PhD thesis, Universidad de Granada, 2007.
ISBN 978-84-338-4467-5. Open access: https://digibug.ugr.es/bitstream/handle/10481/1644/16847805.pdf
(printed page = pdf page − 15).

- Ch. 7 "Particiones isoperimétricas de un disco plano" reproduces and extends Cañete–Ritoré.
- §7.6 (printed pp. 158–160) states Conj. 7.1 (regions connected) and Conj. 7.2–7.4 (n = 4, 5, 6).
- **Lemma 7.6.1:** for areas π/4, configuration (1), the H, has less perimeter than the configuration with one
  three-sided interior region and three outer regions. The thesis concludes that, among partitions into four
  connected regions with areas near π/4, the minimizer is configuration (1).
- **Proof outline:**
  - Connectedness reduces the cases to these two types (asserted as easy).
  - The triangle type is taken to be symmetric.
  - Pressures and Gauss–Bonnet make the inner region convex.
  - A side shorter than 0.3 forces area > π/4.
  - Hence L ≥ π + 0.9 > 4, which is not minimizing by Lemma 7.2.1.
  - Near-equal areas follow by continuity.

**For disk4:** cite this lemma where the paper rules out the non-H types in the connected case. Say plainly what
the thesis assumes that rev4 proves: connectedness, the case enumeration, and which H.

## Status of each new lemma

| Lemma in rev4 | Status | Nearest source |
|---|---|---|
| Φ_λ closed form and concavity (Prop. cap) | No source found for the disk; likely folklore-level. The ingredients are classical. | See below |
| Trace-constrained bound K(θ,t) (Lemma K) | No disk source found. Same method as a known half-space theorem. | Maggi Thm 19.15 |
| Penalized L + μΔ merge (Lemma merge) | No source found for this exact argument. Same spirit as known component-removal arguments. | Paolini–Tamagnini; C-R Lemma 2.1 / thesis Lemma 7.3.1 |
| Circular symmetrization (Lemma sym) | Known. | Pólya–Szegő; Cianchi et al. arXiv 2311.17818 |

### Φ_λ in detail

- Minimizers of P(C; D) + λ·(boundary trace) at fixed area are single circular arcs meeting ∂D at the Young angle.
  This is classical: Maggi Thm 19.8 (Young's law), Thm 19.21, Wang–Xia for stable capillary surfaces in a ball,
  and Xia–Zhang (arXiv 2106.14780) for volume-constrained local minimizers in a ball (their β = cos θ, the same
  sign convention as Maggi).
- **Sign convention:** Maggi's energy is F_β = P(E; A) − β P(E; ∂A), with ν_E·ν_A = −β. Our λ-weighted functional
  is Maggi's with **β = −λ**. The contact condition is then cos θ = λ, and λ = 0 gives orthogonal contact.
  Rev4's a + b = arccos(−λ) appears consistent with this. I did not recheck the angle conventions line by line.
- No source found for:
  - the closed form in the disk (the τ(a), V(a) parametrization)
  - the derivative Φ_λ' = sin(β0 − a)/sin a
  - its concavity
- Concavity of the unweighted relative profile in convex domains is classical: Sternberg–Zumbrun and later
  Kuwert, Bayle–Rosales. Sternberg–Zumbrun is confirmed through Xia–Zhang's bibliography; the other two are from memory and should be checked. That gives a natural citation
  for "concavity is expected". The weighted version should still be proved, as rev4 does.

### K in detail

Maggi §19.3, Thm 19.15, solves the half-space problem inf{P(E; H) : |E| = 1, P(E; ∂H) = σ}. Its minimizers are
ball caps, obtained by Schwartz symmetrization (Thm 19.11). The proof of Thm 19.21 then takes
ψ(β) = inf_σ (P(F_σ; H) − βσ) (eq. 19.60). This is exactly rev4's two steps (Lemma K, then Φ_λ = inf_θ (K + λθ)),
done in the disk instead of the half-space. So rev4's lemmas are the disk analogues of a textbook argument.
Cite Maggi Thm 19.15 and 19.21 as the model.

### Maggi ch. 19

- I read the whole chapter. It does not contain the disk profile Φ_λ, its closed form or its concavity.
- The ball appears only in Remark 19.2, as a lower-semicontinuity counterexample.
- Finn is credited only in general terms, as a fuller account of capillarity. No container
  or disk result is attributed to Finn.
- β = −λ, as above.
- No further Maggi page is needed.

## Finn, *Equilibrium Capillary Surfaces* (1986), §6.7–6.18, pp. 150–170

These pages were read in full. Ch. 9, pp. 234–235, holds 3-D integral identities and is not relevant.

**Finn's functional.** Finn's subsidiary functional is Φ[Ω*] = |Γ| − cos γ |Σ*| + H_γ |Ω*| with
H_γ = |Σ| cos γ / |Ω|. Here Γ is the interior boundary and Σ* is the wetted part of the wall. It is a fixed-multiplier
(Lagrangian) energy used to decide when a capillary surface exists. It is not an area-constrained profile.
- Its trace weight is −cos γ. Our P + λ·trace is therefore Finn's energy with cos γ = −λ, that is
  γ = arccos(−λ) = β0.
- Finn restricts to 0 ≤ γ ≤ π/2. Our λ ∈ [0, 1) gives γ ∈ [π/2, π), so it is reached through the complement,
  which is Finn's "adjoint" functional in §6.12.

**What the pages contain:**
- **Thm 6.9 (p. 151) and Thm 6.10 (p. 154; first variation, eq. 6.38):** components of a minimizing set are bounded
  by circular arcs of radius R_γ = |Ω|/(|Σ| cos γ). Each arc meets a smooth wall at exactly the angle γ (Young's
  law), with only one-sided inequalities at corners.
- **Thm 6.11 (p. 156):** for 0 < γ < π/2, a minimizing arc is a strict subarc of a semicircle (second variation).
- **Lemmas 6.7–6.8 (p. 150; Lemma 6.6 and the inequalities 6.14–6.15 are on p. 149, which is not in the
  extract):** a minimizing set has finitely many components and arcs. The proof of 6.8 removes an arc that cuts off
  a small set Q and shows the change in Φ is at most (−1 + C H_γ √Q)|Γ| < 0, using the isoperimetric inequality
  (6.15).
- **§6.11 (Lemma 6.10, Thm 6.17):** convex domains, with existence criteria in terms of boundary curvature.
- **§6.16 "Example 1" (pp. 168–169, eq. 6.65):** Σ is the unit circle and Γ is an interior arc of the fixed radius
  R_γ. Finn computes the second variation under rigid motions and notes that 2γ + δ = π, where δ is half the arc's
  opening angle, and that Φ[Γ] > 0, so a solution exists for every γ (a lower spherical cap).
- **§6.17–6.18:** other examples (a strip domain and an ellipse).

**Verdict for each lemma:**
- **Φ_λ:** unchanged. Finn has the Young-angle arc shape (Thm 6.10, eq. 6.38) and one disk example with a single
  arc of fixed radius (§6.16). He never treats the minimal energy as a function of the enclosed area, so there is
  no closed form τ(a), V(a), no Φ_λ' = sin(β0 − a)/sin a and no concavity.
  Cite Finn Thm 6.10 next to Maggi Thm 19.8 for the arc shape.
- **K:** unchanged. Finn fixes the weight on the wetted length and never fixes the wetted length itself, so there is
  no trace-constrained bound. Maggi Thm 19.15 remains the closest source.
- **Merge:** a partial precedent. The proofs of Finn's Lemmas 6.7–6.8 show that, under a linear area term, deleting
  a small component or a small cut-off piece lowers the energy, because the perimeter saved dominates the area
  cost for small areas. That is the same mechanism as rev4's condition μ < I(t0)/(4t0). The rev4 lemma itself
  (merging into a neighbour with L(E') ≤ L(E) − I(T)/4 and Δ(E') ≤ Δ(E) + T, inside a partition) is not in Finn.
  Cite Finn Lemmas 6.7–6.8 as "the same idea in the capillary setting", next to Paolini–Tamagnini.

## Citations to add to disk4

1. Cañete, PhD thesis, Granada 2007, Lemma 7.6.1 and Conj. 7.1–7.2 (with the link above).
2. Maggi, *Sets of Finite Perimeter and Geometric Variational Problems*, CUP 2012, Thm 19.15 and Thm 19.21
   (chapter DOI 10.1017/CBO9781139108133.023), as the half-space model for Lemma K and Φ_λ.
3. Xia–Zhang, arXiv 2106.14780 (Adv. Calc. Var.), or Wang–Xia, arXiv 1708.06861, for capillary minimizers in a
   ball (optional; the 2D case is elementary).
4. Headley–Cox 2019 for the status of the problem.
5. Finn, *Equilibrium Capillary Surfaces*, Springer 1986: Thm 6.10 (eq. 6.38) for arcs meeting the wall at the
   Young angle, at Prop. cap; Lemmas 6.7–6.8 (p. 150) as a precedent for removing small components under an area
   penalty, at Lemma merge.

## Side flags on disk4.tex

- Cañete–Ritoré is Indiana Univ. Math. J. 53 (2004) 883–904, which is what rev4 cites.

## Paywalled sources that could change a verdict

Only these three were worth getting. Finn's chapter 6 is now in hand. None is likely to hold a proof of the n = 4 problem itself.

1. **R. Finn, *Equilibrium Capillary Surfaces*, Springer (Grundlehren 284), 1986.** Pages 150–170 have now been
   read (see above), and no verdict changed. Page 149, with Lemma 6.6 and the inequalities 6.14–6.15, would only
   firm up the merge citation.
   ISBN of the softcover reprint: 9781461385868. I could not confirm a publisher page, so no link is given.
   Look in the chapters on capillary surfaces in containers and on the "capillary tube" or circular cylinder. The
   question is whether a 2D cross-section gives the arc-versus-area relation in a disk, or anything like Φ_λ, in
   closed form. If it does, Prop. cap becomes "known, Finn ch. X".
2. **P. Sternberg, K. Zumbrun, "A Poincaré inequality with applications to volume-constrained area-minimizing
   surfaces", J. reine angew. Math. 503 (1998) 63–85.**
   Publisher: De Gruyter (Crelle). Xia–Zhang's bibliography gives this exact citation. I could not confirm a DOI page.
   Look for the concavity of the relative isoperimetric profile in convex domains, and whether it is stated with a
   boundary-weight (capillary) term. A weighted version would cover rev4's concavity claim.
   The related open record is Sternberg–Zumbrun, ARMA (1998), https://link.springer.com/doi/10.1007/s002050050081.
3. **Cañete–Ritoré, "Least-perimeter partitions of the disk", RSME conference proceedings, 2004.**
   Listed on Cañete's Sevilla profile; I found no online copy. Look for any remark on n = 4 beyond the thesis.

Not needed:
- Pólya–Szegő 1951, since symmetrization is covered by open sources.
- Tomonaga 1974, Bleicher 1987, Cox 2006 (Phil. Mag. Lett. 86, 569–578) and Bogosel–Oudet. Headley–Cox summarize
  them as numerics or n ≤ 3.
