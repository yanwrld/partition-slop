import Sq3Proof.DidoChain

/-!
# Dido's inequality for piecewise `C¹` arcs

`dido_abs`: an abstract Dido inequality in which the arc is only seen through its endpoints, its
area `A` and the isoperimetric inequality for closing curves.
`dido`: a single `C¹` constant-speed arc.
`dido_pw`: the arc is a concatenation of two `C¹` constant-speed arcs of the same speed `ℓ`
(a corner at the junction, no tangency condition).
-/

open MeasureTheory Set Complex
open scoped Real Interval

namespace Sq3Proof

noncomputable section

/-- Positive-area case of the abstract Dido inequality. -/
theorem dido_pos {P Q : ℂ} {A ℓ : ℝ} (hcl : ‖P - Q‖ ≤ ℓ)
    (habs : ∀ (C C' : ℝ → ℂ) (μ : ℝ), (∀ t, HasDerivAt C (C' t) t) → Continuous C' →
      C 0 = Q → C 1 = P → 0 < μ → (∀ t ∈ Icc (0:ℝ) 1, ‖C' t‖ = μ) →
      4 * π * |A + (1 / 2) * ∫ t in (0:ℝ)..1, ((C t).re * (C' t).im - (C t).im * (C' t).re)|
        ≤ (ℓ + μ) ^ 2)
    (hc : 0 < ‖P - Q‖)
    (hS : 0 < A + (1 / 2) * (Q.re * P.im - Q.im * P.re)) :
    phi ‖P - Q‖ (A + (1 / 2) * (Q.re * P.im - Q.im * P.re)) ≤ ℓ := by
  set S := A + (1 / 2) * (Q.re * P.im - Q.im * P.re) with hSdef
  set c := ‖P - Q‖ with hcdef
  have hℓ : 0 < ℓ := lt_of_lt_of_le hc hcl
  obtain ⟨hθmem, hθ⟩ := hinv_spec (u := 4 * S / c ^ 2) (by positivity)
  set θ := hinv (4 * S / c ^ 2) with hθdef
  have hθ0 : 0 < θ := hθmem.1
  have hθπ : θ < π := hθmem.2
  have hsin : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ0 hθπ
  have hArea : arcArea c θ = S := by
    unfold arcArea; rw [hθ]; field_simp
  have hphi : phi c S = arcLen c θ := by
    have := phi_arc hc hθmem; rwa [hArea] at this
  rw [hphi]
  have hρ : 0 < arcRadius c θ := arcRadius_pos hc hθ0 hθπ
  have hlen := arcLen_eq_radius (c := c) hθ0 hθπ
  have hseg := arcArea_eq_segment (c := c) hθ0 hθπ
  rw [hArea] at hseg
  set ρ := arcRadius c θ with hρdef
  set σ : ℝ := 2 * π - 2 * θ with hσdef
  have hσ : 0 < σ := by rw [hσdef]; linarith
  set dx := P.re - Q.re with hdx
  set dy := P.im - Q.im with hdy
  have hc2 : c ^ 2 = dx ^ 2 + dy ^ 2 := by
    rw [hcdef, Complex.sq_norm, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.sub_im, hdx, hdy]; ring
  set a : ℝ := (-dx * Real.sin θ - dy * Real.cos θ) / (2 * Real.sin θ) with ha
  set b : ℝ := (dx * Real.cos θ - dy * Real.sin θ) / (2 * Real.sin θ) with hb
  obtain ⟨e1, e2, e3, e4⟩ := arc_data hsin ha hb
  have hρ2 : ρ ^ 2 = (dx ^ 2 + dy ^ 2) / (4 * Real.sin θ ^ 2) := by
    rw [hρdef]; unfold arcRadius; rw [div_pow, hc2]; congr 1; ring
  have hab : a ^ 2 + b ^ 2 = ρ ^ 2 := by rw [e3, hρ2]
  set p : ℝ := Q.re - a with hp
  set q : ℝ := Q.im - b with hq
  have hsσ : Real.sin σ = -Real.sin (2 * θ) := by
    rw [hσdef, Real.sin_two_pi_sub]
  have hcσ : Real.cos σ = Real.cos (2 * θ) := by
    rw [hσdef, Real.cos_two_pi_sub]
  have hjoin : arcC p q a b σ 0 = Q := by
    apply Complex.ext
    · rw [arcC_re]; simp [hp]
    · rw [arcC_im]; simp [hq]
  have hclose : arcC p q a b σ 1 = P := by
    apply Complex.ext
    · rw [arcC_re, mul_one, hsσ, hcσ]
      have : P.re = Q.re + dx := by rw [hdx]; ring
      rw [this, hp]; linear_combination e1
    · rw [arcC_im, mul_one, hsσ, hcσ]
      have : P.im = Q.im + dy := by rw [hdy]; ring
      rw [this, hq]; linear_combination e2
  have key0 := habs (arcC p q a b σ) (arcC' a b σ) (σ * ρ) (hasDerivAt_arcC p q a b σ)
    (continuous_arcC' a b σ) hjoin hclose (mul_pos hσ hρ)
    (fun r _ => norm_arcC' hσ.le hρ.le hab r)
  have key := le_trans (mul_le_mul_of_nonneg_left (le_abs_self _)
    (by positivity : (0:ℝ) ≤ 4 * π)) key0
  rw [integral_cross_arcC, hsσ, hcσ] at key
  have hT : A + (1 / 2) * (σ * (a ^ 2 + b ^ 2)
      + p * (a * -Real.sin (2 * θ) + b * Real.cos (2 * θ) - b)
      - q * (a * Real.cos (2 * θ) - b * -Real.sin (2 * θ) - a)) = π * ρ ^ 2 := by
    have h1 : a * -Real.sin (2 * θ) + b * Real.cos (2 * θ) - b = dy := by linear_combination e2
    have h2 : a * Real.cos (2 * θ) - b * -Real.sin (2 * θ) - a = dx := by linear_combination e1
    have e4' : b * dx - a * dy = ρ ^ 2 * Real.sin (2 * θ) := by rw [e4, hρ2]
    rw [h1, h2, hab]
    have hS' : A = S - (1 / 2) * (Q.re * P.im - Q.im * P.re) := by
      rw [hSdef]; ring
    rw [hS', hp, hq]
    have hd1 : P.re = Q.re + dx := by rw [hdx]; ring
    have hd2 : P.im = Q.im + dy := by rw [hdy]; ring
    rw [hd1, hd2, hσdef]
    linear_combination hseg + (1 / 2) * e4'
  rw [hT] at key
  have hfin : ℓ + 2 * π * ρ - arcLen c θ = ℓ + σ * ρ := by rw [hlen, hσdef]; ring
  refine dido_arc hc hθ0 hθπ hℓ.le ?_
  rw [hfin]
  have hp0 := Real.pi_pos
  have : π * ρ ^ 2 * (4 * π) = (4 * π) * (π * ρ ^ 2) := by ring
  nlinarith [key]

/-- **Abstract Dido inequality.** `P, Q` the endpoints of an arc of length `ℓ`, `A` its signed
area with respect to the origin, `habs` the isoperimetric inequality for the arc closed up by any
`C¹` constant-speed arc from `Q` to `P`, `hP` the same for a closed arc (`P = Q`). Then
`ℓ ≥ φ(|P - Q|, |S|)` where `S` is the area enclosed by the arc and the chord. -/
theorem dido_abs {P Q : ℂ} {A ℓ : ℝ} (hcl : ‖P - Q‖ ≤ ℓ)
    (habs : ∀ (C C' : ℝ → ℂ) (μ : ℝ), (∀ t, HasDerivAt C (C' t) t) → Continuous C' →
      C 0 = Q → C 1 = P → 0 < μ → (∀ t ∈ Icc (0:ℝ) 1, ‖C' t‖ = μ) →
      4 * π * |A + (1 / 2) * ∫ t in (0:ℝ)..1, ((C t).re * (C' t).im - (C t).im * (C' t).re)|
        ≤ (ℓ + μ) ^ 2)
    (hP : P = Q → 4 * π * |A| ≤ ℓ ^ 2) :
    phi ‖P - Q‖ |A + (1 / 2) * (Q.re * P.im - Q.im * P.re)| ≤ ℓ := by
  by_cases hc : 0 < ‖P - Q‖
  · rcases lt_trichotomy (A + (1 / 2) * (Q.re * P.im - Q.im * P.re)) 0 with hneg | hzero | hpos
    · have key := dido_pos (P := (starRingEnd ℂ) P) (Q := (starRingEnd ℂ) Q) (A := -A) (ℓ := ℓ)
        (by rw [← map_sub, Complex.norm_conj]; exact hcl)
        (by
          intro C C' μ hC hC' h0 h1 hμ hsp
          have hC2 : ∀ t, HasDerivAt (fun s => (starRingEnd ℂ) (C s)) ((starRingEnd ℂ) (C' t)) t :=
            fun t => Complex.conjCLE.hasFDerivAt.comp_hasDerivAt t (hC t)
          have k := habs (fun s => (starRingEnd ℂ) (C s)) (fun s => (starRingEnd ℂ) (C' s)) μ hC2
            (Complex.continuous_conj.comp hC')
            (by simp only [h0]; simp) (by simp only [h1]; simp) hμ
            (fun t ht => by simpa using hsp t ht)
          have e : ∫ t in (0:ℝ)..1, (((starRingEnd ℂ) (C t)).re * ((starRingEnd ℂ) (C' t)).im
              - ((starRingEnd ℂ) (C t)).im * ((starRingEnd ℂ) (C' t)).re)
              = -∫ t in (0:ℝ)..1, ((C t).re * (C' t).im - (C t).im * (C' t).re) := by
            rw [← intervalIntegral.integral_neg]
            congr 1; ext t; simp; ring
          rw [e] at k
          have e2 : -A + (1 / 2) * ∫ t in (0:ℝ)..1, ((C t).re * (C' t).im - (C t).im * (C' t).re)
              = -(A + (1 / 2) * -∫ t in (0:ℝ)..1, ((C t).re * (C' t).im - (C t).im * (C' t).re)) := by
            ring
          rw [e2, abs_neg]; exact k)
        (by rw [← map_sub, Complex.norm_conj]; exact hc)
        (by simp only [Complex.conj_re, Complex.conj_im]; linarith)
      rw [← map_sub, Complex.norm_conj] at key
      rw [abs_of_neg hneg]
      convert key using 2
      simp only [Complex.conj_re, Complex.conj_im]
      ring
    · rw [hzero, abs_zero, phi_zero_area hc]
      exact hcl
    · rw [abs_of_pos hpos]
      exact dido_pos hcl habs hc hpos
  · have h0 : ‖P - Q‖ = 0 := le_antisymm (not_lt.1 hc) (norm_nonneg _)
    have hPQ : P = Q := sub_eq_zero.1 (norm_eq_zero.1 h0)
    rw [h0, phi_zero_chord]
    have hI := hP hPQ
    have hA : A + (1 / 2) * (Q.re * P.im - Q.im * P.re) = A := by rw [hPQ]; ring
    rw [hA]
    have hℓ : 0 ≤ ℓ := h0 ▸ hcl
    have hp := Real.pi_pos
    have : √(π * |A|) ≤ ℓ / 2 :=
      Real.sqrt_le_iff.2 ⟨by positivity, by nlinarith⟩
    linarith

/-- A `C¹` arc of constant speed `0` is constant, so it is closed and encloses no area. -/
lemma const_arc {ℓ : ℝ} (hz : 0 = ℓ) {g g' : ℝ → ℂ} (hg : ∀ t, HasDerivAt g (g' t) t)
    (hg' : Continuous g') (hs : ∀ t ∈ Icc (0:ℝ) 1, ‖g' t‖ = ℓ) :
    g 1 = g 0 ∧ signedArea g g' = 0 := by
  have h0 : ∀ t ∈ Icc (0:ℝ) 1, g' t = 0 := fun t ht => by
    have := hs t ht; rw [← hz] at this; exact norm_eq_zero.1 this
  have hint : ∫ t in (0:ℝ)..1, g' t = 0 := by
    have : ∫ t in (0:ℝ)..1, g' t = ∫ t in (0:ℝ)..1, (0:ℂ) :=
      intervalIntegral.integral_congr fun t ht => by
        rw [Set.uIcc_of_le zero_le_one] at ht; exact h0 t ht
    rw [this]; simp
  have h1 : ∫ t in (0:ℝ)..1, g' t = g 1 - g 0 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hg t) (hg'.intervalIntegrable _ _)
  refine ⟨by rw [← sub_eq_zero, ← h1, hint], ?_⟩
  unfold signedArea
  have : ∫ t in (0:ℝ)..1, ((g t).re * (g' t).im - (g t).im * (g' t).re)
      = ∫ t in (0:ℝ)..1, (0:ℝ) :=
    intervalIntegral.integral_congr fun t ht => by
      rw [Set.uIcc_of_le zero_le_one] at ht; simp [h0 t ht]
  rw [this]; simp

/-- **Lemma `lem:B` (Dido).** Let `γ : [0,1] → ℂ` be a `C¹` arc of constant speed `ℓ` (so of length
`ℓ`) from `P = γ 0` to `Q = γ 1`, and let `S` be the signed area enclosed by `γ` followed by the
chord from `Q` back to `P`. Then `ℓ ≥ φ(|P - Q|, |S|)`. -/
theorem dido {γ γ' : ℝ → ℂ} (hγ : ∀ t, HasDerivAt γ (γ' t) t) (hγ' : Continuous γ')
    {ℓ : ℝ} (hsp : ∀ t ∈ Icc (0:ℝ) 1, ‖γ' t‖ = ℓ) :
    phi ‖γ 0 - γ 1‖
      |signedArea γ γ' + (1 / 2) * ((γ 1).re * (γ 0).im - (γ 1).im * (γ 0).re)| ≤ ℓ := by
  have hℓ0 : 0 ≤ ℓ := by rw [← hsp 0 ⟨le_rfl, zero_le_one⟩]; exact norm_nonneg _
  rcases hℓ0.eq_or_lt with hz | hℓ
  · obtain ⟨e, a⟩ := const_arc hz hγ hγ' hsp
    rw [a, e, ← hz]
    have hz0 : (0:ℝ) + 1 / 2 * ((γ 0).re * (γ 0).im - (γ 0).im * (γ 0).re) = 0 := by ring
    rw [sub_self, norm_zero, phi_zero_chord, hz0]; simp
  · set a1 : Arc := ⟨γ, γ', ℓ, hℓ, hγ, hγ', hsp⟩ with ha1
    have e1 : a1.area = signedArea γ γ' := rfl
    refine dido_abs (P := γ 0) (Q := γ 1) (A := signedArea γ γ') (ℓ := ℓ)
      (by rw [norm_sub_rev]; exact chord_le_length hγ hγ' hsp) ?_ ?_
    · intro C C' μ hC hC' h0 h1 hμ hs
      set a3 : Arc := ⟨C, C', μ, hμ, hC, hC', hs⟩ with ha3
      have e3 : a3.area = (1 / 2) * ∫ t in (0:ℝ)..1, ((C t).re * (C' t).im - (C t).im * (C' t).re) :=
        rfl
      have := chain_isoperimetric_abs (l := [a1, a3]) (by simp) (⟨rfl, h0, h1⟩ : Chain (γ 0) [a1, a3] (γ 0))
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, total, add_zero] at this
      rw [e1, e3] at this
      exact this
    · intro hPQ
      have := chain_isoperimetric_abs (l := [a1]) (by simp) (⟨rfl, hPQ.symm⟩ : Chain (γ 0) [a1] (γ 0))
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, total, add_zero] at this
      rw [e1] at this
      exact this

/-! ### Two arcs with a corner -/

/-- **Dido's inequality for a piecewise-`C¹` arc with one corner.** `η₁` then `η₂` (each of
constant speed `ℓ` on `[0,1]`, glued continuously, `η₂ 0 = η₁ 1`, no tangency condition) from
`P = η₁ 0` to `Q = η₂ 1`. The area `S` enclosed with the chord satisfies `ℓ' ≥ φ(|P-Q|, |S|)`
with `ℓ' = 2ℓ` the total length. -/
theorem dido_pw {η η' ζ ζ' : ℝ → ℂ} (hη : ∀ t, HasDerivAt η (η' t) t) (hη' : Continuous η')
    (hζ : ∀ t, HasDerivAt ζ (ζ' t) t) (hζ' : Continuous ζ') (hjoin : ζ 0 = η 1)
    {ℓ : ℝ} (hsη : ∀ t ∈ Icc (0:ℝ) 1, ‖η' t‖ = ℓ) (hsζ : ∀ t ∈ Icc (0:ℝ) 1, ‖ζ' t‖ = ℓ) :
    phi ‖η 0 - ζ 1‖
      |signedArea η η' + signedArea ζ ζ'
        + 1 / 2 * ((ζ 1).re * (η 0).im - (ζ 1).im * (η 0).re)| ≤ 2 * ℓ := by
  have hℓ0 : 0 ≤ ℓ := by rw [← hsη 0 ⟨le_rfl, zero_le_one⟩]; exact norm_nonneg _
  rcases hℓ0.eq_or_lt with hz | hℓ
  · -- degenerate: both arcs constant
    obtain ⟨e1, a1⟩ := const_arc hz hη hη' hsη
    obtain ⟨e2, a2⟩ := const_arc hz hζ hζ' hsζ
    have hPQ : ζ 1 = η 0 := by rw [e2, hjoin, e1]
    rw [a1, a2, hPQ, ← hz]
    have hn : ‖η 0 - η 0‖ = 0 := by simp
    have hz0 : (0:ℝ) + 0 + 1 / 2 * ((η 0).re * (η 0).im - (η 0).im * (η 0).re) = 0 := by ring
    rw [hn, phi_zero_chord, hz0]
    simp
  · set a1 : Arc := ⟨η, η', ℓ, hℓ, hη, hη', hsη⟩ with ha1
    set a2 : Arc := ⟨ζ, ζ', ℓ, hℓ, hζ, hζ', hsζ⟩ with ha2
    have e1 : a1.area = signedArea η η' := rfl
    have e2 : a2.area = signedArea ζ ζ' := rfl
    have hchk : Chain (η 0) [a1, a2] (ζ 1) := ⟨rfl, hjoin, rfl⟩
    have hcl : ‖η 0 - ζ 1‖ ≤ 2 * ℓ := by
      have c1 := chord_le_length hη hη' hsη
      have c2 := chord_le_length hζ hζ' hsζ
      calc ‖η 0 - ζ 1‖ = ‖(η 0 - η 1) + (ζ 0 - ζ 1)‖ := by rw [hjoin]; ring_nf
        _ ≤ ‖η 0 - η 1‖ + ‖ζ 0 - ζ 1‖ := norm_add_le _ _
        _ ≤ ℓ + ℓ := by rw [norm_sub_rev (η 0), norm_sub_rev (ζ 0)]; exact add_le_add c1 c2
        _ = 2 * ℓ := by ring
    have key := dido_abs (P := η 0) (Q := ζ 1)
      (A := signedArea η η' + signedArea ζ ζ') (ℓ := 2 * ℓ) hcl
      (by
        intro C C' μ hC hC' h0 h1 hμ hsp
        set a3 : Arc := ⟨C, C', μ, hμ, hC, hC', hsp⟩ with ha3
        have e3 : a3.area = (1 / 2) * ∫ t in (0:ℝ)..1, ((C t).re * (C' t).im - (C t).im * (C' t).re) := rfl
        have hch3 : Chain (η 0) [a1, a2, a3] (η 0) := ⟨rfl, hjoin, h0, h1⟩
        have := chain_isoperimetric_abs (l := [a1, a2, a3]) (by simp) hch3
        simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, total, add_zero] at this
        have hs : a1.area + (a2.area + a3.area) = signedArea η η' + signedArea ζ ζ'
            + (1 / 2) * ∫ t in (0:ℝ)..1, ((C t).re * (C' t).im - (C t).im * (C' t).re) := by
          rw [e1, e2, e3]; ring
        rw [hs] at this
        have hl : a1.len + (a2.len + (a3.len)) = ℓ + (ℓ + μ) := rfl
        rw [hl] at this
        calc _ ≤ _ := this
          _ = (2 * ℓ + μ) ^ 2 := by ring)
      (by
        intro hPQ
        have hch2 : Chain (η 0) [a1, a2] (η 0) := ⟨rfl, hjoin, hPQ.symm⟩
        have := chain_isoperimetric_abs (l := [a1, a2]) (by simp) hch2
        simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, total, add_zero] at this
        have hl : a1.len + a2.len = ℓ + ℓ := rfl
        rw [hl, e1, e2] at this
        calc _ ≤ _ := this
          _ = (2 * ℓ) ^ 2 := by ring)
    convert key using 3

end

end Sq3Proof
