import Sq3Proof.Dido
import Sq3Proof.Reflect

open MeasureTheory Set Complex AddCircle
open scoped Real Interval

namespace Sq3Proof

noncomputable section

/-- Defect-carrying version of `concat_isoperimetric`. -/
theorem concat_defect {γ γ' C C' : ℝ → ℂ} {ℓ μ : ℝ}
    (hγ : ∀ t, HasDerivAt γ (γ' t) t) (hγ' : Continuous γ')
    (hC : ∀ t, HasDerivAt C (C' t) t) (hC' : Continuous C')
    (hjoin : C 0 = γ 1) (hclose : C 1 = γ 0) (hℓ : 0 < ℓ) (hμ : 0 < μ)
    (hsγ : ∀ t ∈ Icc (0:ℝ) 1, ‖γ' t‖ = ℓ) (hsC : ∀ t ∈ Icc (0:ℝ) 1, ‖C' t‖ = μ) :
    ∃ m : ℂ, 4 * π * (signedArea γ γ' + (1 / 2) * ∫ t in (0:ℝ)..1,
        ((C t).re * (C' t).im - (C t).im * (C' t).re))
      + (1 / 2) * ((ℓ / (ℓ + μ)) * ∫ r in (0:ℝ)..1,
        ‖(1 / (ℓ / (ℓ + μ))) • γ' r - 2 * π * Complex.I * (γ r - m)‖ ^ 2) ≤ (ℓ + μ) ^ 2 := by
  have hL : 0 < ℓ + μ := by linarith
  set L := ℓ + μ with hLdef
  set s := ℓ / L with hsdef
  have hs0 : 0 < s := div_pos hℓ hL
  have hs1 : s < 1 := by rw [hsdef, div_lt_one hL]; linarith
  have h1s : 1 - s = μ / L := by rw [hsdef]; field_simp; linarith
  have h1s0 : 0 < 1 - s := by linarith
  have hγc : Continuous γ := continuous_iff_continuousAt.2 fun t => (hγ t).continuousAt
  have hCc : Continuous C := continuous_iff_continuousAt.2 fun t => (hC t).continuousAt
  set z : ℝ → ℂ := fun t => if t ≤ s then γ (t / s) else C ((t - s) / (1 - s)) with hz
  set u : ℝ → ℂ := fun t => (1 / s) • γ' (t / s) with hu
  set v : ℝ → ℂ := fun t => (1 / (1 - s)) • C' ((t - s) / (1 - s)) with hv
  have hzc : Continuous z := by
    refine Continuous.if_le (by fun_prop) (by fun_prop) continuous_id continuous_const ?_
    intro x hx
    have hx : x = s := hx
    subst hx
    simp [hs0.ne', h1s0.ne', hjoin]
  have huc : Continuous u := by simp only [hu]; fun_prop
  have hvc : Continuous v := by simp only [hv]; fun_prop
  have hzu : ∀ t ∈ Ioo 0 s, HasDerivAt z (u t) t := by
    intro t ht
    have h1 : HasDerivAt (fun x : ℝ => γ (x / s)) ((1 / s) • γ' (t / s)) t :=
      HasDerivAt.scomp t (hγ (t / s)) ((hasDerivAt_id' t).div_const s)
    refine h1.congr_of_eventuallyEq ?_
    filter_upwards [Iio_mem_nhds ht.2] with x hx
    simp only [hz]; rw [if_pos (le_of_lt hx)]
  have hzv : ∀ t ∈ Ioo s 1, HasDerivAt z (v t) t := by
    intro t ht
    have h1 : HasDerivAt (fun x : ℝ => C ((x - s) / (1 - s))) ((1 / (1 - s)) • C' ((t - s) / (1 - s))) t :=
      HasDerivAt.scomp t (hC ((t - s) / (1 - s))) (((hasDerivAt_id' t).sub_const s).div_const (1 - s))
    refine h1.congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds ht.1] with x hx
    simp only [hz]; rw [if_neg (not_le.2 hx)]
  have hper : z 1 = z 0 := by
    simp only [hz]
    rw [if_neg (not_le.2 hs1), if_pos hs0.le]
    simp [hs0.ne', h1s0.ne', hclose]
  have key := isoperimetric_pw hs0.le hs1.le hzc huc hvc hzu hzv hper
  set m : ℂ := ∫ r in (0:ℝ)..1, z r with hm
  -- energy
  have hunorm : ∀ t ∈ Icc (0:ℝ) s, ‖u t‖ = L := by
    intro t ht
    have hr : t / s ∈ Icc (0:ℝ) 1 := ⟨div_nonneg ht.1 hs0.le, (div_le_one hs0).2 ht.2⟩
    simp only [hu, norm_smul, hsγ _ hr, Real.norm_eq_abs, abs_of_pos (one_div_pos.2 hs0)]
    rw [hsdef]; field_simp
  have hvnorm : ∀ t ∈ Icc s (1:ℝ), ‖v t‖ = L := by
    intro t ht
    have hr : (t - s) / (1 - s) ∈ Icc (0:ℝ) 1 :=
      ⟨div_nonneg (by linarith [ht.1]) h1s0.le, (div_le_one h1s0).2 (by linarith [ht.2])⟩
    simp only [hv, norm_smul, hsC _ hr, Real.norm_eq_abs, abs_of_pos (one_div_pos.2 h1s0)]
    rw [h1s]; field_simp
  have hE : pwEnergy u v s = L ^ 2 := by
    unfold pwEnergy
    have e1 : ∫ t in (0:ℝ)..s, ‖u t‖ ^ 2 = ∫ t in (0:ℝ)..s, L ^ 2 := by
      refine intervalIntegral.integral_congr fun t ht => ?_
      rw [Set.uIcc_of_le hs0.le] at ht
      simp only [hunorm t ht]
    have e2 : ∫ t in s..1, ‖v t‖ ^ 2 = ∫ t in s..1, L ^ 2 := by
      refine intervalIntegral.integral_congr fun t ht => ?_
      rw [Set.uIcc_of_le hs1.le] at ht
      simp only [hvnorm t ht]
    rw [e1, e2]
    simp only [intervalIntegral.integral_const, smul_eq_mul]
    ring
  -- area
  have hzl : ∀ t ∈ Icc (0:ℝ) s, z t = γ (t / s) := by
    intro t ht; simp only [hz]; rw [if_pos ht.2]
  have hzr : ∀ t ∈ Icc s (1:ℝ), z t = C ((t - s) / (1 - s)) := by
    intro t ht
    simp only [hz]
    by_cases h : t ≤ s
    · have : t = s := le_antisymm h ht.1
      subst this
      rw [if_pos le_rfl]; simp [hs0.ne', hjoin]
    · rw [if_neg h]
  have hA1 : ∫ t in (0:ℝ)..s, ((z t).re * (u t).im - (z t).im * (u t).re)
      = ∫ r in (0:ℝ)..1, ((γ r).re * (γ' r).im - (γ r).im * (γ' r).re) := by
    have : ∫ t in (0:ℝ)..s, ((z t).re * (u t).im - (z t).im * (u t).re)
        = ∫ t in (0:ℝ)..s, (1 / s) * (fun r => ((γ r).re * (γ' r).im - (γ r).im * (γ' r).re)) (t / s) := by
      refine intervalIntegral.integral_congr fun t ht => ?_
      rw [Set.uIcc_of_le hs0.le] at ht
      simp only [hzl t ht, hu, Complex.smul_re, Complex.smul_im, smul_eq_mul]
      ring
    rw [this, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_comp_div (fun r => ((γ r).re * (γ' r).im - (γ r).im * (γ' r).re)) hs0.ne']
    simp [hs0.ne']
  have hA2 : ∫ t in s..1, ((z t).re * (v t).im - (z t).im * (v t).re)
      = ∫ r in (0:ℝ)..1, ((C r).re * (C' r).im - (C r).im * (C' r).re) := by
    have : ∫ t in s..1, ((z t).re * (v t).im - (z t).im * (v t).re)
        = ∫ t in s..1, (fun x : ℝ => (1 / (1 - s)) * (fun r => ((C r).re * (C' r).im - (C r).im * (C' r).re)) (x / (1 - s))) (t - s) := by
      refine intervalIntegral.integral_congr fun t ht => ?_
      rw [Set.uIcc_of_le hs1.le] at ht
      simp only [hzr t ht, hv, Complex.smul_re, Complex.smul_im, smul_eq_mul]
      ring
    rw [this, intervalIntegral.integral_comp_sub_right (fun x : ℝ => (1 / (1 - s)) * (fun r => ((C r).re * (C' r).im - (C r).im * (C' r).re)) (x / (1 - s))) s,
      intervalIntegral.integral_const_mul,
      intervalIntegral.integral_comp_div (fun r => ((C r).re * (C' r).im - (C r).im * (C' r).re)) h1s0.ne']
    simp [h1s0.ne']
  have hA : pwArea z u v s = signedArea γ γ' + (1 / 2) * ∫ t in (0:ℝ)..1,
        ((C t).re * (C' t).im - (C t).im * (C' t).re) := by
    unfold pwArea signedArea
    rw [hA1, hA2]; ring
  have n2 : 0 ≤ ∫ t in s..1, ‖v t - 2 * π * Complex.I * (z t - m)‖ ^ 2 :=
    intervalIntegral.integral_nonneg hs1.le (fun _ _ => by positivity)
  have hD1 : ∫ t in (0:ℝ)..s, ‖u t - 2 * π * Complex.I * (z t - m)‖ ^ 2
      = s * ∫ r in (0:ℝ)..1, ‖(1 / s) • γ' r - 2 * π * Complex.I * (γ r - m)‖ ^ 2 := by
    have : ∫ t in (0:ℝ)..s, ‖u t - 2 * π * Complex.I * (z t - m)‖ ^ 2
        = ∫ t in (0:ℝ)..s, (fun r => ‖(1 / s) • γ' r - 2 * π * Complex.I * (γ r - m)‖ ^ 2) (t / s) := by
      refine intervalIntegral.integral_congr fun t ht => ?_
      rw [Set.uIcc_of_le hs0.le] at ht
      simp only [hzl t ht, hu]
    rw [this, intervalIntegral.integral_comp_div
      (fun r => ‖(1 / s) • γ' r - 2 * π * Complex.I * (γ r - m)‖ ^ 2) hs0.ne']
    simp [hs0.ne']
  refine ⟨m, ?_⟩
  rw [hA, hE, hD1] at key
  linarith

lemma const_dist {γ γ' : ℝ → ℂ} (hγ : ∀ t, HasDerivAt γ (γ' t) t) {m : ℂ} {k : ℝ}
    (h : ∀ t ∈ Icc (0:ℝ) 1, γ' t = (k : ℂ) * (2 * π * Complex.I * (γ t - m))) :
    ∀ t ∈ Icc (0:ℝ) 1, ‖γ t - m‖ = ‖γ 0 - m‖ := by
  have hd : ∀ t ∈ Icc (0:ℝ) 1, HasDerivAt (fun x => ‖γ x - m‖ ^ 2) 0 t := by
    intro t ht
    have := ((hγ t).sub_const m).norm_sq
    convert this using 1
    rw [h t ht]
    have e : inner ℝ (γ t - m) ((k : ℂ) * (2 * π * Complex.I * (γ t - m))) = 0 := by
      rw [Complex.inner]
      have : ((k : ℂ) * (2 * π * Complex.I * (γ t - m))) * (starRingEnd ℂ) (γ t - m)
          = ((k * (2 * π) * ‖γ t - m‖ ^ 2 : ℝ) : ℂ) * Complex.I := by
        have := Complex.mul_conj (γ t - m)
        rw [Complex.normSq_eq_norm_sq] at this
        push_cast at this ⊢
        linear_combination ((k : ℂ) * (2 * π * Complex.I)) * this
      rw [this, Complex.re_ofReal_mul, Complex.I_re, mul_zero]
    rw [e]; simp
  have hc : ContinuousOn (fun x => ‖γ x - m‖ ^ 2) (Icc 0 1) := by
    have : Continuous γ := continuous_iff_continuousAt.2 fun t => (hγ t).continuousAt
    exact (by fun_prop : Continuous fun x => ‖γ x - m‖ ^ 2).continuousOn
  have hconst := constant_of_has_deriv_right_zero hc
    (fun x hx => (hd x ⟨hx.1, hx.2.le⟩).hasDerivWithinAt)
  intro t ht
  have := hconst t ht
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 this

/-- **Dido, equality case (`lem:B`).** If the length of the arc equals `φ(|P-Q|, |A|)` with
positive chord and positive area, then `γ` lies on a circle. -/
theorem dido_eq {γ γ' : ℝ → ℂ} (hγ : ∀ t, HasDerivAt γ (γ' t) t) (hγ' : Continuous γ')
    {ℓ : ℝ} (hsp : ∀ t ∈ Icc (0:ℝ) 1, ‖γ' t‖ = ℓ)
    (hc : 0 < ‖γ 0 - γ 1‖)
    (hS : 0 < signedArea γ γ' + (1 / 2) * ((γ 1).re * (γ 0).im - (γ 1).im * (γ 0).re))
    (heq : ℓ = phi ‖γ 0 - γ 1‖
      |signedArea γ γ' + (1 / 2) * ((γ 1).re * (γ 0).im - (γ 1).im * (γ 0).re)|) :
    ∃ m : ℂ, ∃ ρ : ℝ, 0 < ρ ∧ ∀ t ∈ Icc (0:ℝ) 1, ‖γ t - m‖ = ρ := by
  rw [abs_of_pos hS] at heq
  set S := signedArea γ γ' + (1 / 2) * ((γ 1).re * (γ 0).im - (γ 1).im * (γ 0).re) with hSdef
  set c := ‖γ 0 - γ 1‖ with hcdef
  have hcl : c ≤ ℓ := by rw [hcdef, norm_sub_rev]; exact chord_le_length hγ hγ' hsp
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
  have hρ : 0 < arcRadius c θ := arcRadius_pos hc hθ0 hθπ
  have hlen := arcLen_eq_radius (c := c) hθ0 hθπ
  have hseg := arcArea_eq_segment (c := c) hθ0 hθπ
  rw [hArea] at hseg
  set ρ := arcRadius c θ with hρdef
  set σ : ℝ := 2 * π - 2 * θ with hσdef
  have hσ : 0 < σ := by rw [hσdef]; linarith
  set dx := (γ 0).re - (γ 1).re with hdx
  set dy := (γ 0).im - (γ 1).im with hdy
  have hc2 : c ^ 2 = dx ^ 2 + dy ^ 2 := by
    rw [hcdef, Complex.sq_norm, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.sub_im, hdx, hdy]; ring
  set a : ℝ := (-dx * Real.sin θ - dy * Real.cos θ) / (2 * Real.sin θ) with ha
  set b : ℝ := (dx * Real.cos θ - dy * Real.sin θ) / (2 * Real.sin θ) with hb
  obtain ⟨e1, e2, e3, e4⟩ := arc_data hsin ha hb
  have hρ2 : ρ ^ 2 = (dx ^ 2 + dy ^ 2) / (4 * Real.sin θ ^ 2) := by
    rw [hρdef]; unfold arcRadius; rw [div_pow, hc2]; congr 1; ring
  have hab : a ^ 2 + b ^ 2 = ρ ^ 2 := by rw [e3, hρ2]
  set p : ℝ := (γ 1).re - a with hp
  set q : ℝ := (γ 1).im - b with hq
  have hsσ : Real.sin σ = -Real.sin (2 * θ) := by
    rw [hσdef, Real.sin_two_pi_sub]
  have hcσ : Real.cos σ = Real.cos (2 * θ) := by
    rw [hσdef, Real.cos_two_pi_sub]
  have hjoin : arcC p q a b σ 0 = γ 1 := by
    apply Complex.ext
    · rw [arcC_re]; simp [hp]
    · rw [arcC_im]; simp [hq]
  have hclose : arcC p q a b σ 1 = γ 0 := by
    apply Complex.ext
    · rw [arcC_re, mul_one, hsσ, hcσ]
      have : (γ 0).re = (γ 1).re + dx := by rw [hdx]; ring
      rw [this, hp]; linear_combination e1
    · rw [arcC_im, mul_one, hsσ, hcσ]
      have : (γ 0).im = (γ 1).im + dy := by rw [hdy]; ring
      rw [this, hq]; linear_combination e2
  obtain ⟨m, key⟩ := concat_defect hγ hγ' (hasDerivAt_arcC p q a b σ)
    (continuous_arcC' a b σ) hjoin hclose hℓ (μ := σ * ρ) (mul_pos hσ hρ) hsp
    (fun r _ => norm_arcC' hσ.le hρ.le hab r)
  rw [integral_cross_arcC, hsσ, hcσ] at key
  have hT : signedArea γ γ' + (1 / 2) * (σ * (a ^ 2 + b ^ 2)
      + p * (a * -Real.sin (2 * θ) + b * Real.cos (2 * θ) - b)
      - q * (a * Real.cos (2 * θ) - b * -Real.sin (2 * θ) - a)) = π * ρ ^ 2 := by
    have h1 : a * -Real.sin (2 * θ) + b * Real.cos (2 * θ) - b = dy := by linear_combination e2
    have h2 : a * Real.cos (2 * θ) - b * -Real.sin (2 * θ) - a = dx := by linear_combination e1
    have e4' : b * dx - a * dy = ρ ^ 2 * Real.sin (2 * θ) := by rw [e4, hρ2]
    rw [h1, h2, hab]
    have hS' : signedArea γ γ' = S - (1 / 2) * ((γ 1).re * (γ 0).im - (γ 1).im * (γ 0).re) := by
      rw [hSdef]; ring
    rw [hS', hp, hq]
    have hd1 : (γ 0).re = (γ 1).re + dx := by rw [hdx]; ring
    have hd2 : (γ 0).im = (γ 1).im + dy := by rw [hdy]; ring
    rw [hd1, hd2, hσdef]
    linear_combination hseg + (1 / 2) * e4'
  rw [hT] at key
  have hℓeq : ℓ = arcLen c θ := by rw [heq, hphi]
  have hsum : ℓ + σ * ρ = 2 * π * ρ := by
    rw [hℓeq, hlen, hσdef]; ring
  set μ := σ * ρ with hμ
  have hsq : (ℓ + μ) ^ 2 = (2 * π * ρ) ^ 2 := by rw [hsum]
  rw [hsq] at key
  have hs0 : 0 < ℓ / (ℓ + μ) := div_pos hℓ (by have := mul_pos hσ hρ; linarith)
  have hD : ∫ r in (0:ℝ)..1, ‖(1 / (ℓ / (ℓ + μ))) • γ' r - 2 * π * Complex.I * (γ r - m)‖ ^ 2 ≤ 0 := by
    have hp := Real.pi_pos
    by_contra hpos
    have := mul_pos hs0 (not_le.1 hpos)
    nlinarith [key]
  have hg : Continuous fun r => ‖(1 / (ℓ / (ℓ + μ))) • γ' r - 2 * π * Complex.I * (γ r - m)‖ ^ 2 := by
    have : Continuous γ := continuous_iff_continuousAt.2 fun t => (hγ t).continuousAt
    fun_prop
  have h0 := zero_of_integral_nonneg hg (fun t => by positivity) hD
  have hrel : ∀ t ∈ Icc (0:ℝ) 1, γ' t = ((ℓ / (ℓ + μ) : ℝ) : ℂ) * (2 * π * Complex.I * (γ t - m)) := by
    intro t ht
    have h1 := h0 t ht
    have := sub_eq_zero.1 (norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 h1))
    have e : γ' t = (ℓ / (ℓ + μ)) • ((1 / (ℓ / (ℓ + μ))) • γ' t) := by
      rw [smul_smul, mul_one_div_cancel hs0.ne', one_smul]
    rw [e, this, Complex.real_smul]
  have hcd := const_dist hγ hrel
  refine ⟨m, ‖γ 0 - m‖, ?_, hcd⟩
  rcases (norm_nonneg (γ 0 - m)).eq_or_lt with h | h
  · exfalso
    have hz : ∀ t ∈ Icc (0:ℝ) 1, γ' t = 0 := by
      intro t ht
      rw [hrel t ht]
      have := hcd t ht
      rw [← h] at this
      have e := sub_eq_zero.1 (norm_eq_zero.1 this)
      rw [e]; simp
    have := hsp 0 ⟨le_rfl, zero_le_one⟩
    rw [hz 0 ⟨le_rfl, zero_le_one⟩] at this
    simp at this
    linarith
  · exact h

lemma circle_of_rel {γ γ' : ℝ → ℂ} (hγ : ∀ t, HasDerivAt γ (γ' t) t) {m : ℂ} {k ℓ : ℝ}
    (hsp : ∀ t ∈ Icc (0:ℝ) 1, ‖γ' t‖ = ℓ) (hℓ : 0 < ℓ)
    (hrel : ∀ t ∈ Icc (0:ℝ) 1, γ' t = (k : ℂ) * (2 * π * Complex.I * (γ t - m))) :
    ∃ m : ℂ, ∃ ρ : ℝ, 0 < ρ ∧ ∀ t ∈ Icc (0:ℝ) 1, ‖γ t - m‖ = ρ := by
  have hcd := const_dist hγ hrel
  refine ⟨m, ‖γ 0 - m‖, ?_, hcd⟩
  rcases (norm_nonneg (γ 0 - m)).eq_or_lt with h | h
  · exfalso
    have hz : γ' 0 = 0 := by
      rw [hrel 0 ⟨le_rfl, zero_le_one⟩]
      have e := sub_eq_zero.1 (norm_eq_zero.1 h.symm)
      rw [e]; simp
    have := hsp 0 ⟨le_rfl, zero_le_one⟩
    rw [hz] at this
    simp at this
    linarith
  · exact h

/-- **Equality case of `reflect_half_signed`.** If `2π A = ℓ² > 0` for an arc with both ends on the
real axis, then `γ` lies on a circle. -/
theorem reflect_half_eq_signed {γ γ' : ℝ → ℂ} (hγ : ∀ t, HasDerivAt γ (γ' t) t)
    (hγ' : Continuous γ') {ℓ : ℝ} (hsp : ∀ t ∈ Icc (0:ℝ) 1, ‖γ' t‖ = ℓ) (hℓ : 0 < ℓ)
    (h0 : (γ 0).im = 0) (h1 : (γ 1).im = 0) (heq : 2 * π * signedArea γ γ' = ℓ ^ 2) :
    ∃ m : ℂ, ∃ ρ : ℝ, 0 < ρ ∧ ∀ t ∈ Icc (0:ℝ) 1, ‖γ t - m‖ = ρ := by
  have hC := mirrorRev_hasDerivAt hγ
  have hC' : Continuous (mirrorRev' γ') := by
    unfold mirrorRev'; fun_prop
  obtain ⟨m, key⟩ := concat_defect (C := mirrorRev γ) (C' := mirrorRev' γ') (μ := ℓ) hγ hγ' hC hC'
    (by
      have : (γ 1) = (starRingEnd ℂ) (γ 1) := by
        apply Complex.ext <;> simp [h1]
      simp [mirrorRev]; exact this.symm)
    (by
      have : (γ 0) = (starRingEnd ℂ) (γ 0) := by
        apply Complex.ext <;> simp [h0]
      simp [mirrorRev]; exact this.symm)
    hℓ hℓ hsp
    (fun t ht => by
      simp only [mirrorRev', norm_neg, Complex.norm_conj]
      exact hsp (1 - t) ⟨by linarith [ht.2], by linarith [ht.1]⟩)
  rw [mirrorRev_area] at key
  have hp := Real.pi_pos
  unfold signedArea at key heq
  have hs : ℓ / (ℓ + ℓ) = 1 / 2 := by field_simp; ring
  rw [hs] at key
  have hD : ∫ r in (0:ℝ)..1, ‖(1 / (1 / 2 : ℝ)) • γ' r - 2 * π * Complex.I * (γ r - m)‖ ^ 2 ≤ 0 := by
    norm_num at key ⊢
    nlinarith [key]
  have hg : Continuous fun r => ‖(1 / (1 / 2 : ℝ)) • γ' r - 2 * π * Complex.I * (γ r - m)‖ ^ 2 := by
    have : Continuous γ := continuous_iff_continuousAt.2 fun t => (hγ t).continuousAt
    fun_prop
  have h0' := zero_of_integral_nonneg hg (fun t => by positivity) hD
  have hrel : ∀ t ∈ Icc (0:ℝ) 1, γ' t = ((1 / 2 : ℝ) : ℂ) * (2 * π * Complex.I * (γ t - m)) := by
    intro t ht
    have h1 := h0' t ht
    have := sub_eq_zero.1 (norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 h1))
    have e : γ' t = (1 / 2 : ℝ) • ((1 / (1 / 2 : ℝ)) • γ' t) := by
      rw [smul_smul]; norm_num
    rw [e, this, Complex.real_smul]
  exact circle_of_rel hγ hsp hℓ hrel

/-- **Equality case of `reflect_half`.** If `2π|A| = ℓ² > 0` for an arc with both ends on the real
axis, then `γ` lies on a circle (a semicircle-type arc centred on the axis is a special case). -/
theorem reflect_half_eq {γ γ' : ℝ → ℂ} (hγ : ∀ t, HasDerivAt γ (γ' t) t)
    (hγ' : Continuous γ') {ℓ : ℝ} (hsp : ∀ t ∈ Icc (0:ℝ) 1, ‖γ' t‖ = ℓ) (hℓ : 0 < ℓ)
    (h0 : (γ 0).im = 0) (h1 : (γ 1).im = 0) (heq : 2 * π * |signedArea γ γ'| = ℓ ^ 2) :
    ∃ m : ℂ, ∃ ρ : ℝ, 0 < ρ ∧ ∀ t ∈ Icc (0:ℝ) 1, ‖γ t - m‖ = ρ := by
  rcases abs_cases (signedArea γ γ') with ⟨h, _⟩ | ⟨h, _⟩
  · rw [h] at heq
    exact reflect_half_eq_signed hγ hγ' hsp hℓ h0 h1 heq
  · rw [h] at heq
    have hz2 : ∀ t, HasDerivAt (fun s => (starRingEnd ℂ) (γ s)) ((starRingEnd ℂ) (γ' t)) t :=
      fun t => (Complex.conjCLE.hasFDerivAt.comp_hasDerivAt t (hγ t))
    obtain ⟨m, ρ, hρ, hc⟩ := reflect_half_eq_signed (γ := fun s => (starRingEnd ℂ) (γ s))
      (γ' := fun s => (starRingEnd ℂ) (γ' s)) hz2 (Complex.continuous_conj.comp hγ') (ℓ := ℓ)
      (fun t ht => by simpa using hsp t ht) hℓ (by simp [h0]) (by simp [h1])
      (by rw [signedArea_conj]; linarith)
    refine ⟨(starRingEnd ℂ) m, ρ, hρ, fun t ht => ?_⟩
    rw [← hc t ht, ← Complex.norm_conj (γ t - (starRingEnd ℂ) m), map_sub, Complex.conj_conj]

end

end Sq3Proof
