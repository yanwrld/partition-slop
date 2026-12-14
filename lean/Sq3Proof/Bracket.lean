import Sq3Proof.MainCase
import Sq3Proof.Identity
open Real Set

namespace Sq3Proof

theorem phi_ge_chord {c A : ℝ} (hc : 0 < c) (hA : 0 ≤ A) : c ≤ phi c A := by
  rcases hA.eq_or_lt with h | h
  · rw [← h, phi_zero_area hc]
  · rw [phi_eq_arcLen hc h]
    have hm := hinv_mem (show 0 < 4 * A / c ^ 2 by positivity)
    set θ := hinv (4 * A / c ^ 2)
    have hs := sin_pos_of_mem hm.1 hm.2
    unfold arcLen
    rw [le_div_iff₀ hs]
    have := Real.sin_lt hm.1
    nlinarith

theorem Fmin_le_self {s : ℝ} (h0 : 0 ≤ s) (h1 : s ≤ 1) : Fmin s ≤ s := by
  unfold Fmin
  have : ∫ t in (0:ℝ)..s, √(1 - t ^ 2) ≤ ∫ t in (0:ℝ)..s, (1:ℝ) := by
    apply intervalIntegral.integral_mono_on h0
    · exact continuous_sqrt_one_sub.intervalIntegrable _ _
    · exact intervalIntegrable_const
    · intro t _
      rw [Real.sqrt_le_left (by norm_num)]
      nlinarith [sq_nonneg t]
  simpa using this

theorem arcLen_strictMonoOn {c : ℝ} (hc : 0 < c) :
    StrictMonoOn (fun θ => arcLen c θ) (Ioo 0 π) := by
  have hd : ∀ θ ∈ Ioo (0:ℝ) π, HasDerivAt (fun t => arcLen c t)
      (c * (sin θ - θ * cos θ) / sin θ ^ 2) θ := fun θ hθ =>
    hasDerivAt_arcLen_theta c (sin_pos_of_mem hθ.1 hθ.2).ne'
  apply strictMonoOn_of_deriv_pos (convex_Ioo _ _)
  · intro θ hθ; exact (hd θ hθ).continuousAt.continuousWithinAt
  · intro θ hθ
    rw [interior_Ioo] at hθ
    rw [(hd θ hθ).deriv]
    have := sin_sub_mul_cos_pos hθ.1 hθ.2
    have := sin_pos_of_mem hθ.1 hθ.2
    positivity

theorem sideF_ge_Fmin {c θ : ℝ} (hc : 0 < c) (h1 : c < 1) (h0 : 0 < θ)
    (hθ : θ ≤ π - arcsin c) : Fmin c ≤ sideF c θ := by
  have hp : 0 < arcsin c := arcsin_pos.mpr hc
  have hq : arcsin c < π / 2 := arcsin_lt_pi_div_two.mpr h1
  rw [← sideF_arcsin hc h1.le]
  rcases le_total θ (arcsin c) with h | h
  · rcases h.eq_or_lt with e | e
    · rw [e]
    · exact (sideF_strictAntiOn hc h1 ⟨h0, e.le⟩ ⟨hp, le_rfl⟩ e).le
  · have hsin : ∀ x ∈ Icc (arcsin c) (π - arcsin c), c ≤ sin x := by
      intro x hx
      have key : ∀ y, arcsin c ≤ y → y ≤ π / 2 → c ≤ sin y := by
        intro y hy1 hy2
        have := sin_le_sin_of_le_of_le_pi_div_two (by linarith [pi_pos]) hy2 hy1
        rwa [sin_arcsin (by linarith) h1.le] at this
      rcases le_total x (π / 2) with hx2 | hx2
      · exact key x hx.1 hx2
      · rw [← sin_pi_sub]; exact key _ (by linarith [hx.2]) (by linarith)
    have hmem : ∀ x ∈ Icc (arcsin c) (π - arcsin c), 0 < x ∧ x < π := fun x hx =>
      ⟨by linarith [hx.1], by linarith [hx.2]⟩
    have hd : ∀ x ∈ Icc (arcsin c) (π - arcsin c), HasDerivAt (sideF c)
        (c * (sin x - x * cos x) / sin x ^ 2 * (1 - c / sin x)) x := fun x hx =>
      hasDerivAt_sideF (sin_pos_of_mem (hmem x hx).1 (hmem x hx).2).ne'
    have hmono : MonotoneOn (sideF c) (Icc (arcsin c) (π - arcsin c)) := by
      apply monotoneOn_of_deriv_nonneg (convex_Icc _ _)
      · intro x hx; exact (hd x hx).continuousAt.continuousWithinAt
      · intro x hx
        rw [interior_Icc] at hx
        exact (hd x ⟨hx.1.le, hx.2.le⟩).differentiableAt.differentiableWithinAt
      · intro x hx
        rw [interior_Icc] at hx
        have hx' : x ∈ Icc (arcsin c) (π - arcsin c) := ⟨hx.1.le, hx.2.le⟩
        rw [(hd x hx').deriv]
        have hm := hmem x hx'
        have hp1 := sin_sub_mul_cos_pos hm.1 hm.2
        have hsp := sin_pos_of_mem hm.1 hm.2
        have : 0 ≤ 1 - c / sin x := by
          rw [sub_nonneg, div_le_one hsp]; exact hsin x hx'
        have : 0 < c * (sin x - x * cos x) / sin x ^ 2 := by positivity
        positivity
    exact hmono ⟨le_rfl, by linarith⟩ ⟨h, hθ⟩ h

theorem bracket {c p a : ℝ} (hc : 0 < c) (hp : 0 < p) (hpc : p * c < 1) :
    Fmin (p * c) / p ≤ phi c (1 / 2 * |a|) - p * a ∨
      (π - arcsin (p * c)) / p ≤ phi c (1 / 2 * |a|) := by
  rcases le_or_gt a 0 with ha | ha
  · left
    have hge := phi_ge_chord hc (show 0 ≤ 1 / 2 * |a| by positivity)
    have hF := Fmin_le_self (show 0 ≤ p * c by positivity) hpc.le
    rw [div_le_iff₀ hp]
    nlinarith [mul_nonneg hp.le (neg_nonneg.2 ha), mul_le_mul_of_nonneg_left hge hp.le]
  · have ha' : |a| = a := abs_of_pos ha
    rw [ha']
    set c' := p * c with hc'
    have hc'0 : 0 < c' := by positivity
    have hA : 0 < p ^ 2 * (1 / 2 * a) := by positivity
    have hsc := phi_scale hp hc (show 0 < 1 / 2 * a by positivity)
    rw [← hc'] at hsc
    have hu : 0 < 4 * (p ^ 2 * (1 / 2 * a)) / c' ^ 2 := by positivity
    have hm := hinv_mem hu
    set θ := hinv (4 * (p ^ 2 * (1 / 2 * a)) / c' ^ 2) with hθdef
    have hphi : phi c' (p ^ 2 * (1 / 2 * a)) = arcLen c' θ := phi_eq_arcLen hc'0 hA
    have harea : arcArea c' θ = p ^ 2 * (1 / 2 * a) := by
      unfold arcArea
      rw [hθdef, hfun_hinv hu]
      field_simp
    have hside : sideF c' θ = p * (phi c (1 / 2 * a) - p * a) := by
      unfold sideF
      rw [harea, ← hphi, hsc]; ring
    have hcpos : 0 < phi c (1 / 2 * a) := lt_of_lt_of_le hc (phi_ge_chord hc (by positivity))
    by_cases hθ : θ ≤ π - arcsin c'
    · left
      have := sideF_ge_Fmin hc'0 hpc hm.1 hθ
      rw [div_le_iff₀ hp]
      nlinarith
    · right
      rw [not_le] at hθ
      have hq : arcsin c' < π / 2 := arcsin_lt_pi_div_two.mpr hpc
      have hp0 : 0 < arcsin c' := arcsin_pos.mpr hc'0
      have hlt := arcLen_strictMonoOn hc'0 (a := π - arcsin c') (b := θ)
        ⟨by linarith, by linarith⟩ hm hθ
      have heq : arcLen c' (π - arcsin c') = π - arcsin c' := by
        unfold arcLen
        rw [sin_pi_sub, sin_arcsin (by linarith) hpc.le]
        field_simp
      simp only at hlt
      rw [heq, ← hphi, hsc] at hlt
      rw [div_le_iff₀ hp]
      linarith

/-! ### Strictness and equality cases of the bracket -/

section
open Real Set

theorem Fmin_lt_self {s : ℝ} (h0 : 0 < s) (h1 : s ≤ 1) : Fmin s < s := by
  unfold Fmin
  have : ∫ t in (0:ℝ)..s, √(1 - t ^ 2) < ∫ t in (0:ℝ)..s, (1:ℝ) := by
    apply intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt h0
    · exact continuous_sqrt_one_sub.continuousOn
    · exact continuousOn_const
    · intro t ht
      rw [Real.sqrt_le_left (by norm_num)]
      nlinarith [sq_nonneg t]
    · refine ⟨s, ⟨h0.le, le_rfl⟩, ?_⟩
      have : √(1 - s ^ 2) < 1 := by
        rw [Real.sqrt_lt' (by norm_num)]
        nlinarith
      exact this
  simpa using this

theorem sideF_strictMonoOn_full {c : ℝ} (hc : 0 < c) (h1 : c < 1) :
    StrictMonoOn (sideF c) (Icc (arcsin c) (π - arcsin c)) := by
  have hp : 0 < arcsin c := arcsin_pos.mpr hc
  have hq : arcsin c < π / 2 := arcsin_lt_pi_div_two.mpr h1
  have hmem : ∀ x ∈ Icc (arcsin c) (π - arcsin c), 0 < x ∧ x < π := fun x hx =>
    ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hd : ∀ x ∈ Icc (arcsin c) (π - arcsin c), HasDerivAt (sideF c)
      (c * (sin x - x * cos x) / sin x ^ 2 * (1 - c / sin x)) x := fun x hx =>
    hasDerivAt_sideF (sin_pos_of_mem (hmem x hx).1 (hmem x hx).2).ne'
  apply strictMonoOn_of_deriv_pos (convex_Icc _ _)
  · intro x hx; exact (hd x hx).continuousAt.continuousWithinAt
  · intro x hx
    rw [interior_Icc] at hx
    have hx' : x ∈ Icc (arcsin c) (π - arcsin c) := ⟨hx.1.le, hx.2.le⟩
    rw [(hd x hx').deriv]
    have hm := hmem x hx'
    have hp1 := sin_sub_mul_cos_pos hm.1 hm.2
    have hsp := sin_pos_of_mem hm.1 hm.2
    have hlt : c < sin x := by
      rcases le_total x (π / 2) with hx2 | hx2
      · have := sin_lt_sin_of_lt_of_le_pi_div_two (by linarith) hx2 hx.1
        rwa [sin_arcsin (by linarith) h1.le] at this
      · rw [← sin_pi_sub]
        have := sin_lt_sin_of_lt_of_le_pi_div_two (by linarith) (by linarith : π - x ≤ π / 2)
          (by linarith [hx.2] : arcsin c < π - x)
        rwa [sin_arcsin (by linarith) h1.le] at this
    have : 0 < 1 - c / sin x := by
      rw [sub_pos, div_lt_one hsp]; exact hlt
    have : 0 < c * (sin x - x * cos x) / sin x ^ 2 := by positivity
    positivity

theorem sideF_eq_Fmin_iff {c θ : ℝ} (hc : 0 < c) (h1 : c < 1) (h0 : 0 < θ)
    (hθ : θ ≤ π - arcsin c) : sideF c θ = Fmin c ↔ θ = arcsin c := by
  have hp : 0 < arcsin c := arcsin_pos.mpr hc
  have hq : arcsin c < π / 2 := arcsin_lt_pi_div_two.mpr h1
  constructor
  · intro h
    by_contra hne
    rw [← sideF_arcsin hc h1.le] at h
    rcases lt_or_gt_of_ne hne with hl | hl
    · have := sideF_strictAntiOn hc h1 ⟨h0, hl.le⟩ ⟨hp, le_rfl⟩ hl
      linarith
    · have := sideF_strictMonoOn_full hc h1 ⟨le_rfl, by linarith⟩ ⟨hl.le, hθ⟩ hl
      linarith
  · intro h; rw [h]; exact sideF_arcsin hc h1.le

theorem stem_eq {c a : ℝ} (hc : 0 < c) : phi c (1 / 2 * |a|) = c ↔ a = 0 := by
  constructor
  · intro h
    by_contra ha
    have hA : 0 < 1 / 2 * |a| := by have := abs_pos.2 ha; positivity
    rw [phi_eq_arcLen hc hA] at h
    have hm := hinv_mem (show 0 < 4 * (1 / 2 * |a|) / c ^ 2 by positivity)
    set θ := hinv (4 * (1 / 2 * |a|) / c ^ 2)
    have hs := sin_pos_of_mem hm.1 hm.2
    unfold arcLen at h
    rw [div_eq_iff hs.ne'] at h
    have := Real.sin_lt hm.1
    nlinarith
  · intro h; rw [h]; simp [phi_zero_area hc]

theorem bracket_eq {c p a : ℝ} (hc : 0 < c) (hp : 0 < p) (hpc : p * c < 1)
    (h : phi c (1 / 2 * |a|) - p * a = Fmin (p * c) / p)
    (hlt : phi c (1 / 2 * |a|) < (π - arcsin (p * c)) / p) :
    0 < a ∧ phi c (1 / 2 * |a|) = arcsin (p * c) / p ∧
      1 / 2 * a = arcArea c (arcsin (p * c)) := by
  rcases le_or_gt a 0 with ha | ha
  · exfalso
    have hge := phi_ge_chord hc (show 0 ≤ 1 / 2 * |a| by positivity)
    have hF := Fmin_lt_self (show 0 < p * c by positivity) hpc.le
    rw [eq_div_iff hp.ne'] at h
    nlinarith [mul_nonneg hp.le (neg_nonneg.2 ha), mul_le_mul_of_nonneg_left hge hp.le]
  · have ha' : |a| = a := abs_of_pos ha
    rw [ha'] at h hlt ⊢
    set c' := p * c with hc'
    have hc'0 : 0 < c' := by positivity
    have hA : 0 < p ^ 2 * (1 / 2 * a) := by positivity
    have hsc := phi_scale hp hc (show 0 < 1 / 2 * a by positivity)
    rw [← hc'] at hsc
    have hu : 0 < 4 * (p ^ 2 * (1 / 2 * a)) / c' ^ 2 := by positivity
    have hm := hinv_mem hu
    set θ := hinv (4 * (p ^ 2 * (1 / 2 * a)) / c' ^ 2) with hθdef
    have hphi : phi c' (p ^ 2 * (1 / 2 * a)) = arcLen c' θ := phi_eq_arcLen hc'0 hA
    have harea : arcArea c' θ = p ^ 2 * (1 / 2 * a) := by
      unfold arcArea
      rw [hθdef, hfun_hinv hu]
      field_simp
    have hside : sideF c' θ = p * (phi c (1 / 2 * a) - p * a) := by
      unfold sideF
      rw [harea, ← hphi, hsc]; ring
    have hq : arcsin c' < π / 2 := arcsin_lt_pi_div_two.mpr hpc
    have hp0 : 0 < arcsin c' := arcsin_pos.mpr hc'0
    have hθ : θ ≤ π - arcsin c' := by
      by_contra hn
      rw [not_le] at hn
      have hlt2 := arcLen_strictMonoOn hc'0 (a := π - arcsin c') (b := θ)
        ⟨by linarith, by linarith⟩ hm hn
      have heq : arcLen c' (π - arcsin c') = π - arcsin c' := by
        unfold arcLen
        rw [sin_pi_sub, sin_arcsin (by linarith) hpc.le]
        field_simp
      simp only at hlt2
      rw [heq, ← hphi, hsc] at hlt2
      rw [lt_div_iff₀ hp] at hlt
      linarith
    have hFe : sideF c' θ = Fmin c' := by
      rw [hside, h]; field_simp
    have hθe : θ = arcsin c' := (sideF_eq_Fmin_iff hc'0 hpc hm.1 hθ).1 hFe
    have hL : arcLen c' θ = arcsin c' := by rw [hθe]; exact arcLen_arcsin hc'0 hpc.le
    refine ⟨ha, ?_, ?_⟩
    · have : p * phi c (1 / 2 * a) = arcsin c' := by rw [← hsc, hphi, hL]
      rw [eq_div_iff hp.ne']
      linarith
    · have h2 : arcArea c' (arcsin c') = p ^ 2 * (1 / 2 * a) := by rw [← hθe]; exact harea
      have h3 : arcArea c' (arcsin c') = p ^ 2 * arcArea c (arcsin c') := by
        rw [hc']; exact arcArea_smul p c _
      have : p ^ 2 * (1 / 2 * a - arcArea c (arcsin c')) = 0 := by linarith
      rcases mul_eq_zero.1 this with h4 | h4
      · exact absurd h4 (by positivity)
      · linarith

/-- Application at `x = 1/2`: both pressures `1`, chord `1/2`, `arcsin (1/2) = π/6`. -/
theorem side_wall_eq {a : ℝ}
    (h : phi (1 / 2) (1 / 2 * |a|) - a = Fmin (1 / 2))
    (hlt : phi (1 / 2) (1 / 2 * |a|) < 5 * π / 6) :
    a = 2 * arcArea (1 / 2) (π / 6) ∧ a = π / 12 - √3 / 8 := by
  have hs : arcsin ((1:ℝ) * (1 / 2)) = π / 6 := by
    rw [one_mul, ← sin_pi_div_six]
    exact arcsin_sin (by linarith [pi_pos]) (by linarith [pi_pos])
  have h' : phi (1 / 2) (1 / 2 * |a|) - 1 * a = Fmin (1 * (1 / 2)) / 1 := by
    simpa using h
  have hlt' : phi (1 / 2) (1 / 2 * |a|) < (π - arcsin (1 * (1 / 2))) / 1 := by
    rw [hs]; linarith
  have := bracket_eq (c := 1 / 2) (p := 1) (a := a) (by norm_num) one_pos (by norm_num) h' hlt'
  rw [hs] at this
  have e : a = 2 * arcArea (1 / 2) (π / 6) := by linarith [this.2.2]
  refine ⟨e, ?_⟩
  rw [e, arcArea_half]; ring

end

end Sq3Proof
