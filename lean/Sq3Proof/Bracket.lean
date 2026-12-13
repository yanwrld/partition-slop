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

theorem Fmin_nonneg {s : ℝ} (hs : 0 ≤ s) : 0 ≤ Fmin s := by
  unfold Fmin
  exact intervalIntegral.integral_nonneg hs (fun t _ => Real.sqrt_nonneg _)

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
end Sq3Proof
