/-
  The capillary profile through its parametrization (paper, Proposition `cap`):
    τ(a) = 4 sin²a (h a + h (β - a)),   V(a) = 2 sin a · g(β - a) + 2 λ a,   Φ(τ a) = V a,
  with β = arccos(-λ).  We prove that τ and V are strictly increasing on (0, β) and the
  bracketing principle: if τ(a₁) < t < τ(a₂) with 0 < a₁ < a₂ < β, then V(a₁) ≤ Φ(t) ≤ V(a₂).
-/
import DiskProof.Trig
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

open Real Set

namespace DiskProof

noncomputable def tauf (β a : ℝ) : ℝ := 4 * sin a ^ 2 * (hf a + hf (β - a))
noncomputable def Vf (β lam a : ℝ) : ℝ := 2 * sin a * gf (β - a) + 2 * lam * a

/-- `Φ = Φ_λ` is the capillary profile: `Φ(0) = 0`, `Φ(π) = 2πλ`, `Φ(τ a) = V a` on `(0, π)`
(the content of Proposition `cap`; here only used as a specification). -/
structure CapSpec (β lam : ℝ) (Φ : ℝ → ℝ) : Prop where
  zero : Φ 0 = 0
  pi : Φ π = 2 * π * lam
  prof : ∀ a, 0 < a → a < π → Φ (tauf β a) = Vf β lam a

theorem sin_pos' {x : ℝ} (h0 : 0 < x) (h1 : x < π) : 0 < sin x := sin_pos_of_pos_of_lt_pi h0 h1

theorem x_sub_sincos_pos {b : ℝ} (hb : 0 < b) : 0 < b - sin b * cos b := by
  have h := Real.sin_lt (by linarith : 0 < 2 * b)
  rw [sin_two_mul] at h
  linarith

theorem sin_diff_ne {β a : ℝ} (ha : 0 < a) (haπ : a < π) (hβ0 : 0 < β) (hβ : β < π) (hne : a ≠ β) :
    sin (β - a) ≠ 0 := by
  rcases lt_or_gt_of_ne hne with h | h
  · exact (sin_pos' (by linarith) (by linarith)).ne'
  · have := sin_pos' (x := a - β) (by linarith) (by linarith)
    rw [show a - β = -(β - a) by ring, sin_neg] at this
    linarith

theorem ratio_pos {b : ℝ} (hb : b ≠ 0) (h1 : -π < b) (h2 : b < π) :
    0 < (b - sin b * cos b) / sin b ^ 3 := by
  rcases lt_or_gt_of_ne hb with h | h
  · have hs := sin_pos' (x := -b) (by linarith) (by linarith)
    have hn := x_sub_sincos_pos (b := -b) (by linarith)
    rw [sin_neg, cos_neg] at hn
    rw [sin_neg] at hs
    apply div_pos_of_neg_of_neg
    · linarith
    · have : sin b < 0 := by linarith
      nlinarith [sq_nonneg (sin b), mul_pos (neg_pos.2 this) (neg_pos.2 this)]
  · exact div_pos (x_sub_sincos_pos h) (pow_pos (sin_pos' h h2) 3)

theorem ratio2_sign {b : ℝ} (hb : b ≠ 0) (h1 : -π < b) (h2 : b < π) :
    (0 < b → 0 < (b - sin b * cos b) / sin b ^ 2) ∧ (b < 0 → (b - sin b * cos b) / sin b ^ 2 < 0) := by
  constructor
  · intro h; exact div_pos (x_sub_sincos_pos h) (pow_pos (sin_pos' h h2) 2)
  · intro h
    have hn := x_sub_sincos_pos (b := -b) (by linarith)
    rw [sin_neg, cos_neg] at hn
    have hs : sin b ≠ 0 := by
      have := sin_pos' (x := -b) (by linarith) (by linarith)
      rw [sin_neg] at this; linarith
    exact div_neg_of_neg_of_pos (by linarith) (by positivity)

theorem hasDerivAt_tauf {β a : ℝ} (ha : 0 < a) (haπ : a < π) (hβ0 : 0 < β) (hβ : β < π) (hne : a ≠ β) :
    HasDerivAt (tauf β) (2 * sin a * sin β * ((β - a) - sin (β - a) * cos (β - a)) / sin (β - a) ^ 3) a := by
  have hsa : sin a ≠ 0 := (sin_pos' ha haπ).ne'
  have hsb : sin (β - a) ≠ 0 := sin_diff_ne ha haπ hβ0 hβ hne
  have h1 : HasDerivAt (fun x => 4 * sin x ^ 2) (4 * ((2 : ℕ) * sin a ^ 1 * cos a)) a :=
    ((hasDerivAt_sin a).pow 2).const_mul 4
  have h2 : HasDerivAt (fun x => hf (β - x)) (hd (β - a) * (-1)) a := by
    have := (hasDerivAt_hf hsb)
    have h3 : HasDerivAt (fun x : ℝ => β - x) (-1) a := by simpa using (hasDerivAt_id a).const_sub β
    exact HasDerivAt.comp a this h3
  have h4 : HasDerivAt (fun x => hf x + hf (β - x)) (hd a + hd (β - a) * (-1)) a :=
    (hasDerivAt_hf hsa).add h2
  have h5 := h1.mul h4
  have key := dt_line (a := a) (b := β - a) hsa hsb
  have e : a + (β - a) = β := by ring
  rw [e] at key
  unfold tauf
  convert h5 using 1
  rw [← key]; unfold ta tb; push_cast; ring

theorem tauf_deriv_pos {β a : ℝ} (ha : 0 < a) (haπ : a < π) (hβ0 : 0 < β) (hβ : β < π) (hne : a ≠ β) :
    0 < 2 * sin a * sin β * ((β - a) - sin (β - a) * cos (β - a)) / sin (β - a) ^ 3 := by
  have hr := ratio_pos (b := β - a) (sub_ne_zero.2 hne.symm) (by linarith) (by linarith)
  have hsa := sin_pos' ha haπ
  have hsbeta := sin_pos' hβ0 hβ
  have e : 2 * sin a * sin β * ((β - a) - sin (β - a) * cos (β - a)) / sin (β - a) ^ 3
      = (2 * sin a * sin β) * (((β - a) - sin (β - a) * cos (β - a)) / sin (β - a) ^ 3) := by ring
  rw [e]; positivity

theorem tauf_strictMonoOn {β : ℝ} (hβ : β < π) : StrictMonoOn (tauf β) (Ioo 0 β) := by
  have hβ0' : ∀ a ∈ Ioo 0 β, 0 < β := fun a ha => by linarith [ha.1, ha.2]
  apply strictMonoOn_of_deriv_pos (convex_Ioo 0 β)
  · intro a ha
    exact (hasDerivAt_tauf ha.1 (by linarith [ha.2]) (hβ0' a ha) hβ ha.2.ne).continuousAt.continuousWithinAt
  · intro a ha
    rw [interior_Ioo] at ha
    rw [(hasDerivAt_tauf ha.1 (by linarith [ha.2]) (hβ0' a ha) hβ ha.2.ne).deriv]
    exact tauf_deriv_pos ha.1 (by linarith [ha.2]) (hβ0' a ha) hβ ha.2.ne

theorem hasDerivAt_Vf {β lam a : ℝ} (hlam : lam = -cos β) (ha : 0 < a) (haπ : a < π) (hβ0 : 0 < β) (hβ : β < π) (hne : a ≠ β) :
    HasDerivAt (Vf β lam) (2 * sin β * ((β - a) - sin (β - a) * cos (β - a)) / sin (β - a) ^ 2) a := by
  have hsa : sin a ≠ 0 := (sin_pos' ha haπ).ne'
  have hsb : sin (β - a) ≠ 0 := sin_diff_ne ha haπ hβ0 hβ hne
  have h3 : HasDerivAt (fun x : ℝ => β - x) (-1) a := by simpa using (hasDerivAt_id a).const_sub β
  have h2 : HasDerivAt (fun x => gf (β - x)) (gd (β - a) * (-1)) a :=
    HasDerivAt.comp a (hasDerivAt_gf hsb) h3
  have h5 : HasDerivAt (fun x => 2 * sin x * gf (β - x) + 2 * lam * x)
      (2 * cos a * gf (β - a) + 2 * sin a * (gd (β - a) * (-1)) + 2 * lam * 1) a := by
    have := (((hasDerivAt_sin a).const_mul 2).mul h2).add (((hasDerivAt_id a).const_mul (2 * lam)))
    convert this using 1
    funext x; simp [Pi.add_apply, Pi.mul_apply]
  unfold Vf
  convert h5 using 1
  set b := β - a with hb
  have hβb : β = a + b := by rw [hb]; ring
  rw [hlam, hβb]
  unfold gf gd
  rw [sin_add, cos_add]
  field_simp
  linear_combination (-(sin a * sin b)) * sin_sq_add_cos_sq b

theorem Vf_strictMonoOn {β lam : ℝ} (hlam : lam = -cos β) (hβ : β < π) :
    StrictMonoOn (Vf β lam) (Ioo 0 β) := by
  have hβ0' : ∀ a ∈ Ioo 0 β, 0 < β := fun a ha => by linarith [ha.1, ha.2]
  apply strictMonoOn_of_deriv_pos (convex_Ioo 0 β)
  · intro a ha
    exact (hasDerivAt_Vf hlam ha.1 (by linarith [ha.2]) (hβ0' a ha) hβ ha.2.ne).continuousAt.continuousWithinAt
  · intro a ha
    rw [interior_Ioo] at ha
    rw [(hasDerivAt_Vf hlam ha.1 (by linarith [ha.2]) (hβ0' a ha) hβ ha.2.ne).deriv]
    have hb0 : 0 < β - a := by linarith [ha.2]
    have hsbeta := sin_pos' (hβ0' a ha) hβ
    have := (ratio2_sign (b := β - a) hb0.ne' (by linarith [ha.1]) (by linarith [ha.1])).1 hb0
    have e : 2 * sin β * ((β - a) - sin (β - a) * cos (β - a)) / sin (β - a) ^ 2
      = (2 * sin β) * (((β - a) - sin (β - a) * cos (β - a)) / sin (β - a) ^ 2) := by ring
    rw [e]; positivity

theorem hf_bound {x : ℝ} (h0 : 0 < x) (h1 : x ≤ 1) : 0 ≤ hf x ∧ hf x ≤ x := by
  have hs : 5 * x / 6 ≤ sin x := by
    have := sin_gt_sub_cube h0
    nlinarith [sq_nonneg x, mul_pos h0 h0]
  have hspos : 0 < sin x := by linarith
  have h2 := Real.sin_lt (by linarith : 0 < 2 * x)
  have h3 := sin_gt_sub_cube (by linarith : 0 < 2 * x)
  rw [sin_two_mul] at h2 h3
  have hden : 0 < 4 * sin x ^ 2 := by positivity
  unfold hf
  constructor
  · apply div_nonneg _ hden.le; nlinarith
  · rw [div_le_iff₀ hden]
    nlinarith [mul_pos h0 h0, mul_pos (mul_pos h0 h0) h0, sq_nonneg (sin x - 5 * x / 6), mul_self_nonneg x]

theorem continuousAt_hf_zero : ContinuousAt hf 0 := by
  have h0 : hf 0 = 0 := by simp [hf]
  rw [ContinuousAt, h0]
  apply squeeze_zero_norm' (a := fun x => |x|)
  · filter_upwards [Metric.ball_mem_nhds (0 : ℝ) one_pos] with x hx
    rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hx
    rw [Real.norm_eq_abs]
    rcases lt_trichotomy x 0 with h | h | h
    · have := hf_bound (x := -x) (by linarith) (by linarith [(abs_lt.1 hx).1])
      rw [h_neg] at this
      rw [abs_of_nonpos (by linarith [this.1] : hf x ≤ 0), abs_of_neg h]
      linarith [this.2]
    · simp [h, h0]
    · have := hf_bound h (by linarith [(abs_lt.1 hx).2])
      rw [abs_of_nonneg this.1, abs_of_pos h]; exact this.2
  · simpa using (continuous_abs.tendsto (0 : ℝ))

theorem continuousAt_hf {x : ℝ} (hx1 : -π < x) (hx2 : x < π) : ContinuousAt hf x := by
  rcases eq_or_ne x 0 with h | h
  · rw [h]; exact continuousAt_hf_zero
  · have : sin x ≠ 0 := by
      rcases lt_or_gt_of_ne h with h' | h'
      · have := sin_pos' (x := -x) (by linarith) (by linarith)
        rw [sin_neg] at this; linarith
      · exact (sin_pos' h' hx2).ne'
    exact (hasDerivAt_hf this).continuousAt

/-- `τ` is continuous on `[a₁, a₂] ⊂ (0, π)`. -/
theorem continuousOn_tauf {β a₁ a₂ : ℝ} (h1 : 0 < a₁) (h2 : a₂ < π) (hβ0 : 0 < β) (hβ : β < π) :
    ContinuousOn (tauf β) (Icc a₁ a₂) := by
  intro a ha
  have ha0 : 0 < a := lt_of_lt_of_le h1 ha.1
  have haπ : a < π := lt_of_le_of_lt ha.2 h2
  unfold tauf
  apply ContinuousAt.continuousWithinAt
  have e1 : ContinuousAt (fun x => 4 * sin x ^ 2) a := by fun_prop
  have e2 : ContinuousAt hf a := continuousAt_hf (by linarith) haπ
  have e3 : ContinuousAt (fun x => hf (β - x)) a :=
    ContinuousAt.comp (g := hf) (f := fun x => β - x) (continuousAt_hf (by linarith) (by linarith)) (by fun_prop)
  exact e1.mul (e2.add e3)

/-- Bracketing: `τ(a₁) < t < τ(a₂)` with `0 < a₁ < a₂ < β` gives `V(a₁) ≤ Φ(t) ≤ V(a₂)`. -/
theorem phi_bracket {β lam : ℝ} {Φ : ℝ → ℝ} (hΦ : CapSpec β lam Φ) (hlam : lam = -cos β)
    (hβ : β < π) {a₁ a₂ t : ℝ} (h1 : 0 < a₁) (h12 : a₁ < a₂) (h2 : a₂ < β)
    (t1 : tauf β a₁ < t) (t2 : t < tauf β a₂) : Vf β lam a₁ ≤ Φ t ∧ Φ t ≤ Vf β lam a₂ := by
  have hβ0 : 0 < β := by linarith
  have hc := continuousOn_tauf (a₁ := a₁) (a₂ := a₂) h1 (by linarith) hβ0 hβ
  obtain ⟨a, ha, hat⟩ := intermediate_value_Icc h12.le hc ⟨t1.le, t2.le⟩
  have ha1 : a₁ < a := by
    rcases eq_or_lt_of_le ha.1 with h | h
    · rw [← h] at hat; linarith
    · exact h
  have ha2 : a < a₂ := by
    rcases eq_or_lt_of_le ha.2 with h | h
    · rw [h] at hat; linarith
    · exact h
  have hmem : ∀ x, a₁ ≤ x → x ≤ a₂ → x ∈ Ioo 0 β := fun x hx1 hx2 => ⟨by linarith, by linarith⟩
  have hV := Vf_strictMonoOn hlam hβ
  rw [← hat, hΦ.prof a (by linarith) (by linarith)]
  exact ⟨(hV (hmem a₁ le_rfl h12.le) (hmem a ha1.le ha2.le) ha1).le,
    (hV (hmem a ha1.le ha2.le) (hmem a₂ h12.le le_rfl) ha2).le⟩

theorem gf_nonneg {b : ℝ} (h1 : -π < b) (h2 : b < π) : 0 ≤ gf b := by
  unfold gf
  rcases lt_trichotomy b 0 with h | h | h
  · have : sin (-b) > 0 := sin_pos' (by linarith) (by linarith)
    rw [sin_neg] at this
    exact (div_pos_of_neg_of_neg h (by linarith)).le
  · simp [h]
  · exact (div_pos h (sin_pos' h h2)).le

/-- Lower bound for `Φ` beyond `a₁`: if `τ(a₁) < t < τ(a₃)` with `0 < a₁ < a₃ < π`, then
`Φ(t) ≥ 2λ a₁` (the first term of `V` is nonnegative and `a ≥ a₁` as `τ` is increasing on `(0, β)`). -/
theorem phi_ge_of_gt {β lam : ℝ} {Φ : ℝ → ℝ} (hΦ : CapSpec β lam Φ)
    (hl0 : 0 ≤ lam) (hβ : β < π) {a₁ a₃ t : ℝ} (h1 : 0 < a₁) (h13 : a₁ < a₃) (h1β : a₁ < β)
    (h3 : a₃ < π) (t1 : tauf β a₁ < t) (t3 : t < tauf β a₃) : 2 * lam * a₁ ≤ Φ t := by
  have hβ0 : 0 < β := by linarith
  have hc := continuousOn_tauf (a₁ := a₁) (a₂ := a₃) h1 h3 hβ0 hβ
  obtain ⟨a, ha, hat⟩ := intermediate_value_Icc h13.le hc ⟨t1.le, t3.le⟩
  have ha1 : a₁ < a := by
    rcases eq_or_lt_of_le ha.1 with h | h
    · rw [← h] at hat; linarith
    · exact h
  have ha3 : a < π := lt_of_le_of_lt ha.2 h3
  rw [← hat, hΦ.prof a (by linarith) ha3]
  unfold Vf
  have hg := gf_nonneg (b := β - a) (by linarith) (by linarith)
  have hs := sin_pos' (x := a) (by linarith) ha3
  have : 0 ≤ 2 * sin a * gf (β - a) := by positivity
  nlinarith

theorem tauf_strictMonoOn_right {β : ℝ} (hβ0 : 0 < β) (hβ : β < π) :
    StrictMonoOn (tauf β) (Ioo β π) := by
  apply strictMonoOn_of_deriv_pos (convex_Ioo β π)
  · intro a ha
    exact (hasDerivAt_tauf (by linarith [ha.1]) ha.2 hβ0 hβ ha.1.ne').continuousAt.continuousWithinAt
  · intro a ha
    rw [interior_Ioo] at ha
    rw [(hasDerivAt_tauf (by linarith [ha.1]) ha.2 hβ0 hβ ha.1.ne').deriv]
    exact tauf_deriv_pos (by linarith [ha.1]) ha.2 hβ0 hβ ha.1.ne'

theorem Vf_strictAntiOn_right {β lam : ℝ} (hlam : lam = -cos β) (hβ0 : 0 < β) (hβ : β < π) :
    StrictAntiOn (Vf β lam) (Ioo β π) := by
  apply strictAntiOn_of_deriv_neg (convex_Ioo β π)
  · intro a ha
    exact (hasDerivAt_Vf hlam (by linarith [ha.1]) ha.2 hβ0 hβ ha.1.ne').continuousAt.continuousWithinAt
  · intro a ha
    rw [interior_Ioo] at ha
    rw [(hasDerivAt_Vf hlam (by linarith [ha.1]) ha.2 hβ0 hβ ha.1.ne').deriv]
    have hb0 : β - a < 0 := by linarith [ha.1]
    have hsbeta := sin_pos' hβ0 hβ
    have := (ratio2_sign (b := β - a) hb0.ne (by linarith [ha.2]) (by linarith [ha.1])).2 hb0
    have e : 2 * sin β * ((β - a) - sin (β - a) * cos (β - a)) / sin (β - a) ^ 2
      = (2 * sin β) * (((β - a) - sin (β - a) * cos (β - a)) / sin (β - a) ^ 2) := by ring
    rw [e]
    exact mul_neg_of_pos_of_neg (by positivity) this

/-- Bracketing on the decreasing branch: `β < a₁ < a₂ < π`, `τ(a₁) < t < τ(a₂)` give
`V(a₂) ≤ Φ(t) ≤ V(a₁)`. -/
theorem phi_bracket_right {β lam : ℝ} {Φ : ℝ → ℝ} (hΦ : CapSpec β lam Φ) (hlam : lam = -cos β)
    (hβ0 : 0 < β) (hβ : β < π) {a₁ a₂ t : ℝ} (h1 : β < a₁) (h12 : a₁ < a₂) (h2 : a₂ < π)
    (t1 : tauf β a₁ < t) (t2 : t < tauf β a₂) : Vf β lam a₂ ≤ Φ t ∧ Φ t ≤ Vf β lam a₁ := by
  have hc := continuousOn_tauf (a₁ := a₁) (a₂ := a₂) (by linarith) h2 hβ0 hβ
  obtain ⟨a, ha, hat⟩ := intermediate_value_Icc h12.le hc ⟨t1.le, t2.le⟩
  have ha1 : a₁ < a := by
    rcases eq_or_lt_of_le ha.1 with h | h
    · rw [← h] at hat; linarith
    · exact h
  have ha2 : a < a₂ := by
    rcases eq_or_lt_of_le ha.2 with h | h
    · rw [h] at hat; linarith
    · exact h
  have hmem : ∀ x, a₁ ≤ x → x ≤ a₂ → x ∈ Ioo β π := fun x hx1 hx2 => ⟨by linarith, by linarith⟩
  have hV := Vf_strictAntiOn_right hlam hβ0 hβ
  rw [← hat, hΦ.prof a (by linarith) (by linarith)]
  exact ⟨(hV (hmem a ha1.le ha2.le) (hmem a₂ h12.le le_rfl) ha2).le,
    (hV (hmem a₁ le_rfl h12.le) (hmem a ha1.le ha2.le) ha1).le⟩

end DiskProof
