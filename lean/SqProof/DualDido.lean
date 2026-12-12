/-
  Lemma 4.3 (the dual form of Dido's inequality), proved from Mathlib's calculus.
  Only the calculus statement is formalized here; Dido's inequality itself (Lemma 4.2, which rests on
  the isoperimetric inequality for curves) is not.
-/
import SqProof.Constants

open Real Set

namespace SqProof

/-- `sin θ - θ cos θ > 0` on `(0, π)`. -/
lemma sin_sub_mul_cos_pos {θ : ℝ} (h0 : 0 < θ) (h1 : θ < π) : 0 < sin θ - θ * cos θ := by
  have hs : 0 < sin θ := sin_pos_of_pos_of_lt_pi h0 h1
  rcases lt_or_ge θ (π / 2) with h | h
  · have hc : 0 < cos θ := cos_pos_of_mem_Ioo ⟨by linarith, h⟩
    have ht := lt_tan h0 h
    rw [tan_eq_sin_div_cos, lt_div_iff₀ hc] at ht
    linarith
  · have hc : cos θ ≤ 0 := cos_nonpos_of_pi_div_two_le_of_le h (by linarith)
    nlinarith

/-- The cap-area function `h(θ) = (2θ - sin 2θ)/(8 sin² θ) = (θ - sin θ cos θ)/(4 sin² θ)`:
  a circular arc on a chord of length `c` with half-angle `θ` cuts off area `c² h(θ)`. -/
noncomputable def hD (θ : ℝ) : ℝ := (θ - sin θ * cos θ) / (4 * sin θ ^ 2)

/-- The dual-Dido function divided by `r`, with `x = c/(2r)`. -/
noncomputable def fD (x θ : ℝ) : ℝ :=
  2 * x * θ / sin θ - x ^ 2 * θ / sin θ ^ 2 + x ^ 2 * cos θ / sin θ

lemma hD_deriv (θ : ℝ) (hs : sin θ ≠ 0) :
    HasDerivAt hD ((sin θ - θ * cos θ) / (2 * sin θ ^ 3)) θ := by
  have h := ((hasDerivAt_id θ).sub ((hasDerivAt_sin θ).mul (hasDerivAt_cos θ))).div
    (((hasDerivAt_sin θ).pow 2).const_mul 4) (mul_ne_zero (by norm_num) (pow_ne_zero 2 hs))
  convert h using 1
  · funext t; simp [hD]
  · simp only [id_eq, Pi.pow_apply, Pi.sub_apply, Pi.mul_apply]
    have := sin_sq_add_cos_sq θ
    field_simp
    linear_combination (-2 * sin θ ^ 2) * this

lemma fD_deriv (x θ : ℝ) (hs : sin θ ≠ 0) :
    HasDerivAt (fD x) (2 * x * (sin θ - x) * (sin θ - θ * cos θ) / sin θ ^ 3) θ := by
  have h1 := ((hasDerivAt_id θ).const_mul (2 * x)).div (hasDerivAt_sin θ) hs
  have h2 := ((hasDerivAt_id θ).const_mul (x ^ 2)).div ((hasDerivAt_sin θ).pow 2) (pow_ne_zero 2 hs)
  have h3 := ((hasDerivAt_cos θ).const_mul (x ^ 2)).div (hasDerivAt_sin θ) hs
  convert (h1.sub h2).add h3 using 1
  · funext t; simp [fD]
  · simp only [id, Pi.pow_apply]
    have := sin_sq_add_cos_sq θ
    field_simp
    linear_combination (x ^ 2 * sin θ ^ 2) * this

lemma sin_ne_zero_of_mem {θ : ℝ} (h : θ ∈ Ioo 0 π) : sin θ ≠ 0 :=
  (sin_pos_of_pos_of_lt_pi h.1 h.2).ne'

lemma fD_contOn (x : ℝ) {a b : ℝ} (ha : 0 < a) (hb : b < π) : ContinuousOn (fD x) (Icc a b) :=
  fun t ht => (fD_deriv x t (sin_ne_zero_of_mem ⟨by linarith [ht.1], by linarith [ht.2]⟩)
    ).continuousAt.continuousWithinAt

lemma fD_at (α : ℝ) (hs : sin α ≠ 0) : fD (sin α) α = α + sin α * cos α := by
  unfold fD; field_simp; ring

/-- Lemma 4.3 in normalized form: for `0 < α ≤ π/2` and `0 < θ ≤ π - α`,
  `fD (sin α) θ ≥ α + sin α cos α`, with equality at `θ = α`. -/
theorem dual_core {α θ : ℝ} (hα0 : 0 < α) (hα1 : α ≤ π / 2) (hθ0 : 0 < θ) (hθ1 : θ ≤ π - α) :
    α + sin α * cos α ≤ fD (sin α) θ := by
  have hsα : 0 < sin α := sin_pos_of_pos_of_lt_pi hα0 (by linarith [pi_pos])
  rw [← fD_at α hsα.ne']
  rcases le_total θ α with h | h
  · -- `fD` decreases on `[θ, α]`
    have anti : AntitoneOn (fD (sin α)) (Icc θ α) := by
      apply antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc θ α)
        (fD_contOn _ hθ0 (by linarith [pi_pos]))
      · intro t ht; rw [interior_Icc] at ht
        exact (fD_deriv _ t (sin_ne_zero_of_mem ⟨by linarith [ht.1], by linarith [ht.2, pi_pos]⟩)
          ).hasDerivWithinAt
      · intro t ht; rw [interior_Icc] at ht
        have t0 : 0 < t := by linarith [ht.1]
        have tπ : t < π := by linarith [ht.2, pi_pos]
        have hst : 0 < sin t := sin_pos_of_pos_of_lt_pi t0 tπ
        have hle : sin t ≤ sin α :=
          sin_le_sin_of_le_of_le_pi_div_two (by linarith [pi_pos]) hα1 ht.2.le
        have hg := sin_sub_mul_cos_pos t0 tπ
        apply div_nonpos_of_nonpos_of_nonneg _ (by positivity)
        have : 2 * sin α * (sin t - sin α) ≤ 0 := by nlinarith
        nlinarith
    exact anti ⟨le_refl θ, h⟩ ⟨h, le_refl α⟩ h
  · -- `fD` increases on `[α, θ]`
    have mono : MonotoneOn (fD (sin α)) (Icc α θ) := by
      apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc α θ)
        (fD_contOn _ hα0 (by linarith))
      · intro t ht; rw [interior_Icc] at ht
        exact (fD_deriv _ t (sin_ne_zero_of_mem ⟨by linarith [ht.1], by linarith [ht.2]⟩)
          ).hasDerivWithinAt
      · intro t ht; rw [interior_Icc] at ht
        have t0 : 0 < t := by linarith [ht.1]
        have tπ : t < π := by linarith [ht.2]
        have hst : 0 < sin t := sin_pos_of_pos_of_lt_pi t0 tπ
        have hle : sin α ≤ sin t := by
          rcases le_total t (π / 2) with h' | h'
          · exact sin_le_sin_of_le_of_le_pi_div_two (by linarith [pi_pos]) h' ht.1.le
          · rw [← sin_pi_sub t]
            exact sin_le_sin_of_le_of_le_pi_div_two (by linarith [pi_pos]) (by linarith)
              (by linarith [ht.2])
        have hg := sin_sub_mul_cos_pos t0 tπ
        apply div_nonneg _ (by positivity)
        have : 0 ≤ 2 * sin α * (sin t - sin α) := by nlinarith
        nlinarith
    exact mono ⟨le_refl α, h⟩ ⟨h, le_refl θ⟩ h

/-- `h` is strictly increasing on `(0, π)`. -/
lemma hD_strictMono : StrictMonoOn hD (Ioo 0 π) := by
  apply strictMonoOn_of_hasDerivWithinAt_pos (convex_Ioo 0 π)
  · intro t ht; exact (hD_deriv t (sin_ne_zero_of_mem ht)).continuousAt.continuousWithinAt
  · intro t ht; rw [interior_Ioo] at ht
    exact (hD_deriv t (sin_ne_zero_of_mem ht)).hasDerivWithinAt
  · intro t ht; rw [interior_Ioo] at ht
    have := sin_sub_mul_cos_pos ht.1 ht.2
    have := sin_pos_of_pos_of_lt_pi ht.1 ht.2
    positivity

/-- **Lemma 4.3 (dual form), as stated in the proof.** Let `r > 0`, `0 < c ≤ 2r`, and let a circular
  arc on a chord of length `c` with half-angle `θ ∈ (0, π)` cut off area `A = c² h(θ) ≤ π r²/2`.
  Then `φ(c, A) - A/r ≥ M_r(c)`, where `φ(c, A) = c θ / sin θ` is the arc length and
  `M_r(c) = r arcsin(c/2r) + (c/2) √(1 - c²/(4r²))`. -/
theorem dual_form {r c θ : ℝ} (hr : 0 < r) (hc0 : 0 < c) (hc1 : c ≤ 2 * r) (hθ0 : 0 < θ)
    (hθ1 : θ < π) (hA : c ^ 2 * hD θ ≤ π * r ^ 2 / 2) :
    r * arcsin (c / (2 * r)) + c / 2 * √(1 - c ^ 2 / (4 * r ^ 2)) ≤
      c * θ / sin θ - c ^ 2 * hD θ / r := by
  set x := c / (2 * r) with hx
  have hx0 : 0 < x := by positivity
  have hx1 : x ≤ 1 := by rw [hx, div_le_one (by positivity)]; exact hc1
  set α := arcsin x with hαdef
  have hsα : sin α = x := sin_arcsin (by linarith) hx1
  have hcα : cos α = √(1 - x ^ 2) := cos_arcsin x
  have hα0 : 0 < α := arcsin_pos.2 hx0
  have hα1 : α ≤ π / 2 := arcsin_le_pi_div_two x
  have hcosα : 0 ≤ cos α := cos_nonneg_of_mem_Icc ⟨by linarith [pi_pos], hα1⟩
  have hs : 0 < sin θ := sin_pos_of_pos_of_lt_pi hθ0 hθ1
  -- the area condition forces `θ ≤ π - α`
  have hθα : θ ≤ π - α := by
    by_contra hcon
    push Not at hcon
    have hmono := hD_strictMono ⟨by linarith [pi_pos], by linarith⟩ ⟨hθ0, hθ1⟩ hcon
    have hval : c ^ 2 * hD (π - α) = r ^ 2 * (π - α + sin α * cos α) := by
      unfold hD
      rw [sin_pi_sub, cos_pi_sub, hsα]
      have hc : c = 2 * r * x := by rw [hx]; field_simp
      rw [hc]; field_simp; ring
    have hge : π * r ^ 2 / 2 ≤ r ^ 2 * (π - α + sin α * cos α) := by
      have : 0 ≤ sin α * cos α := mul_nonneg (by rw [hsα]; exact hx0.le) hcosα
      nlinarith [sq_nonneg r]
    have : c ^ 2 * hD (π - α) < c ^ 2 * hD θ := mul_lt_mul_of_pos_left hmono (by positivity)
    linarith
  have core := dual_core hα0 hα1 hθ0 hθα
  rw [hsα] at core
  have hc : c = 2 * r * x := by rw [hx]; field_simp
  have lhs : c * θ / sin θ - c ^ 2 * hD θ / r = r * fD x θ := by
    unfold fD hD; rw [hc]; field_simp; ring
  have rhs : r * arcsin (c / (2 * r)) + c / 2 * √(1 - c ^ 2 / (4 * r ^ 2)) =
      r * (α + x * cos α) := by
    rw [hcα, ← hx, hc]
    have : (2 * r * x) ^ 2 / (4 * r ^ 2) = x ^ 2 := by field_simp; ring
    rw [this]; ring
  rw [lhs, rhs]
  exact mul_le_mul_of_nonneg_left core hr.le

end SqProof
