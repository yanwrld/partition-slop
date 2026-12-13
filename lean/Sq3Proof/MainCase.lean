/-
  Arithmetic layers of the main case of `papers/square3.tex`: the Y (Section 3), Dido algebra
  (Lemma `lem:B`, eq. `eq:phider`) and the set-up / critical point of Section 7
  (eqs. `eq:areas`, `eq:Phi`, Lemma `lem:G`: symmetry and critical point).
-/
import Sq3Proof.Constants
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv

open Real MeasureTheory intervalIntegral

namespace Sq3Proof

/-! ### Section 3: the Y -/

/-- `∫₀^{1/2} √(1-x²) dx = π/12 + √3/8` (Section 3, area of `R₁`). -/
theorem integral_sqrt_one_sub_sq_half :
    ∫ x in (0:ℝ)..(1/2), √(1 - x ^ 2) = π / 12 + √3 / 8 := by
  have hd : ∀ x ∈ Set.uIcc (0:ℝ) (1/2),
      HasDerivAt (fun x : ℝ => (x * √(1 - x ^ 2) + arcsin x) / 2) (√(1 - x ^ 2)) x := by
    intro x hx
    rw [Set.uIcc_of_le (by norm_num)] at hx
    obtain ⟨h0, h1⟩ := hx
    have hpos : 0 < 1 - x ^ 2 := by nlinarith
    have hsq : 0 < √(1 - x ^ 2) := Real.sqrt_pos.mpr hpos
    have h1' : HasDerivAt (fun x : ℝ => 1 - x ^ 2) (-(2 * x)) x := by
      simpa using ((hasDerivAt_pow 2 x).const_sub 1)
    have h2 := h1'.sqrt hpos.ne'
    have h3 := (hasDerivAt_id' x).mul h2
    have h4 : HasDerivAt arcsin (1 / √(1 - x ^ 2)) x := by
      have := Real.hasDerivAt_arcsin (x := x) (by linarith) (by linarith)
      simpa using this
    have h5 := (h3.add h4).div_const 2
    convert h5 using 1
    have := Real.sq_sqrt hpos.le
    field_simp
    linarith
  have hc : ContinuousOn (fun x : ℝ => √(1 - x ^ 2)) (Set.uIcc 0 (1/2)) := by fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hc.intervalIntegrable)]
  have h1 : √(1 - (1/2:ℝ) ^ 2) = √3 / 2 := by
    rw [show (1 - (1/2:ℝ) ^ 2) = 3 / 4 by norm_num,
      Real.sqrt_div (by norm_num), show (4:ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have h2 : arcsin (1/2 : ℝ) = π / 6 := by
    rw [← Real.sin_pi_div_six]; exact Real.arcsin_sin (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
  simp only [h1, h2, Real.arcsin_zero, Real.sqrt_one, zero_mul, pow_two]
  norm_num
  ring

/-- Section 3: area of `R₁` under the left arc equals `y*/2 - √3/4 + π/12 + √3/8 = 1/3`. -/
theorem Y_area_integral :
    ∫ x in (0:ℝ)..(1/2), (ystar - √3 / 2 + √(1 - x ^ 2)) = 1 / 3 := by
  have hc : IntervalIntegrable (fun x : ℝ => √(1 - x ^ 2)) MeasureTheory.volume 0 (1/2) :=
    (by fun_prop : Continuous fun x : ℝ => √(1 - x ^ 2)).intervalIntegrable _ _
  rw [intervalIntegral.integral_add (by simp) hc, integral_sqrt_one_sub_sq_half]
  simp only [intervalIntegral.integral_const, smul_eq_mul]
  have := ystar_area
  norm_num
  linarith

/-- Section 3: the Y's arc has radius `1` and turns through `30° = π/6`, so it has length `π/6`.
As an `arcLen`: half-angle `π/12` on the chord `2 sin (π/12)` (radius `c/(2 sin θ) = 1`). -/
theorem Y_arc_length : arcLen (2 * sin (π / 12)) (π / 12) = π / 6 := by
  have : sin (π / 12) ≠ 0 := (Real.sin_pos_of_pos_of_lt_pi (by positivity)
    (by linarith [Real.pi_pos])).ne'
  unfold arcLen
  field_simp
  ring

/-- Section 3: total length `y* + 2·π/6 = L*`. -/
theorem Y_length : ystar + π / 6 + π / 6 = Lstar := by unfold Lstar ystar; ring

/-! ### Section 4.2: Dido algebra -/

/-- Lemma `lem:B`, algebraic core: from the isoperimetric inequality for the closed curve
`γ ∪ (rest of the circle)`, `ℓ ≥ φ`. -/
theorem dido_alg {ℓ ρ φ : ℝ} (hℓ : 0 ≤ ℓ) (hρ : 0 < ρ) (hφ0 : 0 ≤ φ) (hφ : φ ≤ 2 * π * ρ)
    (h : 4 * π * (π * ρ ^ 2) ≤ (ℓ + 2 * π * ρ - φ) ^ 2) : φ ≤ ℓ := by
  by_contra hlt
  push Not at hlt
  have hp := Real.pi_pos
  have h1 : 0 ≤ ℓ + 2 * π * ρ - φ := by linarith
  have h2 : ℓ + 2 * π * ρ - φ < 2 * π * ρ := by linarith
  have h3 : (ℓ + 2 * π * ρ - φ) ^ 2 < (2 * π * ρ) ^ 2 := by
    apply pow_lt_pow_left₀ h2 h1 (by norm_num)
  nlinarith

lemma sin_pos_of_mem {θ : ℝ} (h0 : 0 < θ) (h1 : θ < π) : 0 < sin θ :=
  Real.sin_pos_of_pos_of_lt_pi h0 h1

/-- Radius of the arc of half-angle `θ` on a chord `c`. -/
noncomputable def arcRadius (c θ : ℝ) : ℝ := c / (2 * sin θ)

theorem arcRadius_pos {c θ : ℝ} (hc : 0 < c) (h0 : 0 < θ) (h1 : θ < π) : 0 < arcRadius c θ := by
  unfold arcRadius; have := sin_pos_of_mem h0 h1; positivity

/-- Arc length is `2ρθ`. -/
theorem arcLen_eq_radius {c θ : ℝ} (h0 : 0 < θ) (h1 : θ < π) :
    arcLen c θ = 2 * arcRadius c θ * θ := by
  have := (sin_pos_of_mem h0 h1).ne'
  unfold arcLen arcRadius; field_simp

/-- Arc length is at most the circumference `2πρ`. -/
theorem arcLen_le_circ {c θ : ℝ} (hc : 0 < c) (h0 : 0 < θ) (h1 : θ < π) :
    arcLen c θ ≤ 2 * π * arcRadius c θ := by
  rw [arcLen_eq_radius h0 h1]
  have := arcRadius_pos hc h0 h1
  nlinarith

theorem arcLen_nonneg {c θ : ℝ} (hc : 0 ≤ c) (h0 : 0 < θ) (h1 : θ < π) : 0 ≤ arcLen c θ := by
  unfold arcLen; have := sin_pos_of_mem h0 h1; positivity

/-- Segment area `ρ² (2θ - sin 2θ)/2 = c² h(θ)/4`. -/
theorem arcArea_eq_segment {c θ : ℝ} (h0 : 0 < θ) (h1 : θ < π) :
    arcArea c θ = arcRadius c θ ^ 2 * (2 * θ - sin (2 * θ)) / 2 := by
  have := (sin_pos_of_mem h0 h1).ne'
  unfold arcArea hfun arcRadius
  rw [Real.sin_two_mul]
  field_simp
  ring

/-- Scaling of arc length. -/
theorem arcLen_smul (l c θ : ℝ) : arcLen (l * c) θ = l * arcLen c θ := by
  unfold arcLen; ring

/-- Scaling of arc area. -/
theorem arcArea_smul (l c θ : ℝ) : arcArea (l * c) θ = l ^ 2 * arcArea c θ := by
  unfold arcArea; ring

/-- Lemma `lem:B`, the full chain for an arc: any curve of length `ℓ ≥ 0` with
`(ℓ + 2πρ - φ)² ≥ 4π·πρ²` where `φ = arcLen c θ`, `ρ = arcRadius c θ`, has `ℓ ≥ φ`. -/
theorem dido_arc {c θ ℓ : ℝ} (hc : 0 < c) (h0 : 0 < θ) (h1 : θ < π) (hℓ : 0 ≤ ℓ)
    (h : 4 * π * (π * arcRadius c θ ^ 2) ≤ (ℓ + 2 * π * arcRadius c θ - arcLen c θ) ^ 2) :
    arcLen c θ ≤ ℓ :=
  dido_alg hℓ (arcRadius_pos hc h0 h1) (arcLen_nonneg hc.le h0 h1) (arcLen_le_circ hc h0 h1) h

/-! ### Derivatives (eq:phider) -/

/-- `h'(θ) = 2 (sin θ - θ cos θ)/sin³ θ`. -/
theorem hasDerivAt_hfun {θ : ℝ} (hs : sin θ ≠ 0) :
    HasDerivAt hfun (2 * (sin θ - θ * cos θ) / sin θ ^ 3) θ := by
  have hN : HasDerivAt (fun t => t - sin t * cos t) (1 - (cos θ * cos θ + sin θ * (-sin θ))) θ :=
    (hasDerivAt_id θ).sub ((Real.hasDerivAt_sin θ).mul (Real.hasDerivAt_cos θ))
  have hD : HasDerivAt (fun t => sin t ^ 2) (2 * sin θ * cos θ) θ := by
    convert (Real.hasDerivAt_sin θ).pow 2 using 1
    simp
  have := hN.div hD (pow_ne_zero 2 hs)
  unfold hfun
  convert this using 1
  have := Real.sin_sq_add_cos_sq θ
  field_simp
  linear_combination (-sin θ) * this

/-- `∂_θ arcLen c θ = c (sin θ - θ cos θ)/sin² θ`. -/
theorem hasDerivAt_arcLen_theta (c : ℝ) {θ : ℝ} (hs : sin θ ≠ 0) :
    HasDerivAt (fun t => arcLen c t) (c * (sin θ - θ * cos θ) / sin θ ^ 2) θ := by
  have := ((hasDerivAt_id θ).const_mul c).div (Real.hasDerivAt_sin θ) hs
  have e : (fun t => arcLen c t) = (fun y => c * id y) / sin := by
    funext t; simp [arcLen, div_eq_mul_inv]
  rw [e]
  convert this using 1
  simp only [id]
  field_simp

/-- `∂_θ arcArea c θ = c² (sin θ - θ cos θ)/(2 sin³ θ)`. -/
theorem hasDerivAt_arcArea_theta (c : ℝ) {θ : ℝ} (hs : sin θ ≠ 0) :
    HasDerivAt (fun t => arcArea c t) (c ^ 2 * (sin θ - θ * cos θ) / (2 * sin θ ^ 3)) θ := by
  have := ((hasDerivAt_hfun hs).const_mul (c ^ 2)).div_const 4
  unfold arcArea
  convert this using 1
  field_simp
  ring

/-- eq:phider, `∂_A φ = 2 sin θ / c` in parametric form: ratio of the θ-derivatives. -/
theorem phi_dA_param {c θ : ℝ} (hc : c ≠ 0) (hs : sin θ ≠ 0) (hg : sin θ - θ * cos θ ≠ 0) :
    (c * (sin θ - θ * cos θ) / sin θ ^ 2) / (c ^ 2 * (sin θ - θ * cos θ) / (2 * sin θ ^ 3))
      = 2 * sin θ / c := by
  field_simp

/-- eq:phider, `∂_c φ = cos θ` in parametric form. With `θ(c, A)` defined by `h(θ) = 4A/c²`,
`θ_c = -2h/(c h')`; then `∂_c φ = θ/sin θ + c·(∂_θ arcLen/c)·θ_c = cos θ`. -/
theorem phi_dc_param {θ : ℝ} (hs : sin θ ≠ 0) (hg : sin θ - θ * cos θ ≠ 0) :
    θ / sin θ + (sin θ - θ * cos θ) / sin θ ^ 2 *
      (-2 * hfun θ / (2 * (sin θ - θ * cos θ) / sin θ ^ 3)) = cos θ := by
  unfold hfun
  field_simp
  ring

/-- Positivity of `sin θ - θ cos θ` on `(0, π)`. -/
theorem sin_sub_mul_cos_pos {θ : ℝ} (h0 : 0 < θ) (h1 : θ < π) : 0 < sin θ - θ * cos θ := by
  rcases le_or_gt (π / 2) θ with h | h
  · have : cos θ ≤ 0 := Real.cos_nonpos_of_pi_div_two_le_of_le h (by linarith)
    have := sin_pos_of_mem h0 h1
    nlinarith
  · have hc : 0 < cos θ := Real.cos_pos_of_mem_Ioo ⟨by linarith, h⟩
    have ht := Real.lt_tan h0 h
    rw [Real.tan_eq_sin_div_cos, lt_div_iff₀ hc] at ht
    linarith

/-- `h > 0` on `(0, π)`. -/
theorem hfun_pos {θ : ℝ} (h0 : 0 < θ) (h1 : θ < π) : 0 < hfun θ := by
  have h2 := sin_pos_of_mem h0 h1
  have h3 : sin θ * cos θ < θ := by
    have := Real.sin_lt h0
    nlinarith [Real.cos_le_one θ]
  unfold hfun
  exact div_pos (by linarith) (by positivity)

/-- `h` is strictly increasing on `(0, π)` (Lemma `lem:B` proof). -/
theorem hfun_strictMonoOn : StrictMonoOn hfun (Set.Ioo 0 π) := by
  have hcont : ContinuousOn hfun (Set.Ioo 0 π) := by
    intro t ht
    exact (hasDerivAt_hfun (sin_pos_of_mem ht.1 ht.2).ne').continuousAt.continuousWithinAt
  apply strictMonoOn_of_deriv_pos (convex_Ioo 0 π) hcont
  intro t ht
  rw [interior_Ioo] at ht
  rw [(hasDerivAt_hfun (sin_pos_of_mem ht.1 ht.2).ne').deriv]
  have := sin_sub_mul_cos_pos ht.1 ht.2
  have := sin_pos_of_mem ht.1 ht.2
  positivity

/-! ### The inverse of `h` and the function `φ` (Lemma `lem:B`) -/

/-- `h(θ) → 0`: for small `θ`, `h θ < 4θ`. -/
theorem hfun_small {θ : ℝ} (h0 : 0 < θ) (h1 : θ ≤ 1 / 2) : hfun θ < 4 * θ := by
  have hp := Real.pi_pos
  have hpi : π < 4 := by linarith [Real.pi_lt_four]
  have hp3 := Real.pi_gt_three
  have hs2 := Real.sin_gt_sub_cube (x := 2 * θ) (by linarith)
  have hsl := Real.mul_le_sin (x := θ) h0.le (by linarith)
  have hsp : 0 < sin θ := sin_pos_of_mem h0 (by linarith)
  rw [Real.sin_two_mul] at hs2
  have h3 : θ - sin θ * cos θ < θ ^ 3 := by nlinarith [sq_nonneg θ]
  have h4 : θ / 2 ≤ sin θ := by
    have : θ / 2 ≤ 2 / π * θ := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hp]
      nlinarith
    linarith
  have h5 : (θ / 2) ^ 2 ≤ sin θ ^ 2 := pow_le_pow_left₀ (by positivity) h4 2
  unfold hfun
  rw [div_lt_iff₀ (by positivity)]
  nlinarith [mul_pos h0 h0, mul_pos (mul_pos h0 h0) h0]

/-- `h(π - δ) > u` for small `δ`. -/
theorem hfun_large {δ : ℝ} (h0 : 0 < δ) (h1 : δ ≤ 1 / 2) : 1 / δ ^ 2 ≤ hfun (π - δ) := by
  have hp := Real.pi_gt_three
  have hs : sin (π - δ) = sin δ := Real.sin_pi_sub δ
  have hsp : 0 < sin δ := sin_pos_of_mem h0 (by linarith)
  have hsd : sin δ ≤ δ := Real.sin_le h0.le
  have hcs : sin (π - δ) * cos (π - δ) ≤ 1 / 2 := by
    nlinarith [sq_nonneg (sin (π - δ) - cos (π - δ)), Real.sin_sq_add_cos_sq (π - δ)]
  have hn : 1 ≤ π - δ - sin (π - δ) * cos (π - δ) := by linarith
  have h2 : sin δ ^ 2 ≤ δ ^ 2 := pow_le_pow_left₀ hsp.le hsd 2
  have h3 : 0 < δ ^ 2 := by positivity
  unfold hfun
  rw [hs] at hn ⊢
  rw [le_div_iff₀ (by positivity), one_div, inv_mul_le_iff₀ h3]
  nlinarith

/-- `h` maps `(0, π)` onto `(0, ∞)`. -/
theorem hfun_surj {u : ℝ} (hu : 0 < u) : ∃ θ ∈ Set.Ioo 0 π, hfun θ = u := by
  have hp := Real.pi_gt_three
  set a : ℝ := min (1 / 2) (u / 5) with ha
  set δ : ℝ := min (1 / 2) (1 / (u + 1)) with hδ
  have ha0 : 0 < a := lt_min (by norm_num) (by positivity)
  have ha1 : a ≤ 1 / 2 := min_le_left _ _
  have ha2 : a ≤ u / 5 := min_le_right _ _
  have hδ0 : 0 < δ := lt_min (by norm_num) (by positivity)
  have hδ1 : δ ≤ 1 / 2 := min_le_left _ _
  have hδ2 : δ ≤ 1 / (u + 1) := min_le_right _ _
  have hlo : hfun a < u := by
    have := hfun_small ha0 ha1; linarith
  have hhi : u < hfun (π - δ) := by
    have h1 := hfun_large hδ0 hδ1
    have h2 : u + 1 ≤ 1 / δ := by
      rw [le_div_iff₀ hδ0]; 
      have := mul_le_mul_of_nonneg_left hδ2 (by linarith : (0:ℝ) ≤ u + 1)
      rwa [mul_one_div_cancel (by linarith)] at this
    have h3 : 1 / δ ^ 2 = (1 / δ) ^ 2 := by rw [one_div_pow]
    rw [h3] at h1
    nlinarith
  have hab : a ≤ π - δ := by linarith
  have hcont : ContinuousOn hfun (Set.Icc a (π - δ)) := by
    intro t ht
    exact (hasDerivAt_hfun (sin_pos_of_mem (by linarith [ht.1]) (by linarith [ht.2])).ne').continuousAt.continuousWithinAt
  obtain ⟨θ, hθ, hθu⟩ := intermediate_value_Icc hab hcont ⟨hlo.le, hhi.le⟩
  exact ⟨θ, ⟨by linarith [hθ.1], by linarith [hθ.2]⟩, hθu⟩

/-- The inverse of `h : (0, π) → (0, ∞)`; the junk value `0` for `u ≤ 0`. -/
noncomputable def hinv (u : ℝ) : ℝ :=
  if hu : 0 < u then Classical.choose (hfun_surj hu) else 0

theorem hinv_spec {u : ℝ} (hu : 0 < u) : hinv u ∈ Set.Ioo 0 π ∧ hfun (hinv u) = u := by
  unfold hinv; rw [dif_pos hu]; exact Classical.choose_spec (hfun_surj hu)

theorem hinv_mem {u : ℝ} (hu : 0 < u) : hinv u ∈ Set.Ioo 0 π := (hinv_spec hu).1

theorem hfun_hinv {u : ℝ} (hu : 0 < u) : hfun (hinv u) = u := (hinv_spec hu).2

/-- `h⁻¹ (h θ) = θ` on `(0, π)`. -/
theorem hinv_hfun {θ : ℝ} (hθ : θ ∈ Set.Ioo 0 π) : hinv (hfun θ) = θ := by
  have hpos : 0 < hfun θ := hfun_pos hθ.1 hθ.2
  exact hfun_strictMonoOn.injOn (hinv_mem hpos) hθ (hfun_hinv hpos)

/-- `φ(c, A)` of Lemma `lem:B`: length of the circular arc on a chord `c` cutting off area `A`,
with `φ(c, 0) = c` and `φ(0, A) = 2√(π A)`. -/
noncomputable def phi (c A : ℝ) : ℝ :=
  if 0 < c then (if 0 < A then arcLen c (hinv (4 * A / c ^ 2)) else c) else 2 * √(π * A)

theorem phi_zero_area {c : ℝ} (hc : 0 < c) : phi c 0 = c := by
  simp [phi, hc]

theorem phi_zero_chord (A : ℝ) : phi 0 A = 2 * √(π * A) := by
  simp [phi]

theorem phi_eq_arcLen {c A : ℝ} (hc : 0 < c) (hA : 0 < A) :
    phi c A = arcLen c (hinv (4 * A / c ^ 2)) := by
  simp [phi, hc, hA]

/-- Scaling `φ(λc, λ²A) = λ φ(c, A)` (Section 4.2), for `λ > 0`, `c > 0`, `A > 0`. -/
theorem phi_scale {l c A : ℝ} (hl : 0 < l) (hc : 0 < c) (hA : 0 < A) :
    phi (l * c) (l ^ 2 * A) = l * phi c A := by
  rw [phi_eq_arcLen (by positivity) (by positivity), phi_eq_arcLen hc hA, arcLen_smul]
  congr 3
  field_simp

/-- The defining relation: `phi c A = c θ / sin θ` where `h θ = 4A/c²`, `0 < θ < π`. -/
theorem phi_spec {c A : ℝ} (hc : 0 < c) (hA : 0 < A) :
    ∃ θ ∈ Set.Ioo 0 π, hfun θ = 4 * A / c ^ 2 ∧ phi c A = c * θ / sin θ :=
  ⟨hinv (4 * A / c ^ 2), hinv_mem (by positivity), hfun_hinv (by positivity),
    phi_eq_arcLen hc hA⟩

/-- `φ(c, A) = arcLen c θ` for any `θ ∈ (0, π)` with `arcArea c θ = A`. -/
theorem phi_arc {c θ : ℝ} (hc : 0 < c) (hθ : θ ∈ Set.Ioo 0 π) :
    phi c (arcArea c θ) = arcLen c θ := by
  have hpos : 0 < arcArea c θ := by
    unfold arcArea
    have := hfun_pos hθ.1 hθ.2
    positivity
  rw [phi_eq_arcLen hc hpos]
  have : 4 * arcArea c θ / c ^ 2 = hfun θ := by unfold arcArea; field_simp
  rw [this, hinv_hfun hθ]

/-! ### Section 7: the main case -/

/-- The area constraints `eq:areas`: `1/3 = xy + a_l + b` and `1/3 = (1-x)y + a_r - b`. -/
def AreaConstraints (x y a_l a_r b : ℝ) : Prop :=
  1 / 3 = x * y + a_l + b ∧ 1 / 3 = (1 - x) * y + a_r - b

theorem AreaConstraints.solve {x y a_l a_r b : ℝ} (h : AreaConstraints x y a_l a_r b) :
    a_l = 1 / 3 - x * y - b ∧ a_r = 1 / 3 - (1 - x) * y + b := by
  obtain ⟨h1, h2⟩ := h
  constructor <;> linarith

theorem areaConstraints_of {x y b : ℝ} :
    AreaConstraints x y (1 / 3 - x * y - b) (1 / 3 - (1 - x) * y + b) b := by
  constructor <;> ring

/-- The function `Φ(x, y, b)` of `eq:Phi`. -/
noncomputable def Phi (x y b : ℝ) : ℝ :=
  phi x (1 / 2 * |1 / 3 - x * y - b|) + phi (1 - x) (1 / 2 * |1 / 3 - (1 - x) * y + b|)
    + phi y (1 / 2 * |b|)

/-- Lemma `lem:G`, "Symmetry": `Φ(1-x, y, -b) = Φ(x, y, b)`. -/
theorem Phi_symm (x y b : ℝ) : Phi (1 - x) y (-b) = Phi x y b := by
  unfold Phi
  have e1 : 1 - (1 - x) = x := by ring
  have e2 : 1 / 3 - (1 - x) * y - -b = 1 / 3 - (1 - x) * y + b := by ring
  have e3 : 1 / 3 - x * y + -b = 1 / 3 - x * y - b := by ring
  rw [e1, e2, e3, abs_neg]
  ring

theorem sin_pi_div_six' : sin (π / 6) = 1 / 2 := Real.sin_pi_div_six
theorem cos_pi_div_six' : cos (π / 6) = √3 / 2 := Real.cos_pi_div_six

theorem hfun_pi_div_six : hfun (π / 6) = 2 * π / 3 - √3 := by
  unfold hfun
  rw [sin_pi_div_six', cos_pi_div_six']
  field_simp
  ring

/-- The side term at `v*`: the arc of half-angle `π/6` on chord `1/2` (the Y's arc scaled by `1/2`)
has area `½(π/12 - √3/8)` (Lemma `lem:G`, critical point). -/
theorem arcArea_half : arcArea (1 / 2) (π / 6) = 1 / 2 * (π / 12 - √3 / 8) := by
  unfold arcArea
  rw [hfun_pi_div_six]
  ring

/-- ... and length `π/6`. -/
theorem arcLen_half : arcLen (1 / 2) (π / 6) = π / 6 := by
  unfold arcLen
  rw [sin_pi_div_six']
  ring

/-- `π/12 > √3/8`, so the side area is positive. -/
theorem side_area_pos : 0 < π / 12 - √3 / 8 := by
  have := pi_gt_d2; have := sqrt3_lt; linarith

theorem ystar_pos : 0 < ystar := by
  have := ystar_bounds.1; linarith

/-- `φ(1/2, ½(π/12 - √3/8)) = π/6` (Lemma `lem:G`, critical point). -/
theorem phi_side : phi (1 / 2) (1 / 2 * (π / 12 - √3 / 8)) = π / 6 := by
  rw [← arcArea_half, phi_arc (by norm_num) ⟨by positivity, by linarith [Real.pi_pos]⟩, arcLen_half]

/-- `1/3 - y*/2 = π/12 - √3/8`: the area argument of both side terms at `v*`. -/
theorem side_arg : 1 / 3 - 1 / 2 * ystar = π / 12 - √3 / 8 := by
  have := ystar_area; linarith

/-- `v* = (1/2, y*, 0)`. -/
theorem Phi_critical_value : Phi (1 / 2) ystar 0 = Lstar := by
  unfold Phi
  have e1 : 1 / 3 - 1 / 2 * ystar - 0 = π / 12 - √3 / 8 := by linarith [side_arg]
  have e2 : (1:ℝ) - 1 / 2 = 1 / 2 := by norm_num
  have e3 : 1 / 3 - 1 / 2 * ystar + 0 = π / 12 - √3 / 8 := by linarith [side_arg]
  rw [e1, e2, e3, abs_of_pos side_area_pos, abs_zero, mul_zero, phi_zero_area ystar_pos, phi_side]
  unfold Lstar ystar; ring

/-- The `∂_A φ` value `2 sin θ / c` at the side terms of `v*` (`θ = π/6`, `c = 1/2`) is `2`. -/
theorem side_dA : 2 * sin (π / 6) / (1 / 2) = 2 := by
  rw [sin_pi_div_six']; norm_num

/-- The `∂_c φ` value `cos θ` at the side terms of `v*` is `√3/2`. -/
theorem side_dc : cos (π / 6) = √3 / 2 := cos_pi_div_six'

/-- Lemma `lem:G`, critical point: `∂_yΦ = 2·(-x/2) + 2·(-(1-x)/2) + 1 = 0` at `x = 1/2`. -/
theorem critical_dy :
    (2 * sin (π / 6) / (1 / 2)) * (-(1 / 2 : ℝ) / 2) + (2 * sin (π / 6) / (1 / 2)) * (-(1 - 1 / 2 : ℝ) / 2)
      + 1 = 0 := by
  rw [side_dA]; norm_num

/-- `∂_xΦ = 0` at `v*`: the two side terms contribute `cosθ·1 + ∂_Aφ·(-y/2)` and
`cosθ·(-1) + ∂_Aφ·(y/2)`, which cancel. -/
theorem critical_dx (y : ℝ) :
    cos (π / 6) * 1 + (2 * sin (π / 6) / (1 / 2)) * (-y / 2)
      + (cos (π / 6) * (-1) + (2 * sin (π / 6) / (1 / 2)) * (y / 2)) = 0 := by
  ring

/-- `∂_bΦ = 0` at `v*`: the side terms contribute `∂_Aφ·(-1/2)` and `∂_Aφ·(+1/2)`; the stem
term is an even function of `b` (and `∂_Aφ = 0` there since `θ = 0`). -/
theorem critical_db :
    (2 * sin (π / 6) / (1 / 2)) * (-1 / 2) + (2 * sin (π / 6) / (1 / 2)) * (1 / 2) = 0 := by
  ring

end Sq3Proof
