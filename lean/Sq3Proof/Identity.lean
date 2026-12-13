/-
  Section 12 of `papers/square3.tex` ("An exact identity", Proposition `prop:identity`).
  Not used in the main proof.
-/
import Sq3Proof.Constants
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.Analysis.Convex.Deriv

open Real intervalIntegral Set

namespace Sq3Proof

/-- `F_min(c) = ∫₀^c √(1-t²) dt` (Section 12, `prop:identity`). -/
noncomputable def Fmin (c : ℝ) : ℝ := ∫ t in (0:ℝ)..c, √(1 - t ^ 2)

lemma continuous_sqrt_one_sub : Continuous fun t : ℝ => √(1 - t ^ 2) := by fun_prop

lemma Fmin_continuous : Continuous Fmin :=
  intervalIntegral.continuous_primitive (fun a b => continuous_sqrt_one_sub.intervalIntegrable a b) 0

lemma deriv_Fmin (t : ℝ) : deriv Fmin t = √(1 - t ^ 2) :=
  Continuous.deriv_integral _ continuous_sqrt_one_sub 0 t

/-- Closed form of `F_min` on `[0,1]` (`prop:identity`):
`F_min(c) = ½ (arcsin c + c √(1-c²))`. -/
theorem Fmin_closed_form {c : ℝ} (h0 : 0 ≤ c) (h1 : c ≤ 1) :
    Fmin c = (arcsin c + c * √(1 - c ^ 2)) / 2 := by
  have key : ∀ x ∈ Ioo (0:ℝ) c, HasDerivAt (fun t => (arcsin t + t * √(1 - t ^ 2)) / 2)
      (√(1 - x ^ 2)) x := by
    intro x hx
    have hx1 : x < 1 := lt_of_lt_of_le hx.2 h1
    have hx0 : -1 < x := by linarith [hx.1]
    have hpos : 0 < 1 - x ^ 2 := by nlinarith [hx.1]
    have h1 := (Real.hasDerivAt_arcsin hx0.ne' hx1.ne)
    have h2 : HasDerivAt (fun t : ℝ => √(1 - t ^ 2)) (-(2 * x) / (2 * √(1 - x ^ 2))) x := by
      have := ((hasDerivAt_pow 2 x).const_sub 1).sqrt hpos.ne'
      simpa using this
    have h3 := ((h1.add ((hasDerivAt_id x).mul h2)).div_const 2)
    have hs : 0 < √(1 - x ^ 2) := Real.sqrt_pos.mpr hpos
    have hss : √(1 - x ^ 2) ^ 2 = 1 - x ^ 2 := Real.sq_sqrt hpos.le
    convert h3 using 1
    · funext t; simp
    · simp only [id]
      field_simp
      nlinarith [hss]
  have hc : ContinuousOn (fun t : ℝ => (arcsin t + t * √(1 - t ^ 2)) / 2) (Icc 0 c) := by
    have : Continuous fun t : ℝ => (arcsin t + t * √(1 - t ^ 2)) / 2 := by
      have := continuous_arcsin
      fun_prop
    exact this.continuousOn
  rcases h0.eq_or_lt with rfl | hlt
  · simp [Fmin]
  have := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le h0 hc key
    (continuous_sqrt_one_sub.intervalIntegrable 0 c)
  unfold Fmin
  rw [this]; simp

/-- With `θ = arcsin c`: `F_min(c) = ½ (θ + sin θ cos θ)` (`prop:identity`). -/
theorem Fmin_eq_theta {c : ℝ} (h0 : 0 ≤ c) (h1 : c ≤ 1) :
    Fmin c = (arcsin c + sin (arcsin c) * cos (arcsin c)) / 2 := by
  rw [Fmin_closed_form h0 h1, sin_arcsin (by linarith) h1, cos_arcsin]

/-- `F_min(1/2) = π/12 + √3/8`. -/
theorem Fmin_half : Fmin (1 / 2) = π / 12 + √3 / 8 := by
  have ha : arcsin (1 / 2 : ℝ) = π / 6 := by
    rw [← sin_pi_div_six]; exact arcsin_sin (by linarith [pi_pos]) (by linarith [pi_pos])
  rw [Fmin_closed_form (by norm_num) (by norm_num), ha]
  have : √(1 - (1 / 2 : ℝ) ^ 2) = √3 / 2 := by
    rw [show (1 - (1 / 2 : ℝ) ^ 2) = 3 / 4 by norm_num, Real.sqrt_div (by norm_num)]
    rw [show (4:ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [this]; ring

/-- `2 F_min(1/2) + 2/3 = L*` (`prop:identity`, proof of (2)). -/
theorem two_Fmin_half_add : 2 * Fmin (1 / 2) + 2 / 3 = Lstar := by
  rw [Fmin_half]; unfold Lstar; ring

/-! ### Part (1): the side wall -/

/-- The side-wall functional of `prop:identity`, in the parameter `θ`:
length minus twice the cut-off area, `arcLen c θ - 2 arcArea c θ`. -/
noncomputable def sideF (c θ : ℝ) : ℝ := arcLen c θ - 2 * arcArea c θ

lemma hasDerivAt_sideF {c θ : ℝ} (hs : sin θ ≠ 0) :
    HasDerivAt (sideF c)
      (c * (sin θ - θ * cos θ) / sin θ ^ 2 * (1 - c / sin θ)) θ := by
  have hsin := hasDerivAt_sin θ
  have hcos := hasDerivAt_cos θ
  have h1 : HasDerivAt (fun θ => c * θ / sin θ)
      ((c * 1 * sin θ - c * θ * cos θ) / sin θ ^ 2) θ :=
    (((hasDerivAt_id θ).const_mul c).div hsin hs) |>.congr_deriv (by simp)
  have h2 : HasDerivAt (fun θ => (θ - sin θ * cos θ) / sin θ ^ 2) _ θ :=
    (((hasDerivAt_id θ).sub (hsin.mul hcos)).div (hsin.pow 2) (pow_ne_zero 2 hs))
  have h3 : HasDerivAt (fun θ => c * θ / sin θ - 2 * (c ^ 2 / 4 * ((θ - sin θ * cos θ) / sin θ ^ 2)))
      _ θ := h1.sub ((h2.const_mul (c ^ 2 / 4)).const_mul 2)
  have e : sideF c = fun θ => c * θ / sin θ - 2 * (c ^ 2 / 4 * ((θ - sin θ * cos θ) / sin θ ^ 2)) := by
    funext θ; simp only [sideF, arcLen, arcArea, hfun]; ring
  rw [e]
  refine h3.congr_deriv ?_
  simp only [Pi.sub_apply, Pi.mul_apply, id]
  have := sin_sq_add_cos_sq θ
  field_simp
  norm_num
  linear_combination (-2 * c ^ 2 * sin θ ^ 2) * this

lemma sin_sub_mul_cos_pos_half {θ : ℝ} (h0 : 0 < θ) (h1 : θ ≤ π / 2) : 0 < sin θ - θ * cos θ := by
  have hs : 0 < sin θ := sin_pos_of_pos_of_lt_pi h0 (by linarith [pi_pos])
  have hc : 0 ≤ cos θ := cos_nonneg_of_mem_Icc ⟨by linarith [pi_pos], h1⟩
  rcases hc.eq_or_lt with h | h
  · rw [← h]; simpa using hs
  · have := lt_tan h0 (lt_of_le_of_ne h1 ?_)
    · rw [tan_eq_sin_div_cos, lt_div_iff₀ h] at this; linarith
    · intro e; rw [e, cos_pi_div_two] at h; exact lt_irrefl _ h

lemma hasDerivAt_hfun_id {θ : ℝ} (hs : sin θ ≠ 0) :
    HasDerivAt hfun (2 * (sin θ - θ * cos θ) / sin θ ^ 3) θ := by
  have hsin := hasDerivAt_sin θ
  have hcos := hasDerivAt_cos θ
  have h2 : HasDerivAt (fun θ => (θ - sin θ * cos θ) / sin θ ^ 2) _ θ :=
    (((hasDerivAt_id θ).sub (hsin.mul hcos)).div (hsin.pow 2) (pow_ne_zero 2 hs))
  have e : hfun = fun θ => (θ - sin θ * cos θ) / sin θ ^ 2 := rfl
  rw [e]
  refine h2.congr_deriv ?_
  simp only [Pi.sub_apply, Pi.mul_apply, id]
  have := sin_sq_add_cos_sq θ
  field_simp
  norm_num
  linear_combination (sin θ ^ 2) * this

lemma sin_pos_Ioc {θ : ℝ} (h0 : 0 < θ) (h1 : θ ≤ π / 2) : 0 < sin θ :=
  sin_pos_of_pos_of_lt_pi h0 (by linarith [pi_pos])

/-- The segment area `arcArea c θ` is strictly increasing in the half-angle `θ ∈ (0, π/2]`
(`prop:identity`(1): `a(θ)` strictly increasing, so a strict local minimum in `θ` is one in `a`). -/
theorem arcArea_strictMonoOn {c : ℝ} (hc : 0 < c) :
    StrictMonoOn (arcArea c) (Ioc 0 (π / 2)) := by
  have hd : ∀ θ ∈ Ioc (0:ℝ) (π / 2), HasDerivAt (arcArea c)
      (c ^ 2 / 4 * (2 * (sin θ - θ * cos θ) / sin θ ^ 3)) θ := by
    intro θ hθ
    have := (hasDerivAt_hfun_id (sin_pos_Ioc hθ.1 hθ.2).ne').const_mul (c ^ 2 / 4)
    have e : arcArea c = fun θ => c ^ 2 / 4 * hfun θ := by funext θ; simp [arcArea]; ring
    rw [e]; exact this
  apply strictMonoOn_of_deriv_pos (convex_Ioc _ _)
  · intro θ hθ; exact (hd θ hθ).continuousAt.continuousWithinAt
  · intro θ hθ
    rw [interior_Ioc] at hθ
    rw [(hd θ ⟨hθ.1, hθ.2.le⟩).deriv]
    have := sin_sub_mul_cos_pos_half hθ.1 hθ.2.le
    have := sin_pos_Ioc hθ.1 hθ.2.le
    positivity

/-- **`prop:identity` (1), parametric version.** The arc on chord `c = sin θ` has radius `1/2`. -/
theorem radius_half {c θ : ℝ} (hθ : sin θ = c) (hc : 0 < c) : c / (2 * sin θ) = 1 / 2 := by
  rw [hθ]; field_simp

/-- At `θ = arcsin c` the arc length is `θ`. -/
theorem arcLen_arcsin {c : ℝ} (hc : 0 < c) (h1 : c ≤ 1) :
    arcLen c (arcsin c) = arcsin c := by
  unfold arcLen; rw [sin_arcsin (by linarith) h1]; field_simp

/-- At `θ = arcsin c` the segment area is `A* = (2θ - sin 2θ)/8`. -/
theorem arcArea_arcsin {c : ℝ} (hc : 0 < c) (h1 : c ≤ 1) :
    arcArea c (arcsin c) = (2 * arcsin c - sin (2 * arcsin c)) / 8 := by
  unfold arcArea hfun
  rw [sin_two_mul, sin_arcsin (by linarith) h1]
  have : c ≠ 0 := hc.ne'
  field_simp
  ring

/-- `θ - 2A* = ½(θ + sin θ cos θ) = F_min(c)` for `θ = arcsin c`. -/
theorem sideF_arcsin {c : ℝ} (hc : 0 < c) (h1 : c ≤ 1) :
    sideF c (arcsin c) = Fmin c := by
  have hA := arcArea_arcsin hc h1
  unfold sideF
  rw [arcLen_arcsin hc h1, hA, Fmin_eq_theta hc.le h1, sin_two_mul, sin_arcsin (by linarith) h1]
  ring

/-- **`prop:identity` (1): precise derivative.**
`d/dθ (arcLen c θ - 2 arcArea c θ) = (dℓ/dθ)(1 - c / sin θ)`, where
`dℓ/dθ = c (sin θ - θ cos θ)/sin² θ > 0` is the derivative of the arc length. -/
theorem sideF_deriv {c θ : ℝ} (hs : sin θ ≠ 0) :
    HasDerivAt (sideF c) (c * (sin θ - θ * cos θ) / sin θ ^ 2 * (1 - c / sin θ)) θ :=
  hasDerivAt_sideF hs

/-- **`prop:identity` (1)**: for `0 < c < 1`, the function `θ ↦ arcLen c θ - 2 arcArea c θ` is
strictly decreasing on `(0, θ₀]` and strictly increasing on `[θ₀, π/2]`, where `θ₀ = arcsin c`
(`sin θ₀ = c`); so `θ₀` is a strict minimum on `(0, π/2]`, with value `F_min(c)`. -/
theorem sideF_strictAntiOn {c : ℝ} (hc : 0 < c) (h1 : c < 1) :
    StrictAntiOn (sideF c) (Ioc 0 (arcsin c)) := by
  have hθ0 : 0 < arcsin c := arcsin_pos.mpr hc
  have hθ1 : arcsin c < π / 2 := by
    have := arcsin_lt_pi_div_two.mpr h1; exact this
  have hd : ∀ θ ∈ Ioc (0:ℝ) (arcsin c), HasDerivAt (sideF c)
      (c * (sin θ - θ * cos θ) / sin θ ^ 2 * (1 - c / sin θ)) θ := fun θ hθ =>
    hasDerivAt_sideF (sin_pos_Ioc hθ.1 (by linarith [hθ.2])).ne'
  apply strictAntiOn_of_deriv_neg (convex_Ioc _ _)
  · intro θ hθ; exact (hd θ hθ).continuousAt.continuousWithinAt
  · intro θ hθ
    rw [interior_Ioc] at hθ
    have hθ' : θ ∈ Ioc 0 (arcsin c) := ⟨hθ.1, hθ.2.le⟩
    rw [(hd θ hθ').deriv]
    have hp := sin_sub_mul_cos_pos_half hθ.1 (by linarith [hθ.2])
    have hsp := sin_pos_Ioc hθ.1 (by linarith [hθ.2])
    have hlt : sin θ < c := by
      have := sin_lt_sin_of_lt_of_le_pi_div_two (by linarith [hθ.1, pi_pos]) (by linarith) hθ.2
      rwa [sin_arcsin (by linarith) h1.le] at this
    have : 1 - c / sin θ < 0 := by
      rw [sub_neg, lt_div_iff₀ hsp]; linarith
    have : 0 < c * (sin θ - θ * cos θ) / sin θ ^ 2 := by positivity
    nlinarith

theorem sideF_strictMonoOn {c : ℝ} (hc : 0 < c) (h1 : c < 1) :
    StrictMonoOn (sideF c) (Icc (arcsin c) (π / 2)) := by
  have hθ0 : 0 < arcsin c := arcsin_pos.mpr hc
  have hd : ∀ θ ∈ Icc (arcsin c) (π / 2), HasDerivAt (sideF c)
      (c * (sin θ - θ * cos θ) / sin θ ^ 2 * (1 - c / sin θ)) θ := fun θ hθ =>
    hasDerivAt_sideF (sin_pos_Ioc (by linarith [hθ.1]) hθ.2).ne'
  apply strictMonoOn_of_deriv_pos (convex_Icc _ _)
  · intro θ hθ; exact (hd θ hθ).continuousAt.continuousWithinAt
  · intro θ hθ
    rw [interior_Icc] at hθ
    have hθ' : θ ∈ Icc (arcsin c) (π / 2) := ⟨hθ.1.le, hθ.2.le⟩
    rw [(hd θ hθ').deriv]
    have hp := sin_sub_mul_cos_pos_half (by linarith [hθ.1]) hθ.2.le
    have hsp := sin_pos_Ioc (by linarith [hθ.1]) hθ.2.le
    have hlt : c < sin θ := by
      have := sin_lt_sin_of_lt_of_le_pi_div_two (by linarith [pi_pos, arcsin_nonneg.mpr hc.le])
        hθ.2.le hθ.1
      rwa [sin_arcsin (by linarith) h1.le] at this
    have : 0 < 1 - c / sin θ := by
      rw [sub_pos, div_lt_one hsp]; exact hlt
    have : 0 < c * (sin θ - θ * cos θ) / sin θ ^ 2 := by positivity
    positivity

/-- **`prop:identity` (1)**: strict minimum. For `0 < c < 1` and `θ ∈ (0, π/2]`, `θ ≠ arcsin c`,
`F_min(c) = sideF c (arcsin c) < sideF c θ`. Since `a = 2 arcArea c θ` is strictly increasing
in `θ` (`arcArea_strictMonoOn`), this is the strict minimum in `a`. -/
theorem sideF_strict_min {c θ : ℝ} (hc : 0 < c) (h1 : c < 1) (hθ0 : 0 < θ) (hθ1 : θ ≤ π / 2)
    (hne : θ ≠ arcsin c) : Fmin c < sideF c θ := by
  rw [← sideF_arcsin hc h1.le]
  have hp : 0 < arcsin c := arcsin_pos.mpr hc
  have hq : arcsin c < π / 2 := arcsin_lt_pi_div_two.mpr h1
  rcases lt_or_gt_of_ne hne with h | h
  · exact sideF_strictAntiOn hc h1 ⟨hθ0, h.le⟩ ⟨hp, le_rfl⟩ h
  · exact sideF_strictMonoOn hc h1 ⟨le_rfl, hq.le⟩ ⟨h.le, hθ1⟩ h

/-! ### Part (2) -/

/-- The algebraic identity of `prop:identity` (2). `P_l, P_r, S` stand for
`φ(x, |a_l|/2)`, `φ(1-x, |a_r|/2)`, `φ(y, |b|/2)`. -/
theorem identity_algebra (x y b Pl Pr S : ℝ) :
    Pl + Pr + S - Lstar =
      (Pl - (1 / 3 - x * y - b) - Fmin x) + (Pr - (1 / 3 - (1 - x) * y + b) - Fmin (1 - x))
        + (S - y) - (2 * Fmin (1 / 2) - Fmin x - Fmin (1 - x)) := by
  rw [← two_Fmin_half_add]; ring

theorem areas_sum (x y b : ℝ) :
    (1 / 3 - x * y - b) + (1 / 3 - (1 - x) * y + b) = 2 / 3 - y := by ring

/-- `F_min` is strictly concave on `[0,1]`. -/
theorem Fmin_strictConcaveOn : StrictConcaveOn ℝ (Icc (0:ℝ) 1) Fmin := by
  apply StrictAntiOn.strictConcaveOn_of_deriv (convex_Icc _ _) Fmin_continuous.continuousOn
  rw [interior_Icc]
  intro s hs t ht hst
  rw [deriv_Fmin, deriv_Fmin]
  apply Real.sqrt_lt_sqrt
  · nlinarith [ht.1, ht.2]
  · nlinarith [hs.1, ht.1, hst]

/-- `Θ(x) = 2 F_min(1/2) - F_min(x) - F_min(1-x)` (`prop:identity`). -/
noncomputable def Theta (x : ℝ) : ℝ := 2 * Fmin (1 / 2) - Fmin x - Fmin (1 - x)

/-- `Θ(x) > 0` for `x ∈ [0,1]`, `x ≠ 1/2`. -/
theorem Theta_pos {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1) (hne : x ≠ 1 / 2) : 0 < Theta x := by
  have h := Fmin_strictConcaveOn.2 (show x ∈ Icc (0:ℝ) 1 from ⟨h0, h1⟩)
    (show 1 - x ∈ Icc (0:ℝ) 1 from ⟨by linarith, by linarith⟩)
    (by intro e; apply hne; linarith) (show (0:ℝ) < 1 / 2 by norm_num)
    (show (0:ℝ) < 1 / 2 by norm_num) (by norm_num)
  simp only [smul_eq_mul] at h
  have e : 1 / 2 * x + 1 / 2 * (1 - x) = (1 / 2 : ℝ) := by ring
  rw [e] at h
  unfold Theta; linarith

/-- `Θ(x) ≥ 0` on `[0,1]`, with equality only at `x = 1/2` (where `Θ(1/2) = 0`). -/
theorem Theta_nonneg {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1) : 0 ≤ Theta x := by
  by_cases h : x = 1 / 2
  · subst h; unfold Theta; norm_num; linarith
  · exact (Theta_pos h0 h1 h).le

theorem Theta_eq_zero_iff {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1) : Theta x = 0 ↔ x = 1 / 2 := by
  constructor
  · intro h; by_contra hne; exact (Theta_pos h0 h1 hne).ne' h
  · rintro rfl; unfold Theta; norm_num; ring

end Sq3Proof
