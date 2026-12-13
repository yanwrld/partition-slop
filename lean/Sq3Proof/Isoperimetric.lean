import Mathlib

open MeasureTheory Set Complex AddCircle
open scoped Real

namespace Sq3Proof

noncomputable section

/-- Fourier coefficients on `[0,1]`. -/
def cf (f : ℝ → ℂ) (n : ℤ) : ℂ := AddCircle.fourierCoeffOn (zero_lt_one : (0:ℝ) < 1) f n

lemma cf_zero (f : ℝ → ℂ) : cf f 0 = ∫ x in (0:ℝ)..1, f x := by
  simp [cf, AddCircle.fourierCoeffOn_eq_integral]

lemma cf_deriv {f f' : ℝ → ℂ} (hf : ∀ t, HasDerivAt f (f' t) t) (hf' : Continuous f')
    (hper : f 1 = f 0) {n : ℤ} (hn : n ≠ 0) :
    cf f' n = 2 * π * Complex.I * n * cf f n := by
  have h := AddCircle.fourierCoeffOn_of_hasDerivAt (zero_lt_one : (0:ℝ) < 1) (f := f) (f' := f') hn
    (fun x _ => hf x) (hf'.intervalIntegrable _ _)
  have h2 : cf f n = 1 / (-2 * π * Complex.I * n) * (-(1 - 0) * cf f' n) := by
    simpa [cf, hper] using h
  have hn' : (n : ℂ) ≠ 0 := by exact_mod_cast hn
  rw [h2]
  field_simp [Real.pi_ne_zero, Complex.I_ne_zero]
  ring

lemma parseval_cf {f : ℝ → ℂ} (hf : Continuous f) :
    HasSum (fun n => ‖cf f n‖ ^ 2) (∫ x in (0:ℝ)..1, ‖f x‖ ^ 2) := by
  have hL2 : MemLp f 2 (volume.restrict (Ioc (0:ℝ) 1)) := by
    rw [memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable]
    exact ((hf.norm.pow 2).integrableOn_Icc (a := 0) (b := 1)).mono_set Ioc_subset_Icc_self
  simpa [cf] using AddCircle.hasSum_sq_fourierCoeffOn (zero_lt_one : (0:ℝ) < 1) hL2

/-- **Wirtinger's inequality** for C¹ functions on `[0,1]` with `f 0 = f 1` and mean zero. -/
theorem wirtinger {f f' : ℝ → ℂ} (hf : ∀ t, HasDerivAt f (f' t) t) (hf' : Continuous f')
    (hper : f 1 = f 0) (hmean : ∫ x in (0:ℝ)..1, f x = 0) :
    ∫ x in (0:ℝ)..1, ‖f x‖ ^ 2 ≤ (1 / (4 * π ^ 2)) * ∫ x in (0:ℝ)..1, ‖f' x‖ ^ 2 := by
  have hfc : Continuous f := continuous_iff_continuousAt.2 fun t => (hf t).continuousAt
  have h1 := parseval_cf hfc
  have h2 := (parseval_cf hf').mul_left (1 / (4 * π ^ 2))
  refine hasSum_le (fun n => ?_) h1 h2
  by_cases hn : n = 0
  · subst hn
    rw [cf_zero, hmean]; simp only [norm_zero]
    norm_num; positivity
  · rw [cf_deriv hf hf' hper hn, norm_mul, norm_mul]
    have hn1 : (1:ℝ) ≤ ‖(n:ℂ)‖ := by
      rw [Complex.norm_intCast]
      exact_mod_cast Int.one_le_abs hn
    have : ‖(2 * π * Complex.I : ℂ)‖ = 2 * π := by
      simp [abs_of_pos Real.pi_pos]
    rw [this]
    have hp := Real.pi_pos
    have h0 := norm_nonneg (cf f n)
    have : 0 ≤ ‖(n:ℂ)‖ := norm_nonneg _
    field_simp
    nlinarith [mul_nonneg h0 h0, mul_nonneg (mul_nonneg h0 h0) (sub_nonneg.2 hn1)]

/-- Signed area of the closed curve `z = x + i y` on `[0,1]`: `½ ∫ (x y' - y x')`. -/
def signedArea (z z' : ℝ → ℂ) : ℝ :=
  (1 / 2) * ∫ t in (0:ℝ)..1, ((z t).re * (z' t).im - (z t).im * (z' t).re)

lemma integral_im_deriv {z z' : ℝ → ℂ} (hz : ∀ t, HasDerivAt z (z' t) t) (hz' : Continuous z')
    (hper : z 1 = z 0) : ∫ t in (0:ℝ)..1, (z' t).im = 0 := by
  have h : ∀ t, HasDerivAt (fun s => (z s).im) (z' t).im t := fun t =>
    Complex.imCLM.hasFDerivAt.comp_hasDerivAt t (hz t)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => h t)
    ((Complex.continuous_im.comp hz').intervalIntegrable _ _), hper]
  simp

lemma integral_re_deriv {z z' : ℝ → ℂ} (hz : ∀ t, HasDerivAt z (z' t) t) (hz' : Continuous z')
    (hper : z 1 = z 0) : ∫ t in (0:ℝ)..1, (z' t).re = 0 := by
  have h : ∀ t, HasDerivAt (fun s => (z s).re) (z' t).re t := fun t =>
    Complex.reCLM.hasFDerivAt.comp_hasDerivAt t (hz t)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => h t)
    ((Complex.continuous_re.comp hz').intervalIntegrable _ _), hper]
  simp

/-- **Energy form of the isoperimetric inequality** for C¹ closed curves `z : ℝ → ℂ`
(`z 0 = z 1`): `4π · A ≤ ∫₀¹ |z'|²`. -/
theorem isoperimetric_energy {z z' : ℝ → ℂ} (hz : ∀ t, HasDerivAt z (z' t) t)
    (hz' : Continuous z') (hper : z 1 = z 0) :
    4 * π * signedArea z z' ≤ ∫ t in (0:ℝ)..1, ‖z' t‖ ^ 2 := by
  have hzc : Continuous z := continuous_iff_continuousAt.2 fun t => (hz t).continuousAt
  set m : ℂ := ∫ t in (0:ℝ)..1, z t with hm
  set w : ℝ → ℂ := fun t => z t - m with hw
  have hwd : ∀ t, HasDerivAt w (z' t) t := fun t => (hz t).sub_const m
  have hwc : Continuous w := hzc.sub continuous_const
  have hwmean : ∫ t in (0:ℝ)..1, w t = 0 := by
    simp only [hw]
    rw [intervalIntegral.integral_sub (hzc.intervalIntegrable _ _) intervalIntegrable_const]
    simp [hm]
  have hW := wirtinger hwd hz' (by simp [hw, hper]) hwmean
  -- pointwise inequality
  have hpt : ∀ t, 4 * π * ((w t).re * (z' t).im - (w t).im * (z' t).re)
      ≤ ‖z' t‖ ^ 2 + 4 * π ^ 2 * ‖w t‖ ^ 2 := by
    intro t
    have h0 := sq_nonneg ‖z' t - 2 * π * Complex.I * w t‖
    have : ‖z' t - 2 * π * Complex.I * w t‖ ^ 2
        = ‖z' t‖ ^ 2 + 4 * π ^ 2 * ‖w t‖ ^ 2
          - 4 * π * ((w t).re * (z' t).im - (w t).im * (z' t).re) := by
      simp only [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
        Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im, Complex.re_ofNat,
        Complex.im_ofNat, Complex.ofReal_re, Complex.ofReal_im]
      ring
    linarith
  have hz're : Continuous fun t => (z' t).re := Complex.continuous_re.comp hz'
  have hz'im : Continuous fun t => (z' t).im := Complex.continuous_im.comp hz'
  have hwre : Continuous fun t => (w t).re := Complex.continuous_re.comp hwc
  have hwim : Continuous fun t => (w t).im := Complex.continuous_im.comp hwc
  have hzre : Continuous fun t => (z t).re := Complex.continuous_re.comp hzc
  have hzim : Continuous fun t => (z t).im := Complex.continuous_im.comp hzc
  have hn1 : Continuous fun t => ‖z' t‖ ^ 2 := hz'.norm.pow 2
  have hn2 : Continuous fun t => ‖w t‖ ^ 2 := hwc.norm.pow 2
  have hF : Continuous fun t => 4 * π * ((w t).re * (z' t).im - (w t).im * (z' t).re) :=
    continuous_const.mul ((hwre.mul hz'im).sub (hwim.mul hz're))
  have hG : Continuous fun t => ‖z' t‖ ^ 2 + 4 * π ^ 2 * ‖w t‖ ^ 2 :=
    hn1.add (continuous_const.mul hn2)
  have hint := intervalIntegral.integral_mono_on (zero_le_one' ℝ)
    (hF.intervalIntegrable (μ := volume) 0 1) (hG.intervalIntegrable (μ := volume) 0 1) (fun t _ => hpt t)
  have hA : Continuous fun t => (w t).re * (z' t).im - (w t).im * (z' t).re :=
    (hwre.mul hz'im).sub (hwim.mul hz're)
  have hB : Continuous fun t => (z t).re * (z' t).im - (z t).im * (z' t).re :=
    (hzre.mul hz'im).sub (hzim.mul hz're)
  rw [intervalIntegral.integral_const_mul] at hint
  have hn3 : Continuous fun t => 4 * π ^ 2 * ‖w t‖ ^ 2 := continuous_const.mul hn2
  rw [intervalIntegral.integral_add (f := fun t => ‖z' t‖ ^ 2)
    (g := fun t => 4 * π ^ 2 * ‖w t‖ ^ 2) (hn1.intervalIntegrable (μ := volume) 0 1)
    (hn3.intervalIntegrable (μ := volume) 0 1),
    intervalIntegral.integral_const_mul] at hint
  -- area of w equals area of z
  have hIw : ∫ t in (0:ℝ)..1, ((w t).re * (z' t).im - (w t).im * (z' t).re)
      = ∫ t in (0:ℝ)..1, ((z t).re * (z' t).im - (z t).im * (z' t).re) := by
    have : ∀ t, (w t).re * (z' t).im - (w t).im * (z' t).re
        = ((z t).re * (z' t).im - (z t).im * (z' t).re)
          - (m.re * (z' t).im - m.im * (z' t).re) := by
      intro t; simp only [hw, Complex.sub_re, Complex.sub_im]; ring
    simp_rw [this]
    have hC : Continuous fun t => m.re * (z' t).im - m.im * (z' t).re :=
      (continuous_const.mul hz'im).sub (continuous_const.mul hz're)
    have hC0 : ∫ t in (0:ℝ)..1, (m.re * (z' t).im - m.im * (z' t).re) = 0 := by
      have e := intervalIntegral.integral_sub (μ := volume) (a := 0) (b := 1)
        (f := fun t => m.re * (z' t).im) (g := fun t => m.im * (z' t).re)
        ((continuous_const.mul hz'im).intervalIntegrable 0 1)
        ((continuous_const.mul hz're).intervalIntegrable 0 1)
      rw [e, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
        integral_im_deriv hz hz' hper, integral_re_deriv hz hz' hper]
      simp
    rw [intervalIntegral.integral_sub (f := fun t => (z t).re * (z' t).im - (z t).im * (z' t).re)
      (g := fun t => m.re * (z' t).im - m.im * (z' t).re)
      (hB.intervalIntegrable (μ := volume) 0 1) (hC.intervalIntegrable (μ := volume) 0 1), hC0]
    simp
  rw [hIw] at hint
  unfold signedArea
  have hp := Real.pi_pos
  have hE : 4 * π ^ 2 * ∫ t in (0:ℝ)..1, ‖w t‖ ^ 2 ≤ ∫ t in (0:ℝ)..1, ‖z' t‖ ^ 2 := by
    have := mul_le_mul_of_nonneg_left hW (by positivity : (0:ℝ) ≤ 4 * π ^ 2)
    have e : 4 * π ^ 2 * (1 / (4 * π ^ 2) * ∫ x in (0:ℝ)..1, ‖z' x‖ ^ 2)
        = ∫ x in (0:ℝ)..1, ‖z' x‖ ^ 2 := by field_simp
    linarith
  nlinarith

/-- **Isoperimetric inequality** for a C¹ closed curve `z : [0,1] → ℂ` parametrised with constant
speed `ℓ` (hence of length `ℓ`): `4π A ≤ ℓ²`. -/
theorem isoperimetric_const_speed {z z' : ℝ → ℂ} (hz : ∀ t, HasDerivAt z (z' t) t)
    (hz' : Continuous z') (hper : z 1 = z 0) {ℓ : ℝ} (hspeed : ∀ t, ‖z' t‖ = ℓ) :
    4 * π * signedArea z z' ≤ ℓ ^ 2 := by
  have := isoperimetric_energy hz hz' hper
  simpa [hspeed] using this

/-- Same, with `ℓ = ∫₀¹ |z'|` the length of the curve, assuming constant speed. -/
theorem isoperimetric_length {z z' : ℝ → ℂ} (hz : ∀ t, HasDerivAt z (z' t) t)
    (hz' : Continuous z') (hper : z 1 = z 0)
    (hspeed : ∀ t, ‖z' t‖ = ∫ s in (0:ℝ)..1, ‖z' s‖) :
    4 * π * signedArea z z' ≤ (∫ s in (0:ℝ)..1, ‖z' s‖) ^ 2 :=
  isoperimetric_const_speed hz hz' hper hspeed

/-- Absolute-value form: `4π |A| ≤ ℓ²` (apply the theorem to the complex conjugate curve). -/
theorem isoperimetric_const_speed_abs {z z' : ℝ → ℂ} (hz : ∀ t, HasDerivAt z (z' t) t)
    (hz' : Continuous z') (hper : z 1 = z 0) {ℓ : ℝ} (hspeed : ∀ t, ‖z' t‖ = ℓ) :
    4 * π * |signedArea z z'| ≤ ℓ ^ 2 := by
  have h1 := isoperimetric_const_speed hz hz' hper hspeed
  have hz2 : ∀ t, HasDerivAt (fun s => (starRingEnd ℂ) (z s)) ((starRingEnd ℂ) (z' t)) t :=
    fun t => (Complex.conjCLE.hasFDerivAt.comp_hasDerivAt t (hz t))
  have h2 := isoperimetric_const_speed (z := fun s => (starRingEnd ℂ) (z s))
    (z' := fun s => (starRingEnd ℂ) (z' s)) hz2 (Complex.continuous_conj.comp hz')
    (by simp [hper]) (ℓ := ℓ) (fun t => by simpa using hspeed t)
  have e : signedArea (fun s => (starRingEnd ℂ) (z s)) (fun s => (starRingEnd ℂ) (z' s))
      = - signedArea z z' := by
    unfold signedArea
    rw [← mul_neg, ← intervalIntegral.integral_neg]
    congr 2
    ext t; simp; ring
  rw [e] at h2
  have hp := Real.pi_pos
  rcases abs_cases (signedArea z z') with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h] <;> nlinarith

end

end Sq3Proof
