import Sq3Proof.Isoperimetric
import Sq3Proof.MainCase

open MeasureTheory Set Complex AddCircle
open scoped Real Interval

namespace Sq3Proof

noncomputable section

lemma cf_eq_integral (f : ℝ → ℂ) (n : ℤ) :
    cf f n = ∫ x in (0:ℝ)..1, Complex.exp (-(2 * π * Complex.I * n * x)) * f x := by
  simp only [cf, AddCircle.fourierCoeffOn_eq_integral, sub_zero, div_one, one_div, inv_one,
    one_smul, smul_eq_mul]
  refine intervalIntegral.integral_congr fun x _ => ?_
  simp only [AddCircle.fourier_coe_apply]
  congr 2
  push_cast
  ring

/-- Integration by parts on one piece. -/
lemma piece_ftc {z u : ℝ → ℂ} {a b : ℝ} (hab : a ≤ b) (hz : Continuous z) (hu : Continuous u)
    (hd : ∀ t ∈ Ioo a b, HasDerivAt z (u t) t) (n : ℤ) :
    ∫ x in a..b, Complex.exp (-(2 * π * Complex.I * n * x)) * u x
      = Complex.exp (-(2 * π * Complex.I * n * b)) * z b
        - Complex.exp (-(2 * π * Complex.I * n * a)) * z a
        + 2 * π * Complex.I * n * ∫ x in a..b, Complex.exp (-(2 * π * Complex.I * n * x)) * z x := by
  have he : ∀ x : ℝ, HasDerivAt (fun x : ℝ => Complex.exp (-(2 * π * Complex.I * n * x)))
      (Complex.exp (-(2 * π * Complex.I * n * x)) * (-(2 * π * Complex.I * n))) x := by
    intro x
    have h1 : HasDerivAt (fun x : ℝ => (x : ℂ)) 1 x := (hasDerivAt_id x).ofReal_comp
    have h2 := ((h1.const_mul (2 * π * Complex.I * n)).neg).cexp
    simpa using h2
  have hecont : Continuous fun x : ℝ => Complex.exp (-(2 * π * Complex.I * n * x)) := by fun_prop
  have hG := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (a := a) (b := b)
    (f := fun x => Complex.exp (-(2 * π * Complex.I * n * x)) * z x)
    (f' := fun x => Complex.exp (-(2 * π * Complex.I * n * x)) * (u x - 2 * π * Complex.I * n * z x))
    hab (by fun_prop)
    (fun x hx => by
      have := (he x).mul (hd x hx)
      convert this using 1
      ring)
    ((by fun_prop : Continuous fun x : ℝ => Complex.exp (-(2 * π * Complex.I * n * x)) *
      (u x - 2 * π * Complex.I * n * z x)).intervalIntegrable _ _)
  have hsplit : ∫ x in a..b, Complex.exp (-(2 * π * Complex.I * n * x)) * (u x - 2 * π * Complex.I * n * z x)
      = (∫ x in a..b, Complex.exp (-(2 * π * Complex.I * n * x)) * u x)
        - 2 * π * Complex.I * n * ∫ x in a..b, Complex.exp (-(2 * π * Complex.I * n * x)) * z x := by
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_sub
      ((by fun_prop : Continuous fun x : ℝ => Complex.exp (-(2 * π * Complex.I * n * x)) * u x).intervalIntegrable _ _)
      ((by fun_prop : Continuous fun x : ℝ => 2 * π * Complex.I * n * (Complex.exp (-(2 * π * Complex.I * n * x)) * z x)).intervalIntegrable _ _)]
    refine intervalIntegral.integral_congr fun x _ => ?_
    ring
  rw [hsplit] at hG
  linear_combination hG

/-- Fourier coefficients of a piecewise-`C¹` closed curve. -/
lemma cf_deriv_pw {z u v : ℝ → ℂ} {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (hz : Continuous z)
    (hu : Continuous u) (hv : Continuous v)
    (hzu : ∀ t ∈ Ioo 0 s, HasDerivAt z (u t) t) (hzv : ∀ t ∈ Ioo s 1, HasDerivAt z (v t) t)
    (hper : z 1 = z 0) {n : ℤ} :
    cf (fun t => if t ≤ s then u t else v t) n = 2 * π * Complex.I * n * cf z n := by
  rw [cf_eq_integral, cf_eq_integral]
  have hI : ∀ (f : ℝ → ℂ), Continuous f → ∀ a b : ℝ,
      IntervalIntegrable (fun x : ℝ => Complex.exp (-(2 * π * Complex.I * n * x)) * f x) volume a b :=
    fun f hf a b => (by fun_prop : Continuous fun x : ℝ => Complex.exp (-(2 * π * Complex.I * n * x)) * f x).intervalIntegrable _ _
  have h1 : ∀ x ∈ Ι (0:ℝ) s, Complex.exp (-(2 * π * Complex.I * n * x)) *
        (if x ≤ s then u x else v x) = Complex.exp (-(2 * π * Complex.I * n * x)) * u x := by
    intro x hx
    rw [Set.uIoc_of_le hs0] at hx
    simp [hx.2]
  have h2 : ∀ x ∈ Ι s (1:ℝ), Complex.exp (-(2 * π * Complex.I * n * x)) *
        (if x ≤ s then u x else v x) = Complex.exp (-(2 * π * Complex.I * n * x)) * v x := by
    intro x hx
    rw [Set.uIoc_of_le hs1] at hx
    simp [not_le.2 hx.1]
  have hF1 : IntervalIntegrable (fun x : ℝ => Complex.exp (-(2 * π * Complex.I * n * x)) *
      (if x ≤ s then u x else v x)) volume 0 s :=
    (hI u hu 0 s).congr (fun x hx => (h1 x hx).symm)
  have hF2 : IntervalIntegrable (fun x : ℝ => Complex.exp (-(2 * π * Complex.I * n * x)) *
      (if x ≤ s then u x else v x)) volume s 1 :=
    (hI v hv s 1).congr (fun x hx => (h2 x hx).symm)
  rw [← intervalIntegral.integral_add_adjacent_intervals hF1 hF2,
    intervalIntegral.integral_congr_ae (ae_of_all _ h1), intervalIntegral.integral_congr_ae (ae_of_all _ h2),
    piece_ftc hs0 hz hu hzu n, piece_ftc hs1 hz hv hzv n,
    ← intervalIntegral.integral_add_adjacent_intervals (hI z hz 0 s) (hI z hz s 1)]
  have e1 : Complex.exp (-(2 * π * Complex.I * n * (1:ℝ))) = 1 := by
    rw [show -(2 * π * Complex.I * n * ((1:ℝ):ℂ)) = (-n : ℤ) * (2 * π * Complex.I) by push_cast; ring]
    exact Complex.exp_int_mul_two_pi_mul_I _
  rw [e1, hper]
  simp
  ring

lemma parseval_cf' {f : ℝ → ℂ} (hL2 : MemLp f 2 (volume.restrict (Ioc (0:ℝ) 1))) :
    HasSum (fun n => ‖cf f n‖ ^ 2) (∫ x in (0:ℝ)..1, ‖f x‖ ^ 2) := by
  simpa [cf] using AddCircle.hasSum_sq_fourierCoeffOn (zero_lt_one : (0:ℝ) < 1) hL2

lemma memLp_of_continuous {f : ℝ → ℂ} (hf : Continuous f) :
    MemLp f 2 (volume.restrict (Ioc (0:ℝ) 1)) := by
  rw [memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable]
  exact ((hf.norm.pow 2).integrableOn_Icc (a := 0) (b := 1)).mono_set Ioc_subset_Icc_self

lemma memLp_pw {u v : ℝ → ℂ} (s : ℝ) (hu : Continuous u) (hv : Continuous v) :
    MemLp (fun t => if t ≤ s then u t else v t) 2 (volume.restrict (Ioc (0:ℝ) 1)) := by
  obtain ⟨C1, hC1⟩ := (isCompact_Icc (a := (0:ℝ)) (b := 1)).exists_bound_of_continuousOn hu.continuousOn
  obtain ⟨C2, hC2⟩ := (isCompact_Icc (a := (0:ℝ)) (b := 1)).exists_bound_of_continuousOn hv.continuousOn
  refine MemLp.of_bound (C := max C1 C2) ?_ ?_
  · exact (Measurable.ite measurableSet_Iic hu.measurable hv.measurable).aestronglyMeasurable
  · refine (ae_restrict_iff' measurableSet_Ioc).2 (ae_of_all _ fun x hx => ?_)
    by_cases h : x ≤ s
    · simp only [h, if_true]; exact (hC1 x (Ioc_subset_Icc_self hx)).trans (le_max_left _ _)
    · simp only [h, if_false]; exact (hC2 x (Ioc_subset_Icc_self hx)).trans (le_max_right _ _)

/-- Wirtinger's inequality from the Fourier relation `cf f' n = 2πi n cf f n`. -/
theorem wirtinger_gen {f f' : ℝ → ℂ} (hf : MemLp f 2 (volume.restrict (Ioc (0:ℝ) 1)))
    (hf' : MemLp f' 2 (volume.restrict (Ioc (0:ℝ) 1)))
    (hrel : ∀ n : ℤ, cf f' n = 2 * π * Complex.I * n * cf f n)
    (hmean : ∫ x in (0:ℝ)..1, f x = 0) :
    ∫ x in (0:ℝ)..1, ‖f x‖ ^ 2 ≤ (1 / (4 * π ^ 2)) * ∫ x in (0:ℝ)..1, ‖f' x‖ ^ 2 := by
  have h1 := parseval_cf' hf
  have h2 := (parseval_cf' hf').mul_left (1 / (4 * π ^ 2))
  refine hasSum_le (fun n => ?_) h1 h2
  by_cases hn : n = 0
  · subst hn
    rw [cf_zero, hmean]; simp only [norm_zero]
    norm_num; positivity
  · rw [hrel n, norm_mul, norm_mul]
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

lemma pw_split {a b : ℝ → ℝ} {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (ha : Continuous a)
    (hb : Continuous b) :
    ∫ x in (0:ℝ)..1, (if x ≤ s then a x else b x)
      = (∫ x in (0:ℝ)..s, a x) + ∫ x in s..1, b x := by
  have h1 : ∀ x ∈ Ι (0:ℝ) s, (if x ≤ s then a x else b x) = a x := by
    intro x hx
    rw [Set.uIoc_of_le hs0] at hx
    simp [hx.2]
  have h2 : ∀ x ∈ Ι s (1:ℝ), (if x ≤ s then a x else b x) = b x := by
    intro x hx
    rw [Set.uIoc_of_le hs1] at hx
    simp [not_le.2 hx.1]
  have hF1 : IntervalIntegrable (fun x : ℝ => (if x ≤ s then a x else b x)) volume 0 s :=
    (ha.intervalIntegrable _ _).congr (fun x hx => (h1 x hx).symm)
  have hF2 : IntervalIntegrable (fun x : ℝ => (if x ≤ s then a x else b x)) volume s 1 :=
    (hb.intervalIntegrable _ _).congr (fun x hx => (h2 x hx).symm)
  rw [← intervalIntegral.integral_add_adjacent_intervals hF1 hF2,
    intervalIntegral.integral_congr_ae (ae_of_all _ h1),
    intervalIntegral.integral_congr_ae (ae_of_all _ h2)]

lemma integral_im_piece {z u : ℝ → ℂ} {a b : ℝ} (hab : a ≤ b) (hz : Continuous z)
    (hu : Continuous u) (hd : ∀ t ∈ Ioo a b, HasDerivAt z (u t) t) :
    ∫ t in a..b, (u t).im = (z b).im - (z a).im := by
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab
    (Complex.continuous_im.comp hz).continuousOn
    (fun t ht => Complex.imCLM.hasFDerivAt.comp_hasDerivAt t (hd t ht))
    ((Complex.continuous_im.comp hu).intervalIntegrable _ _)

lemma integral_re_piece {z u : ℝ → ℂ} {a b : ℝ} (hab : a ≤ b) (hz : Continuous z)
    (hu : Continuous u) (hd : ∀ t ∈ Ioo a b, HasDerivAt z (u t) t) :
    ∫ t in a..b, (u t).re = (z b).re - (z a).re := by
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab
    (Complex.continuous_re.comp hz).continuousOn
    (fun t ht => Complex.reCLM.hasFDerivAt.comp_hasDerivAt t (hd t ht))
    ((Complex.continuous_re.comp hu).intervalIntegrable _ _)

lemma defect_piece {w u : ℝ → ℂ} (hw : Continuous w) (hu : Continuous u) (a b : ℝ) :
    ∫ x in a..b, ‖u x - 2 * π * Complex.I * w x‖ ^ 2
      = (∫ x in a..b, ‖u x‖ ^ 2) + 4 * π ^ 2 * (∫ x in a..b, ‖w x‖ ^ 2)
        - 4 * π * ∫ x in a..b, ((w x).re * (u x).im - (w x).im * (u x).re) := by
  have hpt : ∀ x, ‖u x - 2 * π * Complex.I * w x‖ ^ 2
      = ‖u x‖ ^ 2 + 4 * π ^ 2 * ‖w x‖ ^ 2
        - 4 * π * ((w x).re * (u x).im - (w x).im * (u x).re) := by
    intro x
    simp only [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
      Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im, Complex.re_ofNat,
      Complex.im_ofNat, Complex.ofReal_re, Complex.ofReal_im]
    ring
  simp_rw [hpt]
  have c1 : Continuous fun x => ‖u x‖ ^ 2 := hu.norm.pow 2
  have c2 : Continuous fun x => 4 * π ^ 2 * ‖w x‖ ^ 2 := continuous_const.mul (hw.norm.pow 2)
  have c3 : Continuous fun x => 4 * π * ((w x).re * (u x).im - (w x).im * (u x).re) :=
    continuous_const.mul (((Complex.continuous_re.comp hw).mul (Complex.continuous_im.comp hu)).sub
      ((Complex.continuous_im.comp hw).mul (Complex.continuous_re.comp hu)))
  rw [intervalIntegral.integral_sub
    (f := fun x => ‖u x‖ ^ 2 + 4 * π ^ 2 * ‖w x‖ ^ 2)
    (g := fun x => 4 * π * ((w x).re * (u x).im - (w x).im * (u x).re))
    ((c1.add c2).intervalIntegrable _ _) (c3.intervalIntegrable _ _),
    intervalIntegral.integral_add (f := fun x => ‖u x‖ ^ 2) (g := fun x => 4 * π ^ 2 * ‖w x‖ ^ 2)
      (c1.intervalIntegrable _ _) (c2.intervalIntegrable _ _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]

/-- Signed area of a piecewise-`C¹` curve with one break point `s`. -/
def pwArea (z u v : ℝ → ℂ) (s : ℝ) : ℝ :=
  (1 / 2) * ((∫ t in (0:ℝ)..s, ((z t).re * (u t).im - (z t).im * (u t).re))
    + ∫ t in s..1, ((z t).re * (v t).im - (z t).im * (v t).re))

/-- Energy of a piecewise-`C¹` curve with one break point `s`. -/
def pwEnergy (u v : ℝ → ℂ) (s : ℝ) : ℝ :=
  (∫ t in (0:ℝ)..s, ‖u t‖ ^ 2) + ∫ t in s..1, ‖v t‖ ^ 2

/-- **Isoperimetric inequality with defect for piecewise-`C¹` closed curves** (one break point
`s ∈ [0,1]`): `z` continuous, `z' = u` on `(0,s)`, `z' = v` on `(s,1)`, `z 1 = z 0`. With
`m = ∫₀¹ z` the centre of mass,
`4π A + ½ ∫ |z' - 2πi (z - m)|² ≤ ∫ |z'|²`. -/
theorem isoperimetric_pw {z u v : ℝ → ℂ} {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1)
    (hz : Continuous z) (hu : Continuous u) (hv : Continuous v)
    (hzu : ∀ t ∈ Ioo 0 s, HasDerivAt z (u t) t) (hzv : ∀ t ∈ Ioo s 1, HasDerivAt z (v t) t)
    (hper : z 1 = z 0) :
    4 * π * pwArea z u v s
      + (1 / 2) * ((∫ t in (0:ℝ)..s, ‖u t - 2 * π * Complex.I * (z t - ∫ r in (0:ℝ)..1, z r)‖ ^ 2)
        + ∫ t in s..1, ‖v t - 2 * π * Complex.I * (z t - ∫ r in (0:ℝ)..1, z r)‖ ^ 2)
      ≤ pwEnergy u v s := by
  set m : ℂ := ∫ r in (0:ℝ)..1, z r with hm
  set w : ℝ → ℂ := fun t => z t - m with hw
  have hwc : Continuous w := hz.sub continuous_const
  have hwu : ∀ t ∈ Ioo 0 s, HasDerivAt w (u t) t := fun t ht => (hzu t ht).sub_const m
  have hwv : ∀ t ∈ Ioo s 1, HasDerivAt w (v t) t := fun t ht => (hzv t ht).sub_const m
  have hwper : w 1 = w 0 := by simp [hw, hper]
  have hwmean : ∫ x in (0:ℝ)..1, w x = 0 := by
    simp only [hw]
    rw [intervalIntegral.integral_sub (hz.intervalIntegrable _ _) intervalIntegrable_const]
    simp [hm]
  have hrel := fun n : ℤ => cf_deriv_pw hs0 hs1 hwc hu hv hwu hwv hwper (n := n)
  have hW := wirtinger_gen (memLp_of_continuous hwc) (memLp_pw s hu hv) hrel hwmean
  have hE : ∫ x in (0:ℝ)..1, ‖(if x ≤ s then u x else v x)‖ ^ 2 = pwEnergy u v s := by
    have : (fun x : ℝ => ‖(if x ≤ s then u x else v x)‖ ^ 2)
        = fun x => if x ≤ s then ‖u x‖ ^ 2 else ‖v x‖ ^ 2 := by
      ext x; split_ifs <;> rfl
    rw [this, pw_split (a := fun x => ‖u x‖ ^ 2) (b := fun x => ‖v x‖ ^ 2) hs0 hs1
      (hu.norm.pow 2) (hv.norm.pow 2)]
    rfl
  have hWs : ∫ x in (0:ℝ)..1, ‖w x‖ ^ 2
      = (∫ x in (0:ℝ)..s, ‖w x‖ ^ 2) + ∫ x in s..1, ‖w x‖ ^ 2 :=
    (intervalIntegral.integral_add_adjacent_intervals ((hwc.norm.pow 2).intervalIntegrable _ _)
      ((hwc.norm.pow 2).intervalIntegrable _ _)).symm
  rw [hE, hWs] at hW
  have d1 := defect_piece hwc hu 0 s
  have d2 := defect_piece hwc hv s 1
  -- cross terms
  have hre := Complex.continuous_re
  have him := Complex.continuous_im
  have cu : ∀ (p : ℝ → ℂ), Continuous p → ∀ a b : ℝ, ∫ x in a..b, ((w x).re * (p x).im - (w x).im * (p x).re)
      = (∫ x in a..b, ((z x).re * (p x).im - (z x).im * (p x).re))
        - (m.re * (∫ x in a..b, (p x).im) - m.im * ∫ x in a..b, (p x).re) := by
    intro p hp a b
    have e : ∀ x, (w x).re * (p x).im - (w x).im * (p x).re
        = ((z x).re * (p x).im - (z x).im * (p x).re)
          - (m.re * (p x).im - m.im * (p x).re) := by
      intro x; simp only [hw, Complex.sub_re, Complex.sub_im]; ring
    simp_rw [e]
    have c1 : Continuous fun x => (z x).re * (p x).im - (z x).im * (p x).re :=
      ((hre.comp hz).mul (him.comp hp)).sub ((him.comp hz).mul (hre.comp hp))
    have c2 : Continuous fun x => m.re * (p x).im := continuous_const.mul (him.comp hp)
    have c3 : Continuous fun x => m.im * (p x).re := continuous_const.mul (hre.comp hp)
    rw [intervalIntegral.integral_sub (f := fun x => (z x).re * (p x).im - (z x).im * (p x).re)
      (g := fun x => m.re * (p x).im - m.im * (p x).re)
      (c1.intervalIntegrable _ _) ((c2.sub c3).intervalIntegrable _ _),
      intervalIntegral.integral_sub (f := fun x => m.re * (p x).im) (g := fun x => m.im * (p x).re)
        (c2.intervalIntegrable _ _) (c3.intervalIntegrable _ _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  rw [cu u hu] at d1
  rw [cu v hv] at d2
  have i1 := integral_im_piece hs0 hz hu hzu
  have i2 := integral_im_piece hs1 hz hv hzv
  have r1 := integral_re_piece hs0 hz hu hzu
  have r2 := integral_re_piece hs1 hz hv hzv
  have hp := Real.pi_pos
  have hW' : 4 * π ^ 2 * ((∫ x in (0:ℝ)..s, ‖w x‖ ^ 2) + ∫ x in s..1, ‖w x‖ ^ 2)
      ≤ pwEnergy u v s := by
    have := mul_le_mul_of_nonneg_left hW (by positivity : (0:ℝ) ≤ 4 * π ^ 2)
    have e : 4 * π ^ 2 * (1 / (4 * π ^ 2) * pwEnergy u v s) = pwEnergy u v s := by field_simp
    linarith
  have hz1 : (z 1).im = (z 0).im := by rw [hper]
  have hz1' : (z 1).re = (z 0).re := by rw [hper]
  unfold pwArea
  unfold pwEnergy at hW' ⊢
  simp only [hw] at d1 d2 ⊢
  have key : m.re * (∫ x in (0:ℝ)..s, (u x).im) - m.im * (∫ x in (0:ℝ)..s, (u x).re)
      + (m.re * (∫ x in s..1, (v x).im) - m.im * (∫ x in s..1, (v x).re)) = 0 := by
    rw [i1, i2, r1, r2]; rw [hz1, hz1']; ring
  nlinarith [key]

lemma zero_of_integral_nonneg {g : ℝ → ℝ} (hg : Continuous g) (hnn : ∀ t, 0 ≤ g t)
    (h : ∫ t in (0:ℝ)..1, g t ≤ 0) : ∀ t ∈ Icc (0:ℝ) 1, g t = 0 := by
  have hio : ∀ t ∈ Ioo (0:ℝ) 1, g t = 0 := by
    intro t ht
    by_contra hne
    have hpos : 0 < ∫ t in (0:ℝ)..1, g t := by
      rw [intervalIntegral.integral_pos_iff_support_of_nonneg_ae (ae_of_all _ hnn)
        (hg.intervalIntegrable _ _)]
      have hopen : IsOpen (Function.support g ∩ Ioo (0:ℝ) 1) :=
        (isOpen_ne_fun hg continuous_const : IsOpen {x | g x ≠ 0}).inter isOpen_Ioo
      have hne' : (Function.support g ∩ Ioo (0:ℝ) 1).Nonempty := ⟨t, hne, ht⟩
      have := hopen.measure_pos volume hne'
      refine ⟨zero_lt_one, lt_of_lt_of_le this (measure_mono ?_)⟩
      rintro x ⟨h1, h2⟩
      exact ⟨h1, by simpa [Set.uIoc_of_le zero_le_one] using And.intro h2.1 h2.2.le⟩
    linarith
  intro t ht
  have hcl : IsClosed {t : ℝ | g t = 0} := isClosed_eq hg continuous_const
  have : closure (Ioo (0:ℝ) 1) ⊆ {t : ℝ | g t = 0} := closure_minimal hio hcl
  rw [closure_Ioo (zero_ne_one)] at this
  exact this ht

/-- **Equality case of the isoperimetric inequality (energy form).** If a `C¹` closed curve has
`4π A = ∫₀¹ |z'|²`, then `z t = m + c e^{2πit}` on `[0,1]`: a circle traversed once. -/
theorem isoperimetric_energy_eq {z z' : ℝ → ℂ} (hz : ∀ t, HasDerivAt z (z' t) t)
    (hz' : Continuous z') (hper : z 1 = z 0)
    (heq : 4 * π * signedArea z z' = ∫ t in (0:ℝ)..1, ‖z' t‖ ^ 2) :
    ∃ m c : ℂ, ∀ t ∈ Icc (0:ℝ) 1, z t = m + c * Complex.exp (2 * π * Complex.I * t) := by
  have hzc : Continuous z := continuous_iff_continuousAt.2 fun t => (hz t).continuousAt
  have h := isoperimetric_pw (z := z) (u := z') (v := z') (s := 1) zero_le_one le_rfl hzc hz' hz'
    (fun t _ => hz t) (fun t _ => hz t) hper
  set m : ℂ := ∫ r in (0:ℝ)..1, z r with hm
  have hA : pwArea z z' z' 1 = signedArea z z' := by
    unfold pwArea signedArea; simp
  have hE : pwEnergy z' z' 1 = ∫ t in (0:ℝ)..1, ‖z' t‖ ^ 2 := by
    unfold pwEnergy; simp
  rw [hA, hE, heq] at h
  simp only [intervalIntegral.integral_same, add_zero] at h
  have hg : Continuous fun t => ‖z' t - 2 * π * Complex.I * (z t - m)‖ ^ 2 := by fun_prop
  have h0 := zero_of_integral_nonneg hg (fun t => by positivity) (by linarith)
  have h1 : ∀ t ∈ Icc (0:ℝ) 1, z' t = 2 * π * Complex.I * (z t - m) := by
    intro t ht
    have := h0 t ht
    have := pow_eq_zero_iff (two_ne_zero) |>.1 this
    exact sub_eq_zero.1 (norm_eq_zero.1 this)
  refine ⟨m, z 0 - m, ?_⟩
  -- the function g t = (z t - m) e^{-2πit} is constant on [0,1]
  set g : ℝ → ℂ := fun t => (z t - m) * Complex.exp (-(2 * π * Complex.I * t)) with hg0
  have hgd : ∀ t ∈ Icc (0:ℝ) 1, HasDerivAt g 0 t := by
    intro t ht
    have h1' : HasDerivAt (fun x : ℝ => (x : ℂ)) 1 t := (hasDerivAt_id t).ofReal_comp
    have he := ((h1'.const_mul (2 * π * Complex.I)).neg).cexp
    have := ((hz t).sub_const m).mul he
    convert this using 1
    rw [h1 t ht]; ring
  have hconst := constant_of_has_deriv_right_zero (f := g) (a := 0) (b := 1)
    (by
      have : Continuous g := by simp only [hg0]; fun_prop
      exact this.continuousOn)
    (fun x hx => (hgd x ⟨hx.1, hx.2.le⟩).hasDerivWithinAt)
  intro t ht
  have := hconst t ht
  simp only [hg0, Complex.ofReal_zero, mul_zero, neg_zero, Complex.exp_zero, mul_one] at this
  have hex : Complex.exp (2 * π * Complex.I * t) * Complex.exp (-(2 * π * Complex.I * t)) = 1 := by
    rw [← Complex.exp_add]; simp
  calc z t = m + (z t - m) * Complex.exp (-(2 * π * Complex.I * t))
          * Complex.exp (2 * π * Complex.I * t) := by
        rw [mul_assoc, mul_comm (Complex.exp (-(2 * π * Complex.I * t))), hex]; ring
    _ = _ := by rw [this]

/-- `4π A ≤ E` for piecewise-`C¹` closed curves with one break point. -/
theorem isoperimetric_pw_le {z u v : ℝ → ℂ} {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1)
    (hz : Continuous z) (hu : Continuous u) (hv : Continuous v)
    (hzu : ∀ t ∈ Ioo 0 s, HasDerivAt z (u t) t) (hzv : ∀ t ∈ Ioo s 1, HasDerivAt z (v t) t)
    (hper : z 1 = z 0) :
    4 * π * pwArea z u v s ≤ pwEnergy u v s := by
  have h := isoperimetric_pw hs0 hs1 hz hu hv hzu hzv hper
  have n1 : 0 ≤ ∫ t in (0:ℝ)..s, ‖u t - 2 * π * Complex.I * (z t - ∫ r in (0:ℝ)..1, z r)‖ ^ 2 :=
    intervalIntegral.integral_nonneg hs0 (fun _ _ => by positivity)
  have n2 : 0 ≤ ∫ t in s..1, ‖v t - 2 * π * Complex.I * (z t - ∫ r in (0:ℝ)..1, z r)‖ ^ 2 :=
    intervalIntegral.integral_nonneg hs1 (fun _ _ => by positivity)
  linarith

/-- **Concatenation with defect.** Same hypotheses as `concat_isoperimetric`, but keeping the defect term
`½ ∫ |z' - 2πi(z - m)|²` of `isoperimetric_pw` (for some centre `m`); used for the equality cases. -/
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

/-- **Concatenation.** A `C¹` arc `γ` of constant speed `ℓ` on `[0,1]` followed by a `C¹` arc `C`
of constant speed `μ` that runs from `γ 1` back to `γ 0` is a closed curve of length `ℓ + μ`
(piecewise `C¹`, parametrised with constant speed after the change of variable `s = ℓ/(ℓ+μ)`);
the signed area is additive and the isoperimetric inequality holds. -/
theorem concat_isoperimetric {γ γ' C C' : ℝ → ℂ} {ℓ μ : ℝ}
    (hγ : ∀ t, HasDerivAt γ (γ' t) t) (hγ' : Continuous γ')
    (hC : ∀ t, HasDerivAt C (C' t) t) (hC' : Continuous C')
    (hjoin : C 0 = γ 1) (hclose : C 1 = γ 0) (hℓ : 0 < ℓ) (hμ : 0 < μ)
    (hsγ : ∀ t ∈ Icc (0:ℝ) 1, ‖γ' t‖ = ℓ) (hsC : ∀ t ∈ Icc (0:ℝ) 1, ‖C' t‖ = μ) :
    4 * π * (signedArea γ γ' + (1 / 2) * ∫ t in (0:ℝ)..1,
        ((C t).re * (C' t).im - (C t).im * (C' t).re)) ≤ (ℓ + μ) ^ 2 := by
  obtain ⟨m, key⟩ := concat_defect hγ hγ' hC hC' hjoin hclose hℓ hμ hsγ hsC
  have hs0 : 0 < ℓ / (ℓ + μ) := div_pos hℓ (by linarith)
  have hn : 0 ≤ ∫ r in (0:ℝ)..1,
      ‖(1 / (ℓ / (ℓ + μ))) • γ' r - 2 * π * Complex.I * (γ r - m)‖ ^ 2 :=
    intervalIntegral.integral_nonneg zero_le_one (fun _ _ => by positivity)
  nlinarith [mul_nonneg hs0.le hn]


/-! ### Circular arcs in real coordinates -/

/-- The arc `r ↦ o + R e^{iσ r}` with `o = (p,q)`, `R = (a,b)`, written in real coordinates. -/
def arcC (p q a b σ : ℝ) (r : ℝ) : ℂ :=
  ((p + a * Real.cos (σ * r) - b * Real.sin (σ * r) : ℝ) : ℂ)
    + ((q + a * Real.sin (σ * r) + b * Real.cos (σ * r) : ℝ) : ℂ) * Complex.I

/-- Its derivative. -/
def arcC' (a b σ : ℝ) (r : ℝ) : ℂ :=
  ((-σ * (a * Real.sin (σ * r) + b * Real.cos (σ * r)) : ℝ) : ℂ)
    + ((σ * (a * Real.cos (σ * r) - b * Real.sin (σ * r)) : ℝ) : ℂ) * Complex.I

lemma arcC_re (p q a b σ r : ℝ) :
    (arcC p q a b σ r).re = p + a * Real.cos (σ * r) - b * Real.sin (σ * r) := by
  simp only [arcC, Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    Complex.I_re, Complex.I_im]; ring

lemma arcC_im (p q a b σ r : ℝ) :
    (arcC p q a b σ r).im = q + a * Real.sin (σ * r) + b * Real.cos (σ * r) := by
  simp only [arcC, Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.I_re, Complex.I_im]; ring

lemma arcC'_re (a b σ r : ℝ) :
    (arcC' a b σ r).re = -σ * (a * Real.sin (σ * r) + b * Real.cos (σ * r)) := by
  simp only [arcC', Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    Complex.I_re, Complex.I_im]; ring

lemma arcC'_im (a b σ r : ℝ) :
    (arcC' a b σ r).im = σ * (a * Real.cos (σ * r) - b * Real.sin (σ * r)) := by
  simp only [arcC', Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.I_re, Complex.I_im]; ring

lemma hasDerivAt_arcC (p q a b σ : ℝ) (r : ℝ) :
    HasDerivAt (arcC p q a b σ) (arcC' a b σ r) r := by
  have hin : HasDerivAt (fun r : ℝ => σ * r) σ r := by simpa using (hasDerivAt_id r).const_mul σ
  have hc := (Real.hasDerivAt_cos (σ * r)).comp r hin
  have hs := (Real.hasDerivAt_sin (σ * r)).comp r hin
  have hx : HasDerivAt (fun r : ℝ => p + a * Real.cos (σ * r) - b * Real.sin (σ * r))
      (-σ * (a * Real.sin (σ * r) + b * Real.cos (σ * r))) r := by
    have := ((hc.const_mul a).const_add p).sub (hs.const_mul b)
    refine HasDerivAt.congr_deriv this ?_
    ring
  have hy : HasDerivAt (fun r : ℝ => q + a * Real.sin (σ * r) + b * Real.cos (σ * r))
      (σ * (a * Real.cos (σ * r) - b * Real.sin (σ * r))) r := by
    have := ((hs.const_mul a).const_add q).add (hc.const_mul b)
    refine HasDerivAt.congr_deriv this ?_
    ring
  exact hx.ofReal_comp.add (hy.ofReal_comp.mul_const Complex.I)

lemma continuous_arcC' (a b σ : ℝ) : Continuous (arcC' a b σ) := by
  unfold arcC'; fun_prop

lemma norm_arcC' {a b σ ρ : ℝ} (hσ : 0 ≤ σ) (hρ : 0 ≤ ρ) (hab : a ^ 2 + b ^ 2 = ρ ^ 2) (r : ℝ) :
    ‖arcC' a b σ r‖ = σ * ρ := by
  have h1 : ‖arcC' a b σ r‖ ^ 2 = (σ * ρ) ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply, arcC'_re, arcC'_im]
    have := Real.sin_sq_add_cos_sq (σ * r)
    have e : (-σ * (a * Real.sin (σ * r) + b * Real.cos (σ * r))) *
        (-σ * (a * Real.sin (σ * r) + b * Real.cos (σ * r)))
        + σ * (a * Real.cos (σ * r) - b * Real.sin (σ * r)) *
          (σ * (a * Real.cos (σ * r) - b * Real.sin (σ * r)))
        = σ ^ 2 * ((a ^ 2 + b ^ 2) * (Real.sin (σ * r) ^ 2 + Real.cos (σ * r) ^ 2)) := by ring
    rw [e, this, hab]; ring
  exact (sq_eq_sq₀ (norm_nonneg _) (by positivity)).1 h1

/-- The signed-area integral of the arc: `∫₀¹ (x y' - y x') = σ(a²+b²) + p(a sin σ + b cos σ - b)
 - q(a cos σ - b sin σ - a)`. -/
lemma integral_cross_arcC (p q a b σ : ℝ) :
    ∫ r in (0:ℝ)..1, ((arcC p q a b σ r).re * (arcC' a b σ r).im
        - (arcC p q a b σ r).im * (arcC' a b σ r).re)
      = σ * (a ^ 2 + b ^ 2) + p * (a * Real.sin σ + b * Real.cos σ - b)
        - q * (a * Real.cos σ - b * Real.sin σ - a) := by
  set F : ℝ → ℝ := fun r => σ * (a ^ 2 + b ^ 2) * r
      + p * (a * Real.sin (σ * r) + b * Real.cos (σ * r))
      - q * (a * Real.cos (σ * r) - b * Real.sin (σ * r)) with hF
  have hin : ∀ r : ℝ, HasDerivAt (fun r : ℝ => σ * r) σ r := fun r => by
    simpa using (hasDerivAt_id r).const_mul σ
  have hFd : ∀ r ∈ Set.uIcc (0:ℝ) 1, HasDerivAt F
      ((arcC p q a b σ r).re * (arcC' a b σ r).im - (arcC p q a b σ r).im * (arcC' a b σ r).re) r := by
    intro r _
    have hc := (Real.hasDerivAt_cos (σ * r)).comp r (hin r)
    have hs := (Real.hasDerivAt_sin (σ * r)).comp r (hin r)
    have h1 : HasDerivAt (fun r : ℝ => σ * (a ^ 2 + b ^ 2) * r) (σ * (a ^ 2 + b ^ 2)) r := by
      simpa using (hasDerivAt_id r).const_mul (σ * (a ^ 2 + b ^ 2))
    have := ((h1.add (((hs.const_mul a).add (hc.const_mul b)).const_mul p))).sub
      (((hc.const_mul a).sub (hs.const_mul b)).const_mul q)
    refine HasDerivAt.congr_deriv this ?_
    rw [arcC_re, arcC_im, arcC'_re, arcC'_im]
    have := Real.sin_sq_add_cos_sq (σ * r)
    linear_combination (-(σ * (a ^ 2 + b ^ 2))) * this
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hFd (by
    refine Continuous.intervalIntegrable ?_ _ _
    unfold arcC arcC'; simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.add_im, Complex.mul_im]
    fun_prop)]
  simp only [hF, mul_one, mul_zero, Real.sin_zero, Real.cos_zero]
  ring

lemma chord_le_length {γ γ' : ℝ → ℂ} (hγ : ∀ t, HasDerivAt γ (γ' t) t) (hγ' : Continuous γ')
    {ℓ : ℝ} (hsp : ∀ t ∈ Icc (0:ℝ) 1, ‖γ' t‖ = ℓ) : ‖γ 1 - γ 0‖ ≤ ℓ := by
  have h1 : ∫ t in (0:ℝ)..1, γ' t = γ 1 - γ 0 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hγ t) (hγ'.intervalIntegrable _ _)
  rw [← h1]
  refine (intervalIntegral.norm_integral_le_integral_norm zero_le_one).trans ?_
  have : ∫ t in (0:ℝ)..1, ‖γ' t‖ = ∫ t in (0:ℝ)..1, ℓ := by
    refine intervalIntegral.integral_congr fun t ht => ?_
    rw [Set.uIcc_of_le zero_le_one] at ht
    exact hsp t ht
  rw [this]; simp

lemma arc_data {dx dy θ a b : ℝ} (hs : 0 < Real.sin θ)
    (ha : a = (-dx * Real.sin θ - dy * Real.cos θ) / (2 * Real.sin θ))
    (hb : b = (dx * Real.cos θ - dy * Real.sin θ) / (2 * Real.sin θ)) :
    a * (Real.cos (2 * θ) - 1) + b * Real.sin (2 * θ) = dx
    ∧ -a * Real.sin (2 * θ) + b * (Real.cos (2 * θ) - 1) = dy
    ∧ a ^ 2 + b ^ 2 = (dx ^ 2 + dy ^ 2) / (4 * Real.sin θ ^ 2)
    ∧ b * dx - a * dy = (dx ^ 2 + dy ^ 2) / (4 * Real.sin θ ^ 2) * Real.sin (2 * θ) := by
  have hsc := Real.sin_sq_add_cos_sq θ
  have hne := hs.ne'
  subst ha hb
  rw [Real.cos_two_mul, Real.sin_two_mul]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> field_simp
  · linear_combination (-2 * dy * Real.cos θ) * hsc
  · linear_combination (2 * dx * Real.cos θ) * hsc
  · linear_combination (4 * (dx ^ 2 + dy ^ 2)) * hsc
  · ring

/-- Lemma `lem:B` (Dido), the case of positive enclosed area. -/
theorem dido_pos {γ γ' : ℝ → ℂ} (hγ : ∀ t, HasDerivAt γ (γ' t) t) (hγ' : Continuous γ')
    {ℓ : ℝ} (hsp : ∀ t ∈ Icc (0:ℝ) 1, ‖γ' t‖ = ℓ)
    (hc : 0 < ‖γ 0 - γ 1‖)
    (hS : 0 < signedArea γ γ' + (1 / 2) * ((γ 1).re * (γ 0).im - (γ 1).im * (γ 0).re)) :
    phi ‖γ 0 - γ 1‖ (signedArea γ γ' + (1 / 2) * ((γ 1).re * (γ 0).im - (γ 1).im * (γ 0).re))
      ≤ ℓ := by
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
  rw [hphi]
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
  have key := concat_isoperimetric hγ hγ' (hasDerivAt_arcC p q a b σ)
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
  have hfin : ℓ + 2 * π * ρ - arcLen c θ = ℓ + σ * ρ := by rw [hlen, hσdef]; ring
  refine dido_arc hc hθ0 hθπ hℓ.le ?_
  rw [hfin]
  exact key

lemma signedArea_conj (z z' : ℝ → ℂ) :
    signedArea (fun s => (starRingEnd ℂ) (z s)) (fun s => (starRingEnd ℂ) (z' s))
      = - signedArea z z' := by
  unfold signedArea
  rw [← mul_neg, ← intervalIntegral.integral_neg]
  congr 2
  ext t; simp; ring

/-- `4π|A| ≤ ℓ²` for a closed `C¹` curve with speed `ℓ` on `[0,1]`. -/
theorem isoperimetric_abs_Icc {z z' : ℝ → ℂ} (hz : ∀ t, HasDerivAt z (z' t) t)
    (hz' : Continuous z') (hper : z 1 = z 0) {ℓ : ℝ} (hspeed : ∀ t ∈ Icc (0:ℝ) 1, ‖z' t‖ = ℓ) :
    4 * π * |signedArea z z'| ≤ ℓ ^ 2 := by
  have hE : ∀ (w : ℝ → ℂ), (∀ t ∈ Icc (0:ℝ) 1, ‖w t‖ = ℓ) → Continuous w →
      ∫ t in (0:ℝ)..1, ‖w t‖ ^ 2 = ℓ ^ 2 := by
    intro w hw hwc
    have : ∫ t in (0:ℝ)..1, ‖w t‖ ^ 2 = ∫ t in (0:ℝ)..1, ℓ ^ 2 := by
      refine intervalIntegral.integral_congr fun t ht => ?_
      rw [Set.uIcc_of_le zero_le_one] at ht
      simp only [hw t ht]
    rw [this]; simp
  have h1 := isoperimetric_energy hz hz' hper
  rw [hE z' hspeed hz'] at h1
  have hz2 : ∀ t, HasDerivAt (fun s => (starRingEnd ℂ) (z s)) ((starRingEnd ℂ) (z' t)) t :=
    fun t => (Complex.conjCLE.hasFDerivAt.comp_hasDerivAt t (hz t))
  have h2 := isoperimetric_energy (z := fun s => (starRingEnd ℂ) (z s))
    (z' := fun s => (starRingEnd ℂ) (z' s)) hz2 (Complex.continuous_conj.comp hz')
    (by simp [hper])
  rw [hE _ (fun t ht => by simpa using hspeed t ht) (by fun_prop), signedArea_conj] at h2
  have hp := Real.pi_pos
  rcases abs_cases (signedArea z z') with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h] <;> nlinarith

/-- **Lemma `lem:B` (Dido).** Let `γ : [0,1] → ℂ` be a `C¹` arc of constant speed `ℓ` (so of length
`ℓ`) from `P = γ 0` to `Q = γ 1`, and let `S` be the signed area enclosed by `γ` followed by the
chord from `Q` back to `P`. Then `ℓ ≥ φ(|P - Q|, |S|)`. -/
theorem dido {γ γ' : ℝ → ℂ} (hγ : ∀ t, HasDerivAt γ (γ' t) t) (hγ' : Continuous γ')
    {ℓ : ℝ} (hsp : ∀ t ∈ Icc (0:ℝ) 1, ‖γ' t‖ = ℓ) :
    phi ‖γ 0 - γ 1‖
      |signedArea γ γ' + (1 / 2) * ((γ 1).re * (γ 0).im - (γ 1).im * (γ 0).re)| ≤ ℓ := by
  by_cases hc : 0 < ‖γ 0 - γ 1‖
  · rcases lt_trichotomy (signedArea γ γ' + (1 / 2) * ((γ 1).re * (γ 0).im - (γ 1).im * (γ 0).re)) 0
      with hneg | hzero | hpos
    · -- conjugate
      have hz2 : ∀ t, HasDerivAt (fun s => (starRingEnd ℂ) (γ s)) ((starRingEnd ℂ) (γ' t)) t :=
        fun t => (Complex.conjCLE.hasFDerivAt.comp_hasDerivAt t (hγ t))
      have key := dido_pos (γ := fun s => (starRingEnd ℂ) (γ s))
        (γ' := fun s => (starRingEnd ℂ) (γ' s)) hz2 (Complex.continuous_conj.comp hγ') (ℓ := ℓ)
        (fun t ht => by simpa using hsp t ht)
        (by
          rw [← map_sub, Complex.norm_conj]; exact hc)
        (by
          rw [signedArea_conj]; simp only [Complex.conj_re, Complex.conj_im]
          linarith)
      rw [← map_sub, Complex.norm_conj, signedArea_conj] at key
      simp only [Complex.conj_re, Complex.conj_im] at key
      rw [abs_of_neg hneg]
      convert key using 2
      ring
    · rw [hzero, abs_zero, phi_zero_area hc]
      have := chord_le_length hγ hγ' hsp
      rwa [norm_sub_rev]
    · rw [abs_of_pos hpos]
      exact dido_pos hγ hγ' hsp hc hpos
  · have h0 : ‖γ 0 - γ 1‖ = 0 := le_antisymm (not_lt.1 hc) (norm_nonneg _)
    have hP : γ 1 = γ 0 := (sub_eq_zero.1 (norm_eq_zero.1 h0)).symm
    rw [h0, phi_zero_chord]
    have hI := isoperimetric_abs_Icc hγ hγ' hP hsp
    have hA : signedArea γ γ' + (1 / 2) * ((γ 1).re * (γ 0).im - (γ 1).im * (γ 0).re)
        = signedArea γ γ' := by rw [hP]; ring
    rw [hA]
    have hℓ : 0 ≤ ℓ := by rw [← hsp 0 ⟨le_rfl, zero_le_one⟩]; exact norm_nonneg _
    have hp := Real.pi_pos
    have : √(π * |signedArea γ γ'|) ≤ ℓ / 2 :=
      Real.sqrt_le_iff.2 ⟨by positivity, by nlinarith⟩
    linarith

/-- **Equality case for constant speed.** If `z` is a closed `C¹` curve with constant speed `ℓ`
on `[0,1]` and `4π A = ℓ²`, then `z t = m + c e^{2πit}` with `2π|c| = ℓ`:
a circle of radius `ℓ/(2π)` traversed once. -/
theorem isoperimetric_const_speed_eq {z z' : ℝ → ℂ} (hz : ∀ t, HasDerivAt z (z' t) t)
    (hz' : Continuous z') (hper : z 1 = z 0) {ℓ : ℝ} (hspeed : ∀ t ∈ Icc (0:ℝ) 1, ‖z' t‖ = ℓ)
    (heq : 4 * π * signedArea z z' = ℓ ^ 2) :
    ∃ m c : ℂ, (∀ t ∈ Icc (0:ℝ) 1, z t = m + c * Complex.exp (2 * π * Complex.I * t))
      ∧ 2 * π * ‖c‖ = |ℓ| := by
  have hE : ∫ t in (0:ℝ)..1, ‖z' t‖ ^ 2 = ℓ ^ 2 := by
    have : ∫ t in (0:ℝ)..1, ‖z' t‖ ^ 2 = ∫ t in (0:ℝ)..1, ℓ ^ 2 := by
      refine intervalIntegral.integral_congr fun t ht => ?_
      rw [Set.uIcc_of_le zero_le_one] at ht
      simp only [hspeed t ht]
    rw [this]; simp
  obtain ⟨m, c, hc⟩ := isoperimetric_energy_eq hz hz' hper (by rw [heq, hE])
  refine ⟨m, c, hc, ?_⟩
  have hd : HasDerivAt (fun t : ℝ => m + c * Complex.exp (2 * π * Complex.I * t))
      (c * (Complex.exp (2 * π * Complex.I * ((1/2 : ℝ) : ℂ)) * (2 * π * Complex.I))) (1/2 : ℝ) := by
    have h1 : HasDerivAt (fun x : ℝ => (x : ℂ)) 1 (1/2 : ℝ) := (hasDerivAt_id _).ofReal_comp
    have := ((h1.const_mul (2 * π * Complex.I)).cexp.const_mul c).const_add m
    convert this using 1; simp
  have hev : z =ᶠ[nhds (1/2 : ℝ)] fun t => m + c * Complex.exp (2 * π * Complex.I * t) := by
    filter_upwards [Icc_mem_nhds (by norm_num : (0:ℝ) < 1/2) (by norm_num : (1/2:ℝ) < 1)] with x hx
    exact hc x hx
  have hz2 : HasDerivAt z (c * (Complex.exp (2 * π * Complex.I * ((1/2 : ℝ) : ℂ)) * (2 * π * Complex.I))) (1/2 : ℝ) :=
    hd.congr_of_eventuallyEq hev
  have := (hz (1/2)).unique hz2
  have hsp := hspeed (1/2) ⟨by norm_num, by norm_num⟩
  rw [this] at hsp
  have hn : ‖Complex.exp (2 * π * Complex.I * ((1/2 : ℝ) : ℂ))‖ = 1 := by
    rw [show 2 * π * Complex.I * ((1/2 : ℝ) : ℂ) = ((π : ℝ) : ℂ) * Complex.I by push_cast; ring]
    exact Complex.norm_exp_ofReal_mul_I _
  rw [norm_mul, norm_mul, hn] at hsp
  have : ‖(2 * π * Complex.I : ℂ)‖ = 2 * π := by simp [abs_of_pos Real.pi_pos]
  rw [this] at hsp
  rw [← hsp]
  have hp := Real.pi_pos
  rw [abs_of_nonneg (by positivity)]; ring

end

end Sq3Proof
