import Sq3Proof.Dido

open MeasureTheory Set Complex
open scoped Real Interval

namespace Sq3Proof

noncomputable section

/-- Integrals of real and imaginary parts of an interval-integrable complex function. -/
lemma intervalIntegral_re {f : ℝ → ℂ} {a b : ℝ} (h : IntervalIntegrable f volume a b) :
    ∫ t in a..b, (f t).re = (∫ t in a..b, f t).re := by
  have := Complex.reCLM.intervalIntegral_comp_comm h
  simpa using this

lemma intervalIntegral_im {f : ℝ → ℂ} {a b : ℝ} (h : IntervalIntegrable f volume a b) :
    ∫ t in a..b, (f t).im = (∫ t in a..b, f t).im := by
  have := Complex.imCLM.intervalIntegral_comp_comm h
  simpa using this

lemma abs_cross_le (a b : ℂ) :
    |a.re * b.im - a.im * b.re| ≤ (‖a‖ ^ 2 + ‖b‖ ^ 2) / 2 := by
  simp only [Complex.sq_norm, Complex.normSq_apply]
  rw [abs_le]
  constructor <;> nlinarith [sq_nonneg (a.re + b.im), sq_nonneg (a.im - b.re),
    sq_nonneg (a.re - b.im), sq_nonneg (a.im + b.re)]

lemma integral_exp_neg_int {n : ℤ} (hn : n ≠ 0) :
    ∫ x in (0:ℝ)..1, Complex.exp (-(2 * π * Complex.I * n * x)) = 0 := by
  have hc : (-(2 * π * Complex.I * n) : ℂ) ≠ 0 := by
    have : (n : ℂ) ≠ 0 := by exact_mod_cast hn
    simp [Real.pi_ne_zero, Complex.I_ne_zero, this]
  have := integral_exp_mul_complex (a := (0:ℝ)) (b := 1) hc
  have e : ∀ x : ℝ, Complex.exp (-(2 * π * Complex.I * n * x))
      = Complex.exp ((-(2 * π * Complex.I * n)) * x) := fun x => by ring_nf
  simp_rw [e]
  rw [this]
  have e1 : Complex.exp ((-(2 * π * Complex.I * n)) * ((1:ℝ):ℂ)) = 1 := by
    rw [show (-(2 * π * Complex.I * n)) * ((1:ℝ):ℂ) = (-n : ℤ) * (2 * π * Complex.I) by
      push_cast; ring]
    exact Complex.exp_int_mul_two_pi_mul_I _
  rw [e1]; simp

/-- Abstract isoperimetric inequality: `z` continuous, `D` square integrable on `[0,1]` with the
Fourier relation `cf D n = 2π i n cf z n` (this forces `∫ D = 0`, i.e. periodicity). -/
theorem iso_abstract {z D : ℝ → ℂ} (hz : Continuous z)
    (hD : MemLp D 2 (volume.restrict (Ioc (0:ℝ) 1)))
    (hrel : ∀ n : ℤ, cf D n = 2 * π * Complex.I * n * cf z n) :
    4 * π * ((1 / 2) * ∫ t in (0:ℝ)..1, ((z t).re * (D t).im - (z t).im * (D t).re))
      ≤ ∫ t in (0:ℝ)..1, ‖D t‖ ^ 2 := by
  set m : ℂ := ∫ r in (0:ℝ)..1, z r with hm
  set w : ℝ → ℂ := fun t => z t - m with hw
  have hwc : Continuous w := hz.sub continuous_const
  have hmean : ∫ x in (0:ℝ)..1, w x = 0 := by
    simp only [hw]
    rw [intervalIntegral.integral_sub (hz.intervalIntegrable _ _) intervalIntegrable_const]
    simp [hm]
  have hD0 : ∫ x in (0:ℝ)..1, D x = 0 := by
    rw [← cf_zero, hrel 0]; simp
  have hrelw : ∀ n : ℤ, cf D n = 2 * π * Complex.I * n * cf w n := by
    intro n
    by_cases hn : n = 0
    · subst hn; simp [hrel 0]
    · rw [hrel n]
      congr 1
      rw [cf_eq_integral, cf_eq_integral]
      simp only [hw]
      have hzi : IntervalIntegrable (fun x : ℝ => Complex.exp (-(2 * π * Complex.I * n * x)) * z x)
          volume 0 1 := (by fun_prop : Continuous fun x : ℝ =>
            Complex.exp (-(2 * π * Complex.I * n * x)) * z x).intervalIntegrable _ _
      have hmi : IntervalIntegrable (fun x : ℝ => Complex.exp (-(2 * π * Complex.I * n * x)) * m)
          volume 0 1 := (by fun_prop : Continuous fun x : ℝ =>
            Complex.exp (-(2 * π * Complex.I * n * x)) * m).intervalIntegrable _ _
      simp_rw [mul_sub]
      rw [intervalIntegral.integral_sub hzi hmi, intervalIntegral.integral_mul_const,
        integral_exp_neg_int hn]
      simp
  have hW := wirtinger_gen (memLp_of_continuous hwc) hD hrelw hmean
  -- integrability
  have hDi : IntervalIntegrable D volume 0 1 :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).2 (hD.integrable one_le_two)
  have hD2 : IntervalIntegrable (fun t => ‖D t‖ ^ 2) volume 0 1 :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).2
      ((memLp_two_iff_integrable_sq_norm hD.aestronglyMeasurable).1 hD)
  have hw2 : IntervalIntegrable (fun t => ‖w t‖ ^ 2) volume 0 1 :=
    (hwc.norm.pow 2).intervalIntegrable _ _
  have hcross : ∀ (a : ℝ → ℂ), Continuous a →
      IntervalIntegrable (fun t => (a t).re * (D t).im - (a t).im * (D t).re) volume 0 1 := by
    intro a ha
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
    have hmeas : AEStronglyMeasurable (fun t => (a t).re * (D t).im - (a t).im * (D t).re)
        (volume.restrict (Ioc (0:ℝ) 1)) := by
      have h1 : AEStronglyMeasurable D (volume.restrict (Ioc (0:ℝ) 1)) := hD.aestronglyMeasurable
      have h2 := Complex.continuous_im.comp_aestronglyMeasurable h1
      have h3 := Complex.continuous_re.comp_aestronglyMeasurable h1
      exact ((Complex.continuous_re.comp ha).aestronglyMeasurable.mul h2).sub
        ((Complex.continuous_im.comp ha).aestronglyMeasurable.mul h3)
    have hdom : Integrable (fun t => (‖a t‖ ^ 2 + ‖D t‖ ^ 2) / 2) (volume.restrict (Ioc (0:ℝ) 1)) := by
      have h1 : Integrable (fun t => ‖a t‖ ^ 2) (volume.restrict (Ioc (0:ℝ) 1)) :=
        (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).1
          ((ha.norm.pow 2).intervalIntegrable _ _)
      have h2 : Integrable (fun t => ‖D t‖ ^ 2) (volume.restrict (Ioc (0:ℝ) 1)) :=
        (memLp_two_iff_integrable_sq_norm hD.aestronglyMeasurable).1 hD
      exact (h1.add h2).div_const 2
    refine hdom.mono' hmeas (ae_of_all _ fun t => ?_)
    rw [Real.norm_eq_abs]
    exact abs_cross_le _ _
  have hcw := hcross w hwc
  have hcz := hcross z hz
  -- the shifted cross integral
  have hre : ∫ t in (0:ℝ)..1, (D t).re = 0 := by
    rw [intervalIntegral_re hDi, hD0]; simp
  have him : ∫ t in (0:ℝ)..1, (D t).im = 0 := by
    rw [intervalIntegral_im hDi, hD0]; simp
  have hDre : IntervalIntegrable (fun t => (D t).re) volume 0 1 :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).2 (hD.integrable one_le_two).re
  have hDim : IntervalIntegrable (fun t => (D t).im) volume 0 1 :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).2 (hD.integrable one_le_two).im
  have hshift : ∫ t in (0:ℝ)..1, ((w t).re * (D t).im - (w t).im * (D t).re)
      = ∫ t in (0:ℝ)..1, ((z t).re * (D t).im - (z t).im * (D t).re) := by
    have e : ∀ t, (w t).re * (D t).im - (w t).im * (D t).re
        = ((z t).re * (D t).im - (z t).im * (D t).re)
          - (m.re * (D t).im - m.im * (D t).re) := by
      intro t; simp only [hw, Complex.sub_re, Complex.sub_im]; ring
    simp_rw [e]
    rw [intervalIntegral.integral_sub hcz ((hDim.const_mul m.re).sub (hDre.const_mul m.im)),
      intervalIntegral.integral_sub (hDim.const_mul m.re) (hDre.const_mul m.im),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, hre, him]
    ring
  -- pointwise defect
  have hpt : ∀ t, ‖D t - 2 * π * Complex.I * w t‖ ^ 2
      = ‖D t‖ ^ 2 + 4 * π ^ 2 * ‖w t‖ ^ 2
        - 4 * π * ((w t).re * (D t).im - (w t).im * (D t).re) := by
    intro t
    simp only [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
      Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im, Complex.re_ofNat,
      Complex.im_ofNat, Complex.ofReal_re, Complex.ofReal_im]
    ring
  have hnn : 0 ≤ ∫ t in (0:ℝ)..1, (‖D t‖ ^ 2 + 4 * π ^ 2 * ‖w t‖ ^ 2
        - 4 * π * ((w t).re * (D t).im - (w t).im * (D t).re)) := by
    refine intervalIntegral.integral_nonneg zero_le_one fun t _ => ?_
    rw [← hpt]; positivity
  rw [intervalIntegral.integral_sub (hD2.add (hw2.const_mul _)) (hcw.const_mul _),
    intervalIntegral.integral_add hD2 (hw2.const_mul _), intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, hshift] at hnn
  have hp := Real.pi_pos
  have hW' : 4 * π ^ 2 * ∫ x in (0:ℝ)..1, ‖w x‖ ^ 2 ≤ ∫ x in (0:ℝ)..1, ‖D x‖ ^ 2 := by
    have := mul_le_mul_of_nonneg_left hW (by positivity : (0:ℝ) ≤ 4 * π ^ 2)
    have e : 4 * π ^ 2 * (1 / (4 * π ^ 2) * ∫ x in (0:ℝ)..1, ‖D x‖ ^ 2)
        = ∫ x in (0:ℝ)..1, ‖D x‖ ^ 2 := by field_simp
    linarith
  nlinarith [hnn, hW']

/-! ### Chains of `C¹` arcs -/

/-- A `C¹` arc of constant positive speed on `[0,1]`. -/
structure Arc where
  z : ℝ → ℂ
  z' : ℝ → ℂ
  len : ℝ
  pos : 0 < len
  hd : ∀ t, HasDerivAt z (z' t) t
  hc : Continuous z'
  sp : ∀ t ∈ Icc (0:ℝ) 1, ‖z' t‖ = len

lemma Arc.cont (a : Arc) : Continuous a.z :=
  continuous_iff_continuousAt.2 fun t => (a.hd t).continuousAt

/-- `∫₀¹ (x y' - y x')` of an arc. -/
def Arc.cr (a : Arc) : ℝ := ∫ t in (0:ℝ)..1, ((a.z t).re * (a.z' t).im - (a.z t).im * (a.z' t).re)

/-- Signed area of an arc (w.r.t. the origin). -/
def Arc.area (a : Arc) : ℝ := signedArea a.z a.z'

lemma Arc.area_eq (a : Arc) : a.area = 1 / 2 * a.cr := rfl

/-- `Chain p l q`: the arcs of `l` are consecutive, start at `p` and end at `q`. -/
def Chain : ℂ → List Arc → ℂ → Prop
  | p, [], q => p = q
  | p, a :: r, q => a.z 0 = p ∧ Chain (a.z 1) r q

def total (l : List Arc) : ℝ := (l.map Arc.len).sum

lemma total_cons (a : Arc) (r : List Arc) : total (a :: r) = a.len + total r := by
  simp [total]

lemma total_nonneg : ∀ l : List Arc, 0 ≤ total l
  | [] => by simp [total]
  | a :: r => by rw [total_cons]; linarith [a.pos, total_nonneg r]

lemma total_pos : ∀ l : List Arc, l ≠ [] → 0 < total l
  | [], h => absurd rfl h
  | a :: r, _ => by rw [total_cons]; linarith [a.pos, total_nonneg r]

/-- Concatenation of the arcs of `l`, starting at time `c` at the point `p`, each arc `a` taking
time `K * a.len`. -/
def catZ (K : ℝ) : ℝ → ℂ → List Arc → ℝ → ℂ
  | _, p, [], _ => p
  | c, p, a :: r, t =>
    if t ≤ c + K * a.len then a.z ((t - c) / (K * a.len))
    else catZ K (c + K * a.len) (a.z 1) r t

def catD (K : ℝ) : ℝ → List Arc → ℝ → ℂ
  | _, [], _ => 0
  | c, a :: r, t =>
    if t ≤ c + K * a.len then (1 / (K * a.len)) • a.z' ((t - c) / (K * a.len))
    else catD K (c + K * a.len) r t

section cat
variable {K : ℝ}

lemma catZ_nil (c : ℝ) (p : ℂ) (t : ℝ) : catZ K c p [] t = p := rfl
lemma catD_nil (c : ℝ) (t : ℝ) : catD K c [] t = 0 := rfl
lemma catZ_cons (c : ℝ) (p : ℂ) (a : Arc) (r : List Arc) (t : ℝ) :
    catZ K c p (a :: r) t = if t ≤ c + K * a.len then a.z ((t - c) / (K * a.len))
      else catZ K (c + K * a.len) (a.z 1) r t := rfl
lemma catD_cons (c : ℝ) (a : Arc) (r : List Arc) (t : ℝ) :
    catD K c (a :: r) t = if t ≤ c + K * a.len then (1 / (K * a.len)) • a.z' ((t - c) / (K * a.len))
      else catD K (c + K * a.len) r t := rfl

lemma aff_end {c s : ℝ} (hs : s ≠ 0) : (c + s - c) / s = 1 := by
  rw [add_sub_cancel_left]; exact div_self hs

lemma catZ_start (hK : 0 < K) : ∀ (l : List Arc) {c : ℝ} {p q : ℂ}, Chain p l q →
    catZ K c p l c = p
  | [], _, _, _, h => rfl
  | a :: r, c, p, q, h => by
    have hl := mul_pos hK a.pos
    rw [catZ_cons, if_pos (by linarith : c ≤ c + K * a.len), sub_self, zero_div]
    exact h.1

lemma catZ_cont (hK : 0 < K) : ∀ (l : List Arc) {c : ℝ} {p q : ℂ}, Chain p l q →
    Continuous (catZ K c p l)
  | [], c, p, q, _ => by
    show Continuous (fun _ : ℝ => p)
    exact continuous_const
  | a :: r, c, p, q, h => by
    have hl := mul_pos hK a.pos
    have ih := catZ_cont hK r (c := c + K * a.len) (p := a.z 1) h.2
    have hs : catZ K c p (a :: r) = fun t =>
        if t ≤ c + K * a.len then a.z ((t - c) / (K * a.len))
        else catZ K (c + K * a.len) (a.z 1) r t := by
      funext t; rfl
    rw [hs]
    have ha := a.cont
    refine Continuous.if_le (by fun_prop) ih continuous_id continuous_const ?_
    intro x hx
    have hx : x = c + K * a.len := hx
    subst hx
    rw [catZ_start hK r h.2, aff_end hl.ne']

lemma catZ_end (hK : 0 < K) : ∀ (l : List Arc) {c : ℝ} {p q : ℂ}, Chain p l q →
    catZ K c p l (c + K * total l) = q
  | [], c, p, q, h => by
    have h' : p = q := h
    rw [catZ_nil, h']
  | a :: r, c, p, q, h => by
    have hl := mul_pos hK a.pos
    rcases r with _ | ⟨b, r'⟩
    · have h2 : a.z 1 = q := h.2
      have : total [a] = a.len := by simp [total]
      rw [this, catZ_cons, if_pos (le_refl _), aff_end hl.ne', h2]
    · have hpos : 0 < total (b :: r') := total_pos _ (by simp)
      have hlt : c + K * a.len < c + K * total (a :: b :: r') := by
        rw [total_cons]; nlinarith
      rw [catZ_cons, if_neg (not_le.2 hlt)]
      have := catZ_end hK (b :: r') (c := c + K * a.len) (p := a.z 1) h.2
      rw [total_cons]
      rw [← this]
      congr 1
      ring

lemma catZ_cons_ge (hK : 0 < K) {c : ℝ} {p q : ℂ} (a : Arc) (r : List Arc)
    (h : Chain p (a :: r) q) {t : ℝ} (ht : c + K * a.len ≤ t) :
    catZ K c p (a :: r) t = catZ K (c + K * a.len) (a.z 1) r t := by
  have hl := mul_pos hK a.pos
  rcases ht.eq_or_lt with he | hlt
  · subst he
    rw [catZ_cons, if_pos (le_refl _), aff_end hl.ne', catZ_start hK r h.2]
  · rw [catZ_cons, if_neg (not_le.2 hlt)]

lemma catD_meas : ∀ (l : List Arc) (c : ℝ), Measurable (catD K c l)
  | [], c => by
    have : catD K c ([] : List Arc) = fun _ => 0 := rfl
    rw [this]; exact measurable_const
  | a :: r, c => by
    have hs : catD K c (a :: r) = fun t =>
        if t ≤ c + K * a.len then (1 / (K * a.len)) • a.z' ((t - c) / (K * a.len))
        else catD K (c + K * a.len) r t := by
      funext t; rfl
    rw [hs]
    refine Measurable.ite measurableSet_Iic ?_ (catD_meas r _)
    have := a.hc
    fun_prop

lemma catD_speed (hK : 0 < K) : ∀ (l : List Arc) (c : ℝ), ∀ t ∈ Ioc c (c + K * total l),
    ‖catD K c l t‖ = 1 / K
  | [], c, t, ht => by simp [total] at ht <;> linarith [ht.1, ht.2]
  | a :: r, c, t, ht => by
    have hl := mul_pos hK a.pos
    by_cases h : t ≤ c + K * a.len
    · rw [catD_cons, if_pos h]
      have hr : (t - c) / (K * a.len) ∈ Icc (0:ℝ) 1 :=
        ⟨div_nonneg (by linarith [ht.1]) hl.le, (div_le_one hl).2 (by linarith)⟩
      rw [norm_smul, a.sp _ hr, Real.norm_eq_abs, abs_of_pos (one_div_pos.2 hl)]
      have := a.pos.ne'
      have := hK.ne'
      field_simp
    · rw [catD_cons, if_neg h]
      refine catD_speed hK r _ t ⟨not_le.1 h, ?_⟩
      have := ht.2
      rw [total_cons] at this
      linarith

lemma intInt_of_bdd {E : Type*} [NormedAddCommGroup E] {F : ℝ → E} {a b M : ℝ} (hab : a ≤ b)
    (hF : AEStronglyMeasurable F (volume.restrict (Ioc a b)))
    (hb : ∀ t ∈ Ioc a b, ‖F t‖ ≤ M) : IntervalIntegrable F volume a b := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab]
  exact Integrable.of_bound hF M ((ae_restrict_iff' measurableSet_Ioc).2 (ae_of_all _ hb))

lemma int_cat_mul (hK : 0 < K) (l : List Arc) (c : ℝ) {g : ℝ → ℂ} (hg : Continuous g) :
    IntervalIntegrable (fun x => g x * catD K c l x) volume c (c + K * total l) := by
  have hle : c ≤ c + K * total l := by
    have := total_nonneg l; nlinarith
  obtain ⟨B, hB⟩ := (isCompact_Icc (a := c) (b := c + K * total l)).exists_bound_of_continuousOn
    hg.continuousOn
  refine intInt_of_bdd hle (M := B * (1 / K)) ?_ ?_
  · exact (hg.measurable.mul (catD_meas l c)).aestronglyMeasurable
  · intro t ht
    rw [norm_mul, catD_speed hK l c t ht]
    exact mul_le_mul_of_nonneg_right (hB t ⟨ht.1.le, ht.2⟩) (by positivity)

lemma int_cat_cross (hK : 0 < K) (l : List Arc) (c : ℝ) {z : ℝ → ℂ} (hz : Continuous z) :
    IntervalIntegrable (fun x => (z x).re * (catD K c l x).im - (z x).im * (catD K c l x).re)
      volume c (c + K * total l) := by
  have hle : c ≤ c + K * total l := by
    have := total_nonneg l; nlinarith
  obtain ⟨B, hB⟩ := (isCompact_Icc (a := c) (b := c + K * total l)).exists_bound_of_continuousOn
    hz.continuousOn
  refine intInt_of_bdd hle (M := (B ^ 2 + (1 / K) ^ 2) / 2) ?_ ?_
  · refine Measurable.aestronglyMeasurable ?_
    exact ((Complex.continuous_re.comp hz).measurable.mul
      (Complex.measurable_im.comp (catD_meas l c))).sub
      ((Complex.continuous_im.comp hz).measurable.mul (Complex.measurable_re.comp (catD_meas l c)))
  · intro t ht
    rw [Real.norm_eq_abs]
    refine (abs_cross_le _ _).trans ?_
    rw [catD_speed hK l c t ht]
    have h1 := hB t ⟨ht.1.le, ht.2⟩
    have h0 := norm_nonneg (z t)
    have : ‖z t‖ ^ 2 ≤ B ^ 2 := pow_le_pow_left₀ h0 h1 2
    linarith

lemma catIBP (hK : 0 < K) : ∀ (l : List Arc) {c : ℝ} {p q : ℂ}, Chain p l q → ∀ n : ℤ,
    ∫ x in c..(c + K * total l), Complex.exp (-(2 * π * Complex.I * n * x)) * catD K c l x
      = Complex.exp (-(2 * π * Complex.I * n * ((c + K * total l : ℝ) : ℂ)))
          * catZ K c p l (c + K * total l)
        - Complex.exp (-(2 * π * Complex.I * n * (c : ℂ))) * catZ K c p l c
        + 2 * π * Complex.I * n * ∫ x in c..(c + K * total l),
            Complex.exp (-(2 * π * Complex.I * n * x)) * catZ K c p l x
  | [], c, p, q, h, n => by
    have ht : total ([] : List Arc) = 0 := by simp [total]
    rw [ht]
    simp [catZ_nil]
  | a :: r, c, p, q, h, n => by
    have hl := mul_pos hK a.pos
    have hZc := catZ_cont hK (a :: r) (c := c) h
    have hecont : Continuous fun x : ℝ => Complex.exp (-(2 * π * Complex.I * n * x)) := by
      fun_prop
    have he : c + K * total (a :: r) = (c + K * a.len) + K * total r := by
      rw [total_cons]; ring
    have hr0 := total_nonneg r
    have hc1 : c ≤ c + K * a.len := by linarith
    have hc1e : c + K * a.len ≤ (c + K * a.len) + K * total r := by nlinarith
    have IH := catIBP hK r (c := c + K * a.len) (p := a.z 1) h.2 n
    -- integrability on the three intervals
    have hIF := int_cat_mul hK (a :: r) c hecont
    have hIZ : IntervalIntegrable (fun x => Complex.exp (-(2 * π * Complex.I * n * x)) *
        catZ K c p (a :: r) x) volume c (c + K * total (a :: r)) :=
      (by fun_prop : Continuous fun x : ℝ => Complex.exp (-(2 * π * Complex.I * n * x)) *
        catZ K c p (a :: r) x).intervalIntegrable _ _
    rw [he] at hIF hIZ ⊢
    set c1 := c + K * a.len with hc1def
    set e := c1 + K * total r with hedef
    set Z := catZ K c p (a :: r) with hZ
    have hI1 := hIF.mono_set (by rw [uIcc_of_le hc1, uIcc_of_le (hc1.trans hc1e)]
                                 exact Icc_subset_Icc le_rfl hc1e)
    have hI2 := hIF.mono_set (by rw [uIcc_of_le hc1e, uIcc_of_le (hc1.trans hc1e)]
                                 exact Icc_subset_Icc hc1 le_rfl)
    -- the piece
    set u : ℝ → ℂ := fun t => (1 / (K * a.len)) • a.z' ((t - c) / (K * a.len)) with hu
    have huc : Continuous u := by
      have := a.hc
      simp only [hu]; fun_prop
    have hZu : ∀ t ∈ Ioo c c1, HasDerivAt Z (u t) t := by
      intro t ht
      have h1 : HasDerivAt (fun x : ℝ => a.z ((x - c) / (K * a.len))) (u t) t :=
        HasDerivAt.scomp t (a.hd ((t - c) / (K * a.len)))
          (((hasDerivAt_id' t).sub_const c).div_const (K * a.len))
      refine h1.congr_of_eventuallyEq ?_
      filter_upwards [Iio_mem_nhds ht.2] with x hx
      simp only [hZ]
      rw [catZ_cons, if_pos (le_of_lt hx)]
    have hpiece := piece_ftc hc1 hZc huc hZu n
    have hDu : ∫ x in c..c1, Complex.exp (-(2 * π * Complex.I * n * x)) * catD K c (a :: r) x
        = ∫ x in c..c1, Complex.exp (-(2 * π * Complex.I * n * x)) * u x := by
      refine intervalIntegral.integral_congr fun x hx => ?_
      rw [uIcc_of_le hc1] at hx
      simp only [hu]
      rw [catD_cons, if_pos hx.2]
    have hDr : ∫ x in c1..e, Complex.exp (-(2 * π * Complex.I * n * x)) * catD K c (a :: r) x
        = ∫ x in c1..e, Complex.exp (-(2 * π * Complex.I * n * x)) * catD K c1 r x := by
      refine intervalIntegral.integral_congr_ae (ae_of_all _ fun x hx => ?_)
      rw [uIoc_of_le hc1e] at hx
      rw [catD_cons, if_neg (not_le.2 hx.1)]
    have hZr : ∫ x in c1..e, Complex.exp (-(2 * π * Complex.I * n * x)) * Z x
        = ∫ x in c1..e, Complex.exp (-(2 * π * Complex.I * n * x)) * catZ K c1 (a.z 1) r x := by
      refine intervalIntegral.integral_congr fun x hx => ?_
      rw [uIcc_of_le hc1e] at hx
      simp only [hZ]
      rw [catZ_cons_ge hK a r h (by simpa [hc1def] using hx.1)]
    have hZe : Z e = catZ K c1 (a.z 1) r e := by
      simp only [hZ]; exact catZ_cons_ge hK a r h hc1e
    have hZc1 : Z c1 = a.z 1 := by
      simp only [hZ]
      rw [catZ_cons_ge hK a r h le_rfl, catZ_start hK r h.2]
    have hZc1' : catZ K c1 (a.z 1) r c1 = a.z 1 := catZ_start hK r h.2
    have hsplit1 := intervalIntegral.integral_add_adjacent_intervals hI1 hI2
    have hsplit2 := intervalIntegral.integral_add_adjacent_intervals
      (hIZ.mono_set (by rw [uIcc_of_le hc1, uIcc_of_le (hc1.trans hc1e)]
                        exact Icc_subset_Icc le_rfl hc1e))
      (hIZ.mono_set (by rw [uIcc_of_le hc1e, uIcc_of_le (hc1.trans hc1e)]
                        exact Icc_subset_Icc hc1 le_rfl))
    rw [← hsplit1, ← hsplit2, hDu, hDr, hZr, hpiece, IH, hZe, hZc1, hZc1']
    ring

lemma scale_integral {s : ℝ} (hs : 0 < s) (c : ℝ) (g : ℝ → ℝ) :
    ∫ x in c..c + s, (1 / s) * g ((x - c) / s) = ∫ r in (0:ℝ)..1, g r := by
  rw [intervalIntegral.integral_const_mul]
  have := intervalIntegral.integral_comp_sub_right (fun y => g (y / s)) (a := c) (b := c + s) c
  rw [this, intervalIntegral.integral_comp_div g hs.ne']
  simp [hs.ne']

lemma catCross (hK : 0 < K) : ∀ (l : List Arc) {c : ℝ} {p q : ℂ}, Chain p l q →
    ∫ x in c..(c + K * total l), ((catZ K c p l x).re * (catD K c l x).im
        - (catZ K c p l x).im * (catD K c l x).re) = (l.map Arc.cr).sum
  | [], c, p, q, h => by
    have ht : total ([] : List Arc) = 0 := by simp [total]
    rw [ht]; simp
  | a :: r, c, p, q, h => by
    have hl := mul_pos hK a.pos
    have hZc := catZ_cont hK (a :: r) (c := c) h
    have he : c + K * total (a :: r) = (c + K * a.len) + K * total r := by
      rw [total_cons]; ring
    have hr0 := total_nonneg r
    have hc1 : c ≤ c + K * a.len := by linarith
    have hc1e : c + K * a.len ≤ (c + K * a.len) + K * total r := by nlinarith
    have IH := catCross hK r (c := c + K * a.len) (p := a.z 1) h.2
    have hIF := int_cat_cross hK (a :: r) c hZc
    rw [he] at hIF ⊢
    set c1 := c + K * a.len with hc1def
    set e := c1 + K * total r with hedef
    have hI1 := hIF.mono_set (by rw [uIcc_of_le hc1, uIcc_of_le (hc1.trans hc1e)]
                                 exact Icc_subset_Icc le_rfl hc1e)
    have hI2 := hIF.mono_set (by rw [uIcc_of_le hc1e, uIcc_of_le (hc1.trans hc1e)]
                                 exact Icc_subset_Icc hc1 le_rfl)
    rw [← intervalIntegral.integral_add_adjacent_intervals hI1 hI2]
    have h1 : ∫ x in c..c1, ((catZ K c p (a :: r) x).re * (catD K c (a :: r) x).im
        - (catZ K c p (a :: r) x).im * (catD K c (a :: r) x).re)
        = a.cr := by
      have : ∫ x in c..c1, ((catZ K c p (a :: r) x).re * (catD K c (a :: r) x).im
          - (catZ K c p (a :: r) x).im * (catD K c (a :: r) x).re)
          = ∫ x in c..c + K * a.len, (1 / (K * a.len)) * (fun r => (a.z r).re * (a.z' r).im
              - (a.z r).im * (a.z' r).re) ((x - c) / (K * a.len)) := by
        refine intervalIntegral.integral_congr fun x hx => ?_
        rw [uIcc_of_le hc1] at hx
        rw [catZ_cons, catD_cons, if_pos hx.2, if_pos hx.2]
        simp only [Complex.smul_re, Complex.smul_im, smul_eq_mul]
        ring
      rw [this]
      exact scale_integral hl c (fun r => (a.z r).re * (a.z' r).im - (a.z r).im * (a.z' r).re)
    have h2 : ∫ x in c1..e, ((catZ K c p (a :: r) x).re * (catD K c (a :: r) x).im
        - (catZ K c p (a :: r) x).im * (catD K c (a :: r) x).re)
        = ∫ x in c1..e, ((catZ K c1 (a.z 1) r x).re * (catD K c1 r x).im
        - (catZ K c1 (a.z 1) r x).im * (catD K c1 r x).re) := by
      refine intervalIntegral.integral_congr_ae (ae_of_all _ fun x hx => ?_)
      rw [uIoc_of_le hc1e] at hx
      rw [catZ_cons_ge hK a r h hx.1.le, catD_cons, if_neg (not_le.2 hx.1)]
    rw [h1, h2, IH]
    simp

/-- **Isoperimetric inequality for closed chains of `C¹` arcs.** If the arcs of `l` are
consecutive and form a closed curve, then `4π · (sum of signed areas) ≤ (total length)²`. -/
theorem chain_isoperimetric_cr {l : List Arc} (hl : l ≠ []) {p : ℂ} (hch : Chain p l p) :
    4 * π * (1 / 2 * (l.map Arc.cr).sum) ≤ (total l) ^ 2 := by
  have hT := total_pos l hl
  set T := total l with hTdef
  set K : ℝ := 1 / T with hKdef
  have hK : 0 < K := by positivity
  have hKT : K * T = 1 := by rw [hKdef]; field_simp
  have hsp1 : (0:ℝ) + K * T = 1 := by rw [hKT]; ring
  have hZc := catZ_cont hK l (c := 0) hch
  have hZ0 := catZ_start hK l (c := 0) hch
  have hZ1 : catZ K 0 p l 1 = p := by
    have := catZ_end hK l (c := 0) hch
    rwa [← hTdef, hsp1] at this
  have hD : MemLp (catD K 0 l) 2 (volume.restrict (Ioc (0:ℝ) 1)) := by
    refine MemLp.of_bound (C := 1 / K) (catD_meas l 0).aestronglyMeasurable ?_
    refine (ae_restrict_iff' measurableSet_Ioc).2 (ae_of_all _ fun x hx => ?_)
    have := catD_speed hK l 0 x (by rw [← hTdef, hsp1]; exact hx)
    exact this.le
  have hrel : ∀ n : ℤ, cf (catD K 0 l) n = 2 * π * Complex.I * n * cf (catZ K 0 p l) n := by
    intro n
    have h := catIBP hK l (c := 0) hch n
    rw [← hTdef, hsp1] at h
    rw [cf_eq_integral, cf_eq_integral]
    have e1 : Complex.exp (-(2 * π * Complex.I * n * ((1:ℝ):ℂ))) = 1 := by
      rw [show -(2 * π * Complex.I * n * ((1:ℝ):ℂ)) = (-n : ℤ) * (2 * π * Complex.I) by
        push_cast; ring]
      exact Complex.exp_int_mul_two_pi_mul_I _
    rw [h, e1, hZ1]
    simp [hZ0]
  have key := iso_abstract hZc hD hrel
  have hcr := catCross hK l (c := 0) (p := p) (q := p) hch
  rw [← hTdef, hsp1] at hcr
  rw [hcr] at key
  have hE : ∫ t in (0:ℝ)..1, ‖catD K 0 l t‖ ^ 2 = T ^ 2 := by
    have : ∫ t in (0:ℝ)..1, ‖catD K 0 l t‖ ^ 2 = ∫ t in (0:ℝ)..1, T ^ 2 := by
      refine intervalIntegral.integral_congr_ae (ae_of_all _ fun x hx => ?_)
      rw [uIoc_of_le zero_le_one] at hx
      rw [catD_speed hK l 0 x (by rw [← hTdef, hsp1]; exact hx), hKdef]
      simp
    rw [this]; simp
  rw [hE] at key
  exact key

theorem chain_isoperimetric {l : List Arc} (hl : l ≠ []) {p : ℂ} (hch : Chain p l p) :
    4 * π * (l.map Arc.area).sum ≤ (total l) ^ 2 := by
  have := chain_isoperimetric_cr hl hch
  have e : (l.map Arc.area).sum = 1 / 2 * (l.map Arc.cr).sum := by
    have : l.map Arc.area = l.map (fun a => 1 / 2 * a.cr) :=
      List.map_congr_left (fun a _ => a.area_eq)
    rw [this, List.sum_map_mul_left]
  rwa [e]

end cat

/-! ### Complex conjugation of arcs -/

/-- Complex conjugate of an arc. -/
def Arc.conj (a : Arc) : Arc where
  z := fun t => (starRingEnd ℂ) (a.z t)
  z' := fun t => (starRingEnd ℂ) (a.z' t)
  len := a.len
  pos := a.pos
  hd := fun t => Complex.conjCLE.hasFDerivAt.comp_hasDerivAt t (a.hd t)
  hc := Complex.continuous_conj.comp a.hc
  sp := fun t ht => by simpa using a.sp t ht

lemma Arc.cr_conj (a : Arc) : a.conj.cr = - a.cr := by
  unfold Arc.cr
  rw [← intervalIntegral.integral_neg]
  congr 1
  ext t
  simp [Arc.conj]
  ring

lemma Arc.area_conj (a : Arc) : a.conj.area = - a.area := by
  rw [Arc.area_eq, Arc.area_eq, Arc.cr_conj]; ring

lemma Chain.conj : ∀ {l : List Arc} {p q : ℂ}, Chain p l q →
    Chain ((starRingEnd ℂ) p) (l.map Arc.conj) ((starRingEnd ℂ) q)
  | [], p, q, h => by
    have h' : p = q := h
    show (starRingEnd ℂ) p = (starRingEnd ℂ) q
    rw [h']
  | a :: r, p, q, h => by
    refine ⟨?_, ?_⟩
    · show (starRingEnd ℂ) (a.z 0) = _
      rw [h.1]
    · exact Chain.conj h.2

lemma total_conj : ∀ l : List Arc, total (l.map Arc.conj) = total l
  | [] => by simp [total]
  | a :: r => by
    simp only [List.map_cons, total_cons, total_conj r]
    rfl

lemma sum_area_conj : ∀ l : List Arc,
    ((l.map Arc.conj).map Arc.area).sum = -(l.map Arc.area).sum
  | [] => by simp
  | a :: r => by
    simp only [List.map_cons, List.sum_cons, sum_area_conj r, Arc.area_conj]
    ring

/-- `4π |A| ≤ L²` for closed chains of arcs. -/
theorem chain_isoperimetric_abs {l : List Arc} (hl : l ≠ []) {p : ℂ} (hch : Chain p l p) :
    4 * π * |(l.map Arc.area).sum| ≤ (total l) ^ 2 := by
  have h1 := chain_isoperimetric hl hch
  have h2 := chain_isoperimetric (l := l.map Arc.conj) (by simpa using hl) hch.conj
  rw [sum_area_conj, total_conj] at h2
  have hp := Real.pi_pos
  rcases abs_cases ((l.map Arc.area).sum) with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h] <;> nlinarith

end

end Sq3Proof
