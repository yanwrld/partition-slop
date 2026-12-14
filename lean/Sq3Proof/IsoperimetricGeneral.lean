import Sq3Proof.Isoperimetric

open MeasureTheory Set Filter Topology Real

namespace Sq3Proof

/-- **Isoperimetric inequality, signed form, no constant-speed assumption.**
For a C¹ closed curve with `z' ≠ 0` on `[0,1]`: `4π A ≤ (∫₀¹ ‖z'‖)²`.
Proof: reparametrise by normalised arc length (inverse of `S t = ℓ⁻¹ ∫₀ᵗ v`, where `v` is the speed
clamped to `[0,1]`), apply the energy form, and use the change of variables for the area. -/
theorem isoperimetric_general {z z' : ℝ → ℂ} (hz : ∀ t, HasDerivAt z (z' t) t)
    (hz' : Continuous z') (hper : z 1 = z 0) (hne : ∀ t ∈ Icc (0:ℝ) 1, z' t ≠ 0) :
    4 * π * signedArea z z' ≤ (∫ t in (0:ℝ)..1, ‖z' t‖) ^ 2 := by
  have hzc : Continuous z := continuous_iff_continuousAt.2 fun t => (hz t).continuousAt
  set cl : ℝ → ℝ := fun t => max 0 (min t 1) with hcl
  have hclc : Continuous cl := continuous_const.max (continuous_id.min continuous_const)
  have hclmem : ∀ t, cl t ∈ Icc (0:ℝ) 1 := fun t =>
    ⟨le_max_left _ _, max_le zero_le_one (min_le_right _ _)⟩
  have hclid : ∀ t ∈ Icc (0:ℝ) 1, cl t = t := fun t ht => by
    simp only [hcl, min_eq_left ht.2, max_eq_right ht.1]
  set v : ℝ → ℝ := fun t => ‖z' (cl t)‖ with hv
  have hvc : Continuous v := hz'.norm.comp hclc
  have hvpos : ∀ t, 0 < v t := fun t => norm_pos_iff.2 (hne _ (hclmem t))
  obtain ⟨t0, ht0, hmin⟩ := (isCompact_Icc (a := (0:ℝ)) (b := 1)).exists_isMinOn
    (nonempty_Icc.2 zero_le_one) hz'.norm.continuousOn
  set c : ℝ := ‖z' t0‖ with hc
  have hcpos : 0 < c := norm_pos_iff.2 (hne _ ht0)
  have hcv : ∀ t, c ≤ v t := fun t => hmin (hclmem t)
  set ℓ : ℝ := ∫ t in (0:ℝ)..1, ‖z' t‖ with hℓ
  have hvint : ∫ t in (0:ℝ)..1, v t = ℓ := by
    apply intervalIntegral.integral_congr
    intro t ht
    rw [uIcc_of_le zero_le_one] at ht
    simp only [hv, hclid t ht]
  have hℓpos : 0 < ℓ := by
    rw [← hvint]
    have := intervalIntegral.integral_mono_on (zero_le_one' ℝ)
      (intervalIntegrable_const (c := c)) (hvc.intervalIntegrable (μ := volume) 0 1)
      (fun t _ => hcv t)
    simp at this
    linarith
  -- arc-length function
  set S : ℝ → ℝ := fun t => (∫ s in (0:ℝ)..t, v s) / ℓ with hS
  have hSd : ∀ t, HasDerivAt S (v t / ℓ) t := fun t =>
    ((hvc.integral_hasStrictDerivAt 0 t).hasDerivAt).div_const ℓ
  have hS0 : S 0 = 0 := by simp [hS]
  have hS1 : S 1 = 1 := by simp only [hS, hvint]; field_simp
  have hmono : StrictMono S := strictMono_of_hasDerivAt_pos hSd (fun t => div_pos (hvpos t) hℓpos)
  have hg : Monotone (fun t => S t - c / ℓ * t) := by
    apply monotone_of_hasDerivAt_nonneg (f' := fun t => v t / ℓ - c / ℓ)
    · intro t
      have := (hSd t).sub ((hasDerivAt_id' t).const_mul (c / ℓ))
      rw [mul_one] at this
      exact this
    · intro t
      have := hcv t
      show 0 ≤ v t / ℓ - c / ℓ
      have : c / ℓ ≤ v t / ℓ := div_le_div_of_nonneg_right this hℓpos.le
      linarith
  have hlow : ∀ t, 0 ≤ t → c / ℓ * t ≤ S t := fun t ht => by
    have := hg ht; simp [hS0] at this; linarith
  have hup : ∀ t, t ≤ 0 → S t ≤ c / ℓ * t := fun t ht => by
    have := hg ht; simp [hS0] at this; linarith
  have hcl0 : 0 < c / ℓ := div_pos hcpos hℓpos
  have hSc : Continuous S := continuous_iff_continuousAt.2 fun t => (hSd t).continuousAt
  have hsurj : Function.Surjective S := by
    apply hSc.surjective
    · refine tendsto_atTop_mono' _ ?_ (tendsto_id.const_mul_atTop hcl0)
      filter_upwards [eventually_ge_atTop 0] with t ht using hlow t ht
    · refine tendsto_atBot_mono' _ ?_ (tendsto_id.const_mul_atBot hcl0)
      filter_upwards [eventually_le_atBot 0] with t ht using hup t ht
  let e : ℝ ≃o ℝ := StrictMono.orderIsoOfSurjective S hmono hsurj
  set σ : ℝ → ℝ := (e.symm : ℝ → ℝ) with hσ
  have hσS : ∀ u, S (σ u) = u := fun u => e.apply_symm_apply u
  have hσc : Continuous σ := e.symm.continuous
  have hσ0 : σ 0 = 0 := by
    have : σ (S 0) = 0 := e.symm_apply_apply 0
    rwa [hS0] at this
  have hσ1 : σ 1 = 1 := by
    have : σ (S 1) = 1 := e.symm_apply_apply 1
    rwa [hS1] at this
  have hσmono : Monotone σ := e.symm.monotone
  have hσI : ∀ u ∈ Icc (0:ℝ) 1, σ u ∈ Icc (0:ℝ) 1 := fun u hu =>
    ⟨hσ0 ▸ hσmono hu.1, hσ1 ▸ hσmono hu.2⟩
  set k : ℝ → ℝ := fun u => (v (σ u) / ℓ)⁻¹ with hk
  have hkc : Continuous k := (((hvc.comp hσc).div_const ℓ).inv₀ fun u =>
    (div_pos (hvpos _) hℓpos).ne')
  have hσd : ∀ u, HasDerivAt σ (k u) u := fun u =>
    HasDerivAt.of_local_left_inverse hσc.continuousAt (hSd (σ u))
      (div_pos (hvpos _) hℓpos).ne' (Eventually.of_forall hσS)
  set w : ℝ → ℂ := fun u => z (σ u) with hw
  set w' : ℝ → ℂ := fun u => k u • z' (σ u) with hw'
  have hwd : ∀ u, HasDerivAt w (w' u) u := fun u => (hz (σ u)).scomp u (hσd u)
  have hw'c : Continuous w' := hkc.smul (hz'.comp hσc)
  have hwper : w 1 = w 0 := by simp [hw, hσ0, hσ1, hper]
  have hE := isoperimetric_energy hwd hw'c hwper
  have hnorm : ∀ u ∈ Icc (0:ℝ) 1, ‖w' u‖ = ℓ := by
    intro u hu
    have h1 := hσI u hu
    have hvv : v (σ u) = ‖z' (σ u)‖ := by simp only [hv, hclid _ h1]
    have hpos : 0 < ‖z' (σ u)‖ := norm_pos_iff.2 (hne _ h1)
    simp only [hw', hk, norm_smul, Real.norm_eq_abs, hvv]
    rw [abs_of_pos (inv_pos.2 (div_pos hpos hℓpos))]
    field_simp
  have hEint : ∫ u in (0:ℝ)..1, ‖w' u‖ ^ 2 = ℓ ^ 2 := by
    rw [intervalIntegral.integral_congr (g := fun _ => ℓ ^ 2) (fun u hu => by
      rw [uIcc_of_le zero_le_one] at hu
      simp only [hnorm u hu])]
    simp
  have hArea : signedArea w w' = signedArea z z' := by
    unfold signedArea
    congr 1
    set g : ℝ → ℝ := fun t => (z t).re * (z' t).im - (z t).im * (z' t).re with hgdef
    have hgc : Continuous g :=
      ((Complex.continuous_re.comp hzc).mul (Complex.continuous_im.comp hz')).sub
        ((Complex.continuous_im.comp hzc).mul (Complex.continuous_re.comp hz'))
    have := intervalIntegral.integral_comp_mul_deriv (a := 0) (b := 1) (f := σ) (f' := k)
      (g := g) (fun x _ => hσd x) hkc.continuousOn hgc
    rw [hσ0, hσ1] at this
    rw [← this]
    apply intervalIntegral.integral_congr
    intro u _
    simp only [hw, hw', hgdef, Function.comp, Complex.smul_re, Complex.smul_im, smul_eq_mul]
    ring
  rw [hArea] at hE
  rw [hEint] at hE
  exact hE

/-- Absolute-value form: `4π |A| ≤ (∫₀¹ ‖z'‖)²` for a C¹ closed curve with `z' ≠ 0` on `[0,1]`. -/
theorem isoperimetric_general_abs {z z' : ℝ → ℂ} (hz : ∀ t, HasDerivAt z (z' t) t)
    (hz' : Continuous z') (hper : z 1 = z 0) (hne : ∀ t ∈ Icc (0:ℝ) 1, z' t ≠ 0) :
    4 * π * |signedArea z z'| ≤ (∫ t in (0:ℝ)..1, ‖z' t‖) ^ 2 := by
  have h1 := isoperimetric_general hz hz' hper hne
  have hz2 : ∀ t, HasDerivAt (fun s => (starRingEnd ℂ) (z s)) ((starRingEnd ℂ) (z' t)) t :=
    fun t => (Complex.conjCLE.hasFDerivAt.comp_hasDerivAt t (hz t))
  have h2 := isoperimetric_general (z := fun s => (starRingEnd ℂ) (z s))
    (z' := fun s => (starRingEnd ℂ) (z' s)) hz2 (Complex.continuous_conj.comp hz')
    (by simp [hper]) (fun t ht => by simpa using hne t ht)
  have e : signedArea (fun s => (starRingEnd ℂ) (z s)) (fun s => (starRingEnd ℂ) (z' s))
      = - signedArea z z' := by
    unfold signedArea
    rw [← mul_neg, ← intervalIntegral.integral_neg]
    congr 2
    ext t; simp; ring
  rw [e] at h2
  simp only [Complex.norm_conj] at h2
  have hp := Real.pi_pos
  rcases abs_cases (signedArea z z') with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h] <;> nlinarith


/-! ### The length `∫₀¹ ‖z'‖` is Mathlib's variation `eVariationOn z (Icc 0 1)` -/

section length

variable {z z' : ℝ → ℂ}

private lemma F_sub (hz' : Continuous z') (a b : ℝ) :
    (∫ s in (0:ℝ)..b, ‖z' s‖) - (∫ s in (0:ℝ)..a, ‖z' s‖) = ∫ s in a..b, ‖z' s‖ :=
  intervalIntegral.integral_interval_sub_left (hz'.norm.intervalIntegrable _ _)
    (hz'.norm.intervalIntegrable _ _)

private lemma norm_sub_le_int (hz : ∀ t, HasDerivAt z (z' t) t) (hz' : Continuous z')
    {a b : ℝ} (hab : a ≤ b) : ‖z b - z a‖ ≤ ∫ t in a..b, ‖z' t‖ := by
  have := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hz t)
    (hz'.intervalIntegrable a b)
  rw [← this]
  exact intervalIntegral.norm_integral_le_integral_norm hab

private lemma eVar_le (hz : ∀ t, HasDerivAt z (z' t) t) (hz' : Continuous z')
    {a b : ℝ} (hab : a ≤ b) :
    eVariationOn z (Icc a b) ≤ ENNReal.ofReal (∫ t in a..b, ‖z' t‖) := by
  set F : ℝ → ℝ := fun t => ∫ s in (0:ℝ)..t, ‖z' s‖ with hF
  have hFm : Monotone F := fun x y hxy => by
    have := F_sub hz' x y
    have h0 : 0 ≤ ∫ s in x..y, ‖z' s‖ :=
      intervalIntegral.integral_nonneg hxy (fun _ _ => norm_nonneg _)
    simp only [hF]; linarith
  have hFab : F b - F a = ∫ t in a..b, ‖z' t‖ := F_sub hz' a b
  have hmon : MonotoneOn F (Icc a b) := hFm.monotoneOn _
  have h1 := (hmon.eVariationOn_eq (a := a) (b := b) ⟨le_rfl, hab⟩ ⟨hab, le_rfl⟩).le
  rw [inter_self, hFab] at h1
  refine le_trans ?_ h1
  refine iSup_le fun p => ?_
  obtain ⟨n, u, hu, us⟩ := p
  refine le_trans (Finset.sum_le_sum fun i _ => ?_) (eVariationOn.sum_le (f := F) (n := n) hu us)
  have hle : u i ≤ u (i + 1) := hu (Nat.le_succ i)
  rw [edist_dist, edist_dist, dist_eq_norm, Real.dist_eq]
  apply ENNReal.ofReal_le_ofReal
  have := norm_sub_le_int hz hz' hle
  have h2 := F_sub hz' (u i) (u (i + 1))
  have h3 : 0 ≤ F (u (i + 1)) - F (u i) := sub_nonneg.2 (hFm hle)
  rw [abs_of_nonneg h3]
  have h2' : F (u (i + 1)) - F (u i) = ∫ t in u i..u (i + 1), ‖z' t‖ := h2
  linarith

private lemma local_est (hz : ∀ t, HasDerivAt z (z' t) t) (hz' : Continuous z') {ε : ℝ}
    {a b : ℝ} (hab : a ≤ b) (hε : ∀ t ∈ Icc a b, ‖z' t - z' a‖ ≤ ε) :
    ∫ t in a..b, ‖z' t‖ ≤ ‖z b - z a‖ + 2 * ε * (b - a) := by
  have h1 : ∫ t in a..b, ‖z' t‖ ≤ ∫ t in a..b, (‖z' a‖ + ε) :=
    intervalIntegral.integral_mono_on hab (hz'.norm.intervalIntegrable _ _)
      intervalIntegrable_const (fun t ht => by
        have := norm_sub_norm_le (z' t) (z' a)
        linarith [hε t ht])
  have h2 : ‖∫ t in a..b, (z' t - z' a)‖ ≤ ε * |b - a| :=
    intervalIntegral.norm_integral_le_of_norm_le_const (fun t ht => by
      rw [uIoc_of_le hab] at ht
      exact hε t ⟨ht.1.le, ht.2⟩)
  have h3 : ∫ t in a..b, (z' t - z' a) = (z b - z a) - (b - a) • z' a := by
    rw [intervalIntegral.integral_sub (hz'.intervalIntegrable a b) intervalIntegrable_const,
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hz t)
        (hz'.intervalIntegrable a b)]
    simp
  rw [h3] at h2
  have h4 : ‖(b - a) • z' a‖ ≤ ‖z b - z a‖ + ‖(z b - z a) - (b - a) • z' a‖ := by
    have := norm_sub_le (z b - z a) ((z b - z a) - (b - a) • z' a)
    rwa [sub_sub_cancel] at this
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.2 hab)] at h4
  rw [abs_of_nonneg (sub_nonneg.2 hab)] at h2
  simp only [intervalIntegral.integral_const, smul_eq_mul] at h1
  nlinarith

/-- **Length of a C¹ curve.** For a C¹ curve `z : ℝ → ℂ`, Mathlib's variation of `z` on `[0,1]`
equals `∫₀¹ ‖z'‖`.  (No nonvanishing assumption is needed.) -/
theorem eVariationOn_eq_integral (hz : ∀ t, HasDerivAt z (z' t) t) (hz' : Continuous z') :
    eVariationOn z (Icc (0:ℝ) 1) = ENNReal.ofReal (∫ t in (0:ℝ)..1, ‖z' t‖) := by
  refine le_antisymm (eVar_le hz hz' zero_le_one) ?_
  -- lower bound
  have hunif := (isCompact_Icc (a := (0:ℝ)) (b := 1)).uniformContinuousOn_of_continuous
    hz'.continuousOn
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_
  have hε' : (0:ℝ) < (ε:ℝ) / 4 := by positivity
  obtain ⟨δ, hδ, hδ'⟩ := Metric.uniformContinuousOn_iff.1 hunif ((ε:ℝ) / 4) hε'
  obtain ⟨n, hn⟩ := exists_nat_gt (1 / δ)
  have hnpos : 0 < n := by
    have : (0:ℝ) < n := lt_trans (by positivity) hn
    exact_mod_cast this
  have hnR : (0:ℝ) < n := by exact_mod_cast hnpos
  set I : ℕ → ℝ := fun i => (i:ℝ) / n with hI
  have hIm : Monotone I := fun i j hij => by
    simp only [hI]; gcongr
  have hI0 : I 0 = 0 := by simp [hI]
  have hIn : I n = 1 := by simp only [hI]; exact div_self hnR.ne'
  have hstep : ∀ i, I (i + 1) - I i = 1 / n := fun i => by
    simp only [hI]; push_cast; field_simp; ring
  have hsmall : (1:ℝ) / n < δ := by
    rw [div_lt_iff₀ hnR]
    rw [div_lt_iff₀ hδ] at hn
    linarith
  have hsum := eVariationOn.sum' z hIm (n := n)
  rw [hI0, hIn] at hsum
  have hbound : ∀ i ∈ Finset.range n, ENNReal.ofReal (∫ t in I i..I (i + 1), ‖z' t‖) ≤
      eVariationOn z (Icc (I i) (I (i + 1))) + ENNReal.ofReal ((ε:ℝ) / 2 / n) := by
    intro i hi
    have hi' : i < n := Finset.mem_range.1 hi
    have hle : I i ≤ I (i + 1) := hIm (Nat.le_succ i)
    have hIi : I (i + 1) ≤ 1 := by
      rw [← hIn]; exact hIm (by omega)
    have hIi0 : 0 ≤ I i := by rw [← hI0]; exact hIm (Nat.zero_le _)
    have hest := local_est hz hz' hle (ε := (ε:ℝ) / 4) (fun t ht => by
      have := hδ' t ⟨le_trans hIi0 ht.1, le_trans ht.2 hIi⟩ (I i) ⟨hIi0, le_trans hle hIi⟩ (by
        rw [Real.dist_eq, abs_lt]
        have := hstep i
        constructor <;> linarith [ht.1, ht.2])
      rw [dist_eq_norm] at this
      exact this.le)
    have hed : edist (z (I (i + 1))) (z (I i)) ≤ eVariationOn z (Icc (I i) (I (i + 1))) := by
      have := eVariationOn.edist_le z (s := Icc (I i) (I (i + 1))) ⟨le_rfl, hle⟩ ⟨hle, le_rfl⟩
      rwa [edist_comm] at this
    have hr : ENNReal.ofReal ‖z (I (i + 1)) - z (I i)‖ ≤ eVariationOn z (Icc (I i) (I (i + 1))) := by
      rw [← dist_eq_norm, ← edist_dist]; exact hed
    calc ENNReal.ofReal (∫ t in I i..I (i + 1), ‖z' t‖)
        ≤ ENNReal.ofReal (‖z (I (i + 1)) - z (I i)‖ + (ε:ℝ) / 2 / n) := by
          apply ENNReal.ofReal_le_ofReal
          have := hstep i
          have e : 2 * ((ε:ℝ) / 4) * (I (i + 1) - I i) = (ε:ℝ) / 2 / n := by
            rw [this]; field_simp; ring
          linarith
      _ ≤ _ := by
          rw [ENNReal.ofReal_add (norm_nonneg _) (by positivity)]
          exact add_le_add hr le_rfl
  have hF : ENNReal.ofReal (∫ t in (0:ℝ)..1, ‖z' t‖) =
      ∑ i ∈ Finset.range n, ENNReal.ofReal (∫ t in I i..I (i + 1), ‖z' t‖) := by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ =>
      intervalIntegral.integral_nonneg (hIm (Nat.le_succ i)) (fun _ _ => norm_nonneg _))]
    congr 1
    have : ∀ i, ∫ t in I i..I (i + 1), ‖z' t‖
        = (∫ s in (0:ℝ)..I (i + 1), ‖z' s‖) - ∫ s in (0:ℝ)..I i, ‖z' s‖ :=
      fun i => (F_sub hz' _ _).symm
    simp_rw [this]
    rw [Finset.sum_range_sub (fun i => ∫ s in (0:ℝ)..I i, ‖z' s‖), hI0, hIn]
    simp
  calc ENNReal.ofReal (∫ t in (0:ℝ)..1, ‖z' t‖)
      = ∑ i ∈ Finset.range n, ENNReal.ofReal (∫ t in I i..I (i + 1), ‖z' t‖) := hF
    _ ≤ ∑ i ∈ Finset.range n, (eVariationOn z (Icc (I i) (I (i + 1)))
          + ENNReal.ofReal ((ε:ℝ) / 2 / n)) := Finset.sum_le_sum hbound
    _ = eVariationOn z (Icc 0 1) + ENNReal.ofReal ((ε:ℝ) / 2) := by
        rw [Finset.sum_add_distrib, hsum, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
          ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]
        rw [mul_div_cancel₀ _ hnR.ne']
    _ ≤ eVariationOn z (Icc 0 1) + ε := by
        gcongr
        rw [← ENNReal.ofReal_coe_nnreal]
        apply ENNReal.ofReal_le_ofReal
        linarith [hε'.le]

/-- Length of a C¹ closed curve with nonvanishing derivative: isoperimetric inequality in terms of
Mathlib's variation. -/
theorem isoperimetric_general_eVariationOn {z z' : ℝ → ℂ} (hz : ∀ t, HasDerivAt z (z' t) t)
    (hz' : Continuous z') (hper : z 1 = z 0) (hne : ∀ t ∈ Icc (0:ℝ) 1, z' t ≠ 0) :
    4 * π * |signedArea z z'| ≤ (eVariationOn z (Icc (0:ℝ) 1)).toReal ^ 2 := by
  rw [eVariationOn_eq_integral hz hz', ENNReal.toReal_ofReal
    (intervalIntegral.integral_nonneg zero_le_one (fun _ _ => norm_nonneg _))]
  exact isoperimetric_general_abs hz hz' hper hne

end length

end Sq3Proof
