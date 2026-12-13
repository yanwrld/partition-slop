import Sq3Proof.Isoperimetric
import Sq3Proof.IsoperimetricGeneral
import Sq3Proof.Dido

/-!
# Reflection lemma (C¹ version of Lemma 4.3 of `square3.tex`)

* `reflect_half`: a `C¹` constant-speed arc with both ends on the real axis satisfies
  `2π |A| ≤ ℓ²`, where `A = signedArea γ γ'` (the chord term of `dido` vanishes).
* `reflect_corner`: arc from the real axis to the imaginary axis, meeting the latter at a right
  angle: `π |A| ≤ ℓ²`.
-/

open MeasureTheory Set Complex
open scoped Real Interval

namespace Sq3Proof

noncomputable section

/-- Mirror image of an arc across the real axis, traversed backwards. -/
def mirrorRev (γ : ℝ → ℂ) : ℝ → ℂ := fun t => (starRingEnd ℂ) (γ (1 - t))
def mirrorRev' (γ' : ℝ → ℂ) : ℝ → ℂ := fun t => -(starRingEnd ℂ) (γ' (1 - t))

lemma mirrorRev_hasDerivAt {γ γ' : ℝ → ℂ} (hγ : ∀ t, HasDerivAt γ (γ' t) t) (t : ℝ) :
    HasDerivAt (mirrorRev γ) (mirrorRev' γ' t) t := by
  have h1 : HasDerivAt (fun x : ℝ => γ (1 - x)) ((-1 : ℝ) • γ' (1 - t)) t :=
    HasDerivAt.scomp t (hγ (1 - t)) ((hasDerivAt_id' t).const_sub 1)
  have h2 := Complex.conjCLE.hasFDerivAt.comp_hasDerivAt t h1
  have h3 : HasDerivAt (mirrorRev γ) (mirrorRev' γ' t) t := by
    have h4 : HasDerivAt (fun x : ℝ => (starRingEnd ℂ) (γ (1 - x))) (-(starRingEnd ℂ) (γ' (1 - t))) t := by
      simpa [Function.comp_def] using h2
    exact h4
  exact h3

lemma mirrorRev_area {γ γ' : ℝ → ℂ} :
    ∫ t in (0:ℝ)..1, (((mirrorRev γ) t).re * ((mirrorRev' γ') t).im
        - ((mirrorRev γ) t).im * ((mirrorRev' γ') t).re)
      = ∫ t in (0:ℝ)..1, ((γ t).re * (γ' t).im - (γ t).im * (γ' t).re) := by
  have : ∀ t, (((mirrorRev γ) t).re * ((mirrorRev' γ') t).im
        - ((mirrorRev γ) t).im * ((mirrorRev' γ') t).re)
      = (fun r => (γ r).re * (γ' r).im - (γ r).im * (γ' r).re) (1 - t) := by
    intro t; simp [mirrorRev, mirrorRev']
  simp_rw [this]
  rw [intervalIntegral.integral_comp_sub_left (fun r => (γ r).re * (γ' r).im - (γ r).im * (γ' r).re) 1]
  simp

/-- **Half-plane reflection lemma.** A `C¹` arc `γ` on `[0,1]` of constant speed `ℓ` with both ends
on the real axis satisfies `2π |A| ≤ ℓ²`, where `A = signedArea γ γ'` is the signed area enclosed
by `γ` and the segment of the axis joining its ends. (Unfolding: `γ` followed by its mirror image
is a closed curve of length `2ℓ` and area `2A`.) No sign condition on `Im γ` is needed. -/
theorem reflect_half_signed {γ γ' : ℝ → ℂ} (hγ : ∀ t, HasDerivAt γ (γ' t) t) (hγ' : Continuous γ')
    {ℓ : ℝ} (hsp : ∀ t ∈ Icc (0:ℝ) 1, ‖γ' t‖ = ℓ)
    (h0 : (γ 0).im = 0) (h1 : (γ 1).im = 0) :
    2 * π * signedArea γ γ' ≤ ℓ ^ 2 := by
  have hℓ0 : 0 ≤ ℓ := by rw [← hsp 0 ⟨le_rfl, zero_le_one⟩]; exact norm_nonneg _
  rcases hℓ0.eq_or_lt with hz | hℓ
  · have : signedArea γ γ' = 0 := by
      unfold signedArea
      have : ∫ t in (0:ℝ)..1, ((γ t).re * (γ' t).im - (γ t).im * (γ' t).re) = ∫ t in (0:ℝ)..1, (0:ℝ) := by
        refine intervalIntegral.integral_congr fun t ht => ?_
        rw [Set.uIcc_of_le zero_le_one] at ht
        have := hsp t ht
        rw [← hz] at this
        have h : γ' t = 0 := norm_eq_zero.1 this
        simp [h]
      rw [this]; simp
    rw [this, ← hz]; simp
  · have hγc : Continuous γ := continuous_iff_continuousAt.2 fun t => (hγ t).continuousAt
    have hC := mirrorRev_hasDerivAt hγ
    have hC' : Continuous (mirrorRev' γ') := by
      unfold mirrorRev'; fun_prop
    have key := concat_isoperimetric (C := mirrorRev γ) (C' := mirrorRev' γ') (μ := ℓ) hγ hγ' hC hC'
      (by
        have : (γ 1) = (starRingEnd ℂ) (γ 1) := by
          apply Complex.ext <;> simp [h1]
        simp [mirrorRev]; exact this.symm)
      (by
        have : (γ 0) = (starRingEnd ℂ) (γ 0) := by
          apply Complex.ext <;> simp [h0]
        simp [mirrorRev]; exact this.symm)
      hℓ hℓ hsp
      (fun t ht => by
        simp only [mirrorRev', norm_neg, Complex.norm_conj]
        exact hsp (1 - t) ⟨by linarith [ht.2], by linarith [ht.1]⟩)
    rw [mirrorRev_area] at key
    have hp := Real.pi_pos
    unfold signedArea at key ⊢
    nlinarith [key]

/-- Absolute-value form of the half-plane reflection lemma: `2π |A| ≤ ℓ²`. -/
theorem reflect_half {γ γ' : ℝ → ℂ} (hγ : ∀ t, HasDerivAt γ (γ' t) t) (hγ' : Continuous γ')
    {ℓ : ℝ} (hsp : ∀ t ∈ Icc (0:ℝ) 1, ‖γ' t‖ = ℓ)
    (h0 : (γ 0).im = 0) (h1 : (γ 1).im = 0) :
    2 * π * |signedArea γ γ'| ≤ ℓ ^ 2 := by
  have a := reflect_half_signed hγ hγ' hsp h0 h1
  have hz2 : ∀ t, HasDerivAt (fun s => (starRingEnd ℂ) (γ s)) ((starRingEnd ℂ) (γ' t)) t :=
    fun t => (Complex.conjCLE.hasFDerivAt.comp_hasDerivAt t (hγ t))
  have b := reflect_half_signed (γ := fun s => (starRingEnd ℂ) (γ s))
    (γ' := fun s => (starRingEnd ℂ) (γ' s)) hz2 (Complex.continuous_conj.comp hγ') (ℓ := ℓ)
    (fun t ht => by simpa using hsp t ht) (by simp [h0]) (by simp [h1])
  rw [signedArea_conj] at b
  have hp := Real.pi_pos
  rcases abs_cases (signedArea γ γ') with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h] <;> nlinarith

/-- Dido form: with the chord term (which vanishes for ends on the axis), `A` is the area enclosed
by `γ` and the axis segment. -/
theorem reflect_half_chord {γ γ' : ℝ → ℂ} (hγ : ∀ t, HasDerivAt γ (γ' t) t) (hγ' : Continuous γ')
    {ℓ : ℝ} (hsp : ∀ t ∈ Icc (0:ℝ) 1, ‖γ' t‖ = ℓ)
    (h0 : (γ 0).im = 0) (h1 : (γ 1).im = 0) :
    2 * π * |signedArea γ γ' + (1 / 2) * ((γ 1).re * (γ 0).im - (γ 1).im * (γ 0).re)| ≤ ℓ ^ 2 := by
  rw [h0, h1]; simpa using reflect_half hγ hγ' hsp h0 h1


/-! ### Gluing two `C¹` arcs into one `C¹` arc -/

/-- Two arcs `γ` then `δ` (with matching position and velocity at the junction) glued into one
arc on `[0,1]` (each run at double speed). -/
def glue (γ δ : ℝ → ℂ) : ℝ → ℂ := fun t => if t ≤ 1 / 2 then γ (2 * t) else δ (2 * t - 1)
def glue' (γ' δ' : ℝ → ℂ) : ℝ → ℂ :=
  fun t => if t ≤ 1 / 2 then (2:ℝ) • γ' (2 * t) else (2:ℝ) • δ' (2 * t - 1)

lemma glue_left {γ δ : ℝ → ℂ} {t : ℝ} (h : t ≤ 1 / 2) : glue γ δ t = γ (2 * t) := by
  unfold glue; rw [if_pos h]
lemma glue_right {γ δ : ℝ → ℂ} {t : ℝ} (h : 1 / 2 < t) : glue γ δ t = δ (2 * t - 1) := by
  unfold glue; rw [if_neg (not_le.2 h)]
lemma glue'_left {γ' δ' : ℝ → ℂ} {t : ℝ} (h : t ≤ 1 / 2) :
    glue' γ' δ' t = (2:ℝ) • γ' (2 * t) := by
  unfold glue'; rw [if_pos h]
lemma glue'_right {γ' δ' : ℝ → ℂ} {t : ℝ} (h : 1 / 2 < t) :
    glue' γ' δ' t = (2:ℝ) • δ' (2 * t - 1) := by
  unfold glue'; rw [if_neg (not_le.2 h)]

lemma glue_hasDerivAt {γ γ' δ δ' : ℝ → ℂ} (hγ : ∀ t, HasDerivAt γ (γ' t) t)
    (hδ : ∀ t, HasDerivAt δ (δ' t) t) (hp : δ 0 = γ 1) (hv : δ' 0 = γ' 1) (t : ℝ) :
    HasDerivAt (glue γ δ) (glue' γ' δ' t) t := by
  have hL : ∀ x, HasDerivAt (fun y : ℝ => γ (2 * y)) ((2:ℝ) • γ' (2 * x)) x := fun x => by
    have hh : HasDerivAt (fun y : ℝ => 2 * y) (2:ℝ) x := by
      simpa using (hasDerivAt_id' x).const_mul (2:ℝ)
    exact HasDerivAt.scomp x (hγ (2 * x)) hh
  have hR : ∀ x, HasDerivAt (fun y : ℝ => δ (2 * y - 1)) ((2:ℝ) • δ' (2 * x - 1)) x := fun x => by
    have hh : HasDerivAt (fun y : ℝ => 2 * y - 1) (2:ℝ) x := by
      simpa using ((hasDerivAt_id' x).const_mul (2:ℝ)).sub_const 1
    exact HasDerivAt.scomp x (hδ (2 * x - 1)) hh
  rcases lt_trichotomy t (1 / 2) with h | h | h
  · refine (hL t).congr_of_eventuallyEq ?_ |>.congr_deriv (glue'_left h.le).symm
    filter_upwards [Iio_mem_nhds h] with x hx
    exact glue_left (le_of_lt (mem_Iio.1 hx))
  · subst h
    have e1 : HasDerivWithinAt (glue γ δ) ((2:ℝ) • γ' 1) (Iic (1 / 2)) (1 / 2) := by
      have := (hL (1 / 2)).hasDerivWithinAt (s := Iic (1 / 2))
      norm_num at this
      refine this.congr (fun x hx => glue_left hx) ?_
      rw [glue_left le_rfl]
    have e2 : HasDerivWithinAt (glue γ δ) ((2:ℝ) • γ' 1) (Ici (1 / 2)) (1 / 2) := by
      have := (hR (1 / 2)).hasDerivWithinAt (s := Ici (1 / 2))
      norm_num at this
      rw [hv] at this
      refine this.congr (fun x hx => ?_) ?_
      · by_cases h : x ≤ 1 / 2
        · have : x = 1 / 2 := le_antisymm h hx
          subst this; rw [glue_left le_rfl]; norm_num [hp]
        · exact glue_right (not_le.1 h)
      · rw [glue_left le_rfl]; norm_num [hp]
    have := e1.union e2
    rw [Iic_union_Ici, hasDerivWithinAt_univ] at this
    refine this.congr_deriv ?_
    rw [glue'_left le_rfl]; norm_num
  · refine (hR t).congr_of_eventuallyEq ?_ |>.congr_deriv (glue'_right h).symm
    filter_upwards [Ioi_mem_nhds h] with x hx
    exact glue_right (mem_Ioi.1 hx)

lemma glue_area {γ γ' δ δ' : ℝ → ℂ} (hγ : ∀ t, HasDerivAt γ (γ' t) t) (hγ' : Continuous γ')
    (hδ : ∀ t, HasDerivAt δ (δ' t) t) (hδ' : Continuous δ')
    (hp : δ 0 = γ 1) (hv : δ' 0 = γ' 1) :
    signedArea (glue γ δ) (glue' γ' δ') = signedArea γ γ' + signedArea δ δ' := by
  have hγc : Continuous γ := continuous_iff_continuousAt.2 fun t => (hγ t).continuousAt
  have hδc : Continuous δ := continuous_iff_continuousAt.2 fun t => (hδ t).continuousAt
  set g : ℝ → ℝ := fun r => (γ r).re * (γ' r).im - (γ r).im * (γ' r).re with hg
  set k : ℝ → ℝ := fun r => (δ r).re * (δ' r).im - (δ r).im * (δ' r).re with hk
  have gc : Continuous g := by
    simp only [hg]
    exact ((Complex.continuous_re.comp hγc).mul (Complex.continuous_im.comp hγ')).sub
      ((Complex.continuous_im.comp hγc).mul (Complex.continuous_re.comp hγ'))
  have kc : Continuous k := by
    simp only [hk]
    exact ((Complex.continuous_re.comp hδc).mul (Complex.continuous_im.comp hδ')).sub
      ((Complex.continuous_im.comp hδc).mul (Complex.continuous_re.comp hδ'))
  set F : ℝ → ℝ := fun t => if t ≤ 1 / 2 then 2 * g (2 * t) else 2 * k (2 * t - 1) with hF
  have hFc : Continuous F := by
    refine Continuous.if_le (by fun_prop) (by fun_prop) continuous_id continuous_const ?_
    intro x hx
    have hx : x = 1 / 2 := hx
    subst hx
    norm_num [hg, hk, hp, hv]
  have hint : ∀ t, ((glue γ δ) t).re * ((glue' γ' δ') t).im - ((glue γ δ) t).im * ((glue' γ' δ') t).re = F t := by
    intro t
    by_cases h : t ≤ 1 / 2
    · simp only [glue, glue', hF, hg, h, ite_true, Complex.smul_re, Complex.smul_im, smul_eq_mul]; ring
    · simp only [glue, glue', hF, hk, h, ite_false, Complex.smul_re, Complex.smul_im, smul_eq_mul]; ring
  unfold signedArea
  simp_rw [hint]
  have h1 : ∫ t in (0:ℝ)..(1/2), F t = ∫ t in (0:ℝ)..(1/2), 2 * g (2 * t) :=
    intervalIntegral.integral_congr fun t ht => by
      rw [Set.uIcc_of_le (by norm_num)] at ht
      simp only [hF, if_pos ht.2]
  have h2 : ∫ t in (1/2:ℝ)..1, F t = ∫ t in (1/2:ℝ)..1, 2 * k (2 * t - 1) :=
    intervalIntegral.integral_congr_ae (ae_of_all _ fun t ht => by
      rw [Set.uIoc_of_le (by norm_num)] at ht
      simp only [hF, if_neg (not_le.2 ht.1)])
  rw [← intervalIntegral.integral_add_adjacent_intervals (b := 1 / 2) (hFc.intervalIntegrable _ _)
    (hFc.intervalIntegrable _ _), h1, h2, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_comp_mul_left (fun x => g x) (by norm_num : (2:ℝ) ≠ 0),
    intervalIntegral.integral_comp_mul_sub (fun x => k x) (by norm_num : (2:ℝ) ≠ 0)]
  norm_num
  ring


/-! ### Corner (quarter-plane) version -/

/-- Mirror image across the imaginary axis, traversed backwards (`-conj γ(1-t)`). -/
def mirrorRevI (γ : ℝ → ℂ) : ℝ → ℂ := fun t => -(starRingEnd ℂ) (γ (1 - t))
def mirrorRevI' (γ' : ℝ → ℂ) : ℝ → ℂ := fun t => (starRingEnd ℂ) (γ' (1 - t))

lemma mirrorRevI_hasDerivAt {γ γ' : ℝ → ℂ} (hγ : ∀ t, HasDerivAt γ (γ' t) t) (t : ℝ) :
    HasDerivAt (mirrorRevI γ) (mirrorRevI' γ' t) t := by
  have h := (mirrorRev_hasDerivAt hγ t).neg
  have h' : HasDerivAt (mirrorRevI γ) (mirrorRevI' γ' t) t := by
    have e : mirrorRevI' γ' t = -mirrorRev' γ' t := by simp [mirrorRevI', mirrorRev']
    rw [e]
    convert h using 1
    ext x; simp [mirrorRevI, mirrorRev]
  exact h'

lemma mirrorRevI_area {γ γ' : ℝ → ℂ} :
    signedArea (mirrorRevI γ) (mirrorRevI' γ') = signedArea γ γ' := by
  unfold signedArea
  congr 1
  have : ∀ t, (((mirrorRevI γ) t).re * ((mirrorRevI' γ') t).im
        - ((mirrorRevI γ) t).im * ((mirrorRevI' γ') t).re)
      = (fun r => (γ r).re * (γ' r).im - (γ r).im * (γ' r).re) (1 - t) := by
    intro t; simp [mirrorRevI, mirrorRevI']
  simp_rw [this]
  rw [intervalIntegral.integral_comp_sub_left (fun r => (γ r).re * (γ' r).im - (γ r).im * (γ' r).re) 1]
  simp

/-- **Corner (quarter-plane) reflection lemma.** A `C¹` arc `γ` on `[0,1]` of constant speed `ℓ`
from the real axis (`Im γ 0 = 0`) to the imaginary axis (`Re γ 1 = 0`), meeting the imaginary axis
at a right angle (`Im γ' 1 = 0`), satisfies `π |A| ≤ ℓ²` with `A = signedArea γ γ'` the signed
area of `γ` with respect to the origin (the region bounded by `γ` and the two axis segments).
Proof: reflecting across the imaginary axis gives a `C¹` arc of length `2ℓ`, area `2A`, with both
ends on the real axis; apply `reflect_half`. -/
theorem reflect_corner {γ γ' : ℝ → ℂ} (hγ : ∀ t, HasDerivAt γ (γ' t) t) (hγ' : Continuous γ')
    {ℓ : ℝ} (hsp : ∀ t ∈ Icc (0:ℝ) 1, ‖γ' t‖ = ℓ)
    (h0 : (γ 0).im = 0) (h1 : (γ 1).re = 0) (hperp : (γ' 1).im = 0) :
    π * |signedArea γ γ'| ≤ ℓ ^ 2 := by
  have hδ := mirrorRevI_hasDerivAt hγ
  have hp : mirrorRevI γ 0 = γ 1 := by
    apply Complex.ext <;> simp [mirrorRevI, h1]
  have hv : mirrorRevI' γ' 0 = γ' 1 := by
    apply Complex.ext <;> simp [mirrorRevI', hperp]
  have hG := glue_hasDerivAt hγ hδ hp hv
  have hδ' : Continuous (mirrorRevI' γ') := by unfold mirrorRevI'; fun_prop
  have hG' : Continuous (glue' γ' (mirrorRevI' γ')) := by
    unfold glue'
    refine Continuous.if_le (by fun_prop) (by fun_prop) continuous_id continuous_const ?_
    intro x hx
    have hx : x = 1 / 2 := hx
    subst hx
    norm_num [hv]
  have hs : ∀ t ∈ Icc (0:ℝ) 1, ‖glue' γ' (mirrorRevI' γ') t‖ = 2 * ℓ := by
    intro t ht
    by_cases h : t ≤ 1 / 2
    · rw [glue'_left h, norm_smul, hsp _ ⟨by linarith [ht.1], by linarith⟩]; simp
    · rw [glue'_right (not_le.1 h), norm_smul]
      simp only [mirrorRevI', Complex.norm_conj]
      rw [hsp _ ⟨by linarith [ht.2], by linarith [not_le.1 h]⟩]
      · simp
  have e0 : (glue γ (mirrorRevI γ) 0).im = 0 := by
    rw [glue_left (by norm_num)]; simpa using h0
  have e1 : (glue γ (mirrorRevI γ) 1).im = 0 := by
    rw [glue_right (by norm_num)]; norm_num [mirrorRevI, h0]
  have key := reflect_half hG hG' hs e0 e1
  rw [glue_area hγ hγ' hδ hδ' hp hv, mirrorRevI_area] at key
  have hp0 := Real.pi_pos
  rw [← two_mul, abs_mul, abs_two] at key
  nlinarith [key]

end

end Sq3Proof
