import Sq3Proof.Isoperimetric
import Sq3Proof.IsoperimetricGeneral
import Sq3Proof.DidoChain

/-!
# Reflection lemma (C¹ version of Lemma 4.3 of `square3.tex`)

* `reflect_half`: a `C¹` constant-speed arc with both ends on the real axis satisfies
  `2π |A| ≤ ℓ²`, where `A = signedArea γ γ'` (the chord term of `dido` vanishes).
* `reflect_corner`: arc from the real axis to the imaginary axis (any angle): `π |A| ≤ ℓ²`.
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

lemma mirrorRev_signedArea {γ γ' : ℝ → ℂ} :
    signedArea (mirrorRev γ) (mirrorRev' γ') = signedArea γ γ' := by
  unfold signedArea
  rw [mirrorRev_area]

theorem reflect_corner_signed {γ γ' : ℝ → ℂ} (hγ : ∀ t, HasDerivAt γ (γ' t) t)
    (hγ' : Continuous γ') {ℓ : ℝ} (hsp : ∀ t ∈ Icc (0:ℝ) 1, ‖γ' t‖ = ℓ)
    (h0 : (γ 0).im = 0) (h1 : (γ 1).re = 0) :
    π * signedArea γ γ' ≤ ℓ ^ 2 := by
  have hℓ0 : 0 ≤ ℓ := by rw [← hsp 0 ⟨le_rfl, zero_le_one⟩]; exact norm_nonneg _
  rcases hℓ0.eq_or_lt with hz | hℓ
  · have : signedArea γ γ' = 0 := by
      unfold signedArea
      have : ∫ t in (0:ℝ)..1, ((γ t).re * (γ' t).im - (γ t).im * (γ' t).re)
          = ∫ t in (0:ℝ)..1, (0:ℝ) := by
        refine intervalIntegral.integral_congr fun t ht => ?_
        rw [Set.uIcc_of_le zero_le_one] at ht
        have := hsp t ht
        rw [← hz] at this
        have h : γ' t = 0 := norm_eq_zero.1 this
        simp [h]
      rw [this]; simp
    rw [this, ← hz]; simp
  · have hδ := mirrorRevI_hasDerivAt hγ
    have hδ' : Continuous (mirrorRevI' γ') := by unfold mirrorRevI'; fun_prop
    have hδs : ∀ t ∈ Icc (0:ℝ) 1, ‖mirrorRevI' γ' t‖ = ℓ := fun t ht => by
      simp only [mirrorRevI', Complex.norm_conj]
      exact hsp (1 - t) ⟨by linarith [ht.2], by linarith [ht.1]⟩
    have hε := mirrorRev_hasDerivAt hδ
    have hε' : Continuous (mirrorRev' (mirrorRevI' γ')) := by unfold mirrorRev'; fun_prop
    have hεs : ∀ t ∈ Icc (0:ℝ) 1, ‖mirrorRev' (mirrorRevI' γ') t‖ = ℓ := fun t ht => by
      simp only [mirrorRev', norm_neg, Complex.norm_conj]
      exact hδs (1 - t) ⟨by linarith [ht.2], by linarith [ht.1]⟩
    have hκ := mirrorRev_hasDerivAt hγ
    have hκ' : Continuous (mirrorRev' γ') := by unfold mirrorRev'; fun_prop
    have hκs : ∀ t ∈ Icc (0:ℝ) 1, ‖mirrorRev' γ' t‖ = ℓ := fun t ht => by
      simp only [mirrorRev', norm_neg, Complex.norm_conj]
      exact hsp (1 - t) ⟨by linarith [ht.2], by linarith [ht.1]⟩
    set a1 : Arc := ⟨γ, γ', ℓ, hℓ, hγ, hγ', hsp⟩ with ha1
    set a2 : Arc := ⟨mirrorRevI γ, mirrorRevI' γ', ℓ, hℓ, hδ, hδ', hδs⟩ with ha2
    set a3 : Arc := ⟨mirrorRev (mirrorRevI γ), mirrorRev' (mirrorRevI' γ'), ℓ, hℓ, hε, hε', hεs⟩
      with ha3
    set a4 : Arc := ⟨mirrorRev γ, mirrorRev' γ', ℓ, hℓ, hκ, hκ', hκs⟩ with ha4
    have hconj0 : (starRingEnd ℂ) (γ 0) = γ 0 := Complex.ext (by simp) (by simp [h0])
    have hconj1 : (starRingEnd ℂ) (γ 1) = -γ 1 := Complex.ext (by simp [h1]) (by simp)
    have c12 : a2.z 0 = a1.z 1 := by
      show -(starRingEnd ℂ) (γ (1 - 0)) = γ 1
      rw [sub_zero, hconj1]; simp
    have c23 : a3.z 0 = a2.z 1 := by
      show (starRingEnd ℂ) (-(starRingEnd ℂ) (γ (1 - (1 - 0)))) = -(starRingEnd ℂ) (γ (1 - 1))
      simp [hconj0]
    have c34 : a4.z 0 = a3.z 1 := by
      show (starRingEnd ℂ) (γ (1 - 0)) = (starRingEnd ℂ) (-(starRingEnd ℂ) (γ (1 - (1 - 1))))
      simp [hconj1]
    have c41 : a4.z 1 = γ 0 := by
      show (starRingEnd ℂ) (γ (1 - 1)) = γ 0
      simpa using hconj0
    have hch : Chain (γ 0) [a1, a2, a3, a4] (γ 0) := ⟨rfl, c12, c23, c34, c41⟩
    have key := chain_isoperimetric (l := [a1, a2, a3, a4]) (by simp) hch
    have e1 : a1.area = signedArea γ γ' := rfl
    have e2 : a2.area = signedArea γ γ' := mirrorRevI_area
    have e3 : a3.area = signedArea γ γ' := by
      show signedArea (mirrorRev (mirrorRevI γ)) (mirrorRev' (mirrorRevI' γ')) = _
      rw [mirrorRev_signedArea, mirrorRevI_area]
    have e4 : a4.area = signedArea γ γ' := mirrorRev_signedArea
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, total, add_zero] at key
    rw [e1, e2, e3, e4] at key
    have hl : a1.len + (a2.len + (a3.len + a4.len)) = 4 * ℓ := by
      show ℓ + (ℓ + (ℓ + ℓ)) = 4 * ℓ
      ring
    rw [hl] at key
    have hp := Real.pi_pos
    nlinarith [key]

/-- **Corner (quarter-plane) reflection lemma** (no angle condition at the imaginary axis). A `C¹` arc `γ` on `[0,1]` of
constant speed `ℓ` from the real axis to the imaginary axis satisfies `π |A| ≤ ℓ²`,
`A = signedArea γ γ'`. -/
theorem reflect_corner {γ γ' : ℝ → ℂ} (hγ : ∀ t, HasDerivAt γ (γ' t) t)
    (hγ' : Continuous γ') {ℓ : ℝ} (hsp : ∀ t ∈ Icc (0:ℝ) 1, ‖γ' t‖ = ℓ)
    (h0 : (γ 0).im = 0) (h1 : (γ 1).re = 0) :
    π * |signedArea γ γ'| ≤ ℓ ^ 2 := by
  have a := reflect_corner_signed hγ hγ' hsp h0 h1
  have hz2 : ∀ t, HasDerivAt (fun s => (starRingEnd ℂ) (γ s)) ((starRingEnd ℂ) (γ' t)) t :=
    fun t => (Complex.conjCLE.hasFDerivAt.comp_hasDerivAt t (hγ t))
  have b := reflect_corner_signed (γ := fun s => (starRingEnd ℂ) (γ s))
    (γ' := fun s => (starRingEnd ℂ) (γ' s)) hz2 (Complex.continuous_conj.comp hγ') (ℓ := ℓ)
    (fun t ht => by simpa using hsp t ht) (by simp [h0]) (by simp [h1])
  rw [signedArea_conj] at b
  have hp := Real.pi_pos
  rcases abs_cases (signedArea γ γ') with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h] <;> nlinarith

end

end Sq3Proof
