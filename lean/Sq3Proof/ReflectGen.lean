import Sq3Proof.Reflect
import Sq3Proof.DidoChain

/-!
# Corner reflection lemma without the right-angle hypothesis

`reflect_corner_gen`: an arc from the real axis to the imaginary axis satisfies `π |A| ≤ ℓ²`
with no condition on the angle at which it meets the imaginary axis.  The arc, its mirror image
across the imaginary axis, and the conjugates of both, form a closed chain of four `C¹` arcs
(corners allowed) of total length `4ℓ` and area `4A`; apply `chain_isoperimetric`.
-/

open MeasureTheory Set Complex
open scoped Real Interval

namespace Sq3Proof

noncomputable section

lemma mirrorRev_signedArea {γ γ' : ℝ → ℂ} :
    signedArea (mirrorRev γ) (mirrorRev' γ') = signedArea γ γ' := by
  unfold signedArea
  rw [mirrorRev_area]

theorem reflect_corner_signed_gen {γ γ' : ℝ → ℂ} (hγ : ∀ t, HasDerivAt γ (γ' t) t)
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

/-- **Corner (quarter-plane) reflection lemma, no angle condition.** A `C¹` arc `γ` on `[0,1]` of
constant speed `ℓ` from the real axis to the imaginary axis satisfies `π |A| ≤ ℓ²`,
`A = signedArea γ γ'`. -/
theorem reflect_corner_gen {γ γ' : ℝ → ℂ} (hγ : ∀ t, HasDerivAt γ (γ' t) t)
    (hγ' : Continuous γ') {ℓ : ℝ} (hsp : ∀ t ∈ Icc (0:ℝ) 1, ‖γ' t‖ = ℓ)
    (h0 : (γ 0).im = 0) (h1 : (γ 1).re = 0) :
    π * |signedArea γ γ'| ≤ ℓ ^ 2 := by
  have a := reflect_corner_signed_gen hγ hγ' hsp h0 h1
  have hz2 : ∀ t, HasDerivAt (fun s => (starRingEnd ℂ) (γ s)) ((starRingEnd ℂ) (γ' t)) t :=
    fun t => (Complex.conjCLE.hasFDerivAt.comp_hasDerivAt t (hγ t))
  have b := reflect_corner_signed_gen (γ := fun s => (starRingEnd ℂ) (γ s))
    (γ' := fun s => (starRingEnd ℂ) (γ' s)) hz2 (Complex.continuous_conj.comp hγ') (ℓ := ℓ)
    (fun t ht => by simpa using hsp t ht) (by simp [h0]) (by simp [h1])
  rw [signedArea_conj] at b
  have hp := Real.pi_pos
  rcases abs_cases (signedArea γ γ') with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h] <;> nlinarith

end

end Sq3Proof
