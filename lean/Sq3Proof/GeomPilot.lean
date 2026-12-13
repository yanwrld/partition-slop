import Mathlib

/-!
# Geometric pilot: Lemma 4.4 ("Crossing") in a concrete model

A finite family of curves `γ i : ℝ → E` (parametrised on `[0,1]`, continuous there) whose
images under a `1`-Lipschitz projection `π : E → ℝ` cover `[0,1]` has total length (variation)
at least `1`.  Length is `eVariationOn (γ i) (Set.Icc 0 1)`, which agrees with
`Path.length` for paths (`Path.length_eq_eVariationOn`).
-/

open MeasureTheory Set
open scoped ENNReal NNReal

namespace Sq3Proof

/-- The image of a real function continuous on `[a,b]` has Lebesgue measure at most its
variation on `[a,b]`. -/
theorem volume_image_Icc_le_eVariationOn {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hf : ContinuousOn f (Icc a b)) :
    volume (f '' Icc a b) ≤ eVariationOn f (Icc a b) := by
  have hc : IsCompact (Icc a b) := isCompact_Icc
  have hne : (Icc a b).Nonempty := ⟨a, left_mem_Icc.2 hab⟩
  obtain ⟨x, hx, hxmin⟩ := hc.exists_isMinOn hne hf
  obtain ⟨y, hy, hymax⟩ := hc.exists_isMaxOn hne hf
  have hsub : f '' Icc a b ⊆ Icc (f x) (f y) := by
    rintro _ ⟨z, hz, rfl⟩
    exact ⟨hxmin hz, hymax hz⟩
  calc volume (f '' Icc a b) ≤ volume (Icc (f x) (f y)) := measure_mono hsub
    _ = ENNReal.ofReal (f y - f x) := Real.volume_Icc
    _ ≤ edist (f y) (f x) := by
        rw [edist_dist, Real.dist_eq]
        exact ENNReal.ofReal_le_ofReal (le_trans (le_abs_self _) (by rw [abs_sub_comm]; exact le_rfl))
    _ ≤ eVariationOn f (Icc a b) := eVariationOn.edist_le f hy hx

/-- **Crossing (Lemma 4.4), concrete model.**  If finitely many curves, continuous on `[0,1]`,
have images whose `1`-Lipschitz projection `π` covers `[0,1]`, then their lengths sum to
at least `1`. -/
theorem crossing {E : Type*} [PseudoEMetricSpace E] {ι : Type*} (s : Finset ι)
    (γ : ι → ℝ → E) (π : E → ℝ) (hπ : LipschitzWith 1 π)
    (hγ : ∀ i ∈ s, ContinuousOn (γ i) (Icc 0 1))
    (hcover : Icc (0:ℝ) 1 ⊆ ⋃ i ∈ s, π '' (γ i '' Icc 0 1)) :
    1 ≤ ∑ i ∈ s, eVariationOn (γ i) (Icc 0 1) := by
  have h1 : ∀ i ∈ s, volume (π '' (γ i '' Icc 0 1)) ≤ eVariationOn (γ i) (Icc 0 1) := by
    intro i hi
    have hcont : ContinuousOn (π ∘ γ i) (Icc 0 1) := hπ.continuous.comp_continuousOn (hγ i hi)
    rw [← image_comp]
    refine (volume_image_Icc_le_eVariationOn zero_le_one hcont).trans ?_
    simpa using (hπ.comp_eVariationOn_le (t := univ) (f := π) |>.trans (le_refl _) |> fun _ => by
      have := LipschitzOnWith.comp_eVariationOn_le (f := π) (C := 1) (t := univ)
        (hπ.lipschitzOnWith) (g := γ i) (s := Icc 0 1) (by intro x _; trivial)
      simpa using this)
  calc (1 : ℝ≥0∞) = volume (Icc (0:ℝ) 1) := by simp
    _ ≤ volume (⋃ i ∈ s, π '' (γ i '' Icc 0 1)) := measure_mono hcover
    _ ≤ ∑ i ∈ s, volume (π '' (γ i '' Icc 0 1)) := measure_biUnion_finset_le _ _
    _ ≤ _ := Finset.sum_le_sum h1

end Sq3Proof
