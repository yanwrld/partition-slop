import Mathlib
/-!
# Geometric pilot: Lemma 4.4 ("Crossing", long version, git 6ca82d6~1) in a concrete model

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
        exact ENNReal.ofReal_le_ofReal (le_abs_self _)
    _ ≤ eVariationOn f (Icc a b) := eVariationOn.edist_le f hy hx

/-- **Crossing (Lemma 4.4 of the long version, git 6ca82d6~1), concrete model.**  If finitely many curves, continuous on `[0,1]`,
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
    have := LipschitzOnWith.comp_eVariationOn_le (f := π) (C := 1) (t := univ)
      hπ.lipschitzOnWith (g := γ i) (s := Icc 0 1) (mapsTo_univ _ _)
    simpa using this
  calc (1 : ℝ≥0∞) = volume (Icc (0:ℝ) 1) := by simp
    _ ≤ volume (⋃ i ∈ s, π '' (γ i '' Icc 0 1)) := measure_mono hcover
    _ ≤ ∑ i ∈ s, volume (π '' (γ i '' Icc 0 1)) := measure_biUnion_finset_le _ _
    _ ≤ _ := Finset.sum_le_sum h1

/-! ### Projections and measure -/

section
/-!
# Geometric projections: measure version of crossing and the two-direction bound

* `crossing_measure`: projections covering a set `S` force total length `≥ volume S`.
* `length_ge_two_projections`: `V(γ₁) + V(γ₂) ≤ √2 · V(γ)` for `γ` into `EuclideanSpace ℝ (Fin 2)`.
* `two_direction_crossing`: two-direction crossing with exceptional sets.
* `two_direction_length_ge_one`: with `σv + σh - σv σh ≤ 1/2`, total length `≥ 1`.
-/

open MeasureTheory Set
open scoped ENNReal NNReal

/-- **Crossing, measure version.** -/
theorem crossing_measure {E : Type*} [PseudoEMetricSpace E] {ι : Type*} (s : Finset ι)
    (γ : ι → ℝ → E) (π : E → ℝ) (hπ : LipschitzWith 1 π) (S : Set ℝ)
    (hγ : ∀ i ∈ s, ContinuousOn (γ i) (Icc 0 1))
    (hcover : S ⊆ ⋃ i ∈ s, π '' (γ i '' Icc 0 1)) :
    volume S ≤ ∑ i ∈ s, eVariationOn (γ i) (Icc 0 1) := by
  have h1 : ∀ i ∈ s, volume (π '' (γ i '' Icc 0 1)) ≤ eVariationOn (γ i) (Icc 0 1) := by
    intro i hi
    have hcont : ContinuousOn (π ∘ γ i) (Icc 0 1) := hπ.continuous.comp_continuousOn (hγ i hi)
    rw [← image_comp]
    refine (volume_image_Icc_le_eVariationOn zero_le_one hcont).trans ?_
    have := LipschitzOnWith.comp_eVariationOn_le (f := π) (C := 1) (t := univ)
      hπ.lipschitzOnWith (g := γ i) (s := Icc 0 1) (mapsTo_univ _ _)
    simpa using this
  calc volume S ≤ volume (⋃ i ∈ s, π '' (γ i '' Icc 0 1)) := measure_mono hcover
    _ ≤ ∑ i ∈ s, volume (π '' (γ i '' Icc 0 1)) := measure_biUnion_finset_le _ _
    _ ≤ _ := Finset.sum_le_sum h1

/-- Covering `[0,1]` minus a set of measure `≤ σ` gives total length `≥ 1 - σ`. -/
theorem crossing_measure_real {E : Type*} [PseudoEMetricSpace E] {ι : Type*} (s : Finset ι)
    (γ : ι → ℝ → E) (π : E → ℝ) (hπ : LipschitzWith 1 π) (T : Set ℝ) (σ : ℝ) (hσ : 0 ≤ σ)
    (hT : volume T ≤ ENNReal.ofReal σ)
    (hγ : ∀ i ∈ s, ContinuousOn (γ i) (Icc 0 1))
    (hcover : Icc (0:ℝ) 1 \ T ⊆ ⋃ i ∈ s, π '' (γ i '' Icc 0 1)) :
    ENNReal.ofReal (1 - σ) ≤ ∑ i ∈ s, eVariationOn (γ i) (Icc 0 1) := by
  refine le_trans ?_ (crossing_measure s γ π hπ _ hγ hcover)
  have h1 : volume (Icc (0:ℝ) 1) ≤ volume (Icc (0:ℝ) 1 \ T) + volume T := by
    refine (measure_mono (t := (Icc (0:ℝ) 1 \ T) ∪ T) (fun x hx => ?_)).trans
      (measure_union_le _ _)
    by_cases h : x ∈ T
    · exact Or.inr h
    · exact Or.inl ⟨hx, h⟩
  rw [Real.volume_Icc, sub_zero] at h1
  rw [ENNReal.ofReal_sub _ hσ]
  rw [tsub_le_iff_right]
  calc ENNReal.ofReal 1 ≤ _ := h1
    _ ≤ _ := by gcongr

/-! ### Variation of the two coordinates -/

lemma exists_monotone_range (T : Finset ℝ) (hT : T.Nonempty) :
    ∃ (N : ℕ) (w : ℕ → ℝ), Monotone w ∧ (T : Set ℝ) = w '' Iic N := by
  induction T using Finset.induction_on_max with
  | empty => exact absurd hT (by simp)
  | insert a T ha ih =>
    by_cases hTe : T.Nonempty
    · obtain ⟨N, w, hw, hTw⟩ := ih hTe
      have hwa : ∀ k, k ≤ N → w k < a := by
        intro k hk
        exact ha _ (by
          have : w k ∈ (T : Set ℝ) := by rw [hTw]; exact ⟨k, hk, rfl⟩
          exact_mod_cast this)
      refine ⟨N + 1, fun i => if i ≤ N then w i else a, ?_, ?_⟩
      · intro i j hij
        by_cases hi : i ≤ N
        · by_cases hj : j ≤ N
          · simp only [hi, hj, ite_true]; exact hw hij
          · simp only [hi, hj, ite_true, ite_false]; exact (hwa i hi).le
        · have hj : ¬ j ≤ N := fun h => hi (hij.trans h)
          simp [hi, hj]
      · ext x
        simp only [Finset.coe_insert, mem_insert_iff, mem_image, mem_Iic]
        constructor
        · rintro (rfl | hx)
          · exact ⟨N + 1, le_rfl, by simp⟩
          · have : x ∈ w '' Iic N := by rw [← hTw]; exact hx
            obtain ⟨k, hk, rfl⟩ := this
            have hk : k ≤ N := hk
            exact ⟨k, by omega, by simp [hk]⟩
        · rintro ⟨k, hk, rfl⟩
          by_cases hkN : k ≤ N
          · right
            rw [hTw]; exact ⟨k, hkN, by simp [hkN]⟩
          · left; simp [hkN]
    · have : T = ∅ := Finset.not_nonempty_iff_eq_empty.mp hTe
      subst this
      exact ⟨0, fun _ => a, fun _ _ _ => le_rfl, by ext x; simp [eq_comm]⟩

/-- Pointwise: the two coordinate distances add up to at most `√2` times the Euclidean one. -/
lemma edist_coord_add_le (x y : EuclideanSpace ℝ (Fin 2)) :
    edist (x 0) (y 0) + edist (x 1) (y 1) ≤ ENNReal.ofReal (√2) * edist x y := by
  rw [edist_dist, edist_dist, edist_dist, EuclideanSpace.dist_eq, Fin.sum_univ_two,
    Real.dist_eq, Real.dist_eq, ← ENNReal.ofReal_add (abs_nonneg _) (abs_nonneg _),
    ← ENNReal.ofReal_mul (Real.sqrt_nonneg _)]
  apply ENNReal.ofReal_le_ofReal
  rw [← Real.sqrt_mul (by norm_num)]
  have h : (|x 0 - y 0| + |x 1 - y 1|) ^ 2 ≤ 2 * (|x 0 - y 0| ^ 2 + |x 1 - y 1| ^ 2) := by
    nlinarith [sq_nonneg (|x 0 - y 0| - |x 1 - y 1|)]
  exact Real.le_sqrt_of_sq_le h

/-- Finite-set version of the two-projection inequality. -/
lemma two_proj_finite (γ : ℝ → EuclideanSpace ℝ (Fin 2)) (T : Finset ℝ) (hT : T.Nonempty) :
    eVariationOn (fun t => γ t 0) (T : Set ℝ) + eVariationOn (fun t => γ t 1) (T : Set ℝ) ≤
      ENNReal.ofReal (√2) * eVariationOn γ (T : Set ℝ) := by
  obtain ⟨N, w, hw, hTw⟩ := exists_monotone_range T hT
  rw [hTw, eVariationOn.image_range_of_monotone _ hw, eVariationOn.image_range_of_monotone _ hw,
    eVariationOn.image_range_of_monotone _ hw, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i _ => edist_coord_add_le _ _

/-- **Two projections.**  `V(γ₁) + V(γ₂) ≤ √2 · V(γ)` for a curve into the Euclidean plane
(`V` is the true length). -/
theorem length_ge_two_projections (γ : ℝ → EuclideanSpace ℝ (Fin 2)) (s : Set ℝ) :
    eVariationOn (fun t => γ t 0) s + eVariationOn (fun t => γ t 1) s ≤
      ENNReal.ofReal (√2) * eVariationOn γ s := by
  rcases s.eq_empty_or_nonempty with rfl | hs
  · simp [eVariationOn.subsingleton _ (subsingleton_empty)]
  have : Nonempty (ℕ × { u : ℕ → ℝ // Monotone u ∧ ∀ i, u i ∈ s }) := by
    obtain ⟨u, hu, hus⟩ := eVariationOn.nonempty_monotone_mem hs
    exact ⟨(0, ⟨u, hu, hus⟩)⟩
  unfold eVariationOn
  refine ENNReal.iSup_add_iSup_le fun p q => ?_
  obtain ⟨n, u, hu, hus⟩ := p
  obtain ⟨m, v, hv, hvs⟩ := q
  set T : Set ℝ := u '' Iic n ∪ v '' Iic m with hT
  have hfin : T.Finite := ((finite_Iic n).image u).union ((finite_Iic m).image v)
  have hne : hfin.toFinset.Nonempty := ⟨u 0, by rw [Finite.mem_toFinset]; exact Or.inl ⟨0, by simp, rfl⟩⟩
  have hTs : T ⊆ s := by
    rintro x (⟨i, -, rfl⟩ | ⟨i, -, rfl⟩)
    · exact hus i
    · exact hvs i
  have key := two_proj_finite γ hfin.toFinset hne
  rw [Finite.coe_toFinset] at key
  have e1 : ∑ i ∈ Finset.range n, edist (γ (u (i + 1)) 0) (γ (u i) 0) ≤
      eVariationOn (fun t => γ t 0) T := by
    calc _ = ∑ i ∈ Finset.range n, edist ((fun t => γ t 0) (u i)) ((fun t => γ t 0) (u (i + 1))) :=
          Finset.sum_congr rfl fun i _ => edist_comm _ _
      _ = eVariationOn (fun t => γ t 0) (u '' Iic n) :=
          (eVariationOn.image_range_of_monotone (fun t => γ t 0) hu n).symm
      _ ≤ _ := eVariationOn.mono _ subset_union_left
  have e2 : ∑ i ∈ Finset.range m, edist (γ (v (i + 1)) 1) (γ (v i) 1) ≤
      eVariationOn (fun t => γ t 1) T := by
    calc _ = ∑ i ∈ Finset.range m, edist ((fun t => γ t 1) (v i)) ((fun t => γ t 1) (v (i + 1))) :=
          Finset.sum_congr rfl fun i _ => edist_comm _ _
      _ = eVariationOn (fun t => γ t 1) (v '' Iic m) :=
          (eVariationOn.image_range_of_monotone (fun t => γ t 1) hv m).symm
      _ ≤ _ := eVariationOn.mono _ subset_union_right
  exact (add_le_add e1 e2).trans (key.trans (by gcongr; exact eVariationOn.mono _ hTs))

/-! ### Two-direction crossing -/

/-- **Two-direction crossing.**  Finitely many curves in the Euclidean plane, continuous on
`[0,1]`, whose `x`-projections cover `[0,1]` minus a set of measure `≤ σv` and whose
`y`-projections cover `[0,1]` minus a set of measure `≤ σh`, have total length at least
`(2 - σv - σh)/√2`. -/
theorem two_direction_crossing {ι : Type*} (s : Finset ι)
    (γ : ι → ℝ → EuclideanSpace ℝ (Fin 2)) (X Y : Set ℝ) (σv σh : ℝ) (hv : 0 ≤ σv)
    (hh : 0 ≤ σh) (hX : volume X ≤ ENNReal.ofReal σv) (hY : volume Y ≤ ENNReal.ofReal σh)
    (hγ : ∀ i ∈ s, ContinuousOn (γ i) (Icc 0 1))
    (hcx : Icc (0:ℝ) 1 \ X ⊆ ⋃ i ∈ s, (fun t => γ i t 0) '' Icc 0 1)
    (hcy : Icc (0:ℝ) 1 \ Y ⊆ ⋃ i ∈ s, (fun t => γ i t 1) '' Icc 0 1) :
    ENNReal.ofReal ((2 - σv - σh) / √2) ≤ ∑ i ∈ s, eVariationOn (γ i) (Icc 0 1) := by
  have cont : ∀ k : Fin 2, ∀ i ∈ s, ContinuousOn (fun t => γ i t k) (Icc 0 1) := fun k i hi =>
    (EuclideanSpace.proj k).continuous.comp_continuousOn (hγ i hi)
  have hx := crossing_measure_real s (fun i t => γ i t 0) id LipschitzWith.id X σv hv hX
    (cont 0) (by simpa using hcx)
  have hy := crossing_measure_real s (fun i t => γ i t 1) id LipschitzWith.id Y σh hh hY
    (cont 1) (by simpa using hcy)
  have hsum : ∑ i ∈ s, eVariationOn (fun t => γ i t 0) (Icc 0 1) +
      ∑ i ∈ s, eVariationOn (fun t => γ i t 1) (Icc 0 1) ≤
      ENNReal.ofReal (√2) * ∑ i ∈ s, eVariationOn (γ i) (Icc 0 1) := by
    rw [← Finset.sum_add_distrib, Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => length_ge_two_projections (γ i) _
  have h2 : ENNReal.ofReal (2 - σv - σh) ≤
      ENNReal.ofReal (√2) * ∑ i ∈ s, eVariationOn (γ i) (Icc 0 1) := by
    refine le_trans ?_ (hsum.trans' (add_le_add hx hy))
    have : 2 - σv - σh = (1 - σv) + (1 - σh) := by ring
    rw [this]
    exact ENNReal.ofReal_add_le
  have hr : (0:ℝ) < √2 := Real.sqrt_pos.2 (by norm_num)
  have : ENNReal.ofReal ((2 - σv - σh) / √2) * ENNReal.ofReal (√2) = ENNReal.ofReal (2 - σv - σh) := by
    by_cases hc : 0 ≤ 2 - σv - σh
    · rw [← ENNReal.ofReal_mul (div_nonneg hc hr.le), div_mul_cancel₀ _ hr.ne']
    · push_neg at hc
      rw [ENNReal.ofReal_of_nonpos hc.le, ENNReal.ofReal_of_nonpos (by
        have := div_neg_of_neg_of_pos hc hr; exact this.le)]
      simp
  rw [← this, mul_comm] at h2
  exact (ENNReal.mul_le_mul_iff_right (by simpa using hr) ENNReal.ofReal_ne_top).1 h2

/-- Arithmetic: `σv + σh - σv σh ≤ 1/2` with `σ ∈ [0,1]` gives `σv + σh ≤ 2 - √2`. -/
theorem sigma_sum_le (σv σh : ℝ) (hv0 : 0 ≤ σv) (hv1 : σv ≤ 1) (hh0 : 0 ≤ σh) (hh1 : σh ≤ 1)
    (hb : σv + σh - σv * σh ≤ 1 / 2) : σv + σh ≤ 2 - √2 := by
  have t2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have t0 : 0 ≤ √2 := Real.sqrt_nonneg _
  by_contra hc
  push_neg at hc
  have h1 : 2 - (σv + σh) < √2 := by linarith
  have h2 : 0 ≤ 2 - (σv + σh) := by linarith
  have h3 : (2 - (σv + σh)) ^ 2 < 2 := by nlinarith
  nlinarith [sq_nonneg (σv - σh)]

/-- **Lemma H (two-direction form).**  Exceptional sets of measure `≤ σv`, `≤ σh` with
`σv + σh - σv σh ≤ 1/2` and `σ ∈ [0,1]`: total length at least `1`. -/
theorem two_direction_length_ge_one {ι : Type*} (s : Finset ι)
    (γ : ι → ℝ → EuclideanSpace ℝ (Fin 2)) (X Y : Set ℝ) (σv σh : ℝ) (hv0 : 0 ≤ σv)
    (hv1 : σv ≤ 1) (hh0 : 0 ≤ σh) (hh1 : σh ≤ 1) (hb : σv + σh - σv * σh ≤ 1 / 2)
    (hX : volume X ≤ ENNReal.ofReal σv) (hY : volume Y ≤ ENNReal.ofReal σh)
    (hγ : ∀ i ∈ s, ContinuousOn (γ i) (Icc 0 1))
    (hcx : Icc (0:ℝ) 1 \ X ⊆ ⋃ i ∈ s, (fun t => γ i t 0) '' Icc 0 1)
    (hcy : Icc (0:ℝ) 1 \ Y ⊆ ⋃ i ∈ s, (fun t => γ i t 1) '' Icc 0 1) :
    1 ≤ ∑ i ∈ s, eVariationOn (γ i) (Icc 0 1) := by
  refine le_trans ?_ (two_direction_crossing s γ X Y σv σh hv0 hh0 hX hY hγ hcx hcy)
  have hσ := sigma_sum_le σv σh hv0 hv1 hh0 hh1 hb
  have hr : (0:ℝ) < √2 := Real.sqrt_pos.2 (by norm_num)
  rw [← ENNReal.ofReal_one]
  apply ENNReal.ofReal_le_ofReal
  rw [le_div_iff₀ hr]
  linarith

end

end Sq3Proof
