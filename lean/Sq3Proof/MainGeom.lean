import Sq3Proof.Dido
import Sq3Proof.Assembly
import Sq3Proof.LemmaG

open MeasureTheory Set Complex
open scoped Real

namespace Sq3Proof

noncomputable section

/-! ### Unfolding a wall across a side -/

/-- The real-affine reflection `z ↦ (a + b i) - ε conj z`, i.e. `(re, im) ↦ (a - ε re, b + ε im)`.
`ε = 1`: reflection in the vertical line `Re = a/2`; `ε = -1`: reflection in `Im = b/2`. -/
def refl (a b ε : ℝ) (z : ℂ) : ℂ := (⟨a, b⟩ : ℂ) - (ε : ℂ) * (starRingEnd ℂ) z

/-- The wall `w` on `[0,1/2]` (reparametrised), followed by its mirror image reversed. -/
def unfoldC (a b ε : ℝ) (w : ℝ → ℂ) (t : ℝ) : ℂ :=
  if t ≤ 1 / 2 then w (2 * t) else refl a b ε (w (2 - 2 * t))

def unfoldC' (ε : ℝ) (w' : ℝ → ℂ) (t : ℝ) : ℂ :=
  if t ≤ 1 / 2 then 2 * w' (2 * t) else 2 * (ε : ℂ) * (starRingEnd ℂ) (w' (2 - 2 * t))

lemma refl_re (a b ε : ℝ) (z : ℂ) : (refl a b ε z).re = a - ε * z.re := by simp [refl]
lemma refl_im (a b ε : ℝ) (z : ℂ) : (refl a b ε z).im = b + ε * z.im := by simp [refl]

section
variable {w w' : ℝ → ℂ} {a b ε : ℝ}

lemma unfoldC_le (t : ℝ) (ht : t ≤ 1 / 2) : unfoldC a b ε w t = w (2 * t) := by
  simp only [unfoldC, ht, ↓reduceIte]

lemma unfoldC_ge (hfix : w 1 = refl a b ε (w 1)) (t : ℝ) (ht : 1 / 2 ≤ t) :
    unfoldC a b ε w t = refl a b ε (w (2 - 2 * t)) := by
  unfold unfoldC
  split_ifs with h
  · have : t = 1 / 2 := le_antisymm h ht
    subst this
    norm_num
    exact hfix
  · rfl

lemma unfoldC'_le (t : ℝ) (ht : t ≤ 1 / 2) : unfoldC' ε w' t = 2 * w' (2 * t) := by
  simp only [unfoldC', ht, ↓reduceIte]

lemma unfoldC'_ge (hdir : 2 * w' 1 = 2 * (ε : ℂ) * (starRingEnd ℂ) (w' 1)) (t : ℝ)
    (ht : 1 / 2 ≤ t) :
    unfoldC' ε w' t = 2 * (ε : ℂ) * (starRingEnd ℂ) (w' (2 - 2 * t)) := by
  unfold unfoldC'
  split_ifs with h
  · have : t = 1 / 2 := le_antisymm h ht
    subst this
    norm_num at hdir ⊢
    exact hdir
  · rfl

lemma hasDerivAt_unfoldC (hw : ∀ t, HasDerivAt w (w' t) t)
    (hfix : w 1 = refl a b ε (w 1)) (hdir : 2 * w' 1 = 2 * (ε : ℂ) * (starRingEnd ℂ) (w' 1))
    (t : ℝ) : HasDerivAt (unfoldC a b ε w) (unfoldC' ε w' t) t := by
  have hA : ∀ s, HasDerivAt (fun t : ℝ => w (2 * t)) (2 * w' (2 * s)) s := by
    intro s
    have h2 : HasDerivAt (fun t : ℝ => 2 * t) 2 s := by
      simpa using (hasDerivAt_id s).const_mul (2 : ℝ)
    have := (hw (2 * s)).scomp_of_eq s h2 rfl
    simpa [Function.comp_def, mul_comm] using this
  have hB : ∀ s, HasDerivAt (fun t : ℝ => refl a b ε (w (2 - 2 * t)))
      (2 * (ε : ℂ) * (starRingEnd ℂ) (w' (2 - 2 * s))) s := by
    intro s
    have h1 : HasDerivAt (fun t : ℝ => w (2 - 2 * t)) (-2 * w' (2 - 2 * s)) s := by
      have h2 : HasDerivAt (fun t : ℝ => 2 - 2 * t) (-2) s := by
        simpa using ((hasDerivAt_id s).const_mul (2 : ℝ)).const_sub (2 : ℝ)
      have := (hw (2 - 2 * s)).scomp_of_eq s h2 rfl
      simpa [Function.comp_def, mul_comm] using this
    have h2 : HasDerivAt (fun t : ℝ => (starRingEnd ℂ) (w (2 - 2 * t)))
        ((starRingEnd ℂ) (-2 * w' (2 - 2 * s))) s :=
      Complex.conjCLE.hasFDerivAt.comp_hasDerivAt s h1
    have h3 := ((h2.const_mul (ε : ℂ)).const_sub (⟨a, b⟩ : ℂ))
    have e : (fun t : ℝ => refl a b ε (w (2 - 2 * t)))
        = fun t : ℝ => (⟨a, b⟩ : ℂ) - (ε : ℂ) * (starRingEnd ℂ) (w (2 - 2 * t)) := rfl
    rw [e]
    convert h3 using 1
    simp only [map_mul, map_neg, map_ofNat, Complex.conj_ofReal]
    ring
  rcases lt_trichotomy t (1 / 2) with h | h | h
  · have hev : unfoldC a b ε w =ᶠ[nhds t] fun t => w (2 * t) := by
      filter_upwards [Iio_mem_nhds h] with u hu
      exact unfoldC_le u (le_of_lt hu)
    rw [unfoldC'_le t h.le]
    exact (hA t).congr_of_eventuallyEq hev
  · subst h
    have hL : HasDerivWithinAt (unfoldC a b ε w) (unfoldC' ε w' (1 / 2)) (Iic (1 / 2)) (1 / 2) := by
      rw [unfoldC'_le _ le_rfl]
      refine (hA (1 / 2)).hasDerivWithinAt.congr (fun u hu => unfoldC_le u hu) (unfoldC_le _ le_rfl)
    have hR : HasDerivWithinAt (unfoldC a b ε w) (unfoldC' ε w' (1 / 2)) (Ici (1 / 2)) (1 / 2) := by
      rw [unfoldC'_ge hdir _ le_rfl]
      refine (hB (1 / 2)).hasDerivWithinAt.congr (fun u hu => unfoldC_ge hfix u hu)
        (unfoldC_ge hfix _ le_rfl)
    have := hL.union hR
    rw [Iic_union_Ici, hasDerivWithinAt_univ] at this
    exact this
  · have hev : unfoldC a b ε w =ᶠ[nhds t] fun t => refl a b ε (w (2 - 2 * t)) := by
      filter_upwards [Ioi_mem_nhds h] with u hu
      exact unfoldC_ge hfix u (le_of_lt hu)
    rw [unfoldC'_ge hdir t h.le]
    exact (hB t).congr_of_eventuallyEq hev

lemma continuous_unfoldC' (hw' : Continuous w')
    (hdir : 2 * w' 1 = 2 * (ε : ℂ) * (starRingEnd ℂ) (w' 1)) :
    Continuous (unfoldC' ε w') := by
  have h := Continuous.if_le (f := fun t : ℝ => t) (g := fun _ : ℝ => (1 / 2 : ℝ))
    (f' := fun t : ℝ => 2 * w' (2 * t))
    (g' := fun t : ℝ => 2 * (ε : ℂ) * (starRingEnd ℂ) (w' (2 - 2 * t)))
    (by fun_prop) (by have := Complex.continuous_conj; fun_prop)
    continuous_id continuous_const
    (by
      intro t ht
      have : t = 1 / 2 := ht
      subst this
      norm_num
      exact hdir)
  exact h

lemma integrand_le (t : ℝ) (ht : t ≤ 1 / 2) :
    (unfoldC a b ε w t).re * (unfoldC' ε w' t).im - (unfoldC a b ε w t).im * (unfoldC' ε w' t).re
      = 2 * ((w (2 * t)).re * (w' (2 * t)).im - (w (2 * t)).im * (w' (2 * t)).re) := by
  rw [unfoldC_le t ht, unfoldC'_le t ht]
  simp
  ring

lemma integrand_ge (hfix : w 1 = refl a b ε (w 1))
    (hdir : 2 * w' 1 = 2 * (ε : ℂ) * (starRingEnd ℂ) (w' 1)) (hε : ε * ε = 1)
    (t : ℝ) (ht : 1 / 2 ≤ t) :
    (unfoldC a b ε w t).re * (unfoldC' ε w' t).im - (unfoldC a b ε w t).im * (unfoldC' ε w' t).re
      = 2 * ((w (2 - 2 * t)).re * (w' (2 - 2 * t)).im - (w (2 - 2 * t)).im * (w' (2 - 2 * t)).re)
        - 2 * ε * a * (w' (2 - 2 * t)).im - 2 * ε * b * (w' (2 - 2 * t)).re := by
  rw [unfoldC_ge hfix t ht, unfoldC'_ge hdir t ht]
  simp only [refl_re, refl_im]
  simp
  linear_combination (2 * (w (2 - 2 * t)).re * (w' (2 - 2 * t)).im -
    2 * (w (2 - 2 * t)).im * (w' (2 - 2 * t)).re) * hε

lemma signedArea_unfoldC (hw : ∀ t, HasDerivAt w (w' t) t) (hw' : Continuous w')
    (hfix : w 1 = refl a b ε (w 1))
    (hdir : 2 * w' 1 = 2 * (ε : ℂ) * (starRingEnd ℂ) (w' 1)) (hε : ε * ε = 1) :
    signedArea (unfoldC a b ε w) (unfoldC' ε w')
      = 2 * signedArea w w' - ε / 2 * (a * ((w 1).im - (w 0).im) + b * ((w 1).re - (w 0).re)) := by
  have hwc : Continuous w := continuous_iff_continuousAt.2 fun t => (hw t).continuousAt
  have hΓc : Continuous (unfoldC a b ε w) :=
    continuous_iff_continuousAt.2 fun t => (hasDerivAt_unfoldC hw hfix hdir t).continuousAt
  have hΓ'c := continuous_unfoldC' hw' hdir
  set g : ℝ → ℝ := fun s => (w s).re * (w' s).im - (w s).im * (w' s).re with hg
  have hgc : Continuous g := by simp only [hg]; fun_prop
  set h : ℝ → ℝ := fun s => 2 * g s - 2 * ε * a * (w' s).im - 2 * ε * b * (w' s).re with hh
  have hhc : Continuous h := by simp only [hh]; fun_prop
  set F : ℝ → ℝ := fun t => (unfoldC a b ε w t).re * (unfoldC' ε w' t).im
    - (unfoldC a b ε w t).im * (unfoldC' ε w' t).re with hF
  have hFc : Continuous F := by simp only [hF]; fun_prop
  have h1 : ∫ t in (0:ℝ)..(1/2), F t = ∫ s in (0:ℝ)..1, g s := by
    have : ∫ t in (0:ℝ)..(1/2), F t = ∫ t in (0:ℝ)..(1/2), 2 * g (2 * t) := by
      refine intervalIntegral.integral_congr fun t ht => ?_
      rw [Set.uIcc_of_le (by norm_num)] at ht
      exact integrand_le t ht.2
    rw [this, intervalIntegral.integral_const_mul, intervalIntegral.integral_comp_mul_left
      (fun s => g s) (by norm_num : (2:ℝ) ≠ 0)]
    simp
  have h2 : ∫ t in (1/2:ℝ)..1, F t = 1 / 2 * ∫ s in (0:ℝ)..1, h s := by
    have : ∫ t in (1/2:ℝ)..1, F t = ∫ t in (1/2:ℝ)..1, h (2 - 2 * t) := by
      refine intervalIntegral.integral_congr fun t ht => ?_
      rw [Set.uIcc_of_le (by norm_num)] at ht
      exact integrand_ge hfix hdir hε t ht.1
    rw [this, intervalIntegral.integral_comp_sub_mul h (by norm_num : (2:ℝ) ≠ 0)]
    norm_num
  have hre : ∫ s in (0:ℝ)..1, (w' s).re = (w 1).re - (w 0).re := by
    have : ∀ t, HasDerivAt (fun s => (w s).re) (w' t).re t := fun t =>
      Complex.reCLM.hasFDerivAt.comp_hasDerivAt t (hw t)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => this t)
      ((Complex.continuous_re.comp hw').intervalIntegrable _ _)]
  have him : ∫ s in (0:ℝ)..1, (w' s).im = (w 1).im - (w 0).im := by
    have : ∀ t, HasDerivAt (fun s => (w s).im) (w' t).im t := fun t =>
      Complex.imCLM.hasFDerivAt.comp_hasDerivAt t (hw t)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => this t)
      ((Complex.continuous_im.comp hw').intervalIntegrable _ _)]
  have h3 : ∫ s in (0:ℝ)..1, h s = 2 * (∫ s in (0:ℝ)..1, g s)
      - 2 * ε * a * ((w 1).im - (w 0).im) - 2 * ε * b * ((w 1).re - (w 0).re) := by
    have c1 : Continuous fun s => 2 * g s := by fun_prop
    have c2 : Continuous fun s => 2 * ε * a * (w' s).im := by fun_prop
    have c3 : Continuous fun s => 2 * ε * b * (w' s).re := by fun_prop
    have c12 : Continuous fun s => 2 * g s - 2 * ε * a * (w' s).im := by fun_prop
    simp only [hh]
    rw [intervalIntegral.integral_sub (c12.intervalIntegrable _ _) (c3.intervalIntegrable _ _),
      intervalIntegral.integral_sub (c1.intervalIntegrable _ _) (c2.intervalIntegrable _ _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul, hre, him]
  unfold signedArea
  have i1 : IntervalIntegrable F volume 0 (1 / 2) := hFc.intervalIntegrable _ _
  have i2 : IntervalIntegrable F volume (1 / 2) 1 := hFc.intervalIntegrable _ _
  have hsplit := intervalIntegral.integral_add_adjacent_intervals i1 i2
  have hF' : ∫ t in (0:ℝ)..1, ((unfoldC a b ε w t).re * (unfoldC' ε w' t).im
    - (unfoldC a b ε w t).im * (unfoldC' ε w' t).re) = ∫ t in (0:ℝ)..1, F t := rfl
  rw [hF', ← hsplit, h1, h2, h3]
  ring

/-- Dido's inequality applied to a wall followed by its mirror image. -/
theorem unfold_dido (hw : ∀ t, HasDerivAt w (w' t) t) (hw' : Continuous w')
    {ℓ : ℝ} (hsp : ∀ t ∈ Icc (0:ℝ) 1, ‖w' t‖ = ℓ)
    (hfix : w 1 = refl a b ε (w 1))
    (hdir : 2 * w' 1 = 2 * (ε : ℂ) * (starRingEnd ℂ) (w' 1)) (hε : ε * ε = 1) :
    phi ‖w 0 - refl a b ε (w 0)‖
      |2 * signedArea w w' - ε / 2 * (a * ((w 1).im - (w 0).im) + b * ((w 1).re - (w 0).re))
        + 1 / 2 * ((refl a b ε (w 0)).re * (w 0).im - (refl a b ε (w 0)).im * (w 0).re)|
      ≤ 2 * ℓ := by
  have hε1 : |ε| = 1 := by
    rcases mul_self_eq_one_iff.1 hε with h | h <;> simp [h]
  have key := dido (γ := unfoldC a b ε w) (γ' := unfoldC' ε w')
    (hasDerivAt_unfoldC hw hfix hdir) (continuous_unfoldC' hw' hdir) (ℓ := 2 * ℓ) (by
      intro t ht
      by_cases h : t ≤ 1 / 2
      · rw [unfoldC'_le t h, norm_mul, hsp _ ⟨by linarith [ht.1], by linarith⟩]
        simp
      · push Not at h
        rw [unfoldC'_ge hdir t h.le, norm_mul, norm_mul, Complex.norm_conj,
          hsp _ ⟨by linarith [ht.2], by linarith⟩]
        simp [hε1])
  have e0 : unfoldC a b ε w 0 = w 0 := by
    rw [unfoldC_le 0 (by norm_num)]; simp
  have e1 : unfoldC a b ε w 1 = refl a b ε (w 0) := by
    rw [unfoldC_ge hfix 1 (by norm_num)]; norm_num
  rw [e0, e1, signedArea_unfoldC hw hw' hfix hdir hε] at key
  exact key

end

/-! ### The three walls -/

/-- Shoelace contribution `½ (p × q)` of the straight segment `p → q` to a signed area. -/
def polyArea (p q : ℂ) : ℝ := 1 / 2 * (p.re * q.im - p.im * q.re)

/-- Signed area `a_l` of `C_l` (Section 7): along `w_l` from `J = (x,y)` to `q_l`, along the left
side to `(0,y)`, back along the reference segment `σ_l` to `J`. -/
def areaLeft (w w' : ℝ → ℂ) (x y : ℝ) : ℝ :=
  signedArea w w' + polyArea (w 1) ⟨0, y⟩ + polyArea ⟨0, y⟩ ⟨x, y⟩

/-- Signed area `b` of `C_b`: along `σ_b` from `J` to `(x,0)`, along the bottom to `q_b`, back
along `w_b` reversed (the signed area of a reversed arc is minus that of the arc). -/
def areaBottom (w w' : ℝ → ℂ) (x y : ℝ) : ℝ :=
  polyArea ⟨x, y⟩ ⟨x, 0⟩ + polyArea ⟨x, 0⟩ (w 1) - signedArea w w'

/-- Signed area `a_r` of `C_r`: along `σ_r` from `J` to `(1,y)`, along the right side to `q_r`,
back along `w_r` reversed. -/
def areaRight (w w' : ℝ → ℂ) (x y : ℝ) : ℝ :=
  polyArea ⟨x, y⟩ ⟨1, y⟩ + polyArea ⟨1, y⟩ (w 1) - signedArea w w'

lemma norm_of_im_zero {z : ℂ} (h : z.im = 0) : ‖z‖ = |z.re| := by
  have : z = (z.re : ℂ) := Complex.ext (by simp) (by simp [h])
  rw [this, Complex.norm_real, Real.norm_eq_abs]; simp

lemma norm_of_re_zero {z : ℂ} (h : z.re = 0) : ‖z‖ = |z.im| := by
  have : z = (z.im : ℂ) * Complex.I := Complex.ext (by simp [h]) (by simp)
  rw [this, norm_mul, Complex.norm_real, Complex.norm_I, Real.norm_eq_abs]; simp

/-- Scaling: `φ(2c, 2|A|) = 2 φ(c, |A|/2)`, in the form needed to turn the unfolded Dido bound
into the bound for the wall itself. -/
lemma phi_half {c A S ℓ : ℝ} (hc : 0 < c) (hS : |S| = 2 * |A|)
    (h : phi (2 * c) |S| ≤ 2 * ℓ) : phi c (1 / 2 * |A|) ≤ ℓ := by
  rw [hS] at h
  rcases (abs_nonneg A).eq_or_lt with h0 | h0
  · rw [← h0] at h ⊢
    rw [mul_zero] at h ⊢
    rw [phi_zero_area (by positivity)] at h
    rw [phi_zero_area hc]
    linarith
  · have h1 : phi (2 * c) (2 ^ 2 * (1 / 2 * |A|)) = 2 * phi c (1 / 2 * |A|) :=
      phi_scale (by norm_num) hc (by positivity)
    have h2 : (2 : ℝ) ^ 2 * (1 / 2 * |A|) = 2 * |A| := by ring
    rw [h2] at h1
    linarith

section walls
variable {w w' : ℝ → ℂ} {x y ℓ : ℝ}

/-- Left wall: from `J = (x,y)` to a point of `x = 0`, arriving orthogonally.
`ℓ ≥ φ(x, |a_l|/2)`. -/
theorem wall_left (hw : ∀ t, HasDerivAt w (w' t) t) (hw' : Continuous w')
    (hsp : ∀ t ∈ Icc (0:ℝ) 1, ‖w' t‖ = ℓ) (hx : 0 < x) (h0 : w 0 = ⟨x, y⟩)
    (hend : (w 1).re = 0) (horth : (w' 1).im = 0) :
    phi x (1 / 2 * |areaLeft w w' x y|) ≤ ℓ := by
  have hfix : w 1 = refl 0 0 1 (w 1) := Complex.ext (by simp [refl_re, hend]) (by simp [refl_im])
  have hdir : 2 * w' 1 = 2 * ((1:ℝ) : ℂ) * (starRingEnd ℂ) (w' 1) :=
    Complex.ext (by simp) (by simp [horth])
  have key := unfold_dido (a := 0) (b := 0) (ε := 1) hw hw' hsp hfix hdir (by norm_num)
  have hn : ‖w 0 - refl 0 0 1 (w 0)‖ = 2 * x := by
    rw [norm_of_im_zero (by simp [h0, refl_im])]
    simp [h0, refl_re]
    rw [abs_of_pos (by linarith)]; ring
  rw [hn] at key
  refine phi_half hx ?_ key
  have : 2 * signedArea w w' - 1 / 2 * (0 * ((w 1).im - (w 0).im) + 0 * ((w 1).re - (w 0).re))
      + 1 / 2 * ((refl 0 0 1 (w 0)).re * (w 0).im - (refl 0 0 1 (w 0)).im * (w 0).re)
      = 2 * areaLeft w w' x y := by
    unfold areaLeft polyArea
    simp [h0, refl_re, refl_im, hend]
    ring
  rw [this, abs_mul]; norm_num

/-- Bottom wall (the stem): from `J = (x,y)` to a point of `y = 0`, arriving orthogonally.
`ℓ ≥ φ(y, |b|/2)`. -/
theorem wall_bottom (hw : ∀ t, HasDerivAt w (w' t) t) (hw' : Continuous w')
    (hsp : ∀ t ∈ Icc (0:ℝ) 1, ‖w' t‖ = ℓ) (hy : 0 < y) (h0 : w 0 = ⟨x, y⟩)
    (hend : (w 1).im = 0) (horth : (w' 1).re = 0) :
    phi y (1 / 2 * |areaBottom w w' x y|) ≤ ℓ := by
  have hfix : w 1 = refl 0 0 (-1) (w 1) := Complex.ext (by simp [refl_re]) (by simp [refl_im, hend])
  have hdir : 2 * w' 1 = 2 * ((-1:ℝ) : ℂ) * (starRingEnd ℂ) (w' 1) :=
    Complex.ext (by simp [horth]) (by simp)
  have key := unfold_dido (a := 0) (b := 0) (ε := -1) hw hw' hsp hfix hdir (by norm_num)
  have hn : ‖w 0 - refl 0 0 (-1) (w 0)‖ = 2 * y := by
    rw [norm_of_re_zero (by simp [h0, refl_re])]
    simp [h0, refl_im]
    rw [abs_of_pos (by linarith)]; ring
  rw [hn] at key
  refine phi_half hy ?_ key
  have : 2 * signedArea w w' - (-1) / 2 * (0 * ((w 1).im - (w 0).im) + 0 * ((w 1).re - (w 0).re))
      + 1 / 2 * ((refl 0 0 (-1) (w 0)).re * (w 0).im - (refl 0 0 (-1) (w 0)).im * (w 0).re)
      = -(2 * areaBottom w w' x y) := by
    unfold areaBottom polyArea
    simp [h0, refl_re, refl_im, hend]
    ring
  rw [this, abs_neg, abs_mul]; norm_num

/-- Right wall: from `J = (x,y)` to a point of `x = 1`, arriving orthogonally.
`ℓ ≥ φ(1-x, |a_r|/2)`. -/
theorem wall_right (hw : ∀ t, HasDerivAt w (w' t) t) (hw' : Continuous w')
    (hsp : ∀ t ∈ Icc (0:ℝ) 1, ‖w' t‖ = ℓ) (hx : x < 1) (h0 : w 0 = ⟨x, y⟩)
    (hend : (w 1).re = 1) (horth : (w' 1).im = 0) :
    phi (1 - x) (1 / 2 * |areaRight w w' x y|) ≤ ℓ := by
  have hfix : w 1 = refl 2 0 1 (w 1) := Complex.ext (by simp [refl_re, hend]; norm_num) (by simp [refl_im])
  have hdir : 2 * w' 1 = 2 * ((1:ℝ) : ℂ) * (starRingEnd ℂ) (w' 1) :=
    Complex.ext (by simp) (by simp [horth])
  have key := unfold_dido (a := 2) (b := 0) (ε := 1) hw hw' hsp hfix hdir (by norm_num)
  have hn : ‖w 0 - refl 2 0 1 (w 0)‖ = 2 * (1 - x) := by
    rw [norm_of_im_zero (by simp [h0, refl_im])]
    simp [h0, refl_re]
    rw [abs_of_neg (by linarith)]; ring
  rw [hn] at key
  refine phi_half (by linarith) ?_ key
  have : 2 * signedArea w w' - 1 / 2 * (2 * ((w 1).im - (w 0).im) + 0 * ((w 1).re - (w 0).re))
      + 1 / 2 * ((refl 2 0 1 (w 0)).re * (w 0).im - (refl 2 0 1 (w 0)).im * (w 0).re)
      = -(2 * areaRight w w' x y) := by
    unfold areaRight polyArea
    simp [h0, refl_re, refl_im, hend]
    ring
  rw [this, abs_neg, abs_mul]; norm_num

end walls

/-! ### The main case, geometric version -/

/-- **Main case of Section 7 (unequal areas), geometric version.**
Three `C¹` walls `wl, wb, wr : ℝ → ℂ` (derivatives `wl'`, `wb'`, `wr'` continuous), each of constant
speed (`‖w' t‖ = ℓ` on `[0,1]`, so of length `ℓ`), start at the junction `J = (x, y)` in the open unit
square, and end on the left side `Re = 0`, the bottom side `Im = 0` and the right side `Re = 1`
respectively, meeting the side orthogonally (the free-boundary condition, which makes the unfolded
curve `C¹`).  `areaLeft`, `areaBottom`, `areaRight` are the signed areas `a_l`, `b`, `a_r` of the
closed curves `C_l`, `C_b`, `C_r` of Section 7.  The only non-formal input is the pair of identities
`harea1`, `harea2` (`eq:areas` with `1/3` replaced by the areas `α₁, α₂` of the two bottom regions):
the regions `R_bl`, `R_br` have areas `α₁`, `α₂` and, by additivity of signed area over chains
(Jordan-curve territory), equal rectangle plus `C_l` plus `C_b`, resp. rectangle plus `C_r` minus `C_b`.
Conclusion: total wall length `≥ Φ_δ(x, y, b)`. -/
theorem main_geom_alpha
    {wl wl' wb wb' wr wr' : ℝ → ℂ} {ℓl ℓb ℓr x y α1 α2 : ℝ}
    (hx0 : 0 < x) (hx1 : x < 1) (hy0 : 0 < y)
    (hwl : ∀ t, HasDerivAt wl (wl' t) t) (hwl' : Continuous wl')
    (hspl : ∀ t ∈ Icc (0:ℝ) 1, ‖wl' t‖ = ℓl)
    (hwb : ∀ t, HasDerivAt wb (wb' t) t) (hwb' : Continuous wb')
    (hspb : ∀ t ∈ Icc (0:ℝ) 1, ‖wb' t‖ = ℓb)
    (hwr : ∀ t, HasDerivAt wr (wr' t) t) (hwr' : Continuous wr')
    (hspr : ∀ t ∈ Icc (0:ℝ) 1, ‖wr' t‖ = ℓr)
    (hl0 : wl 0 = ⟨x, y⟩) (hb0 : wb 0 = ⟨x, y⟩) (hr0 : wr 0 = ⟨x, y⟩)
    (hlend : (wl 1).re = 0) (hbend : (wb 1).im = 0) (hrend : (wr 1).re = 1)
    (hlorth : (wl' 1).im = 0) (hborth : (wb' 1).re = 0) (hrorth : (wr' 1).im = 0)
    (harea1 : α1 = x * y + areaLeft wl wl' x y + areaBottom wb wb' x y)
    (harea2 : α2 = (1 - x) * y + areaRight wr wr' x y - areaBottom wb wb' x y) :
    PhiAlpha α1 α2 x y (areaBottom wb wb' x y) ≤ ℓl + ℓr + ℓb := by
  have hl := wall_left hwl hwl' hspl hx0 hl0 hlend hlorth
  have hb := wall_bottom hwb hwb' hspb hy0 hb0 hbend hborth
  have hr := wall_right hwr hwr' hspr hx1 hr0 hrend hrorth
  have e1 : α1 - x * y - areaBottom wb wb' x y = areaLeft wl wl' x y := by linarith
  have e2 : α2 - (1 - x) * y + areaBottom wb wb' x y = areaRight wr wr' x y := by linarith
  unfold PhiAlpha PhiA
  rw [e1, e2]
  linarith

/-- **Main case of Section 7 (equal areas), geometric version**: total length `≥ Φ(x,y,b)`.
Hypotheses as in `main_geom_alpha`, with `AreaConstraints` (`eq:areas`) the explicit
region-area ↔ signed-area link. -/
theorem main_geom_Phi
    {wl wl' wb wb' wr wr' : ℝ → ℂ} {ℓl ℓb ℓr x y : ℝ}
    (hx0 : 0 < x) (hx1 : x < 1) (hy0 : 0 < y)
    (hwl : ∀ t, HasDerivAt wl (wl' t) t) (hwl' : Continuous wl')
    (hspl : ∀ t ∈ Icc (0:ℝ) 1, ‖wl' t‖ = ℓl)
    (hwb : ∀ t, HasDerivAt wb (wb' t) t) (hwb' : Continuous wb')
    (hspb : ∀ t ∈ Icc (0:ℝ) 1, ‖wb' t‖ = ℓb)
    (hwr : ∀ t, HasDerivAt wr (wr' t) t) (hwr' : Continuous wr')
    (hspr : ∀ t ∈ Icc (0:ℝ) 1, ‖wr' t‖ = ℓr)
    (hl0 : wl 0 = ⟨x, y⟩) (hb0 : wb 0 = ⟨x, y⟩) (hr0 : wr 0 = ⟨x, y⟩)
    (hlend : (wl 1).re = 0) (hbend : (wb 1).im = 0) (hrend : (wr 1).re = 1)
    (hlorth : (wl' 1).im = 0) (hborth : (wb' 1).re = 0) (hrorth : (wr' 1).im = 0)
    (hareas : AreaConstraints x y (areaLeft wl wl' x y) (areaRight wr wr' x y)
      (areaBottom wb wb' x y)) :
    Phi x y (areaBottom wb wb' x y) ≤ ℓl + ℓr + ℓb :=
  main_geom_alpha (α1 := 1 / 3) (α2 := 1 / 3) hx0 hx1 hy0 hwl hwl' hspl hwb hwb' hspb hwr hwr' hspr
    hl0 hb0 hr0 hlend hbend hrend hlorth hborth hrorth (by linarith [hareas.1])
    (by linarith [hareas.2])

/-- **Main case, geometric version, with Lemma G**: the total length of the three walls is `≥ L*`.
Hypotheses as in `main_geom_Phi`; the junction need only satisfy `y > 0` for Lemma G. -/
theorem main_geom_Lstar
    {wl wl' wb wb' wr wr' : ℝ → ℂ} {ℓl ℓb ℓr x y : ℝ}
    (hx0 : 0 < x) (hx1 : x < 1) (hy0 : 0 < y)
    (hwl : ∀ t, HasDerivAt wl (wl' t) t) (hwl' : Continuous wl')
    (hspl : ∀ t ∈ Icc (0:ℝ) 1, ‖wl' t‖ = ℓl)
    (hwb : ∀ t, HasDerivAt wb (wb' t) t) (hwb' : Continuous wb')
    (hspb : ∀ t ∈ Icc (0:ℝ) 1, ‖wb' t‖ = ℓb)
    (hwr : ∀ t, HasDerivAt wr (wr' t) t) (hwr' : Continuous wr')
    (hspr : ∀ t ∈ Icc (0:ℝ) 1, ‖wr' t‖ = ℓr)
    (hl0 : wl 0 = ⟨x, y⟩) (hb0 : wb 0 = ⟨x, y⟩) (hr0 : wr 0 = ⟨x, y⟩)
    (hlend : (wl 1).re = 0) (hbend : (wb 1).im = 0) (hrend : (wr 1).re = 1)
    (hlorth : (wl' 1).im = 0) (hborth : (wb' 1).re = 0) (hrorth : (wr' 1).im = 0)
    (hareas : AreaConstraints x y (areaLeft wl wl' x y) (areaRight wr wr' x y)
      (areaBottom wb wb' x y)) :
    Lstar ≤ ℓl + ℓr + ℓb :=
  (lemmaG_hand hx0 hx1 hy0).1.trans
    (main_geom_Phi hx0 hx1 hy0 hwl hwl' hspl hwb hwb' hspb hwr hwr' hspr hl0 hb0 hr0
      hlend hbend hrend hlorth hborth hrorth hareas)

/-- The geometric data of the main case produce the `Layout.yThreeSides` of `Assembly.lean`
(total length `ℓl + ℓr + ℓb`), with no remaining hypothesis on `L ≥ Φ`. -/
def layout_of_geom
    {wl wl' wb wb' wr wr' : ℝ → ℂ} {ℓl ℓb ℓr x y : ℝ}
    (hx0 : 0 < x) (hx1 : x < 1) (hy0 : 0 < y) (hy1 : y < 1)
    (hwl : ∀ t, HasDerivAt wl (wl' t) t) (hwl' : Continuous wl')
    (hspl : ∀ t ∈ Icc (0:ℝ) 1, ‖wl' t‖ = ℓl)
    (hwb : ∀ t, HasDerivAt wb (wb' t) t) (hwb' : Continuous wb')
    (hspb : ∀ t ∈ Icc (0:ℝ) 1, ‖wb' t‖ = ℓb)
    (hwr : ∀ t, HasDerivAt wr (wr' t) t) (hwr' : Continuous wr')
    (hspr : ∀ t ∈ Icc (0:ℝ) 1, ‖wr' t‖ = ℓr)
    (hl0 : wl 0 = ⟨x, y⟩) (hb0 : wb 0 = ⟨x, y⟩) (hr0 : wr 0 = ⟨x, y⟩)
    (hlend : (wl 1).re = 0) (hbend : (wb 1).im = 0) (hrend : (wr 1).re = 1)
    (hlorth : (wl' 1).im = 0) (hborth : (wb' 1).re = 0) (hrorth : (wr' 1).im = 0)
    (hareas : AreaConstraints x y (areaLeft wl wl' x y) (areaRight wr wr' x y)
      (areaBottom wb wb' x y)) :
    Layout (ℓl + ℓr + ℓb) :=
  Layout.yThreeSides x y (areaBottom wb wb' x y) hx0 hx1 hy0 hy1
    (main_geom_Phi hx0 hx1 hy0 hwl hwl' hspl hwb hwb' hspb hwr hwr' hspr hl0 hb0 hr0
      hlend hbend hrend hlorth hborth hrorth hareas)

/-- Unequal-area version of `layout_of_geom`: the `LayoutA.yThreeSides` of `Assembly.lean`
(areas `α₁ = 1/3 + δ₁`, `α₂ = 1/3 + δ₂` of the two bottom regions). -/
def layoutA_of_geom
    {wl wl' wb wb' wr wr' : ℝ → ℂ} {ℓl ℓb ℓr x y δ1 δ2 δ3 : ℝ}
    (hx0 : 0 < x) (hx1 : x < 1) (hy0 : 0 < y) (hy1 : y < 1)
    (hwl : ∀ t, HasDerivAt wl (wl' t) t) (hwl' : Continuous wl')
    (hspl : ∀ t ∈ Icc (0:ℝ) 1, ‖wl' t‖ = ℓl)
    (hwb : ∀ t, HasDerivAt wb (wb' t) t) (hwb' : Continuous wb')
    (hspb : ∀ t ∈ Icc (0:ℝ) 1, ‖wb' t‖ = ℓb)
    (hwr : ∀ t, HasDerivAt wr (wr' t) t) (hwr' : Continuous wr')
    (hspr : ∀ t ∈ Icc (0:ℝ) 1, ‖wr' t‖ = ℓr)
    (hl0 : wl 0 = ⟨x, y⟩) (hb0 : wb 0 = ⟨x, y⟩) (hr0 : wr 0 = ⟨x, y⟩)
    (hlend : (wl 1).re = 0) (hbend : (wb 1).im = 0) (hrend : (wr 1).re = 1)
    (hlorth : (wl' 1).im = 0) (hborth : (wb' 1).re = 0) (hrorth : (wr' 1).im = 0)
    (harea1 : 1 / 3 + δ1 = x * y + areaLeft wl wl' x y + areaBottom wb wb' x y)
    (harea2 : 1 / 3 + δ2 = (1 - x) * y + areaRight wr wr' x y - areaBottom wb wb' x y) :
    LayoutA (ℓl + ℓr + ℓb) δ1 δ2 δ3 :=
  LayoutA.yThreeSides x y (areaBottom wb wb' x y) hx0 hx1 hy0 hy1
    (main_geom_alpha hx0 hx1 hy0 hwl hwl' hspl hwb hwb' hspb hwr hwr' hspr hl0 hb0 hr0
      hlend hbend hrend hlorth hborth hrorth harea1 harea2)

end

end Sq3Proof
