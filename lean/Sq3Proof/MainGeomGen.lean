import Sq3Proof.MainGeom
import Sq3Proof.DidoPW

/-!
# Wall lemmas without the orthogonality hypotheses

Versions of `unfold_dido`, `wall_left`, `wall_bottom`, `wall_right`, `main_geom_alpha`,
`main_geom_Phi`, `main_geom_Lstar` (suffix `_gen`) in which the walls need not meet the sides at a
right angle: the unfolded curve (wall followed by its mirror image) is only piecewise `C¹`, and
Dido's inequality is applied in its piecewise form `dido_pw`.
-/

open MeasureTheory Set Complex
open scoped Real

namespace Sq3Proof

noncomputable section

/-- The mirror image `t ↦ refl (w (1 - t))` of the wall, traversed backwards. -/
def reflRev (a b ε : ℝ) (w : ℝ → ℂ) : ℝ → ℂ := fun t => refl a b ε (w (1 - t))
def reflRev' (ε : ℝ) (w' : ℝ → ℂ) : ℝ → ℂ := fun t => (ε : ℂ) * (starRingEnd ℂ) (w' (1 - t))

section
variable {w w' : ℝ → ℂ} {a b ε : ℝ}

lemma reflRev_hasDerivAt (hw : ∀ t, HasDerivAt w (w' t) t) (t : ℝ) :
    HasDerivAt (reflRev a b ε w) (reflRev' ε w' t) t := by
  have h1 : HasDerivAt (fun x : ℝ => w (1 - x)) (-1 * w' (1 - t)) t := by
    have h2 : HasDerivAt (fun x : ℝ => 1 - x) (-1) t := by
      simpa using (hasDerivAt_id t).const_sub (1 : ℝ)
    have := (hw (1 - t)).scomp_of_eq t h2 rfl
    simpa [Function.comp_def, mul_comm] using this
  have h2 : HasDerivAt (fun x : ℝ => (starRingEnd ℂ) (w (1 - x)))
      ((starRingEnd ℂ) (-1 * w' (1 - t))) t :=
    Complex.conjCLE.hasFDerivAt.comp_hasDerivAt t h1
  have h3 := ((h2.const_mul (ε : ℂ)).const_sub (⟨a, b⟩ : ℂ))
  have e : reflRev a b ε w = fun x : ℝ => (⟨a, b⟩ : ℂ) - (ε : ℂ) * (starRingEnd ℂ) (w (1 - x)) :=
    rfl
  rw [e]
  convert h3 using 1
  simp only [reflRev', map_mul, map_neg, map_one, Complex.conj_ofReal]
  ring

lemma continuous_reflRev' (hw' : Continuous w') : Continuous (reflRev' ε w') := by
  unfold reflRev'
  have := Complex.continuous_conj
  fun_prop

lemma signedArea_reflRev (hw : ∀ t, HasDerivAt w (w' t) t) (hw' : Continuous w') (hε : ε * ε = 1) :
    signedArea (reflRev a b ε w) (reflRev' ε w')
      = signedArea w w' - ε / 2 * (a * ((w 1).im - (w 0).im) + b * ((w 1).re - (w 0).re)) := by
  have hwc : Continuous w := continuous_iff_continuousAt.2 fun t => (hw t).continuousAt
  set g : ℝ → ℝ := fun s => (w s).re * (w' s).im - (w s).im * (w' s).re with hg
  have hgc : Continuous g := by simp only [hg]; fun_prop
  set h : ℝ → ℝ := fun s => g s - ε * a * (w' s).im - ε * b * (w' s).re with hh
  have hhc : Continuous h := by simp only [hh]; fun_prop
  have hpt : ∀ t, ((reflRev a b ε w) t).re * ((reflRev' ε w') t).im
      - ((reflRev a b ε w) t).im * ((reflRev' ε w') t).re = h (1 - t) := by
    intro t
    simp only [reflRev, reflRev', refl_re, refl_im, hh, hg]
    simp
    linear_combination ((w (1 - t)).re * (w' (1 - t)).im - (w (1 - t)).im * (w' (1 - t)).re) * hε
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
  have h3 : ∫ s in (0:ℝ)..1, h s = (∫ s in (0:ℝ)..1, g s)
      - ε * a * ((w 1).im - (w 0).im) - ε * b * ((w 1).re - (w 0).re) := by
    have c2 : Continuous fun s => ε * a * (w' s).im := by fun_prop
    have c3 : Continuous fun s => ε * b * (w' s).re := by fun_prop
    have c12 : Continuous fun s => g s - ε * a * (w' s).im := by fun_prop
    simp only [hh]
    rw [intervalIntegral.integral_sub (c12.intervalIntegrable _ _) (c3.intervalIntegrable _ _),
      intervalIntegral.integral_sub (hgc.intervalIntegrable _ _) (c2.intervalIntegrable _ _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, hre, him]
  unfold signedArea
  simp_rw [hpt]
  rw [intervalIntegral.integral_comp_sub_left h 1]
  simp only [sub_self, sub_zero]
  rw [h3]
  ring

/-- Dido's inequality applied to a wall followed by its mirror image: the unfolded curve is only
piecewise `C¹` (a corner at the junction when the wall does not meet the side orthogonally). -/
theorem unfold_dido_gen (hw : ∀ t, HasDerivAt w (w' t) t) (hw' : Continuous w')
    {ℓ : ℝ} (hsp : ∀ t ∈ Icc (0:ℝ) 1, ‖w' t‖ = ℓ)
    (hfix : w 1 = refl a b ε (w 1)) (hε : ε * ε = 1) :
    phi ‖w 0 - refl a b ε (w 0)‖
      |2 * signedArea w w' - ε / 2 * (a * ((w 1).im - (w 0).im) + b * ((w 1).re - (w 0).re))
        + 1 / 2 * ((refl a b ε (w 0)).re * (w 0).im - (refl a b ε (w 0)).im * (w 0).re)|
      ≤ 2 * ℓ := by
  have hε1 : |ε| = 1 := by
    rcases mul_self_eq_one_iff.1 hε with h | h <;> simp [h]
  have key := dido_pw (η := w) (η' := w') (ζ := reflRev a b ε w) (ζ' := reflRev' ε w')
    hw hw' (reflRev_hasDerivAt hw) (continuous_reflRev' hw')
    (by simp only [reflRev, sub_zero]; exact hfix.symm) hsp
    (by
      intro t ht
      simp only [reflRev', norm_mul, Complex.norm_conj, Complex.norm_real, Real.norm_eq_abs, hε1,
        one_mul]
      exact hsp (1 - t) ⟨by linarith [ht.2], by linarith [ht.1]⟩)
  have e1 : reflRev a b ε w 1 = refl a b ε (w 0) := by simp [reflRev]
  rw [e1, signedArea_reflRev hw hw' hε] at key
  convert key using 3
  ring

end

section walls
variable {w w' : ℝ → ℂ} {x y ℓ : ℝ}

/-- Left wall, no orthogonality: `ℓ ≥ φ(x, |a_l|/2)`. -/
theorem wall_left_gen (hw : ∀ t, HasDerivAt w (w' t) t) (hw' : Continuous w')
    (hsp : ∀ t ∈ Icc (0:ℝ) 1, ‖w' t‖ = ℓ) (hx : 0 < x) (h0 : w 0 = ⟨x, y⟩)
    (hend : (w 1).re = 0) :
    phi x (1 / 2 * |areaLeft w w' x y|) ≤ ℓ := by
  have hfix : w 1 = refl 0 0 1 (w 1) := Complex.ext (by simp [refl_re, hend]) (by simp [refl_im])
  have key := unfold_dido_gen (a := 0) (b := 0) (ε := 1) hw hw' hsp hfix (by norm_num)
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

/-- Bottom wall, no orthogonality: `ℓ ≥ φ(y, |b|/2)`. -/
theorem wall_bottom_gen (hw : ∀ t, HasDerivAt w (w' t) t) (hw' : Continuous w')
    (hsp : ∀ t ∈ Icc (0:ℝ) 1, ‖w' t‖ = ℓ) (hy : 0 < y) (h0 : w 0 = ⟨x, y⟩)
    (hend : (w 1).im = 0) :
    phi y (1 / 2 * |areaBottom w w' x y|) ≤ ℓ := by
  have hfix : w 1 = refl 0 0 (-1) (w 1) := Complex.ext (by simp [refl_re]) (by simp [refl_im, hend])
  have key := unfold_dido_gen (a := 0) (b := 0) (ε := -1) hw hw' hsp hfix (by norm_num)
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

/-- Right wall, no orthogonality: `ℓ ≥ φ(1-x, |a_r|/2)`. -/
theorem wall_right_gen (hw : ∀ t, HasDerivAt w (w' t) t) (hw' : Continuous w')
    (hsp : ∀ t ∈ Icc (0:ℝ) 1, ‖w' t‖ = ℓ) (hx : x < 1) (h0 : w 0 = ⟨x, y⟩)
    (hend : (w 1).re = 1) :
    phi (1 - x) (1 / 2 * |areaRight w w' x y|) ≤ ℓ := by
  have hfix : w 1 = refl 2 0 1 (w 1) := Complex.ext (by simp [refl_re, hend]; norm_num) (by simp [refl_im])
  have key := unfold_dido_gen (a := 2) (b := 0) (ε := 1) hw hw' hsp hfix (by norm_num)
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

/-! ### The main case, geometric version, without orthogonality -/

/-- `main_geom_alpha` without the three orthogonality hypotheses. -/
theorem main_geom_alpha_gen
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
    (harea1 : α1 = x * y + areaLeft wl wl' x y + areaBottom wb wb' x y)
    (harea2 : α2 = (1 - x) * y + areaRight wr wr' x y - areaBottom wb wb' x y) :
    PhiAlpha α1 α2 x y (areaBottom wb wb' x y) ≤ ℓl + ℓr + ℓb := by
  have hl := wall_left_gen hwl hwl' hspl hx0 hl0 hlend
  have hb := wall_bottom_gen hwb hwb' hspb hy0 hb0 hbend
  have hr := wall_right_gen hwr hwr' hspr hx1 hr0 hrend
  have e1 : α1 - x * y - areaBottom wb wb' x y = areaLeft wl wl' x y := by linarith
  have e2 : α2 - (1 - x) * y + areaBottom wb wb' x y = areaRight wr wr' x y := by linarith
  unfold PhiAlpha PhiA
  rw [e1, e2]
  linarith

/-- `main_geom_Phi` without the orthogonality hypotheses: total length `≥ Φ(x,y,b)`. -/
theorem main_geom_Phi_gen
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
    (hareas : AreaConstraints x y (areaLeft wl wl' x y) (areaRight wr wr' x y)
      (areaBottom wb wb' x y)) :
    Phi x y (areaBottom wb wb' x y) ≤ ℓl + ℓr + ℓb :=
  main_geom_alpha_gen (α1 := 1 / 3) (α2 := 1 / 3) hx0 hx1 hy0 hwl hwl' hspl hwb hwb' hspb hwr hwr'
    hspr hl0 hb0 hr0 hlend hbend hrend (by linarith [hareas.1]) (by linarith [hareas.2])

/-- `main_geom_Lstar` without the orthogonality hypotheses: total length `≥ L*`. -/
theorem main_geom_Lstar_gen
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
    (hareas : AreaConstraints x y (areaLeft wl wl' x y) (areaRight wr wr' x y)
      (areaBottom wb wb' x y)) :
    Lstar ≤ ℓl + ℓr + ℓb :=
  (lemmaG_hand hx0 hx1 hy0).1.trans
    (main_geom_Phi_gen hx0 hx1 hy0 hwl hwl' hspl hwb hwb' hspb hwr hwr' hspr hl0 hb0 hr0
      hlend hbend hrend hareas)

end

end Sq3Proof
