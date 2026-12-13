/-
  A computer-free proof of Lemma 7.1 (`lem:G`, Φ ≥ L₃) and of the main case of Theorem 9.1
  (`thm:alpha`) of `papers/square3.pdf`, by pressure duality (`code/n3/tricks/PRESSURE_DUAL.md`).

  For 0 < x ≤ 1/2 the two bottom regions get pressures p₁ = 2(1-x), p₂ = 1/(2(1-x)); each wall is
  bounded by the one-wall lemma `bracket` (or is so long that the split already exceeds L₃), and the
  pieces are added up by `pressure_bound`. The case x > 1/2 follows by the symmetry x ↦ 1 - x.
-/
import Sq3Proof.Bracket
import Sq3Proof.Pressure
open Real

namespace Sq3Proof

/-- `Φ` with general side areas `α₁, α₂` (the function `Φ_δ` of Theorem 9.1, with `αᵢ = 1/3 + δᵢ`). -/
noncomputable def PhiA (α1 α2 x y b : ℝ) : ℝ :=
  phi x (1 / 2 * |α1 - x * y - b|) + phi (1 - x) (1 / 2 * |α2 - (1 - x) * y + b|)
    + phi y (1 / 2 * |b|)

theorem PhiA_third (x y b : ℝ) : PhiA (1 / 3) (1 / 3) x y b = Phi x y b := rfl

theorem PhiA_symm (α1 α2 x y b : ℝ) : PhiA α2 α1 (1 - x) y (-b) = PhiA α1 α2 x y b := by
  unfold PhiA
  have e1 : α2 - (1 - x) * y - -b = α2 - (1 - x) * y + b := by ring
  have e2 : α1 - (1 - (1 - x)) * y + -b = α1 - x * y - b := by ring
  rw [e1, e2, abs_neg, show 1 - (1 - x) = x by ring]
  ring

/-- The core estimate for `0 < x ≤ 1/2`: either the split is long outright, or the pressure bound holds. -/
theorem core_half {α1 α2 x y b : ℝ} (hx0 : 0 < x) (hx1 : x ≤ 1 / 2) (hy0 : 0 < y) :
    Lstar < PhiA α1 α2 x y b ∨
    (Lstar < 1 + y ∧ 1 + y ≤ PhiA α1 α2 x y b) ∨
    (PhiA α1 α2 x y b ≥ Lstar + 2 * (1 - x) * (α1 - 1 / 3) + 1 / (2 * (1 - x)) * (α2 - 1 / 3) ∧
      (x < 1 / 2 → PhiA α1 α2 x y b > Lstar + 2 * (1 - x) * (α1 - 1 / 3)
        + 1 / (2 * (1 - x)) * (α2 - 1 / 3))) := by
  set u := 1 - x with hu
  set p1 := 2 * u with hp1
  set p2 := 1 / (2 * u) with hp2
  set q := p1 - p2 with hq
  have hu0 : 1 / 2 ≤ u := by linarith
  have hx1' : 0 < 1 - x := by linarith
  set Pl := phi x (1 / 2 * |α1 - x * y - b|) with hPl
  set Pr := phi (1 - x) (1 / 2 * |α2 - (1 - x) * y + b|) with hPr
  set Ps := phi y (1 / 2 * |b|) with hPs
  have hsum : PhiA α1 α2 x y b = Pl + Pr + Ps := rfl
  have cl : x ≤ Pl := phi_ge_chord hx0 (by positivity)
  have cr : 1 - x ≤ Pr := phi_ge_chord hx1' (by positivity)
  have cs : y ≤ Ps := phi_ge_chord hy0 (by positivity)
  -- the cut y ≤ L₃ - 1
  rcases le_or_gt y 0.6234 with hy1 | hy
  swap
  · right; left; exact ⟨by have := Lstar_sub_one_lt; linarith, by rw [hsum]; linarith⟩
  have hp1pos : 0 < p1 := by rw [hp1]; linarith
  have hp2pos : 0 < p2 := by rw [hp2]; positivity
  have hp2u : p2 * (1 - x) = 1 / 2 := by rw [hp2, ← hu]; field_simp
  have hp1x : p1 * x = 2 * x * (1 - x) := by rw [hp1, hu]; ring
  have hq0 : 0 ≤ q := by
    rw [hq, hp1, hp2, sub_nonneg, div_le_iff₀ (by positivity)]; nlinarith
  have hp2h : 1 / 2 ≤ p2 := by
    rw [hp2, le_div_iff₀ (by positivity)]; linarith
  have hq1 : q ≤ 3 / 2 := by rw [hq, hp1]; linarith
  have hqy : q * y < 1 := by
    have := mul_le_mul hq1 hy1 hy0.le (by norm_num)
    norm_num at this ⊢; linarith
  -- left wall
  rcases bracket (c := x) (p := p1) (a := α1 - x * y - b) hx0 hp1pos
      (by rw [hp1x]; nlinarith [sq_nonneg (2 * x - 1)]) with hl | hl
  swap
  · left
    have := fail_left hx0 hx1
    rw [hp1x, show p1 = 2 * (1 - x) by rw [hp1]] at hl
    rw [hsum]; linarith
  -- right wall
  rcases bracket (c := 1 - x) (p := p2) (a := α2 - (1 - x) * y + b) hx1' hp2pos
      (by rw [hp2u]; norm_num) with hr | hr
  swap
  · left
    have := fail_right hx1
    have ha : arcsin (1 / 2) = π / 6 := by
      rw [← Real.sin_pi_div_six]
      exact Real.arcsin_sin (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
    rw [hp2u, ha, hp2, div_div_eq_mul_div, div_one, ← hu] at hr
    rw [hsum]; linarith
  -- stem
  have hstem : Lstar < Pl + Pr + Ps ∨ (Ps - q * b ≥ if q = 0 then y else Fmin (q * y) / q) := by
    by_cases h0 : q = 0
    · right; rw [if_pos h0, h0]; linarith
    · have hqpos : 0 < q := lt_of_le_of_ne hq0 (Ne.symm h0)
      rcases bracket (c := y) (p := q) (a := b) hy0 hqpos hqy with h | h
      · right; rw [if_neg h0]; linarith
      · left; have := fail_stem hqpos hq1 hqy.le; linarith
  rcases hstem with h | hs
  · left; rw [hsum]; exact h
  right; right
  obtain ⟨hmain, hR⟩ := pressure_bound (α1 := α1) (α2 := α2) (b := b) hx0 hx1 hy0.le hy1 hu hp1 hp2
    hq hl hr hs
  have hsq : 0 ≤ (1 - 2 * x) ^ 2 := sq_nonneg _
  rw [hsum]
  refine ⟨by nlinarith, fun hlt => ?_⟩
  have : 0 < (1 - 2 * x) ^ 2 := by have : 0 < 1 - 2 * x := by linarith
                                   positivity
  nlinarith

/-- Lemma 7.1 (`lem:G`), computer-free: `Φ(x, y, b) ≥ L₃` for every interior junction and every `b`,
strictly when `x ≠ 1/2`. -/
theorem lemmaG_hand {x y b : ℝ} (hx0 : 0 < x) (hx1 : x < 1) (hy0 : 0 < y) :
    Lstar ≤ Phi x y b ∧ (x ≠ 1 / 2 → Lstar < Phi x y b) := by
  have half : ∀ {x b : ℝ}, 0 < x → x ≤ 1 / 2 →
      Lstar ≤ Phi x y b ∧ (x < 1 / 2 → Lstar < Phi x y b) := by
    intro x b hx0 hx1
    rw [← PhiA_third]
    rcases core_half (α1 := 1 / 3) (α2 := 1 / 3) (b := b) hx0 hx1 hy0 with h | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact ⟨h.le, fun _ => h⟩
    · exact ⟨(h1.trans_le h2).le, fun _ => h1.trans_le h2⟩
    · refine ⟨by simpa using h1, fun hlt => by simpa using h2 hlt⟩
  rcases le_or_gt x (1 / 2) with hx | hx
  · obtain ⟨h1, h2⟩ := half (b := b) hx0 hx
    exact ⟨h1, fun hne => h2 (lt_of_le_of_ne hx hne)⟩
  · have e : Phi x y b = Phi (1 - x) y (-b) := by
      rw [← Phi_symm (1 - x) y (-b)]; simp
    obtain ⟨h1, h2⟩ := half (b := -b) (x := 1 - x) (by linarith) (by linarith)
    rw [e]; exact ⟨h1, fun _ => h2 (by linarith)⟩

/-- Main case of Theorem 9.1 (`thm:alpha`), computer-free and for all `δ`, with any penalty `K ≥ 1`. -/
theorem alpha_main {d1 d2 K x y b : ℝ} (hK : 1 ≤ K) (hx0 : 0 < x) (hx1 : x < 1) (hy0 : 0 < y) :
    Lstar ≤ PhiA (1 / 3 + d1) (1 / 3 + d2) x y b + K * (|d1| + |d2| + |d1 + d2|) := by
  have half : ∀ {x b d1 d2 : ℝ}, 0 < x → x ≤ 1 / 2 →
      Lstar ≤ PhiA (1 / 3 + d1) (1 / 3 + d2) x y b + K * (|d1| + |d2| + |d1 + d2|) := by
    intro x b d1 d2 hx0 hx1
    have hn : 0 ≤ K * (|d1| + |d2| + |d1 + d2|) := by
      have : 0 ≤ |d1| + |d2| + |d1 + d2| := by positivity
      nlinarith
    rcases core_half (α1 := 1 / 3 + d1) (α2 := 1 / 3 + d2) (b := b) hx0 hx1 hy0 with
      h | ⟨h1, h2⟩ | ⟨h1, -⟩
    · linarith
    · linarith
    · obtain ⟨a1, a2, a3, a4⟩ := pressure_ranges (u := 1 - x) hx0 hx1 rfl rfl rfl
      have := penalty (d1 := d1) (d2 := d2) a1 a2 a3 (by linarith) hK
      simp only [add_sub_cancel_left] at h1
      linarith
  rcases le_or_gt x (1 / 2) with hx | hx
  · exact half hx0 hx
  · have e : PhiA (1 / 3 + d1) (1 / 3 + d2) x y b = PhiA (1 / 3 + d2) (1 / 3 + d1) (1 - x) y (-b) := by
      rw [← PhiA_symm (1 / 3 + d2) (1 / 3 + d1) (1 - x) y (-b)]; simp
    have := half (x := 1 - x) (b := -b) (d1 := d2) (d2 := d1) (by linarith) (by linarith)
    rw [e]
    have h3 : |d2| + |d1| + |d2 + d1| = |d1| + |d2| + |d1 + d2| := by rw [add_comm d2 d1]; ring
    rw [h3] at this
    linarith

/-! ### Equality case of Lemma 7.1 -/

section
open Real

/-- Equality case of Lemma 7.1: `Φ = L₃` only at `(1/2, y*, 0)`. -/
theorem lemmaG_eq {x y b : ℝ} (hx0 : 0 < x) (hx1 : x < 1) (hy0 : 0 < y)
    (h : Phi x y b = Lstar) : x = 1 / 2 ∧ y = ystar ∧ b = 0 := by
  have hx : x = 1 / 2 := by
    by_contra hne
    have := (lemmaG_hand (b := b) hx0 hx1 hy0).2 hne
    linarith
  subst hx
  refine ⟨rfl, ?_⟩
  unfold Phi at h
  have e2 : (1:ℝ) - 1 / 2 = 1 / 2 := by norm_num
  rw [e2] at h
  set al : ℝ := 1 / 3 - 1 / 2 * y - b with hal
  set ar : ℝ := 1 / 3 - 1 / 2 * y + b with har
  have hal' : 1 / 3 - 1 / 2 * y - b = al := rfl
  have hr' : 1 / 3 - 1 / 2 * y + b = ar := rfl
  set Pl := phi (1 / 2) (1 / 2 * |al|) with hPl
  set Pr := phi (1 / 2) (1 / 2 * |ar|) with hPr
  set Ps := phi y (1 / 2 * |b|) with hPs
  have cl : 1 / 2 ≤ Pl := phi_ge_chord (by norm_num) (by positivity)
  have cr : 1 / 2 ≤ Pr := phi_ge_chord (by norm_num) (by positivity)
  have cs : y ≤ Ps := phi_ge_chord hy0 (by positivity)
  have hy1 : y ≤ 0.6234 := by
    by_contra hn
    rw [not_le] at hn
    have := Lstar_sub_one_lt
    linarith
  have hpi := Real.pi_gt_three
  have hL := Lstar_lt
  have hlt1 : Pl < 5 * π / 6 := by
    by_contra hn; rw [not_lt] at hn; linarith
  have hlt2 : Pr < 5 * π / 6 := by
    by_contra hn; rw [not_lt] at hn; linarith
  have ha : arcsin ((1:ℝ) * (1 / 2)) = π / 6 := by
    rw [one_mul, ← Real.sin_pi_div_six]
    exact Real.arcsin_sin (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
  have br : ∀ a : ℝ, phi (1 / 2) (1 / 2 * |a|) < 5 * π / 6 →
      Fmin (1 / 2) ≤ phi (1 / 2) (1 / 2 * |a|) - a := by
    intro a hlt
    rcases bracket (c := 1 / 2) (p := 1) (a := a) (by norm_num) one_pos (by norm_num) with h1 | h1
    · simpa using h1
    · rw [ha] at h1; linarith
  have bl := br al hlt1
  have brr := br ar hlt2
  have hsum : al + ar = 2 / 3 - y := by rw [hal, har]; ring
  have hF := two_Fmin_half_add
  have el : Pl - al = Fmin (1 / 2) := by linarith
  have er : Pr - ar = Fmin (1 / 2) := by linarith
  have es : Ps = y := by linarith
  have hb : b = 0 := (stem_eq hy0).1 es
  have hl := (side_wall_eq (a := al) el hlt1).2
  have hsa := side_arg
  refine ⟨?_, hb⟩
  rw [hb] at hal
  linarith

theorem lemmaG_eq_iff {x y b : ℝ} (hx0 : 0 < x) (hx1 : x < 1) (hy0 : 0 < y) :
    Phi x y b = Lstar ↔ x = 1 / 2 ∧ y = ystar ∧ b = 0 := by
  refine ⟨lemmaG_eq hx0 hx1 hy0, ?_⟩
  rintro ⟨rfl, rfl, rfl⟩
  exact Phi_critical_value

end

end Sq3Proof
