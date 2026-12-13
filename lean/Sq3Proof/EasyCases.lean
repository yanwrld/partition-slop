/-
  Easy cases of the three-way equal-area split (`papers/square3.tex`):
  Lemma 4.2 (`lem:E`, one-arc table), Lemma `lem:F` (islands), Section 5 (`prop:count`, counting),
  Section 6 (`prop:ruleout`, the easy cases), the 'Large b' step of Lemma `lem:G`, and the
  non-main-case parts of Theorem `thm:alpha` (unequal areas).
  The geometric inputs (Lemmas A, C, D, Euler's formula, ...) are NOT formalized; their
  consequences are taken as explicit hypotheses.
-/
import Sq3Proof.Constants

open Real

namespace Sq3Proof

/-! ### Numeric facts -/

lemma sqrt_2pi3_gt : (1.4472 : ℝ) < √(2 * π / 3) := by
  rw [Real.lt_sqrt (by norm_num)]; nlinarith [pi_gt_d6]

lemma sqrt_pi3_gt : (1.0233 : ℝ) < √(π / 3) := by
  rw [Real.lt_sqrt (by norm_num)]; nlinarith [pi_gt_d6]

/-- Lemma `lem:E`, table: every entry (lower bound for `P(U)`) is at least `1`.
Values: `√(2π/3) > 1.4472`, `√(π/3) > 1.0233`, `2√(π/3) > 2.0466` (the paper writes `2.0467`, which
is a rounding up of `2.04665`; `2.0466` is the correct lower bound), `2√(2π/3) > 2.8944`, and `1`. -/
theorem one_arc_table :
    (1 ≤ √(2 * π / 3) ∧ 1.4472 < √(2 * π / 3)) ∧
    (1 ≤ √(π / 3) ∧ 1.0233 < √(π / 3)) ∧
    (1 ≤ 2 * √(π / 3) ∧ 2.0466 < 2 * √(π / 3)) ∧
    (1 ≤ 2 * √(2 * π / 3) ∧ 2.8944 < 2 * √(2 * π / 3)) := by
  have h1 := sqrt_2pi3_gt; have h2 := sqrt_pi3_gt
  refine ⟨⟨by linarith, h1⟩, ⟨by linarith, h2⟩, ⟨by linarith, by linarith⟩,
    ⟨by linarith, by linarith⟩⟩

/-- Lemma `lem:F` (islands): `2√(π/3) > Lstar`. -/
theorem island_gt : Lstar < 2 * √(π / 3) := by
  have := sqrt_pi3_gt; have := Lstar_lt; linarith

/-- Section 6, two cross-walls: `L ≥ 1 + 1 = 2 > Lstar`. -/
theorem cross_walls_gt (L P1 P2 : ℝ) (h : L ≥ P1 + P2) (h1 : 1 ≤ P1) (h2 : 1 ≤ P2) :
    Lstar < L := by
  have := Lstar_lt; linarith

/-- Section 6, Y with two ends on one closed side, third end off the segment `σ`: `2L ≥ P1+P2+P3`
(eq. `eq:2L`) with `P1 ≥ √(2π/3)` (Lemma C) and `P2, P3 ≥ 1` (Lemma E) gives `L ≥ 1.7236 > Lstar`. -/
theorem Y_one_side (L P1 P2 P3 : ℝ) (h : 2 * L ≥ P1 + P2 + P3)
    (h1 : √(2 * π / 3) ≤ P1) (h2 : 1 ≤ P2) (h3 : 1 ≤ P3) :
    1.7236 ≤ L ∧ Lstar < L := by
  have := sqrt_2pi3_gt; have := Lstar_lt
  constructor <;> linarith

/-- Section 6, Y with all three ends on one closed side: `2L ≥ 2√(2π/3) + 1`. -/
theorem Y_all_one_side (L P1 P2 P3 : ℝ) (h : 2 * L ≥ P1 + P2 + P3)
    (h1 : √(2 * π / 3) ≤ P1) (h2 : √(2 * π / 3) ≤ P2) (h3 : 1 ≤ P3) :
    1.9472 ≤ L ∧ Lstar < L := by
  have := sqrt_2pi3_gt; have := Lstar_lt
  constructor <;> linarith

/-- Section 5, `prop:count`. `nJ` junctions, `t` components of the junction forest, `nX` cross-walls.
From Euler's formula (`n_W = nJ + 2`) the number of walls from a junction to `∂Q` is `2 + t - nX`
(`hX` says it is nonnegative); the forest has `nJ - t` edges (`htJ : t ≤ nJ`, forest with `t`
components; `ht1`: `t ≥ 1` if `nJ ≥ 1`). Every junction has degree `≥ 3`: `hdeg` is
`3 nJ ≤ 2 (nJ - t) + (2 + t - nX)` with subtraction cleared. `hnoj`: with no junction all `2 + t - nX`
junction-to-boundary walls vanish, i.e. `nX = 2 + t`. Conclusion: two cross-walls or a single Y. -/
theorem count_layouts (nJ t nX : ℕ) (htJ : t ≤ nJ) (ht1 : 0 < nJ → 1 ≤ t)
    (hX : nX ≤ 2 + t)
    (hdeg : 3 * nJ + 2 * t + nX ≤ 2 * nJ + 2 + t)
    (hnoj : nJ = 0 → nX = 2 + t) :
    (nJ = 0 ∧ t = 0 ∧ nX = 2) ∨ (nJ = 1 ∧ t = 1 ∧ nX = 0) := by
  omega

/-- Lemma `lem:G`, 'Large b': `|b| > 1.1`, `0 ≤ y ≤ 1` give `2√(π|b|/2) - y > 1.6289 > Lstar`. -/
theorem large_b (b y : ℝ) (hb : 1.1 < |b|) (hy0 : 0 ≤ y) (hy1 : y ≤ 1) :
    1.6289 < 2 * √(π * |b| / 2) - y ∧ Lstar < 2 * √(π * |b| / 2) - y := by
  have hs : (1.31445 : ℝ) < √(π * |b| / 2) := by
    rw [Real.lt_sqrt (by norm_num)]; nlinarith [pi_gt_d6]
  have := Lstar_lt
  constructor <;> linarith

/-! ### Theorem `thm:alpha`, non-main cases -/

/-- The one-arc lower bound `e(α) = min(√(πα), 1, √(π(1-α)))`. -/
noncomputable def eArc (α : ℝ) : ℝ := min (min (√(π * α)) 1) (√(π * (1 - α)))

/-- Islands, unequal areas: `2√(0.2413π) > 1.7413 > Lstar`. -/
theorem island_alpha : 1.7413 < 2 * √(0.2413 * π) ∧ Lstar < 1.7413 := by
  refine ⟨?_, by linarith [Lstar_lt]⟩
  have : (0.87065 : ℝ) < √(0.2413 * π) := by
    rw [Real.lt_sqrt (by norm_num)]; nlinarith [pi_gt_d6]
  linarith

lemma eArc_ge_aux (α : ℝ) (h1 : 0.2413 ≤ α) (h2 : α ≤ 0.4253) : 0.8706 < eArc α := by
  have a : (0.8706 : ℝ) < √(π * α) := by
    rw [Real.lt_sqrt (by norm_num)]; nlinarith [pi_gt_d6]
  have c : (0.8706 : ℝ) < √(π * (1 - α)) := by
    rw [Real.lt_sqrt (by norm_num)]; nlinarith [pi_gt_d6]
  unfold eArc
  exact lt_min (lt_min a (by norm_num)) c

/-- `e(α) > 0.8706` on `[0.2413, 0.4253]`; and `e(1/3) = 1`. -/
theorem eArc_bound (α : ℝ) (h1 : 0.2413 ≤ α) (h2 : α ≤ 0.4253) :
    0.8706 < eArc α ∧ 2 * 0.8706 > Lstar := by
  refine ⟨eArc_ge_aux α h1 h2, by linarith [Lstar_lt]⟩

theorem eArc_third : eArc (1 / 3) = 1 := by
  unfold eArc
  have a : (1 : ℝ) ≤ √(π * (1 / 3)) := by
    rw [Real.le_sqrt (by nlinarith [pi_pos])]; nlinarith [pi_gt_d6]; nlinarith [pi_pos]
  have c : (1 : ℝ) ≤ √(π * (1 - 1 / 3)) := by
    rw [Real.le_sqrt (by nlinarith [pi_pos])]; nlinarith [pi_gt_d6]; nlinarith [pi_pos]
  rw [min_eq_right a, min_eq_left c]

/-- Two cross-walls, unequal areas: both end faces pay `≥ e(α) > 0.8706`, so `L > 1.7412 > Lstar`. -/
theorem cross_walls_alpha (L P1 P2 α1 α2 : ℝ) (h : L ≥ P1 + P2)
    (hα1 : 0.2413 ≤ α1) (hα1' : α1 ≤ 0.4253) (hα2 : 0.2413 ≤ α2) (hα2' : α2 ≤ 0.4253)
    (h1 : eArc α1 ≤ P1) (h2 : eArc α2 ≤ P2) : 1.7412 < L ∧ Lstar < L := by
  have := eArc_ge_aux α1 hα1 hα1'; have := eArc_ge_aux α2 hα2 hα2'; have := Lstar_lt
  constructor <;> linarith

/-- Slope bound `√(2π)/(2√0.2413) < 2.552`, in the equivalent form `√(2π) < 2.552 · 2√0.2413`. -/
theorem slope_sqrt2pi : √(2 * π) / (2 * √0.2413) < 2.552 ∧ (2.552 : ℝ) < 2.8 := by
  refine ⟨?_, by norm_num⟩
  have h0 : (0 : ℝ) < √0.2413 := Real.sqrt_pos.2 (by norm_num)
  rw [div_lt_iff₀ (by positivity)]
  have a : √(2 * π) < 2.5067 := by
    rw [Real.sqrt_lt' (by norm_num)]; nlinarith [pi_lt_d6]
  have b : (0.4912 : ℝ) < √0.2413 := by
    rw [Real.lt_sqrt (by norm_num)]; norm_num
  nlinarith

/-- Slope bound `√π/(2√0.2413) < 1.805 < 2.8`. -/
theorem slope_sqrtpi : √π / (2 * √0.2413) < 1.805 ∧ (1.805 : ℝ) < 2.8 := by
  refine ⟨?_, by norm_num⟩
  have h0 : (0 : ℝ) < √0.2413 := Real.sqrt_pos.2 (by norm_num)
  rw [div_lt_iff₀ (by positivity)]
  have a : √π < 1.7725 := by
    rw [Real.sqrt_lt' (by norm_num)]; nlinarith [pi_lt_d6]
  have b : (0.4912 : ℝ) < √0.2413 := by
    rw [Real.lt_sqrt (by norm_num)]; norm_num
  nlinarith

/-- `2 · 1.7236 = 3.4472 > 2 Lstar`. -/
theorem table_gt_two_Lstar : 2 * Lstar < 3.4472 := by linarith [Lstar_lt]

/-- Area range: `|δ| ≤ 0.0919 ⇒ 1/3 + δ ∈ [0.2413, 0.4253]`. -/
theorem area_range (δ : ℝ) (h : |δ| ≤ 0.0919) :
    0.2413 ≤ 1 / 3 + δ ∧ 1 / 3 + δ ≤ 0.4253 := by
  have := abs_le.1 h
  constructor <;> linarith [this.1, this.2]

/-- Lipschitz bound for the two-corner/one-side term: `√(2πα) ≥ √(2π/3) - 2.8|α - 1/3|`. -/
theorem sqrt2pi_lipschitz (α : ℝ) (h1 : 0.2413 ≤ α) (h2 : α ≤ 0.4253) :
    √(2 * π / 3) - 2.8 * |α - 1 / 3| ≤ √(2 * π * α) := by
  set s0 := √(2 * π / 3) with hs0
  set s := √(2 * π * α) with hs
  have e0 : s0 ^ 2 = 2 * π / 3 := Real.sq_sqrt (by positivity)
  have e1 : s ^ 2 = 2 * π * α := Real.sq_sqrt (by nlinarith [pi_pos])
  have p0 : 1.4472 < s0 := sqrt_2pi3_gt
  have p1 : (1.231 : ℝ) < s := by
    rw [hs, Real.lt_sqrt (by norm_num)]; nlinarith [pi_gt_d6]
  rcases le_total α (1 / 3) with h | h
  · rw [abs_of_nonpos (by linarith)]
    -- (s0 - s)(s0 + s) = 2π(1/3 - α)
    have key : (s0 - s) * (s0 + s) = 2 * π * (1 / 3 - α) := by nlinarith
    by_contra hc
    push Not at hc
    have : 2.8 * (1 / 3 - α) * (s0 + s) < (s0 - s) * (s0 + s) := by
      apply mul_lt_mul_of_pos_right _ (by linarith); linarith
    nlinarith [pi_lt_d6]
  · rw [abs_of_nonneg (by linarith)]
    have : s0 ≤ s := Real.sqrt_le_sqrt (by nlinarith [pi_pos])
    nlinarith

/-- Lipschitz bound for the one-arc bound: `e(α) ≥ 1 - 2.8|α - 1/3|`. -/
theorem eArc_lipschitz (α : ℝ) (h1 : 0.2413 ≤ α) (h2 : α ≤ 0.4253) :
    1 - 2.8 * |α - 1 / 3| ≤ eArc α := by
  have hr : 1 - 2.8 * |α - 1 / 3| ≤ 1 := by linarith [abs_nonneg (α - 1 / 3)]
  have a : 1 - 2.8 * |α - 1 / 3| ≤ √(π * α) := by
    set s := √(π * α) with hs
    have e1 : s ^ 2 = π * α := Real.sq_sqrt (by nlinarith [pi_pos])
    have p1 : (0.87 : ℝ) < s := by
      rw [hs, Real.lt_sqrt (by norm_num)]; nlinarith [pi_gt_d6]
    rcases le_total α (1 / 3) with h | h
    · rw [abs_of_nonpos (by linarith)]
      by_contra hc; push Not at hc
      have : 2.8 * (1 / 3 - α) * (1 + s) < (1 - s) * (1 + s) := by
        apply mul_lt_mul_of_pos_right _ (by linarith); linarith
      nlinarith [pi_gt_d6, pi_lt_d6]
    · rw [abs_of_nonneg (by linarith)]
      have : (1 : ℝ) ≤ s := by
        rw [hs, Real.le_sqrt (by nlinarith [pi_pos])]; nlinarith [pi_gt_d6]; nlinarith [pi_pos]
      linarith
  have c : 1 - 2.8 * |α - 1 / 3| ≤ √(π * (1 - α)) := by
    set s := √(π * (1 - α)) with hs
    have e1 : s ^ 2 = π * (1 - α) := Real.sq_sqrt (by nlinarith [pi_pos])
    have p1 : (1.3 : ℝ) < s := by
      rw [hs, Real.lt_sqrt (by norm_num)]; nlinarith [pi_gt_d6]
    rcases le_total α (1 / 3) with h | h
    · rw [abs_of_nonpos (by linarith)]
      have : (1 : ℝ) ≤ s := by linarith
      linarith
    · rw [abs_of_nonneg (by linarith)]
      by_contra hc; push Not at hc
      have : 2.8 * (α - 1 / 3) * (1 + s) < (1 - s) * (1 + s) := by
        apply mul_lt_mul_of_pos_right _ (by linarith); linarith
      nlinarith [pi_gt_d6, pi_lt_d6]
  unfold eArc
  exact le_min (le_min a hr) c

/-- Theorem `thm:alpha`, Y with two ends on one side, third end off `σ`:
areas `1/3 + δᵢ`, `|δᵢ| ≤ 0.0919`; region 1 pays `≥ √(2πα₁)` (Lemma C), regions 2, 3 pay `≥ e(αᵢ)`;
`2L ≥ P1 + P2 + P3`. Then `L ≥ Lstar - 1.4 (|δ₁|+|δ₂|+|δ₃|)` (even strictly `>`). -/
theorem alpha_Y_one_side (L P1 P2 P3 δ1 δ2 δ3 : ℝ) (h : 2 * L ≥ P1 + P2 + P3)
    (hδ1 : |δ1| ≤ 0.0919) (hδ2 : |δ2| ≤ 0.0919) (hδ3 : |δ3| ≤ 0.0919)
    (h1 : √(2 * π * (1 / 3 + δ1)) ≤ P1) (h2 : eArc (1 / 3 + δ2) ≤ P2)
    (h3 : eArc (1 / 3 + δ3) ≤ P3) :
    Lstar - 1.4 * (|δ1| + |δ2| + |δ3|) < L := by
  obtain ⟨a1, b1⟩ := area_range δ1 hδ1
  obtain ⟨a2, b2⟩ := area_range δ2 hδ2
  obtain ⟨a3, b3⟩ := area_range δ3 hδ3
  have l1 := sqrt2pi_lipschitz _ a1 b1
  have l2 := eArc_lipschitz _ a2 b2
  have l3 := eArc_lipschitz _ a3 b3
  have e1 : |1 / 3 + δ1 - 1 / 3| = |δ1| := by ring_nf
  have e2 : |1 / 3 + δ2 - 1 / 3| = |δ2| := by ring_nf
  have e3 : |1 / 3 + δ3 - 1 / 3| = |δ3| := by ring_nf
  rw [e1] at l1; rw [e2] at l2; rw [e3] at l3
  have := sqrt_2pi3_gt; have := Lstar_lt
  linarith

/-- Theorem `thm:alpha`, all three ends on one side: regions 1, 2 pay `≥ √(2πα)`, region 3 `≥ e(α)`. -/
theorem alpha_Y_all_one_side (L P1 P2 P3 δ1 δ2 δ3 : ℝ) (h : 2 * L ≥ P1 + P2 + P3)
    (hδ1 : |δ1| ≤ 0.0919) (hδ2 : |δ2| ≤ 0.0919) (hδ3 : |δ3| ≤ 0.0919)
    (h1 : √(2 * π * (1 / 3 + δ1)) ≤ P1) (h2 : √(2 * π * (1 / 3 + δ2)) ≤ P2)
    (h3 : eArc (1 / 3 + δ3) ≤ P3) :
    Lstar - 1.4 * (|δ1| + |δ2| + |δ3|) < L := by
  obtain ⟨a1, b1⟩ := area_range δ1 hδ1
  obtain ⟨a2, b2⟩ := area_range δ2 hδ2
  obtain ⟨a3, b3⟩ := area_range δ3 hδ3
  have l1 := sqrt2pi_lipschitz _ a1 b1
  have l2 := sqrt2pi_lipschitz _ a2 b2
  have l3 := eArc_lipschitz _ a3 b3
  have e1 : |1 / 3 + δ1 - 1 / 3| = |δ1| := by ring_nf
  have e2 : |1 / 3 + δ2 - 1 / 3| = |δ2| := by ring_nf
  have e3 : |1 / 3 + δ3 - 1 / 3| = |δ3| := by ring_nf
  rw [e1] at l1; rw [e2] at l2; rw [e3] at l3
  have := sqrt_2pi3_gt; have := Lstar_lt
  linarith

end Sq3Proof
