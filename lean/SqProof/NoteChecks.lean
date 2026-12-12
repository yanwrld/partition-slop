/-
  Checks for the research note "The least perimeter of four equal-area regions in a square"
  (Revision 3, December 2026, github.com/aishvar/square-partition).

  The note works in the square (0,2)^2 with c = 1/√2, θ = π/12, a = sin θ, k = √(1 + π/3 - √3).
  This file proves, with no axioms beyond Lean's standard three:
  * its value agrees exactly with ours: P0 = √2 + k (the note's L* = 2√2 + 2k is 2·P0);
  * the identities of its construction: cos θ = a + c, θ - c a = k²/4, k² - 4a² = π/3 - 1 > 0;
  * every numerical cutoff in its table, and the three one-variable inequalities its
    Sections 3 uses.
  The geometric and measure-theoretic steps of the note are not formalized here.
-/
import SqProof.Bounds

open Real

namespace SqProof

/-- The note's constant `k = √(1 + π/3 - √3)`. -/
noncomputable def kN : ℝ := √(1 + π / 3 - √3)

lemma kN_arg_pos : 0 < 1 + π / 3 - √3 := by
  have := pi_gt_three; have := sqrt3_lt; linarith

lemma kN_sq : kN ^ 2 = 1 + π / 3 - √3 := Real.sq_sqrt kN_arg_pos.le

/-- Our value and the note's value agree exactly: `P0 = √2 + √(1 + π/3 - √3)`. -/
theorem P0_eq_note : P0 = √2 + kN := by
  rw [P0_closed]
  congr 1
  set N := π * (√6 + √2) / 3 - 2 * √2 with hNdef
  have hN : N = √2 * (π * (√3 + 1) / 3 - 2) := by
    rw [hNdef, ← sqrt2_mul_sqrt3]; ring
  have hN0 : 0 < N := by
    rw [hN]; have := pi_gt_three; have := sqrt3_gt
    have : 0 < π * (√3 + 1) / 3 - 2 := by nlinarith
    positivity
  have hu2 : u ^ 2 = 1 / (4 * K) := by
    have := K_mul_u_sq; have := K_pos; field_simp; linarith
  have hsq : (N * u) ^ 2 = 1 + π / 3 - √3 := by
    have hK := K_pos
    rw [mul_pow, hu2, hN, mul_pow, sq_sqrt2]
    rw [K_eq] at hK ⊢
    rw [mul_one_div, div_eq_iff (mul_pos four_pos hK).ne']
    linear_combination (2 * (π / 3) ^ 2 + 4 * (π / 3) - 4) * sq_sqrt3
  unfold kN
  rw [← hsq, Real.sqrt_sq (mul_pos hN0 u_pos).le]

/-- The note's construction: `cos θ = a + c` with `a = sin θ`, `c = 1/√2`. -/
theorem note_cos_eq : cos θ0 = sin θ0 + √2 / 2 := by
  rw [cos_θ0, sin_θ0]; ring

/-- The note's area identity `|W₊| = θ - c a = k²/4`. -/
theorem note_area : θ0 - (√2 / 2) * sin θ0 = kN ^ 2 / 4 := by
  rw [kN_sq, sin_θ0, θ0]
  have h := sqrt2_mul_sqrt3
  have h6 : √2 * √6 = 2 * √3 := by rw [mul_comm]; exact sqrt6_mul_sqrt2
  linear_combination (-1 / 8 : ℝ) * h6 + (1 / 8 : ℝ) * sq_sqrt2

/-- The note's fit condition: `k² - 4a² = π/3 - 1 > 0`, so `R a < 1`. -/
theorem note_fit : kN ^ 2 - 4 * sin θ0 ^ 2 = π / 3 - 1 ∧ 0 < π / 3 - 1 := by
  refine ⟨?_, by have := pi_gt_three; linarith⟩
  rw [kN_sq, sin_sq_θ0]; ring

/-! Numerical cutoffs (the table on the note's page 7). `b = √π`. -/

lemma kN_lt : kN < 0.5613796 := by
  have h := P0_eq_note; have := P0_lt'; have := sqrt2_gt'; linarith

lemma sqrt002_gt : (0.1414 : ℝ) < √0.02 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
lemma sqrt098_gt : (0.98994 : ℝ) < √0.98 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
lemma sqrt051_gt : (0.71414 : ℝ) < √0.51 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
lemma sqrt051_lt : √0.51 < (0.71415 : ℝ) := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
lemma sqrt317_lt : √(3 / 17) < (0.4200841 : ℝ) := by rw [Real.sqrt_lt' (by norm_num)]; norm_num

/-- Target: `S* = 4√2 + 4k < 7.92`. -/
theorem note_target : 4 * √2 + 4 * kN < 7.92 := by
  have h := P0_eq_note; have := P0_lt'; nlinarith

/-- Small largest piece: `b (4.4 + √0.02) > 8.04`. -/
theorem note_small_piece : 8.04 < √π * (4.4 + √0.02) := by
  have := sqrtpi_gt; have := sqrt002_gt; nlinarith

/-- Separating region: `b (3.7 + √0.98) > 8.31`. -/
theorem note_separating : 8.31 < √π * (3.7 + √0.98) := by
  have := sqrtpi_gt; have := sqrt098_gt; nlinarith

/-- Opposite walls: `2 + b (2 + √0.98 + √0.51 / 2) > 7.93`. -/
theorem note_opposite : 7.93 < 2 + √π * (2 + √0.98 + √0.51 / 2) := by
  have := sqrtpi_gt; have := sqrt098_gt; have := sqrt051_gt; nlinarith

/-- Bound used in (6): `b/4 - k √(3/17) > 0.207`. -/
theorem note_six : 0.207 < √π / 4 - kN * √(3 / 17) := by
  have := sqrtpi_gt; have := kN_lt; have := sqrt317_lt
  have hk : 0 ≤ kN := Real.sqrt_nonneg _
  have hs : 0 ≤ √(3 / 17) := Real.sqrt_nonneg _
  nlinarith [mul_le_mul kN_lt.le sqrt317_lt.le hs (by norm_num : (0:ℝ) ≤ 0.5613796)]

/-! One-variable inequalities of the note's Sections 2–3. -/

lemma sqrt_ge_07 {m : ℝ} (hm : 0.49 ≤ m) : 0.7 ≤ √m := by
  rw [Real.le_sqrt (by norm_num) (by linarith)]; linarith

/-- Every bracket in (5) is at least `b`: `√m + √(1-m)/2 ≥ 1` on `[0.49, 1]`. -/
theorem note_bracket {m : ℝ} (hm : 0.49 ≤ m) (hm1 : m ≤ 1) : 1 ≤ √m + √(1 - m) / 2 := by
  have hx := sqrt_ge_07 hm
  have hx1 : √m ≤ 1 := by rw [Real.sqrt_le_one]; exact hm1
  have hxx : √m ^ 2 = m := Real.sq_sqrt (by linarith)
  have hy : 2 * (1 - √m) ≤ √(1 - m) := by
    rw [Real.le_sqrt (by linarith) (by linarith)]
    nlinarith
  linarith

/-- Opposite-walls step: `2 + 2b + b(√(2m) + √(1-m)/2) > 7.93` on `[0.49, 1]`. -/
theorem note_opposite_all {m : ℝ} (hm : 0.49 ≤ m) (hm1 : m ≤ 1) :
    7.93 < 2 + 2 * √π + √π * (√(2 * m) + √(1 - m) / 2) := by
  set x := √m with hxdef
  set y := √(1 - m) with hydef
  have hx : 0.7 ≤ x := sqrt_ge_07 hm
  have hx1 : x ≤ 1 := by rw [hxdef, Real.sqrt_le_one]; exact hm1
  have hxx : x ^ 2 = m := Real.sq_sqrt (by linarith)
  have hyy : y ^ 2 = 1 - m := Real.sq_sqrt (by linarith)
  have hy0 : 0 ≤ y := Real.sqrt_nonneg _
  have hymax : y ≤ 0.71415 := by
    have : y ≤ √0.51 := Real.sqrt_le_sqrt (by linarith)
    linarith [sqrt051_lt]
  have h2m : √(2 * m) = √2 * x := by rw [Real.sqrt_mul (by norm_num)]
  rw [h2m]
  -- y ≥ y² / 0.71415 = (1 - x²)/0.71415
  have hylow : (1 - x ^ 2) ≤ 0.71415 * y := by nlinarith
  have h2 := sqrt2_gt'
  have hp := sqrtpi_gt
  -- concave quadratic lower bound on [0.7, 1]
  have hq : 1.3457 * 1.4283 ≤ 1.4283 * (√2 * x) + (1 - x ^ 2) := by
    have h2x : 1.41421356 * x ≤ √2 * x := mul_le_mul_of_nonneg_right h2.le (by linarith)
    nlinarith [mul_nonneg (sub_nonneg.mpr hx) (sub_nonneg.mpr hx1)]
  have hf : 1.3457 ≤ √2 * x + y / 2 := by linarith
  nlinarith

/-- The ratio bound behind (6): `1 - √m ≤ √(3/17) √(1-m)` on `[0.49, 1]`. -/
theorem note_ratio {m : ℝ} (hm : 0.49 ≤ m) (hm1 : m ≤ 1) :
    1 - √m ≤ √(3 / 17) * √(1 - m) := by
  have hx := sqrt_ge_07 hm
  have hx1 : √m ≤ 1 := by rw [Real.sqrt_le_one]; exact hm1
  have hxx : √m ^ 2 = m := Real.sq_sqrt (by linarith)
  rw [← Real.sqrt_mul (by norm_num)]
  rw [Real.le_sqrt (by linarith) (by nlinarith)]
  nlinarith [mul_nonneg (sub_nonneg.mpr hx1) (sub_nonneg.mpr hx)]

end SqProof
