/-
  Numerical facts used in the proof, proved from Mathlib's bounds on π and exact square roots.
-/
import SqProof.Constants

open Real

namespace SqProof

lemma sqrt2_gt : (1.414213 : ℝ) < √2 := by
  rw [Real.lt_sqrt (by norm_num)]; norm_num
lemma sqrt2_lt : √2 < (1.414214 : ℝ) := by
  rw [Real.sqrt_lt' (by norm_num)]; norm_num
lemma sqrt3_gt : (1.732050 : ℝ) < √3 := by
  rw [Real.lt_sqrt (by norm_num)]; norm_num
lemma sqrt3_lt : √3 < (1.732051 : ℝ) := by
  rw [Real.sqrt_lt' (by norm_num)]; norm_num
lemma sqrt6_gt : (2.449489 : ℝ) < √6 := by
  rw [Real.lt_sqrt (by norm_num)]; norm_num
lemma sqrt6_lt : √6 < (2.449490 : ℝ) := by
  rw [Real.sqrt_lt' (by norm_num)]; norm_num

lemma K_gt : (1.1761428 : ℝ) < K := by
  rw [K_eq]
  have hp := pi_gt_d6
  have h3 := sqrt3_gt
  have : (0:ℝ) < π / 3 - 1 := by linarith
  nlinarith

lemma K_lt : K < (1.1761441 : ℝ) := by
  rw [K_eq]
  have hp := pi_lt_d6
  have hp' := pi_gt_d6
  have h3 := sqrt3_lt
  have h3' := sqrt3_gt
  have : (0:ℝ) < π / 3 - 1 := by linarith
  nlinarith

lemma sqrtK_gt : (1.084501 : ℝ) < √K := by
  rw [Real.lt_sqrt (by norm_num)]; nlinarith [K_gt]
lemma sqrtK_lt : √K < (1.084502 : ℝ) := by
  rw [Real.sqrt_lt' (by norm_num)]; nlinarith [K_lt]

lemma u_gt : (0.4610411 : ℝ) < u := by
  unfold u
  rw [lt_div_iff₀ (by have := sqrtK_gt; positivity)]
  nlinarith [sqrtK_lt]
lemma u_lt : u < (0.4610416 : ℝ) := by
  unfold u
  rw [div_lt_iff₀ (by have := sqrtK_gt; positivity)]
  nlinarith [sqrtK_gt]

/-- `N = π(√6+√2)/3 - 2√2`, the coefficient of `u` in the closed form. -/
lemma N_bounds : (1.21763 : ℝ) < π * (√6 + √2) / 3 - 2 * √2 ∧
    π * (√6 + √2) / 3 - 2 * √2 < (1.217636 : ℝ) := by
  have hp := pi_gt_d6; have hp' := pi_lt_d6
  have := sqrt2_gt; have := sqrt2_lt; have := sqrt6_gt; have := sqrt6_lt
  constructor <;> nlinarith

/-- `1.97559 < P0 < 1.97560`. -/
theorem P0_bounds : (1.97559 : ℝ) < P0 ∧ P0 < (1.97560 : ℝ) := by
  rw [P0_closed]
  obtain ⟨hN1, hN2⟩ := N_bounds
  have := u_gt; have := u_lt; have := sqrt2_gt; have := sqrt2_lt
  constructor <;> nlinarith

lemma P0_lt : P0 < 1.97560 := P0_bounds.2

lemma sqrtpi_gt : (1.772453 : ℝ) < √π := by
  rw [Real.lt_sqrt (by norm_num)]; nlinarith [pi_gt_d6]
lemma sqrtpi_lt : √π < (1.772454 : ℝ) := by
  rw [Real.sqrt_lt' (by norm_num)]; nlinarith [pi_lt_d6]

lemma sqrt_pi_half_gt : (1.253314 : ℝ) < √(π / 2) := by
  rw [Real.lt_sqrt (by norm_num)]; nlinarith [pi_gt_d6]

/-! ### Section 5: every layout other than the main case is longer than `P0`. -/

/-- One island, or two coincident boundary points: `5√π/4 > P0`. -/
theorem island_one : P0 < 5 * √π / 4 := by nlinarith [P0_lt, sqrtpi_gt]
/-- Two islands: `2√(π/2) > P0`. -/
theorem island_two : P0 < 2 * √(π / 2) := by nlinarith [P0_lt, sqrt_pi_half_gt]
/-- Three islands: `2√(3π/4) > P0`. -/
theorem island_three : P0 < 2 * √(3 * π / 4) := by
  have : (1.53 : ℝ) < √(3 * π / 4) := by
    rw [Real.lt_sqrt (by norm_num)]; nlinarith [pi_gt_d6]
  nlinarith [P0_lt]
/-- Three cross-walls forming a star: `3√π/2 > P0`. -/
theorem crosswalls_star : P0 < 3 * √π / 2 := by nlinarith [P0_lt, sqrtpi_gt]
/-- Three cross-walls forming a path: `√π/2 + 1 + √π/2 > P0`. -/
theorem crosswalls_path : P0 < √π / 2 + 1 + √π / 2 := by nlinarith [P0_lt, sqrtpi_gt]
/-- A Y and a cross-wall: `√π/2 + (√π + 1)/2 > P0`. -/
theorem y_and_crosswall : P0 < √π / 2 + (√π + 1) / 2 := by nlinarith [P0_lt, sqrtpi_gt]
/-- H or X with a cornerless corner region, or both side regions cornerless:
  `√(π/2) + √π/2 > P0`. -/
theorem h_pattern_a : P0 < √(π / 2) + √π / 2 := by
  nlinarith [P0_lt, sqrtpi_gt, sqrt_pi_half_gt]
/-- H patterns `(1,2,1,0)`, `(2,1,1,0)` and their mirror images:
  `(√π/2 + √π/2 + 1 + √(π/2))/2 > P0`. -/
theorem h_pattern_b : P0 < (√π / 2 + √π / 2 + 1 + √(π / 2)) / 2 := by
  nlinarith [P0_lt, sqrtpi_gt, sqrt_pi_half_gt]

/-! ### Section 8: the stray-area budget and the merging inequality. -/

/-- The slope `c = 8 h(1/8) = 8√π(√2/2 - 1/2)`. -/
noncomputable def cS : ℝ := 8 * √π * (√2 / 2 - 1 / 2)

lemma cS_pos : 0 < cS := by
  unfold cS; have := sqrt2_gt; have := sqrtpi_gt
  apply mul_pos (by positivity); linarith

/-! Sharper bounds, needed for the stray-area budget. -/

lemma sqrt2_gt' : (1.41421356 : ℝ) < √2 := by
  rw [Real.lt_sqrt (by norm_num)]; norm_num
lemma sqrt2_lt' : √2 < (1.41421357 : ℝ) := by
  rw [Real.sqrt_lt' (by norm_num)]; norm_num
lemma sqrt3_gt' : (1.7320508 : ℝ) < √3 := by
  rw [Real.lt_sqrt (by norm_num)]; norm_num
lemma sqrt6_lt' : √6 < (2.44948975 : ℝ) := by
  rw [Real.sqrt_lt' (by norm_num)]; norm_num

lemma K_gt' : (1.17614365 : ℝ) < K := by
  rw [K_eq]
  have hp := pi_gt_d20
  have h3 := sqrt3_gt'
  have : (0:ℝ) < π / 3 - 1 := by linarith
  nlinarith

lemma u_lt' : u < (0.46104130 : ℝ) := by
  have hK : (1.08450156 : ℝ) < √K := by
    rw [Real.lt_sqrt (by norm_num)]; nlinarith [K_gt']
  unfold u
  rw [div_lt_iff₀ (by positivity)]
  nlinarith

/-- `P0 < 1.9755931`. -/
theorem P0_lt' : P0 < (1.9755931 : ℝ) := by
  rw [P0_closed]
  have hp := pi_lt_d20
  have h2 := sqrt2_gt'; have h2' := sqrt2_lt'; have h6 := sqrt6_lt'
  have hs : 0 ≤ √6 + √2 := by positivity
  have hprod : π * (√6 + √2) ≤ 3.14159266 * (2.44948975 + 1.41421357) :=
    mul_le_mul (by linarith) (by linarith) hs (by norm_num)
  have hN : π * (√6 + √2) / 3 - 2 * √2 < 1.2176336 := by linarith
  have hN0 : 0 < π * (√6 + √2) / 3 - 2 * √2 := by
    have := pi_gt_three; have := sqrt6_gt
    nlinarith
  have hu := u_lt'; have hu0 := u_pos
  have : (π * (√6 + √2) / 3 - 2 * √2) * u < 1.2176336 * 0.46104130 :=
    mul_lt_mul'' hN hu hN0.le hu0.le
  linarith

/-- If `L ≤ P0` then the stray area is below `0.13835`: `(2P0 - 2√π)/c < 0.13835`
  (the true value is `0.138345…`). -/
theorem stray_budget : (2 * P0 - 2 * √π) / cS < 0.13835 := by
  rw [div_lt_iff₀ cS_pos]
  unfold cS
  have := sqrt2_gt; have := sqrtpi_gt; have := sqrtpi_lt
  nlinarith [P0_lt']

/-- Merging wins: for `0 < b ≤ 0.13835`, `1.58 b < √(π b)/3`. -/
theorem merge_gain (b : ℝ) (hb : 0 < b) (hb' : b ≤ 0.13835) : 1.58 * b < √(π * b) / 3 := by
  have h : (4.74 * b) < √(π * b) := by
    rw [Real.lt_sqrt (by positivity)]
    have : (4.74 * b) ^ 2 = 22.4676 * b * b := by ring
    rw [this]
    have : 22.4676 * b < π := by nlinarith [pi_gt_d6]
    nlinarith
  linarith

end SqProof
