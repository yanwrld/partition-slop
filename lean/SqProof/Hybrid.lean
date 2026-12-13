/-
  Arithmetic for the hybrid route of the long version of the paper (Section 10, "A shorter route: calibration in the main case";
  not in the condensed paper, see git commit 6ca82d6~1).
  There the calibration of the research note gives, for the main layout with areas 1/4 + δ₁ and
  1/4 + δ₂ for the two opposite corner regions, L ≥ √2 + k (√(1/4+δ₁) + √(1/4+δ₂)).
  This file checks:
  * at δ = 0 the bound is exactly P0;
  * each corner region loses at most 0.674 |δ| when δ ≥ -0.13835, which is below the
    0.79 |δ| allowed by the unequal-area theorem.
-/
import SqProof.NoteChecks

open Real

namespace SqProof

/-- At equal areas the calibration bound is exactly `P0`. -/
theorem hybrid_equal : √2 + kN * (√(1 / 4) + √(1 / 4)) = P0 := by
  have h : √(1 / 4 : ℝ) = 1 / 2 := by
    rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [h, P0_eq_note]; ring

lemma kN_pos : 0 < kN := Real.sqrt_pos.mpr kN_arg_pos

/-- The loss of one corner region: `k (1/2 - √(1/4+δ)) ≤ 0.674 |δ|` for `δ ≥ -0.13835`. -/
theorem hybrid_loss {δ : ℝ} (h : -0.13835 ≤ δ) :
    kN * (1 / 2 - √(1 / 4 + δ)) ≤ 0.674 * |δ| := by
  have hk := kN_lt
  have hk0 := kN_pos
  set s := √(1 / 4 + δ) with hs_def
  have hs2 : s ^ 2 = 1 / 4 + δ := Real.sq_sqrt (by linarith)
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have hs1 : (0.334 : ℝ) < s := by
    rw [hs_def, Real.lt_sqrt (by norm_num)]; linarith
  rcases le_or_gt 0 δ with hd | hd
  · have : (1 / 2 : ℝ) ≤ s := by nlinarith
    have : kN * (1 / 2 - s) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hk0.le (by linarith)
    have : 0 ≤ 0.674 * |δ| := by positivity
    linarith
  · rw [abs_of_neg hd]
    have hle : s ≤ 1 / 2 := by nlinarith
    have hprod : (1 / 2 - s) * (1 / 2 + s) = -δ := by nlinarith
    have h1 : kN * (1 / 2 - s) ≤ 0.5613796 * (1 / 2 - s) :=
      mul_le_mul_of_nonneg_right hk.le (by linarith)
    have h2 : (1 / 2 - s) * 0.834 ≤ -δ := by
      rw [← hprod]; exact mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    nlinarith

end SqProof
