/-
  Constants of the shortest four-way split of the unit square.
  Everything here is proved from Mathlib; no axioms beyond Lean's standard ones.
-/
import SqProof.Imports

open Real

namespace SqProof

/-- The turning angle of each arc, `π/12`. -/
noncomputable def θ0 : ℝ := π / 12
/-- `K = 1 + (θ0 - sin θ0 cos θ0) / sin² θ0`; the top-left region has area `K u²`. -/
noncomputable def K : ℝ := 1 + (θ0 - sin θ0 * cos θ0) / sin θ0 ^ 2
/-- Distance from each junction to the two sides it reaches. -/
noncomputable def u : ℝ := 1 / (2 * √K)
/-- Radius of the four arcs. -/
noncomputable def R : ℝ := u / sin θ0
/-- Half the projection of the middle wall. -/
noncomputable def a : ℝ := 1 / 2 - u
/-- Total wall length of the candidate layout. -/
noncomputable def P0 : ℝ := π * R / 3 + 2 * √2 * a

lemma sqrt2_mul_sqrt3 : √2 * √3 = √6 := by
  rw [← Real.sqrt_mul (by norm_num)]; norm_num

lemma sqrt6_mul_sqrt2 : √6 * √2 = 2 * √3 := by
  rw [← Real.sqrt_mul (by norm_num)]
  rw [show (6:ℝ) * 2 = 2 ^ 2 * 3 by norm_num, Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]

lemma θ0_eq : θ0 = π / 4 - π / 6 := by unfold θ0; ring

lemma sin_θ0 : sin θ0 = (√6 - √2) / 4 := by
  rw [θ0_eq, sin_sub, sin_pi_div_four, cos_pi_div_four, sin_pi_div_six, cos_pi_div_six]
  have := sqrt2_mul_sqrt3
  linear_combination (1/4 : ℝ) * this

lemma cos_θ0 : cos θ0 = (√6 + √2) / 4 := by
  rw [θ0_eq, cos_sub, sin_pi_div_four, cos_pi_div_four, sin_pi_div_six, cos_pi_div_six]
  have := sqrt2_mul_sqrt3
  linear_combination (1/4 : ℝ) * this

lemma sq_sqrt2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
lemma sq_sqrt3 : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
lemma sq_sqrt6 : √6 ^ 2 = 6 := Real.sq_sqrt (by norm_num)

lemma sin_mul_cos_θ0 : sin θ0 * cos θ0 = 1 / 4 := by
  rw [sin_θ0, cos_θ0]; nlinarith [sq_sqrt2, sq_sqrt6]

lemma sin_sq_θ0 : sin θ0 ^ 2 = (2 - √3) / 4 := by
  rw [sin_θ0]; nlinarith [sq_sqrt2, sq_sqrt6, sqrt6_mul_sqrt2]

lemma sqrt3_lt_two : √3 < 2 := by
  rw [show (2:ℝ) = √4 by rw [show (4:ℝ) = 2^2 by norm_num, Real.sqrt_sq (by norm_num)]]
  exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)

lemma sin_θ0_pos : 0 < sin θ0 := by
  apply sin_pos_of_pos_of_lt_pi
  · unfold θ0; positivity
  · unfold θ0; linarith [pi_pos]

/-- `K` in terms of `π` and `√3`: `K = 1 + (2 + √3)(π/3 - 1)`. -/
lemma K_eq : K = 1 + (2 + √3) * (π / 3 - 1) := by
  unfold K
  rw [sin_mul_cos_θ0, sin_sq_θ0]
  have h3 : (2 - √3) ≠ 0 := by linarith [sqrt3_lt_two]
  have hprod : (2 - √3) * (2 + √3) = 1 := by nlinarith [sq_sqrt3]
  unfold θ0
  field_simp
  linear_combination (12 * π - 36) * sq_sqrt3

lemma K_gt_one : 1 < K := by
  rw [K_eq]
  have : 0 < π / 3 - 1 := by linarith [pi_gt_three]
  have : 0 < 2 + √3 := by positivity
  nlinarith

lemma K_pos : 0 < K := lt_trans one_pos K_gt_one

/-- The equal-area equation `K u² = 1/4`. -/
lemma K_mul_u_sq : K * u ^ 2 = 1 / 4 := by
  unfold u
  have hs : 0 < √K := Real.sqrt_pos.mpr K_pos
  rw [div_pow, mul_pow, Real.sq_sqrt K_pos.le]
  have hK := K_pos.ne'
  field_simp
  ring

lemma u_pos : 0 < u := by unfold u; have := Real.sqrt_pos.mpr K_pos; positivity

/-- The identity used for the area of the corner region (Section 3.1). -/
lemma area_identity (θ : ℝ) (h : sin θ ≠ 0) :
    (θ - sin θ * cos θ) / sin θ ^ 2 = (1 - cos θ) / sin θ + (θ - sin θ) / sin θ ^ 2 := by
  field_simp; ring

/-- `1 / sin θ0 = √6 + √2`. -/
lemma inv_sin_θ0 : 1 / sin θ0 = √6 + √2 := by
  rw [sin_θ0]
  have h : √6 - √2 ≠ 0 := by
    have : √2 < √6 := Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    linarith
  field_simp
  nlinarith [sq_sqrt2, sq_sqrt6]

/-- Closed form: `P0 = √2 + (π (√6 + √2)/3 - 2√2) u` with `u = 1/(2√K)`. -/
lemma P0_closed : P0 = √2 + (π * (√6 + √2) / 3 - 2 * √2) * u := by
  unfold P0 R a
  rw [div_eq_mul_one_div u, inv_sin_θ0]
  have : √2 * √2 = 2 := by nlinarith [sq_sqrt2]
  ring

end SqProof
