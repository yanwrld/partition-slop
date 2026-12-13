/-
  Constants of the shortest three-way equal-area split of the unit square (`papers/square3.pdf`).
  Section numbers follow that paper. Everything is proved from Mathlib; no axioms beyond Lean's standard ones.
-/
import Mathlib.Tactic
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Pow.Real

open Real

namespace Sq3Proof

/-- The junction height of the Y (Section 3): `y* = 2/3 - π/6 + √3/4`. -/
noncomputable def ystar : ℝ := 2 / 3 - π / 6 + √3 / 4

/-- The optimal length (Theorem 1.1): `L₃ = 2/3 + π/6 + √3/4`. -/
noncomputable def Lstar : ℝ := 2 / 3 + π / 6 + √3 / 4

/-- `h(θ) = (θ - sin θ cos θ) / sin² θ` (Lemma 4.2): a circular arc of half-angle `θ` on a chord `c`
cuts off area `c² h(θ) / 4`. -/
noncomputable def hfun (θ : ℝ) : ℝ := (θ - sin θ * cos θ) / sin θ ^ 2

/-- Length `c θ / sin θ` of the circular arc of half-angle `θ` on a chord of length `c`. -/
noncomputable def arcLen (c θ : ℝ) : ℝ := c * θ / sin θ

/-- Area cut off by that arc against its chord. -/
noncomputable def arcArea (c θ : ℝ) : ℝ := c ^ 2 * hfun θ / 4

lemma sq_sqrt3 : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)

lemma sqrt3_gt : (1.7320508 : ℝ) < √3 := by
  rw [Real.lt_sqrt (by norm_num)]; norm_num
lemma sqrt3_lt : √3 < (1.7320509 : ℝ) := by
  rw [Real.sqrt_lt' (by norm_num)]; norm_num

/-- Section 3: the Y's length is its stem `y*` plus two arcs of length `π/6`. -/
lemma Lstar_eq : Lstar = ystar + 2 * (π / 6) := by unfold Lstar ystar; ring

/-- Section 3: the area equation `y*/2 - √3/4 + π/12 + √3/8 = 1/3`, which defines `y*`. -/
lemma ystar_area : ystar / 2 - √3 / 4 + π / 12 + √3 / 8 = 1 / 3 := by unfold ystar; ring

theorem ystar_bounds : (0.57608 : ℝ) < ystar ∧ ystar < (0.5760808 : ℝ) := by
  unfold ystar
  have := pi_gt_d6; have := pi_lt_d6; have := sqrt3_gt; have := sqrt3_lt
  constructor <;> linarith

theorem Lstar_bounds : (1.623278 : ℝ) < Lstar ∧ Lstar < (1.6232783 : ℝ) := by
  unfold Lstar
  have := pi_gt_d6; have := pi_lt_d6; have := sqrt3_gt; have := sqrt3_lt
  constructor <;> linarith

lemma Lstar_lt : Lstar < 1.6232783 := Lstar_bounds.2
lemma Lstar_gt : 1.623278 < Lstar := Lstar_bounds.1

end Sq3Proof
