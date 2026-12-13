/-
  Arithmetic of the elementary Lemma H' and of the K = 1 easy cases
  (`code/n3/tricks/CONNECTEDNESS_NOTES.md`, sections 1 and 3).  Geometric facts are hypotheses.
-/
import Sq3Proof.Stray
import Sq3Proof.EasyCases

open Real

namespace Sq3Proof

/-! ### Lemma H': two directions of full lines -/

/-- Full vertical/horizontal lines: `σv + σh - σv σh ≤ b ≤ 1/2 ⇒ σv + σh ≤ 2 - √2`. -/
theorem full_lines_bound (σv σh b : ℝ) (hv0 : 0 ≤ σv) (hv1 : σv ≤ 1) (hh0 : 0 ≤ σh)
    (hh1 : σh ≤ 1) (hb : σv + σh - σv * σh ≤ b) (hb2 : b ≤ 1 / 2) :
    σv + σh ≤ 2 - √2 := by
  have t2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have t0 : 0 ≤ √2 := Real.sqrt_nonneg _
  by_contra hc
  push Not at hc
  have h1 : 2 - (σv + σh) < √2 := by linarith
  have h2 : 0 ≤ 2 - (σv + σh) := by linarith
  have h3 : (2 - (σv + σh)) ^ 2 < 2 := by nlinarith
  nlinarith [sq_nonneg (σv - σh)]

/-- Length dominates the two projections divided by `√2`; with `Vx ≥ 1 - σv`, `Vy ≥ 1 - σh`
and `σv + σh ≤ 2 - √2` this gives `P ≥ 1`. -/
theorem two_direction_bound (P Vx Vy σv σh : ℝ) (hP : (Vx + Vy) / √2 ≤ P)
    (hVx : 1 - σv ≤ Vx) (hVy : 1 - σh ≤ Vy) (hσ : σv + σh ≤ 2 - √2) : 1 ≤ P := by
  have t2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have tp : 0 < √2 := Real.sqrt_pos.2 (by norm_num)
  rw [div_le_iff₀ tp] at hP
  nlinarith

/-- Cell touching two opposite sides: `P ≥ 1 ≥ min(√(πb),1)`. -/
theorem lemmaH_opposite (P Vx Vy σv σh b : ℝ) (hv0 : 0 ≤ σv) (hv1 : σv ≤ 1) (hh0 : 0 ≤ σh)
    (hh1 : σh ≤ 1) (hb2 : b ≤ 1 / 2)
    (hVx : 1 - σv ≤ Vx) (hPx : Vx ≤ P)
    (hVy : 0 < σv → 1 - σh ≤ Vy) (hPy : 0 < σv → Vy ≤ P)
    (hdiag : 0 < σv → 0 < σh → (Vx + Vy) / √2 ≤ P)
    (harea : 0 < σv → 0 < σh → σv + σh - σv * σh ≤ b) :
    1 ≤ P ∧ min (√(π * b)) 1 ≤ P := by
  have h1 : 1 ≤ P := by
    rcases hv0.eq_or_lt with h | h
    · rw [← h] at hVx; linarith
    · rcases hh0.eq_or_lt with h' | h'
      · have := hVy h; have := hPy h; rw [← h'] at *; linarith
      · exact two_direction_bound P Vx Vy σv σh (hdiag h h') hVx (hVy h)
          (full_lines_bound σv σh b hv0 hv1 hh0 hh1 (harea h h') hb2)
  exact ⟨h1, le_trans (min_le_right _ _) h1⟩

/-- Cell in two adjacent closed sides: reflection bounds (Lemma C). -/
theorem lemmaH_adjacent (P b : ℝ)
    (h : √(π * b) ≤ P ∨ √(2 * π * b) ≤ P ∨ 2 * √(π * b) ≤ P) (hb : 0 ≤ b) :
    min (√(π * b)) 1 ≤ P := by
  have h0 : 0 ≤ √(π * b) := Real.sqrt_nonneg _
  have hle : √(π * b) ≤ √(2 * π * b) := Real.sqrt_le_sqrt (by nlinarith [pi_pos])
  rcases h with h | h | h
  · exact le_trans (min_le_left _ _) h
  · exact le_trans (min_le_left _ _) (le_trans hle h)
  · exact le_trans (min_le_left _ _) (by linarith)

/-! ### K = 1 easy cases -/

/-- Sharper Lipschitz bound for the one-arc bound: `e(α) ≥ 1 - 2|α - 1/3|`. -/
theorem eArc_lipschitz2 (α : ℝ) (h1 : 0.2413 ≤ α) (h2 : α ≤ 0.4253) :
    1 - 2 * |α - 1 / 3| ≤ eArc α := by
  have l := eArc_lipschitz α h1 h2
  have a : 1 - 2 * |α - 1 / 3| ≤ √(π * α) := by
    set s := √(π * α) with hs
    have e1 : s ^ 2 = π * α := Real.sq_sqrt (by nlinarith [pi_pos])
    have p1 : (0.87 : ℝ) < s := by
      rw [hs, Real.lt_sqrt (by norm_num)]; nlinarith [pi_gt_d6]
    rcases le_total α (1 / 3) with h | h
    · rw [abs_of_nonpos (by linarith)]
      by_contra hc; push Not at hc
      have : 2 * (1 / 3 - α) * (1 + s) < (1 - s) * (1 + s) := by
        apply mul_lt_mul_of_pos_right _ (by linarith); linarith
      nlinarith [pi_gt_d6, pi_lt_d6]
    · rw [abs_of_nonneg (by linarith)]
      have : (1 : ℝ) ≤ s := by
        rw [hs, Real.le_sqrt (by nlinarith [pi_pos])]; nlinarith [pi_gt_d6]; nlinarith [pi_pos]
      linarith
  have hr : 1 - 2 * |α - 1 / 3| ≤ 1 := by linarith [abs_nonneg (α - 1 / 3)]
  have c : 1 - 2 * |α - 1 / 3| ≤ √(π * (1 - α)) := by
    have : (1 : ℝ) ≤ √(π * (1 - α)) := by
      rw [Real.le_sqrt (by nlinarith [pi_pos])]; nlinarith [pi_gt_d6]; nlinarith [pi_pos]
    linarith
  unfold eArc
  exact le_min (le_min a hr) c

/-- Y with two ends on one side, `K = 1`: `L > Lstar - (|δ1|+|δ2|+|δ3|)` for `|δi| ≤ 0.0919`.
Chain: `2L ≥ √(2πα₁) + e(α₂) + e(α₃) ≥ 1.4472 + 2 - 2.8|δ1| - 2|δ2| - 2|δ3| > 2Lstar - 2Σ|δ|`
(slack `0.2006 - 0.8|δ1| ≥ 0.127`). -/
theorem alpha_Y_one_side_K1 (L P1 P2 P3 δ1 δ2 δ3 : ℝ) (h : 2 * L ≥ P1 + P2 + P3)
    (hδ1 : |δ1| ≤ 0.0919) (hδ2 : |δ2| ≤ 0.0919) (hδ3 : |δ3| ≤ 0.0919)
    (h1 : √(2 * π * (1 / 3 + δ1)) ≤ P1) (h2 : eArc (1 / 3 + δ2) ≤ P2)
    (h3 : eArc (1 / 3 + δ3) ≤ P3) :
    Lstar - (|δ1| + |δ2| + |δ3|) < L := by
  obtain ⟨a1, b1⟩ := area_range δ1 hδ1
  obtain ⟨a2, b2⟩ := area_range δ2 hδ2
  obtain ⟨a3, b3⟩ := area_range δ3 hδ3
  have l1 := sqrt2pi_lipschitz _ a1 b1
  have l2 := eArc_lipschitz2 _ a2 b2
  have l3 := eArc_lipschitz2 _ a3 b3
  have e1 : |1 / 3 + δ1 - 1 / 3| = |δ1| := by ring_nf
  have e2 : |1 / 3 + δ2 - 1 / 3| = |δ2| := by ring_nf
  have e3 : |1 / 3 + δ3 - 1 / 3| = |δ3| := by ring_nf
  rw [e1] at l1; rw [e2] at l2; rw [e3] at l3
  have := sqrt_2pi3_gt; have := Lstar_lt
  linarith

/-- Same for all three ends on one side (`√(2πα)` twice), `K = 1`. -/
theorem alpha_Y_all_one_side_K1 (L P1 P2 P3 δ1 δ2 δ3 : ℝ) (h : 2 * L ≥ P1 + P2 + P3)
    (hδ1 : |δ1| ≤ 0.0919) (hδ2 : |δ2| ≤ 0.0919) (hδ3 : |δ3| ≤ 0.0919)
    (h1 : √(2 * π * (1 / 3 + δ1)) ≤ P1) (h2 : √(2 * π * (1 / 3 + δ2)) ≤ P2)
    (h3 : eArc (1 / 3 + δ3) ≤ P3) :
    Lstar - (|δ1| + |δ2| + |δ3|) < L := by
  obtain ⟨a1, b1⟩ := area_range δ1 hδ1
  obtain ⟨a2, b2⟩ := area_range δ2 hδ2
  obtain ⟨a3, b3⟩ := area_range δ3 hδ3
  have l1 := sqrt2pi_lipschitz _ a1 b1
  have l2 := sqrt2pi_lipschitz _ a2 b2
  have l3 := eArc_lipschitz2 _ a3 b3
  have e1 : |1 / 3 + δ1 - 1 / 3| = |δ1| := by ring_nf
  have e2 : |1 / 3 + δ2 - 1 / 3| = |δ2| := by ring_nf
  have e3 : |1 / 3 + δ3 - 1 / 3| = |δ3| := by ring_nf
  rw [e1] at l1; rw [e2] at l2; rw [e3] at l3
  have := sqrt_2pi3_gt; have := Lstar_lt
  linarith

/-! ### Step 3 at K = 1 -/

/-- `0 < b ≤ 0.0919 ⇒ ½√(πb) > 2b`. -/
theorem step3_K1 (b : ℝ) (hb : 0 < b) (hb' : b ≤ 0.0919) : 2 * b < √(π * b) / 2 := by
  have : 4 * b < √(π * b) := by
    rw [Real.lt_sqrt (by positivity)]; nlinarith [pi_gt_d6]
  linarith

/-- Break-even: `0 < b < π/16 ⇒ ½√(πb) > 2b`; and `0.0919 < π/16`. -/
theorem step3_K1_pi16 (b : ℝ) (hb : 0 < b) (hb' : b < π / 16) : 2 * b < √(π * b) / 2 := by
  have : 4 * b < √(π * b) := by
    rw [Real.lt_sqrt (by positivity)]; nlinarith
  linarith

theorem pi16_gt : (0.0919 : ℝ) < π / 16 := by linarith [pi_gt_d6]

end Sq3Proof
