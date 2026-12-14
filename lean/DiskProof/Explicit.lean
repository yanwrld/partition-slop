/-
  The explicit inequalities of the disk paper, proved in Lean from the parametrization of the
  capillary profile (`CapSpec`) and the certified constants (`Const`, `Sites`):
  (S1)-(S6), (M), (L1)-(L8) with `μ = 2.2`, `ν = -1.4`, `t₀ = 0.065`, `λ = 0.45`,
  `[w₁, w₂] = [0.64, 0.93]`.
-/
import DiskProof.Sites
import DiskProof.Const

open Real

namespace DiskProof

/-- `Φ = Φ_{0.45}`: the capillary profile with `β = arccos(-0.45)`. -/
def CapP (Φ : ℝ → ℝ) : Prop := CapSpec betaP (9 / 20) Φ
/-- `I = Φ_0`, the relative isoperimetric profile: `β = π/2`. -/
def CapI (I : ℝ → ℝ) : Prop := CapSpec (π / 2) 0 I

theorem CapP.cast {Φ : ℝ → ℝ} (h : CapP Φ) : CapSpec betaP ((9 / 20 : ℚ) : ℝ) Φ := by
  have e : (((9 / 20 : ℚ)) : ℝ) = 9 / 20 := by norm_num
  rw [e]; exact h

theorem CapI.cast {I : ℝ → ℝ} (h : CapI I) : CapSpec (π / 2) ((0 : ℚ) : ℝ) I := by
  have e : (((0 : ℚ)) : ℝ) = 0 := by norm_num
  rw [e]; exact h

/-- The constant `B = 2 L* + 2πλ - 4 Φ(q)`. -/
noncomputable def Bconst (Φ : ℝ → ℝ) (Lstar : ℝ) : ℝ := 2 * Lstar + 2 * π * (9 / 20) - 4 * Φ (π / 4)

/-- Numerical window for `L*` (from `const_exists`). -/
def LstarOK (Lstar : ℝ) : Prop := (Llo : ℝ) ≤ Lstar ∧ Lstar ≤ Lhi

theorem pi_bounds : (3.14159265358979323846 : ℝ) < π ∧ π < 3.14159265358979323847 :=
  ⟨pi_gt_d20, pi_lt_d20⟩

theorem Llo_val : (Llo : ℝ) = 3945702967267185713 / 10 ^ 18 := by norm_num [Llo]
theorem Lhi_val : (Lhi : ℝ) = 789140593453437143 / 200000000000000000 := by norm_num [Lhi]

/-! ### Stray area: (S1)-(S6) -/

theorem S1 {Φ : ℝ → ℝ} (hΦ : CapP Φ) : Φ (π / 4) < (11 / 5 - (-7 / 5)) * (π / 4) := by
  have h := (PhiP_q hΦ.cast).2
  have := pi_bounds
  push_cast at h
  norm_num at h this ⊢
  linarith [this.1]

theorem S2 {Φ : ℝ → ℝ} (hΦ : CapP Φ) :
    Φ (π / 4) < Φ π + (11 / 5 + (-7 / 5)) * (π - π / 4) := by
  have h := (PhiP_q hΦ.cast).2
  have := pi_bounds
  rw [hΦ.pi]
  push_cast at h
  norm_num at h this ⊢
  linarith [this.1]


theorem S3 {Φ : ℝ → ℝ} (hΦ : CapP Φ) {Lstar : ℝ} (hL : LstarOK Lstar) :
    Bconst Φ Lstar < (11 / 5 - (-7 / 5)) * (π / 4 - 13 / 200) + 2 * Φ (13 / 200 / 2) - Φ (π / 4) := by
  have h1 := PhiP_q hΦ.cast
  have h2 := PhiP_th hΦ.cast
  have e : (13 / 200 / 2 : ℝ) = ((13 / 400 : ℚ) : ℝ) := by norm_num
  rw [e]
  have := pi_bounds
  have hh := hL.2; rw [Lhi_val] at hh
  unfold Bconst
  push_cast at h1 h2
  norm_num at h1 h2 this hh ⊢
  linarith [h1.1, h1.2, h2.1, this.1, this.2]

theorem S4 {Φ : ℝ → ℝ} (hΦ : CapP Φ) {Lstar : ℝ} (hL : LstarOK Lstar) :
    Bconst Φ Lstar < (11 / 5 - (-7 / 5)) * (π / 4 - 2 * (13 / 200)) + 2 * Φ (13 / 200) - Φ (π / 4) := by
  have h1 := PhiP_q hΦ.cast
  have h2 := PhiP_t0 hΦ.cast
  have e : ((13 / 200 : ℚ) : ℝ) = 13 / 200 := by norm_num
  rw [e] at h2
  have := pi_bounds
  have hh := hL.2; rw [Lhi_val] at hh
  unfold Bconst
  push_cast at h1 h2
  norm_num at h1 h2 this hh ⊢
  linarith [h1.1, h1.2, h2.1, this.1, this.2]

theorem S5 {Φ : ℝ → ℝ} (hΦ : CapP Φ) {Lstar : ℝ} (hL : LstarOK Lstar) :
    Bconst Φ Lstar < Φ (π / 4 - 13 / 200) + Φ (13 / 200) - Φ (π / 4) := by
  have h1 := PhiP_q hΦ.cast
  have h2 := PhiP_t0 hΦ.cast
  have h3 := PhiP_qt hΦ.cast
  have e : ((13 / 200 : ℚ) : ℝ) = 13 / 200 := by norm_num
  rw [e] at h2 h3
  have := pi_bounds
  have hh := hL.2; rw [Lhi_val] at hh
  unfold Bconst
  push_cast at h1 h2 h3
  norm_num at h1 h2 h3 this hh ⊢
  linarith [h1.1, h1.2, h2.1, h3.1, this.1, this.2]

theorem S6 {Φ : ℝ → ℝ} (hΦ : CapP Φ) {Lstar : ℝ} (hL : LstarOK Lstar) :
    Bconst Φ Lstar < (11 / 5 + (-7 / 5)) * (π - π / 4) + Φ (π - 13 / 200) + Φ (13 / 200) - Φ (π / 4) := by
  have h1 := PhiP_q hΦ.cast
  have h2 := PhiP_t0 hΦ.cast
  have h3 := PhiP_large hΦ.cast
  have e : ((13 / 200 : ℚ) : ℝ) = 13 / 200 := by norm_num
  rw [e] at h2 h3
  have := pi_bounds
  have hh := hL.2; rw [Lhi_val] at hh
  unfold Bconst
  push_cast at h1 h2 h3
  norm_num at h1 h2 h3 this hh ⊢
  linarith [h1.1, h1.2, h2.1, h3, this.1, this.2]

/-- `B ≥ 0` (indeed `B > 0.59`). -/
theorem B_pos {Φ : ℝ → ℝ} (hΦ : CapP Φ) {Lstar : ℝ} (hL : LstarOK Lstar) : 0 ≤ Bconst Φ Lstar := by
  have h1 := PhiP_q hΦ.cast
  have := pi_bounds
  have hh := hL.1; rw [Llo_val] at hh
  unfold Bconst
  push_cast at h1
  norm_num at h1 this hh ⊢
  linarith [h1.2, this.1]

/-! ### Merging: (M) -/

theorem M {I : ℝ → ℝ} (hI : CapI I) : 4 * (11 / 5) * (13 / 200) < I (13 / 200) := by
  have h := (I_t0 hI.cast).1
  have e : ((13 / 200 : ℚ) : ℝ) = 13 / 200 := by norm_num
  rw [e] at h
  push_cast at h
  norm_num at h ⊢
  linarith


/-! ### Layouts: (L1)-(L8) -/

theorem Ib_w1 {I : ℝ → ℝ} (hI : CapI I) :
    (1636001344 / 1000000000 : ℝ) ≤ I (16 / 25) ∧ I (16 / 25) ≤ 1636001345 / 1000000000 := by
  have h := I_w1 hI.cast
  have e : ((16 / 25 : ℚ) : ℝ) = 16 / 25 := by norm_num
  rw [e] at h; push_cast at h; exact h

theorem Ib_w2 {I : ℝ → ℝ} (hI : CapI I) :
    (1838221130 / 1000000000 : ℝ) ≤ I (93 / 100) ∧ I (93 / 100) ≤ 1838221131 / 1000000000 := by
  have h := I_w2 hI.cast
  have e : ((93 / 100 : ℚ) : ℝ) = 93 / 100 := by norm_num
  rw [e] at h; push_cast at h; exact h

theorem Ib_2w1 {I : ℝ → ℝ} (hI : CapI I) :
    (1967981937 / 1000000000 : ℝ) ≤ I (2 * (16 / 25)) ∧ I (2 * (16 / 25)) ≤ 1967981938 / 1000000000 := by
  have h := I_2w1 hI.cast
  have e : ((32 / 25 : ℚ) : ℝ) = 2 * (16 / 25) := by norm_num
  rw [e] at h; push_cast at h; exact h

theorem Ib_2w2 {I : ℝ → ℝ} (hI : CapI I) :
    (1968335072 / 1000000000 : ℝ) ≤ I (2 * (93 / 100)) ∧ I (2 * (93 / 100)) ≤ 1968335073 / 1000000000 := by
  have h := I_2w2 hI.cast
  have e : ((93 / 50 : ℚ) : ℝ) = 2 * (93 / 100) := by norm_num
  rw [e] at h; push_cast at h; exact h

theorem Ib_q {I : ℝ → ℝ} (hI : CapI I) :
    (1750160837 / 1000000000 : ℝ) ≤ I (π / 4) ∧ I (π / 4) ≤ 1750160838 / 1000000000 := by
  have h := I_q hI.cast
  push_cast at h; exact h

theorem sqrt_pi_w1 : (1.417963 : ℝ) ≤ √(π * (16 / 25)) := by
  apply Real.le_sqrt_of_sq_le
  have := pi_bounds.1
  norm_num at this ⊢
  linarith

theorem sqrt_pi_w2 : (1.7 : ℝ) ≤ √(π * (93 / 100)) := by
  apply Real.le_sqrt_of_sq_le
  have := pi_bounds.1
  norm_num at this ⊢
  linarith

/-- The island perimeter bound `2√(π a)`. -/
noncomputable def isl (a : ℝ) : ℝ := 2 * √(π * a)

theorem isl_q : isl (π / 4) = π := by
  unfold isl
  have : π * (π / 4) = (π / 2) ^ 2 := by ring
  rw [this, Real.sqrt_sq (by linarith [pi_pos])]; ring

theorem L1 {I : ℝ → ℝ} (hI : CapI I) {Lstar : ℝ} (hL : LstarOK Lstar) :
    2 * Lstar < 2 * isl (16 / 25) + 2 * min (I (16 / 25)) (I (93 / 100)) := by
  have h1 := Ib_w1 hI
  have h2 := Ib_w2 hI
  have h3 := sqrt_pi_w1
  have hh := hL.2; rw [Lhi_val] at hh
  unfold isl
  rcases le_total (I (16 / 25)) (I (93 / 100)) with h | h
  · rw [min_eq_left h]; norm_num at h1 h2 h3 hh ⊢; linarith [h1.1]
  · rw [min_eq_right h]; norm_num at h1 h2 h3 hh ⊢; linarith [h2.1]

theorem L2 {I : ℝ → ℝ} (hI : CapI I) {Lstar : ℝ} (hL : LstarOK Lstar) :
    Lstar < 3 * min (I (16 / 25)) (I (93 / 100)) := by
  have h1 := Ib_w1 hI
  have h2 := Ib_w2 hI
  have hh := hL.2; rw [Lhi_val] at hh
  rcases le_total (I (16 / 25)) (I (93 / 100)) with h | h
  · rw [min_eq_left h]; norm_num at h1 h2 hh ⊢; linarith [h1.1]
  · rw [min_eq_right h]; norm_num at h1 h2 hh ⊢; linarith [h2.1]

theorem L3 {I : ℝ → ℝ} (hI : CapI I) {Lstar : ℝ} (hL : LstarOK Lstar) :
    Lstar < 2 * min (I (16 / 25)) (I (93 / 100)) +
      min (I (2 * (16 / 25))) (I (2 * (93 / 100))) := by
  have h1 := Ib_w1 hI
  have h2 := Ib_w2 hI
  have h3 := Ib_2w1 hI
  have h4 := Ib_2w2 hI
  have hh := hL.2; rw [Lhi_val] at hh
  rcases le_total (I (16 / 25)) (I (93 / 100)) with h | h <;>
  rcases le_total (I (2 * (16 / 25))) (I (2 * (93 / 100))) with h' | h'
  · rw [min_eq_left h, min_eq_left h']; norm_num at h1 h2 h3 h4 hh ⊢; linarith [h1.1, h3.1]
  · rw [min_eq_left h, min_eq_right h']; norm_num at h1 h2 h3 h4 hh ⊢; linarith [h1.1, h4.1]
  · rw [min_eq_right h, min_eq_left h']; norm_num at h1 h2 h3 h4 hh ⊢; linarith [h2.1, h3.1]
  · rw [min_eq_right h, min_eq_right h']; norm_num at h1 h2 h3 h4 hh ⊢; linarith [h2.1, h4.1]

theorem L4 {I : ℝ → ℝ} (hI : CapI I) {Lstar : ℝ} (hL : LstarOK Lstar) :
    Lstar < min (I (16 / 25)) (I (93 / 100)) +
      (min (I (2 * (16 / 25))) (I (2 * (93 / 100))) + 2 * min (I (16 / 25)) (I (93 / 100))) / 2 := by
  have h1 := Ib_w1 hI
  have h2 := Ib_w2 hI
  have h3 := Ib_2w1 hI
  have h4 := Ib_2w2 hI
  have hh := hL.2; rw [Lhi_val] at hh
  rcases le_total (I (16 / 25)) (I (93 / 100)) with h | h <;>
  rcases le_total (I (2 * (16 / 25))) (I (2 * (93 / 100))) with h' | h'
  · rw [min_eq_left h, min_eq_left h']; norm_num at h1 h2 h3 h4 hh ⊢; linarith [h1.1, h3.1]
  · rw [min_eq_left h, min_eq_right h']; norm_num at h1 h2 h3 h4 hh ⊢; linarith [h1.1, h4.1]
  · rw [min_eq_right h, min_eq_left h']; norm_num at h1 h2 h3 h4 hh ⊢; linarith [h2.1, h3.1]
  · rw [min_eq_right h, min_eq_right h']; norm_num at h1 h2 h3 h4 hh ⊢; linarith [h2.1, h4.1]

/-- (L5), first chord: `2√(πq) ≤ 2√(πw₁) + μ(q - w₁)`. -/
theorem L5a : isl (π / 4) ≤ isl (16 / 25) + 11 / 5 * (π / 4 - 16 / 25) := by
  rw [isl_q]
  have h3 := sqrt_pi_w1
  have := pi_bounds
  unfold isl
  norm_num at h3 this ⊢
  linarith [this.1, this.2]

/-- (L5), second chord: `2√(πq) ≤ 2√(πw₂) + μ(w₂ - q)`. -/
theorem L5b : isl (π / 4) ≤ isl (93 / 100) + 11 / 5 * (93 / 100 - π / 4) := by
  rw [isl_q]
  have h3 := sqrt_pi_w2
  have := pi_bounds
  unfold isl
  norm_num at h3 this ⊢
  linarith [this.1, this.2]

theorem L6 {I : ℝ → ℝ} (hI : CapI I) : I (π / 4) ≤ I (16 / 25) + 11 / 5 * (π / 4 - 16 / 25) := by
  have h1 := Ib_w1 hI
  have h2 := Ib_q hI
  have := pi_bounds
  norm_num at h1 h2 this ⊢
  linarith [h1.1, h2.2, this.1]

theorem L7 {I : ℝ → ℝ} (hI : CapI I) : I (π / 4) ≤ I (93 / 100) + 11 / 5 * (93 / 100 - π / 4) := by
  have h1 := Ib_w2 hI
  have h2 := Ib_q hI
  have := pi_bounds
  norm_num at h1 h2 this ⊢
  linarith [h1.1, h2.2, this.2]

theorem L8 {I : ℝ → ℝ} (hI : CapI I) {Lstar : ℝ} (hL : LstarOK Lstar) :
    2 * Lstar < isl (π / 4) + 3 * I (π / 4) := by
  rw [isl_q]
  have h2 := Ib_q hI
  have := pi_bounds
  have hh := hL.2; rw [Lhi_val] at hh
  norm_num at h2 this hh ⊢
  linarith [h2.1, this.1]

end DiskProof
