/-
  Certified values of the capillary profile `Φ_λ` (λ = 9/20) and of `I = Φ_0` at the points used by
  the explicit inequalities (S1)-(S6), (M), (L1)-(L8) of the disk paper.  Each value is enclosed
  by the bracketing principle `phi_bracket` and rational interval arithmetic (`decide +kernel`).
-/
import DiskProof.Eval

open Real

namespace DiskProof
open Iv Iv.Dat

/-! ### The angle `β = arccos(-9/20)` for `λ = 0.45` -/

noncomputable def betaP : ℝ := arccos (-(9 / 20))

def BtP : Iv := ⟨20375616658421929810816614 / 10 ^ 25, 20375616658421929810816615 / 10 ^ 25⟩
def S0P : Iv := ⟨8930285549745875847157844 / 10 ^ 25, 8930285549745875847157845 / 10 ^ 25⟩

theorem cos_betaP : cos betaP = -(((9 / 20 : ℚ)) : ℝ) := by
  unfold betaP; rw [cos_arccos (by norm_num) (by norm_num)]; norm_num

theorem sin_betaP : sin betaP = √(319 / 400) := by
  unfold betaP; rw [sin_arccos]; norm_num

theorem S0P_mem : sin betaP ∈ᵢ S0P := by
  rw [sin_betaP]
  have := sqrt_mem (q := 319 / 400) (l := 8930285549745875847157844 / 10 ^ 25)
    (h := 8930285549745875847157845 / 10 ^ 25) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have e : (((319 / 400 : ℚ)) : ℝ) = 319 / 400 := by norm_num
  rw [e] at this; exact this

theorem le_of_cos_le {x β : ℝ} (hx0 : 0 ≤ x) (hxπ : x ≤ π) (hβ0 : 0 ≤ β) (hβπ : β ≤ π)
    (h : cos β ≤ cos x) : x ≤ β := by
  by_contra hc
  push Not at hc
  exact absurd h (not_le.2 (Real.cos_lt_cos_of_nonneg_of_le_pi hβ0 hxπ hc))

theorem ge_of_cos_ge {x β : ℝ} (hx0 : 0 ≤ x) (hxπ : x ≤ π) (hβ0 : 0 ≤ β) (hβπ : β ≤ π)
    (h : cos x ≤ cos β) : β ≤ x := by
  by_contra hc
  push Not at hc
  exact absurd h (not_le.2 (Real.cos_lt_cos_of_nonneg_of_le_pi hx0 hβπ hc))

theorem betaP_mem : betaP ∈ᵢ BtP := by
  have hb0 : 0 ≤ betaP := arccos_nonneg _
  have hbπ : betaP ≤ π := arccos_le_pi _
  have hπ := mem_pi
  have e1 : ((BtP.lo : ℚ) : ℝ) ≤ π := by
    have : BtP.lo ≤ piIv.lo := by decide +kernel
    exact le_trans (by exact_mod_cast this) hπ.1
  have e2 : ((BtP.hi : ℚ) : ℝ) ≤ π := by
    have : BtP.hi ≤ piIv.lo := by decide +kernel
    exact le_trans (by exact_mod_cast this) hπ.1
  have c1 : (-(9 / 20) : ℚ) ≤ (cosIv BtP.lo 25).lo := by decide +kernel
  have c2 : (cosIv BtP.hi 25).hi ≤ (-(9 / 20) : ℚ) := by decide +kernel
  have m1 := mem_cosIv (r := BtP.lo) (by decide +kernel) 25
  have m2 := mem_cosIv (r := BtP.hi) (by decide +kernel) 25
  have hc : cos betaP = -(9 / 20) := by
    unfold betaP; exact cos_arccos (by norm_num) (by norm_num)
  constructor
  · apply le_of_cos_le (by exact_mod_cast (by decide +kernel : (0 : ℚ) ≤ BtP.lo)) e1 hb0 hbπ
    rw [hc]; have : (((-(9 / 20) : ℚ)) : ℝ) ≤ ((cosIv BtP.lo 25).lo : ℝ) := by exact_mod_cast c1
    push_cast at this; linarith [m1.1]
  · apply ge_of_cos_ge (by exact_mod_cast (by decide +kernel : (0 : ℚ) ≤ BtP.hi)) e2 hb0 hbπ
    rw [hc]; have : ((cosIv BtP.hi 25).hi : ℝ) ≤ (((-(9 / 20) : ℚ)) : ℝ) := by exact_mod_cast c2
    push_cast at this; linarith [m2.2]

theorem betaP_lt_pi : betaP < π := by
  have h1 := betaP_mem.2
  have h2 : (BtP.hi : ℚ) < piIv.lo := by decide +kernel
  exact lt_of_le_of_lt h1 (lt_of_lt_of_le (by exact_mod_cast h2) mem_pi.1)

theorem betaP_pos : 0 < betaP := by
  have h1 := betaP_mem.1
  have h2 : (0 : ℚ) < BtP.lo := by decide +kernel
  exact lt_of_lt_of_le (by exact_mod_cast h2) h1

/-! ### `β = π/2` for `λ = 0` (the relative isoperimetric profile `I`) -/

def BtI : Iv := Iv.smul (1 / 2) piIv
def S0I : Iv := pt 1

theorem betaI_mem : π / 2 ∈ᵢ BtI := by
  have := Mem.smul (1 / 2) mem_pi
  rw [show π / 2 = ((1 / 2 : ℚ) : ℝ) * π by push_cast; ring]; exact this

theorem S0I_mem : sin (π / 2) ∈ᵢ S0I := by rw [sin_pi_div_two]; exact ⟨by simp [S0I, pt], by simp [S0I, pt]⟩

theorem cos_betaI : cos (π / 2) = -(((0 : ℚ)) : ℝ) := by simp

theorem betaI_lt_pi : π / 2 < π := by linarith [pi_pos]

/-! ### Membership of the arguments `t` -/

def Tq : Iv := Iv.smul (1 / 4) piIv
theorem Tq_mem : π / 4 ∈ᵢ Tq := by
  have := Mem.smul (1 / 4) mem_pi
  rw [show π / 4 = ((1 / 4 : ℚ) : ℝ) * π by push_cast; ring]; exact this

def Tqt : Iv := Tq.sub (pt (13 / 200))
theorem Tqt_mem : π / 4 - (((13 / 200 : ℚ)) : ℝ) ∈ᵢ Tqt := Mem.sub Tq_mem (mem_pt _)

def Tpt : Iv := piIv.sub (pt (13 / 200))
theorem Tpt_mem : π - (((13 / 200 : ℚ)) : ℝ) ∈ᵢ Tpt := Mem.sub mem_pi (mem_pt _)

/-! ### Values of `Φ = Φ_{0.45}` -/

theorem PhiP_q {Φ : ℝ → ℝ} (hΦ : CapSpec betaP ((9 / 20 : ℚ) : ℝ) Φ) :
    ((2531678362 / 1000000000 : ℚ) : ℝ) ≤ Φ (π / 4) ∧ Φ (π / 4) ≤ ((2531678363 / 1000000000 : ℚ) : ℝ) :=
  phi_site_left_LU hΦ cos_betaP betaP_lt_pi betaP_mem S0P_mem Tq_mem (7645804182 / 10000000000 : ℚ) (7645804183 / 10000000000 : ℚ) 18 18 (2531678362 / 1000000000 : ℚ) (2531678363 / 1000000000 : ℚ) (by decide +kernel)

theorem PhiP_qt {Φ : ℝ → ℝ} (hΦ : CapSpec betaP ((9 / 20 : ℚ) : ℝ) Φ) :
    ((2439008921 / 1000000000 : ℚ) : ℝ) ≤ Φ (π / 4 - ((13 / 200 : ℚ) : ℝ)) ∧ Φ (π / 4 - ((13 / 200 : ℚ) : ℝ)) ≤ ((2439008922 / 1000000000 : ℚ) : ℝ) :=
  phi_site_left_LU hΦ cos_betaP betaP_lt_pi betaP_mem S0P_mem Tqt_mem (7181508797 / 10000000000 : ℚ) (7181508798 / 10000000000 : ℚ) 18 18 (2439008921 / 1000000000 : ℚ) (2439008922 / 1000000000 : ℚ) (by decide +kernel)

theorem PhiP_th {Φ : ℝ → ℝ} (hΦ : CapSpec betaP ((9 / 20 : ℚ) : ℝ) Φ) :
    ((556308042 / 1000000000 : ℚ) : ℝ) ≤ Φ (((13 / 400 : ℚ) : ℝ)) ∧ Φ (((13 / 400 : ℚ) : ℝ)) ≤ ((556308044 / 1000000000 : ℚ) : ℝ) :=
  phi_site_left_LU hΦ cos_betaP betaP_lt_pi betaP_mem S0P_mem (mem_pt _) (1112350578 / 10000000000 : ℚ) (1112350579 / 10000000000 : ℚ) 18 18 (556308042 / 1000000000 : ℚ) (556308044 / 1000000000 : ℚ) (by decide +kernel)

theorem PhiP_t0 {Φ : ℝ → ℝ} (hΦ : CapSpec betaP ((9 / 20 : ℚ) : ℝ) Φ) :
    ((782274255 / 1000000000 : ℚ) : ℝ) ≤ Φ (((13 / 200 : ℚ) : ℝ)) ∧ Φ (((13 / 200 : ℚ) : ℝ)) ≤ ((782274257 / 1000000000 : ℚ) : ℝ) :=
  phi_site_left_LU hΦ cos_betaP betaP_lt_pi betaP_mem S0P_mem (mem_pt _) (1625230748 / 10000000000 : ℚ) (1625230749 / 10000000000 : ℚ) 18 18 (782274255 / 1000000000 : ℚ) (782274257 / 1000000000 : ℚ) (by decide +kernel)

theorem PhiP_large {Φ : ℝ → ℝ} (hΦ : CapSpec betaP ((9 / 20 : ℚ) : ℝ) Φ) :
    ((9 / 5 : ℚ) : ℝ) ≤ Φ (π - ((13 / 200 : ℚ) : ℝ)) :=
  phi_site_large_L hΦ cos_betaP betaP_lt_pi (by norm_num) betaP_mem S0P_mem Tpt_mem (2 : ℚ) (1 / 10 : ℚ) 18 18 (9 / 5 : ℚ) (by decide +kernel)

/-! ### Values of `I = Φ_0` -/

theorem betaI_pos : 0 < π / 2 := by linarith [pi_pos]

theorem I_t0 {Φ : ℝ → ℝ} (hΦ : CapSpec (π / 2) ((0 : ℚ) : ℝ) Φ) :
    ((608899957 / 1000000000 : ℚ) : ℝ) ≤ Φ (((13 / 200 : ℚ) : ℝ)) ∧ Φ (((13 / 200 : ℚ) : ℝ)) ≤ ((608899958 / 1000000000 : ℚ) : ℝ) :=
  phi_site_left_LU hΦ cos_betaI betaI_lt_pi betaI_mem S0I_mem (mem_pt _) (2219993001 / 10000000000 : ℚ) (2219993002 / 10000000000 : ℚ) 18 18 (608899957 / 1000000000 : ℚ) (608899958 / 1000000000 : ℚ) (by decide +kernel)

theorem I_w1 {Φ : ℝ → ℝ} (hΦ : CapSpec (π / 2) ((0 : ℚ) : ℝ) Φ) :
    ((1636001344 / 1000000000 : ℚ) : ℝ) ≤ Φ (((16 / 25 : ℚ) : ℝ)) ∧ Φ (((16 / 25 : ℚ) : ℝ)) ≤ ((1636001345 / 1000000000 : ℚ) : ℝ) :=
  phi_site_left_LU hΦ cos_betaI betaI_lt_pi betaI_mem S0I_mem (mem_pt _) (8451677306 / 10000000000 : ℚ) (8451677307 / 10000000000 : ℚ) 18 18 (1636001344 / 1000000000 : ℚ) (1636001345 / 1000000000 : ℚ) (by decide +kernel)

theorem I_w2 {Φ : ℝ → ℝ} (hΦ : CapSpec (π / 2) ((0 : ℚ) : ℝ) Φ) :
    ((1838221130 / 1000000000 : ℚ) : ℝ) ≤ Φ (((93 / 100 : ℚ) : ℝ)) ∧ Φ (((93 / 100 : ℚ) : ℝ)) ≤ ((1838221131 / 1000000000 : ℚ) : ℝ) :=
  phi_site_left_LU hΦ cos_betaI betaI_lt_pi betaI_mem S0I_mem (mem_pt _) (10821464199 / 10000000000 : ℚ) (10821464200 / 10000000000 : ℚ) 18 18 (1838221130 / 1000000000 : ℚ) (1838221131 / 1000000000 : ℚ) (by decide +kernel)

theorem I_2w1 {Φ : ℝ → ℝ} (hΦ : CapSpec (π / 2) ((0 : ℚ) : ℝ) Φ) :
    ((1967981937 / 1000000000 : ℚ) : ℝ) ≤ Φ (((32 / 25 : ℚ) : ℝ)) ∧ Φ (((32 / 25 : ℚ) : ℝ)) ≤ ((1967981938 / 1000000000 : ℚ) : ℝ) :=
  phi_site_left_LU hΦ cos_betaI betaI_lt_pi betaI_mem S0I_mem (mem_pt _) (13519959577 / 10000000000 : ℚ) (13519959578 / 10000000000 : ℚ) 18 18 (1967981937 / 1000000000 : ℚ) (1967981938 / 1000000000 : ℚ) (by decide +kernel)

theorem I_2w2 {Φ : ℝ → ℝ} (hΦ : CapSpec (π / 2) ((0 : ℚ) : ℝ) Φ) :
    ((1968335072 / 1000000000 : ℚ) : ℝ) ≤ Φ (((93 / 50 : ℚ) : ℝ)) ∧ Φ (((93 / 50 : ℚ) : ℝ)) ≤ ((1968335073 / 1000000000 : ℚ) : ℝ) :=
  phi_site_right_LU hΦ cos_betaI betaI_lt_pi betaI_pos betaI_mem S0I_mem (mem_pt _) (17883905897 / 10000000000 : ℚ) (17883905898 / 10000000000 : ℚ) 18 18 (1968335072 / 1000000000 : ℚ) (1968335073 / 1000000000 : ℚ) (by decide +kernel)

theorem I_q {Φ : ℝ → ℝ} (hΦ : CapSpec (π / 2) ((0 : ℚ) : ℝ) Φ) :
    ((1750160837 / 1000000000 : ℚ) : ℝ) ≤ Φ (π / 4) ∧ Φ (π / 4) ≤ ((1750160838 / 1000000000 : ℚ) : ℝ) :=
  phi_site_left_LU hΦ cos_betaI betaI_lt_pi betaI_mem S0I_mem Tq_mem (9662060243 / 10000000000 : ℚ) (9662060244 / 10000000000 : ℚ) 18 18 (1750160837 / 1000000000 : ℚ) (1750160838 / 1000000000 : ℚ) (by decide +kernel)


end DiskProof
