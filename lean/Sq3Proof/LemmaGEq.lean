import Sq3Proof.LemmaG
import Sq3Proof.BracketStrict

open Real

namespace Sq3Proof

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

end Sq3Proof
