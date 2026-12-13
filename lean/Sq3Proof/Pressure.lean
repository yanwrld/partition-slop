/-
  Pressure/dual argument (hand proof of Lemma 7.1 of the paper, replacing a computer check).
-/
import Sq3Proof.Identity

open Real intervalIntegral Set

namespace Sq3Proof

lemma Fmin_zero : Fmin 0 = 0 := by simp [Fmin]

lemma hasDerivAt_Fmin (t : ℝ) : HasDerivAt Fmin (√(1 - t ^ 2)) t := by
  have := (continuous_sqrt_one_sub.integral_hasStrictDerivAt 0 t).hasDerivAt
  exact this

/-- Chord bound from concavity. -/
theorem Fmin_chord {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1 / 2) : 2 * t * Fmin (1 / 2) ≤ Fmin t := by
  have h := Fmin_strictConcaveOn.concaveOn.2
    (show (1/2 : ℝ) ∈ Icc (0:ℝ) 1 from ⟨by norm_num, by norm_num⟩)
    (show (0 : ℝ) ∈ Icc (0:ℝ) 1 from ⟨by norm_num, by norm_num⟩)
    (show 0 ≤ 2 * t by linarith) (show 0 ≤ 1 - 2 * t by linarith) (by ring)
  simp only [smul_eq_mul, Fmin_zero] at h
  have e : 2 * t * (1 / 2) + (1 - 2 * t) * 0 = t := by ring
  rw [e] at h
  linarith

/-- `s - s³/3 ≤ Fmin s` on `[0,1]`. -/
theorem Fmin_cubic {s : ℝ} (h0 : 0 ≤ s) (h1 : s ≤ 1) : s - s ^ 3 / 3 ≤ Fmin s := by
  have hmono : MonotoneOn (fun s => Fmin s - s + s ^ 3 / 3) (Icc (0:ℝ) 1) := by
    have hd : ∀ t : ℝ, HasDerivAt (fun s => Fmin s - s + s ^ 3 / 3)
        (√(1 - t ^ 2) - 1 + t ^ 2) t := by
      intro t
      have := ((hasDerivAt_Fmin t).sub (hasDerivAt_id t)).add ((hasDerivAt_pow 3 t).div_const 3)
      refine HasDerivAt.congr_deriv this ?_
      simp
    apply monotoneOn_of_deriv_nonneg (convex_Icc _ _)
    · exact fun t _ => (hd t).continuousAt.continuousWithinAt
    · exact fun t _ => (hd t).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [interior_Icc] at ht
      rw [(hd t).deriv]
      have h2 : 1 - t ^ 2 ≤ √(1 - t ^ 2) := by
        have a : 0 ≤ 1 - t ^ 2 := by nlinarith [ht.1, ht.2]
        have b : 1 - t ^ 2 ≤ 1 := by nlinarith [ht.1]
        calc 1 - t ^ 2 = √((1 - t ^ 2) ^ 2) := (Real.sqrt_sq a).symm
          _ ≤ √(1 - t ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
      linarith
  have := hmono ⟨le_refl _, by norm_num⟩ ⟨h0, h1⟩ h0
  simp only [Fmin_zero] at this
  linarith

/-- Pure algebra. -/
theorem split_identity (x y b α1 α2 Pl Pr Ps p1 p2 : ℝ) :
    Pl + Pr + Ps = (Pl - p1 * (α1 - x * y - b)) + (Pr - p2 * (α2 - (1 - x) * y + b))
      + (Ps - (p1 - p2) * b) + p1 * α1 + p2 * α2 - (p1 * x + p2 * (1 - x)) * y := by ring

theorem poly_pos {u y : ℝ} (hu0 : 1 / 2 ≤ u) (hu1 : u ≤ 1) (hy0 : 0 ≤ y) (hy1 : y ≤ 0.79) :
    0 < 2 * u + 6 * u ^ 2 * y - (2 * u + 1) ^ 2 * y ^ 3 := by
  have hy3 : y ^ 3 ≤ 0.79 ^ 3 := pow_le_pow_left₀ hy0 hy1 3
  have hy2 : y ^ 2 ≤ 0.79 ^ 2 := pow_le_pow_left₀ hy0 hy1 2
  have hy3' : 0 ≤ y ^ 3 := pow_nonneg hy0 3
  have hy2' : 0 ≤ y ^ 2 := pow_nonneg hy0 2
  -- f(u) - f(1/2) = (u-1/2) * (2 + 6y(u+1/2) - 4 y^3 (u + 1))
  have h1 : 0 ≤ (u - 1 / 2) * (2 + 6 * y * (u + 1 / 2) - 4 * y ^ 3 * (u + 3 / 2)) := by
    apply mul_nonneg (by linarith)
    have a1 : 0 ≤ y * u * (6 - 4 * y ^ 2) := by
      apply mul_nonneg (mul_nonneg hy0 (by linarith)); nlinarith
    have a2 : 0 ≤ 2 + 3 * y - 6 * y ^ 3 := by
      have : 0 ≤ y * (0.79 ^ 2 - y ^ 2) := mul_nonneg hy0 (by nlinarith)
      nlinarith
    nlinarith [a1, a2]
  have h2 : 0 ≤ y * (0.79 ^ 2 - y ^ 2) := mul_nonneg hy0 (by nlinarith)
  nlinarith [h1, h2]

section
variable {x y b α1 α2 Pl Pr Ps u p1 p2 q : ℝ}

theorem pressure_bound
    (hx0 : 0 < x) (hx1 : x ≤ 1 / 2) (hy0 : 0 ≤ y) (hy1 : y ≤ 0.6234)
    (hu : u = 1 - x) (hp1 : p1 = 2 * u) (hp2 : p2 = 1 / (2 * u)) (hq : q = p1 - p2)
    (hl : Pl - p1 * (α1 - x * y - b) ≥ Fmin (p1 * x) / p1)
    (hr : Pr - p2 * (α2 - (1 - x) * y + b) ≥ Fmin (p2 * (1 - x)) / p2)
    (hs : Ps - q * b ≥ if q = 0 then y else Fmin (q * y) / q) :
    Pl + Pr + Ps ≥ Lstar + p1 * (α1 - 1 / 3) + p2 * (α2 - 1 / 3)
      + (1 - 2 * x) ^ 2 * (1 / (6 * u) + y / 2 - (2 * u + 1) ^ 2 * y ^ 3 / (12 * u ^ 2))
    ∧ 0 < 1 / (6 * u) + y / 2 - (2 * u + 1) ^ 2 * y ^ 3 / (12 * u ^ 2) := by
  have hu0 : 1 / 2 ≤ u := by linarith
  have hu1 : u < 1 := by linarith
  have hup : 0 < u := by linarith
  have hp1pos : 0 < p1 := by rw [hp1]; linarith
  have hp2pos : 0 < p2 := by rw [hp2]; positivity
  have hp2u : p2 * u = 1 / 2 := by rw [hp2]; field_simp
  have hFh := two_Fmin_half_add
  -- A
  have hA : Fmin (p1 * x) / p1 ≥ 2 * (1 - u) * Fmin (1 / 2) := by
    have ht : p1 * x = 2 * u * (1 - u) := by rw [hp1, hu]; ring
    have h0 : 0 ≤ p1 * x := by positivity
    have h1 : p1 * x ≤ 1 / 2 := by rw [ht]; nlinarith [sq_nonneg (2 * u - 1)]
    have := Fmin_chord h0 h1
    rw [ge_iff_le, le_div_iff₀ hp1pos]
    rw [ht] at this ⊢
    rw [hp1]
    nlinarith [this]
  -- B
  have hB : Fmin (p2 * (1 - x)) / p2 ≥ 2 * u * Fmin (1 / 2) := by
    have : p2 * (1 - x) = 1 / 2 := by rw [← hu]; exact hp2u
    rw [this, ge_iff_le, le_div_iff₀ hp2pos]
    have e : p2 = 1 / (2 * u) := hp2
    have : 2 * u * p2 = 1 := by rw [e]; field_simp
    have h3 : 2 * u * Fmin (1 / 2) * p2 = Fmin (1 / 2) * (2 * u * p2) := by ring
    rw [h3, this, mul_one]
  have hq1 : q ≤ 3 / 2 := by
    rw [hq, hp1, hp2]
    rw [show 2 * u - 1 / (2 * u) = (4 * u ^ 2 - 1) / (2 * u) by field_simp; ring]
    rw [div_le_iff₀ (by positivity)]; nlinarith
  have hq0 : 0 ≤ q := by
    rw [hq, hp1, hp2]
    rw [show 2 * u - 1 / (2 * u) = (4 * u ^ 2 - 1) / (2 * u) by field_simp; ring]
    apply div_nonneg <;> nlinarith
  have hC : Ps - q * b ≥ y - q ^ 2 * y ^ 3 / 3 := by
    by_cases h : q = 0
    · rw [if_pos h] at hs
      have e : q ^ 2 * y ^ 3 / 3 = 0 := by rw [h]; ring
      have e2 : q * b = 0 := by rw [h]; ring
      linarith
    · rw [if_neg h] at hs
      have hqp : 0 < q := lt_of_le_of_ne hq0 (Ne.symm h)
      have hqy : q * y ≤ 1 := by nlinarith [mul_nonneg hq0 hy0]
      have := Fmin_cubic (mul_nonneg hq0 hy0) hqy
      have h2 : (y - q ^ 2 * y ^ 3 / 3) ≤ Fmin (q * y) / q := by
        rw [le_div_iff₀ hqp]; nlinarith
      linarith
  have hy1' : y ≤ 0.79 := by linarith
  have hpoly := poly_pos hu0 hu1.le hy0 hy1'
  have hRe : 1 / (6 * u) + y / 2 - (2 * u + 1) ^ 2 * y ^ 3 / (12 * u ^ 2)
      = (2 * u + 6 * u ^ 2 * y - (2 * u + 1) ^ 2 * y ^ 3) / (12 * u ^ 2) := by
    field_simp; ring
  have hRpos : 0 < 1 / (6 * u) + y / 2 - (2 * u + 1) ^ 2 * y ^ 3 / (12 * u ^ 2) := by
    rw [hRe]; positivity
  refine ⟨?_, hRpos⟩
  rw [split_identity x y b α1 α2 Pl Pr Ps p1 p2, ← hq]
  have hk : y - q ^ 2 * y ^ 3 / 3 + (p1 + p2) / 3 - (p1 * x + p2 * (1 - x)) * y
      = 2 / 3 + (1 - 2 * x) ^ 2 * (1 / (6 * u) + y / 2 - (2 * u + 1) ^ 2 * y ^ 3 / (12 * u ^ 2)) := by
    have hx : x = 1 - u := by linarith
    subst hx
    rw [hq, hp1, hp2]
    field_simp
    ring
  have hL : Lstar = 2 * Fmin (1 / 2) + 2 / 3 := hFh.symm
  have e1 : 2 * (1 - u) * Fmin (1 / 2) + 2 * u * Fmin (1 / 2) = 2 * Fmin (1 / 2) := by ring
  nlinarith [hk, hl, hr, hC, hA, hB, e1, hL]

end

theorem pressure_lemmaG
    {x y b Pl Pr Ps u p1 p2 q : ℝ}
    (hx0 : 0 < x) (hx1 : x ≤ 1 / 2) (hy0 : 0 ≤ y) (hy1 : y ≤ 0.6234)
    (hu : u = 1 - x) (hp1 : p1 = 2 * u) (hp2 : p2 = 1 / (2 * u)) (hq : q = p1 - p2)
    (hl : Pl - p1 * (1 / 3 - x * y - b) ≥ Fmin (p1 * x) / p1)
    (hr : Pr - p2 * (1 / 3 - (1 - x) * y + b) ≥ Fmin (p2 * (1 - x)) / p2)
    (hs : Ps - q * b ≥ if q = 0 then y else Fmin (q * y) / q) :
    Pl + Pr + Ps ≥ Lstar ∧ (x < 1 / 2 → Pl + Pr + Ps > Lstar) := by
  obtain ⟨h, hR⟩ := pressure_bound (α1 := 1 / 3) (α2 := 1 / 3) hx0 hx1 hy0 hy1 hu hp1 hp2 hq hl hr hs
  have e : (1 / 3 - 1 / 3 : ℝ) = 0 := by norm_num
  rw [e] at h
  have hsq : 0 ≤ (1 - 2 * x) ^ 2 := sq_nonneg _
  refine ⟨by nlinarith [mul_nonneg hsq hR.le], fun hlt => ?_⟩
  have : 0 < (1 - 2 * x) ^ 2 := by
    have : 0 < 1 - 2 * x := by linarith
    positivity
  nlinarith [mul_pos this hR]

theorem penalty {p1 p2 d1 d2 K : ℝ} (h1 : 0 ≤ p1) (h1' : p1 ≤ 2) (h2 : 0 ≤ p2) (h2' : p2 ≤ 2)
    (hK : 1 ≤ K) : 0 ≤ p1 * d1 + p2 * d2 + K * (|d1| + |d2| + |d1 + d2|) := by
  have hn : 0 ≤ |d1| + |d2| + |d1 + d2| := by positivity
  have f1 : (0 ≤ d1 ∧ 0 ≤ p1 * d1) ∨ (d1 < 0 ∧ 2 * d1 ≤ p1 * d1) := by
    rcases le_or_gt 0 d1 with h | h
    · exact Or.inl ⟨h, mul_nonneg h1 h⟩
    · exact Or.inr ⟨h, by nlinarith⟩
  have f2 : (0 ≤ d2 ∧ 0 ≤ p2 * d2) ∨ (d2 < 0 ∧ 2 * d2 ≤ p2 * d2) := by
    rcases le_or_gt 0 d2 with h | h
    · exact Or.inl ⟨h, mul_nonneg h2 h⟩
    · exact Or.inr ⟨h, by nlinarith⟩
  have hb : -(|d1| + |d2| + |d1 + d2|) ≤ p1 * d1 + p2 * d2 := by
    rcases abs_cases d1 with ⟨a, a'⟩ | ⟨a, a'⟩ <;> rcases abs_cases d2 with ⟨b, b'⟩ | ⟨b, b'⟩ <;>
      rcases abs_cases (d1 + d2) with ⟨c, c'⟩ | ⟨c, c'⟩ <;> rcases f1 with ⟨e1, e1'⟩ | ⟨e1, e1'⟩ <;>
      rcases f2 with ⟨e2, e2'⟩ | ⟨e2, e2'⟩ <;> linarith
  nlinarith [mul_nonneg (sub_nonneg.2 hK) hn]

/-- Our pressures satisfy `p1 ≤ 2`, `p2 ≤ 1` for `x ∈ (0,1/2]`. -/
theorem pressure_ranges {x p1 p2 u : ℝ} (hx0 : 0 < x) (hx1 : x ≤ 1 / 2)
    (hu : u = 1 - x) (hp1 : p1 = 2 * u) (hp2 : p2 = 1 / (2 * u)) :
    0 ≤ p1 ∧ p1 ≤ 2 ∧ 0 ≤ p2 ∧ p2 ≤ 1 := by
  have hup : 1 / 2 ≤ u := by linarith
  refine ⟨by rw [hp1]; linarith, by rw [hp1]; linarith, by rw [hp2]; positivity, ?_⟩
  rw [hp2, div_le_one (by linarith)]; linarith

/-! Failure-case numerics -/

theorem arcsin_le_pi_six {t : ℝ} (ht : t ≤ 1 / 2) : arcsin t ≤ π / 6 := by
  have h6 : arcsin (1 / 2) = π / 6 := by
    rw [← Real.sin_pi_div_six]
    exact Real.arcsin_sin (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
  have : arcsin t ≤ arcsin (1 / 2) := Real.arcsin_le_arcsin ht
  rwa [h6] at this

theorem fail_left {x : ℝ} (hx0 : 0 < x) (hx1 : x ≤ 1 / 2) :
    (π - arcsin (2 * x * (1 - x))) / (2 * (1 - x)) + (1 - x) > Lstar := by
  have ha := arcsin_le_pi_six (t := 2 * x * (1 - x)) (by nlinarith [sq_nonneg (2 * x - 1)])
  have hpi := Real.pi_gt_three
  have hL := Lstar_lt
  have hd : 0 < 2 * (1 - x) := by linarith
  have : 5 * π / 12 ≤ (π - arcsin (2 * x * (1 - x))) / (2 * (1 - x)) := by
    rw [le_div_iff₀ hd]; nlinarith
  linarith

theorem fail_right {x : ℝ} (hx1 : x ≤ 1 / 2) : (π - π / 6) * (2 * (1 - x)) > Lstar := by
  have hpi := Real.pi_gt_three
  have hL := Lstar_lt
  nlinarith

theorem fail_stem {q y : ℝ} (hq0 : 0 < q) (hq1 : q ≤ 3 / 2) (hqy : q * y ≤ 1) :
    (π - arcsin (q * y)) / q + 1 > Lstar := by
  have ha := Real.arcsin_le_pi_div_two (q * y)
  have hpi := Real.pi_gt_three
  have hL := Lstar_lt
  have : π / 3 ≤ (π - arcsin (q * y)) / q := by
    rw [le_div_iff₀ hq0]; nlinarith
  linarith

theorem Lstar_sub_one_lt : Lstar - 1 < 0.6234 := by
  have := Lstar_lt; linarith

theorem y_cap {y : ℝ} (h : Lstar - 1 ≤ y) : Lstar ≤ 1 + y := by linarith

end Sq3Proof
