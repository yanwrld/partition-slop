/-
  The algebra behind the capillary profile (paper, Proposition `cap`).
  With a = θ/2 and b = ψ/2, the trace-constrained bound is
    t(a,b) = 4 sin² a (h a + h b),   K(a,b) = 2 sin a · g b,
  where h x = (x - sin x cos x)/(4 sin² x) and g x = x / sin x.
  We prove the derivative of h and g, and the identities used in the proof:
  along a level set of t, dK/da = 2 cos(a+b); along a line a + b = const,
  dt/da = 2 sin a sin(a+b) (b - sin b cos b)/sin³ b; h a + h (π - a) = π/(4 sin² a);
  and the derivative of the slope sin(β - a)/sin a of the profile.
-/
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic

open Real

namespace DiskProof

noncomputable def hf (x : ℝ) : ℝ := (x - sin x * cos x) / (4 * sin x ^ 2)
noncomputable def hd (x : ℝ) : ℝ := (sin x - x * cos x) / (2 * sin x ^ 3)
noncomputable def gf (x : ℝ) : ℝ := x / sin x
noncomputable def gd (x : ℝ) : ℝ := (sin x - x * cos x) / sin x ^ 2

/-- `h' = hd` where `sin x ≠ 0`. -/
theorem hasDerivAt_hf {x : ℝ} (hx : sin x ≠ 0) : HasDerivAt hf (hd x) x := by
  have hn : HasDerivAt (fun y => y - sin y * cos y)
      (1 - (cos x * cos x + sin x * (-sin x))) x :=
    (hasDerivAt_id x).sub ((hasDerivAt_sin x).mul (hasDerivAt_cos x))
  have hdd : HasDerivAt (fun y => 4 * sin y ^ 2) (4 * ((2 : ℕ) * sin x ^ 1 * cos x)) x :=
    ((hasDerivAt_sin x).pow 2).const_mul 4
  have h4 : (4 * sin x ^ 2) ≠ 0 := by positivity
  show HasDerivAt (fun y => (y - sin y * cos y) / (4 * sin y ^ 2)) (hd x) x
  convert hn.div hdd h4 using 1
  unfold hd
  field_simp
  linear_combination (-2 * sin x) * sin_sq_add_cos_sq x

/-- `g' = gd` where `sin x ≠ 0`. -/
theorem hasDerivAt_gf {x : ℝ} (hx : sin x ≠ 0) : HasDerivAt gf (gd x) x := by
  show HasDerivAt (fun y => y / sin y) (gd x) x
  convert (hasDerivAt_id' x).div (hasDerivAt_sin x) hx using 1
  unfold gd; ring

/-- `g' = 2 sin · h'`. -/
theorem gd_eq {b : ℝ} (hb : sin b ≠ 0) : gd b = 2 * sin b * hd b := by
  unfold gd hd; field_simp

/-- The curvature of the comparison arc: `∂_b K / ∂_b t = sin b / sin a`. -/
theorem curvature_ratio {a b : ℝ} (ha : sin a ≠ 0) (hb : sin b ≠ 0) (hh : hd b ≠ 0) :
    (2 * sin a * gd b) / (4 * sin a ^ 2 * hd b) = sin b / sin a := by
  rw [gd_eq hb]; field_simp; ring

/-- Partial derivative of `t(a,b) = 4 sin² a (h a + h b)` in `a`. -/
noncomputable def ta (a b : ℝ) : ℝ := 8 * sin a * cos a * (hf a + hf b) + 4 * sin a ^ 2 * hd a
/-- Partial derivative of `t` in `b`. -/
noncomputable def tb (a b : ℝ) : ℝ := 4 * sin a ^ 2 * hd b

theorem hasDerivAt_t_a {a b : ℝ} (ha : sin a ≠ 0) :
    HasDerivAt (fun x => 4 * sin x ^ 2 * (hf x + hf b)) (ta a b) a := by
  have h1 : HasDerivAt (fun x => 4 * sin x ^ 2) (4 * ((2 : ℕ) * sin a ^ 1 * cos a)) a :=
    ((hasDerivAt_sin a).pow 2).const_mul 4
  have h2 : HasDerivAt (fun x => hf x + hf b) (hd a) a := by
    simpa using (hasDerivAt_hf ha).add_const (hf b)
  convert h1.mul h2 using 1
  unfold ta; push_cast; ring

theorem hasDerivAt_t_b {a b : ℝ} (hb : sin b ≠ 0) :
    HasDerivAt (fun y => 4 * sin a ^ 2 * (hf a + hf y)) (tb a b) b := by
  have h2 : HasDerivAt (fun y => hf a + hf y) (hd b) b := by
    simpa using (hasDerivAt_hf hb).const_add (hf a)
  convert h2.const_mul (4 * sin a ^ 2) using 1
  unfold tb; ring

/-- `8 cos a h a + 4 sin a h' a = 2 sin a`. -/
theorem key_a {a : ℝ} (ha : sin a ≠ 0) : 8 * cos a * hf a + 4 * sin a * hd a = 2 * sin a := by
  unfold hf hd; field_simp
  linear_combination (-16 * sin a) * sin_sq_add_cos_sq a

/-- Along a level set of `t`: `dK/da = ∂_a K - ∂_b K · ∂_a t / ∂_b t = 2 cos(a+b)`. -/
theorem dK_level {a b : ℝ} (ha : sin a ≠ 0) (hb : sin b ≠ 0) (hh : hd b ≠ 0) :
    2 * cos a * gf b - 2 * sin a * gd b * (ta a b / tb a b) = 2 * cos (a + b) := by
  have hta : ta a b = sin a * (2 * sin a + 8 * cos a * hf b) := by
    have k := key_a ha; unfold ta; linear_combination (sin a) * k
  have e1 : 2 * sin a * gd b * (ta a b / tb a b) = sin b * (2 * sin a + 8 * cos a * hf b) := by
    rw [hta, gd_eq hb]; unfold tb; field_simp; ring
  rw [e1, cos_add]; unfold gf hf; field_simp
  ring

/-- Along a line `a + b = c`: `∂_a t - ∂_b t = 2 sin a sin(a+b)(b - sin b cos b)/sin³ b`. -/
theorem dt_line {a b : ℝ} (ha : sin a ≠ 0) (hb : sin b ≠ 0) :
    ta a b - tb a b = 2 * sin a * sin (a + b) * (b - sin b * cos b) / sin b ^ 3 := by
  have hta : ta a b = sin a * (2 * sin a + 8 * cos a * hf b) := by
    have k := key_a ha; unfold ta; linear_combination (sin a) * k
  rw [hta, sin_add]; unfold tb hf hd; field_simp
  linear_combination (16 * sin b * sin a) * sin_sq_add_cos_sq b

/-- `h a + h (π - a) = π / (4 sin² a)`: on the line `a + b = π`, `t = π`. -/
theorem h_reflect {a : ℝ} (ha : sin a ≠ 0) : hf a + hf (π - a) = π / (4 * sin a ^ 2) := by
  unfold hf; rw [sin_pi_sub, cos_pi_sub]; field_simp; ring

/-- `h` is odd, so `t(a, -a) = 0`. -/
theorem h_neg (x : ℝ) : hf (-x) = -hf x := by
  unfold hf; rw [sin_neg, cos_neg]; ring

/-- Slope of the profile: `d/da [sin(β - a)/sin a] = -sin β / sin² a`. -/
theorem hasDerivAt_slope {β a : ℝ} (ha : sin a ≠ 0) :
    HasDerivAt (fun x => sin (β - x) / sin x) (-sin β / sin a ^ 2) a := by
  have h1 : HasDerivAt (fun x => sin (β - x)) (cos (β - a) * (-1)) a := by
    have := ((hasDerivAt_id a).const_sub β).sin
    simpa using this
  convert h1.div (hasDerivAt_sin a) ha using 1
  rw [show β = (β - a) + a by ring, sin_add]; simp only [add_sub_cancel_right]; field_simp; ring

/-- The inequality behind the end-arc bound `2g/cos² g` (paper, Prop. H, first bullet). -/
theorem poisson_bound (r g : ℝ) :
    1 + r ^ 2 - 2 * r * sin g - (1 - r ^ 2) * (1 - sin g ^ 2) = (sin g - r) ^ 2 + r ^ 2 * cos g ^ 2 := by
  linear_combination (-r ^ 2) * sin_sq_add_cos_sq g

/-- The `r`-derivative of the Poisson kernel `(1-r²)/(1+r²-2r cos x)` has the sign of
`(1+r²) cos x - 2r` (paper, Prop. H, second bullet). -/
theorem hasDerivAt_poisson {x r : ℝ} (hden : 1 + r ^ 2 - 2 * r * cos x ≠ 0) :
    HasDerivAt (fun y => (1 - y ^ 2) / (1 + y ^ 2 - 2 * y * cos x))
      (2 * ((1 + r ^ 2) * cos x - 2 * r) / (1 + r ^ 2 - 2 * r * cos x) ^ 2) r := by
  have hn : HasDerivAt (fun y : ℝ => 1 - y ^ 2) (0 - (2 : ℕ) * r ^ 1 * 1) r :=
    (hasDerivAt_const r 1).sub ((hasDerivAt_id r).pow 2)
  have hd' : HasDerivAt (fun y : ℝ => 1 + y ^ 2 - 2 * y * cos x)
      (0 + (2 : ℕ) * r ^ 1 * 1 - 2 * 1 * cos x) r :=
    ((hasDerivAt_const r 1).add ((hasDerivAt_id r).pow 2)).sub
      (((hasDerivAt_id r).const_mul 2).mul_const (cos x))
  convert hn.div hd' hden using 1
  push_cast; field_simp; ring

end DiskProof
