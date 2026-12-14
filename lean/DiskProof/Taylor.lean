/-
  Taylor bounds for `sin` and `cos` with explicit remainder, used for the certified
  enclosures of the explicit constants of the disk paper (no `native_decide`).
  For `x ≥ 0`:  |sin x - sinT n x| ≤ x^(2n+1)/(2n+1)!,  |cos x - cosT n x| ≤ x^(2n)/(2n)!.
-/
import Mathlib

open Real Finset
open scoped Nat

namespace DiskProof

/-- Integration of a derivative bound from `0`. -/
theorem abs_le_of_deriv_le {f g f' g' : ℝ → ℝ} (hf : ∀ x, HasDerivAt f (f' x) x)
    (hg : ∀ x, HasDerivAt g (g' x) x) (h0 : f 0 = 0) (hg0 : g 0 = 0)
    (hb : ∀ x, 0 ≤ x → |f' x| ≤ g' x) {x : ℝ} (hx : 0 ≤ x) : |f x| ≤ g x := by
  have mono : ∀ (u u' : ℝ → ℝ), (∀ x, HasDerivAt u (u' x) x) → (∀ x, 0 ≤ x → 0 ≤ u' x) →
      MonotoneOn u (Set.Ici 0) := by
    intro u u' hu hu'
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0) (fun x _ => (hu x).continuousAt.continuousWithinAt)
      (fun x _ => (hu x).differentiableAt.differentiableWithinAt) ?_
    intro x hx
    rw [interior_Ici] at hx
    rw [(hu x).deriv]
    exact hu' x (le_of_lt hx)
  have h1 := mono (fun y => g y - f y) (fun y => g' y - f' y) (fun y => (hg y).sub (hf y))
    (fun y hy => by have := hb y hy; linarith [neg_abs_le (f' y), le_abs_self (f' y)])
  have h2 := mono (fun y => g y + f y) (fun y => g' y + f' y) (fun y => (hg y).add (hf y))
    (fun y hy => by have := hb y hy; linarith [neg_abs_le (f' y), le_abs_self (f' y)])
  have a1 := h1 (Set.mem_Ici.2 le_rfl) (Set.mem_Ici.2 hx) hx
  have a2 := h2 (Set.mem_Ici.2 le_rfl) (Set.mem_Ici.2 hx) hx
  simp only [h0, hg0] at a1 a2
  rw [abs_le]; constructor <;> linarith

noncomputable def sinT (n : ℕ) (x : ℝ) : ℝ := ∑ k ∈ range n, (-1 : ℝ) ^ k * x ^ (2 * k + 1) / ((2 * k + 1)! : ℝ)
noncomputable def cosT (n : ℕ) (x : ℝ) : ℝ := ∑ k ∈ range n, (-1 : ℝ) ^ k * x ^ (2 * k) / ((2 * k)! : ℝ)

theorem hasDerivAt_sinT (n : ℕ) (x : ℝ) : HasDerivAt (sinT n) (cosT n x) x := by
  unfold sinT cosT
  have := HasDerivAt.fun_sum (u := range n) (A := fun k y => (-1 : ℝ) ^ k * y ^ (2 * k + 1) / ((2 * k + 1)! : ℝ))
    (A' := fun k => (-1 : ℝ) ^ k * x ^ (2 * k) / ((2 * k)! : ℝ)) (x := x) (fun k _ => by
      have h := ((hasDerivAt_pow (2 * k + 1) x).const_mul ((-1 : ℝ) ^ k)).div_const ((2 * k + 1)! : ℝ)
      convert h using 1
      rw [Nat.factorial_succ]; push_cast
      have : ((2 * k)! : ℝ) ≠ 0 := by positivity
      field_simp)
  convert this using 1

theorem hasDerivAt_cosT (n : ℕ) (x : ℝ) : HasDerivAt (cosT (n + 1)) (- sinT n x) x := by
  have hc : cosT (n + 1) = fun y => ∑ k ∈ range (n + 1), (-1 : ℝ) ^ k * y ^ (2 * k) / ((2 * k)! : ℝ) := rfl
  rw [hc]
  have := HasDerivAt.fun_sum (u := range (n + 1)) (A := fun k y => (-1 : ℝ) ^ k * y ^ (2 * k) / ((2 * k)! : ℝ))
    (A' := fun k => (-1 : ℝ) ^ k * ((2 * k : ℕ) * x ^ (2 * k - 1)) / ((2 * k)! : ℝ)) (x := x) (fun k _ => by
      have h := ((hasDerivAt_pow (2 * k) x).const_mul ((-1 : ℝ) ^ k)).div_const ((2 * k)! : ℝ)
      convert h using 1)
  convert this using 1
  rw [Finset.sum_range_succ']
  simp only [sinT]
  have : ∀ k ∈ range n, (-1 : ℝ) ^ (k + 1) * ((2 * (k + 1) : ℕ) * x ^ (2 * (k + 1) - 1)) / ((2 * (k + 1))! : ℝ)
      = -((-1 : ℝ) ^ k * x ^ (2 * k + 1) / ((2 * k + 1)! : ℝ)) := by
    intro k _
    have e1 : 2 * (k + 1) - 1 = 2 * k + 1 := by omega
    have e2 : (2 * (k + 1))! = (2 * k + 2) * (2 * k + 1)! := by
      rw [show 2 * (k + 1) = (2 * k + 1) + 1 by ring, Nat.factorial_succ]
    rw [e1, e2]; push_cast
    have : ((2 * k + 1)! : ℝ) ≠ 0 := by positivity
    field_simp; ring
  rw [Finset.sum_congr rfl this, Finset.sum_neg_distrib]
  simp

theorem sinT_zero (n : ℕ) : sinT n 0 = 0 := by
  unfold sinT; apply Finset.sum_eq_zero; intro k _; simp

theorem cosT_zero (n : ℕ) : cosT (n + 1) 0 = 1 := by
  unfold cosT; rw [Finset.sum_range_succ']
  simp only [mul_zero, pow_zero, Nat.factorial_zero, Nat.cast_one, mul_one, div_one]
  rw [Finset.sum_eq_zero]; · simp
  intro k _; simp

theorem hasDerivAt_powdiv (m : ℕ) (x : ℝ) :
    HasDerivAt (fun y : ℝ => y ^ (m + 1) / ((m + 1)! : ℝ)) (x ^ m / (m ! : ℝ)) x := by
  have h := (hasDerivAt_pow (m + 1) x).div_const ((m + 1)! : ℝ)
  convert h using 1
  rw [Nat.factorial_succ]; push_cast
  have : (m ! : ℝ) ≠ 0 := by positivity
  field_simp

theorem sin_taylor_aux : ∀ n : ℕ, ∀ x : ℝ, 0 ≤ x →
    |sin x - sinT n x| ≤ x ^ (2 * n + 1) / ((2 * n + 1)! : ℝ) := by
  intro n
  induction n with
  | zero =>
    intro x hx
    have := abs_le_of_deriv_le (f := fun y => sin y - sinT 0 y) (g := fun y => y ^ 1 / ((1 : ℕ)! : ℝ))
      (f' := fun y => cos y - cosT 0 y) (g' := fun _ => 1)
      (fun y => (hasDerivAt_sin y).sub (hasDerivAt_sinT 0 y))
      (by simpa using hasDerivAt_powdiv 0)
      (by simp [sinT]) (by simp)
      (fun y _ => by simp [cosT, abs_cos_le_one]) hx
    simpa using this
  | succ n ih =>
    intro x hx
    have hC : ∀ y, 0 ≤ y → |cos y - cosT (n + 1) y| ≤ y ^ (2 * n + 2) / ((2 * n + 2)! : ℝ) := by
      intro y hy
      have := abs_le_of_deriv_le (f := fun z => cos z - cosT (n + 1) z) (g := fun z => z ^ (2 * n + 2) / ((2 * n + 2)! : ℝ))
        (f' := fun z => -sin z + sinT n z) (g' := fun z => z ^ (2 * n + 1) / ((2 * n + 1)! : ℝ))
        (fun z => ((hasDerivAt_cos z).sub (hasDerivAt_cosT n z)).congr_deriv (by ring))
        (fun z => hasDerivAt_powdiv (2 * n + 1) z)
        (by simp [cosT_zero]) (by simp)
        (fun z hz => by
          have := ih z hz
          rw [show -sin z + sinT n z = -(sin z - sinT n z) by ring, abs_neg]; exact this) hy
      exact this
    have := abs_le_of_deriv_le (f := fun z => sin z - sinT (n + 1) z) (g := fun z => z ^ (2 * (n + 1) + 1) / ((2 * (n + 1) + 1)! : ℝ))
        (f' := fun z => cos z - cosT (n + 1) z) (g' := fun z => z ^ (2 * n + 2) / ((2 * n + 2)! : ℝ))
        (fun z => (hasDerivAt_sin z).sub (hasDerivAt_sinT (n + 1) z))
        (fun z => hasDerivAt_powdiv (2 * n + 2) z)
        (by simp [sinT_zero]) (by simp)
        (fun z hz => hC z hz) hx
    exact this

theorem cos_taylor_aux (n : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    |cos x - cosT (n + 1) x| ≤ x ^ (2 * n + 2) / ((2 * n + 2)! : ℝ) := by
  have := abs_le_of_deriv_le (f := fun z => cos z - cosT (n + 1) z) (g := fun z => z ^ (2 * n + 2) / ((2 * n + 2)! : ℝ))
    (f' := fun z => -sin z + sinT n z) (g' := fun z => z ^ (2 * n + 1) / ((2 * n + 1)! : ℝ))
    (fun z => ((hasDerivAt_cos z).sub (hasDerivAt_cosT n z)).congr_deriv (by ring))
    (fun z => hasDerivAt_powdiv (2 * n + 1) z)
    (by simp [cosT_zero]) (by simp)
    (fun z hz => by
      have := sin_taylor_aux n z hz
      rw [show -sin z + sinT n z = -(sin z - sinT n z) by ring, abs_neg]; exact this) hx
  exact this

end DiskProof
