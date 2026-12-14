/-
  Section 8, Stage A and Stage C: the algebra behind the stray-area budget and the merging argument.
  The geometric inputs (cell perimeters from the torus isoperimetric inequality, Theorem 8.1)
  appear as explicit hypotheses of the theorems below, never as axioms.
-/
import SqProof.Bounds

open Real Finset

namespace SqProof

/-- Concavity of `√` along a chord. -/
lemma sqrt_chord {x y l : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hl0 : 0 ≤ l) (hl1 : l ≤ 1) :
    (1 - l) * √x + l * √y ≤ √((1 - l) * x + l * y) := by
  have hsx := Real.sq_sqrt hx; have hsy := Real.sq_sqrt hy
  have h1 := Real.sqrt_nonneg x; have h2 := Real.sqrt_nonneg y
  have key : ((1 - l) * √x + l * √y) ^ 2 ≤ (1 - l) * x + l * y := by
    nlinarith [mul_nonneg (mul_nonneg hl0 (sub_nonneg.mpr hl1)) (sq_nonneg (√x - √y))]
  exact le_trans (le_abs_self _) (Real.abs_le_sqrt key)

/-- The slope `k = 4√2 - 4`, so that `c = √π · k`. -/
noncomputable def kS : ℝ := 4 * √2 - 4

lemma cS_eq : cS = √π * kS := by unfold cS kS; ring

/-- First branch: `√(1/4 - s) + √s - 1/2 ≥ k s` for `0 ≤ s ≤ 1/8`. -/
lemma branch_one (s : ℝ) (h0 : 0 ≤ s) (h1 : s ≤ 1 / 8) :
    kS * s ≤ √(1 / 4 - s) + √s - 1 / 2 := by
  have e1 : 1 / 4 - s = (1 - 8 * s) * (1 / 4) + (8 * s) * (1 / 8) := by ring
  have e2 : s = (1 - 8 * s) * 0 + (8 * s) * (1 / 8) := by ring
  have c1 := sqrt_chord (x := 1 / 4) (y := 1 / 8) (l := 8 * s) (by norm_num) (by norm_num)
    (by linarith) (by linarith)
  have c2 := sqrt_chord (x := 0) (y := 1 / 8) (l := 8 * s) (by norm_num) (by norm_num)
    (by linarith) (by linarith)
  rw [← e1] at c1; rw [← e2] at c2
  have q : √(1 / 4 : ℝ) = 1 / 2 := by
    rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have e : √(1 / 8 : ℝ) = √2 / 4 := by
    rw [show (1 / 8 : ℝ) = 2 / 4 ^ 2 by norm_num, Real.sqrt_div' _ (by norm_num : (0:ℝ) ≤ 4 ^ 2),
      Real.sqrt_sq (by norm_num)]
  rw [q, e] at c1; rw [e, Real.sqrt_zero] at c2
  unfold kS; nlinarith

/-- Second branch: `1/(4√(1/4 - s)) - 1/2 ≥ k s` for `1/8 ≤ s < 1/4`. -/
lemma branch_two (s : ℝ) (h0 : 1 / 8 ≤ s) (h1 : s < 1 / 4) :
    kS * s ≤ 1 / (4 * √(1 / 4 - s)) - 1 / 2 := by
  set t := √(1 / 4 - s) with ht
  have tpos : 0 < t := Real.sqrt_pos.mpr (by linarith)
  have tsq : t ^ 2 = 1 / 4 - s := Real.sq_sqrt (by linarith)
  have s2 := sq_sqrt2
  have s2pos : 0 < √2 := by positivity
  have t0 : t ≤ √2 / 4 := by
    have : t ^ 2 ≤ (√2 / 4) ^ 2 := by nlinarith
    nlinarith [sq_nonneg (t - √2 / 4), sq_nonneg (t + √2 / 4)]
  have hs : s = 1 / 4 - t ^ 2 := by linarith
  rw [hs, le_sub_iff_add_le, le_div_iff₀ (by positivity)]
  unfold kS
  have hk : 4 * √2 - 4 < 2 := by nlinarith [sqrt2_lt]
  have hk' : 0 < 4 * √2 - 4 := by nlinarith [sqrt2_gt]
  -- p(t) = (t - t0) (4k(t² + t t0 + t0²) - (2 + k)) ≥ 0 for 0 < t ≤ t0
  have f1 : 0 ≤ √2 / 4 - t := by linarith
  have f2 : 0 ≤ (2 + (4 * √2 - 4)) - 4 * (4 * √2 - 4) * (t ^ 2 + t * (√2 / 4) + (√2 / 4) ^ 2) := by
    have : t ^ 2 + t * (√2 / 4) + (√2 / 4) ^ 2 ≤ 3 * (√2 / 4) ^ 2 := by nlinarith
    nlinarith
  nlinarith [mul_nonneg f1 f2]

/-- The function `h` of Section 8, Stage A. -/
noncomputable def hS (s : ℝ) : ℝ :=
  √π * max (if s ≤ 1 / 8 then √(1 / 4 - s) + √s else 0) (1 / (4 * √(1 / 4 - s))) - √π / 2

/-- `h(s) ≥ c s` on `[0, 1/4)`. -/
theorem hS_ge (s : ℝ) (h0 : 0 ≤ s) (h1 : s < 1 / 4) : cS * s ≤ hS s := by
  unfold hS; rw [cS_eq]
  have pi0 : 0 < √π := Real.sqrt_pos.mpr pi_pos
  by_cases hs : s ≤ 1 / 8
  · have := branch_one s h0 hs
    simp only [hs, ite_true]
    have hm := le_max_left (√(1 / 4 - s) + √s) (1 / (4 * √(1 / 4 - s)))
    nlinarith [mul_le_mul_of_nonneg_left hm pi0.le]
  · push Not at hs
    have := branch_two s hs.le h1
    simp only [not_le.mpr hs, ite_false]
    have hm := le_max_right (0 : ℝ) (1 / (4 * √(1 / 4 - s)))
    nlinarith [mul_le_mul_of_nonneg_left hm pi0.le]

/-- Sum of square roots dominates the square root of the sum. -/
lemma sqrt_sum_le {ι : Type*} (S : Finset ι) (b : ι → ℝ) (hb : ∀ i ∈ S, 0 ≤ b i) :
    √(∑ i ∈ S, b i) ≤ ∑ i ∈ S, √(b i) := by
  have h0 : 0 ≤ ∑ i ∈ S, √(b i) := sum_nonneg fun i _ => Real.sqrt_nonneg _
  rw [Real.sqrt_le_left h0]
  calc ∑ i ∈ S, b i = ∑ i ∈ S, √(b i) ^ 2 := sum_congr rfl fun i hi => (Real.sq_sqrt (hb i hi)).symm
    _ ≤ (∑ i ∈ S, √(b i)) ^ 2 := sum_sq_le_sq_sum_of_nonneg fun i _ => Real.sqrt_nonneg _

/-- If every `b i ≤ M` then `∑ √(b i) ≥ (∑ b i)/√M`. -/
lemma sum_div_sqrt_le {ι : Type*} (S : Finset ι) (b : ι → ℝ) (M : ℝ) (hM : 0 < M)
    (hb : ∀ i ∈ S, 0 ≤ b i) (hbM : ∀ i ∈ S, b i ≤ M) :
    (∑ i ∈ S, b i) / √M ≤ ∑ i ∈ S, √(b i) := by
  have hsM : 0 < √M := Real.sqrt_pos.mpr hM
  rw [div_le_iff₀ hsM, sum_mul]
  apply sum_le_sum; intro i hi
  have := Real.sq_sqrt (hb i hi)
  have h1 : √(b i) ≤ √M := Real.sqrt_le_sqrt (hbM i hi)
  nlinarith [Real.sqrt_nonneg (b i)]

/-- Section 8, Stage A, for one region: if its main cell has area `1/4 - s` and its stray cells
  (areas `b i`, each at most the main cell) add up to `s`, then the sum of the cell bounds
  `√π √(area)` is at least `√π/2 + h(s)`. -/
theorem region_bound {ι : Type*} (S : Finset ι) (b : ι → ℝ) (s : ℝ) (hs1 : s < 1 / 4)
    (hb : ∀ i ∈ S, 0 ≤ b i) (hbM : ∀ i ∈ S, b i ≤ 1 / 4 - s) (hsum : ∑ i ∈ S, b i = s) :
    √π / 2 + hS s ≤ √π * √(1 / 4 - s) + √π * ∑ i ∈ S, √(b i) := by
  unfold hS
  have pi0 : 0 < √π := Real.sqrt_pos.mpr pi_pos
  have A1 := sqrt_sum_le S b hb; rw [hsum] at A1
  have A2 := sum_div_sqrt_le S b (1 / 4 - s) (by linarith) hb hbM; rw [hsum] at A2
  have tpos : 0 < √(1 / 4 - s) := Real.sqrt_pos.mpr (by linarith)
  have B2 : 1 / (4 * √(1 / 4 - s)) ≤ √(1 / 4 - s) + ∑ i ∈ S, √(b i) := by
    have : 1 / (4 * √(1 / 4 - s)) = √(1 / 4 - s) + s / √(1 / 4 - s) := by
      have hsq := Real.sq_sqrt (show (0:ℝ) ≤ 1 / 4 - s by linarith)
      have tpos' := tpos
      generalize √(1 / 4 - s) = t at hsq tpos' ⊢
      field_simp
      linarith
    linarith
  have Bmax : max (if s ≤ 1 / 8 then √(1 / 4 - s) + √s else 0) (1 / (4 * √(1 / 4 - s)))
      ≤ √(1 / 4 - s) + ∑ i ∈ S, √(b i) := by
    apply max_le _ B2
    split_ifs
    · linarith
    · have := sum_nonneg (s := S) fun i _ => Real.sqrt_nonneg (b i); linarith
  nlinarith [mul_le_mul_of_nonneg_left Bmax pi0.le]

/-- Section 8, Stage A, summed: if `2L ≥ ∑ (√π/2 + h(s_i))` over the four regions and `L ≤ P0`,
  then the total stray area is below `0.13835`. -/
theorem stray_area_small (L : ℝ) (s : Fin 4 → ℝ) (hs0 : ∀ i, 0 ≤ s i) (hs1 : ∀ i, s i < 1 / 4)
    (hL : ∑ i, (√π / 2 + hS (s i)) ≤ 2 * L) (hLP : L ≤ P0) : ∑ i, s i < 0.13835 := by
  have hc := cS_pos
  have h1 : cS * ∑ i, s i ≤ ∑ i, hS (s i) := by
    rw [mul_sum]; exact sum_le_sum fun i _ => hS_ge (s i) (hs0 i) (hs1 i)
  have h2 : ∑ i, (√π / 2 + hS (s i)) = 2 * √π + ∑ i, hS (s i) := by
    rw [sum_add_distrib]; simp [Fin.sum_univ_four]; ring
  have h3 : cS * ∑ i, s i ≤ 2 * P0 - 2 * √π := by linarith
  have h4 := stray_budget
  rw [div_lt_iff₀ hc] at h4
  nlinarith

/-- Section 8, Stage C: if the merged split satisfies Theorem 8.1, merging saves at least
  `√(π b_k)/3` per move, every moved area is in `(0, 0.13835]`, and at least one move happened,
  then the original length exceeds `P0`. -/
theorem merging_contradiction {m : ℕ} (hm : 0 < m) (L Lf D : ℝ) (b ℓ : Fin m → ℝ)
    (hL : L = Lf + ∑ k, ℓ k) (hLf : P0 - 0.79 * D ≤ Lf) (hD : D ≤ 2 * ∑ k, b k)
    (hℓ : ∀ k, √(π * b k) / 3 ≤ ℓ k) (hb0 : ∀ k, 0 < b k) (hb1 : ∀ k, b k ≤ 0.13835) :
    P0 < L := by
  have hgain : ∀ k, 1.58 * b k < ℓ k := fun k => lt_of_lt_of_le (merge_gain (b k) (hb0 k) (hb1 k)) (hℓ k)
  have hsum : ∑ k, 1.58 * b k < ∑ k, ℓ k := by
    apply sum_lt_sum_of_nonempty
    · exact ⟨⟨0, hm⟩, mem_univ _⟩
    · intro k _; exact hgain k
  rw [← mul_sum] at hsum
  linarith

/-- Section 8, Stage B: the area changes after merging. Region `i` loses stray area `s i ≥ 0` and
  gains `g i ≥ 0`, and the stray cells that change hands add up to the same total on both sides.
  Then every `|δ_i| = |g_i - s_i|` is at most the total stray area `A_S`, and `∑ |δ_i| ≤ 2 A_S`. -/
theorem delta_bounds (g s : Fin 4 → ℝ) (hg : ∀ i, 0 ≤ g i) (hs : ∀ i, 0 ≤ s i)
    (hsum : ∑ i, g i = ∑ i, s i) :
    (∀ i, |g i - s i| ≤ ∑ j, s j) ∧ ∑ i, |g i - s i| ≤ 2 * ∑ j, s j := by
  constructor
  · intro i
    have hgi : g i ≤ ∑ j, g j := single_le_sum (fun j _ => hg j) (mem_univ i)
    have hsi : s i ≤ ∑ j, s j := single_le_sum (fun j _ => hs j) (mem_univ i)
    rw [abs_le]; constructor <;> linarith [hg i, hs i]
  · calc ∑ i, |g i - s i| ≤ ∑ i, (g i + s i) :=
          sum_le_sum fun i _ => by rw [abs_le]; constructor <;> linarith [hg i, hs i]
      _ = 2 * ∑ j, s j := by rw [sum_add_distrib, hsum]; ring

end SqProof
