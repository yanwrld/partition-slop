/-
  Section 11 of `papers/square3.tex` (`sec:conn`, Proposition `prop:conn`): the arithmetic layers of
  "regions of a minimizer are connected".

  Geometric inputs, kept as explicit hypotheses of the theorems below and never as axioms:
  * Lemma H (`lem:H`, Howards–Hutchings–Morgan): every cell of area `b` has perimeter at least
    `I b = min (√(π b)) 1`; this enters as the hypotheses on `ℓ k`, `P` and `b`;
  * `eq:2L`: `2 L ≥ ∑ P(R_i)`;
  * Theorem alpha (computer-assisted): `L̂ ≥ Lstar - 1.4 ∑ |δ_i|`.
-/
import Sq3Proof.Constants

open Real Finset

namespace Sq3Proof

/-! ### Elementary lemmas -/

/-- Concavity of `√` along a chord. -/
lemma conn_sqrt_chord {x y l : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hl0 : 0 ≤ l) (hl1 : l ≤ 1) :
    (1 - l) * √x + l * √y ≤ √((1 - l) * x + l * y) := by
  have hsx := Real.sq_sqrt hx; have hsy := Real.sq_sqrt hy
  have h1 := Real.sqrt_nonneg x; have h2 := Real.sqrt_nonneg y
  have key : ((1 - l) * √x + l * √y) ^ 2 ≤ (1 - l) * x + l * y := by
    nlinarith [mul_nonneg (mul_nonneg hl0 (sub_nonneg.mpr hl1)) (sq_nonneg (√x - √y))]
  exact le_trans (le_abs_self _) (Real.abs_le_sqrt key)

/-- Sum of square roots dominates the square root of the sum. -/
lemma conn_sqrt_sum_le {ι : Type*} (S : Finset ι) (b : ι → ℝ) (hb : ∀ i ∈ S, 0 ≤ b i) :
    √(∑ i ∈ S, b i) ≤ ∑ i ∈ S, √(b i) := by
  have h0 : 0 ≤ ∑ i ∈ S, √(b i) := sum_nonneg fun i _ => Real.sqrt_nonneg _
  rw [Real.sqrt_le_left h0]
  calc ∑ i ∈ S, b i = ∑ i ∈ S, √(b i) ^ 2 := sum_congr rfl fun i hi => (Real.sq_sqrt (hb i hi)).symm
    _ ≤ (∑ i ∈ S, √(b i)) ^ 2 := sum_sq_le_sq_sum_of_nonneg fun i _ => Real.sqrt_nonneg _

/-! ### The function `I` of Lemma H -/

/-- `I(b) = min(√(π b), 1)`, the isoperimetric lower bound for a cell of area `b` (`lem:H`). -/
noncomputable def Iw (b : ℝ) : ℝ := min (√(π * b)) 1

lemma Iw_nonneg (b : ℝ) : 0 ≤ Iw b := le_min (Real.sqrt_nonneg _) zero_le_one
lemma Iw_le_one (b : ℝ) : Iw b ≤ 1 := min_le_right _ _
lemma Iw_zero : Iw 0 = 0 := by simp [Iw]

/-- `I` is concave on `[0, ∞)` (chord form). -/
lemma Iw_chord {x y l : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hl0 : 0 ≤ l) (hl1 : l ≤ 1) :
    (1 - l) * Iw x + l * Iw y ≤ Iw ((1 - l) * x + l * y) := by
  have hc := conn_sqrt_chord (x := π * x) (y := π * y) (l := l) (by positivity) (by positivity) hl0 hl1
  have e : (1 - l) * (π * x) + l * (π * y) = π * ((1 - l) * x + l * y) := by ring
  rw [e] at hc
  have h1l : 0 ≤ 1 - l := sub_nonneg.mpr hl1
  unfold Iw
  apply le_min
  · have a1 := mul_le_mul_of_nonneg_left (min_le_left (√(π * x)) 1) h1l
    have a2 := mul_le_mul_of_nonneg_left (min_le_left (√(π * y)) 1) hl0
    linarith
  · have a1 := mul_le_mul_of_nonneg_left (min_le_right (√(π * x)) 1) h1l
    have a2 := mul_le_mul_of_nonneg_left (min_le_right (√(π * y)) 1) hl0
    linarith

/-- Subadditivity: `∑ I(b_k) ≥ I(∑ b_k)` for `b_k ≥ 0` (concavity and `I(0) = 0`). -/
theorem Iw_sum_ge {ι : Type*} (S : Finset ι) (b : ι → ℝ) (hb : ∀ i ∈ S, 0 ≤ b i) :
    Iw (∑ i ∈ S, b i) ≤ ∑ i ∈ S, Iw (b i) := by
  by_cases h : ∃ i ∈ S, 1 ≤ √(π * b i)
  · obtain ⟨i, hi, hi1⟩ := h
    have e : Iw (b i) = 1 := min_eq_right hi1
    have : Iw (b i) ≤ ∑ j ∈ S, Iw (b j) :=
      single_le_sum (fun j _ => Iw_nonneg (b j)) hi
    linarith [Iw_le_one (∑ i ∈ S, b i)]
  · push Not at h
    have e : ∑ i ∈ S, Iw (b i) = ∑ i ∈ S, √(π * b i) :=
      sum_congr rfl fun i hi => min_eq_left (h i hi).le
    rw [e]
    have := conn_sqrt_sum_le S (fun i => π * b i) (fun i hi => mul_nonneg pi_pos.le (hb i hi))
    rw [← mul_sum] at this
    exact le_trans (min_le_left _ _) this

/-- `I(b) ≥ b I(m)/m` for `0 ≤ b ≤ m` (concavity and `I(0) = 0`), in multiplied-out form. -/
theorem Iw_ratio {b m : ℝ} (hb : 0 ≤ b) (hbm : b ≤ m) (hm : 0 < m) :
    b * Iw m ≤ Iw b * m := by
  have hu2 : √(π * b) ^ 2 = π * b := Real.sq_sqrt (by positivity)
  have hv2 : √(π * m) ^ 2 = π * m := Real.sq_sqrt (by positivity)
  have hu0 : 0 ≤ √(π * b) := Real.sqrt_nonneg _
  have huv : √(π * b) ≤ √(π * m) := Real.sqrt_le_sqrt (by nlinarith [pi_pos])
  set u := √(π * b) with hu
  set v := √(π * m) with hv
  unfold Iw
  rw [← hu, ← hv]
  by_cases hv1 : v ≤ 1
  · rw [min_eq_left hv1, min_eq_left (huv.trans hv1)]
    have : π * (b * v) ≤ π * (u * m) := by
      have e1 : π * (b * v) = u ^ 2 * v := by rw [hu2]; ring
      have e2 : π * (u * m) = u * v ^ 2 := by rw [hv2]; ring
      rw [e1, e2]
      nlinarith [mul_nonneg (mul_nonneg hu0 (hu0.trans huv)) (sub_nonneg.2 huv)]
    exact le_of_mul_le_mul_left this pi_pos
  · push Not at hv1
    rw [min_eq_right hv1.le, mul_one]
    by_cases hu1 : u ≤ 1
    · rw [min_eq_left hu1]
      have : π * b ≤ π * (u * m) := by
        have e2 : π * (u * m) = u * v ^ 2 := by rw [hv2]; ring
        rw [e2, ← hu2]
        nlinarith [mul_nonneg hu0 (sub_nonneg.2 (show u ≤ v ^ 2 by nlinarith))]
      exact le_of_mul_le_mul_left this pi_pos
    · push Not at hu1
      rw [min_eq_right hu1.le, one_mul]; exact hbm

/-! ### Step 1: the function `Γ` and the stray-area budget -/

/-- The slope `c = 6 (2 √(π/6) - 1) ≈ 2.683215` of `sec:step1`. -/
noncomputable def cC : ℝ := 6 * (2 * √(π / 6) - 1)

/-- `Γ(s) = I(1/3 - s) + max (I s, s I(1/3 - s)/(1/3 - s)) - 1` (`sec:step1`). -/
noncomputable def Gam (s : ℝ) : ℝ :=
  Iw (1 / 3 - s) + max (Iw s) (s * Iw (1 / 3 - s) / (1 / 3 - s)) - 1

lemma Iw_third : Iw (1 / 3) = 1 := by
  unfold Iw; apply min_eq_right
  rw [Real.one_le_sqrt]; nlinarith [pi_gt_three]

lemma Iw_of_le_sixth {m : ℝ} (h0 : 0 ≤ m) (h : m ≤ 1 / 6) : Iw m = √π * √m := by
  unfold Iw
  rw [← Real.sqrt_mul pi_pos.le]
  apply min_eq_left
  apply Real.sqrt_le_one.mpr
  nlinarith [pi_lt_d2]

lemma Iw_sixth : Iw (1 / 6) = √(π / 6) := by
  unfold Iw
  rw [show π * (1 / 6) = π / 6 by ring]
  apply min_eq_left
  apply Real.sqrt_le_one.mpr
  nlinarith [pi_lt_d2]

/-- First branch: `I(1/3 - s) + I(s) - 1 ≥ c s` on `[0, 1/6]`, by concavity (chord from `0` to `1/6`). -/
lemma branch_one_c (s : ℝ) (h0 : 0 ≤ s) (h1 : s ≤ 1 / 6) :
    cC * s ≤ Iw (1 / 3 - s) + Iw s - 1 := by
  have c1 := Iw_chord (x := 1 / 3) (y := 1 / 6) (l := 6 * s) (by norm_num) (by norm_num)
    (by linarith) (by linarith)
  have c2 := Iw_chord (x := 0) (y := 1 / 6) (l := 6 * s) (by norm_num) (by norm_num)
    (by linarith) (by linarith)
  rw [show (1 - 6 * s) * (1 / 3) + 6 * s * (1 / 6) = 1 / 3 - s by ring] at c1
  rw [show (1 - 6 * s) * 0 + 6 * s * (1 / 6) = s by ring, Iw_zero] at c2
  rw [Iw_third, Iw_sixth] at c1
  rw [Iw_sixth] at c2
  unfold cC
  nlinarith

/-- Polynomial core of the second branch: with `T = 1/√6`, `c = 12 q T - 6` and `0 < t ≤ T`,
  `3 t (c (1/3 - t²) + 1) ≤ q`. -/
lemma poly_core (q T t : ℝ) (hq : 1.7 < q) (hq2 : q < 1.8) (hT : T ^ 2 = 1 / 6) (hT0 : 0 < T)
    (ht0 : 0 < t) (htT : t ≤ T) :
    3 * t * ((12 * q * T - 6) * (1 / 3 - t ^ 2) + 1) ≤ q := by
  have hT1 : T < 0.5 := by nlinarith
  have hc6 : 12 * q * T - 6 ≤ 6 := by nlinarith
  set c := 12 * q * T - 6 with hc
  have f1 : 0 ≤ T - t := by linarith
  have f2 : 0 ≤ (3 + c) - 3 * c * (t ^ 2 + T * t + T ^ 2) := by
    have hT2 : 0.4 < T := by nlinarith
    have hcpos : 0 ≤ c := by nlinarith
    have hs : t ^ 2 + T * t + T ^ 2 ≤ 1 / 2 := by nlinarith
    nlinarith
  have key : q - 3 * t * (c * (1 / 3 - t ^ 2) + 1) = (T - t) * ((3 + c) - 3 * c * (t ^ 2 + T * t + T ^ 2)) := by
    rw [hc]
    linear_combination (6 * (q * (6 * T ^ 2 - 1) - 3 * T)) * hT
  nlinarith [mul_nonneg f1 f2]


lemma sqrtpi_bounds : 1.7 < √π ∧ √π < 1.8 := by
  constructor
  · rw [Real.lt_sqrt (by norm_num)]; nlinarith [pi_gt_three]
  · rw [Real.sqrt_lt' (by norm_num)]; nlinarith [pi_lt_d2]

lemma cC_eq : cC = 12 * √π * √(1 / 6) - 6 := by
  unfold cC
  rw [show π / 6 = π * (1 / 6) by ring, Real.sqrt_mul pi_pos.le]; ring

/-- Second branch: on `[1/6, 1/3)`, `I(m) + s I(m)/m - 1 ≥ c s` with `m = 1/3 - s`; here the main cell
  has area `m ≤ 1/6 < 1/π`, so `I(m) = √(π m)` and the expression is `√π/(3√m) - 1`. -/
lemma branch_two_c (s : ℝ) (h0 : 1 / 6 ≤ s) (h1 : s < 1 / 3) :
    cC * s ≤ Iw (1 / 3 - s) + s * Iw (1 / 3 - s) / (1 / 3 - s) - 1 := by
  have hm : 0 < 1 / 3 - s := by linarith
  set t := √(1 / 3 - s) with ht
  have tpos : 0 < t := Real.sqrt_pos.mpr hm
  have tsq : t ^ 2 = 1 / 3 - s := Real.sq_sqrt hm.le
  have hI : Iw (1 / 3 - s) = √π * t := Iw_of_le_sixth hm.le (by linarith)
  have hT : √(1 / 6 : ℝ) ^ 2 = 1 / 6 := Real.sq_sqrt (by norm_num)
  have hT0 : 0 < √(1 / 6 : ℝ) := Real.sqrt_pos.mpr (by norm_num)
  have htT : t ≤ √(1 / 6 : ℝ) := Real.sqrt_le_sqrt (by linarith)
  obtain ⟨hq1, hq2⟩ := sqrtpi_bounds
  have core := poly_core (√π) (√(1 / 6)) t hq1 hq2 hT hT0 tpos htT
  rw [← cC_eq] at core
  rw [hI, ← tsq]
  have hs : s = 1 / 3 - t ^ 2 := by linarith
  have e : √π * t + s * (√π * t) / t ^ 2 = √π / (3 * t) := by
    rw [hs]; field_simp; ring
  rw [e, le_sub_iff_add_le, le_div_iff₀ (by positivity)]
  rw [hs]
  nlinarith


/-- `Γ(s) ≥ c s` on `[0, 1/3)` (`sec:step1`, the claim after the definition of `Γ`). -/
theorem Gam_ge (s : ℝ) (h0 : 0 ≤ s) (h1 : s < 1 / 3) : cC * s ≤ Gam s := by
  unfold Gam
  by_cases hs : s ≤ 1 / 6
  · have := branch_one_c s h0 hs
    have := le_max_left (Iw s) (s * Iw (1 / 3 - s) / (1 / 3 - s))
    linarith
  · push Not at hs
    have := branch_two_c s hs.le h1
    have := le_max_right (Iw s) (s * Iw (1 / 3 - s) / (1 / 3 - s))
    linarith

/-- `sec:step1`, one region: if the main cell has area `m = 1/3 - s` and the stray cells have areas
  `b k ≤ m` adding up to `s`, then `I(m) + ∑ I(b k) ≥ 1 + Γ(s)`.  (Lemma H gives
  `P(R_i) ≥ I(m) + ∑ I(b_k)`; that is the hypothesis `hP`.) -/
theorem region_perimeter_bound {ι : Type*} (S : Finset ι) (b : ι → ℝ) (s P : ℝ) (hs1 : s < 1 / 3)
    (hb : ∀ i ∈ S, 0 ≤ b i) (hbM : ∀ i ∈ S, b i ≤ 1 / 3 - s) (hsum : ∑ i ∈ S, b i = s)
    (hP : Iw (1 / 3 - s) + ∑ i ∈ S, Iw (b i) ≤ P) : 1 + Gam s ≤ P := by
  have hm : 0 < 1 / 3 - s := by linarith
  have A1 := Iw_sum_ge S b hb; rw [hsum] at A1
  have A2 : s * Iw (1 / 3 - s) / (1 / 3 - s) ≤ ∑ i ∈ S, Iw (b i) := by
    rw [div_le_iff₀ hm]
    calc s * Iw (1 / 3 - s) = ∑ i ∈ S, b i * Iw (1 / 3 - s) := by rw [← sum_mul, hsum]
      _ ≤ ∑ i ∈ S, Iw (b i) * (1 / 3 - s) :=
          sum_le_sum fun i hi => Iw_ratio (hb i hi) (hbM i hi) hm
      _ = (∑ i ∈ S, Iw (b i)) * (1 / 3 - s) := by rw [sum_mul]
  have := max_le A1 A2
  unfold Gam
  linarith

lemma cC_bounds : 2.683213 < cC ∧ cC < 2.68333 := by
  rw [cC]
  have h1 : (0.7236011 : ℝ) < √(π / 6) := by
    rw [Real.lt_sqrt (by norm_num)]; nlinarith [pi_gt_d20]
  have h2 : √(π / 6) < (0.72361 : ℝ) := by
    rw [Real.sqrt_lt' (by norm_num)]; nlinarith [pi_lt_d6]
  constructor <;> linarith

lemma cC_pos : 0 < cC := by linarith [cC_bounds.1]

/-- Step 1 budget: `(2 Lstar - 3)/c < 0.0919` (the paper's value is `0.0918883…`). -/
theorem stray_budget_conn : (2 * Lstar - 3) / cC < 0.0919 := by
  rw [div_lt_iff₀ cC_pos]
  have := Lstar_lt; have := cC_bounds.1
  nlinarith

/-- A sharper form of the Step 1 budget. -/
theorem stray_budget_conn_sharp : (2 * Lstar - 3) / cC < 0.091889 := by
  rw [div_lt_iff₀ cC_pos]
  have := Lstar_lt; have := cC_bounds.1
  nlinarith

/-- Step 1, theorem form: `2L ≥ 3 + c A_S` and `L ≤ Lstar` give `A_S < 0.0919`. -/
theorem stray_area_small_conn (L A : ℝ) (hL : 3 + cC * A ≤ 2 * L) (hLP : L ≤ Lstar) :
    A < 0.0919 := by
  have h := stray_budget_conn
  rw [div_lt_iff₀ cC_pos] at h
  by_contra hA
  push Not at hA
  nlinarith [mul_le_mul_of_nonneg_left hA cC_pos.le]

/-- Step 1 summed over the three regions: if `2L ≥ ∑ (1 + Γ(s_i))` (this is `eq:2L` together with
  `region_perimeter_bound`) and `L ≤ Lstar`, then the total stray area is below `0.0919`. -/
theorem stray_area_small_regions (L : ℝ) (s : Fin 3 → ℝ) (hs0 : ∀ i, 0 ≤ s i)
    (hs1 : ∀ i, s i < 1 / 3) (hL : ∑ i, (1 + Gam (s i)) ≤ 2 * L) (hLP : L ≤ Lstar) :
    ∑ i, s i < 0.0919 := by
  have h1 : cC * ∑ i, s i ≤ ∑ i, Gam (s i) := by
    rw [mul_sum]; exact sum_le_sum fun i _ => Gam_ge (s i) (hs0 i) (hs1 i)
  have h2 : ∑ i, (1 + Gam (s i)) = 3 + ∑ i, Gam (s i) := by
    rw [sum_add_distrib]; simp
  exact stray_area_small_conn L _ (by linarith) hLP

/-! ### Step 2: area changes -/

/-- `sec:step2`, area bookkeeping.  Region `i` loses stray area `s i ≥ 0` and gains `g i ≥ 0`, and the
  total gained equals the total lost.  Then `|δ_i| = |g_i - s_i| ≤ A_S` and `∑ |δ_i| ≤ 2 A_S`. -/
theorem delta_bounds_conn (g s : Fin 3 → ℝ) (hg : ∀ i, 0 ≤ g i) (hs : ∀ i, 0 ≤ s i)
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

/-- `sec:step2`, `∑ |δ_i| ≤ 2 ∑ b_k` in the move model: move `k` transfers area `b k ≥ 0` from region
  `src k` to region `dst k`, and `δ_i` is the net change of the area of region `i`. -/
theorem delta_sum_le_moves {m : ℕ} (b : Fin m → ℝ) (src dst : Fin m → Fin 3) (hb : ∀ k, 0 ≤ b k)
    (δ : Fin 3 → ℝ)
    (hδ : ∀ i, δ i = ∑ k, (if dst k = i then b k else 0) - ∑ k, (if src k = i then b k else 0)) :
    ∑ i, |δ i| ≤ 2 * ∑ k, b k := by
  have h1 : ∀ i, |δ i| ≤ ∑ k, (if dst k = i then b k else 0) + ∑ k, (if src k = i then b k else 0) := by
    intro i
    have a : 0 ≤ ∑ k, (if dst k = i then b k else 0) :=
      sum_nonneg fun k _ => by split_ifs <;> [exact hb k; exact le_rfl]
    have c : 0 ≤ ∑ k, (if src k = i then b k else 0) :=
      sum_nonneg fun k _ => by split_ifs <;> [exact hb k; exact le_rfl]
    rw [hδ i, abs_le]; constructor <;> linarith
  calc ∑ i, |δ i| ≤ ∑ i, (∑ k, (if dst k = i then b k else 0) + ∑ k, (if src k = i then b k else 0)) :=
        sum_le_sum fun i _ => h1 i
    _ = ∑ k, b k + ∑ k, b k := by
        rw [sum_add_distrib, sum_comm (f := fun i k => if dst k = i then b k else 0),
          sum_comm (f := fun i k => if src k = i then b k else 0)]
        simp [Finset.sum_ite_eq]
    _ = 2 * ∑ k, b k := by ring

/-! ### Step 3 -/

/-- `0.0919 < π / (16 · 1.4²) = 0.10018…`. -/
lemma budget_lt_threshold : (0.0919 : ℝ) < π / (16 * 1.4 ^ 2) := by
  rw [lt_div_iff₀ (by norm_num)]; nlinarith [pi_gt_d2]

/-- `sec:step3`: for `0 < b ≤ 0.0919`, `½ √(π b) - 2.8 b > 0`. -/
theorem sqrt_gain_pos (b : ℝ) (hb0 : 0 < b) (hb1 : b ≤ 0.0919) :
    0 < 1 / 2 * √(π * b) - 2.8 * b := by
  have hu2 : √(π * b) ^ 2 = π * b := Real.sq_sqrt (by positivity)
  have hu0 : 0 < √(π * b) := Real.sqrt_pos.mpr (by positivity)
  set u := √(π * b)
  have hu1 : u < 0.54 := by nlinarith [pi_lt_d2]
  have : 2.8 * b * π = 2.8 * u ^ 2 := by rw [hu2]; ring
  have h3 : 2.8 * u ^ 2 < 1 / 2 * u * π := by nlinarith [pi_gt_three]
  have h4 : 2.8 * b * π < 1 / 2 * u * π := by linarith
  have := lt_of_mul_lt_mul_right h4 pi_pos.le
  linarith

/-- `sec:step3` / `prop:conn`, arithmetic core: the original length is `L = L̂ + ∑ ℓ_k` with
  `ℓ_k ≥ ½ √(π b_k)` (Lemma H, hypothesis `hℓ`), every moved area `0 < b_k ≤ 0.0919`, at least one move,
  `L̂ ≥ Lstar - 1.4 ∑ |δ_i|` (Theorem alpha, computer-assisted; hypothesis `hLf`) and
  `∑|δ_i| ≤ 2 ∑ b_k` (Step 2).  Then `L > Lstar`. -/
theorem merging_contradiction_conn {m : ℕ} (hm : 0 < m) (L Lf D : ℝ) (b ℓ : Fin m → ℝ)
    (hL : L = Lf + ∑ k, ℓ k) (hLf : Lstar - 1.4 * D ≤ Lf) (hD : D ≤ 2 * ∑ k, b k)
    (hℓ : ∀ k, 1 / 2 * √(π * b k) ≤ ℓ k) (hb0 : ∀ k, 0 < b k) (hb1 : ∀ k, b k ≤ 0.0919) :
    Lstar < L := by
  have hgain : ∀ k, 2.8 * b k < ℓ k := fun k => by
    have := sqrt_gain_pos (b k) (hb0 k) (hb1 k); have := hℓ k; linarith
  have hsum : ∑ k, 2.8 * b k < ∑ k, ℓ k := by
    apply sum_lt_sum_of_nonempty
    · exact ⟨⟨0, hm⟩, mem_univ _⟩
    · intro k _; exact hgain k
  rw [← mul_sum] at hsum
  linarith

/-- `prop:conn`, all arithmetic layers together: if `2L ≥ 3 + c A_S` (Step 1), every moved area satisfies
  `b_k ≤ A_S` (Step 2) and the hypotheses of `merging_contradiction_conn` hold, then `Lstar < L`.
  (Step 1 is used by contradiction: if `L ≤ Lstar` then `A_S < 0.0919`.) -/
theorem prop_conn_arith {m : ℕ} (hm : 0 < m) (L Lf D A : ℝ) (b ℓ : Fin m → ℝ)
    (h2L : 3 + cC * A ≤ 2 * L) (hL : L = Lf + ∑ k, ℓ k) (hLf : Lstar - 1.4 * D ≤ Lf)
    (hD : D ≤ 2 * ∑ k, b k) (hℓ : ∀ k, 1 / 2 * √(π * b k) ≤ ℓ k) (hb0 : ∀ k, 0 < b k)
    (hbA : ∀ k, b k ≤ A) : Lstar < L := by
  by_contra hle
  push Not at hle
  have hA := stray_area_small_conn L A h2L hle
  have := merging_contradiction_conn hm L Lf D b ℓ hL hLf hD hℓ hb0 (fun k => (hbA k).trans hA.le)
  linarith

end Sq3Proof
