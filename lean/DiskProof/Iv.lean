/-
  Rational interval arithmetic with real-number semantics.  An `Iv` is a pair of rationals;
  `x ∈ᵢ I` says `I.lo ≤ x ≤ I.hi`.  All operations come with enclosure lemmas, and the
  concrete rational comparisons are decided by kernel evaluation (`decide +kernel`; this uses
  neither `native_decide` nor any axiom).
-/
import DiskProof.Taylor

open Real Finset
open scoped Nat Pointwise

namespace DiskProof

structure Iv where
  lo : ℚ
  hi : ℚ

namespace Iv

def Mem (x : ℝ) (I : Iv) : Prop := (I.lo : ℝ) ≤ x ∧ x ≤ (I.hi : ℝ)

scoped infix:50 " ∈ᵢ " => Iv.Mem

def pt (q : ℚ) : Iv := ⟨q, q⟩
def add (I J : Iv) : Iv := ⟨I.lo + J.lo, I.hi + J.hi⟩
def neg (I : Iv) : Iv := ⟨-I.hi, -I.lo⟩
def sub (I J : Iv) : Iv := ⟨I.lo - J.hi, I.hi - J.lo⟩
def mul (I J : Iv) : Iv :=
  ⟨min (min (I.lo * J.lo) (I.lo * J.hi)) (min (I.hi * J.lo) (I.hi * J.hi)),
   max (max (I.lo * J.lo) (I.lo * J.hi)) (max (I.hi * J.lo) (I.hi * J.hi))⟩
/-- Reciprocal of an interval with positive lower end. -/
def inv (I : Iv) : Iv := ⟨1 / I.hi, 1 / I.lo⟩
def div (I J : Iv) : Iv := mul I (inv J)
def sq (I : Iv) : Iv := mul I I
def smul (c : ℚ) (I : Iv) : Iv := mul (pt c) I

instance : Add Iv := ⟨add⟩
instance : Sub Iv := ⟨sub⟩
instance : Mul Iv := ⟨mul⟩
instance : Neg Iv := ⟨neg⟩
instance : Div Iv := ⟨div⟩
instance : OfNat Iv n := ⟨pt n⟩

theorem mem_pt (q : ℚ) : ((q : ℚ) : ℝ) ∈ᵢ pt q := ⟨le_rfl, le_rfl⟩

theorem Mem.add {x y : ℝ} {I J : Iv} (hx : x ∈ᵢ I) (hy : y ∈ᵢ J) : x + y ∈ᵢ I.add J := by
  refine ⟨?_, ?_⟩ <;> simp only [Iv.add] <;> push_cast <;> linarith [hx.1, hy.1, hx.2, hy.2]

theorem Mem.sub {x y : ℝ} {I J : Iv} (hx : x ∈ᵢ I) (hy : y ∈ᵢ J) : x - y ∈ᵢ I.sub J := by
  refine ⟨?_, ?_⟩ <;> simp only [Iv.sub] <;> push_cast <;> linarith [hx.1, hy.1, hx.2, hy.2]

theorem Mem.neg {x : ℝ} {I : Iv} (hx : x ∈ᵢ I) : -x ∈ᵢ I.neg := by
  refine ⟨?_, ?_⟩ <;> simp only [Iv.neg] <;> push_cast <;> linarith [hx.1, hx.2]

theorem lin_bounds {u v x y : ℝ} (hu : u ≤ x) (hv : x ≤ v) :
    min (u * y) (v * y) ≤ x * y ∧ x * y ≤ max (u * y) (v * y) := by
  rcases le_total 0 y with hy | hy
  · exact ⟨le_trans (min_le_left _ _) (mul_le_mul_of_nonneg_right hu hy),
      le_trans (mul_le_mul_of_nonneg_right hv hy) (le_max_right _ _)⟩
  · exact ⟨le_trans (min_le_right _ _) (mul_le_mul_of_nonpos_right hv hy),
      le_trans (mul_le_mul_of_nonpos_right hu hy) (le_max_left _ _)⟩

theorem lin_bounds' {u v y : ℝ} (a : ℝ) (hu : u ≤ y) (hv : y ≤ v) :
    min (a * u) (a * v) ≤ a * y ∧ a * y ≤ max (a * u) (a * v) := by
  have := lin_bounds (y := a) hu hv
  simpa only [mul_comm _ a] using this

theorem Mem.mul {x y : ℝ} {I J : Iv} (hx : x ∈ᵢ I) (hy : y ∈ᵢ J) : x * y ∈ᵢ I.mul J := by
  have h1 := lin_bounds (y := y) hx.1 hx.2
  have h2 := lin_bounds' (I.lo : ℝ) hy.1 hy.2
  have h3 := lin_bounds' (I.hi : ℝ) hy.1 hy.2
  simp only [Iv.mul]; push_cast
  constructor
  · calc _ ≤ min (min ((I.lo : ℝ) * J.lo) (I.lo * J.hi)) (min ((I.hi : ℝ) * J.lo) (I.hi * J.hi)) := by
          push_cast; exact le_rfl
      _ ≤ min ((I.lo : ℝ) * y) (I.hi * y) := min_le_min h2.1 h3.1
      _ ≤ _ := h1.1
  · calc x * y ≤ max ((I.lo : ℝ) * y) (I.hi * y) := h1.2
      _ ≤ max (max ((I.lo : ℝ) * J.lo) (I.lo * J.hi)) (max ((I.hi : ℝ) * J.lo) (I.hi * J.hi)) :=
          max_le_max h2.2 h3.2
      _ ≤ _ := by push_cast; exact le_rfl

theorem Mem.inv {x : ℝ} {I : Iv} (hx : x ∈ᵢ I) (h : 0 < I.lo) : x⁻¹ ∈ᵢ I.inv := by
  have h0 : (0 : ℝ) < I.lo := by exact_mod_cast h
  have hx0 : 0 < x := lt_of_lt_of_le h0 hx.1
  refine ⟨?_, ?_⟩ <;> simp only [Iv.inv] <;> push_cast
  · rw [one_div]; exact inv_anti₀ hx0 hx.2
  · rw [one_div]; exact inv_anti₀ h0 hx.1

theorem Mem.div {x y : ℝ} {I J : Iv} (hx : x ∈ᵢ I) (hy : y ∈ᵢ J) (h : 0 < J.lo) : x / y ∈ᵢ I.div J := by
  rw [div_eq_mul_inv]
  exact Mem.mul hx (Mem.inv hy h)

theorem Mem.sq {x : ℝ} {I : Iv} (hx : x ∈ᵢ I) : x ^ 2 ∈ᵢ I.sq := by
  rw [pow_two]; exact Mem.mul hx hx

theorem Mem.smul {x : ℝ} {I : Iv} (c : ℚ) (hx : x ∈ᵢ I) : (c : ℝ) * x ∈ᵢ Iv.smul c I :=
  Mem.mul (mem_pt c) hx

theorem Mem.mono {x : ℝ} {I J : Iv} (hx : x ∈ᵢ I) (h1 : J.lo ≤ I.lo) (h2 : I.hi ≤ J.hi) : x ∈ᵢ J :=
  ⟨le_trans (by exact_mod_cast h1) hx.1, le_trans hx.2 (by exact_mod_cast h2)⟩

theorem Mem.lt_of_hi_lt {x : ℝ} {I : Iv} {y : ℚ} (hx : x ∈ᵢ I) (h : I.hi < y) : x < y :=
  lt_of_le_of_lt hx.2 (by exact_mod_cast h)

theorem Mem.lt_of_lt_lo {x : ℝ} {I : Iv} {y : ℚ} (hx : x ∈ᵢ I) (h : y < I.lo) : (y : ℝ) < x :=
  lt_of_lt_of_le (by exact_mod_cast h) hx.1

/-! ### Sine and cosine -/

def sinPoly (r : ℚ) (n : ℕ) : ℚ := ∑ k ∈ range n, (-1) ^ k * r ^ (2 * k + 1) / ((2 * k + 1)! : ℚ)
def cosPoly (r : ℚ) (n : ℕ) : ℚ := ∑ k ∈ range n, (-1) ^ k * r ^ (2 * k) / ((2 * k)! : ℚ)

/-- Enclosure of `sin r` for a rational `r ≥ 0`. -/
def sinIv (r : ℚ) (n : ℕ) : Iv :=
  ⟨sinPoly r n - r ^ (2 * n + 1) / ((2 * n + 1)! : ℚ), sinPoly r n + r ^ (2 * n + 1) / ((2 * n + 1)! : ℚ)⟩
/-- Enclosure of `cos r` for a rational `r ≥ 0` (`n + 1` terms). -/
def cosIv (r : ℚ) (n : ℕ) : Iv :=
  ⟨cosPoly r (n + 1) - r ^ (2 * n + 2) / ((2 * n + 2)! : ℚ), cosPoly r (n + 1) + r ^ (2 * n + 2) / ((2 * n + 2)! : ℚ)⟩

theorem cast_sinPoly (r : ℚ) (n : ℕ) : ((sinPoly r n : ℚ) : ℝ) = sinT n r := by
  simp [sinPoly, sinT]

theorem cast_cosPoly (r : ℚ) (n : ℕ) : ((cosPoly r n : ℚ) : ℝ) = cosT n r := by
  simp [cosPoly, cosT]

theorem mem_sinIv {r : ℚ} (hr : 0 ≤ r) (n : ℕ) : sin (r : ℝ) ∈ᵢ sinIv r n := by
  have h := sin_taylor_aux n r (by exact_mod_cast hr)
  rw [abs_le] at h
  simp only [Iv.Mem, sinIv]; push_cast
  rw [cast_sinPoly]
  constructor <;> linarith [h.1, h.2]

theorem mem_cosIv {r : ℚ} (hr : 0 ≤ r) (n : ℕ) : cos (r : ℝ) ∈ᵢ cosIv r n := by
  have h := cos_taylor_aux n (x := r) (by exact_mod_cast hr)
  rw [abs_le] at h
  simp only [Iv.Mem, cosIv]; push_cast
  rw [cast_cosPoly]
  constructor <;> linarith [h.1, h.2]

theorem abs_sin_sub_sin (x y : ℝ) : |sin x - sin y| ≤ |x - y| := by
  rw [Real.sin_sub_sin, abs_mul, abs_mul]
  have h1 : |cos ((x + y) / 2)| ≤ 1 := abs_cos_le_one _
  have h2 : |sin ((x - y) / 2)| ≤ |(x - y) / 2| := abs_sin_le_abs
  have : |(2 : ℝ)| = 2 := abs_two
  rw [abs_div, this] at h2
  rw [this]
  have h3 : |(x - y) / 2| = |x - y| / 2 := by rw [abs_div, this]
  have h4 := abs_nonneg (sin ((x - y) / 2))
  nlinarith [abs_nonneg (x - y)]

theorem abs_cos_sub_cos (x y : ℝ) : |cos x - cos y| ≤ |x - y| := by
  rw [Real.cos_sub_cos, abs_mul, abs_mul, abs_neg]
  have h1 : |sin ((x + y) / 2)| ≤ 1 := abs_sin_le_one _
  have h2 : |sin ((x - y) / 2)| ≤ |(x - y) / 2| := abs_sin_le_abs
  have : |(2 : ℝ)| = 2 := abs_two
  rw [abs_div, this] at h2
  rw [this]
  have h4 := abs_nonneg (sin ((x - y) / 2))
  nlinarith [abs_nonneg (x - y)]

/-- Enclosure of `sin x` for `x` in an interval with `0 ≤ lo`. -/
def sinR (I : Iv) (n : ℕ) : Iv :=
  let m := (I.lo + I.hi) / 2
  let w := (I.hi - I.lo) / 2
  ⟨(sinIv m n).lo - w, (sinIv m n).hi + w⟩

def cosR (I : Iv) (n : ℕ) : Iv :=
  let m := (I.lo + I.hi) / 2
  let w := (I.hi - I.lo) / 2
  ⟨(cosIv m n).lo - w, (cosIv m n).hi + w⟩

theorem Mem.sin {x : ℝ} {I : Iv} (hx : x ∈ᵢ I) (h0 : 0 ≤ I.lo) (n : ℕ) : sin x ∈ᵢ sinR I n := by
  have hm : (0 : ℚ) ≤ (I.lo + I.hi) / 2 := by
    have : (I.lo : ℚ) ≤ I.hi := by exact_mod_cast hx.1.trans hx.2
    linarith
  have h1 := mem_sinIv hm n
  have h2 := abs_sin_sub_sin x (((I.lo + I.hi) / 2 : ℚ) : ℝ)
  have h3 : |x - (((I.lo + I.hi) / 2 : ℚ) : ℝ)| ≤ (((I.hi - I.lo) / 2 : ℚ) : ℝ) := by
    rw [abs_le]; push_cast; constructor <;> linarith [hx.1, hx.2]
  have h4 := (abs_le.1 (h2.trans h3))
  simp only [Iv.Mem, sinR] at *; push_cast at *
  constructor <;> linarith [h1.1, h1.2, h4.1, h4.2]

theorem Mem.cos {x : ℝ} {I : Iv} (hx : x ∈ᵢ I) (h0 : 0 ≤ I.lo) (n : ℕ) : cos x ∈ᵢ cosR I n := by
  have hm : (0 : ℚ) ≤ (I.lo + I.hi) / 2 := by
    have : (I.lo : ℚ) ≤ I.hi := by exact_mod_cast hx.1.trans hx.2
    linarith
  have h1 := mem_cosIv hm n
  have h2 := abs_cos_sub_cos x (((I.lo + I.hi) / 2 : ℚ) : ℝ)
  have h3 : |x - (((I.lo + I.hi) / 2 : ℚ) : ℝ)| ≤ (((I.hi - I.lo) / 2 : ℚ) : ℝ) := by
    rw [abs_le]; push_cast; constructor <;> linarith [hx.1, hx.2]
  have h4 := (abs_le.1 (h2.trans h3))
  simp only [Iv.Mem, cosR] at *; push_cast at *
  constructor <;> linarith [h1.1, h1.2, h4.1, h4.2]

/-- `π` to 20 digits. -/
def piIv : Iv := ⟨314159265358979323846 / 100000000000000000000, 314159265358979323847 / 100000000000000000000⟩

theorem mem_pi : π ∈ᵢ piIv := by
  constructor
  · have := pi_gt_d20; norm_num [piIv] at *; linarith
  · have := pi_lt_d20; norm_num [piIv] at *; linarith

theorem sqrt_mem {q l h : ℚ} (hl : 0 ≤ l) (hh : 0 ≤ h) (h1 : l ^ 2 ≤ q) (h2 : q ≤ h ^ 2) :
    √(q : ℝ) ∈ᵢ (⟨l, h⟩ : Iv) := by
  have hl' : (0 : ℝ) ≤ l := by exact_mod_cast hl
  have hh : (0 : ℝ) ≤ h := by exact_mod_cast hh
  constructor
  · apply Real.le_sqrt_of_sq_le; exact_mod_cast h1
  · apply Real.sqrt_le_iff.2; exact ⟨hh, by exact_mod_cast h2⟩

end Iv

end DiskProof
