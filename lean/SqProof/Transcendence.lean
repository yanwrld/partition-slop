/-
  `P0` is transcendental. Uses Mathlib's `Real.transcendental_pi` (Lindemann).
-/
import SqProof.Constants

open Real Polynomial

namespace SqProof

local notation "𝔸" => algebraicClosure ℚ ℝ

/-- Lindemann's theorem (Mathlib's `Real.transcendental_pi`, stated over `ℤ`) restated over `ℚ`. -/
lemma pi_transcendental_rat : Transcendental ℚ π := by
  intro h
  have : Algebra.IsAlgebraic ℤ ℚ := IsLocalization.isAlgebraic ℚ (nonZeroDivisors ℤ)
  exact Real.transcendental_pi (h.restrictScalars ℤ)

lemma sqrt_nat_mem (n : ℕ) : √(n : ℝ) ∈ 𝔸 := by
  rw [mem_algebraicClosure_iff]
  apply IsAlgebraic.of_pow (n := 2) two_pos
  rw [Real.sq_sqrt (Nat.cast_nonneg n)]
  exact isAlgebraic_algebraMap (n : ℚ)

/-- `P0` is transcendental over `ℚ`. -/
theorem P0_transcendental : Transcendental ℚ P0 := by
  intro hP
  have hP' : P0 ∈ 𝔸 := mem_algebraicClosure_iff.2 hP
  have h2 : √2 ∈ 𝔸 := by simpa using sqrt_nat_mem 2
  have h3 : √3 ∈ 𝔸 := by simpa using sqrt_nat_mem 3
  have h6 : √6 ∈ 𝔸 := by simpa using sqrt_nat_mem 6
  set s2 : 𝔸 := ⟨√2, h2⟩
  set s3 : 𝔸 := ⟨√3, h3⟩
  set s6 : 𝔸 := ⟨√6, h6⟩
  set p0 : 𝔸 := ⟨P0, hP'⟩
  -- coefficients
  have c2 : ((2 : 𝔸) : ℝ) = 2 := rfl
  have c3 : ((3 : 𝔸) : ℝ) = 3 := rfl
  have c4 : ((4 : 𝔸) : ℝ) = 4 := rfl
  set A : 𝔸 := (s6 + s2) / 3
  set B : 𝔸 := 2 * s2
  set Cc : 𝔸 := 1 - (2 + s3)
  set D : 𝔸 := (2 + s3) / 3
  set w : 𝔸 := p0 - s2
  set p : 𝔸[X] := C (A ^ 2) * X ^ 2 + C (-(2 * A * B) - 4 * w ^ 2 * D) * X + C (B ^ 2 - 4 * w ^ 2 * Cc)
  have hA : (A : ℝ) = (√6 + √2) / 3 := by simp [A, s6, s2, c3]
  have hB : (B : ℝ) = 2 * √2 := by simp [B, s2, c2]
  have hC : (Cc : ℝ) = 1 - (2 + √3) := by simp [Cc, s3, c2]
  have hD : (D : ℝ) = (2 + √3) / 3 := by simp [D, s3, c2, c3]
  have hw : (w : ℝ) = P0 - √2 := by simp [w, p0, s2]
  have hApos : (0 : ℝ) < A := by rw [hA]; positivity
  have hc : p.coeff 2 = A ^ 2 := by
    simp only [p, coeff_add, coeff_C_mul_X_pow, coeff_C_mul_X, coeff_C]
    norm_num
  have hp0 : p ≠ 0 := by
    intro h
    rw [h, coeff_zero] at hc
    have hA0 : A = 0 := (pow_eq_zero_iff two_ne_zero).1 hc.symm
    apply ne_of_gt hApos
    rw [hA0]
    rfl
  -- the identity 4 K w² = (A π - B)²
  have key : (A * π - B : ℝ) ^ 2 = 4 * (Cc + D * π) * w ^ 2 := by
    rw [hA, hB, hC, hD, hw, P0_closed]
    have hK := K_mul_u_sq
    rw [K_eq] at hK
    have : (√6 + √2) / 3 * π - 2 * √2 = π * (√6 + √2) / 3 - 2 * √2 := by ring
    rw [this]
    have e : 1 - (2 + √3) + (2 + √3) / 3 * π = 1 + (2 + √3) * (π / 3 - 1) := by ring
    rw [e]
    set N := π * (√6 + √2) / 3 - 2 * √2
    calc N ^ 2 = N ^ 2 * (4 * ((1 + (2 + √3) * (π / 3 - 1)) * u ^ 2)) := by rw [hK]; ring
      _ = _ := by ring
  have hev : aeval π p = 0 := by
    simp only [p, map_add, map_mul, aeval_C, aeval_X, map_pow, IntermediateField.algebraMap_apply]
    push_cast
    rw [c2, c4]
    linear_combination key
  exact pi_transcendental_rat.algebraicClosure ⟨p, hp0, hev⟩

end SqProof
