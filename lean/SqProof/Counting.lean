/-
  Section 5 (counting) and Lemma 7.1 (corner region): the arithmetic and combinatorial steps.
  The plane-topology inputs (Euler's formula, the Jordan curve theorem, the shoelace formula,
  Dido's inequality) are NOT formalized; the statements below take their consequences
  as explicit hypotheses.
-/
import SqProof.Constants

open Real

namespace SqProof

/-- Section 5, the Euler count. `V` junctions, `t` components of the junction forest,
  `c` cross-walls; the walls from a junction to the edge number `3 + t - c` (from `E = V + 3`),
  every junction has degree at least 3, and a forest with `V` vertices and `t ≥ 1` components
  (when `V ≥ 1`) has `V - t` edges. Then only four layouts are possible. -/
theorem four_layouts (V t c : ℕ) (htV : t ≤ V) (ht1 : 0 < V → 1 ≤ t)
    (hc : c ≤ 3 + t)
    (hdeg : 3 * V ≤ 2 * (V - t) + (3 + t - c))
    (hnoj : V = 0 → 3 + t - c = 0) :
    (V = 0 ∧ t = 0 ∧ c = 3) ∨ (V = 1 ∧ t = 1 ∧ c = 1) ∨ (V = 1 ∧ t = 1 ∧ c = 0) ∨
      (V = 2 ∧ t = 1 ∧ c = 0) := by
  omega

/-- Lemma 7.1, the choice of cap areas: if the two signed cap areas add up to `S`, there are
  `t_A, t_B ≥ 0` with `t_A + t_B = |S|`, `t_A ≤ |s_A|` and `t_B ≤ |s_B|`. -/
lemma cap_split (sA sB S : ℝ) (h : sA + sB = S) :
    ∃ tA tB : ℝ, 0 ≤ tA ∧ 0 ≤ tB ∧ tA + tB = |S| ∧ tA ≤ |sA| ∧ tB ≤ |sB| := by
  rcases le_total 0 sA with hA | hA <;> rcases le_total 0 sB with hB | hB
  · exact ⟨sA, sB, hA, hB, by rw [abs_of_nonneg (by linarith)]; linarith,
      (abs_of_nonneg hA).ge, (abs_of_nonneg hB).ge⟩
  · -- sA ≥ 0 ≥ sB
    rcases le_total 0 S with hS | hS
    · exact ⟨S, 0, hS, le_refl _, by rw [abs_of_nonneg hS]; ring,
        by rw [abs_of_nonneg hA]; linarith, abs_nonneg _⟩
    · exact ⟨0, -S, le_refl _, by linarith, by rw [abs_of_nonpos hS]; ring,
        abs_nonneg _, by rw [abs_of_nonpos hB]; linarith⟩
  · rcases le_total 0 S with hS | hS
    · exact ⟨0, S, le_refl _, hS, by rw [abs_of_nonneg hS]; ring,
        abs_nonneg _, by rw [abs_of_nonneg hB]; linarith⟩
    · exact ⟨-S, 0, by linarith, le_refl _, by rw [abs_of_nonpos hS]; ring,
        by rw [abs_of_nonpos hA]; linarith, abs_nonneg _⟩
  · exact ⟨-sA, -sB, by linarith, by linarith, by rw [abs_of_nonpos (by linarith)]; linarith,
      (abs_of_nonpos hA).ge, (abs_of_nonpos hB).ge⟩

/-- `m_r(x) = r arcsin(x/r) + x √(1 - x²/r²)`. -/
noncomputable def mr (r x : ℝ) : ℝ := r * arcsin (x / r) + x * √(1 - x ^ 2 / r ^ 2)

/-- The third bound of Lemma 7.1 for area `1/4`: `B_r(p,q) = |1 - 4pq|/(4r) + (m_r(p) + m_r(q))/2`. -/
noncomputable def Br (r p q : ℝ) : ℝ := |1 - 4 * p * q| / (4 * r) + (mr r p + mr r q) / 2

lemma u_eq_R_sin : u = R * sin θ0 := by
  unfold R; field_simp [sin_θ0_pos.ne']

lemma R_pos : 0 < R := by unfold R; exact div_pos u_pos sin_θ0_pos

lemma θ0_mem : θ0 ∈ Set.Icc (-(π / 2)) (π / 2) := by
  unfold θ0; constructor <;> linarith [pi_pos]

lemma cos_θ0_pos : 0 < cos θ0 := by
  apply cos_pos_of_mem_Ioo; unfold θ0; constructor <;> linarith [pi_pos]

lemma u_lt_half : u < 1 / 2 := by
  have h := K_mul_u_sq; have hK := K_gt_one; have hu := u_pos
  have hu2 : u ^ 2 < 1 / 4 := by nlinarith [sq_pos_of_pos hu]
  nlinarith

/-- Lemma 7.1's bound is sharp at the candidate point: `B_R(u,u) = πR/6`. This is where the
  equal-area equation `K u² = 1/4` enters. -/
theorem Br_center : Br R u u = π * R / 6 := by
  have hR := R_pos
  have hs := sin_θ0_pos
  have hc := cos_θ0_pos
  have hur : u / R = sin θ0 := by rw [u_eq_R_sin]; field_simp
  have hm : mr R u = R * θ0 + u * cos θ0 := by
    unfold mr
    rw [hur, arcsin_sin θ0_mem.1 θ0_mem.2]
    have : 1 - u ^ 2 / R ^ 2 = cos θ0 ^ 2 := by
      rw [show u ^ 2 / R ^ 2 = (u / R) ^ 2 by ring, hur]; linarith [sin_sq_add_cos_sq θ0]
    rw [this, Real.sqrt_sq hc.le]
  unfold Br
  rw [hm]
  have h14 : 0 < 1 - 4 * u * u := by nlinarith [u_lt_half, u_pos]
  rw [abs_of_pos h14]
  -- 1 = 4 K u², with K = 1 + (θ0 - sin cos)/sin² and u = R sin
  have hK := K_mul_u_sq
  unfold K at hK
  rw [u_eq_R_sin] at hK ⊢
  have hθ : θ0 = π / 12 := rfl
  field_simp at hK ⊢
  rw [hθ] at hK ⊢
  nlinarith [hK]

/-- The distance term at the candidate point is `2√2 a`. -/
theorem dist_center : √((1 - u - u) ^ 2 + (1 - u - u) ^ 2) = 2 * √2 * a := by
  unfold a
  have h : 0 ≤ 1 - u - u := by linarith [u_lt_half]
  rw [show (1 - u - u) ^ 2 + (1 - u - u) ^ 2 = 2 * (1 - u - u) ^ 2 by ring,
    Real.sqrt_mul (by norm_num), Real.sqrt_sq h]
  ring

/-- `Φ(u,u,u,u) = P0` when each corner-region bound is `B_R`. -/
theorem Phi_center : Br R u u + Br R u u + √((1 - u - u) ^ 2 + (1 - u - u) ^ 2) = P0 := by
  rw [Br_center, dist_center]; unfold P0; ring

end SqProof
