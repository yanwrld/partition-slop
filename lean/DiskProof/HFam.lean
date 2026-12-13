/-
  The H partition `H_s` at `b = 0` (paper, Section 3, Closed forms): the area of an end region,
  `a_end(s) = g - s sin g + 2 c² h(β)`, and the wall length `L(s) = 4 c g₀(β) + 2 s`, where
  `g = γ(s)`, `c² = 1 - 2 s cos g + s²`, `β = arctan(s sin g/(1 - s cos g))`.
  Interval enclosures of both, and the certified bracket of `s*` and `L*`
  (Proposition `const`).
-/
import DiskProof.Eval

open Real Set

namespace DiskProof
open Iv Iv.Dat

noncomputable def gamma (s : ℝ) : ℝ :=
  arctan (√3 / 2 / (1 / 2 + s)) - arctan (s * (√3 / 2) / (1 + s / 2))
/-- `c² = |e^{ig} - s|²`, the squared chord of a leg. -/
noncomputable def cc (s : ℝ) : ℝ := 1 - 2 * s * cos (gamma s) + s ^ 2
noncomputable def betaH (s : ℝ) : ℝ := arctan (s * sin (gamma s) / (1 - s * cos (gamma s)))
/-- Area of an end region of `H_s`. -/
noncomputable def areaEnd (s : ℝ) : ℝ := gamma s - s * sin (gamma s) + 2 * cc s * hf (betaH s)
/-- Total wall length of `H_s`. -/
noncomputable def wallLen (s : ℝ) : ℝ := 4 * √(cc s) * gf (betaH s) + 2 * s

namespace Iv

theorem mem_pt' {x : ℝ} {q : ℚ} (h : x = q) : x ∈ᵢ pt q := h ▸ mem_pt q

/-- Enclosure of `arctan x` by `[rl, rh]`, certified through `tan`. -/
def arcCond (X : Iv) (rl rh : ℚ) (n : ℕ) : Prop :=
  0 ≤ rl ∧ rl ≤ rh ∧ rh < 3 / 2 ∧ 0 < (cosIv rl n).lo ∧ 0 < (cosIv rh n).lo ∧
    ((sinIv rl n).div (cosIv rl n)).hi ≤ X.lo ∧ X.hi ≤ ((sinIv rh n).div (cosIv rh n)).lo

instance (X : Iv) (rl rh : ℚ) (n : ℕ) : Decidable (arcCond X rl rh n) := by
  unfold arcCond; infer_instance

theorem Mem.arctan {x : ℝ} {X : Iv} (hx : x ∈ᵢ X) {rl rh : ℚ} {n : ℕ} (h : arcCond X rl rh n) :
    arctan x ∈ᵢ (⟨rl, rh⟩ : Iv) := by
  obtain ⟨h0, h1, h2, c1, c2, c3, c4⟩ := h
  have hpi : (3 : ℝ) / 2 < π / 2 := by linarith [mem_pi.1, (by norm_num : (3.14 : ℝ) > 3), pi_gt_d2]
  have hrh : (rh : ℝ) < 3 / 2 := by
    have : ((rh : ℚ) : ℝ) < ((3 / 2 : ℚ) : ℝ) := by exact_mod_cast h2
    simpa using this
  have hrl0 : (0 : ℝ) ≤ rl := by exact_mod_cast h0
  have hrlh : (rl : ℝ) ≤ rh := by exact_mod_cast h1
  have hrh0 : (0 : ℚ) ≤ rh := h0.trans h1
  have s1 := mem_sinIv h0 n
  have s2 := mem_sinIv hrh0 n
  have k1 := mem_cosIv h0 n
  have k2 := mem_cosIv hrh0 n
  have t1 : tan (rl : ℝ) ∈ᵢ (sinIv rl n).div (cosIv rl n) := by
    rw [tan_eq_sin_div_cos]; exact Mem.div s1 k1 c1
  have t2 : tan (rh : ℝ) ∈ᵢ (sinIv rh n).div (cosIv rh n) := by
    rw [tan_eq_sin_div_cos]; exact Mem.div s2 k2 c2
  have e1 : tan (rl : ℝ) ≤ x := by
    have := t1.2
    have h3 : ((((sinIv rl n).div (cosIv rl n)).hi : ℚ) : ℝ) ≤ X.lo := by exact_mod_cast c3
    linarith [hx.1]
  have e2 : x ≤ tan (rh : ℝ) := by
    have := t2.1
    have h3 : (X.hi : ℝ) ≤ ((((sinIv rh n).div (cosIv rh n)).lo : ℚ) : ℝ) := by exact_mod_cast c4
    linarith [hx.2]
  constructor
  · have := arctan_mono e1
    rw [arctan_tan (by linarith [pi_pos]) (by linarith)] at this
    exact this
  · have := arctan_mono e2
    rw [arctan_tan (by linarith [pi_pos]) (by linarith)] at this
    exact this

/-- `√x` enclosed from an enclosure of `x`. -/
def sqrtCond (X : Iv) (cl ch : ℚ) : Prop := 0 ≤ cl ∧ cl ^ 2 ≤ X.lo ∧ X.hi ≤ ch ^ 2 ∧ 0 ≤ ch
instance (X : Iv) (cl ch : ℚ) : Decidable (sqrtCond X cl ch) := by unfold sqrtCond; infer_instance

theorem Mem.sqrt {x : ℝ} {X : Iv} (hx : x ∈ᵢ X) {cl ch : ℚ} (h : sqrtCond X cl ch) :
    √x ∈ᵢ (⟨cl, ch⟩ : Iv) := by
  obtain ⟨h0, h1, h2, h3⟩ := h
  constructor
  · apply Real.le_sqrt_of_sq_le
    have : ((cl ^ 2 : ℚ) : ℝ) ≤ X.lo := by exact_mod_cast h1
    push_cast at this; linarith [hx.1]
  · apply Real.sqrt_le_iff.2
    refine ⟨by exact_mod_cast h3, ?_⟩
    have : (X.hi : ℝ) ≤ ((ch ^ 2 : ℚ) : ℝ) := by exact_mod_cast h2
    push_cast at this; linarith [hx.2]

end Iv

namespace HF

def R3 : Iv := ⟨1732050807568877293527446341505 / 10 ^ 30, 1732050807568877293527446341506 / 10 ^ 30⟩

theorem sqrt3_mem : √3 ∈ᵢ R3 := by
  have h := Iv.sqrt_mem (q := 3) (l := 1732050807568877293527446341505 / 10 ^ 30)
    (h := 1732050807568877293527446341506 / 10 ^ 30) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have e : (((3 : ℚ)) : ℝ) = 3 := by norm_num
  rw [e] at h; exact h


structure Cert where
  a1l : ℚ
  a1h : ℚ
  a2l : ℚ
  a2h : ℚ
  bl : ℚ
  bh : ℚ
  cl : ℚ
  ch : ℚ
  n : ℕ

def X1 (S : Iv) : Iv := (R3.div (pt 2)).div ((pt (1 / 2)).add S)
def X2 (S : Iv) : Iv := (S.mul (R3.div (pt 2))).div ((pt 1).add (S.div (pt 2)))
def Gv (c : Cert) : Iv := (⟨c.a1l, c.a1h⟩ : Iv).sub ⟨c.a2l, c.a2h⟩
def Sg (c : Cert) : Iv := sinR (Gv c) c.n
def Cg (c : Cert) : Iv := cosR (Gv c) c.n
def C2 (c : Cert) (S : Iv) : Iv := ((pt 1).sub ((pt 2).mul (S.mul (Cg c)))).add S.sq
def X3 (c : Cert) (S : Iv) : Iv := (S.mul (Sg c)).div ((pt 1).sub (S.mul (Cg c)))
def Bv (c : Cert) : Iv := ⟨c.bl, c.bh⟩
def SB (c : Cert) : Iv := sinR (Bv c) c.n
def CB (c : Cert) : Iv := cosR (Bv c) c.n
def AreaIv (c : Cert) (S : Iv) : Iv :=
  ((Gv c).sub (S.mul (Sg c))).add ((pt 2).mul ((C2 c S).mul (hfIv (Bv c) (SB c) (CB c))))
def LenIv (c : Cert) (S : Iv) : Iv :=
  (((pt 4).mul (⟨c.cl, c.ch⟩ : Iv)).mul (gfIv (Bv c) (SB c))).add ((pt 2).mul S)

def Cond (c : Cert) (S : Iv) : Prop :=
  0 < ((pt (1 / 2)).add S).lo ∧ 0 < ((pt 1).add (S.div (pt 2))).lo ∧
  arcCond (X1 S) c.a1l c.a1h c.n ∧ arcCond (X2 S) c.a2l c.a2h c.n ∧
  0 ≤ (Gv c).lo ∧ 0 < ((pt 1).sub (S.mul (Cg c))).lo ∧ arcCond (X3 c S) c.bl c.bh c.n ∧
  0 ≤ (Bv c).lo ∧ 0 < (smul 4 (SB c).sq).lo ∧ 0 < (SB c).lo ∧ sqrtCond (C2 c S) c.cl c.ch

instance (c : Cert) (S : Iv) : Decidable (Cond c S) := by unfold Cond; infer_instance

theorem mem_eval {c : Cert} {S : Iv} {s : ℝ} (hs : s ∈ᵢ S) (h : Cond c S) :
    gamma s ∈ᵢ Gv c ∧ areaEnd s ∈ᵢ AreaIv c S ∧ wallLen s ∈ᵢ LenIv c S := by
  obtain ⟨p1, p2, a1, a2, p3, p4, a3, p5, p6, p7, sq⟩ := h
  have two : (2 : ℝ) ∈ᵢ pt 2 := mem_pt' (by norm_num)
  have four : (4 : ℝ) ∈ᵢ pt 4 := mem_pt' (by norm_num)
  have one : (1 : ℝ) ∈ᵢ pt 1 := mem_pt' (by norm_num)
  have half : (1 / 2 : ℝ) ∈ᵢ pt (1 / 2) := mem_pt' (by norm_num)
  have tpos : (0 : ℚ) < (pt 2).lo := by simp [pt]
  have hr3 : √3 / 2 ∈ᵢ R3.div (pt 2) := Mem.div sqrt3_mem two tpos
  have hx1 : √3 / 2 / (1 / 2 + s) ∈ᵢ X1 S := Mem.div hr3 (Mem.add half hs) p1
  have hx2 : s * (√3 / 2) / (1 + s / 2) ∈ᵢ X2 S :=
    Mem.div (Mem.mul hs hr3) (Mem.add one (Mem.div hs two tpos)) p2
  have hg : gamma s ∈ᵢ Gv c := Mem.sub (Mem.arctan hx1 a1) (Mem.arctan hx2 a2)
  have sg : sin (gamma s) ∈ᵢ Sg c := Mem.sin hg p3 c.n
  have cg : cos (gamma s) ∈ᵢ Cg c := Mem.cos hg p3 c.n
  have hc2 : cc s ∈ᵢ C2 c S := by
    have e : cc s = 1 - 2 * (s * cos (gamma s)) + s ^ 2 := by unfold cc; ring
    rw [e]; exact Mem.add (Mem.sub one (Mem.mul two (Mem.mul hs cg))) (Mem.sq hs)
  have hden : 1 - s * cos (gamma s) ∈ᵢ (pt 1).sub (S.mul (Cg c)) := Mem.sub one (Mem.mul hs cg)
  have hx3 : s * sin (gamma s) / (1 - s * cos (gamma s)) ∈ᵢ X3 c S :=
    Mem.div (Mem.mul hs sg) hden p4
  have hb : betaH s ∈ᵢ Bv c := Mem.arctan hx3 a3
  have sB : sin (betaH s) ∈ᵢ SB c := Mem.sin hb p5 c.n
  have cB : cos (betaH s) ∈ᵢ CB c := Mem.cos hb p5 c.n
  have hh : hf (betaH s) ∈ᵢ hfIv (Bv c) (SB c) (CB c) := mem_hfIv hb sB cB p6
  have hgg : gf (betaH s) ∈ᵢ gfIv (Bv c) (SB c) := mem_gfIv hb sB p7
  have hsq : √(cc s) ∈ᵢ (⟨c.cl, c.ch⟩ : Iv) := Mem.sqrt hc2 sq
  refine ⟨hg, ?_, ?_⟩
  · have e : areaEnd s = gamma s - s * sin (gamma s) + 2 * (cc s * hf (betaH s)) := by
      unfold areaEnd; ring
    rw [e]
    exact Mem.add (Mem.sub hg (Mem.mul hs sg)) (Mem.mul two (Mem.mul hc2 hh))
  · unfold wallLen
    exact Mem.add (Mem.mul (Mem.mul four hsq) hgg) (Mem.mul two hs)


theorem continuousAt_gamma {s : ℝ} (hs : 0 < s) : ContinuousAt gamma s := by
  unfold gamma
  have h1 : (1 / 2 + s) ≠ 0 := by positivity
  have h2 : (1 + s / 2) ≠ 0 := by positivity
  apply ContinuousAt.sub
  · exact (Real.continuous_arctan.continuousAt).comp (by fun_prop (disch := assumption))
  · exact (Real.continuous_arctan.continuousAt).comp (by fun_prop (disch := assumption))

theorem continuousOn_areaEnd {s₁ s₂ : ℝ} (h1 : 0 < s₁) (h2 : s₂ < 1) :
    ContinuousOn areaEnd (Icc s₁ s₂) := by
  intro s hs
  have hs0 : 0 < s := lt_of_lt_of_le h1 hs.1
  have hs1 : s < 1 := lt_of_le_of_lt hs.2 h2
  apply ContinuousAt.continuousWithinAt
  have hg := continuousAt_gamma hs0
  have hden : (1 - s * cos (gamma s)) ≠ 0 := by
    have : s * cos (gamma s) ≤ s := mul_le_of_le_one_right hs0.le (cos_le_one _)
    linarith
  have hb : ContinuousAt betaH s := by
    unfold betaH
    exact (Real.continuous_arctan.continuousAt).comp (by fun_prop (disch := assumption))
  have hhf : ContinuousAt (fun x => hf (betaH x)) s := by
    have hlt : betaH s < π := by
      unfold betaH; linarith [arctan_lt_pi_div_two (s * sin (gamma s) / (1 - s * cos (gamma s))), pi_pos]
    have hgt : -π < betaH s := by
      unfold betaH; linarith [neg_pi_div_two_lt_arctan (s * sin (gamma s) / (1 - s * cos (gamma s))), pi_pos]
    exact ContinuousAt.comp (g := hf) (continuousAt_hf hgt hlt) hb
  unfold areaEnd cc
  fun_prop

/-- Existence of `s*` in a bracket where `a_end - π/4` changes sign. -/
theorem exists_root {s₁ s₂ : ℝ} (h1 : 0 < s₁) (h12 : s₁ ≤ s₂) (h2 : s₂ < 1)
    (a1 : π / 4 ≤ areaEnd s₁) (a2 : areaEnd s₂ ≤ π / 4) :
    ∃ s ∈ Icc s₁ s₂, areaEnd s = π / 4 := by
  have := intermediate_value_Icc' h12 (continuousOn_areaEnd h1 h2) ⟨a2, a1⟩
  obtain ⟨s, hs, e⟩ := this
  exact ⟨s, hs, e⟩

end HF
end DiskProof
