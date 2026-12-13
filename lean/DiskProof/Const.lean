/-
  Proposition `const` (paper, Section 3): the bracket of `s*` and the enclosure of `L*`.
  `a_end(s) - π/4` changes sign on `[s₁, s₂]` with `s₂ - s₁ = 10⁻²⁰`; the wall length `L(s)` is
  enclosed over the whole bracket.  Certificates (arctan brackets) were produced by
  `code/disk4/v2`-style high-precision evaluation; the Lean kernel checks every inequality.
-/
import DiskProof.HFam

open Real Set

namespace DiskProof
open Iv HF

def s₁ : ℚ := (3050253916917939791 / 25000000000000000000 : ℚ)
def s₂ : ℚ := (2440203133534351833 / 20000000000000000000 : ℚ)

def certs1 : HF.Cert :=
  ⟨(4739681747322251484939913 / 5000000000000000000000000 : ℚ), (9479363494644502969879827 / 10000000000000000000000000 : ℚ), (496306008660737245831159 / 5000000000000000000000000 : ℚ), (992612017321474491662319 / 10000000000000000000000000 : ℚ), (496306008660737245831159 / 5000000000000000000000000 : ℚ), (992612017321474491662319 / 10000000000000000000000000 : ℚ), (923901749962414232322693 / 1000000000000000000000000 : ℚ), (9239017499624142323226931 / 10000000000000000000000000 : ℚ), 14⟩

def certs2 : HF.Cert :=
  ⟨(9479363494644502969803651 / 10000000000000000000000000 : ℚ), (2369840873661125742450913 / 2500000000000000000000000 : ℚ), (248153004330368622934623 / 2500000000000000000000000 : ℚ), (992612017321474491738493 / 10000000000000000000000000 : ℚ), (248153004330368622934623 / 2500000000000000000000000 : ℚ), (992612017321474491738493 / 10000000000000000000000000 : ℚ), (1154877187453017790394187 / 1250000000000000000000000 : ℚ), (4619508749812071161576749 / 5000000000000000000000000 : ℚ), 14⟩

def certS : HF.Cert :=
  ⟨(9479363494644502969803651 / 10000000000000000000000000 : ℚ), (9479363494644502969879827 / 10000000000000000000000000 : ℚ), (992612017321474491657671 / 10000000000000000000000000 : ℚ), (49630600866073724587157 / 500000000000000000000000 : ℚ), (992612017321474491644771 / 10000000000000000000000000 : ℚ), (24815300433036862293901 / 250000000000000000000000 : ℚ), (4619508749812071161568583 / 5000000000000000000000000 : ℚ), (4619508749812071161621631 / 5000000000000000000000000 : ℚ), 14⟩

theorem cond_s1 : Cond certs1 (pt s₁) := by decide +kernel
theorem cond_s2 : Cond certs2 (pt s₂) := by decide +kernel
theorem cond_S : Cond certS ⟨s₁, s₂⟩ := by decide +kernel

/-- Lower and upper bounds for `L*` (18 digits). -/
def Llo : ℚ := (3945702967267185713 / 1000000000000000000 : ℚ)
def Lhi : ℚ := (789140593453437143 / 200000000000000000 : ℚ)

theorem area_s1 : π / 4 ≤ areaEnd s₁ := by
  have h := (mem_eval (mem_pt s₁) cond_s1).2.1
  have e : (piIv.hi / 4 : ℚ) < (AreaIv certs1 (pt s₁)).lo := by decide +kernel
  have h1 := Iv.mem_pi.2
  have h2 : ((piIv.hi / 4 : ℚ) : ℝ) < ((AreaIv certs1 (pt s₁)).lo : ℝ) := by exact_mod_cast e
  push_cast at h2
  linarith [h.1]

theorem area_s2 : areaEnd s₂ ≤ π / 4 := by
  have h := (mem_eval (mem_pt s₂) cond_s2).2.1
  have e : (AreaIv certs2 (pt s₂)).hi < piIv.lo / 4 := by decide +kernel
  have h1 := Iv.mem_pi.1
  have h2 : ((AreaIv certs2 (pt s₂)).hi : ℝ) < ((piIv.lo / 4 : ℚ) : ℝ) := by exact_mod_cast e
  push_cast at h2
  linarith [h.2]

theorem len_bounds : Llo ≤ (LenIv certS ⟨s₁, s₂⟩).lo ∧ (LenIv certS ⟨s₁, s₂⟩).hi ≤ Lhi := by
  decide +kernel

/-- Proposition `const`: there is `s* ∈ [s₁, s₂]` with `a_end(s*) = π/4` (four equal areas) and the
wall length `L* = L(s*)` lies in `[Llo, Lhi]`. -/
theorem const_exists : ∃ s : ℝ, (s₁ : ℝ) ≤ s ∧ s ≤ s₂ ∧ areaEnd s = π / 4 ∧
    (Llo : ℝ) ≤ wallLen s ∧ wallLen s ≤ Lhi := by
  have h1 : (0 : ℝ) < s₁ := by
    have : (0 : ℚ) < s₁ := by decide +kernel
    exact_mod_cast this
  have h12 : (s₁ : ℝ) ≤ s₂ := by
    have : s₁ ≤ s₂ := by decide +kernel
    exact_mod_cast this
  have h2 : (s₂ : ℝ) < 1 := by
    have : s₂ < 1 := by decide +kernel
    exact_mod_cast this
  obtain ⟨s, hs, hroot⟩ := exists_root h1 h12 h2 area_s1 area_s2
  refine ⟨s, hs.1, hs.2, hroot, ?_⟩
  have hm : s ∈ᵢ (⟨s₁, s₂⟩ : Iv) := hs
  have h := (mem_eval hm cond_S).2.2
  obtain ⟨b1, b2⟩ := len_bounds
  constructor
  · exact le_trans (by exact_mod_cast b1) h.1
  · exact le_trans h.2 (by exact_mod_cast b2)

end DiskProof
