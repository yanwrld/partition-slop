/-
  Interval evaluation of the capillary parametrization `τ`, `V` at a rational point, and of
  `h`, `g`, from enclosures of `sin a`, `cos a` and of `β`, `sin β` (with `cos β = -λ`).
-/
import DiskProof.Iv
import DiskProof.Profile

open Real

namespace DiskProof
namespace Iv

/-- Enclosure of `h x = (x - sin x cos x)/(4 sin² x)` from enclosures of `x`, `sin x`, `cos x`. -/
def hfIv (X S C : Iv) : Iv := (X.sub (S.mul C)).div ((smul 4 S.sq))

/-- Enclosure of `g x = x / sin x`. -/
def gfIv (X S : Iv) : Iv := X.div S

theorem mem_hfIv {x : ℝ} {X S C : Iv} (hx : x ∈ᵢ X) (hs : sin x ∈ᵢ S) (hc : cos x ∈ᵢ C)
    (hp : 0 < (smul 4 S.sq).lo) : hf x ∈ᵢ hfIv X S C := by
  unfold hf hfIv
  have h4 : (4 * sin x ^ 2) = ((4 : ℚ) : ℝ) * sin x ^ 2 := by push_cast; ring
  rw [h4]
  exact Mem.div (Mem.sub hx (Mem.mul hs hc)) (Mem.smul 4 (Mem.sq hs)) hp

theorem mem_gfIv {x : ℝ} {X S : Iv} (hx : x ∈ᵢ X) (hs : sin x ∈ᵢ S) (hp : 0 < S.lo) :
    gf x ∈ᵢ gfIv X S := Mem.div hx hs hp

/-- Data for evaluating at `a`: enclosures of `a`, `sin a`, `cos a`, of `β`, `sin β`, and `λ`. -/
structure Dat where
  lam : ℚ
  A : Iv
  Sa : Iv
  Ca : Iv
  Bt : Iv
  S0 : Iv

namespace Dat
def Ib (d : Dat) : Iv := d.Bt.sub d.A
def Sb (d : Dat) : Iv := (d.S0.mul d.Ca).add ((pt d.lam).mul d.Sa)
def Cb (d : Dat) : Iv := ((pt (-d.lam)).mul d.Ca).add (d.S0.mul d.Sa)
def tau (d : Dat) : Iv :=
  (smul 4 d.Sa.sq).mul ((hfIv d.A d.Sa d.Ca).add (hfIv d.Ib d.Sb d.Cb))
def V (d : Dat) : Iv :=
  ((smul 2 d.Sa).mul (gfIv d.Ib d.Sb)).add ((pt (2 * d.lam)).mul d.A)
/-- Variant of `V` for `sin(β - a) < 0` (the decreasing branch, `a > β`). -/
def VN (d : Dat) : Iv :=
  ((smul 2 d.Sa).mul (d.Ib.neg.div d.Sb.neg)).add ((pt (2 * d.lam)).mul d.A)
def okVN (d : Dat) : Prop := 0 < d.Sb.neg.lo
instance (d : Dat) : Decidable d.okVN := by unfold okVN; infer_instance
/-- The positivity side conditions (decided on rationals). -/
def okT (d : Dat) : Prop := 0 < (smul 4 d.Sa.sq).lo ∧ 0 < (smul 4 d.Sb.sq).lo
def okV (d : Dat) : Prop := 0 < d.Sb.lo
instance (d : Dat) : Decidable d.okT := by unfold okT; infer_instance
instance (d : Dat) : Decidable d.okV := by unfold okV; infer_instance
def ok (d : Dat) : Prop := d.okT ∧ d.okV
instance (d : Dat) : Decidable d.ok := by unfold ok; infer_instance

/-- Validity of the data. -/
structure Valid (d : Dat) (a β : ℝ) : Prop where
  hA : a ∈ᵢ d.A
  hSa : sin a ∈ᵢ d.Sa
  hCa : cos a ∈ᵢ d.Ca
  hBt : β ∈ᵢ d.Bt
  hS0 : sin β ∈ᵢ d.S0
  hC0 : cos β = -(d.lam : ℝ)

theorem Valid.sin_b {d : Dat} {a β : ℝ} (h : d.Valid a β) : sin (β - a) ∈ᵢ d.Sb := by
  rw [sin_sub, h.hC0]
  have := Mem.add (Mem.mul h.hS0 h.hCa) (Mem.mul (mem_pt d.lam) h.hSa)
  have e : sin β * cos a - -(d.lam : ℝ) * sin a = sin β * cos a + d.lam * sin a := by ring
  rw [e]; exact this

theorem Valid.cos_b {d : Dat} {a β : ℝ} (h : d.Valid a β) : cos (β - a) ∈ᵢ d.Cb := by
  rw [cos_sub, h.hC0]
  have := Mem.add (Mem.mul (mem_pt (-d.lam)) h.hCa) (Mem.mul h.hS0 h.hSa)
  have e : -(d.lam : ℝ) * cos a + sin β * sin a = ((-d.lam : ℚ) : ℝ) * cos a + sin β * sin a := by push_cast; ring
  rw [e]; exact this

theorem Valid.tau {d : Dat} {a β : ℝ} (h : d.Valid a β) (hok : d.okT) : tauf β a ∈ᵢ d.tau := by
  obtain ⟨h2, h4⟩ := hok
  unfold tauf Dat.tau
  have e : 4 * sin a ^ 2 = ((4 : ℚ) : ℝ) * sin a ^ 2 := by push_cast; ring
  rw [e]
  exact Mem.mul (Mem.smul 4 (Mem.sq h.hSa)) (Mem.add (mem_hfIv h.hA h.hSa h.hCa h2)
    (mem_hfIv (Mem.sub h.hBt h.hA) h.sin_b h.cos_b h4))

theorem Valid.V {d : Dat} {a β : ℝ} (h : d.Valid a β) (hok : d.okV) : Vf β d.lam a ∈ᵢ d.V := by
  have h3 := hok
  unfold Vf Dat.V
  have e : 2 * sin a * gf (β - a) + 2 * (d.lam : ℝ) * a =
      ((2 : ℚ) : ℝ) * sin a * gf (β - a) + ((2 * d.lam : ℚ) : ℝ) * a := by push_cast; ring
  rw [e]
  exact Mem.add (Mem.mul (Mem.smul 2 h.hSa) (mem_gfIv (Mem.sub h.hBt h.hA) h.sin_b h3)) (Mem.mul (mem_pt _) h.hA)


theorem Valid.VN {d : Dat} {a β : ℝ} (h : d.Valid a β) (hok : d.okVN) : Vf β d.lam a ∈ᵢ d.VN := by
  have h1 := Mem.neg (Mem.sub h.hBt h.hA)
  have h2 := Mem.neg h.sin_b
  unfold Vf Dat.VN
  have e : 2 * sin a * gf (β - a) + 2 * (d.lam : ℝ) * a =
      ((2 : ℚ) : ℝ) * sin a * ((-(β - a)) / (-sin (β - a))) + ((2 * d.lam : ℚ) : ℝ) * a := by
    unfold gf; rw [neg_div_neg_eq]; push_cast; ring
  rw [e]
  exact Mem.add (Mem.mul (Mem.smul 2 h.hSa) (Mem.div h1 h2 hok)) (Mem.mul (mem_pt _) h.hA)

/-- Data at a rational point `r ≥ 0`. -/
def ptDat (lam : ℚ) (Bt S0 : Iv) (r : ℚ) (n : ℕ) : Dat :=
  ⟨lam, pt r, sinIv r n, cosIv r n, Bt, S0⟩

theorem ptDat_valid {lam : ℚ} {Bt S0 : Iv} {r : ℚ} (hr : 0 ≤ r) (n : ℕ) {β : ℝ}
    (hB : β ∈ᵢ Bt) (hS : sin β ∈ᵢ S0) (hC : cos β = -(lam : ℝ)) :
    (ptDat lam Bt S0 r n).Valid r β :=
  ⟨mem_pt r, mem_sinIv hr n, mem_cosIv hr n, hB, hS, hC⟩

/-- Data at `π - ε`, `ε ≥ 0` rational. -/
def piDat (lam : ℚ) (Bt S0 : Iv) (ε : ℚ) (n : ℕ) : Dat :=
  ⟨lam, piIv.sub (pt ε), sinIv ε n, (cosIv ε n).neg, Bt, S0⟩

theorem piDat_valid {lam : ℚ} {Bt S0 : Iv} {ε : ℚ} (hε : 0 ≤ ε) (n : ℕ) {β : ℝ}
    (hB : β ∈ᵢ Bt) (hS : sin β ∈ᵢ S0) (hC : cos β = -(lam : ℝ)) :
    (piDat lam Bt S0 ε n).Valid (π - ε) β := by
  refine ⟨Mem.sub mem_pi (mem_pt ε), ?_, ?_, hB, hS, hC⟩
  · rw [sin_pi_sub]; exact mem_sinIv hε n
  · rw [cos_pi_sub]; exact Mem.neg (mem_cosIv hε n)

def leftCond (lam : ℚ) (Bt S0 T : Iv) (r₁ r₂ : ℚ) (n₁ n₂ : ℕ) : Prop :=
  0 < r₁ ∧ r₁ < r₂ ∧ r₂ < Bt.lo ∧ (ptDat lam Bt S0 r₁ n₁).ok ∧ (ptDat lam Bt S0 r₂ n₂).ok ∧
      (ptDat lam Bt S0 r₁ n₁).tau.hi < T.lo ∧ T.hi < (ptDat lam Bt S0 r₂ n₂).tau.lo
instance (lam : ℚ) (Bt S0 T : Iv) (r₁ r₂ : ℚ) (n₁ n₂ : ℕ) : Decidable (leftCond lam Bt S0 T r₁ r₂ n₁ n₂) := by
  unfold leftCond; infer_instance

def rightCond (lam : ℚ) (Bt S0 T : Iv) (r₁ r₂ : ℚ) (n₁ n₂ : ℕ) : Prop :=
  Bt.hi < r₁ ∧ r₁ < r₂ ∧ r₂ < piIv.lo ∧ ((ptDat lam Bt S0 r₁ n₁).okT ∧ (ptDat lam Bt S0 r₁ n₁).okVN) ∧
    ((ptDat lam Bt S0 r₂ n₂).okT ∧ (ptDat lam Bt S0 r₂ n₂).okVN) ∧
      (ptDat lam Bt S0 r₁ n₁).tau.hi < T.lo ∧ T.hi < (ptDat lam Bt S0 r₂ n₂).tau.lo
instance (lam : ℚ) (Bt S0 T : Iv) (r₁ r₂ : ℚ) (n₁ n₂ : ℕ) : Decidable (rightCond lam Bt S0 T r₁ r₂ n₁ n₂) := by
  unfold rightCond; infer_instance

def largeCond (lam : ℚ) (Bt S0 T : Iv) (r₁ ε : ℚ) (n₁ n₂ : ℕ) : Prop :=
  0 < r₁ ∧ r₁ < Bt.lo ∧ 0 < ε ∧ r₁ + ε < piIv.lo ∧ (ptDat lam Bt S0 r₁ n₁).ok ∧ (piDat lam Bt S0 ε n₂).okT ∧
      (ptDat lam Bt S0 r₁ n₁).tau.hi < T.lo ∧ T.hi < (piDat lam Bt S0 ε n₂).tau.lo
instance (lam : ℚ) (Bt S0 T : Iv) (r₁ ε : ℚ) (n₁ n₂ : ℕ) : Decidable (largeCond lam Bt S0 T r₁ ε n₁ n₂) := by
  unfold largeCond; infer_instance

/-- `Φ(t) ∈ [V(r₁), V(r₂)]` on the increasing branch, from rational points `r₁ < r₂ < β`. -/
theorem phi_site_left {β : ℝ} {lam : ℚ} {Φ : ℝ → ℝ} (hΦ : CapSpec β lam Φ)
    (hC : cos β = -(lam : ℝ)) (hβπ : β < π) {Bt S0 : Iv} (hB : β ∈ᵢ Bt) (hS : sin β ∈ᵢ S0)
    {T : Iv} {t : ℝ} (ht : t ∈ᵢ T) (r₁ r₂ : ℚ) (n₁ n₂ : ℕ)
    (cond : leftCond lam Bt S0 T r₁ r₂ n₁ n₂) :
    (((ptDat lam Bt S0 r₁ n₁).V.lo : ℚ) : ℝ) ≤ Φ t ∧ Φ t ≤ (((ptDat lam Bt S0 r₂ n₂).V.hi : ℚ) : ℝ) := by
  unfold leftCond at cond
  obtain ⟨c1, c12, c2, ok1, ok2, c3, c4⟩ := cond
  have v1 := ptDat_valid (lam := lam) (Bt := Bt) (S0 := S0) (n := n₁) c1.le hB hS hC
  have v2 := ptDat_valid (lam := lam) (Bt := Bt) (S0 := S0) (n := n₂) (c1.trans c12).le hB hS hC
  have hlam : (lam : ℝ) = -cos β := by rw [hC]; ring
  have r2β : ((r₂ : ℚ) : ℝ) < β := lt_of_lt_of_le (by exact_mod_cast c2) hB.1
  have t1 : tauf β r₁ < t := by
    have a := (v1.tau ok1.1).2
    have b : (((ptDat lam Bt S0 r₁ n₁).tau.hi : ℚ) : ℝ) < T.lo := by exact_mod_cast c3
    linarith [ht.1]
  have t2 : t < tauf β r₂ := by
    have a := (v2.tau ok2.1).1
    have b : (T.hi : ℝ) < (((ptDat lam Bt S0 r₂ n₂).tau.lo : ℚ) : ℝ) := by exact_mod_cast c4
    linarith [ht.2]
  have br := phi_bracket hΦ hlam hβπ (by exact_mod_cast c1) (by exact_mod_cast c12) r2β t1 t2
  exact ⟨le_trans (v1.V ok1.2).1 br.1, le_trans br.2 (v2.V ok2.2).2⟩

/-- On the decreasing branch: `β < r₁ < r₂ < π`. -/
theorem phi_site_right {β : ℝ} {lam : ℚ} {Φ : ℝ → ℝ} (hΦ : CapSpec β lam Φ)
    (hC : cos β = -(lam : ℝ)) (hβπ : β < π) (hβ0 : 0 < β) {Bt S0 : Iv} (hB : β ∈ᵢ Bt) (hS : sin β ∈ᵢ S0)
    {T : Iv} {t : ℝ} (ht : t ∈ᵢ T) (r₁ r₂ : ℚ) (n₁ n₂ : ℕ)
    (cond : rightCond lam Bt S0 T r₁ r₂ n₁ n₂) :
    (((ptDat lam Bt S0 r₂ n₂).VN.lo : ℚ) : ℝ) ≤ Φ t ∧ Φ t ≤ (((ptDat lam Bt S0 r₁ n₁).VN.hi : ℚ) : ℝ) := by
  unfold rightCond at cond
  obtain ⟨c1, c12, c2, ok1, ok2, c3, c4⟩ := cond
  have hr1 : β < (r₁ : ℝ) := lt_of_le_of_lt hB.2 (by exact_mod_cast c1)
  have hr0 : (0 : ℚ) ≤ r₁ := by
    have : (0 : ℝ) < r₁ := by linarith
    exact_mod_cast this.le
  have hr0' : (0 : ℚ) ≤ r₂ := hr0.trans c12.le
  have v1 := ptDat_valid (lam := lam) (Bt := Bt) (S0 := S0) (n := n₁) hr0 hB hS hC
  have v2 := ptDat_valid (lam := lam) (Bt := Bt) (S0 := S0) (n := n₂) hr0' hB hS hC
  have hlam : (lam : ℝ) = -cos β := by rw [hC]; ring
  have r2π : ((r₂ : ℚ) : ℝ) < π := lt_of_lt_of_le (by exact_mod_cast c2) mem_pi.1
  have t1 : tauf β r₁ < t := by
    have a := (v1.tau ok1.1).2
    have b : (((ptDat lam Bt S0 r₁ n₁).tau.hi : ℚ) : ℝ) < T.lo := by exact_mod_cast c3
    linarith [ht.1]
  have t2 : t < tauf β r₂ := by
    have a := (v2.tau ok2.1).1
    have b : (T.hi : ℝ) < (((ptDat lam Bt S0 r₂ n₂).tau.lo : ℚ) : ℝ) := by exact_mod_cast c4
    linarith [ht.2]
  have br := phi_bracket_right hΦ hlam hβ0 hβπ hr1 (by exact_mod_cast c12) r2π t1 t2
  exact ⟨le_trans (v2.VN ok2.2).1 br.1, le_trans br.2 (v1.VN ok1.2).2⟩

/-- Large `t`: `τ(r₁) < t < τ(π - ε)` with `r₁ < β` gives `Φ(t) ≥ 2λ r₁`. -/
theorem phi_site_large {β : ℝ} {lam : ℚ} {Φ : ℝ → ℝ} (hΦ : CapSpec β lam Φ)
    (hC : cos β = -(lam : ℝ)) (hβπ : β < π) (hl0 : 0 ≤ lam) {Bt S0 : Iv} (hB : β ∈ᵢ Bt) (hS : sin β ∈ᵢ S0)
    {T : Iv} {t : ℝ} (ht : t ∈ᵢ T) (r₁ ε : ℚ) (n₁ n₂ : ℕ)
    (cond : largeCond lam Bt S0 T r₁ ε n₁ n₂) :
    2 * (lam : ℝ) * r₁ ≤ Φ t := by
  unfold largeCond at cond
  obtain ⟨c1, c2, c3, c4, ok1, ok2, c5, c6⟩ := cond
  have v1 := ptDat_valid (lam := lam) (Bt := Bt) (S0 := S0) (n := n₁) c1.le hB hS hC
  have v2 := piDat_valid (lam := lam) (Bt := Bt) (S0 := S0) (n := n₂) c3.le hB hS hC
  have hlam : (lam : ℝ) = -cos β := by rw [hC]; ring
  have r1β : ((r₁ : ℚ) : ℝ) < β := lt_of_lt_of_le (by exact_mod_cast c2) hB.1
  have t1 : tauf β r₁ < t := by
    have a := (v1.tau ok1.1).2
    have b : (((ptDat lam Bt S0 r₁ n₁).tau.hi : ℚ) : ℝ) < T.lo := by exact_mod_cast c5
    linarith [ht.1]
  have t2 : t < tauf β (π - ε) := by
    have a := (v2.tau ok2).1
    have b : (T.hi : ℝ) < (((piDat lam Bt S0 ε n₂).tau.lo : ℚ) : ℝ) := by exact_mod_cast c6
    linarith [ht.2]
  have hε : (0 : ℝ) < ε := by exact_mod_cast c3
  have h13 : (r₁ : ℝ) < π - ε := by
    have h7 : ((r₁ + ε : ℚ) : ℝ) < piIv.lo := by exact_mod_cast c4
    have := mem_pi.1
    push_cast at h7
    linarith
  exact phi_ge_of_gt hΦ (by exact_mod_cast hl0) hβπ (by exact_mod_cast c1) h13 r1β (by linarith) t1 t2

/-! Wrappers with explicit rational bounds. -/

theorem phi_site_left_LU {β : ℝ} {lam : ℚ} {Φ : ℝ → ℝ} (hΦ : CapSpec β lam Φ)
    (hC : cos β = -(lam : ℝ)) (hβπ : β < π) {Bt S0 : Iv} (hB : β ∈ᵢ Bt) (hS : sin β ∈ᵢ S0)
    {T : Iv} {t : ℝ} (ht : t ∈ᵢ T) (r₁ r₂ : ℚ) (n₁ n₂ : ℕ) (L U : ℚ)
    (cond : leftCond lam Bt S0 T r₁ r₂ n₁ n₂ ∧ L ≤ (ptDat lam Bt S0 r₁ n₁).V.lo ∧
      (ptDat lam Bt S0 r₂ n₂).V.hi ≤ U) : (L : ℝ) ≤ Φ t ∧ Φ t ≤ (U : ℝ) := by
  obtain ⟨c, hL, hU⟩ := cond
  have h := phi_site_left hΦ hC hβπ hB hS ht r₁ r₂ n₁ n₂ c
  exact ⟨le_trans (by exact_mod_cast hL) h.1, le_trans h.2 (by exact_mod_cast hU)⟩

theorem phi_site_right_LU {β : ℝ} {lam : ℚ} {Φ : ℝ → ℝ} (hΦ : CapSpec β lam Φ)
    (hC : cos β = -(lam : ℝ)) (hβπ : β < π) (hβ0 : 0 < β) {Bt S0 : Iv} (hB : β ∈ᵢ Bt) (hS : sin β ∈ᵢ S0)
    {T : Iv} {t : ℝ} (ht : t ∈ᵢ T) (r₁ r₂ : ℚ) (n₁ n₂ : ℕ) (L U : ℚ)
    (cond : rightCond lam Bt S0 T r₁ r₂ n₁ n₂ ∧ L ≤ (ptDat lam Bt S0 r₂ n₂).VN.lo ∧
      (ptDat lam Bt S0 r₁ n₁).VN.hi ≤ U) : (L : ℝ) ≤ Φ t ∧ Φ t ≤ (U : ℝ) := by
  obtain ⟨c, hL, hU⟩ := cond
  have h := phi_site_right hΦ hC hβπ hβ0 hB hS ht r₁ r₂ n₁ n₂ c
  exact ⟨le_trans (by exact_mod_cast hL) h.1, le_trans h.2 (by exact_mod_cast hU)⟩

theorem phi_site_large_L {β : ℝ} {lam : ℚ} {Φ : ℝ → ℝ} (hΦ : CapSpec β lam Φ)
    (hC : cos β = -(lam : ℝ)) (hβπ : β < π) (hl0 : 0 ≤ lam) {Bt S0 : Iv} (hB : β ∈ᵢ Bt) (hS : sin β ∈ᵢ S0)
    {T : Iv} {t : ℝ} (ht : t ∈ᵢ T) (r₁ ε : ℚ) (n₁ n₂ : ℕ) (L : ℚ)
    (cond : largeCond lam Bt S0 T r₁ ε n₁ n₂ ∧ L ≤ 2 * lam * r₁) : (L : ℝ) ≤ Φ t := by
  obtain ⟨c, hL⟩ := cond
  have h := phi_site_large hΦ hC hβπ hl0 hB hS ht r₁ ε n₁ n₂ c
  refine le_trans ?_ h
  have : (L : ℝ) ≤ ((2 * lam * r₁ : ℚ) : ℝ) := by exact_mod_cast hL
  push_cast at this; exact this

end Dat
end Iv
end DiskProof
