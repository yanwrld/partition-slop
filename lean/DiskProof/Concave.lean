/-
  The concavity arguments of the disk proof (paper, Sections 5 and 6), with the
  capillary profile Φ an abstract concave function on [0, P] with Φ 0 = 0.
  The numerical inputs (the inequalities (S1)-(S6), the merge inequality, the
  chord slopes of the layout bound, the constants of the local lemma) appear as
  explicit hypotheses; they are checked in interval arithmetic by
  code/disk4/v2/explicit.py and hfam.py.  No axioms beyond Mathlib's.
-/
import Mathlib.Analysis.Convex.Function
import Mathlib.Algebra.Order.BigOperators.Group.Multiset
import Mathlib.Tactic

open Set

namespace DiskProof

variable {Φ : ℝ → ℝ} {S : Set ℝ}

/-- The workhorse: a concave function of an affine argument, plus an affine
function, is at least the smaller of its two endpoint values. -/
theorem endpoints (hΦ : ConcaveOn ℝ S Φ) {l r a κ α c k m lo : ℝ}
    (hlr : l ≤ r) (ha : a ∈ Icc l r) (hκ : 0 ≤ κ)
    (hlS : α * l + c ∈ S) (hrS : α * r + c ∈ S)
    (h1 : lo ≤ κ * Φ (α * l + c) + k * l + m) (h2 : lo ≤ κ * Φ (α * r + c) + k * r + m) :
    lo ≤ κ * Φ (α * a + c) + k * a + m := by
  rcases eq_or_lt_of_le hlr with h | h
  · have : a = l := by rcases ha with ⟨h1, h2⟩; subst h; linarith
    subst this; exact h1
  set s := (a - l) / (r - l) with hs
  have hrl : 0 < r - l := by linarith
  have s0 : 0 ≤ s := div_nonneg (by linarith [ha.1]) hrl.le
  have s1 : s ≤ 1 := (div_le_one hrl).mpr (by linarith [ha.2])
  have hae : a = (1 - s) * l + s * r := by rw [hs]; field_simp; ring
  have hconc := hΦ.2 hlS hrS (by linarith : (0:ℝ) ≤ 1 - s) s0 (by ring)
  have harg : (1 - s) • (α * l + c) + s • (α * r + c) = α * a + c := by
    rw [hae]; simp only [smul_eq_mul]; ring
  rw [harg] at hconc
  simp only [smul_eq_mul] at hconc
  have e1 := mul_le_mul_of_nonneg_left h1 (by linarith : (0:ℝ) ≤ 1 - s)
  have e2 := mul_le_mul_of_nonneg_left h2 s0
  have e3 := mul_le_mul_of_nonneg_left hconc hκ
  have hk : k * a = (1 - s) * (k * l) + s * (k * r) := by rw [hae]; ring
  nlinarith [e1, e2, e3, hk]

/-- Linear interpolation from below, without division:
`(r - a) Φ(l) + (a - l) Φ(r) ≤ (r - l) Φ(a)` for `a ∈ [l, r]`. -/
theorem interp (hΦ : ConcaveOn ℝ S Φ) {l r a : ℝ} (hl : l ∈ S) (hr : r ∈ S)
    (ha : a ∈ Icc l r) : (r - a) * Φ l + (a - l) * Φ r ≤ (r - l) * Φ a := by
  rcases eq_or_lt_of_le (ha.1.trans ha.2) with h | h
  · have : a = l := by rcases ha with ⟨h1, h2⟩; subst h; linarith
    subst this; subst h; simp
  set s := (a - l) / (r - l) with hs
  have hrl : 0 < r - l := by linarith
  have s0 : 0 ≤ s := div_nonneg (by linarith [ha.1]) hrl.le
  have s1 : s ≤ 1 := (div_le_one hrl).mpr (by linarith [ha.2])
  have hae : (1 - s) * l + s * r = a := by rw [hs]; field_simp; ring
  have hconc := hΦ.2 hl hr (by linarith : (0:ℝ) ≤ 1 - s) s0 (by ring)
  simp only [smul_eq_mul, hae] at hconc
  have := mul_le_mul_of_nonneg_left hconc hrl.le
  have e1 : (r - l) * (1 - s) = r - a := by rw [hs]; field_simp; ring
  have e2 : (r - l) * s = a - l := by rw [hs]; field_simp
  have e3 : (r - l) * ((1 - s) * Φ l + s * Φ r) = (r - a) * Φ l + (a - l) * Φ r := by
    rw [mul_add, ← mul_assoc, ← mul_assoc, e1, e2]
  linarith

/-- `Φ(c) ≥ (c/x) Φ(x)` for `0 ≤ c ≤ x ≤ P`, written without division. -/
theorem chord_zero {P : ℝ} (hΦ : ConcaveOn ℝ (Icc 0 P) Φ) (h0 : Φ 0 = 0) {c x : ℝ}
    (hc : 0 ≤ c) (hcx : c ≤ x) (hxP : x ≤ P) : c * Φ x ≤ x * Φ c := by
  have := interp hΦ (l := 0) (r := x) (a := c) ⟨le_rfl, by linarith⟩ ⟨by linarith, hxP⟩ ⟨hc, hcx⟩
  simpa [h0] using this

/-! ### Functions lying above their chords on an interval -/

/-- `f` lies above its chord on `[l, r]` (concavity tested against the two endpoints). -/
def ChordBelow (f : ℝ → ℝ) (l r : ℝ) : Prop :=
  ∀ T ∈ Icc l r, (r - T) * f l + (T - l) * f r ≤ (r - l) * f T

theorem ChordBelow.add {f g : ℝ → ℝ} {l r : ℝ} (hf : ChordBelow f l r) (hg : ChordBelow g l r) :
    ChordBelow (fun T => f T + g T) l r := by
  intro T hT; have := hf T hT; have := hg T hT; simp only; nlinarith

theorem ChordBelow.affine (k m l r : ℝ) : ChordBelow (fun T => k * T + m) l r := by
  intro T _; simp only; nlinarith

theorem ChordBelow.add_affine {f : ℝ → ℝ} {l r : ℝ} (hf : ChordBelow f l r) (k m : ℝ) :
    ChordBelow (fun T => f T + (k * T + m)) l r :=
  hf.add (ChordBelow.affine k m l r)

/-- A concave function of an affine argument lies above its chords. -/
theorem ChordBelow.of_concave (hΦ : ConcaveOn ℝ S Φ) {l r α c : ℝ}
    (hl : α * l + c ∈ S) (hr : α * r + c ∈ S) : ChordBelow (fun T => Φ (α * T + c)) l r := by
  intro T hT
  simp only
  rcases eq_or_lt_of_le (hT.1.trans hT.2) with h | h
  · have : T = l := by rcases hT with ⟨h1, h2⟩; subst h; linarith
    subst this; subst h; simp
  set s := (T - l) / (r - l) with hs
  have hrl : 0 < r - l := by linarith
  have s0 : 0 ≤ s := div_nonneg (by linarith [hT.1]) hrl.le
  have s1 : s ≤ 1 := (div_le_one hrl).mpr (by linarith [hT.2])
  have hTe : T = (1 - s) * l + s * r := by rw [hs]; field_simp; ring
  have hconc := hΦ.2 hl hr (by linarith : (0:ℝ) ≤ 1 - s) s0 (by ring)
  have harg : (1 - s) • (α * l + c) + s • (α * r + c) = α * T + c := by
    rw [hTe]; simp only [smul_eq_mul]; ring
  rw [harg] at hconc
  simp only [smul_eq_mul] at hconc
  have := mul_le_mul_of_nonneg_left hconc hrl.le
  have e1 : (r - l) * (1 - s) = r - T := by rw [hs]; field_simp; ring
  have e2 : (r - l) * s = T - l := by rw [hs]; field_simp
  have e3 : (r - l) * ((1 - s) * Φ (α * l + c) + s * Φ (α * r + c)) =
      (r - T) * Φ (α * l + c) + (T - l) * Φ (α * r + c) := by
    rw [mul_add, ← mul_assoc, ← mul_assoc, e1, e2]
  linarith

theorem ChordBelow.ge {f : ℝ → ℝ} {l r lo : ℝ} (hf : ChordBelow f l r) (hl : lo ≤ f l)
    (hr : lo ≤ f r) {T : ℝ} (hT : T ∈ Icc l r) : lo ≤ f T := by
  have h := hf T hT
  rcases eq_or_lt_of_le (hT.1.trans hT.2) with e | e
  · have : T = l := by rcases hT with ⟨h1, h2⟩; subst e; linarith
    rw [this]; exact hl
  have a1 := mul_le_mul_of_nonneg_left hl (by linarith [hT.2] : (0:ℝ) ≤ r - T)
  have a2 := mul_le_mul_of_nonneg_left hr (by linarith [hT.1] : (0:ℝ) ≤ T - l)
  by_contra hc; push Not at hc
  have := mul_lt_mul_of_pos_left hc (by linarith : (0:ℝ) < r - l)
  nlinarith

theorem ChordBelow.pos {f : ℝ → ℝ} {l r : ℝ} (hf : ChordBelow f l r) (hl : 0 ≤ f l)
    (hr : 0 < f r) {T : ℝ} (hT : T ∈ Icc l r) (hTl : l < T) : 0 < f T := by
  have h := hf T hT
  have a1 := mul_nonneg (by linarith [hT.2] : (0:ℝ) ≤ r - T) hl
  have a2 := mul_pos (by linarith : (0:ℝ) < T - l) hr
  by_contra hc; push Not at hc
  have := mul_nonpos_of_nonneg_of_nonpos (by linarith [hT.2] : (0:ℝ) ≤ r - l) hc
  linarith

/-! ### Chord bounds through the origin -/

section Origin

variable {P : ℝ} (hΦ : ConcaveOn ℝ (Icc 0 P) Φ) (h0 : Φ 0 = 0)
include hΦ h0

/-- Summed chord bound: for pieces `0 ≤ cᵢ ≤ y ≤ P`, `(Σ cᵢ) Φ(y) ≤ y Σ Φ(cᵢ)`. -/
theorem sum_chord {ι : Type*} (s : Finset ι) (c : ι → ℝ) {y : ℝ} (hc : ∀ i ∈ s, 0 ≤ c i)
    (hcy : ∀ i ∈ s, c i ≤ y) (hy : y ≤ P) : (∑ i ∈ s, c i) * Φ y ≤ y * ∑ i ∈ s, Φ (c i) := by
  rw [Finset.sum_mul, Finset.mul_sum]
  exact Finset.sum_le_sum fun i hi => chord_zero hΦ h0 (hc i hi) (hcy i hi) hy

/-- Pieces of total area `a`, the largest of area `x`, the others of total `T`:
their profile sum is at least `Φ(a - T̂) + Φ(T̂)` with `T̂ = min T (a/2)`. -/
theorem region_bound {ι : Type*} (s : Finset ι) (c : ι → ℝ) {x : ℝ}
    (hx0 : 0 ≤ x) (hc : ∀ i ∈ s, 0 ≤ c i) (hcx : ∀ i ∈ s, c i ≤ x)
    (hP : x + ∑ i ∈ s, c i ≤ P) :
    Φ ((x + ∑ i ∈ s, c i) - min (∑ i ∈ s, c i) ((x + ∑ i ∈ s, c i) / 2))
      + Φ (min (∑ i ∈ s, c i) ((x + ∑ i ∈ s, c i) / 2)) ≤ Φ x + ∑ i ∈ s, Φ (c i) := by
  set T := ∑ i ∈ s, c i with hTdef
  have hT0 : 0 ≤ T := Finset.sum_nonneg hc
  rcases le_or_gt T x with hTx | hTx
  · have hm : min T ((x + T) / 2) = T := min_eq_left (by linarith)
    rw [hm, show x + T - T = x by ring]
    suffices Φ T ≤ ∑ i ∈ s, Φ (c i) by linarith
    rcases eq_or_lt_of_le hT0 with hz | hpos
    · have hall : ∀ i ∈ s, c i = 0 := (Finset.sum_eq_zero_iff_of_nonneg hc).mp hz.symm
      rw [← hz, h0]
      rw [Finset.sum_eq_zero fun i hi => by rw [hall i hi, h0]]
    · have hci : ∀ i ∈ s, c i ≤ T := fun i hi => Finset.single_le_sum hc hi
      have := sum_chord hΦ h0 s c hc hci (by linarith)
      rw [← hTdef] at this
      nlinarith
  · have hx0 : 0 ≤ x := by
      by_contra hneg; push Not at hneg
      have hall : ∀ i ∈ s, c i ≤ 0 := fun i hi => (hcx i hi).trans hneg.le
      have : T ≤ 0 := Finset.sum_nonpos hall
      linarith
    have hm : min T ((x + T) / 2) = (x + T) / 2 := min_eq_right (by linarith)
    rw [hm, show x + T - (x + T) / 2 = (x + T) / 2 by ring]
    rcases eq_or_lt_of_le hx0 with hz | hxpos
    · have hall : ∀ i ∈ s, c i ≤ 0 := fun i hi => (hcx i hi).trans hz.symm.le
      have : T ≤ 0 := Finset.sum_nonpos hall
      linarith
    have h1 := sum_chord hΦ h0 s c hc hcx (by linarith)
    rw [← hTdef] at h1
    have h2 := chord_zero hΦ h0 hx0 (by linarith : x ≤ (x + T) / 2) (by linarith)
    have : x * (2 * Φ ((x + T) / 2)) ≤ x * (Φ x + ∑ i ∈ s, Φ (c i)) := by nlinarith
    have := le_of_mul_le_mul_left this hxpos
    linarith

omit h0 in
/-- Two-piece profile sums grow toward the even split: `T ↦ Φ(a-T) + Φ(T)` is
nondecreasing on `[0, a/2]`. -/
theorem split_mono {a T₁ T₂ : ℝ} (h1 : 0 ≤ T₁) (h12 : T₁ ≤ T₂) (h2 : T₂ ≤ a / 2) (ha : a ≤ P) :
    Φ (a - T₁) + Φ T₁ ≤ Φ (a - T₂) + Φ T₂ := by
  have hA : ChordBelow (fun T => Φ ((-1) * T + a)) T₁ (a - T₁) :=
    ChordBelow.of_concave hΦ ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩
  have hB : ChordBelow (fun T => Φ (1 * T + 0)) T₁ (a - T₁) :=
    ChordBelow.of_concave hΦ ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩
  have := (hA.add hB).ge (lo := Φ (a - T₁) + Φ T₁) (by simp; ring_nf; linarith)
    (by simp; ring_nf; linarith) (T := T₂) ⟨h12, by linarith⟩
  simp at this; ring_nf at this ⊢; linarith

/-- Merging: if `I(t₀) > 4 μ t₀` then `I(T)/4 > μ T` for `0 < T ≤ t₀`. -/
theorem merge {μ t₀ T : ℝ} (hM : 4 * μ * t₀ < Φ t₀) (hT : 0 < T) (hTt : T ≤ t₀)
    (ht : t₀ ≤ P) : μ * T < Φ T / 4 := by
  have := chord_zero hΦ h0 hT.le hTt ht
  have ht0 : 0 < t₀ := lt_of_lt_of_le hT hTt
  nlinarith [mul_lt_mul_of_pos_left hM hT]

end Origin

/-! ### The stray-area bound (Proposition stray)

`P` plays the role of `π`, `q` of `π/4`; `pen a = μ|a-q| + ν(a-q)`.  The six
hypotheses `S1`-`S6` are the paper's inequalities (S1)-(S6). -/

section Stray

variable {P q t₀ μ ν B : ℝ}
  (hΦ : ConcaveOn ℝ (Icc 0 P) Φ) (h0 : Φ 0 = 0)
  (ht : 0 < t₀) (hqt : 2 * t₀ ≤ q) (hqP : q + t₀ ≤ P) (hB : 0 ≤ B)
  (S1 : Φ q < (μ - ν) * q)
  (S2 : Φ q < Φ P + (μ + ν) * (P - q))
  (S3 : B < (μ - ν) * (q - t₀) + 2 * Φ (t₀ / 2) - Φ q)
  (S4 : B < (μ - ν) * (q - 2 * t₀) + 2 * Φ t₀ - Φ q)
  (S5 : B < Φ (q - t₀) + Φ t₀ - Φ q)
  (S6 : B < (μ + ν) * (P - q) + Φ (P - t₀) + Φ t₀ - Φ q)

/-- The penalty. -/
def pen (μ ν q a : ℝ) : ℝ := μ * |a - q| + ν * (a - q)

theorem pen_left {a : ℝ} (h : a ≤ q) : pen μ ν q a = (ν - μ) * a + (μ - ν) * q := by
  unfold pen; rw [abs_of_nonpos (by linarith)]; ring

theorem pen_right {a : ℝ} (h : q ≤ a) : pen μ ν q a = (μ + ν) * a - (μ + ν) * q := by
  unfold pen; rw [abs_of_nonneg (by linarith)]; ring

omit h0 in
include hΦ in
theorem cb_id {l r : ℝ} (hl : 0 ≤ l) (hlr : l ≤ r) (hr : r ≤ P) : ChordBelow Φ l r := by
  have h := ChordBelow.of_concave hΦ (α := 1) (c := 0) (l := l) (r := r)
    ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩
  intro T hT; simpa using h T hT

omit h0 in
include hΦ in
theorem cb_refl {a l r : ℝ} (hl : 0 ≤ a - r) (hlr : l ≤ r) (hr : a - l ≤ P) :
    ChordBelow (fun T => Φ (a - T)) l r := by
  have h := ChordBelow.of_concave hΦ (α := -1) (c := a) (l := l) (r := r)
    ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩
  intro T hT; have := h T hT; simp only [neg_one_mul, neg_add_eq_sub] at this; exact this

omit h0 in
include hΦ in
theorem cb_shift {c l r : ℝ} (hl : 0 ≤ l - c) (hlr : l ≤ r) (hr : r - c ≤ P) :
    ChordBelow (fun T => Φ (T - c)) l r := by
  have h := ChordBelow.of_concave hΦ (α := 1) (c := -c) (l := l) (r := r)
    ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩
  intro T hT; have := h T hT; simp only [one_mul, ← sub_eq_add_neg] at this; exact this

omit h0 in
include hΦ in
theorem cb_half {l r : ℝ} (hl : 0 ≤ l) (hlr : l ≤ r) (hr : r ≤ 2 * P) :
    ChordBelow (fun T => Φ (T / 2)) l r := by
  have h := ChordBelow.of_concave hΦ (α := 1 / 2) (c := 0) (l := l) (r := r)
    ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩
  intro T hT; have := h T hT
  have e : ∀ x : ℝ, 1 / 2 * x + 0 = x / 2 := fun x => by ring
  simp only [e] at this; exact this

theorem ChordBelow.pos2 {f : ℝ → ℝ} {l r : ℝ} (hf : ChordBelow f l r) (hl : 0 < f l)
    (hr : 0 < f r) {T : ℝ} (hT : T ∈ Icc l r) : 0 < f T :=
  lt_of_lt_of_le (lt_min hl hr) (hf.ge (min_le_left _ _) (min_le_right _ _) hT)

include hΦ h0 ht hqt hqP S1 S2 in
/-- `ψ(a) = pen(a) + Φ(a) ≥ Φ(q)` on `[0, P]`. -/
theorem psi_ge {a : ℝ} (ha0 : 0 ≤ a) (haP : a ≤ P) : Φ q ≤ pen μ ν q a + Φ a := by
  rcases le_total a q with h | h
  · rw [pen_left h]
    have := ((cb_id hΦ le_rfl (by linarith) (by linarith : q ≤ P)).add_affine (ν - μ)
      ((μ - ν) * q)).ge (lo := Φ q) (by simp only [h0]; linarith) (by linarith)
      (T := a) ⟨ha0, h⟩
    linarith
  · rw [pen_right h]
    have := ((cb_id hΦ (by linarith) (by linarith : q ≤ P) le_rfl).add_affine (μ + ν)
      (-((μ + ν) * q))).ge (lo := Φ q) (by linarith) (by linarith)
      (T := a) ⟨h, haP⟩
    linarith

include hΦ ht hqt hqP S4 S5 S6 in
omit h0 in
theorem f_pos {a : ℝ} (ha : 2 * t₀ ≤ a) (haP : a ≤ P) :
    0 < pen μ ν q a + Φ (a - t₀) + Φ t₀ - Φ q - B := by
  rcases le_total a q with h | h
  · rw [pen_left h]
    have := ((cb_shift hΦ (c := t₀) (by linarith) hqt (by linarith)).add_affine (ν - μ)
      ((μ - ν) * q + Φ t₀ - Φ q - B)).pos2 (by ring_nf; ring_nf at S4; linarith)
      (by linarith) (T := a) ⟨ha, h⟩
    linarith
  · rw [pen_right h]
    have := ((cb_shift hΦ (c := t₀) (by linarith) (by linarith : q ≤ P) (by linarith)).add_affine
      (μ + ν) (-((μ + ν) * q) + Φ t₀ - Φ q - B)).pos2 (by linarith)
      (by linarith) (T := a) ⟨h, haP⟩
    linarith

include hΦ h0 ht hqt hqP S1 S3 S4 in
/-- The profile `P(a) = pen(a) + 2Φ(a/2) - Φ(q)` beats `(B/t₀) min(a, t₀)` on `(0, 2t₀]`. -/
theorem two_halves {a : ℝ} (ha0 : 0 ≤ a) (ha : a ≤ 2 * t₀) :
    B / t₀ * min a t₀ < pen μ ν q a + 2 * Φ (a / 2) - Φ q := by
  have hq : a ≤ q := by linarith
  rw [pen_left hq]
  have hB' : B / t₀ * t₀ = B := div_mul_cancel₀ B ht.ne'
  rcases le_total a t₀ with h | h
  · rw [min_eq_left h]
    have := (((cb_half hΦ le_rfl ht.le (by linarith)).add (cb_half hΦ le_rfl ht.le
      (by linarith))).add_affine (ν - μ - B / t₀) ((μ - ν) * q - Φ q)).pos2
      (by simp only [zero_div, h0]; linarith) (by linarith) (T := a) ⟨ha0, h⟩
    linarith
  · rw [min_eq_right h]
    have := (((cb_half hΦ ht.le (by linarith) (by linarith)).add (cb_half hΦ ht.le
      (by linarith) (by linarith))).add_affine (ν - μ) ((μ - ν) * q - Φ q - B)).pos2
      (by linarith) (by rw [show 2 * t₀ / 2 = t₀ by ring]; linarith) (T := a) ⟨h, ha⟩
    linarith

include hΦ h0 ht hqt hqP hB S1 S2 S3 S4 S5 S6 in
/-- The stray inequality: for `0 < T ≤ a ≤ P`,
`pen(a) + Φ(a - T̂) + Φ(T̂) - Φ(q) > (B/t₀) min(T, t₀)`, `T̂ = min T (a/2)`. -/
theorem stray {a T : ℝ} (hT : 0 < T) (hTa : T ≤ a) (haP : a ≤ P) :
    B / t₀ * min T t₀ < pen μ ν q a + Φ (a - min T (a / 2)) + Φ (min T (a / 2)) - Φ q := by
  have hBt : 0 ≤ B / t₀ := div_nonneg hB ht.le
  have hB' : B / t₀ * t₀ = B := div_mul_cancel₀ B ht.ne'
  have hpsi := psi_ge hΦ h0 ht hqt hqP S1 S2 (by linarith : 0 ≤ a) haP
  -- `ε(T') = pen a + Φ(a - T') + Φ(T') - Φ q - (B/t₀) T'` lies above its chords
  have heps : ∀ r, r ≤ a / 2 → 0 ≤ r → ChordBelow (fun T' => Φ (a - T') + Φ T' +
      (-(B / t₀) * T' + (pen μ ν q a - Φ q))) 0 r := fun r hr hr0 =>
    ((cb_refl hΦ (by linarith) hr0 (by linarith)).add (cb_id hΦ le_rfl hr0
      (by linarith))).add_affine _ _
  rcases le_total (2 * t₀) a with hA | hA
  · -- large region
    have hf := f_pos hΦ ht hqt hqP S4 S5 S6 hA haP
    rcases le_total t₀ T with hT1 | hT1
    · rw [min_eq_right hT1]
      have hm : t₀ ≤ min T (a / 2) := le_min hT1 (by linarith)
      have := split_mono hΦ ht.le hm (min_le_right _ _) haP
      linarith
    · rw [min_eq_left hT1, min_eq_left (by linarith : T ≤ a / 2)]
      have := (heps t₀ (by linarith) ht.le).pos (by simp only [sub_zero, h0]; linarith)
        (by linarith) (T := T) ⟨hT.le, hT1⟩ hT
      linarith
  · -- small region
    have hP2 := two_halves hΦ h0 ht hqt hqP S1 S3 S4 (by linarith : 0 ≤ a) hA
    rcases le_total T (a / 2) with hT1 | hT1
    · rw [min_eq_left hT1, min_eq_left (by linarith : T ≤ t₀)]
      have hmin : a / 2 ≤ min a t₀ := le_min (by linarith) (by linarith)
      have h2 := mul_le_mul_of_nonneg_left hmin hBt
      have := (heps (a / 2) le_rfl (by linarith)).pos (by simp only [sub_zero, h0]; linarith)
        (by rw [show a - a / 2 = a / 2 by ring]; linarith) (T := T) ⟨hT.le, hT1⟩ hT
      linarith
    · rw [min_eq_right hT1, show a - a / 2 = a / 2 by ring]
      have h2 := mul_le_mul_of_nonneg_left (min_le_min_right t₀ hTa) hBt
      linarith

end Stray

/-! ### Summation over the regions, merging, and the window -/

/-- If each region's excess `ρᵢ` beats `(B/t₀) min(Tᵢ, t₀)`, strictly when `Tᵢ > 0`,
and the excesses add up to at most `B > 0`, the total stray area is below `t₀`. -/
theorem stray_total {ι : Type*} (s : Finset ι) (ρ T : ι → ℝ) {B t₀ : ℝ} (hB : 0 < B)
    (ht : 0 < t₀) (hT : ∀ i ∈ s, 0 ≤ T i) (hle : ∀ i ∈ s, B / t₀ * min (T i) t₀ ≤ ρ i)
    (hlt : ∀ i ∈ s, 0 < T i → B / t₀ * min (T i) t₀ < ρ i) (hsum : ∑ i ∈ s, ρ i ≤ B) :
    ∑ i ∈ s, T i < t₀ := by
  by_contra hc; push Not at hc
  have hpos : 0 < ∑ i ∈ s, T i := lt_of_lt_of_le ht hc
  obtain ⟨j, hj, hTj⟩ : ∃ j ∈ s, 0 < T j := by
    by_contra hn; push Not at hn
    have : ∑ i ∈ s, T i ≤ 0 := Finset.sum_nonpos hn
    linarith
  have hstrict : ∑ i ∈ s, B / t₀ * min (T i) t₀ < ∑ i ∈ s, ρ i :=
    Finset.sum_lt_sum hle ⟨j, hj, hlt j hj hTj⟩
  have hmin : t₀ ≤ ∑ i ∈ s, min (T i) t₀ := by
    by_cases hbig : ∃ k ∈ s, t₀ ≤ T k
    · obtain ⟨k, hk, hTk⟩ := hbig
      have := Finset.single_le_sum (f := fun i => min (T i) t₀)
        (fun i hi => le_min (hT i hi) ht.le) hk
      simp only [min_eq_right hTk] at this; exact this
    · push Not at hbig
      rw [Finset.sum_congr rfl fun i hi => min_eq_left (hbig i hi).le]; exact hc
  rw [← Finset.mul_sum] at hstrict
  have : B / t₀ * t₀ ≤ B / t₀ * ∑ i ∈ s, min (T i) t₀ :=
    mul_le_mul_of_nonneg_left hmin (div_nonneg hB.le ht.le)
  rw [div_mul_cancel₀ B ht.ne'] at this
  linarith

/-- Merging the stray clusters: wall saved `I(T)/4 > μT`, penalty increase at most `μT`. -/
theorem merge_wins {L L' D D' μ IT T : ℝ} (hμ : 0 ≤ μ) (hL : L' ≤ L - IT / 4)
    (hD : D' ≤ D + T) (hI : μ * T < IT / 4) : L' + μ * D' < L + μ * D := by
  nlinarith [mul_le_mul_of_nonneg_left hD hμ]

/-- Linearization on the area window: if the chords of a concave `f` from `q` to the
window ends have slopes within `±μ`, then `f(a) + μ|a - q| ≥ f(q)` on the window. -/
theorem linearize (hΦ : ConcaveOn ℝ S Φ) {w₁ w₂ q μ : ℝ}
    (hw₁ : w₁ ∈ S) (hw₂ : w₂ ∈ S) (hq : q ∈ S)
    (s₁ : Φ q ≤ Φ w₁ + μ * (q - w₁)) (s₂ : Φ q ≤ Φ w₂ + μ * (w₂ - q))
    {a : ℝ} (ha : a ∈ Icc w₁ w₂) : Φ q ≤ Φ a + μ * |a - q| := by
  have cb : ∀ l r, l ∈ S → r ∈ S → ChordBelow Φ l r := fun l r hl hr => by
    have h := ChordBelow.of_concave hΦ (α := 1) (c := 0) (l := l) (r := r)
      (by simpa using hl) (by simpa using hr)
    intro T hT; simpa using h T hT
  rcases le_total a q with h | h
  · rw [abs_of_nonpos (by linarith)]
    have := ((cb w₁ q hw₁ hq).add_affine (-μ) (μ * q)).ge (lo := Φ q) (by linarith)
      (by linarith) (T := a) ⟨ha.1, h⟩
    linarith
  · rw [abs_of_nonneg (by linarith)]
    have := ((cb q w₂ hq hw₂).add_affine μ (-(μ * q))).ge (lo := Φ q) (by linarith)
      (by linarith) (T := a) ⟨h, ha.2⟩
    linarith

/-! ### Arithmetic of the local lemma near the H partition -/

/-- With `Σ dᵢ = 0` and `Δ = ½ Σ |dᵢ|`, every `|dⱼ| ≤ Δ`. -/
theorem abs_le_half_sum {ι : Type*} [DecidableEq ι] (s : Finset ι) (d : ι → ℝ)
    (h0 : ∑ i ∈ s, d i = 0) {j : ι} (hj : j ∈ s) : 2 * |d j| ≤ ∑ i ∈ s, |d i| := by
  have e1 := Finset.add_sum_erase s d hj
  have e2 := Finset.add_sum_erase s (fun i => |d i|) hj
  have h3 : |∑ i ∈ s.erase j, d i| ≤ ∑ i ∈ s.erase j, |d i| := Finset.abs_sum_le_sum_abs _ _
  have h4 : ∑ i ∈ s.erase j, d i = -d j := by linarith
  rw [h4, abs_neg] at h3
  linarith

/-- With `Σ dᵢ = 0` and weights in `[m, m + ϖ]`, `Σ pᵢ dᵢ ≥ -ϖ · ½ Σ|dᵢ|`. -/
theorem weighted_ge {ι : Type*} (s : Finset ι) (d p : ι → ℝ) {m ϖ : ℝ}
    (h0 : ∑ i ∈ s, d i = 0) (hp : ∀ i ∈ s, m ≤ p i ∧ p i ≤ m + ϖ) :
    -ϖ * ((∑ i ∈ s, |d i|) / 2) ≤ ∑ i ∈ s, p i * d i := by
  have shift : ∑ i ∈ s, p i * d i = ∑ i ∈ s, (p i - m) * d i := by
    have : ∑ i ∈ s, (p i - m) * d i = ∑ i ∈ s, p i * d i - m * ∑ i ∈ s, d i := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]; congr 1; ext i; ring
    rw [this, h0]; ring
  have term : ∀ i ∈ s, ϖ * ((d i - |d i|) / 2) ≤ (p i - m) * d i := by
    intro i hi
    obtain ⟨hl, hr⟩ := hp i hi
    rcases le_total 0 (d i) with hd | hd
    · rw [abs_of_nonneg hd]; simp only [sub_self, zero_div, mul_zero]
      exact mul_nonneg (by linarith) hd
    · rw [abs_of_nonpos hd]
      have : (d i - -d i) / 2 = d i := by ring
      rw [this]; nlinarith
  have := Finset.sum_le_sum term
  rw [← Finset.mul_sum, ← Finset.sum_div, Finset.sum_sub_distrib, h0] at this
  rw [shift]; linarith

/-- The local lemma's final inequality:
`F - L* = (G - G*) + Σ p̃ᵢ(aᵢ - q) + μΔ ≥ (μ - ϖ - κ‖R₀‖/(1-δ)) Δ`. -/
theorem local_lemma {F Lstar dG W μ ϖ κ R δ e Dmax Δ : ℝ}
    (hF : F - Lstar = dG + W + μ * Δ) (hW : -ϖ * Δ ≤ W) (hG : |dG| ≤ κ * e)
    (he : e ≤ R * Dmax / (1 - δ)) (hD : Dmax ≤ Δ) (hκ : 0 ≤ κ) (hR : 0 ≤ R)
    (hδ : δ < 1) :
    (μ - ϖ - κ * R / (1 - δ)) * Δ ≤ F - Lstar := by
  have h1δ : 0 < 1 - δ := by linarith
  have hRD : R * Dmax / (1 - δ) ≤ R * Δ / (1 - δ) :=
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hD hR) h1δ.le
  have h2 : κ * e ≤ κ * (R * Δ / (1 - δ)) := mul_le_mul_of_nonneg_left (he.trans hRD) hκ
  have h3 : κ * (R * Δ / (1 - δ)) = κ * R / (1 - δ) * Δ := by ring
  have h4 := neg_abs_le dG
  nlinarith

/-- A region with largest component `x` and other components `cᵢ` (area `a = x + Σcᵢ`)
satisfies the stray inequality with `T = Σcᵢ` (Proposition stray, both halves). -/
theorem region_stray {P q t₀ μ ν B : ℝ}
    (hΦ : ConcaveOn ℝ (Icc 0 P) Φ) (h0 : Φ 0 = 0)
    (ht : 0 < t₀) (hqt : 2 * t₀ ≤ q) (hqP : q + t₀ ≤ P) (hB : 0 ≤ B)
    (S1 : Φ q < (μ - ν) * q)
    (S2 : Φ q < Φ P + (μ + ν) * (P - q))
    (S3 : B < (μ - ν) * (q - t₀) + 2 * Φ (t₀ / 2) - Φ q)
    (S4 : B < (μ - ν) * (q - 2 * t₀) + 2 * Φ t₀ - Φ q)
    (S5 : B < Φ (q - t₀) + Φ t₀ - Φ q)
    (S6 : B < (μ + ν) * (P - q) + Φ (P - t₀) + Φ t₀ - Φ q)
    {ι : Type*} (s : Finset ι) (c : ι → ℝ) {x : ℝ} (hx0 : 0 ≤ x)
    (hc : ∀ i ∈ s, 0 ≤ c i) (hcx : ∀ i ∈ s, c i ≤ x) (haP : x + ∑ i ∈ s, c i ≤ P) :
    let a := x + ∑ i ∈ s, c i
    let T := ∑ i ∈ s, c i
    let ρ := pen μ ν q a + Φ x + ∑ i ∈ s, Φ (c i) - Φ q
    B / t₀ * min T t₀ ≤ ρ ∧ (0 < T → B / t₀ * min T t₀ < ρ) := by
  intro a T ρ
  have hrb := region_bound hΦ h0 s c hx0 hc hcx haP
  have hT0 : 0 ≤ T := Finset.sum_nonneg hc
  have hstrict : 0 < T → B / t₀ * min T t₀ < ρ := fun hT => by
    have := stray hΦ h0 ht hqt hqP hB S1 S2 S3 S4 S5 S6 hT (by simp only [T]; linarith) haP
    simp only [ρ]; linarith
  refine ⟨?_, hstrict⟩
  rcases eq_or_lt_of_le hT0 with hz | hpos
  · rw [← hz, min_eq_left ht.le, mul_zero]
    have hall : ∀ i ∈ s, c i = 0 := (Finset.sum_eq_zero_iff_of_nonneg hc).mp hz.symm
    have hsum : ∑ i ∈ s, Φ (c i) = 0 := Finset.sum_eq_zero fun i hi => by rw [hall i hi, h0]
    have hxa : x = a := by
      have : ∑ i ∈ s, c i = 0 := hz.symm
      simp only [a, this, add_zero]
    have := psi_ge hΦ h0 ht hqt hqP S1 S2 (a := a) (by rw [← hxa]; exact hx0) haP
    simp only [ρ]; rw [hsum, hxa]; linarith
  · exact (hstrict hpos).le

end DiskProof
