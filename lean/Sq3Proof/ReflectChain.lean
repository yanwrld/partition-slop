import Sq3Proof.Reflect
import Sq3Proof.DidoPW

/-!
# Reflection for chains of `C¹` arcs (Lemma 3.3 for a boundary made of several walls)

`Reflect.lean` proves the reflection inequalities for a *single* `C¹` constant-speed arc.  The
boundary of a region of a split is in general a concatenation of several walls (two walls of a Y
meeting at the junction, with a corner of `120°` there).  Here the same inequalities are proved for a
chain (`List Arc`, consecutive, with corners allowed anywhere):

* `reflect_half_chain`: both ends on the real axis ⇒ `2π |A| ≤ ℓ²`;
* `reflect_corner_chain`: from the real axis to the imaginary axis ⇒ `π |A| ≤ ℓ²`.

Here `A` is the sum of the signed areas of the arcs (with respect to the origin, which lies on the
closing side, so that the closing segments contribute nothing) and `ℓ` the total length.
The proofs unfold the chain by the mirror image (twice for the corner) and apply
`chain_isoperimetric_abs`.
-/

open MeasureTheory Set Complex
open scoped Real

namespace Sq3Proof

noncomputable section

/-- Mirror image of an arc across the real axis, traversed backwards. -/
def Arc.mir (a : Arc) : Arc where
  z := mirrorRev a.z
  z' := mirrorRev' a.z'
  len := a.len
  pos := a.pos
  hd := mirrorRev_hasDerivAt a.hd
  hc := by
    have := a.hc
    unfold mirrorRev'
    fun_prop
  sp := fun t ht => by
    simp only [mirrorRev', norm_neg, Complex.norm_conj]
    exact a.sp (1 - t) ⟨by linarith [ht.2], by linarith [ht.1]⟩

/-- Mirror image of an arc across the imaginary axis, traversed backwards. -/
def Arc.mirI (a : Arc) : Arc where
  z := mirrorRevI a.z
  z' := mirrorRevI' a.z'
  len := a.len
  pos := a.pos
  hd := mirrorRevI_hasDerivAt a.hd
  hc := by
    have := a.hc
    unfold mirrorRevI'
    fun_prop
  sp := fun t ht => by
    simp only [mirrorRevI', Complex.norm_conj]
    exact a.sp (1 - t) ⟨by linarith [ht.2], by linarith [ht.1]⟩

lemma Arc.mir_z0 (a : Arc) : a.mir.z 0 = (starRingEnd ℂ) (a.z 1) := by
  simp [Arc.mir, mirrorRev]
lemma Arc.mir_z1 (a : Arc) : a.mir.z 1 = (starRingEnd ℂ) (a.z 0) := by
  simp [Arc.mir, mirrorRev]
lemma Arc.mir_area (a : Arc) : a.mir.area = a.area := mirrorRev_signedArea
lemma Arc.mirI_z0 (a : Arc) : a.mirI.z 0 = -(starRingEnd ℂ) (a.z 1) := by
  simp [Arc.mirI, mirrorRevI]
lemma Arc.mirI_z1 (a : Arc) : a.mirI.z 1 = -(starRingEnd ℂ) (a.z 0) := by
  simp [Arc.mirI, mirrorRevI]
lemma Arc.mirI_area (a : Arc) : a.mirI.area = a.area := mirrorRevI_area

lemma Chain.append : ∀ {l1 l2 : List Arc} {p q r : ℂ}, Chain p l1 q → Chain q l2 r →
    Chain p (l1 ++ l2) r
  | [], l2, p, q, r, h1, h2 => by
    have : p = q := h1
    subst this
    simpa using h2
  | a :: s, l2, p, q, r, h1, h2 => ⟨h1.1, Chain.append h1.2 h2⟩

/-- The reversed mirror image of a chain is a chain, from `c q` to `c p`. -/
lemma Chain.mirror {m : Arc → Arc} {c : ℂ → ℂ} (h0 : ∀ a, (m a).z 0 = c (a.z 1))
    (h1 : ∀ a, (m a).z 1 = c (a.z 0)) :
    ∀ {l : List Arc} {p q : ℂ}, Chain p l q → Chain (c q) ((l.map m).reverse) (c p)
  | [], p, q, h => by
    have : p = q := h
    subst this
    rfl
  | a :: r, p, q, h => by
    simp only [List.map_cons, List.reverse_cons]
    refine Chain.append (q := c (a.z 1)) (Chain.mirror h0 h1 h.2) ?_
    refine ⟨h0 a, ?_⟩
    show (m a).z 1 = c p
    rw [h1 a, h.1]

lemma total_append (l1 l2 : List Arc) : total (l1 ++ l2) = total l1 + total l2 := by
  simp [total]

lemma total_reverse_map {m : Arc → Arc} (hm : ∀ a, (m a).len = a.len) (l : List Arc) :
    total ((l.map m).reverse) = total l := by
  unfold total
  rw [List.map_reverse, List.sum_reverse, List.map_map]
  congr 1
  exact List.map_congr_left fun a _ => hm a

lemma sum_area_reverse_map {m : Arc → Arc} (hm : ∀ a, (m a).area = a.area) (l : List Arc) :
    (((l.map m).reverse).map Arc.area).sum = (l.map Arc.area).sum := by
  rw [List.map_reverse, List.sum_reverse, List.map_map]
  congr 1
  exact List.map_congr_left fun a _ => hm a

/-- **Half-plane reflection for chains.**  A chain of `C¹` constant-speed arcs with both ends on the
real axis has `2π |A| ≤ ℓ²`, `A` the sum of the signed areas, `ℓ` the total length. -/
theorem reflect_half_chain {l : List Arc} (hl : l ≠ []) {p q : ℂ} (hch : Chain p l q)
    (hp : p.im = 0) (hq : q.im = 0) :
    2 * π * |(l.map Arc.area).sum| ≤ (total l) ^ 2 := by
  have hcp : (starRingEnd ℂ) p = p := Complex.ext (by simp) (by simp [hp])
  have hcq : (starRingEnd ℂ) q = q := Complex.ext (by simp) (by simp [hq])
  have hM := Chain.mirror (m := Arc.mir) (c := starRingEnd ℂ) Arc.mir_z0 Arc.mir_z1 hch
  rw [hcp, hcq] at hM
  have hcl : Chain p (l ++ (l.map Arc.mir).reverse) p := Chain.append hch hM
  have hne : l ++ (l.map Arc.mir).reverse ≠ [] := by
    intro h
    exact hl (List.append_eq_nil_iff.1 h).1
  have key := chain_isoperimetric_abs hne hcl
  rw [List.map_append, List.sum_append, sum_area_reverse_map Arc.mir_area, total_append,
    total_reverse_map (m := Arc.mir) (fun a => rfl)] at key
  have hp0 := Real.pi_pos
  have e1 : |(l.map Arc.area).sum + (l.map Arc.area).sum| = 2 * |(l.map Arc.area).sum| := by
    rw [← two_mul, abs_mul]; norm_num
  rw [e1] at key
  nlinarith [key]

/-- **Corner (quarter-plane) reflection for chains.**  A chain of `C¹` constant-speed arcs from the
real axis to the imaginary axis (no angle condition) has `π |A| ≤ ℓ²`. -/
theorem reflect_corner_chain {l : List Arc} (hl : l ≠ []) {p q : ℂ} (hch : Chain p l q)
    (hp : p.im = 0) (hq : q.re = 0) :
    π * |(l.map Arc.area).sum| ≤ (total l) ^ 2 := by
  have hcq : -(starRingEnd ℂ) q = q := Complex.ext (by simp [hq]) (by simp)
  have hM := Chain.mirror (m := Arc.mirI) (c := fun z => -(starRingEnd ℂ) z) Arc.mirI_z0
    Arc.mirI_z1 hch
  simp only [hcq] at hM
  have hcl : Chain p (l ++ (l.map Arc.mirI).reverse) (-(starRingEnd ℂ) p) := Chain.append hch hM
  have hne : l ++ (l.map Arc.mirI).reverse ≠ [] := by
    intro h
    exact hl (List.append_eq_nil_iff.1 h).1
  have key := reflect_half_chain hne hcl hp (by simp [hp])
  rw [List.map_append, List.sum_append, sum_area_reverse_map Arc.mirI_area, total_append,
    total_reverse_map (m := Arc.mirI) (fun a => rfl)] at key
  have hp0 := Real.pi_pos
  have e1 : |(l.map Arc.area).sum + (l.map Arc.area).sum| = 2 * |(l.map Arc.area).sum| := by
    rw [← two_mul, abs_mul]; norm_num
  rw [e1] at key
  nlinarith [key]

end

end Sq3Proof
