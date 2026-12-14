/-
  Logical skeleton of the proof of Theorem 1.1 (`thm:main`) of `papers/square3.tex`.

  No geometry is formalized here.  A class-`A` split is replaced by its *combinatorial type*
  (`Layout`, `LayoutA`), carrying exactly the numerical consequences of the geometric lemmas
  (Lemmas A, C, E, F (F: long version, git 6ca82d6~1), Euler count, the unfolding of Section 6 ...) as fields.  Everything that
  is proved (EasyCases, Stray, MainCase) is then chained, and the two main-case inequalities
  (Lemma G, main case of Theorem alpha) enter as explicit `∀`-hypotheses, discharged at the end of this
  file by the hand proofs of `LemmaG.lean`.
-/
import Sq3Proof.EasyCases
import Sq3Proof.Stray
import Sq3Proof.MainCase
import Sq3Proof.LemmaG
open Real

namespace Sq3Proof

/-- The function `Φ_δ` of Theorem `thm:alpha`: `Φ` with `1/3` replaced by `α₁`, `α₂` in the two side
terms (an alias of `PhiA` from `LemmaG`). -/
noncomputable def PhiAlpha (α1 α2 x y b : ℝ) : ℝ := PhiA α1 α2 x y b

/-- Statement of Lemma `lem:G` (Section 6): `Φ ≥ Lstar` on the open unit square. -/
def LemmaGStmt : Prop :=
  ∀ {x y b : ℝ}, 0 < x → x < 1 → 0 < y → y < 1 → Lstar ≤ Phi x y b

/-- Statement of the main case of Theorem `thm:alpha` (`Ψ ≥ Lstar`) for `K ≥ 1`. -/
def AlphaMainStmt : Prop :=
  ∀ {d1 d2 K x y b : ℝ}, 1 ≤ K → 0 < x → x < 1 → 0 < y → y < 1 →
    Lstar ≤ PhiAlpha (1 / 3 + d1) (1 / 3 + d2) x y b + K * (|d1| + |d2| + |d1 + d2|)

/-! ### Combinatorial types, equal areas (Theorem `thm:classA`) -/

/-- Combinatorial type of a class-`A` split of total wall length `L` into three regions of area
`1/3` (Sections 3-6).  Each constructor records, as fields, the *consequences* of the geometric
lemmas for that type; none of these fields is proved here.  `Layout` is produced by the geometric
classification `Prop. count` (Euler's formula) + Section 5 case analysis. -/
inductive Layout (L : ℝ) : Type
  /-- A region is an island (a closed wall curve bounding one region).  Field: Lemma `lem:F` (long version, git 6ca82d6~1; islands are inside Prop. 5.1 now)
  (isoperimetric inequality for the island of area `1/3`): `L ≥ 2√(π/3)`. -/
  | island (hL : 2 * √(π / 3) ≤ L)
  /-- Two cross-walls (Prop. `prop:count`, `nJ = 0`).  Fields: `L ≥ P₁ + P₂` (the walls are
  disjoint) and `Pᵢ ≥ 1` (Lemma `lem:E`, one-arc table). -/
  | crossWalls (P1 P2 : ℝ) (hL : L ≥ P1 + P2) (h1 : 1 ≤ P1) (h2 : 1 ≤ P2)
  /-- A Y with two ends on a closed side, third end off it (Section 5).  Fields: `2L ≥ ΣPᵢ`
  (`eq:2L`, each wall borders two regions), `P₁ ≥ √(2π/3)` (Lemma `lem:C`, region touching the
  side at two corner-like ends), `P₂, P₃ ≥ 1` (Lemma `lem:E`). -/
  | yOneSide (P1 P2 P3 : ℝ) (hL : 2 * L ≥ P1 + P2 + P3) (h1 : √(2 * π / 3) ≤ P1)
      (h2 : 1 ≤ P2) (h3 : 1 ≤ P3)
  /-- A Y with all three ends on one closed side.  Fields: `2L ≥ ΣPᵢ`, `P₁,P₂ ≥ √(2π/3)`
  (Lemma `lem:C`), `P₃ ≥ 1` (Lemma `lem:E`). -/
  | yAllOneSide (P1 P2 P3 : ℝ) (hL : 2 * L ≥ P1 + P2 + P3) (h1 : √(2 * π / 3) ≤ P1)
      (h2 : √(2 * π / 3) ≤ P2) (h3 : 1 ≤ P3)
  /-- Main case (Section 6): Y with ends on three different sides.  After the unfolding/Dido
  argument, the junction `(x,y)` and the area `b` lie in the open unit square (`b` real) and
  `L ≥ Φ(x,y,b)` (`eq:Phi`; Lemma `lem:D` (long version) + unfolding + area constraints). -/
  | yThreeSides (x y b : ℝ) (hx0 : 0 < x) (hx1 : x < 1) (hy0 : 0 < y) (hy1 : y < 1)
      (hL : Phi x y b ≤ L)

/-- Theorem `thm:classA` (tidy splits), inequality part: every layout has `L ≥ Lstar`.
The hypothesis `lemmaG_hand` is Lemma `lem:G`. -/
theorem theorem_7_2 (lemmaG_hand : LemmaGStmt) {L : ℝ} (lay : Layout L) : Lstar ≤ L := by
  cases lay with
  | island hL => linarith [island_gt]
  | crossWalls P1 P2 hL h1 h2 => exact (cross_walls_gt L P1 P2 hL h1 h2).le
  | yOneSide P1 P2 P3 hL h1 h2 h3 => exact (Y_one_side L P1 P2 P3 hL h1 h2 h3).2.le
  | yAllOneSide P1 P2 P3 hL h1 h2 h3 => exact (Y_all_one_side L P1 P2 P3 hL h1 h2 h3).2.le
  | yThreeSides x y b hx0 hx1 hy0 hy1 hL => exact (lemmaG_hand hx0 hx1 hy0 hy1).trans hL

/-! ### Combinatorial types, unequal areas (Theorem `thm:alpha`) -/

/-- As `Layout`, for areas `1/3 + δᵢ`, `|δᵢ| ≤ 0.0919`, `δ₁+δ₂+δ₃ = 0`; lower bounds now come
from the unequal-area versions (Lemmas A, C, E with area `α`, see proof of `thm:alpha`). -/
inductive LayoutA (L δ1 δ2 δ3 : ℝ) : Type
  /-- Island: Lemma `lem:A` with area `≥ 0.2413`: `L ≥ 2√(0.2413 π)`. -/
  | island (hL : 2 * √(0.2413 * π) ≤ L)
  /-- Two cross-walls with end faces of areas `α₁, α₂ ∈ {1/3+δᵢ}` (two of the three regions):
  `L ≥ P₁+P₂`, `Pᵢ ≥ e(αᵢ)` (one-arc bound for unequal areas). -/
  | crossWalls (P1 P2 α1 α2 : ℝ) (hα1 : α1 ∈ ({1 / 3 + δ1, 1 / 3 + δ2, 1 / 3 + δ3} : Set ℝ))
      (hα2 : α2 ∈ ({1 / 3 + δ1, 1 / 3 + δ2, 1 / 3 + δ3} : Set ℝ))
      (hL : L ≥ P1 + P2) (h1 : eArc α1 ≤ P1) (h2 : eArc α2 ≤ P2)
  /-- Y with two ends on a closed side, third end off it: region `i` pays `√(2π αᵢ)`
  (Lemma `lem:C`), the others `e(α)`; `2L ≥ ΣP`.  Regions are labelled so that region 1 is the
  corner region (relabelling permutes `δ`). -/
  | yOneSide (P1 P2 P3 : ℝ) (hL : 2 * L ≥ P1 + P2 + P3)
      (h1 : √(2 * π * (1 / 3 + δ1)) ≤ P1) (h2 : eArc (1 / 3 + δ2) ≤ P2)
      (h3 : eArc (1 / 3 + δ3) ≤ P3)
  /-- Y with all three ends on one closed side: regions 1, 2 pay `√(2πα)`, region 3 pays `e(α)`. -/
  | yAllOneSide (P1 P2 P3 : ℝ) (hL : 2 * L ≥ P1 + P2 + P3)
      (h1 : √(2 * π * (1 / 3 + δ1)) ≤ P1) (h2 : √(2 * π * (1 / 3 + δ2)) ≤ P2)
      (h3 : eArc (1 / 3 + δ3) ≤ P3)
  /-- Main case: unfolding with areas `α₁ = 1/3+δ₁`, `α₂ = 1/3+δ₂` gives `L ≥ Φ_δ(x,y,b)`
  (`δ₃ = -δ₁-δ₂` is used in the conclusion). -/
  | yThreeSides (x y b : ℝ) (hx0 : 0 < x) (hx1 : x < 1) (hy0 : 0 < y) (hy1 : y < 1)
      (hL : PhiAlpha (1 / 3 + δ1) (1 / 3 + δ2) x y b ≤ L)

/-- Theorem `thm:alpha` (unequal areas): `L ≥ Lstar - 1.4 Σ|δᵢ|`.  Non-main layouts use the
`alpha_*` theorems of `EasyCases`; the main case uses the hypothesis
`alpha_main` with `K = 1.4`, and `δ₃ = -δ₁ - δ₂`. -/
theorem theorem_9_1 (alpha_main : AlphaMainStmt) {L δ1 δ2 δ3 : ℝ}
    (hsum : δ1 + δ2 + δ3 = 0)
    (hδ1 : |δ1| ≤ 0.0919) (hδ2 : |δ2| ≤ 0.0919) (hδ3 : |δ3| ≤ 0.0919)
    (lay : LayoutA L δ1 δ2 δ3) : Lstar - 1.4 * (|δ1| + |δ2| + |δ3|) ≤ L := by
  have hnn : 0 ≤ |δ1| + |δ2| + |δ3| := by positivity
  cases lay with
  | island hL =>
    have h := island_alpha
    linarith [h.1, h.2]
  | crossWalls P1 P2 α1 α2 hα1 hα2 hL h1 h2 =>
    have rng : ∀ α, α ∈ ({1 / 3 + δ1, 1 / 3 + δ2, 1 / 3 + δ3} : Set ℝ) →
        0.2413 ≤ α ∧ α ≤ 0.4253 := by
      intro α hα
      rcases hα with rfl | rfl | rfl
      · exact area_range _ hδ1
      · exact area_range _ hδ2
      · exact area_range _ hδ3
    have := (cross_walls_alpha L P1 P2 α1 α2 hL (rng _ hα1).1 (rng _ hα1).2 (rng _ hα2).1
      (rng _ hα2).2 h1 h2).2
    linarith
  | yOneSide P1 P2 P3 hL h1 h2 h3 =>
    have := alpha_Y_one_side L P1 P2 P3 δ1 δ2 δ3 hL hδ1 hδ2 hδ3 h1 h2 h3
    linarith
  | yAllOneSide P1 P2 P3 hL h1 h2 h3 =>
    have := alpha_Y_all_one_side L P1 P2 P3 δ1 δ2 δ3 hL hδ1 hδ2 hδ3 h1 h2 h3
    linarith
  | yThreeSides x y b hx0 hx1 hy0 hy1 hL =>
    have h := alpha_main (d1 := δ1) (d2 := δ2) (K := 1.4) (x := x) (y := y) (b := b)
      (by norm_num) hx0 hx1 hy0 hy1
    have e : δ1 + δ2 = -δ3 := by linarith
    rw [e, abs_neg] at h
    linarith

/-! ### Theorem 1.1, skeleton -/

/-- Abstract data of Sections 9-10.  `Split` is the type of splits of the square into three regions of
area `1/3` (class `𝒜'`, i.e. the regularity class of Prop. `prop:regularity`, is the predicate
`inA'`; `inA` is class `𝒜`, regions connected & tidy).  `len` is the total interior wall length. -/
structure SplitData where
  Split : Type
  len : Split → ℝ
  inA' : Split → Prop
  inA : Split → Prop
  /-- the regions of `E` are all connected -/
  conn : Split → Prop

/-- Theorem `thm:main`, logical skeleton.  Hypotheses (every one is geometric/analytic and NOT proved
here):

* `hY` : the Y is a split of length `Lstar` (Section 2; `Y_length`, `Y_area_integral` in `MainCase`
  prove the length and area computation).
* `hmin` : a minimizer exists and lies in `𝒜'` (Prop. `prop:regularity`, cited regularity theory).
* `hlayout` : every split in class `𝒜` has a combinatorial `Layout` of its own length
  (Prop. `prop:count`, Lemmas A, C, D, E, F (D, F: long version, git 6ca82d6~1), unfolding/Dido of Section 6).
* `hconnA` : an `𝒜'` split with connected regions is in `𝒜`.
* `hdisc` : the structure of Section 9 (Steps 1-3 of Prop. `prop:conn`): for an `𝒜'` split `E` with a
  disconnected region there are `m ≥ 1` absorbed stray pieces of areas `bₖ ∈ (0, A_S]`, removed
  wall lengths `ℓₖ ≥ ½√(π bₖ)` (Lemma H), a merged split `Ê` of class `𝒜` of length `Lf` with
  areas `1/3+δᵢ`, `|δᵢ| ≤ 0.0919`, `Σδᵢ = 0`, `Σ|δᵢ| ≤ 2 Σ bₖ` (Step 2), `L = Lf + Σ ℓₖ`, and the
  Step-1 perimeter inequality `3 + c A_S ≤ 2L` (`c = cC`, region perimeter bound).
  Here the bound `Lf ≥ Lstar - 1.4 Σ|δᵢ|` comes from `theorem_9_1` through the `LayoutA` of `Ê`.
* `lemmaG_hand`, `alpha_main` : the two main-case inequalities (Lemma `lem:G`, main case of
  Thm `thm:alpha`).

Conclusion: every split has length `≥ Lstar` (and the Y attains it). -/
theorem theorem_1_1_skeleton (D : SplitData)
    (lemmaG_hand : LemmaGStmt) (alpha_main : AlphaMainStmt)
    (Y : D.Split) (hY : D.len Y = Lstar)
    (E0 : D.Split) (hE0A' : D.inA' E0) (hE0min : ∀ E, D.len E0 ≤ D.len E)
    (hlayout : ∀ E, D.inA E → Layout (D.len E))
    (hconnA : ∀ E, D.inA' E → D.conn E → D.inA E)
    (hdisc : ∀ E, D.inA' E → ¬ D.conn E →
      ∃ (m : ℕ) (_ : 0 < m) (Lf A δ1 δ2 δ3 : ℝ) (b ℓ : Fin m → ℝ),
        3 + cC * A ≤ 2 * D.len E ∧ D.len E = Lf + ∑ k, ℓ k ∧
        δ1 + δ2 + δ3 = 0 ∧ |δ1| ≤ 0.0919 ∧ |δ2| ≤ 0.0919 ∧ |δ3| ≤ 0.0919 ∧
        Nonempty (LayoutA Lf δ1 δ2 δ3) ∧
        |δ1| + |δ2| + |δ3| ≤ 2 * ∑ k, b k ∧
        (∀ k, 1 / 2 * √(π * b k) ≤ ℓ k) ∧ (∀ k, 0 < b k) ∧ (∀ k, b k ≤ A)) :
    (∀ E : D.Split, Lstar ≤ D.len E) ∧ D.len E0 = Lstar := by
  have hmin_le : D.len E0 ≤ Lstar := hY ▸ hE0min Y
  have hconnE0 : D.conn E0 := by
    by_contra hnc
    obtain ⟨m, hm, Lf, A, δ1, δ2, δ3, b, ℓ, h2L, hL, hs, h1, h2, h3, ⟨lay⟩, hD, hℓ, hb0, hbA⟩ :=
      hdisc E0 hE0A' hnc
    have hLf := theorem_9_1 alpha_main hs h1 h2 h3 lay
    have := prop_conn_arith hm (D.len E0) Lf (|δ1| + |δ2| + |δ3|) A b ℓ h2L hL hLf hD hℓ hb0 hbA
    linarith
  have hge : Lstar ≤ D.len E0 :=
    theorem_7_2 lemmaG_hand (hlayout E0 (hconnA E0 hE0A' hconnE0))
  exact ⟨fun E => hge.trans (hE0min E), le_antisymm hmin_le hge⟩

/-! ### Theorems 6.2, 8.1 and 1.1 without computer-assisted input -/

section
open Real

/-- Lemma 6.1 (`lem:G`), proved without computer assistance. -/
theorem lemmaG_stmt : LemmaGStmt := fun hx0 hx1 hy0 _ => (lemmaG_hand hx0 hx1 hy0).1

/-- Main case of Theorem 8.1 (`thm:alpha`), proved without computer assistance. -/
theorem alphaMain_stmt : AlphaMainStmt := fun hK hx0 hx1 hy0 _ => alpha_main hK hx0 hx1 hy0

/-- Theorem 6.2 (tidy splits) with no computer-assisted input. -/
theorem theorem_7_2_hand {L : ℝ} (lay : Layout L) : Lstar ≤ L := theorem_7_2 lemmaG_stmt lay

/-- Theorem 8.1 (unequal areas) with no computer-assisted input. -/
theorem theorem_9_1_hand {L δ1 δ2 δ3 : ℝ} (hsum : δ1 + δ2 + δ3 = 0)
    (hδ1 : |δ1| ≤ 0.0919) (hδ2 : |δ2| ≤ 0.0919) (hδ3 : |δ3| ≤ 0.0919)
    (lay : LayoutA L δ1 δ2 δ3) : Lstar - 1.4 * (|δ1| + |δ2| + |δ3|) ≤ L :=
  theorem_9_1 alphaMain_stmt hsum hδ1 hδ2 hδ3 lay

/-- Theorem 1.1, from geometric hypotheses only: no computer-assisted input remains. The hypotheses
(existence and regularity of a minimizer, the layout analysis of Sections 3–6, and the absorption data
of Section 9) are described in `theorem_1_1_skeleton`. -/
theorem theorem_1_1_geometric (D : SplitData)
    (Y : D.Split) (hY : D.len Y = Lstar)
    (E0 : D.Split) (hE0A' : D.inA' E0) (hE0min : ∀ E, D.len E0 ≤ D.len E)
    (hlayout : ∀ E, D.inA E → Layout (D.len E))
    (hconnA : ∀ E, D.inA' E → D.conn E → D.inA E)
    (hdisc : ∀ E, D.inA' E → ¬ D.conn E →
      ∃ (m : ℕ) (_ : 0 < m) (Lf A δ1 δ2 δ3 : ℝ) (b ℓ : Fin m → ℝ),
        3 + cC * A ≤ 2 * D.len E ∧ D.len E = Lf + ∑ k, ℓ k ∧
        δ1 + δ2 + δ3 = 0 ∧ |δ1| ≤ 0.0919 ∧ |δ2| ≤ 0.0919 ∧ |δ3| ≤ 0.0919 ∧
        Nonempty (LayoutA Lf δ1 δ2 δ3) ∧
        |δ1| + |δ2| + |δ3| ≤ 2 * ∑ k, b k ∧
        (∀ k, 1 / 2 * √(π * b k) ≤ ℓ k) ∧ (∀ k, 0 < b k) ∧ (∀ k, b k ≤ A)) :
    (∀ E : D.Split, Lstar ≤ D.len E) ∧ D.len E0 = Lstar :=
  theorem_1_1_skeleton D lemmaG_stmt alphaMain_stmt Y hY E0 hE0A' hE0min hlayout hconnA hdisc

end

end Sq3Proof
