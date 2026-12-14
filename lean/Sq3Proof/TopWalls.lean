/-
  Theorem 1.1 of `papers/square3.tex` with the trust boundary at the level of curves.

  `theorem_1_1_geometric` (Assembly.lean) takes as hypotheses `hlayout` (every tidy split has a
  `Layout`, whose fields are *numerical consequences* of the geometric lemmas) and, in `hdisc`, the
  bare inequality `½√(π b_k) ≤ ℓ_k` and a `LayoutA` for the merged split.  Here these are replaced by
  inputs about `C¹` constant-speed curves (`Arc`s of `DidoChain.lean`), and the passage from the
  curves to the numbers is proved in Lean:

  | combinatorial type          | curve-level input (this file)                                   | proved from            |
  |-----------------------------|-----------------------------------------------------------------|------------------------|
  | island                      | `ClosedTrace α L` (closed chains bounding the island)           | `chain_isoperimetric_abs` (Lemma 3.1) |
  | cross-walls                 | `OneArcTrace αᵢ Pᵢ` for the two end faces (Lemma 3.4)          | `reflect_half_chain`, `reflect_corner_chain` (Lemma 3.3), `chain_isoperimetric_abs`, `crossing` (GeomProj) |
  | Y, ends on one closed side  | `HalfTrace α₁ P₁` + `OneArcTrace` (Lemmas 3.3, 3.4)             | `reflect_half_chain`   |
  | Y, all ends on a side       | `HalfTrace α₁ P₁`, `HalfTrace α₂ P₂`, `OneArcTrace α₃ P₃`      | same                   |
  | main case (three sides)     | `MainWalls L δ₁ δ₂`: three C¹ walls + eq:areas (Section 6)     | `main_geom_alpha` (unfolding + Dido) + `lemmaG_hand` / `alpha_main` |
  | absorbed stray cell (Step 2)| `StrayCell b ℓ`: Lemma 9.1 input for the cell + pigeonhole      | `reflect_*_chain`, `crossing`, `two_direction_length_ge_one` (GeomProj) |

  ## What is proved here (all in Lean, no hypotheses beyond the curve-level inputs)

  * `ClosedTrace.bound`    : `2√(π m) ≤ P`   (isoperimetric inequality, finitely many closed curves; Lemma 3.1 / Lemma A)
  * `HalfTrace.bound`      : `√(2π m) ≤ P`   (Lemma 3.3, trace in one closed side)
  * `CornerTrace.bound`    : `√(π m) ≤ P`    (Lemma 3.3, trace in two adjacent closed sides)
  * `CoverOne.bound`       : `1 ≤ P`         (Lemma 3.4, case `k = 2` (*): `crossing`)
  * `CoverTwo.bound`       : `1 ≤ P`         (Lemma 9.1, case 2: `two_direction_length_ge_one`)
  * `BoundaryInput.bound`  : `min(√(π m), 1) ≤ P`  (the function `I` of Lemma 9.1) in every case
  * `OneArcTrace.bound`    : `e(α) = min(√(πα), 1, √(π(1-α))) ≤ P`   (Lemma 3.4 for any area, unions of two regions included through `m = 1 - α`)
  * `StrayCell.bound`      : `½ √(π b) ≤ ℓ` for `0 < b ≤ 0.0919` (Prop. 9.2, Step 2)
  * `WallConfig.layout`, `WallConfig.layoutA` : `Nonempty (Layout L)` (equal areas) and
    `Nonempty (LayoutA L δ₁ δ₂ δ₃)`, using `layout_of_geom`/`main_geom_alpha` for the main case and the
    arithmetic of `EasyCases` for the others.
  * `theorem_1_1_walls`    : Theorem 1.1 from the inputs below.

  ## Remaining hypotheses of `theorem_1_1_walls` (and the paper statement each stands for)

  Numbering is that of the current `papers/square3.tex` (Lemma 9.1 is `lem:H`, Prop. 9.2 `prop:conn`;
  there is no Section 10 lemma: Section 10 is the proof of Theorem 1.1).

  1. `hY`: the Y is a split of length `Lstar` (Section 2; the length and area computation are
     `Y_length`, `Y_area_integral` in `MainCase`).
  2. `hE0A'`, `hE0min`: a minimizer exists and lies in class `𝒜'`: existence (Section 7, BV compactness),
     Lemma 7.1 (volume fixing), Prop. 7.2 (corner reflection), Theorem 7.3 (cited, Cicalese–Leonardi–Maggi
     regularity), Prop. 7.4.
  3. `hconnA`: an `𝒜'` split with connected regions is in `𝒜` (definition of the classes, Section 3).
  4. `hwalls : ∀ E, inA E → WallConfig (len E) 0 0 0`: the **classification** of a tidy split into a
     configuration of `C¹` constant-speed walls (the output of Prop. 4.1 (counting: Jordan curve theorem and
     Euler's formula) and Prop. 5.1 (the easy cases) together with the choice of a frame for each
     reflection).  Concretely, a `WallConfig` is one of
       * `island`: the island's boundary is a finite family of closed chains of `C¹` arcs, of total length `≤ L`
         and enclosing (as the sum of absolute signed areas) at least the island's area `α ∈ {1/3 + δᵢ}`
         (Lemma 3.1 second part; Prop. 5.1 *Islands*);
       * `crossWalls`: two walls, the boundary chains of the end faces, with `P₁ + P₂ ≤ L` and each
         `OneArcTrace αᵢ Pᵢ` (Lemma 3.4, Prop. 5.1);
       * `yOneSide`, `yAllOneSide`: the three region boundaries `Pᵢ` of a Y with `P₁ + P₂ + P₃ ≤ 2L`
         (eq. (1), `eq:2L`), with `HalfTrace` for the regions whose trace lies in one closed side
         (Lemma 3.3) and `OneArcTrace` for the others (Lemma 3.4);
       * `main`: `MainWalls`: three walls from `J = (x, y) ∈ (0,1)²` to the left, bottom and right sides, with
         areas `1/3 + δ₁ = xy + a_l + b`, `1/3 + δ₂ = (1-x)y + a_r - b` (eq. (2), `eq:areas`, valid
         because the regions are Jordan domains) and `ℓ_l + ℓ_b + ℓ_r ≤ L` (Section 6).
     The curve-level facts that are *not* proved and enter here are: (a) that the boundary chains/curves
     described are the actual walls of the split in a frame of the square (`Q` symmetries and translation
     taking the relevant side to the real axis, the relevant corner to `0`, the origin lying on the closing
     segment so that closing segments add no area); (b) that the area enclosed with the closing segments
     (the `m`'s) is that of the regions (resp. their complements): this is the Jordan-curve/additivity of signed
     area argument of eq. (2); (c) the topological dichotomy of Lemma 3.4 into the four cases
     half-plane / quarter-plane / finite trace / projection cover (for `k = 2` the cover is the statement
     that every line perpendicular to the side crosses the walls, a Jordan-curve argument); (d) that
     walls are `C¹` with constant speed (Prop. 7.4 gives `C^{1,1}`; reparametrisation by arclength).
  5. `hdisc`: the Section 9 data for a split in `𝒜'` with a disconnected region: the number `m ≥ 1` of
     absorbed stray cells with areas `bₖ ≤ A_S`, the identity `L = Lf + Σ ℓₖ`, Step 1 (`3 + c A_S ≤ 2L`, from
     Lemma 9.1 applied per region together with `eq:2L`; the arithmetic is `stray_area_small_regions`),
     the area bookkeeping `|δᵢ| ≤ 0.0919`, `Σ δᵢ = 0`, `Σ|δᵢ| ≤ 2 Σ bₖ` (Step 2), a `WallConfig Lf δ₁ δ₂ δ₃` for the
     merged split `Ê ∈ 𝒜` (Theorem 8.1 inputs, Sections 4–6), and, for each moved cell, `StrayCell bₖ ℓₖ`:
     a `BoundaryInput bₖ Pₖ` for the cell `C` (Lemma 9.1: reflection in the sides if the trace lies in at
     most two adjacent sides, otherwise the projection/Banach-indicatrix covers of case 2, with the
     full-line area link `σv + σh − σv σh ≤ b ≤ 1/2`) and `Pₖ ≤ 2 ℓₖ` (the cell borders at most two other
     regions, so one of them shares at least half of `P(C)`).

  Before this file the corresponding hypotheses were `hlayout : ∀ E, inA E → Layout (len E)` (all
  numerical fields `P₁ ≥ …`, `L ≥ Φ(x,y,b)`, `2L ≥ ΣP`, `L ≥ 2√(π/3)` taken as given) and, in `hdisc`,
  `Nonempty (LayoutA Lf δ₁ δ₂ δ₃)` and `∀ k, ½√(π bₖ) ≤ ℓₖ`.  Now the only inputs are the existence of
  curves with the stated incidence/area relations; every inequality between lengths and areas is derived
  in Lean from the isoperimetric, Dido, reflection and crossing theorems for `C¹` curves.
-/
import Sq3Proof.Assembly
import Sq3Proof.MainGeom
import Sq3Proof.LemmaHArith
import Sq3Proof.GeomProj
import Sq3Proof.ReflectChain

open MeasureTheory Set Real Finset
open scoped ENNReal

namespace Sq3Proof

noncomputable section

/-- Sum of the signed areas of the arcs of a chain. -/
def chainArea (l : List Arc) : ℝ := (l.map Arc.area).sum

/-! ### Curve-level boundary inputs and the bounds they give -/

/-- A region (or union of regions) whose trace lies in one closed side: its boundary walls form a chain
`l` of `C¹` constant-speed arcs between two points `p, q` of the side, which is the real axis of the
frame; the enclosed area is `m`, and the walls have total length at most `P`. -/
def HalfTrace (m P : ℝ) : Prop :=
  ∃ (l : List Arc) (p q : ℂ), l ≠ [] ∧ Chain p l q ∧ p.im = 0 ∧ q.im = 0 ∧
    m ≤ |chainArea l| ∧ total l ≤ P

/-- Trace in two adjacent closed sides: the chain runs from the real axis to the imaginary axis. -/
def CornerTrace (m P : ℝ) : Prop :=
  ∃ (l : List Arc) (p q : ℂ), l ≠ [] ∧ Chain p l q ∧ p.im = 0 ∧ q.re = 0 ∧
    m ≤ |chainArea l| ∧ total l ≤ P

/-- Finite trace (islands, or boundary of a region touching `∂Q` in finitely many points): finitely many
closed chains of `C¹` arcs, with total length `≤ P`, whose absolute signed areas add up to at least `m`. -/
def ClosedTrace (m P : ℝ) : Prop :=
  ∃ (n : ℕ) (l : Fin n → List Arc) (p : Fin n → ℂ), (∀ i, l i ≠ []) ∧ (∀ i, Chain (p i) (l i) (p i)) ∧
    m ≤ ∑ i, |chainArea (l i)| ∧ ∑ i, total (l i) ≤ P

/-- Projection cover in one direction (Lemma 3.4, `k = 2`, and Lemma 9.1 case 2 with `σ = 0`): finitely
many `C¹` (or just continuous, finite-variation) curves whose coordinate `k` covers `[0,1]` up to a
finite set, of total length `≤ P`. -/
def CoverOne (P : ℝ) : Prop :=
  ∃ (n : ℕ) (γ : Fin n → ℝ → EuclideanSpace ℝ (Fin 2)) (k : Fin 2) (T : Set ℝ), T.Finite ∧
    (∀ i, ContinuousOn (γ i) (Icc 0 1)) ∧
    Icc (0:ℝ) 1 \ T ⊆ ⋃ i, (fun t => γ i t k) '' Icc 0 1 ∧
    ∑ i, eVariationOn (γ i) (Icc 0 1) ≤ ENNReal.ofReal P

/-- Projection covers in both directions (Lemma 9.1, case 2): the `x`-projection covers `[0,1]`
except for a set `X` of measure `≤ σv` (the full vertical lines), the `y`-projection except for `Y`,
and the full lines fit in the cell: `σv + σh − σv σh ≤ b = m ≤ 1/2`. -/
def CoverTwo (m P : ℝ) : Prop :=
  ∃ (n : ℕ) (γ : Fin n → ℝ → EuclideanSpace ℝ (Fin 2)) (X Y : Set ℝ) (σv σh : ℝ),
    0 ≤ σv ∧ σv ≤ 1 ∧ 0 ≤ σh ∧ σh ≤ 1 ∧ σv + σh - σv * σh ≤ m ∧ m ≤ 1 / 2 ∧
    volume X ≤ ENNReal.ofReal σv ∧ volume Y ≤ ENNReal.ofReal σh ∧
    (∀ i, ContinuousOn (γ i) (Icc 0 1)) ∧
    Icc (0:ℝ) 1 \ X ⊆ ⋃ i, (fun t => γ i t 0) '' Icc 0 1 ∧
    Icc (0:ℝ) 1 \ Y ⊆ ⋃ i, (fun t => γ i t 1) '' Icc 0 1 ∧
    ∑ i, eVariationOn (γ i) (Icc 0 1) ≤ ENNReal.ofReal P

/-- The four geometric situations of Lemma 3.4 / Lemma 9.1 for a boundary of length `P` enclosing
area `m`. -/
def BoundaryInput (m P : ℝ) : Prop :=
  HalfTrace m P ∨ CornerTrace m P ∨ ClosedTrace m P ∨ CoverOne P ∨ CoverTwo m P

theorem total_le_of {l : List Arc} {P : ℝ} (h : total l ≤ P) : 0 ≤ P :=
  (total_nonneg l).trans h

/-- Lemma 3.3 (one closed side): `√(2π m) ≤ P`. -/
theorem HalfTrace.bound {m P : ℝ} (h : HalfTrace m P) : √(2 * π * m) ≤ P := by
  obtain ⟨l, p, q, hl, hch, hp, hq, hm, hP⟩ := h
  have key := reflect_half_chain hl hch hp hq
  have hT := total_nonneg l
  have hp0 := Real.pi_pos
  refine Real.sqrt_le_iff.2 ⟨hT.trans hP, ?_⟩
  unfold chainArea at hm
  nlinarith [mul_le_mul_of_nonneg_left hm (by positivity : (0:ℝ) ≤ 2 * π),
    mul_self_le_mul_self hT hP]

/-- Lemma 3.3 (two adjacent closed sides): `√(π m) ≤ P`. -/
theorem CornerTrace.bound {m P : ℝ} (h : CornerTrace m P) : √(π * m) ≤ P := by
  obtain ⟨l, p, q, hl, hch, hp, hq, hm, hP⟩ := h
  have key := reflect_corner_chain hl hch hp hq
  have hT := total_nonneg l
  have hp0 := Real.pi_pos
  refine Real.sqrt_le_iff.2 ⟨hT.trans hP, ?_⟩
  unfold chainArea at hm
  nlinarith [mul_le_mul_of_nonneg_left hm hp0.le, mul_self_le_mul_self hT hP]

/-- Lemma 3.1 (isoperimetric inequality, finitely many closed curves): `2√(π m) ≤ P`. -/
theorem ClosedTrace.bound {m P : ℝ} (h : ClosedTrace m P) : 2 * √(π * m) ≤ P := by
  obtain ⟨n, l, p, hl, hch, hm, hP⟩ := h
  have hi : ∀ i, 4 * π * |chainArea (l i)| ≤ (total (l i)) ^ 2 := fun i =>
    chain_isoperimetric_abs (hl i) (hch i)
  have hT : ∀ i ∈ (univ : Finset (Fin n)), 0 ≤ total (l i) := fun i _ => total_nonneg _
  have h1 : ∑ i, 4 * π * |chainArea (l i)| ≤ ∑ i, (total (l i)) ^ 2 := sum_le_sum fun i _ => hi i
  have h2 : ∑ i, (total (l i)) ^ 2 ≤ (∑ i, total (l i)) ^ 2 := sum_sq_le_sq_sum_of_nonneg hT
  have hS0 : 0 ≤ ∑ i, total (l i) := sum_nonneg hT
  have hp0 := Real.pi_pos
  rw [← mul_sum] at h1
  have h3 : 4 * π * m ≤ P ^ 2 := by
    have := mul_le_mul_of_nonneg_left hm (by positivity : (0:ℝ) ≤ 4 * π)
    nlinarith [mul_self_le_mul_self hS0 hP]
  have hP0 : 0 ≤ P := hS0.trans hP
  have : √(π * m) ≤ P / 2 := Real.sqrt_le_iff.2 ⟨by linarith, by nlinarith⟩
  linarith

/-- The `k`-th coordinate is `1`-Lipschitz on the plane. -/
lemma lipschitz_coord (k : Fin 2) :
    LipschitzWith 1 (fun v : EuclideanSpace ℝ (Fin 2) => v k) := by
  refine LipschitzWith.of_dist_le_mul fun v w => ?_
  simp only [NNReal.coe_one, one_mul, Real.dist_eq]
  rw [EuclideanSpace.dist_eq, Fin.sum_univ_two]
  simp only [Real.dist_eq, sq_abs]
  apply Real.le_sqrt_of_sq_le
  rw [sq_abs]
  fin_cases k <;> simp <;> nlinarith [sq_nonneg (v 0 - w 0), sq_nonneg (v 1 - w 1)]

/-- Lemma 3.4 `k = 2` (crossing): a projection cover forces length `≥ 1`. -/
theorem CoverOne.bound {P : ℝ} (h : CoverOne P) : 1 ≤ P := by
  obtain ⟨n, γ, k, T, hT, hγ, hcov, hP⟩ := h
  have hS : (1 : ℝ≥0∞) ≤ ∑ i, eVariationOn (γ i) (Icc 0 1) := by
    have key := crossing_measure (univ : Finset (Fin n)) γ (fun v => v k) (lipschitz_coord k)
      (Icc (0:ℝ) 1 \ T) (fun i _ => hγ i) (by
        intro x hx
        have := hcov hx
        simp only [mem_iUnion] at this ⊢
        obtain ⟨i, hi⟩ := this
        exact ⟨i, mem_univ _, by rw [image_image]; exact hi⟩)
    rw [measure_sdiff_null (hT.measure_zero _), Real.volume_Icc, sub_zero, ENNReal.ofReal_one] at key
    exact key
  exact ENNReal.one_le_ofReal.1 (hS.trans hP)

/-- Lemma 9.1, case 2 (two-direction projection bound): `1 ≤ P`. -/
theorem CoverTwo.bound {m P : ℝ} (h : CoverTwo m P) : 1 ≤ P := by
  obtain ⟨n, γ, X, Y, σv, σh, hv0, hv1, hh0, hh1, hσ, hm, hX, hY, hγ, hcx, hcy, hP⟩ := h
  have key := two_direction_length_ge_one (univ : Finset (Fin n)) γ X Y σv σh hv0 hv1 hh0 hh1
    (hσ.trans hm) hX hY (fun i _ => hγ i) (by simpa using hcx) (by simpa using hcy)
  exact ENNReal.one_le_ofReal.1 ((by simpa using key : (1 : ℝ≥0∞) ≤ _).trans hP)

/-- Each case gives the bound `I(m) = min(√(π m), 1) ≤ P` of Lemma 9.1 (and of Lemma 3.4). -/
theorem BoundaryInput.bound {m P : ℝ} (h : BoundaryInput m P) : Iw m ≤ P := by
  unfold Iw
  rcases h with h | h | h | h | h
  · refine (min_le_left _ _).trans ?_
    rcases le_total 0 m with hm | hm
    · exact (Real.sqrt_le_sqrt (by nlinarith [pi_pos])).trans h.bound
    · rw [Real.sqrt_eq_zero_of_nonpos (by nlinarith [pi_pos])]
      exact (Real.sqrt_nonneg _).trans h.bound
  · exact (min_le_left _ _).trans h.bound
  · have := h.bound
    have := Real.sqrt_nonneg (π * m)
    exact (min_le_left _ _).trans (by linarith)
  · exact (min_le_right _ _).trans h.bound
  · exact (min_le_right _ _).trans h.bound

/-- Lemma 3.4: the end face (or union of two faces) of area `α` whose boundary encloses, with the
boundary arc of `∂Q`, the area `α` or its complement `1 - α`, has `P ≥ e(α)`. -/
def OneArcTrace (α P : ℝ) : Prop := ∃ m, (m = α ∨ m = 1 - α) ∧ BoundaryInput m P

theorem OneArcTrace.bound {α P : ℝ} (h : OneArcTrace α P) : eArc α ≤ P := by
  obtain ⟨m, hm | hm, hb⟩ := h
  · subst hm
    exact (min_le_left _ _).trans hb.bound
  · subst hm
    refine le_trans ?_ hb.bound
    unfold eArc Iw
    exact le_min (min_le_right _ _) ((min_le_left _ _).trans (min_le_right _ _))

/-- `e(1/3) = 1`: the one-arc bound for equal areas. -/
theorem one_le_eArc_third : 1 ≤ eArc (1 / 3) := by
  unfold eArc
  have h1 : (1:ℝ) ≤ √(π * (1 / 3)) := by
    rw [Real.le_sqrt (by norm_num)]; nlinarith [Real.pi_gt_three]; nlinarith [Real.pi_pos]
  have h2 : (1:ℝ) ≤ √(π * (1 - 1 / 3)) := by
    rw [Real.le_sqrt (by norm_num)]; nlinarith [Real.pi_gt_three]; nlinarith [Real.pi_pos]
  exact le_min (le_min h1 le_rfl) h2

/-! ### The absorbed stray cell (Section 9) -/

/-- An absorbed stray cell of area `b`: its boundary has length `P` with a `BoundaryInput b P`
(Lemma 9.1), and the wall `ℓ` shared with the neighbour it is merged into is at least `P / 2`
(the cell borders at most two other regions). -/
def StrayCell (b ℓ : ℝ) : Prop := ∃ P, BoundaryInput b P ∧ P ≤ 2 * ℓ

/-- Prop. 9.2, Step 2: `ℓ ≥ ½ √(π b)` for `0 < b ≤ 0.0919`. -/
theorem StrayCell.bound {b ℓ : ℝ} (h : StrayCell b ℓ) (hb1 : b ≤ 0.0919) :
    1 / 2 * √(π * b) ≤ ℓ := by
  obtain ⟨P, hP, hℓ⟩ := h
  have h1 := hP.bound
  have h2 : √(π * b) ≤ 1 := by
    rw [Real.sqrt_le_one]
    have := Real.pi_lt_d2
    nlinarith [Real.pi_pos]
  unfold Iw at h1
  rw [min_eq_left h2] at h1
  linarith

/-! ### Wall configurations and the layouts they give -/

/-- The main case, Section 6: three `C¹` constant-speed walls from `J = (x, y) ∈ (0,1)²` to the left,
bottom and right sides (any angles at the sides), with total length at most `L` and the area
equations `eq:areas` for the two bottom regions (areas `1/3 + δ₁`, `1/3 + δ₂`). -/
def MainWalls (L δ1 δ2 : ℝ) : Prop :=
  ∃ (wl wl' wb wb' wr wr' : ℝ → ℂ) (ℓl ℓb ℓr x y : ℝ),
    0 < x ∧ x < 1 ∧ 0 < y ∧ y < 1 ∧
    (∀ t, HasDerivAt wl (wl' t) t) ∧ Continuous wl' ∧ (∀ t ∈ Icc (0:ℝ) 1, ‖wl' t‖ = ℓl) ∧
    (∀ t, HasDerivAt wb (wb' t) t) ∧ Continuous wb' ∧ (∀ t ∈ Icc (0:ℝ) 1, ‖wb' t‖ = ℓb) ∧
    (∀ t, HasDerivAt wr (wr' t) t) ∧ Continuous wr' ∧ (∀ t ∈ Icc (0:ℝ) 1, ‖wr' t‖ = ℓr) ∧
    wl 0 = ⟨x, y⟩ ∧ wb 0 = ⟨x, y⟩ ∧ wr 0 = ⟨x, y⟩ ∧
    (wl 1).re = 0 ∧ (wb 1).im = 0 ∧ (wr 1).re = 1 ∧
    ℓl + ℓr + ℓb ≤ L ∧
    1 / 3 + δ1 = x * y + areaLeft wl wl' x y + areaBottom wb wb' x y ∧
    1 / 3 + δ2 = (1 - x) * y + areaRight wr wr' x y - areaBottom wb wb' x y

/-- The geometric configurations left by Propositions 4.1 and 5.1 (and the main case of Section 6), for
a split with areas `1/3 + δᵢ` (equal areas: `δ = 0`), in terms of `C¹` constant-speed curves. -/
inductive WallConfig (L δ1 δ2 δ3 : ℝ) : Prop
  /-- An island of area `α` (one of the three areas). -/
  | island (α : ℝ) (hα : α ∈ ({1 / 3 + δ1, 1 / 3 + δ2, 1 / 3 + δ3} : Set ℝ))
      (h : ClosedTrace α L)
  /-- Two cross-walls bounding the end faces of areas `α₁, α₂`. -/
  | crossWalls (α1 α2 P1 P2 : ℝ) (hα1 : α1 ∈ ({1 / 3 + δ1, 1 / 3 + δ2, 1 / 3 + δ3} : Set ℝ))
      (hα2 : α2 ∈ ({1 / 3 + δ1, 1 / 3 + δ2, 1 / 3 + δ3} : Set ℝ))
      (hL : P1 + P2 ≤ L) (h1 : OneArcTrace α1 P1) (h2 : OneArcTrace α2 P2)
  /-- A Y with two ends on one closed side (region 1 has trace the segment `σ`). -/
  | yOneSide (P1 P2 P3 : ℝ) (hL : P1 + P2 + P3 ≤ 2 * L)
      (h1 : HalfTrace (1 / 3 + δ1) P1) (h2 : OneArcTrace (1 / 3 + δ2) P2)
      (h3 : OneArcTrace (1 / 3 + δ3) P3)
  /-- A Y with all three ends on one closed side. -/
  | yAllOneSide (P1 P2 P3 : ℝ) (hL : P1 + P2 + P3 ≤ 2 * L)
      (h1 : HalfTrace (1 / 3 + δ1) P1) (h2 : HalfTrace (1 / 3 + δ2) P2)
      (h3 : OneArcTrace (1 / 3 + δ3) P3)
  /-- A Y to three different sides. -/
  | main (h : MainWalls L δ1 δ2)

/-- With `δ = 0`, the three area values coincide with `1/3`. -/
lemma mem_third_zero {α : ℝ}
    (h : α ∈ ({1 / 3 + 0, 1 / 3 + 0, 1 / 3 + 0} : Set ℝ)) : α = 1 / 3 := by
  rcases h with h | h | h <;> simpa using h

/-- Main case, equal areas. -/
theorem MainWalls.layout {L : ℝ} (h : MainWalls L 0 0) : Nonempty (Layout L) := by
  obtain ⟨wl, wl', wb, wb', wr, wr', ℓl, ℓb, ℓr, x, y, hx0, hx1, hy0, hy1, hwl, hwl', hspl, hwb,
    hwb', hspb, hwr, hwr', hspr, hl0, hb0, hr0, hlend, hbend, hrend, hL, ha1, ha2⟩ := h
  rw [add_zero] at ha1 ha2
  have := main_geom_Phi hx0 hx1 hy0 hwl hwl' hspl hwb hwb' hspb hwr hwr' hspr hl0 hb0 hr0 hlend
    hbend hrend ⟨by linarith, by linarith⟩
  exact ⟨Layout.yThreeSides x y _ hx0 hx1 hy0 hy1 (this.trans (by linarith))⟩

/-- Main case, unequal areas. -/
theorem MainWalls.layoutA {L δ1 δ2 δ3 : ℝ} (h : MainWalls L δ1 δ2) :
    Nonempty (LayoutA L δ1 δ2 δ3) := by
  obtain ⟨wl, wl', wb, wb', wr, wr', ℓl, ℓb, ℓr, x, y, hx0, hx1, hy0, hy1, hwl, hwl', hspl, hwb,
    hwb', hspb, hwr, hwr', hspr, hl0, hb0, hr0, hlend, hbend, hrend, hL, ha1, ha2⟩ := h
  have := main_geom_alpha hx0 hx1 hy0 hwl hwl' hspl hwb hwb' hspb hwr hwr' hspr hl0 hb0 hr0 hlend
    hbend hrend (α1 := 1 / 3 + δ1) (α2 := 1 / 3 + δ2) ha1 ha2
  exact ⟨LayoutA.yThreeSides x y _ hx0 hx1 hy0 hy1 (this.trans (by linarith))⟩

/-- Equal areas: a `WallConfig L 0 0 0` yields the combinatorial `Layout L` of `Assembly.lean`. -/
theorem WallConfig.layout {L : ℝ} (h : WallConfig L 0 0 0) : Nonempty (Layout L) := by
  have e1 : ∀ {P : ℝ}, OneArcTrace (1 / 3 + 0) P → 1 ≤ P := fun {P} h => by
    have := h.bound
    rw [add_zero] at this
    exact one_le_eArc_third.trans this
  have e3 : ∀ {P : ℝ}, OneArcTrace (1 / 3) P → 1 ≤ P := fun {P} h =>
    one_le_eArc_third.trans h.bound
  cases h with
  | island α hα h =>
    have hα := mem_third_zero hα
    subst hα
    have := h.bound
    exact ⟨Layout.island (by simpa [div_eq_mul_inv, mul_comm] using this)⟩
  | crossWalls α1 α2 P1 P2 hα1 hα2 hL h1 h2 =>
    have := mem_third_zero hα1; subst this
    have := mem_third_zero hα2; subst this
    exact ⟨Layout.crossWalls P1 P2 hL (e3 h1) (e3 h2)⟩
  | yOneSide P1 P2 P3 hL h1 h2 h3 =>
    have := h1.bound
    have e : 2 * π * (1 / 3 + 0) = 2 * π / 3 := by ring
    rw [e] at this
    exact ⟨Layout.yOneSide P1 P2 P3 hL this (e1 h2) (e1 h3)⟩
  | yAllOneSide P1 P2 P3 hL h1 h2 h3 =>
    have a1 := h1.bound
    have a2 := h2.bound
    have e : 2 * π * (1 / 3 + 0) = 2 * π / 3 := by ring
    rw [e] at a1 a2
    exact ⟨Layout.yAllOneSide P1 P2 P3 hL a1 a2 (e1 h3)⟩
  | main h => exact h.layout

/-- Unequal areas: a `WallConfig L δ₁ δ₂ δ₃` with `|δᵢ| ≤ 0.0919` yields the `LayoutA` of
`Assembly.lean` (the one-arc and corner bounds are those of Lemmas 3.3 and 3.4 for area `1/3 + δᵢ`). -/
theorem WallConfig.layoutA {L δ1 δ2 δ3 : ℝ} (h : WallConfig L δ1 δ2 δ3)
    (hδ1 : |δ1| ≤ 0.0919) (hδ2 : |δ2| ≤ 0.0919) (hδ3 : |δ3| ≤ 0.0919) :
    Nonempty (LayoutA L δ1 δ2 δ3) := by
  have rng : ∀ α, α ∈ ({1 / 3 + δ1, 1 / 3 + δ2, 1 / 3 + δ3} : Set ℝ) → 0.2413 ≤ α := by
    intro α hα
    rcases hα with rfl | rfl | rfl
    · exact (area_range _ hδ1).1
    · exact (area_range _ hδ2).1
    · exact (area_range _ hδ3).1
  cases h with
  | island α hα h =>
    have h0 := rng α hα
    have hb := h.bound
    have : 2 * √(0.2413 * π) ≤ 2 * √(π * α) := by
      have := Real.sqrt_le_sqrt (show 0.2413 * π ≤ π * α by nlinarith [Real.pi_pos])
      linarith
    exact ⟨LayoutA.island (this.trans hb)⟩
  | crossWalls α1 α2 P1 P2 hα1 hα2 hL h1 h2 =>
    exact ⟨LayoutA.crossWalls P1 P2 α1 α2 hα1 hα2 hL h1.bound h2.bound⟩
  | yOneSide P1 P2 P3 hL h1 h2 h3 =>
    have : √(2 * π * (1 / 3 + δ1)) ≤ P1 := h1.bound
    exact ⟨LayoutA.yOneSide P1 P2 P3 hL this h2.bound h3.bound⟩
  | yAllOneSide P1 P2 P3 hL h1 h2 h3 =>
    exact ⟨LayoutA.yAllOneSide P1 P2 P3 hL h1.bound h2.bound h3.bound⟩
  | main h => exact h.layoutA

/-! ### The top theorem -/

/-- **Theorem 1.1, with curve-level geometric inputs.**  Every split of the square into three regions of
area `1/3` has wall length `≥ Lstar` (and the minimizer has length exactly `Lstar`).

Hypotheses: `hY` (the Y has length `Lstar`); `hE0A'`, `hE0min` (a minimizer in class `𝒜'`: Section 7);
`hconnA` (class `𝒜`); `hwalls` (the wall configuration of every tidy split, Sections 4–6);
`hdisc` (Section 9: absorption data, `WallConfig` of the merged split and `StrayCell` data of the
moved cells).  See the header of this file for the precise paper statements. -/
theorem theorem_1_1_walls (D : SplitData)
    (Y : D.Split) (hY : D.len Y = Lstar)
    (E0 : D.Split) (hE0A' : D.inA' E0) (hE0min : ∀ E, D.len E0 ≤ D.len E)
    (hwalls : ∀ E, D.inA E → WallConfig (D.len E) 0 0 0)
    (hconnA : ∀ E, D.inA' E → D.conn E → D.inA E)
    (hdisc : ∀ E, D.inA' E → ¬ D.conn E →
      ∃ (m : ℕ) (_ : 0 < m) (Lf A δ1 δ2 δ3 : ℝ) (b ℓ : Fin m → ℝ),
        3 + cC * A ≤ 2 * D.len E ∧ D.len E = Lf + ∑ k, ℓ k ∧
        δ1 + δ2 + δ3 = 0 ∧ |δ1| ≤ 0.0919 ∧ |δ2| ≤ 0.0919 ∧ |δ3| ≤ 0.0919 ∧
        WallConfig Lf δ1 δ2 δ3 ∧
        |δ1| + |δ2| + |δ3| ≤ 2 * ∑ k, b k ∧
        (∀ k, StrayCell (b k) (ℓ k)) ∧ (∀ k, 0 < b k) ∧ (∀ k, b k ≤ A)) :
    (∀ E : D.Split, Lstar ≤ D.len E) ∧ D.len E0 = Lstar := by
  have hmin_le : D.len E0 ≤ Lstar := hY ▸ hE0min Y
  have hconnE0 : D.conn E0 := by
    by_contra hnc
    obtain ⟨m, hm, Lf, A, δ1, δ2, δ3, b, ℓ, h2L, hL, hs, h1, h2, h3, hcfg, hD, hcell, hb0, hbA⟩ :=
      hdisc E0 hE0A' hnc
    have hA := stray_area_small_conn _ _ h2L hmin_le
    have hb1 : ∀ k, b k ≤ 0.0919 := fun k => (hbA k).trans hA.le
    have hLf := theorem_9_1_hand hs h1 h2 h3 (hcfg.layoutA h1 h2 h3).some
    have hℓ : ∀ k, 1 / 2 * √(π * b k) ≤ ℓ k := fun k => (hcell k).bound (hb1 k)
    have := merging_contradiction_conn hm (D.len E0) Lf _ b ℓ hL hLf hD hℓ hb0 hb1
    linarith
  have hge : Lstar ≤ D.len E0 :=
    theorem_7_2_hand (hwalls E0 (hconnA E0 hE0A' hconnE0)).layout.some
  exact ⟨fun E => hge.trans (hE0min E), le_antisymm hmin_le hge⟩

end

end Sq3Proof
