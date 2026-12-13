/-
  The computer-assisted hypotheses of `Assembly.lean` discharged by the hand proofs of `LemmaG.lean`.
  What remains as hypotheses below is geometry only (see the docstrings in `Assembly.lean`).
-/
import Sq3Proof.Assembly
import Sq3Proof.LemmaG

open Real

namespace Sq3Proof

/-- Lemma 7.1 (`lem:G`), proved without computer assistance. -/
theorem lemmaG_stmt : LemmaGStmt := fun hx0 hx1 hy0 _ => (lemmaG_hand hx0 hx1 hy0).1

/-- Main case of Theorem 9.1 (`thm:alpha`), proved without computer assistance. -/
theorem alphaMain_stmt : AlphaMainStmt := fun hK hx0 hx1 hy0 _ => alpha_main hK hx0 hx1 hy0

/-- Theorem 7.2 (tidy splits) with no computer-assisted input. -/
theorem theorem_7_2_hand {L : ℝ} (lay : Layout L) : Lstar ≤ L := theorem_7_2 lemmaG_stmt lay

/-- Theorem 9.1 (unequal areas) with no computer-assisted input. -/
theorem theorem_9_1_hand {L δ1 δ2 δ3 : ℝ} (hsum : δ1 + δ2 + δ3 = 0)
    (hδ1 : |δ1| ≤ 0.0919) (hδ2 : |δ2| ≤ 0.0919) (hδ3 : |δ3| ≤ 0.0919)
    (lay : LayoutA L δ1 δ2 δ3) : Lstar - 1.4 * (|δ1| + |δ2| + |δ3|) ≤ L :=
  theorem_9_1 alphaMain_stmt hsum hδ1 hδ2 hδ3 lay

/-- Theorem 1.1, from geometric hypotheses only: no computer-assisted input remains. The hypotheses
(existence and regularity of a minimizer, the layout analysis of Sections 4–7, and the absorption data
of Section 10) are described in `theorem_1_1_skeleton`. -/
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

end Sq3Proof
