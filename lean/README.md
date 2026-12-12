# Lean 4 formalization: shortest four-way equal-area split of the square

Build: Lean toolchain `leanprover/lean4:v4.37.0-rc2` (see `lean-toolchain`), Mathlib from git `master`
(pinned in `lake-manifest.json`). Run `lake build`, then `lake env lean AxiomsCheck.lean`.

Result of `lake build`: success, no `sorry`, no `axiom` declarations, no `native_decide`.
`AxiomsCheck.lean` prints, for each of the 41 main theorems, exactly
`[propext, Classical.choice, Quot.sound]` (Lean's and Mathlib's built-in axioms). Log: `axioms.log`.

## What is proved (no hypotheses beyond those shown)

| File | Theorem | Statement (proof section) |
|---|---|---|
| Constants | `K_eq`, `K_mul_u_sq`, `P0_closed`, `area_identity` | K = 1 + (2+√3)(π/3−1); K·u² = 1/4; P0 = √2 + (π(√6+√2)/3 − 2√2)·u (Section 1) |
| Bounds | `P0_bounds`, `P0_lt'` | 1.97559 < P0 < 1.9755931 |
| Bounds | `island_one/two/three`, `crosswalls_star/path`, `y_and_crosswall`, `h_pattern_a/b` | every numerical comparison of Section 4 |
| Bounds | `stray_budget` | (2P0 − 2√π)/c < 0.13835 (Section 8, Step 1) |
| Bounds | `merge_gain` | 0 < b ≤ 0.13835 ⇒ 1.58b < √(πb)/3 (Section 8, Step 3) |
| Transcendence | `P0_transcendental` | P0 is transcendental over ℚ (uses Mathlib's `Real.transcendental_pi`) |
| DualDido | `dual_core`, `dual_form` | Lemma C for c > 0 and A = c²h(θ) > 0 |
| Counting | `Br_center`, `Phi_center` | B_R(u,u) = πR/6 and Φ(c⋆) = P0 (Section 5) |
| Counting | `cap_split` | the cap-area choice in the proof of Lemma 8 |
| Stray | `hS_ge` | h(s) ≥ c·s on [0, 1/4) |
| Stray | `delta_bounds` | |δ_i| ≤ A_S and Σ|δ_i| ≤ 2A_S after merging |
| NoteChecks | `P0_eq_note` | P0 = √2 + √(1 + π/3 − √3), the value in the research note by aishvar (see below) |
| NoteChecks | `note_cos_eq`, `note_area`, `note_fit` | that note's construction identities: cos θ = a + c, θ − ca = k²/4, k² − 4a² = π/3 − 1 > 0 |
| NoteChecks | `note_target`, `note_small_piece`, `note_separating`, `note_opposite`, `note_six` | every numerical cutoff in that note's table (page 7) |
| NoteChecks | `note_bracket`, `note_opposite_all`, `note_ratio` | that note's one-variable inequalities on [0.49, 1] (Sections 3 and the step to (6)) |
| Hybrid | `hybrid_equal`, `hybrid_loss` | the arithmetic of the paper's shorter route through the main case: the calibration bound equals P0 at equal areas, and a corner region of area 1/4 + δ, δ ≥ −0.13835, loses at most 0.674·|δ| |

## Theorems whose geometric inputs are explicit hypotheses

| Theorem | Hypotheses that stand for unformalized geometry |
|---|---|
| `four_layouts` | the counting relations from Euler's formula and the Jordan curve theorem (Section 3) |
| `region_bound` | the cell areas of one region (each cell's bound √(π·area) comes from Lemma H, not formalized) |
| `stray_area_small` | 2L ≥ Σ(√π/2 + h(s_i)) (from Lemma H) and L ≤ P0 |
| `merging_contradiction` | the merged split satisfies Theorem 1α; each merge saves √(πb_k)/3 (Lemma H) |

## Not formalized

- The isoperimetric inequality for rectifiable curves and Lemmas A, B, D–G built on it, and the
  geometric part of Lemma 8. Mathlib has no isoperimetric inequality.
- The Jordan curve theorem and Euler's formula for plane graphs (Section 3). Mathlib has neither.
- Existence and regularity (Section 7: Maggi; Cicalese–Leonardi–Maggi) and the flat-torus
  isoperimetric profile (Howards–Hutchings–Morgan) behind Lemma H.
- The three ball-arithmetic checks (Lemma 9 and the two parts of Theorem 1α), about 1.1 million boxes
  with arcsin and square roots. `native_decide` would add trust in the compiler, so it is not used.

So these files do not prove Theorem 1 or Theorem 3 by themselves.

## The research note by aishvar

"The least perimeter of four equal-area regions in a square", Revision 3, December 2026,
github.com/aishvar/square-partition (commit 07d84f2), gives a separate, shorter proof of the same
minimum by a calibration with constant vector fields and the Wulff inequality. Its value equals ours
exactly (`P0_eq_note`). `NoteChecks.lean` checks its constants and numerical cutoffs. Its geometric and
measure-theoretic steps (divergence theorem on triangulations, the Wulff and isoperimetric
inequalities, the Jordan curve theorem, polygonal density of Braides–Conti–Garroni, and the
Figalli–Maggi–Pratelli equality case) are not formalized here.
