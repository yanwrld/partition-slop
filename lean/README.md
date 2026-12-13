# Lean 4 formalization: shortest four-way equal-area split of the square

Section, lemma and theorem numbers below are those of the condensed `papers/square4.pdf` (revision 4, condensed). The comments in the `.lean` files use the same numbering. Items that exist only in the longer version (git commit `6ca82d6~1`) are marked as such. Lean's `P0` is the paper's L*, and Lean's `h(s)` is the paper's g(s).

Build: Lean toolchain `leanprover/lean4:v4.37.0-rc2` (see `lean-toolchain`), Mathlib from git `master`
(pinned in `lake-manifest.json`). Run `lake build`, then `lake env lean AxiomsCheck.lean`.

Result of `lake build`: success, no `sorry`, no `axiom` declarations, no `native_decide`.
`AxiomsCheck.lean` prints, for each of the 41 main theorems, exactly
`[propext, Classical.choice, Quot.sound]` (Lean's and Mathlib's built-in axioms). Log: `axioms.log`.

## What is proved (no hypotheses beyond those shown)

| File | Theorem | Statement (proof section) |
|---|---|---|
| Constants | `K_eq`, `K_mul_u_sq`, `P0_closed`, `area_identity` | K = 1 + (2+√3)(π/3−1); K·u² = 1/4; P0 = √2 + (π(√6+√2)/3 − 2√2)·u (Section 2) |
| Bounds | `P0_bounds`, `P0_lt'` | 1.97559 < P0 < 1.9755931 |
| Bounds | `island_one/two/three`, `crosswalls_star/path`, `y_and_crosswall`, `h_pattern_a/b` | every numerical comparison of Section 5 |
| Bounds | `stray_budget` | (2P0 − 2√π)/c < 0.13835 (Section 8, Stage A) |
| Bounds | `merge_gain` | 0 < b ≤ 0.13835 ⇒ 1.58b < √(πb)/3 (Section 8, Stage C) |
| Transcendence | `P0_transcendental` | P0 is transcendental over ℚ (uses Mathlib's `Real.transcendental_pi`) |
| DualDido | `dual_core`, `dual_form` | Lemma 3.3 (dual form) for c > 0 and A = c²h(θ) > 0 |
| Counting | `Br_center`, `Phi_center` | B_R(u,u) = πR/6 and Φ(c⋆) = P0 (Section 6) |
| Counting | `cap_split` | the cap-area choice in the proof of Lemma 6.1 |
| Stray | `hS_ge` | h(s) ≥ c·s on [0, 1/4) |
| Stray | `delta_bounds` | |δ_i| ≤ A_S and Σ|δ_i| ≤ 2A_S after merging |
| NoteChecks | `P0_eq_note` | P0 = √2 + √(1 + π/3 − √3), the value in the research note by aishvar (see below) |
| NoteChecks | `note_cos_eq`, `note_area`, `note_fit` | that note's construction identities: cos θ = a + c, θ − ca = k²/4, k² − 4a² = π/3 − 1 > 0 |
| NoteChecks | `note_target`, `note_small_piece`, `note_separating`, `note_opposite`, `note_six` | every numerical cutoff in that note's table (page 7) |
| NoteChecks | `note_bracket`, `note_opposite_all`, `note_ratio` | that note's one-variable inequalities on [0.49, 1] (Sections 3 and the step to (6)) |
| Hybrid | `hybrid_equal`, `hybrid_loss` | the arithmetic of the calibration route through the main case (Lemma 6.2 and Corollary 6.3 of the condensed paper; Section 10 of the long version): the calibration bound equals P0 at equal areas, and a corner region of area 1/4 + δ, δ ≥ −0.13835, loses at most 0.674·|δ| |

## Theorems whose geometric inputs are explicit hypotheses

| Theorem | Hypotheses that stand for unformalized geometry |
|---|---|
| `four_layouts` | the counting relations from Euler's formula and the Jordan curve theorem (Section 4) |
| `region_bound` | the cell areas of one region (each cell's bound √(π·area) comes from Lemma 8.2, not formalized) |
| `stray_area_small` | 2L ≥ Σ(√π/2 + h(s_i)) (from Lemma 8.2) and L ≤ P0 |
| `merging_contradiction` | the merged split satisfies Theorem 8.1; each merge saves √(πb_k)/3 (Lemma 8.2) |

### Explicit inequalities (files `Taylor`, `Iv`, `Profile`, `Eval`, `Sites`, `HFam`, `Const`, `Explicit`)

No `native_decide`: rational interval arithmetic (`Iv`) with enclosure lemmas, Taylor bounds for sin/cos with remainder (`Taylor`), and rational comparisons by kernel evaluation (`decide +kernel`, no extra axioms). The profile is specified by its parametrization (`CapSpec`: `Φ(τ a) = V a`, `Φ 0 = 0`, `Φ π = 2πλ`); `Profile` proves τ and V strictly monotone on (0,β) and (β,π) and the bracketing principle `phi_bracket`.

| Item | Theorem | Margin proved (paper's Python margin) |
|---|---|---|
| s*, L* | `const_exists`: s* in [s1,s2], s2-s1=1e-20 (0.12201015667671759164..), a_end(s*)=π/4, L* in [3.945702967267185713, 3.945702967267185715] | |
| (S1) | `S1` | 0.2958 |
| (S2) | `S2` | 2.1807 |
| (S3)-(S6) | `S3`..`S6` (B = 2L*+2πλ-4Φ(q)) | 0.5822, 0.8002, 0.0975, 2.7510 |
| (M) | `M` | 0.1419 (in I(t0)/(4t0)) |
| (L1)-(L4) | `L1`..`L4` | 1.0524, 0.9623, 1.2943, 0.3103 |
| (L5)-(L8) | `L5a`,`L5b`,`L6`,`L7`,`L8` | chord form; L5a margin about 0.014 absolute |

All hypotheses are `CapP Φ` / `CapI I` (the parametrization of Φ_0.45 and of I) and `LstarOK L*`.

## Not formalized

- Circular symmetrization, the isoperimetric inequality for cycles, existence and regularity (C1, C2), the topological layout count, concavity of Φ (only its parametrization and monotonicity pieces).
- Numerics still checked only in Python interval arithmetic (`code/disk4/v2`): (W) (112 vertex sums, needs the vertex-enumeration argument and more Φ values), (H1)-(H3) (hcap, arctan values), the near-H local lemma estimates and the branch and bound over the H family.
- The corollary feeding `S1`-`S6`, `M`, `L*` into `region_stray`/`merge` is not stated separately; the theorems match the hypotheses of `region_stray` (`P = π`, `q = π/4`, `t₀ = 13/200`, `μ = 11/5`, `ν = -7/5`, `B = Bconst`).

---

# Lean 4 formalization: the disk into four equal areas (`DiskProof`)

Numbers refer to the condensed `papers/disk4.pdf` (revision 5, condensed); the numbering of Sections 3–5 and of their definitions, lemmas and propositions is unchanged from revision 4, the main theorem is now Theorem 1.1 (it was 1.2). Build with `lake build DiskProof`, then
`lake env lean DiskAxiomsCheck.lean`. Result: success, no `sorry`, no `axiom`, no `native_decide`;
each of the 45 theorems reports exactly `[propext, Classical.choice, Quot.sound]` (log: `disk_axioms.log`).

## What is proved

| File | Theorem | Statement |
|---|---|---|
| Trig | `hasDerivAt_hf`, `hasDerivAt_gf`, `gd_eq` | derivatives of h(x) = (x − sin x cos x)/(4 sin²x) and g(x) = x/sin x, and g′ = 2 sin x · h′ |
| Trig | `hasDerivAt_t_a`, `hasDerivAt_t_b`, `key_a`, `dK_level`, `curvature_ratio` | along a level set of t = 4 sin²a (h(a)+h(b)), dK/da = 2 cos(a+b), and ∂K/∂t = sin b / sin a (capillary profile proposition) |
| Trig | `dt_line`, `h_reflect`, `h_neg`, `hasDerivAt_slope` | the monotonicity of t along lines a+b = c, h(a)+h(π−a) = π/(4 sin²a), oddness of h, and Φ″ < 0 |
| Trig | `poisson_bound`, `hasDerivAt_poisson` | the two identities behind the harmonic-measure bound of the outer H region |
| Concave | `chord_zero`, `sum_chord`, `region_bound`, `split_mono` | the concavity steps of Proposition stray (region total ≥ Φ(a−T̂)+Φ(T̂)) |
| Concave | `psi_ge`, `f_pos`, `two_halves`, `stray`, `region_stray` | Proposition stray from the six inequalities (S1)–(S6), taken as hypotheses |
| Concave | `stray_total` | summation over the four regions: total stray area < t₀ |
| Concave | `merge`, `merge_wins` | the merging step (M) and Corollary conn |
| Concave | `linearize` | the linearization lemma used for the three-boundary-wall layout |
| Concave | `abs_le_half_sum`, `weighted_ge`, `local_lemma` | the arithmetic of the local lemma near H_{s*} |

Φ and I appear as abstract concave functions with Φ(0) = 0; their concavity is the content of the
capillary profile proposition, whose derivative identities are in `Trig`.

## Not formalized

- Circular symmetrization, the isoperimetric inequality for cycles, existence and regularity (C1, C2),
  and the topological layout count. Mathlib has no isoperimetric inequality.
- The numerical values: (S1)–(S6), (M), the window vertex enumeration, the layout constants, and the
  branch and bound over the H family. These are checked in interval arithmetic by `code/disk4/v2`.

---

# Lean 4 formalization: the square into three equal areas (`Sq3Proof`)

Numbers refer to the condensed `papers/square3.pdf` (revision 5, condensed); items of the longer version (git commit `6ca82d6~1`) are marked as such. Build with `lake build Sq3Proof`, then
`lake env lean Sq3AxiomsCheck.lean`. Result: success, no `sorry`, no `axiom`, no `native_decide`.
`Sq3AxiomsCheck.lean` prints, for each of the 59 main theorems, exactly
`[propext, Classical.choice, Quot.sound]` (log: `sq3_axioms.log`). The library has 21 files and about 6,100 lines;
the other lemmas are helpers and are not listed. This covers the arithmetic layers and, by a computer-free
argument (pressure duality, `code/n3/tricks/PRESSURE_DUAL.md`), Lemma 6.1 and Theorem 8.1; of the geometry, the
isoperimetric and Dido inequalities for C¹ curves, reflection for a single arc and the two-direction projection bound are in Lean (see below).

## What is proved (no hypotheses beyond those shown)

| File | Theorem | Statement (paper section) |
|---|---|---|
| Constants | `ystar_area`, `Lstar_bounds`, `ystar_bounds` | the area equation defining y*; 1.623278 < L₃ < 1.6232783 (Section 2) |
| MainCase | `Y_area_integral`, `Y_arc_length`, `Y_length` | ∫₀^{1/2}√(1−x²) = π/12 + √3/8, so the Y's bottom regions have area 1/3; each arc has length π/6; the Y has length L₃ (Section 2) |
| EasyCases | `one_arc_table`, `island_gt`, `cross_walls_gt`, `Y_one_side`, `Y_all_one_side` | Lemma 3.4 and Proposition 5.1 (Lemma F, islands, is inside Proposition 5.1 here): every non-main layout has L > L₃ (L ≥ 1.7236 for a Y with two ends on one side) |
| EasyCases | `count_layouts` | Proposition 4.1 with the Euler-formula relations as hypotheses: (n_J, t, n_×) = (0,0,2) or (1,1,0) |
| Bracket | `bracket` | one wall, one pressure p: φ(c,\|a\|/2) − p·a ≥ F_min(pc)/p, or the wall is at least (π − arcsin pc)/p long (equality case: `bracket_eq`, `side_wall_eq`) |
| LemmaG | `lemmaG_hand` | **Lemma 6.1**: Φ(x,y,b) ≥ L₃ for 0 < x < 1, 0 < y, all b; strict if x ≠ 1/2 (uses `Pressure`: the pressure splitting with p₁ = 2(1−x), p₂ = 1/(2(1−x))) |
| LemmaG | `lemmaG_eq_iff` | equality case: Φ(x,y,b) = L₃ iff (x,y,b) = (1/2, y*, 0) |
| LemmaG | `alpha_main` | **main case of Theorem 8.1** for all δ and any penalty K ≥ 1 |
| EasyCases | `island_alpha`, `cross_walls_alpha`, `alpha_Y_one_side`, `alpha_Y_all_one_side` | Theorem 8.1 outside the main case, K = 1.4: L > L₃ − 1.4 Σ\|δᵢ\| (used inside `theorem_9_1_hand`; only the K = 1 versions below are listed in the axiom check) |
| Identity | `sideF_strict_min` | Proposition 12.1(1) of the long version (git commit `6ca82d6~1`; not in the condensed paper): the side bracket has its strict minimum F_min(c) at sin θ = c, on all of (0, π/2] |
| Identity | `identity_algebra`, `Theta_eq_zero_iff` | Proposition 12.1(2) of the long version (git commit `6ca82d6~1`; not in the condensed paper), a side result: the identity, and Θ(x) ≥ 0 with equality only at x = 1/2 (also `Fmin_closed_form`: F_min(c) = ½(arcsin c + c√(1−c²)), `Fmin_strictConcaveOn`) |
| Stray | `region_perimeter_bound`, `stray_area_small_regions` | Section 9, Proposition 9.2, Step 1: Γ(s) ≥ c·s on [0,1/3), c = 6(2√(π/6)−1), so (2L₃ − 3)/c < 0.0919 and the stray area is below 0.0919 |
| Stray | `delta_bounds_conn`, `delta_sum_le_moves` | Step 2: \|δᵢ\| ≤ A_S and Σ\|δᵢ\| ≤ 2Σb_k |
| Stray | `prop_conn_arith` | Step 3 and the contradiction proving Proposition 9.2 (arithmetic; ½√(πb) > 2.8b for 0 < b ≤ 0.0919 is `sqrt_gain_pos`) |
| LemmaHArith | `theorem_1_1_walls` | `hY`; existence/regularity of a minimizer in 𝒜' (Section 7: BV compactness, Lemma 7.1, Prop. 7.2, cited Thm 7.3 of Cicalese–Leonardi–Maggi, Prop. 7.4); `hconnA`; `hwalls`: every tidy split has a `WallConfig` (the output of Prop. 4.1 (Jordan curve theorem, Euler) and Prop. 5.1: island / two cross-walls / Y with two or three ends on one side, given by chains of C¹ constant-speed arcs with the incidence of the boundary chains, the enclosed areas (eq. (2), Jordan domains) and the topological dichotomy of Lemma 3.4, or the main case given by three C¹ walls and eq. (2)); `hdisc`: the Section 9 absorption data (Step 1 `3 + cA_S ≤ 2L`, Step 2 area bookkeeping, a `WallConfig` of the merged split, and for each moved cell `StrayCell`: Lemma 9.1's boundary input for the cell plus the pigeonhole `P(C) ≤ 2ℓ`). Replaces `hlayout` and the numerical fields of `Layout`/`LayoutA` and the bare `½√(πb) ≤ ℓ` of `theorem_1_1_geometric` |
| `lemmaH_opposite`, `lemmaH_adjacent` | arithmetic of the elementary proof of Lemma 9.1 (Lemma H), replacing the torus-profile citation (`code/n3/tricks/CONNECTEDNESS_NOTES.md`) |
| LemmaHArith | `alpha_Y_one_side_K1`, `alpha_Y_all_one_side_K1`, `step3_K1` | the easy cases of Theorem 8.1 and Proposition 9.2, Step 3 with penalty K = 1 (a side result of the notes) |
| GeomProj | `crossing` | **Lemma 4.4 (Crossing) of the long version (git commit `6ca82d6~1`; not in the condensed paper)**, for curves of bounded variation: if 1-Lipschitz projections of finitely many curves cover [0,1], their lengths sum to at least 1 |
| GeomProj | `length_ge_two_projections`, `two_direction_length_ge_one` | the geometric core of Lemma 9.1 for curves of bounded variation in the plane: V(x) + V(y) ≤ √2·length, and walls whose two projections cover [0,1] up to full lines of measures σv, σh with σv + σh − σvσh ≤ 1/2 have total length ≥ 1 (also `crossing_measure`, `two_direction_crossing`) |
| Isoperimetric | `isoperimetric_const_speed_abs` | **the isoperimetric inequality** 4π\|A\| ≤ ℓ² for C¹ closed curves of constant speed (Hurwitz's Fourier proof, via `wirtinger`); Lemma 3.1 for C¹ curves, without the equality case |
| IsoperimetricGeneral | `isoperimetric_general_eVariationOn` | the same for C¹ closed curves with nonvanishing speed, with ℓ the curve's variation (`eVariationOn`; also `isoperimetric_general`, `eVariationOn_eq_integral`) |
| Dido | `isoperimetric_const_speed_eq` | **equality case** of the isoperimetric inequality: a constant-speed C¹ closed curve with 4πA = ℓ² is a circle traversed once (Lemma 3.1 with equality) |
| Dido | `isoperimetric_pw` | the inequality for piecewise-C¹ closed curves with an explicit defect term (also `concat_defect`, `concat_isoperimetric` for a C¹ arc closed by a second one) |
| DidoEq | `dido_eq` | **equality clause of Dido's inequality**: a C¹ constant-speed arc with positive chord and area attaining ℓ = φ is a circular arc |
| Reflect | `reflect_half`, `reflect_corner` | Reflection (Lemma 3.3) for one C¹ constant-speed arc: ends on a line ⇒ 2π\|A\| ≤ ℓ²; arc from one axis to the other ⇒ π\|A\| ≤ ℓ² (no angle condition). One arc, not a union of regions |
| DidoEq | `reflect_half_eq` | equality in the half-plane reflection bound |
| DidoChain, DidoPW | `chain_isoperimetric_abs`, `dido`, `dido_pw` | Isoperimetric inequality for closed chains of finitely many C¹ arcs (corners allowed); **Dido's inequality** (Lemma 3.2): ℓ ≥ φ(c, \|A\|) for a C¹ constant-speed arc, A the area enclosed with the chord, and its version for an arc with one corner |
| MainGeom | `main_geom_Lstar`, `main_geom_alpha` | **Section 6 from the walls**: for three C¹ constant-speed walls from a junction to the left, bottom and right sides (any angles at the sides), unfolding by reflection and Dido give length ≥ Φ(x,y,b) ≥ L₃, and the unequal-area version |
| ReflectChain | `reflect_half_chain`, `reflect_corner_chain` | Reflection (Lemma 3.3) for a *chain* of C¹ constant-speed arcs (corners allowed, e.g. two walls of a Y meeting at the junction): ends on a line ⇒ 2π\|A\| ≤ ℓ²; line to adjacent line ⇒ π\|A\| ≤ ℓ² |
| TopWalls | `HalfTrace.bound`, `CornerTrace.bound`, `ClosedTrace.bound`, `CoverOne.bound`, `CoverTwo.bound`, `OneArcTrace.bound`, `StrayCell.bound` | the numerical consequences of Lemmas 3.1, 3.3, 3.4 and 9.1 derived from curves: √(2πm) ≤ P, √(πm) ≤ P, 2√(πm) ≤ P (isoperimetric, finitely many closed chains), 1 ≤ P (projection cover, via `crossing` / `two_direction_length_ge_one`), e(α) ≤ P, and ½√(πb) ≤ ℓ for an absorbed stray cell |
| TopWalls | `WallConfig.layout`, `WallConfig.layoutA` | a configuration of C¹ walls (island / two cross-walls / Y with ends on a side / main case with the area equations eq. (2)) yields the `Layout` (equal areas) and `LayoutA` (unequal areas) of `Assembly.lean`, using `main_geom_alpha` for the main case |
| TopWalls | `theorem_1_1_walls` | **Theorem 1.1 with curve-level inputs** (see the table below and the header of `TopWalls.lean`) |
| Assembly | `theorem_7_2_hand`, `theorem_9_1_hand`, `theorem_1_1_geometric` | Theorems 6.2, 8.1 and 1.1 with only geometric hypotheses (layout analysis, existence/regularity, Section 9 absorption data; the Lean names keep the old numbers `theorem_7_2_hand`, `theorem_9_1_hand`) |

Helpers (`Pressure.lean`: `Fmin_chord`, `Fmin_cubic`, `split_identity`, `pressure_bound`, `penalty`, `fail_left/right/stem`; `Bracket.lean`: `phi_ge_chord`, `sideF_ge_Fmin`, `sideF_eq_Fmin_iff`) and `Identity.lean` (F_min, the side bracket) are helpers and are not listed in the axiom check.

These replace all three ball-arithmetic checks for n = 3 (1,870 + 32,768 + 93,597 boxes).

## Theorems whose geometric inputs are explicit hypotheses

| Theorem | Hypotheses that stand for unformalized geometry |
|---|---|
| `count_layouts` | the counting relations from Euler's formula and the Jordan curve theorem (Proposition 4.1); it also takes "with no junction every wall is a cross-wall" (n_× = 2 + t when n_J = 0), which the paper uses implicitly |
| `one_arc_table`, `island_gt`, `cross_walls_gt`, `Y_one_side`, `Y_all_one_side` | the lower bounds Pᵢ ≥ … from Lemmas 3.3 and 3.4 (and Lemma 4.4 of the long version) and the identity 2L = ΣP(Rᵢ) |
| `region_perimeter_bound`, `stray_area_small_regions` | Lemma 9.1 (Lemma H) per region, and 2L ≥ 3 + c·A_S |
| `prop_conn_arith` | "each moved piece shares at least ½√(πb) of wall with one neighbor" (Lemma 9.1) and Theorem 8.1 for the merged split |
| `theorem_7_2_hand`, `theorem_9_1_hand`, `theorem_1_1_geometric` | the combinatorial `Layout`/`LayoutA` fields (consequences of Lemmas 3.3 and 3.4, Euler count, unfolding), existence and regularity of a minimizer, and the Section 9 absorption data |
| `main_geom_Lstar`, `main_geom_alpha` | the area link (equation (2)) and the wall/region incidence |
| `lemmaH_opposite`, `lemmaH_adjacent` | the projection/area inputs of Lemma H (the case split and the full-line measure argument are hand-proved only) |

## Not formalized

- The isoperimetric and Dido inequalities for general rectifiable curves (only C¹ curves are done, in `Isoperimetric`, `IsoperimetricGeneral` and `Dido`), the reflection Lemma 3.3 beyond a single C¹ arc, the Jordan curve theorem and Euler's formula, existence and regularity (Section 7), and the full Lemma H (only its arithmetic and projection core are in Lean).
- The remark F(0.98, 1.5) < F_min(0.98) after Proposition 12.1 of the long version (git commit `6ca82d6~1`; not in the condensed paper) (true numerically, margin ≈ 0.018).

So these files check everything in the proof of Theorem 1.1 except the geometry, which enters `theorem_1_1_geometric` as hypotheses.

## Notes on the paper found while formalizing

- Lemma F (long version) and the Lemma E table write 2√(π/3) = 2.0467 and "L ≥ 2.0467"; the value is 2.046653…, so the lower bound should read 2.0466. Harmless (only > L₃ is used).
- No other numerical constant or formula checked was wrong.
