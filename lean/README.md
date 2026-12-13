# Lean 4 formalization: shortest four-way equal-area split of the square

Section, lemma and theorem numbers below are those of `papers/square4.pdf` (revision 3). The comments in the `.lean` files use the same numbering. Lean's `P0` is the paper's L*, and Lean's `h(s)` is the paper's g(s).

Build: Lean toolchain `leanprover/lean4:v4.37.0-rc2` (see `lean-toolchain`), Mathlib from git `master`
(pinned in `lake-manifest.json`). Run `lake build`, then `lake env lean AxiomsCheck.lean`.

Result of `lake build`: success, no `sorry`, no `axiom` declarations, no `native_decide`.
`AxiomsCheck.lean` prints, for each of the 41 main theorems, exactly
`[propext, Classical.choice, Quot.sound]` (Lean's and Mathlib's built-in axioms). Log: `axioms.log`.

## What is proved (no hypotheses beyond those shown)

| File | Theorem | Statement (proof section) |
|---|---|---|
| Constants | `K_eq`, `K_mul_u_sq`, `P0_closed`, `area_identity` | K = 1 + (2+√3)(π/3−1); K·u² = 1/4; P0 = √2 + (π(√6+√2)/3 − 2√2)·u (Section 3.1) |
| Bounds | `P0_bounds`, `P0_lt'` | 1.97559 < P0 < 1.9755931 |
| Bounds | `island_one/two/three`, `crosswalls_star/path`, `y_and_crosswall`, `h_pattern_a/b` | every numerical comparison of Section 6 |
| Bounds | `stray_budget` | (2P0 − 2√π)/c < 0.13835 (Section 9, Stage A) |
| Bounds | `merge_gain` | 0 < b ≤ 0.13835 ⇒ 1.58b < √(πb)/3 (Section 9, Stage C) |
| Transcendence | `P0_transcendental` | P0 is transcendental over ℚ (uses Mathlib's `Real.transcendental_pi`) |
| DualDido | `dual_core`, `dual_form` | Lemma 4.3 (dual form) for c > 0 and A = c²h(θ) > 0 |
| Counting | `Br_center`, `Phi_center` | B_R(u,u) = πR/6 and Φ(c⋆) = P0 (Section 7) |
| Counting | `cap_split` | the cap-area choice in the proof of Lemma 7.1 |
| Stray | `hS_ge` | h(s) ≥ c·s on [0, 1/4) |
| Stray | `delta_bounds` | |δ_i| ≤ A_S and Σ|δ_i| ≤ 2A_S after merging |
| NoteChecks | `P0_eq_note` | P0 = √2 + √(1 + π/3 − √3), the value in the research note by aishvar (see below) |
| NoteChecks | `note_cos_eq`, `note_area`, `note_fit` | that note's construction identities: cos θ = a + c, θ − ca = k²/4, k² − 4a² = π/3 − 1 > 0 |
| NoteChecks | `note_target`, `note_small_piece`, `note_separating`, `note_opposite`, `note_six` | every numerical cutoff in that note's table (page 7) |
| NoteChecks | `note_bracket`, `note_opposite_all`, `note_ratio` | that note's one-variable inequalities on [0.49, 1] (Sections 3 and the step to (6)) |
| Hybrid | `hybrid_equal`, `hybrid_loss` | the arithmetic of the shorter route of Section 10 through the main case: the calibration bound equals P0 at equal areas, and a corner region of area 1/4 + δ, δ ≥ −0.13835, loses at most 0.674·|δ| (Corollary 10.3) |

## Theorems whose geometric inputs are explicit hypotheses

| Theorem | Hypotheses that stand for unformalized geometry |
|---|---|
| `four_layouts` | the counting relations from Euler's formula and the Jordan curve theorem (Section 5) |
| `region_bound` | the cell areas of one region (each cell's bound √(π·area) comes from Lemma 9.2, not formalized) |
| `stray_area_small` | 2L ≥ Σ(√π/2 + h(s_i)) (from Lemma 9.2) and L ≤ P0 |
| `merging_contradiction` | the merged split satisfies Theorem 9.1; each merge saves √(πb_k)/3 (Lemma 9.2) |

## Not formalized

- The isoperimetric inequality for rectifiable curves and Lemmas 4.1, 4.2 and 4.4–4.7 built on it, and the
  geometric part of Lemma 7.1. Mathlib has no isoperimetric inequality.
- The Jordan curve theorem and Euler's formula for plane graphs (Section 5). Mathlib has neither.
- Existence and regularity (Section 8: Maggi; Cicalese–Leonardi–Maggi) and the flat-torus
  isoperimetric profile (Howards–Hutchings–Morgan) behind Lemma 9.2.
- The ball-arithmetic checks (both parts of Lemma 7.2 and both items of Appendix A.2 for Theorem 9.1), about 1.1 million boxes
  plus 35,544 Hessian sub-squares, with arcsin and square roots. `native_decide` would add trust in the compiler, so it is not used.

So these files do not prove Theorems 3.2 or 1.1 by themselves.

## The research note by aishvar

"The least perimeter of four equal-area regions in a square", Revision 3, December 2026,
github.com/aishvar/square-partition (commit 07d84f2), gives a separate, shorter proof of the same
minimum by a calibration with constant vector fields and the Wulff inequality. Its value equals ours
exactly (`P0_eq_note`). `NoteChecks.lean` checks its constants and numerical cutoffs. Its geometric and
measure-theoretic steps (divergence theorem on triangulations, the Wulff and isoperimetric
inequalities, the Jordan curve theorem, polygonal density of Braides–Conti–Garroni, and the
Figalli–Maggi–Pratelli equality case) are not formalized here.

---

# Lean 4 formalization: the disk into four equal areas (`DiskProof`)

Numbers refer to `papers/disk4.pdf` (revision 4). Build with `lake build DiskProof`, then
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

Numbers refer to `papers/square3.pdf`. Build with `lake build Sq3Proof`, then
`lake env lean Sq3AxiomsCheck.lean`. Result: success, no `sorry`, no `axiom`, no `native_decide`;
each of the 201 theorems reports exactly `[propext, Classical.choice, Quot.sound]` (log: `sq3_axioms.log`).
This covers the arithmetic layers and, by a new computer-free argument, Lemma 7.1 and Theorem 9.1; the geometry is not formalized (see below).

## What is proved

| File | Theorems | Statement |
|---|---|---|
| Constants | `Lstar_eq`, `ystar_area`, `Lstar_bounds`, `ystar_bounds` | L₃ = y* + 2·π/6, the area equation defining y*, 1.623278 < L₃ < 1.6232783 |
| MainCase | `integral_sqrt_one_sub_sq_half`, `Y_area_integral`, `Y_arc_length`, `Y_length` | Section 3: ∫₀^{1/2}√(1−x²) = π/12 + √3/8, so the Y's bottom regions have area 1/3; each arc has length π/6 |
| MainCase | `dido_alg`, `dido_arc`, `arcArea_eq_segment`, `arcLen_smul`, `arcArea_smul` | the algebra of Lemma 4.2 (Dido) given the isoperimetric inequality as a hypothesis; arc geometry and scaling |
| MainCase | `hasDerivAt_hfun`, `hfun_strictMonoOn`, `hfun_surj`, `hinv`, `phi`, `phi_arc`, `phi_scale` | h is a strictly increasing bijection (0,π) → (0,∞); φ(c,A) defined through its inverse |
| MainCase | `hasDerivAt_arcLen_theta`, `hasDerivAt_arcArea_theta`, `phi_dA_param`, `phi_dc_param` | (eq:phider) ∂_Aφ = 2 sin θ / c and ∂_cφ = cos θ, in the θ parametrization |
| MainCase | `Phi`, `Phi_symm`, `Phi_critical_value`, `critical_dx`, `critical_dy`, `critical_db` | (eq:Phi) Φ(1−x,y,−b) = Φ(x,y,b), Φ(v*) = L₃, and the derivative arithmetic at v* in Lemma G |
| EasyCases | `one_arc_table`, `island_gt`, `cross_walls_gt`, `Y_one_side`, `Y_all_one_side` | Lemmas E, F and Proposition 6.1: every non-main layout has L > L₃ (L ≥ 1.7236 for a Y with two ends on one side) |
| EasyCases | `count_layouts` | Proposition 5.1 with the Euler-formula relations as hypotheses: (n_J, t, n_×) = (0,0,2) or (1,1,0) |
| EasyCases | `large_b` | Lemma G, large b: |b| > 1.1 ⇒ 2√(π|b|/2) − y > 1.6289 > L₃ |
| EasyCases | `area_range`, `island_alpha`, `eArc_bound`, `cross_walls_alpha`, `sqrt2pi_lipschitz`, `eArc_lipschitz`, `alpha_Y_one_side`, `alpha_Y_all_one_side` | Theorem 9.1 outside the main case: L > L₃ − 1.4 Σ|δᵢ| |
| Stray | `Iw_sum_ge`, `Iw_ratio`, `Gam_ge`, `region_perimeter_bound` | Section 10 Step 1: Γ(s) ≥ c·s on [0,1/3), c = 6(2√(π/6)−1) |
| Stray | `stray_budget_conn`, `stray_area_small_conn`, `stray_area_small_regions` | (2L₃ − 3)/c < 0.0919, so the stray area is below 0.0919 |
| Stray | `delta_bounds_conn`, `delta_sum_le_moves` | Step 2: \|δᵢ\| ≤ A_S and Σ\|δᵢ\| ≤ 2Σb_k |
| Stray | `budget_lt_threshold`, `sqrt_gain_pos`, `merging_contradiction_conn`, `prop_conn_arith` | Step 3: ½√(πb) > 2.8b for 0 < b ≤ 0.0919, and the contradiction proving Proposition 10.1 |
| Identity | `Fmin_closed_form`, `Fmin_half`, `two_Fmin_half_add` | F_min(c) = ½(arcsin c + c√(1−c²)), and 2F_min(1/2) + 2/3 = L₃ |
| Identity | `sideF_arcsin`, `sideF_strict_min` | Proposition 12.1(1): the side bracket has its strict minimum F_min(c) at sin θ = c, on all of (0, π/2] |
| Identity | `identity_algebra`, `Fmin_strictConcaveOn`, `Theta_pos`, `Theta_eq_zero_iff` | Proposition 12.1(2): the identity, and Θ(x) ≥ 0 with equality only at x = 1/2 |

## Hypotheses that stand for unformalized geometry

- `count_layouts`: the counting relations from Euler's formula and the Jordan curve theorem. It also takes "with no junction every wall is a cross-wall" (n_× = 2 + t when n_J = 0), which the paper uses implicitly.
- `dido_alg`, `dido_arc`: the isoperimetric inequality (Lemma 4.1).
- EasyCases layout theorems: the lower bounds Pᵢ ≥ … from Lemmas 4.3–4.5 and the identity 2L = ΣP(Rᵢ).
- Stray: Lemma 10.2 (Lemma H; now proved in the paper by reflection and projections, whose arithmetic and projection core are in LemmaHArith and GeomProj), "each moved piece shares at least ½√(πb) of wall with one neighbor", and Theorem 9.1 (its main case is now `alpha_main`).

## Computer-free: Lemma 7.1 and Theorem 9.1 (pressure duality, `code/n3/tricks/PRESSURE_DUAL.md`)

| File | Theorems | Statement |
|---|---|---|
| Bracket | `phi_ge_chord`, `sideF_ge_Fmin`, `bracket` | one wall, one pressure p: φ(c,\|a\|/2) − p·a ≥ F_min(pc)/p, or the wall is at least (π − arcsin pc)/p long |
| BracketStrict | `sideF_eq_Fmin_iff`, `bracket_eq`, `stem_eq`, `side_wall_eq` | equality in the bracket bound only for the arc of half-angle arcsin(pc) |
| Pressure | `Fmin_chord`, `Fmin_cubic`, `split_identity`, `pressure_bound`, `penalty`, `fail_left/right/stem` | the pressure splitting with p₁ = 2(1−x), p₂ = 1/(2(1−x)) and the bound Φ − L₃ ≥ (1−2x)²·R, R > 0 |
| LemmaG | `lemmaG_hand` | **Lemma 7.1**: Φ(x,y,b) ≥ L₃ for 0 < x < 1, 0 < y, all b; strict if x ≠ 1/2 |
| LemmaGEq | `lemmaG_eq`, `lemmaG_eq_iff` | equality case: Φ(x,y,b) = L₃ iff (x,y,b) = (1/2, y*, 0) |
| LemmaG | `alpha_main` | **main case of Theorem 9.1** for all δ and any penalty K ≥ 1 |
| Assembly, Final | `theorem_7_2_hand`, `theorem_9_1_hand`, `theorem_1_1_geometric` | Theorems 7.2, 9.1 and 1.1 with only geometric hypotheses (layout analysis, existence/regularity, Section 10 absorption data) |

| GeomPilot | `volume_image_Icc_le_eVariationOn`, `crossing` | **Lemma 4.4 (Crossing)**, for curves of bounded variation: if 1-Lipschitz projections of finitely many curves cover [0,1], their lengths sum to at least 1 |

| LemmaHArith | `full_lines_bound`, `two_direction_bound`, `lemmaH_opposite`, `lemmaH_adjacent` | arithmetic of the elementary proof of Lemma 10.2 (Lemma H), replacing the torus-profile citation (`code/n3/tricks/CONNECTEDNESS_NOTES.md`) |
| LemmaHArith | `eArc_lipschitz2`, `alpha_Y_one_side_K1`, `alpha_Y_all_one_side_K1`, `step3_K1` | Theorem 9.1's easy cases and Section 10 Step 3 with penalty K = 1 |

| GeomProj | `crossing_measure`, `length_ge_two_projections`, `two_direction_crossing`, `two_direction_length_ge_one` | the geometric core of the elementary Lemma 10.2 for curves of bounded variation in the plane: V(x) + V(y) ≤ √2·length, and walls whose two projections cover [0,1] up to full lines of measures σv, σh with σv + σh − σvσh ≤ 1/2 have total length ≥ 1 |

| Isoperimetric | `wirtinger`, `isoperimetric_energy`, `isoperimetric_const_speed`, `isoperimetric_const_speed_abs` | Wirtinger's inequality, and **the isoperimetric inequality** 4π\|A\| ≤ ℓ² for C¹ closed curves of constant speed (Hurwitz's Fourier proof); Lemma 4.1 for C¹ curves, without the equality case |
| IsoperimetricGeneral | `isoperimetric_general`, `isoperimetric_general_abs`, `eVariationOn_eq_integral`, `isoperimetric_general_eVariationOn` | The isoperimetric inequality 4π\|A\| ≤ ℓ² for C¹ closed curves with nonvanishing speed (reparametrised by arc length), and length = `eVariationOn` for C¹ curves, so ℓ is the curve's variation; Lemma 4.1 for C¹ regular curves, without the equality case |
| Dido | `isoperimetric_energy_eq`, `isoperimetric_const_speed_eq`, `isoperimetric_pw`, `concat_isoperimetric`, `chord_le_length`, `dido` | **Equality case** of the isoperimetric inequality (a constant-speed C¹ closed curve with 4πA = ℓ² is a circle traversed once: Lemma 4.1 with equality), the inequality for piecewise-C¹ curves with an explicit defect term, and **Dido's inequality** (Lemma 4.2) ℓ ≥ φ(c, \|A\|) for C¹ constant-speed arcs, A the area enclosed with the chord; equality clause in `DidoEq` |
| Reflect | `reflect_half`, `reflect_half_signed`, `reflect_half_chord`, `reflect_corner` | Reflection (Lemma 4.3) for one C¹ constant-speed arc: ends on a line ⇒ 2π\|A\| ≤ ℓ²; arc from one axis to the other, meeting the second at a right angle ⇒ π\|A\| ≤ ℓ². Weaker than the paper: one arc, not a union of regions; the corner case needs the right angle |
| DidoEq | `dido_eq`, `reflect_half_eq`, `concat_defect`, `const_dist` | **Equality clause of Dido's inequality** (Lemma 4.2): a C¹ constant-speed arc with positive chord and area attaining ℓ = φ is a circular arc; likewise for equality in the half-plane reflection bound |
| MainGeom | `unfold_dido`, `wall_left`, `wall_bottom`, `wall_right`, `main_geom_Phi`, `main_geom_Lstar`, `main_geom_alpha`, `layout_of_geom` | **Section 7 from the walls**: for three C¹ constant-speed walls from a junction to the left, bottom and right sides, unfolding by reflection and `dido` give length ≥ Φ(x,y,b), hence ≥ L₃ (Lemma 7.1). So the `hL` field of the main-case layout is derived, not assumed. Remaining hypotheses: the area link (eq:areas) between the regions' areas and the signed areas, the right angle at each end, and the wall/region incidence of the layout |

These replace all three ball-arithmetic checks for n = 3 (1,870 + 32,768 + 93,597 boxes).

## Not formalized

- The isoperimetric and Dido inequalities for general rectifiable curves (only C¹ curves are done, in `Isoperimetric`, `IsoperimetricGeneral` and `Dido`), the reflection Lemma 4.3 beyond a single C¹ arc, the Jordan curve theorem and Euler's formula, existence and regularity (Section 8), and the full Lemma H (only its arithmetic and projection core are in Lean).
- The remark F(0.98, 1.5) < F_min(0.98) after Proposition 12.1 (true numerically, margin ≈ 0.018).

So these files check everything in the proof of Theorem 1.1 except the geometry, which enters `theorem_1_1_geometric` as hypotheses.

## Notes on the paper found while formalizing

- Lemma F and the Lemma E table write 2√(π/3) = 2.0467 and "L ≥ 2.0467"; the value is 2.046653…, so the lower bound should read 2.0466. Harmless (only > L₃ is used).
- No other numerical constant or formula checked was wrong.
