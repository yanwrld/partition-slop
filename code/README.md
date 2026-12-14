# Code, certificates and logs

Every computer check that a proof relies on uses rigorous ball arithmetic (python-flint), and each
ships with the log of its last run. Scripts marked *not part of the proof* are floating-point
cross-checks or explorations.

| Folder | Problem | Paper | Status |
|---|---|---|---|
| `n3/` | square into 3 equal areas | `papers/square3.pdf` | proven without computer (pressure duality, Lean-checked, not yet independently refereed); checks below are optional numerical confirmation |
| `n4/` | square into 4 equal areas | `papers/square4.pdf` | computer-assisted proof (second proof) |
| `n5to10/` | square into 5 to 10 equal areas | none (see `n5to10/README.md`) | numerical |
| `disk4/` | disk into 4 equal areas | `papers/disk4.pdf` | computer-assisted proof (not yet independently refereed) |

## Setup

Python 3 (tested with 3.13) and:

```
pip install python-flint==0.9.0 mpmath scipy sympy numpy
```

`n5to10/` also needs `shapely` and `matplotlib`. The Lean files are in `../lean/` with their own README.

Each command below is run from inside its folder and prints `RESULT True` (or the stated output) when
the check passes. Times are from the logged runs on one core. Commands that take a log name overwrite
that log.

## Square into 3 (`n3/`)

Since revision 4 of `papers/square3.pdf` (Lemma 6.1 and Theorem 8.1 in the condensed revision 5; Lemma 7.1 and Theorem 9.1 in the long version, git commit `6ca82d6~1`), they are proved by hand (pressure duality); the three checks below are **not required**. They are kept as an independent numerical confirmation (ball arithmetic) of the same inequalities.

| Check | Command | Expected | Time |
|---|---|---|---|
| Lemma 6.1 away from the Y | `python3 cert_far.py 0.02 far_run.log` | `'fail': 0` | 2 s |
| Hessian on the box around the Y | `python3 cert_local.py 0.02 local_run.log` | `'fails': 0` | 15 s |
| Constants of the connectedness section | `cd conn && python3 constants.py` | all `True` | seconds |
| Unequal areas, main case (Theorem 8.1) | `cd conn && python3 cert_alpha.py 1.4 0.092 alpha_run.log` | `'fail': 0` | 50 s |

`dido.py` holds the certified Dido bounds used by all three; `conn/constants.py` is a numerical print-out of the constants of the connectedness section. Not part of the proof: `sanity_far.py`,
`relax.py`, `hess_num.py`, `conn/explore_alpha.py`, `tricks/`.

## Square into 4 (`n4/`)

The condensed paper (revision 4) proves the main case by calibration (Lemma 6.2 and Corollary 6.3, from aishvar's note; Section 10
of the long version, git commit `6ca82d6~1`) with no computer, for equal and unequal areas. The only computer check the proof needs is
`alpha_cases.py` (Theorem 8.1, every layout except the main case). The Dido-route checks of the main case (Lemma 6.4, two parts, and
`verify_alpha.py`) are independent alternatives, not needed.

| Check | Command | Expected | Time |
|---|---|---|---|
| Lemma 6.4, part 1 (alternative, not needed) | `python3 verify.py 0.02` | `RESULT True`, 393,175 boxes | 3 min |
| Lemma 6.4, part 2 (alternative, not needed) | `python3 -c "import local4; print(local4.check_adaptive(0.02,160))"` | `(True, ...)`, 35,544 sub-squares | minutes |
| Theorem 8.1, all layouts but the main case (needed) | `python3 alpha_cases.py` | `RESULT True`, 23,549 boxes | 2 min |
| Theorem 8.1, main case (alternative to Corollary 6.3, not needed) | `python3 verify_alpha.py 0.01` | `RESULT True`, 713,621 boxes | about 30 min |
| Symbolic identities | `python3 symcheck.py` | the four lines with a minus sign print `0` | seconds |

Logs: `final_run.log`, `local4_run.log`, `alpha_cases.log`, `verify_alpha_run.log` (`alpha_run.log` is an
older run kept for the record). More detail in `n4/README.md`. Not part of the proof: `sanity.py`, `F.py`,
`chk.py`, `as_bound.py`.

## Square into 5 to 10 (`n5to10/`)

Numerical only. `n5to10/README.md` explains the method. To reproduce from scratch:

```
mkdir -p runs
python3 search.py 5 1200        # repeat for n = 6..10 (start counts in n5to10/README.md); long
python3 pf_search.py 5 40       # phase-field cross-check, repeat for n = 6..10; long
python3 final.py                # needs runs for every n = 5..10; writes results.json and the pictures
```

The raw run files (about 10 MB of pickles) are not included; their logs are in `runs/`, and the final
layouts are in `results.json` and `nN_layouts.pkl`.

## Disk into 4 (`disk4/`)

The paper's own checks (run from `disk4/v2/`): `python3 constants.py`, `python3 explicit.py` (20 checks, ALL OK, 6 s), `python3 hfam.py` (702 boxes, 8 s); logs in `v2/logs/`. The table below is the earlier route.

Statuses follow the condensed `papers/disk4.pdf` (revision 5): Proposition 3.1, Theorem 5.2 and Proposition 5.10 are
computer-assisted, and Theorem 1.1 (the H is the unique least-perimeter
partition, Cañete–Ritoré Conjecture 5.2) is computer-assisted (Lemma K and the symmetrization Lemma sym are proved in the paper, with no cited symmetrization theorem). It has not been independently
refereed. **Only `v2/` checks the numbers of the paper** (`constants.py`, `explicit.py`, `hfam.py`; written from the formulas of the paper; see `disk4/v2/README.md`). The checks in the table below are an *earlier route* with different constants (lambda = 0.4, t0 = 0.06, window [0.635, 0.939], outer part |b| >= 0.7 and s >= 0.5, a 303,659-cell table for Phi, not the explicit inequalities (S1)-(S6)); they corroborate the method, not the paper's inequalities, and the proposition numbers in the table refer to that route's analogues. Scripts that mention Theorems A, B, 4.1, 6.4 or Step 1-4 belong to earlier revisions of the paper, whose numbering is not that of the condensed paper (see the long version, git commit `6ca82d6~1`, for revision 4).

| Check | Command | Expected | Time |
|---|---|---|---|
| Constants (L*, s*, areas), Proposition 3.1 | `python3 constants.py` | all `True` | seconds |
| Unique equal-area H near s* (Krawczyk), earlier route | `python3 krawczyk.py` | `RESULT True` | seconds |
| No other equal-area H (branch and bound), earlier route | `python3 bb.py 0.01` | `RESULT True`, 3152 boxes, 0 fails | 1 s |
| Topology budget (earlier route; Proposition 5.10 and Lemma 5.9 in the current paper) | `python3 budget.py` | all `True` | seconds |
| Topology budget, case split (earlier route) | `python3 budget2.py` | `True`, one intended `False` | seconds |
| Stray area below 0.06 (earlier route; Proposition 5.4 in the current paper) | `cd stray && python3 stray_thm.py 0.06` | `RESULT True` | 100 s |
| Compactness, s <= 0.99 and abs(b) <= 0.95 (earlier route) | `python3 step3.py` | `RESULT True` | under 1 s |
| Stray area below 0.06 for minimizers of $L+\mu\Delta$ (earlier route; in the current paper Proposition 5.4 is proved from (S1)-(S6) with no table) | `cd stray && python3 pen_stray.py 2.2 -1.4 0.06` | `RESULT True`; writes `pen_table.json` | 5 min |
| Area window, Lemma 5.7 (run after `pen_stray.py`) | `python3 window.py` | window [0.635068, 0.938796] | seconds |
| Non-H layouts excluded at unequal areas | `python3 layouts_pen.py 2.2 0.635 0.939` | `RESULT True`, 49 boxes (Proposition 5.10) | seconds |
| H family at unequal areas (Proposition 5.12): $F\ge L^*$, equality only at the H | `python3 hpen.py 2.2 0.635 0.939` | `RESULT True`, 60,946 inner boxes, none unresolved | under 1 min |

Logs sit next to the scripts: `constants.log`, `krawczyk.log`, `bb_final.log`, `budget.log`,
`budget2.log`, `stray/stray_thm_006.log`, `step3.log`, `stray/pen_stray.log`, `window.log`, `layouts_pen.log`,
`hpen.log`. The Krawczyk box is `s*` plus or minus 0.01 in each of
three variables. The branch and bound needs the central wall's area term rewritten as a series in
the squared junction distance (smooth at the junctions' collision), see `hgeom.py`.

`stray/stray_thm_005.log` records that the same check fails at 0.05. `numsearch.py` is a
non-rigorous random search. `merge_threshold.py` and `penalty.py` are floating-point explorations
that guided the choice of constants, not part of any theorem. In `stray/`, `rkx.py`, `stray_thm.py`
and `pen_stray.py` are rigorous; `kfun.py`, `pen_scan.py` and `conc.py`
are floating-point explorations; `conc.py` needs a 1.9 MB grid file `kx_grid.pkl` that is not
included (`pen_scan.py` regenerates it).
