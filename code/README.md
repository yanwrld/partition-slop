# Code, certificates and logs

Every computer check that a proof relies on uses rigorous ball arithmetic (python-flint), and each
ships with the log of its last run. Scripts marked *not part of the proof* are floating-point
cross-checks or explorations.

| Folder | Problem | Paper | Status |
|---|---|---|---|
| `n3/` | square into 3 equal areas | `papers/square3.pdf` | computer-assisted proof |
| `n4/` | square into 4 equal areas | `papers/square4.pdf` | computer-assisted proof (second proof) |
| `n5to10/` | square into 5 to 10 equal areas | none (see `n5to10/README.md`) | numerical |
| `disk4/` | disk into 4 equal areas | `papers/disk4.pdf` | partial: proven, computer-assisted and open parts |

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

| Check | Command | Expected | Time |
|---|---|---|---|
| Lemma 7.1 away from the Y | `python3 cert_far.py 0.02 far_run.log` | `'fail': 0` | 2 s |
| Hessian on the box around the Y | `python3 cert_local.py 0.02 local_run.log` | `'fails': 0` | 15 s |
| Constants of the connectedness section | `cd conn && python3 constants.py` | all `True` | seconds |
| Unequal areas, main case (Theorem 9.1) | `cd conn && python3 cert_alpha.py 1.4 0.092 alpha_run.log` | `'fail': 0` | 50 s |

`dido.py` holds the certified Dido bounds used by all three. Not part of the proof: `sanity_far.py`,
`relax.py`, `hess_num.py`, `conn/explore_alpha.py`, `tricks/`.

## Square into 4 (`n4/`)

The paper's proof needs one computer check, `alpha_cases.py` (Theorem 9.1, every layout except the main
case). Its shorter route (Section 10) handles the main case by calibration, with no computer. The other
three checks prove the main case by the original route and are kept as an independent confirmation.

| Check | Command | Expected | Time |
|---|---|---|---|
| Lemma 7.2, part 1 (original route) | `python3 verify.py 0.02` | `RESULT True`, 393,175 boxes | 3 min |
| Lemma 7.2, part 2 (original route) | `python3 -c "import local4; print(local4.check_adaptive(0.02,160))"` | `(True, ...)`, 35,544 sub-squares | minutes |
| Theorem 9.1, all layouts but the main case (needed) | `python3 alpha_cases.py` | `RESULT True`, 23,549 boxes | 2 min |
| Theorem 9.1, main case (original route) | `python3 verify_alpha.py 0.01` | `RESULT True`, 713,621 boxes | about 30 min |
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

Statuses follow `papers/disk4.pdf`: Theorem 4.1 (the H is optimal if regions are connected) is
computer-assisted and conditional on its sketched Step 3, Theorem 5.2 and Theorem 6.4 are
computer-assisted, and the connectedness itself is open.

| Check | Command | Expected | Time |
|---|---|---|---|
| Constants (L*, s*, areas), Proposition 3.1 | `python3 constants.py` | all `True` | seconds |
| Unique equal-area H near s* (Krawczyk), Step 4 | `python3 krawczyk.py` | `RESULT True` | seconds |
| No other equal-area H (branch and bound), Step 4 | `python3 bb.py 0.01` | `RESULT True`, 3154 boxes, 0 fails | 1 s |
| Topology budget, Step 1 and Theorem 5.2 | `python3 budget.py` | all `True` | seconds |
| Topology budget, case split, Theorem 5.2 | `python3 budget2.py` | `True`, one intended `False` | seconds |
| Stray area below 0.06 (Theorem 6.4) | `cd stray && python3 stray_thm.py 0.06` | `RESULT True` | 100 s |

Logs sit next to the scripts: `constants.log`, `krawczyk.log`, `bb_final.log`, `budget.log`,
`budget2.log`, `stray/stray_thm_006.log`. The Krawczyk box is `s*` plus or minus 0.0101 in each of
three variables. The branch and bound needs the central wall's area term rewritten as a series in
the squared junction distance (smooth at the junctions' collision), see `hgeom.py`.

`stray/stray_thm_005.log` records that the same check fails at 0.05. `numsearch.py` is a
non-rigorous random search. `merge_threshold.py` and `penalty.py` are work toward the open step (see
`HANDOFF.md`), not part of any theorem. In `stray/`, only `rkx.py` and `stray_thm.py` are rigorous; `kfun.py`, `pen_scan.py` and `conc.py`
are floating-point explorations kept for the open step; `conc.py` needs a 1.9 MB grid file `kx_grid.pkl` that is not
included (`pen_scan.py` regenerates it).
