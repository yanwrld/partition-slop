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

The disk note refers to the project folder `square/disk4/`; here it is `code/disk4/`.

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
| Lemma 7.1 away from the Y | `python3 cert_far.py 0.02 far_run.log` | `'fail': 0` | 3 s |
| Hessian on the box around the Y | `python3 cert_local.py 0.02 local_run.log` | `'fails': 0` | 15 s |
| Constants of the connectedness section | `cd conn && python3 constants.py` | all `True` | seconds |
| Unequal areas, main case (Theorem 9.3) | `cd conn && python3 cert_alpha.py 1.4 0.092 alpha_run.log` | `'fail': 0` | 50 s |

`dido.py` holds the certified Dido bounds used by all three. Not part of the proof: `sanity_far.py`,
`relax.py`, `hess_num.py`, `conn/explore_alpha.py`, `tricks/`.

## Square into 4 (`n4/`)

The final paper's proof needs one computer check, `alpha_cases.py` (every layout except the main case
of Theorem 9.2). Its shorter route (Section 10) handles the main case by calibration, with no computer. The
other three checks prove the main case by the original route and are kept as an independent
confirmation.

| Check | Command | Expected | Time |
|---|---|---|---|
| Lemma 7.2, part 1 (original route) | `python3 verify.py 0.02` | `RESULT True`, 393,175 boxes | 3 min |
| Lemma 7.2, part 2 (original route) | `python3 -c "import local4; print(local4.check_adaptive(0.02,160))"` | `(True, ...)`, 35,544 sub-squares | minutes |
| Theorem 9.2, all layouts but the main case (needed) | `python3 alpha_cases.py` | `RESULT True`, 23,933 boxes | 2 min |
| Theorem 9.2, main case (original route) | `python3 verify_alpha.py 0.01` | `RESULT True`, 713,621 boxes | about 30 min |
| Symbolic identities | `python3 symcheck.py` | the four lines with a minus sign print `0` | seconds |

Logs: `final_run.log`, `local4_run.log`, `alpha_cases.log`, `verify_alpha_run.log` (`alpha_run.log` is an
older run kept for the record). More detail in
`n4/README.md`, which uses the first version's numbering (its Lemma 9 is Lemma 7.2, its Theorem 1-alpha
is Theorem 9.2, and its Section 8 is Section 9). Not part of the proof: `sanity.py`, `F.py`, `gmin.py`, `chk.py`, `as_bound.py`.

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

| Check | Command | Expected | Time |
|---|---|---|---|
| Constants (L*, s*, areas) | `python3 constants.py` | all `True` | seconds |
| Unique equal-area H near s* (Krawczyk) | `python3 krawczyk.py` | `RESULT True` | seconds |
| No other equal-area H (branch and bound) | `python3 bb.py 0.01` | `RESULT True`, 0 fails | 1 s |
| Topology budget | `python3 budget.py` | all `True` | seconds |
| Topology budget, case split | `python3 budget2.py` | `True`, one intended `False` | seconds |
| Stray area below 0.06 (Theorem C) | `cd stray && python3 stray_thm.py 0.06` | `RESULT True` | 100 s |

`stray_thm_005.log` records that the same check fails at 0.05. `merge_threshold.py` and `penalty.py`
are work toward the open step (see `HANDOFF.md`), not part of any theorem. In `stray/`, only `rkx.py`
and `stray_thm.py` are rigorous; the rest are floating-point explorations, and `conc.py` and
`pen_scan.py` need a 1.9 MB grid file that is not included.
