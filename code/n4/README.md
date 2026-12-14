# Computer-assisted part of the four-region square proof

Numbering is that of the condensed `papers/square4.pdf` (revision 4, condensed). Items that exist only in the longer version (git commit `6ca82d6~1`) are marked as such. Python 3 with python-flint (0.9.0), sympy, scipy, numpy, mpmath.
Commands, expected outputs and timings are tabulated in `../README.md`; this file says what each script
certifies.

- `verify.py`: Lemma 6.4, part 1 (the Dido-route check of the main case, an independent alternative to the calibration Lemma 6.2; not needed). Rigorous branch and bound of Phi >= L* on [0,1]^4 outside
  N = [u-0.02, u+0.02]^4.
  Run: `python3 -c "import verify; verify.run(0.02)"`. Log: `final_run.log` (RESULT True, 393,175 boxes,
  smallest margin 1.39e-8).
- `local3.py`, `local4.py` (and `local2.py`, used only by a cross-check in `local3.py`): Lemma 6.4, part 2 (alternative, not needed).
  The Hessian of beta_loc is positive definite on [u-0.02, u+0.02]^2.
  Run: `python3 -c "import local4; print(local4.check_adaptive(0.02,160))"`. Log: `local4_run.log`
  (True, 35,544 sub-squares, det >= 0.0035).
- `alpha_cases.py`: Theorem 8.1, cases (1)-(5) (every layout except the main case). Branch and bound over
  delta in [-0.1384, 0.1384]^3 with delta_4 = -sum, sum |delta_i| <= 0.2768. This is the one
  check the proof needs: the main case is handled by calibration (Lemma 6.2, Corollary 6.3; Section 10 of the long version, git commit `6ca82d6~1`).
  Run: `python3 alpha_cases.py`. Log: `alpha_cases.log` (RESULT True, 23,549 boxes, margin 9.3e-6).
- `verify_alpha.py`: Theorem 8.1, case (6), the main case, by the original route: area penalty
  0.79*|delta| outside [u-0.01, u+0.01]^4; it also checks kappa <= 0.79 and admissibility on
  [u-0.01, u+0.01]^2. Corollary 6.3 (calibration) makes this unnecessary; it is kept as an independent alternative.
  Run: `python3 verify_alpha.py 0.01`. Log: `verify_alpha_run.log` (RESULT True, 713,621 boxes,
  margin 1.357e-9, 1759 s; an independent referee rerun with the exact-endpoint code). `alpha_run.log` is an
  earlier run with the same counts and margin (2059 s), started about when `verify.py` was last changed, so
  it is kept only for the record.
- `symcheck.py`: symbolic checks of the closed-form identities: psi' in Lemma 3.3, h', the x- and
  r-derivatives of m_r, and psi(theta*) = m_r(c/2). It does not check the area equation; that and
  B_R(u,u) = pi R/6 are checked in Lean (`../../lean`).
- `sanity.py`, `F.py`, `chk.py`: numerical cross-checks, not part of the proof.
- `as_bound.py`: interval check of g(s) >= c_1*s from Stage A of Section 8. It cannot close at s = 1/8,
  where equality holds; the paper proves this inequality by hand (concavity and convexity), so this
  script is a cross-check only.

## Exact endpoints

`verify.iv`, `local3.py` and `local4.py` build every box from its exact floating-point endpoints
(`arb(lo).union(arb(hi))`), so neighbouring boxes overlap, and all four checks above were rerun with
this change (2026-12-12). `verify_alpha.py` takes `iv()` from `verify.py`.

## Ranges

`alpha_cases.py` covers |delta_i| <= 0.1384 (float), sum delta_i = 0 and sum |delta_i| <= 0.2768.
Theorem 8.1 is stated for |delta_i| <= 0.13835 and sum |delta_i| <= 0.2767, inside that range.
