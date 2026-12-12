# Computer-assisted part of the square-split proof

Python 3 with python-flint (0.9.0), sympy, scipy, numpy, mpmath.

- verify.py: Part 1, rigorous branch and bound of Phi >= P0 on [0,1]^4 outside N=[u-0.02,u+0.02]^4.
  Run: python3 -c "import verify; verify.run(0.02)"   (log: final_run.log, RESULT True, 393,175 boxes)
- local3.py, local4.py: Part 2, Hessian of beta_loc positive definite on [u-0.02,u+0.02]^2.
  Run: python3 -c "import local4; print(local4.check_adaptive(0.02,160))"   (log: local4_run.log, True, 35,544 sub-squares)
- symcheck.py: symbolic checks of the closed-form identities.
- sanity.py, F.py, gmin.py, chk.py: numerical cross-checks, not part of the proof.

Unequal-area checks (Section 8, Theorem 1-alpha):
- alpha_cases.py: every layout except the main case, branch and bound over delta in [-0.1384,0.1384]^3 (delta4 = -sum).
  Run: python3 alpha_cases.py   (log: alpha_cases.log, RESULT True, 23,933 boxes, margin 3.3e-7)
- verify_alpha.py: main case with area penalty 0.79*|delta|, outside [u-0.01,u+0.01]^4; also checks kappa <= 0.79
  and admissibility on [u-0.01,u+0.01]^2.  Run: python3 verify_alpha.py 0.01   (log: verify_alpha_run.log, RESULT True,
  713,621 boxes, margin 1.357e-9, about 30 minutes)
- as_bound.py: interval check of h(s) >= c*s. It cannot close at s = 1/8, where equality holds; the doc proves
  this inequality by hand (concavity / convexity), so this script is a cross-check only.

## Changes after the second referee report (2026-12-12)
- verify.iv, local3.py and local4.py now build every box from its exact floating-point endpoints
  (arb(lo).union(arb(hi))), so neighbouring boxes overlap. All four checks were rerun with this change:
  verify.py (393,175 boxes, margin 1.39e-8), local4.py (35,544 sub-squares, det >= 0.0035),
  alpha_cases.py (23,933 boxes, margin 3.3e-7), verify_alpha.py (see verify_alpha_run.log).
- local2.py (used only by the cross-check in local3.py's __main__) is now included.
- symcheck.py checks: psi' in Lemma C, h', the x- and r-derivatives of m_r, and psi(theta*) = m_r(c/2).
  It does not check the area equation; that and B_R(u,u) = pi R/6 are checked in Lean (../../lean).
- alpha_cases.py covers |delta_i| <= 0.1384 (float), sum delta_i = 0 and sum |delta_i| <= 0.2768; Theorem 1alpha
  is stated for |delta_i| <= 0.13835 and sum |delta_i| <= 0.2767, inside that range.

Rerun times (exact-endpoint version of iv(), Dec 12 2026, UTC): final_run.log, local4_run.log and
alpha_cases.log written 06:00; alpha_run.log written 06:30 (verify_alpha.py 0.01: 713,621 boxes,
margin 1.357e-9, RESULT True, 2059 s). verify_alpha.py takes iv() from verify.py.

Current log for verify_alpha.py: verify_alpha_run.log, an independent referee rerun finished 06:55 UTC on
Dec 12 2026 with the exact-endpoint code now in this folder (verify.py dated 05:55 UTC): 713,621 boxes, margin
1.3572820586e-9, RESULT True, 1759 s. The older alpha_run.log has the same counts and margin, but its run
started at about the time verify.py was changed, so it is kept only for the record.
