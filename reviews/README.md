# Referee reports

Independent referee passes on the two square papers, each done by a separate Claude session that
shared no code with the authors and reran every computer check from a fresh copy.

- `referee_report.md`: first pass on both papers (v1).
- `referee_report_v2_n3.md`: second pass on the three-region paper (v2).
- `referee_report_v2_n4.md`: second pass on the four-region paper (v2).
- `constants_check.py`, `v2_n4_checks.py`: the referee's own recomputations of the constants.
- `disk4_referee1_2026-12-12.md`: first pass on the new parts of the disk paper (Step 3 and the penalized proof, Section 7), by a separate Claude agent that read the code and reran `step3.py` but not the long checks. No fatal issues; all fixes listed there were applied (directed rounding margin in the $\tilde\Phi$ table, stale docstrings and defaults, the trace argument in Lemma K, the explicit (C4) assumption in Theorem D, notation). A full independent rerun pass is still to do.
- `rerun_logs/`: outputs of the referee's reruns of the certificate scripts.

The reports use the project's working folder names, and cite section and theorem numbers of the v1/v2 papers (the papers have since been revised to revision 3, and some numbers have moved). In this repository:

| In the reports | Here |
|---|---|
| `square/n3/paper/...square3.tex` | `papers/square3.tex` |
| `square/proof/paper/...square_four.tex` | `papers/square4.tex` |
| `square/n3/` | `code/n3/` |
| `square/proof/` | `code/n4/` |
| `square/verify/` | `reviews/` |

The v1 and v2 papers the reports refer to are superseded by the current condensed papers in `papers/` (square3 revision 5, square4 revision 4, disk4 revision 5); the longer versions that the later reports refer to are in git history, commit `6ca82d6~1`. The reports are kept unchanged as a historical record.
- `disk4_rev4_geometry_2026-12-12.md`: adversarial check of every geometric and topological step of disk revision 4, by a separate Claude session. Nothing broken; five local fixes (scope, the cycle and symmetrization lemmas, one deduction, one lemma statement) and some cosmetic items, all applied in revision 4.
- `disk4_rev4_literature_2026-12-12.md`: literature sweep for disk revision 4 (2004 to December 2026). No earlier proof found; Cañete's 2007 thesis has the connected case under extra assumptions, and the new lemmas are disk analogues of textbook half-space capillarity results (Maggi ch. 19, Finn ch. 6).
