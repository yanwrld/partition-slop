# Referee reports

Independent referee passes on the two square papers, each done by a separate Claude session that
shared no code with the authors and reran every computer check from a fresh copy.

- `referee_report.md`: first pass on both papers (v1).
- `referee_report_v2_n3.md`: second pass on the three-region paper (v2).
- `referee_report_v2_n4.md`: second pass on the four-region paper (v2).
- `constants_check.py`, `v2_n4_checks.py`: the referee's own recomputations of the constants.
- `rerun_logs/`: outputs of the referee's reruns of the certificate scripts.

The reports use the project's working folder names, and cite section and theorem numbers of the v1/v2 papers (the papers have since been revised to revision 3, and some numbers have moved). In this repository:

| In the reports | Here |
|---|---|
| `square/n3/paper/...square3.tex` | `papers/square3.tex` |
| `square/proof/paper/...square_four.tex` | `papers/square4.tex` |
| `square/n3/` | `code/n3/` |
| `square/proof/` | `code/n4/` |
| `square/verify/` | `reviews/` |

The v1 and v2 papers the reports refer to are superseded by the revision 3 papers in `papers/`. The reports are kept unchanged as a historical record.
