# Disk, four equal areas: second implementation (revision 4; numbering unchanged in the condensed revision 5)

Written from the formulas in `papers/disk4.tex` (revision 4, condensed in revision 5); it imports nothing from `code/disk4/`.
Interval arithmetic is mpmath's `iv` type (tested with mpmath 1.3.0).

| Command | Log | What it checks |
|---|---|---|
| `python3 constants.py` | `logs/constants.log` | enclosures of s* and L* (Proposition 3.1) |
| `python3 explicit.py` | `logs/explicit.log` | the 19 explicit inequalities (S1)-(S6), (M), (W), (L1)-(L8), (H1)-(H3); 20 checks, since (W) has two halves |
| `python3 hfam.py` | `logs/hfam.log` | local lemma near H_{s*} and the inner branch and bound (702 boxes) |

Modules: `ia.py` (interval layer, h and g0 with series near 0), `ad.py` (forward-mode derivatives),
`hgeo.py` (geometry of e^{iα} M_b(H_s)), `cap.py` (the profile Φ_λ and I).
