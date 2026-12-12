# Least total wall length for splitting the unit square into n equal areas, n = 5..10

Interior wall length only (square's own boundary not counted), cell area 1/n.
Cox & Flikkema (Electron. J. Combin. 17 (2010) R45, Table 1) give E for unit-area cells including the boundary;
convert with E = sqrt(n) * (L + 4).

| n | best L (30 digits) | E = sqrt(n)(L+4) | Cox & Flikkema 2010 | runner-up L | gap | symmetry of best |
|---|---|---|---|---|---|---|
| 5 | 2.50211293042718623270558519401 | 14.539167 | 14.539 | 2.5204386210 | 0.73% | full square (D4) |
| 6 | 2.93994625160691429799671058259 | 16.999327 | 16.999 | 2.9465216030 | 0.22% | one mirror |
| 7 | 3.28072646427293599997890916575 | 19.262992 | 19.263 | 3.3172686065 | 1.11% | two mirrors (D2) |
| 8 | 3.59784289205434551979082457076 | 21.489945 | 21.490 | 3.6102609318 | 0.35% | two mirrors (D2) |
| 9 | 3.90096011802977714421085591832 | 23.702880 | 23.703 | 3.9124789318 | 0.30% | one mirror |
| 10 | 4.22970522447766665696593084042 | 26.024613 | 26.025 | 4.2476393797 | 0.42% | two mirrors (D2) |

All agree with the published 5-digit values; none improves on or contradicts them.

Closed form, n = 5 (new as far as this search goes): with theta = pi/12,
K = 1 + (theta - sin(theta)cos(theta))/sin(theta)^2 (the same K as the n = 4 answer),
c = 1/sqrt(5K),  L5 = 2 + c (4 theta/sin(theta) - 2 sqrt 2).
Central 4-sided cell, arcs bulging outward, four straight walls to side midpoints.

## Method (three independent layers)
1. pd.py: random seeds -> equal-area power diagram (damped Newton on weights) -> topology. Seeds: uniform, or after
   1-12 / 1-4 Lloyd steps. search.py runs this. Starts: n5 1200, n6 1200, n7 1200, n8 800, n9 800, n10 1280.
2. net.py: exact curved model. Walls are circular arcs (chord + half-angle), cell areas include circular segments.
   SLSQP with analytic gradients minimizes length under equal-area constraints. Checks: arcs inside the square,
   cells valid polygons (shapely).
3. pf.py / pf_search.py: independent multiphase Modica-Mortola phase field (80x80 grid, 40 starts per n), labels ->
   centroids -> step 2. Finds the same winner for every n (its own energy is only ~5% accurate, used for topology only).
4. kkt.py: solves the exact equilibrium equations (areas, Young-Laplace curvature = pressure jump on every wall,
   force balance at junctions, zero tangential force where walls meet sides) by Newton, then mpmath at 40 digits.
   Residuals < 1e-36. All junction angles 120 deg to 1e-13 deg; all walls meet sides at 90 deg.
5. final.py collects everything -> results.json, nN.png (best + 3 runners-up), nN_best.png, overview_n5to10.png.

runs/ holds raw results (pickles) and logs. Not rigorous: the search can miss a layout, though both methods agree.
