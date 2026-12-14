# square3: priority and bibliography check (2026-12-13)

## Verdict
No proof that the least-perimeter partition of the unit square into three equal areas is the Y
(L = 2/3 + pi/6 + sqrt(3)/4 = 1.6232781...) was found. The value is in print only as a claim or candidate
(OEIS). Tomonaga's 1974 report could not be obtained, so its content is unknown; this is the main gap in the
priority claim. The paper now says "we believe new in print, cannot exclude an unindexed source".

## 1. OEIS (fetched via oeis.org/search?q=id:...&fmt=text)
- A307234: "Decimal expansion of 2/3 + Pi/6 + sqrt(3)/4". Submitted by Zhao Hui Du, 30 Mar 2019; edited by
  N. J. A. Sloane, 16 Aug 2019; last edit Nov 2026 (PARI line by A. Eldar). Keywords nonn,cons.
- Comment: the value "is claimed to be" the minimal cut length. A second comment lists necessary conditions
  (straight or circular cuts, 120-degree junctions, curvatures summing to zero at a junction, perpendicular
  meeting with the sides). Bernard Schott (May 2019) notes the 120-degree rule follows from Plateau's laws and
  points to Eduard Baumann's page of putatively minimal dissections and to Diophante problem D447 (2009, French).
- Links include Morgan, Pacific J. Math. 165 (1994) (existence/regularity paper), a Chinese forum thread
  (emath.ac.cn), a French forum thread, Plateau-law pages. No proof claimed. No mention of Tomonaga or
  Cox-Flikkema (grep of the page: 0 hits).
- A307235 (square, 4 pieces): value sqrt(2)+sqrt((3-3sqrt3+pi)/3); "claimed ... after making certain
  assumptions about the cuts". Same submitter and date; links Baumann, Licheri, the Chinese forum thread.
- Not checked: Baumann's page and the two forum threads (hosts not allowed).

## 2. Tomonaga 1974
- zbMATH: Zbl 0277.50002, Y. Tomonaga, "Geometry of length and area. I", Utsunomiya Univ., Dept. of Math.,
  64 pp., 1974 (document id 3436228). MSC 51M20, 53C65, 52C17, 51-02 (research exposition). No review text.
- It is cited (zbMATH reference lists) by J. Bokowski, "Ungleichungen fuer den Inhalt von Trennflaechen",
  Arch. Math. 34 (1980) 84-89 (Zbl 0445.52011), and by Canete-Miori-Segura Gomis, J. Math. Anal. Appl. 418
  (2014) 1030-1046 (Zbl 1311.52002); the latter concerns trisections of planar convex bodies. This suggests the
  report concerns separating hypersurfaces in convex bodies, but I could not confirm what it says on the square.
- archive.org advancedsearch (three queries): 0 hits. OpenAlex: a 1974 record exists with no DOI or text.
  Not obtained; contents unknown. Whether Cox-Flikkema attribute the configuration to Tomonaga could not be
  re-verified (see 4); the old paper text claimed it, and the new text no longer repeats it.

## 3. Searches for a proof
Queries (OpenAlex, zbMATH API, arXiv API, Semantic Scholar; the last rate-limited after a few calls):
least-perimeter partition of a square into equal areas; minimal partitions of the square (three regions);
isoperimetric partition of a square; planar clusters in a square; minimizing partitions of a convex polygon;
perimeter-minimizing clusters confined in a square; Steiner problem equal area square; numerical shape
optimization partition perimeter; Tomonaga queries; forward citations of Cox-Flikkema (OpenAlex, S2).
Relevant candidates and what they contain:
- Cox-Flikkema, EJC 17 (2010) R45 (Zbl 1225.05074); full text read later the same day (see section 6). zbMATH summary says candidate least-perimeter partitions of
  polygons (triangle, square, pentagon, hexagon), N <= 42, are calculated; "Partitions of a square and a
  pentagon show greater disorder". Numerical/candidates; no theorem.
- Morgan, Pacific J. Math. 165 (1994): existence and regularity for planar clusters and in surfaces
  (abstract). No square result.
- Canete-Ritore 2004: disk, three regions, proof. Wichiramala 2004: plane, triple bubble, proof.
- Bogosel-Oudet, "Partitions of minimal length on manifolds" (Exp. Math. 2016) and "Longest minimal length
  partitions" (IFB 2022); Bogosel arXiv:1609.01467; Paolini-Tamagnini (COCV 2018, four equal areas in the
  plane); Headley-Cox 2019 (disc, two areas); Franceschi-Pratelli-Stefani (Steiner property); Novaga-Paolini-
  Tortorelli arXiv:2507.14112. All numerical, other domains, or other problems; none proves the square case.
  (I read titles/abstracts only, not full texts.)
- Zixuan He, Zenodo 10.5281/zenodo.24669910 (2026): "fair" partitions with equal area AND equal full
  perimeter; different problem.
- Morgan, Geometric Measure Theory: A Beginner's Guide, 4th ed. (Zbl 1179.49050): zbMATH review mentions
  double bubble, honeycomb, Kelvin; nothing on a square.
- zbMATH full-text style searches for "square" + "partition" + "perimeter" returned only Cox-Flikkema.
Limits: zbMATH hides some records ("contents unavailable due to conflicting licenses"); search engines index
titles and abstracts only; no Google Scholar or MathSciNet.

## 4. Bibliography verification (Crossref, OpenAlex, zbMATH)
- CLM: Cicalese, Leonardi, Maggi, Indiana Univ. Math. J. 65 (2016), no. 6, 1979-2050, doi 10.1512/iumj.2016.65.5932;
  arXiv:1409.6652 (last update 6 Jun 2015). Title in Crossref has a period after "clusters"; paper uses no period.
  Theorem numbers (Def 5.1, Thm 5.2) refer to arXiv v3 only; journal numbering not seen.
- Canete-Ritore: IUMJ 53 (2004), no. 3, 883-904, doi 10.1512/iumj.2004.53.2489; arXiv:math/0307207.
- Wichiramala: J. reine angew. Math. 567 (2004), 1-49, doi 10.1515/crll.2004.011.
- Cox-Flikkema: Electron. J. Combin. 17 (2010), no. 1, R45, doi 10.37236/317 (Zbl 1225.05074).
- Morgan: Pacific J. Math. 165 (1994), no. 2, 347-361, doi 10.2140/pjm.1994.165.347.
- Maggi: Cambridge Stud. Adv. Math. 135, CUP 2012, doi 10.1017/CBO9781139108133 (zbMATH 1255.49074).
- Hurwitz: Ann. Sci. ENS (3) 19 (1902), 357-408, doi 10.24033/asens.514 (Crossref).
- Banchoff-Pohl: J. Differential Geom. 6 (1971), no. 2, 175-192, doi 10.4310/jdg/1214430403.
- Federer and Folland are not cited in square3.tex; not checked.
- Not verified: the repo, aishvar note and the companion papers (self-references).
- Cox-Flikkema's full text was read in a second pass (section 6).
- Bleicher (Colloq. Math. Soc. Janos Bolyai 48 (1987) 63-84) and Baumann's web page are known only as cited in
  Cox-Flikkema; not seen.

## 5. Edits to papers/square3.tex (uncommitted)
Rewrote the Prior work paragraph (OEIS content, Morgan's role, Cox-Flikkema, Tomonaga status, precise novelty
statement); added DOIs; added bibitems for Hurwitz and Banchoff-Pohl and cited them; replaced the "journal data
not confirmed" hedge with "journal numbering of Thm 5.2 not seen"; Tomonaga bibitem now has the zbMATH data.
Builds with latexmk, 11 pages, no undefined references. A "multiply defined label FourRegion" warning predates
this change (also present before the edit).

## 6. Cox-Flikkema full text (read via combinatorics.org after access was granted)
- Introduction: for confining geometries other than the disk (where Canete-Ritore proved N = 3), "there are only
  conjectures [22, 23, 24] for the square and equilateral triangle, again for N up to 6". Refs: [22] Tomonaga,
  Geometry of Length and Area, Utsunomiya Univ., 1974; [23] M. N. Bleicher, Isoperimetric divisions into several
  cells with natural boundary, in Intuitive Geometry, Colloq. Math. Soc. Janos Bolyai 48 (1987) 63-84;
  [24] E. Baumann, 2007, web page EqAreaOverview.
- Section 3.2 (square): "We confirm Tomonaga's and Bleicher's conjectures for N <= 5" (numerically).
  Nothing says what Tomonaga's report contains beyond being a source of conjectured configurations; no
  statement that Tomonaga or anyone proved a square case.
- Table 1, N = 3 square: total perimeter 9.740 for unit-area bubbles. Check: sqrt(3)*(4 + 1.6232781...) =
  9.7398, so their candidate equals our L.
- Introduction also says connectedness of the regions is the major stumbling block to proving optimality in
  general. No proof claimed for any square case.
- Other prior work cited for the square: only [22]-[24] above (conjectures).
Consequence: the Y for three regions in the square is a conjecture of Tomonaga/Bleicher/Baumann type, confirmed
numerically by Cox-Flikkema; no proof found in any source. Tomonaga's report itself is still unseen.
