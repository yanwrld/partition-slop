# disk4: literature and priority check (2026-12-13)

## Conclusion
No proof of the four-region disk case (equal or general areas) was found in any work citing Cañete-Ritoré (CR), in
zbMATH or arXiv searches. Everything found treats the equal-area H partition as a numerical conjecture.
The only partial precedent is Cañete's 2007 thesis, Lemma 7.6.1 (connected regions, areas near pi/4, symmetric
competitor assumed). Priority claim for the unconditional equal-area theorem stands, hedged: absence from indexes
is not proof of absence.

## Citing works (OpenAlex W2073169579, 15 hits; Semantic Scholar 12)
Checked each by title/abstract; none proves the disk n=4 case.
- Cox 2006, Philos. Mag. Lett. 86, doi 10.1080/09500830600929083: numerics, N equal cells in a circle.
- Cox-Flikkema 2010, EJC 17 R45, doi 10.37236/317: numerical candidates, equal areas, N up to large values.
- Headley-Cox 2019, EPJE 42:92, doi 10.1140/epje/i2019-11857-0, arXiv 1901.00319 (full text read): conjectured
  candidates, two areas, assuming connectedness; for N=4 a straight central edge with the two small regions at its
  ends; cites CR only for N=3 being proven.
- Bogosel-Oudet 2022, IFB 24, doi 10.4171/ifb/468, arXiv 2102.02891 (text grepped): numerical, disk maximizes minimal
  perimeter; no n=4 theorem.
- Nurnberg 2009 (Appl. Numer. Math.), Mancini-Oguey 2007 (foams), Wichiramala 2012, Sroysang-Wichiramala 2010,
  Canete-Schnell-Segura and Canete-Miori-Segura (relative diameter), Davis-Sethuraman (modularity), Gazoulis
  (Allen-Cahn, two preprint versions), Miori thesis, Welsh-language item, Tabera abstract book: unrelated or numerical.
- Cañete thesis (OpenAlex W2163208538, repository record dated 2011; thesis year 2007 as in earlier review).
- Not in the cited-by list but relevant: Paolini-Tamagnini (arXiv 1612.00178; four equal areas in the plane,
  proves connectedness and topology), Novaga-Paolini-Tortorelli "Locally isoperimetric partitions" (doi
  10.1090/tran/9339), Milman survey arXiv 2510.07078 (no disk discussion found by text search), Milman-Neeman
  arXiv 2512.15403 (connectedness on homogeneous manifolds, not the disk with free boundary).
- arXiv 2609.21964 (Sept 2026): Y-partition optimal for the Dirichlet spectral three-partition of the disc. Spectral,
  three regions; unrelated to perimeter n=4.

## Other searches
OpenAlex title searches ("least perimeter partition disk four regions", "four equal areas disc"), arXiv API
queries (disk/disc, Ritore, Y-partition), zbMATH (CR, Paolini-Tamagnini, Cox-Flikkema entries found; no four-region
disk entry). "Steiner clusters in the disk": no relevant hit. OEIS: searched q=3.9457 and the digits 3.94570296; the constant is A307238 (Zhao Hui Du, 2019), described as a claimed
minimal cut length for four equal pieces of a unit circle under stationarity assumptions (segments/arcs, 120 degree
junctions, curvature sum zero, orthogonal contact); no proof, no minimality argument; see https://oeis.org/A307238. Earlier sweep: reviews/disk4_rev4_literature_2026-12-12.md.

## Bibliographic verification (Crossref; zbMATH ids in brackets)
- CR: Canete, Ritore, IUMJ 53 (2004) no. 3, 883-904, doi 10.1512/iumj.2004.53.2489 [zbMATH 2124611]. OK.
- Cox-Flikkema: EJC 17 (2010) no. 1, R45, doi 10.37236/317 [5721439]. OK.
- Paolini-Tamagnini: ESAIM COCV 24 (2018) no. 3, 1303-1331, doi 10.1051/cocv/2017066 [6996647]. OK.
- Morgan: Pacific J. Math. 165 (1994) no. 2, 347-361, doi 10.2140/pjm.1994.165.347. OK.
- Osserman: Bull. AMS 84 (1978) no. 6, 1182-1238, doi 10.1090/S0002-9904-1978-14553-4. OK.
- Maggi book 2012, CUP, doi 10.1017/CBO9781139108133; Finn 1986, Springer, doi 10.1007/978-1-4613-8584-4. OK.
- OEIS A307238: entry matches L* = 3.9457029672671857138...; consistent with the paper's constant.
- Thesis: handle http://hdl.handle.net/10481/1644 (Granada repository); year 2007 not confirmed by a primary page.

## Edits to papers/disk4.tex
DOIs/issue numbers added to bibitems; new bibitems HeadleyCox, Cox06, BogOudet; Prior work paragraph now cites them and
states the search scope and its limits. Build: latexmk, 10 pages, no undefined references.

## Limits
Thesis re-check attempted after the host was allowed: digibug.ugr.es now answers but serves an anti-bot challenge page
(not the PDF); I did not try to defeat it, and web.archive.org is not allowed. Thesis claims (Lemma 7.6.1: connected
regions, areas near pi/4, symmetric triangle-type competitor assumed, no identification of the H) therefore still rest
on the 12 December reading, and the year 2007 is unconfirmed. Someone with browser access should open
http://hdl.handle.net/10481/1644 and confirm. Semantic Scholar/OpenAlex coverage is incomplete (e.g. conference
proceedings such as Cañete-Ritoré RSME 2004 not found). Citing-work screening used titles/abstracts except where noted.

## 7. Cañete's thesis, Section 7.6 (read from page images supplied by the user, 13 Dec 2026)

Pages 159-160 (PDF pages 174-175 of 229) were read from screenshots the user took of the
digibug.ugr.es copy; the images are not stored in this repository. In our own words:
- Lemma 7.6.1 compares two configurations at equal areas pi/4: the H type (configuration (1) of the
  thesis's Figure 7.9) and the type with an inner three-sided region surrounded by three four-sided
  regions, and says the H type has less perimeter. As a consequence it states that, for four
  *connected* regions with areas near pi/4, the minimizer is of the H type.
- Proof outline: connectedness is assumed, and the reduction to these two types is called easy and not
  proved. The competing type is taken to be 3-fold rotationally symmetric (described as natural, not
  proved). Then the inner region has the highest pressure and is convex (Gauss-Bonnet), its perimeter is
  at least pi, and if each of the three walls to the circle had length below 0.3 an inscribed-triangle
  area estimate would give the inner region area above 1.03 > pi/4; so the perimeter exceeds
  pi + 0.9 > 4, which rules it out by the thesis's Lemma 7.2.1. Near-equal areas follow by continuity of
  the isoperimetric profile.
- Not done there: connectedness, the case check, the asymmetric competitor, and identifying which member
  of the H family is optimal.
This agrees with the description in the paper's Prior work paragraph, which now cites the pages.
