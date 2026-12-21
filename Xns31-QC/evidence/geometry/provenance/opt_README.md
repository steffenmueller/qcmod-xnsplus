# X_ns^+(31): minimising (deg_y Q, deg_x Q) over unipatches and two-chart covers, p <= 19   (24 Nov 2026)

> Working notes of the chart search, kept as a record. Paths such as `N31/`, `unipatch/`, `balanced/`, `review/`, `opt/`, `x/`, `patches/`, `engine/` and `gonality/` refer to the working tree of that search, which is not part of this repository; of the files cited, only those in this folder are included. See "Provenance of the chart" in the [Xns31-QC README](../../../README.md).

Complexity bound quoted in the paper (Balakrishnan-Tuitman, Explicit Coleman integration for curves, Proposition 5.2): Tuitman's algorithm runs in O~(p d_x^4 d_y^2 (n^2 + d_x d_y n)), d_x = deg_y(Q) = degree of the map x, d_y = deg_x(Q), Q monic in y.
So deg_y(Q) counts with exponent 4 to 5 and deg_x(Q) with exponent 2 to 3.  "Bound" below = this expression at n = 40, relative to the new unipatch.

## Result
| chart(s) | p | (deg_y Q, deg_x Q) | deg r_Q | size of Q | bound |
|---|---|---|---|---|---|
| unipatch of `../unipatch/` | 13 | (16, 64) | 315 | 64 kbit, 186-bit coefficients | 5.9 |
| **new unipatch `../unipatch35/`** | 13 | **(16, 35)** | 325 | 36 kbit, 164-bit | 1 |
| unipatch, y in L(7 P3 + P13) | 13 | (16, 34) | 415 | 226 kbit, 880-bit | 0.92 |
| unipatch, y in L(11 P3) | 13 | (16, 33) | 505 | 693 kbit, 2,400-bit | 0.84 |
(16, 30), (16, 31), (16, 32): no unipatch with infinity at x16 = 2 (all 14 classes of y mod 13 fail in each; the sampled y's are a 13-saturated basis: `indep13.m`; degree 32: `scan_2_2.log`).
Infinity at other fibres x16 = 2 or 3 mod 13 was not examined (degree 32 fails there too, since |2 D_inf| is the same linear system).

## deg_y(Q) = 16 cannot be lowered with the known maps
Known maps of degree <= 16 over Q: the gonal map (degree 14, unique), one map of degree 15, six of degree 16 (`x/`).
A map can be the x of a Tuitman pair at p only if its branch locus reduces injectively with the same fibre types (`x/br_*.log`, maximal orders mod p):
| map | admissible p <= 19 | F_p-points lying in ramified fibres (bad in every chart with this x) |
|---|---|---|
| 14 | 17 | 8 of 42 (and every fibre has F_17-points, so some are at infinity) |
| 15 | 13, 17, 19 | 3 of 21, 11 of 42, 17 of 42 (it has a rational point of ramification index 3) |
| 16_1 | 7, 13 | 6 of 18, **0 of 21** |
| 16_2 | 11 | 8 of 38 |
| 16_3 | 13, 17 | 6 of 21, 4 of 42 |
| 16_5 | 7, 19 | 2 of 18, 19 of 42 |
| 16_4, 16_6 | none | |
(Confirmed by the maximal-order runs for every map and prime except map 14 at 3 and 16_4 at 5, where the reduced map has smaller degree; full table `x/covers.log`.)
* Unipatch: only (16_1, p = 13).
* Two charts with deg_y <= 15 would have to be (14, 15) at p = 17: four F_17-points are bad for both.  No cover.
* Other pairs (`x/pairs.log`): p = 17: (14, 16_3) and (15, 16_3) fail (2 and 1 common bad points); p = 19: (15, 16_5) fails (10).
  Possible at the level of x: (16_1, 16_5) at p = 7 and pairs at p = 13; none has smaller degrees than the unipatch, and two charts of
  degree 16 at p = 7 have bound 2 * 7/13 = 1.08 times one chart at 13.

## Charts in the style of N = 29 (x from a net of degree 22 to 25, y = gonal or degree-15 map; Q monic with deg_x Q = 14 or 15)
These have larger deg_y but a smaller bound: (23, 14): 0.41, (22, 15): 0.40, (24, 14): 0.51, (25, 14): 0.62 (times p/13).
Screened (`plane/`): all nets |F(t0) + E| over Q with E a sum of CM points without F_p-points, of degree 23 to 25, at p = 7, 13, 19;
every admissible fibre at infinity; every shear x = Y + a X, a in F_p: 32 plane models (coefficients 27 to 88 bits), 434 charts.
No unipatch.  Best: 18 of 21 good disks at 13 ((24, 14), E = CM-1072 + CM-64 + CM-35), 24 of 42 at 19.  Most nets are not equisingular at p
(no shear gives a Tuitman pair).  Two such charts have bound about 1, the same as the (16, 35) unipatch.

## What is not exhaustive
* Degree 14: complete (the gonal pencil is unique; `gonality/cert/N31`).
* Degree 15: only the one CM-supported pencil is known.  The 2-adic method that settled degree 14 cannot settle this: for degree 15 the
  Brill-Noether number is 0, so every base-point-free F_2-class with h^0(2D) = 3 lifts to Q_2, and rationality over Q is a separate question.
* Degree 16: the pencils form a 2-dimensional family; the six known ones are those with a fibre supported on the CM pool.
* Nets: CM-supported, degree <= 25 only.  Nets of degree 26, 27 (bound 0.75, 0.9) were not screened.
* For the new unipatch: W0 and an engine checkpoint were not produced; no engine stage was run.
