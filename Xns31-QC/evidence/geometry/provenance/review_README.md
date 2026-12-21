# Review of the p = 13 unipatch for X_ns^+(31)  (23 Nov 2026, second pass)

> Working notes of the chart search, kept as a record. Paths such as `N31/`, `unipatch/`, `balanced/`, `review/`, `opt/`, `x/`, `patches/`, `engine/` and `gonality/` refer to the working tree of that search, which is not part of this repository; of the files cited, only those in this folder are included. See "Provenance of the chart" in the [Xns31-QC README](../../../README.md).

Scope: the unipatch of `N31/unipatch/` and its integral bases (`N31/balanced/`).  No engine stage was run:
an earlier static-stage run was stopped (it had done `auxpolys` 60 s, `static_connection` 443 s,
`static_gauge_connections` 204 s; nothing was saved).  Run everything below from `N31/`.

## Verdict
The unipatch is correct, and the equation is unchanged.  It is now proved rather than reconstructed, the 8 rational
points are located in it, and the choice of y is shown to be the smallest admissible one in its family.

| | |
|---|---|
| x | 1/(x16 - 2), x16 = the degree-16 pencil `unipatch/pencil16_1.magma`; polar divisor D_inf = P3 + P13 |
| y | in L(2 D_inf + E), E = quadratic CM point of discriminant -20; explicit forms in `unipatch/Xns31_p13_unipatch_map.m` |
| f | deg_y 16, deg_x 34, leading coefficient 8(5x^2+5x+1), 323 terms, at most 89 bits |
| monic Q | Y = (5x^2+5x+1) y: degrees (16, 64) |
| r_Q | B_86 * N_227 * (5x^2+5x+1), degree 315, squarefree mod 13, no root in F_13 |
| good disks at 13 | 21 of 21 |

## What was checked, and how
1. **The equation holds on X_ns^+(31): exact proof.**  `review/exact_f.py` (4 s, `exact_f.log`).  Exact arithmetic in
   Z[zeta_31]^+[[q]], no primes: B^34 (Yden G^2)^16 f(A/B, Yquad/(Yden G^2)) is a section of K^66 (degree 3564) and vanishes
   to order >= 238 at each of the 15 conjugate cusps (3570 > 3564).  Negative control (one coefficient changed) is detected.
   Before this, f rested on rational reconstruction that stabilised across primes.
2. **Independent re-derivation from f alone** (`review/ff_check.m`, 10 s): r_Q from the definition (radical of the
   discriminant of the monic Q) has degree 315, is squarefree mod 13 with no F_13-root; f mod 13 is irreducible of genus 28
   with 21 places of degree 1 and 260 of degree 2 (= Hecke); x = infinity is three places of degrees 3, 5, 8, unramified;
   all 21 rational places lie over r != 0.
3. **Integral bases: one algebraic certificate** (`review/cert_bases.m`, 2 min, `cert_bases.log`), using no q-expansions:
   degree bounds at infinity; commutative, associative, unital; contains Y with charpoly = monic Q; trace discriminant
   = c * B_86 squarefree (maximal order); deg = 2 * sum(poles) (maximal and unramified at infinity, genus 28 by
   Riemann-Hurwitz); the same mod 13.  Birationality with X follows: a map of degree d from genus 28 onto genus 28 has d = 1.
4. **Cross-check of two independent computations**: the number of classes of y (mod 13) with all 21 disks good is 102 both
   from the function-field run (`patches/ffE_1.log`) and from the balanced basis mod 13 (`review/scan13.log`).

## New facts
* **Rational points in the chart** (`review/ratpts.magma`; exact, f = 0 checked; `engine/U/driver/model.m` now carries them
  in the engine's coordinates).  (x, y): D=-4 (0, 3); -7 (-1/3, -20/9); -8 (-1/3, -8/9); -16 (-2/3, -7/9); -19 (-1/2, -4);
  -28 (-1, 2); -67 (-2/3, -52/9); -163 (-2, 66).  All 13-integral, in 8 distinct good disks.  Fitting roles not assigned.
* **The fibre at infinity is reducible over Q**: D_inf = P3 + P13, where P3 is the cubic CM point of discriminant -907
  (checked exactly on the pool point).  So the residue fields at infinity have degrees 3 and 13 (over Q_13: 3, 5, 8).
* **The engine's infinity conditions hold structurally**: transition matrix diag(x^-pole), all e = 1; the connection is
  regular at infinity because x = infinity is unramified.  Not run through the engine.

## Is it the best choice?  (`review/lifts.log`, `review/otherE/`, `review/v2/`)
* All 2,380 classes of y mod 13 for E = CM-20 were tested: 87 are unipatches.  Among their integer representatives with
  coefficients up to 5, the chosen c = (2,2,1,0) has the smallest equation (18.5 kbit; next 19.6 kbit).
* Other E: CM-72 best 18.2 kbit (1.6% smaller, not worth changing); CM-40 20.7 kbit; CM-64, CM-112, CM-235 have taller bases.
* Recentring y -> y + p(x), shifting or rescaling x: at most 5% (`review/center.py`).
* Gonal map (degree 14) as y: impossible for any p; it identifies the rational points D = -7, -8 and D = -16, -67, which then
  sit on nodes.  Same for the degree-15 pencil and two of the other degree-16 pencils.
* y in L(3 D_inf): 317 nodes, r of degree 403.
* y in L(2 D_inf + P3) (poles only at infinity, monic Q of degrees (16, 35), r of degree 325): 57 small candidates pass at
  13 and Q is 13% smaller in total, but its coefficients are taller (31-adic denominators) and W0 is twice as large
  (64.5 Mbit against 32 Mbit).  Kept as an alternative (`review/v2/Q_c1.m`), not recommended.
* Node count: with this x, the alternatives examined have between 167 and 317 finite nodes; every one below 227 needs a leading coefficient of degree 14 to 16.

## Not done / still open
* No engine stage (static, H1, infinity context, QC, fitting).
* Whether x of degree 15 or 16 from pencils outside the CM search gives something smaller is open: the lists of degree-15
  and degree-16 pencils are not exhaustive (only degree 14 is).
* The uniqueness of the degree-14 pencil (so: no degree-14 unipatch at p <= 19) rests on the F_2 lifting computation of
  `gonality/cert/N31`; not re-audited here.
