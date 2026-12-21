# UNIPATCH for X_ns^+(31) at p = 13 (23 Nov 2026)

> Working notes of the chart search, kept as a record. Paths such as `N31/`, `unipatch/`, `balanced/`, `review/`, `opt/`, `x/`, `patches/`, `engine/` and `gonality/` refer to the working tree of that search, which is not part of this repository; of the files cited, only those in this folder are included. See "Provenance of the chart" in the [Xns31-QC README](../../../README.md).

x16 = degree-16 pencil (pencil16_1.magma: CM fibre CM-132 + CM-56 + CM-379 + CM-100 + CM-51 + CM-4); x = 1/(x16 - 2) (infinity = fibre x16 = 2: no F_13-point, unramified mod 13).
y in L(2 D_inf + E), E = CM-20 (degree 2, inert at 13, x-value irrational mod 13): h^0 = 7 = <1,x,x^2> + 4; y = 2 y_1 + 2 y_2 + y_3 in the basis of rred_CM-20.json (c = [2,2,1,0]).
f(x,y) = L(x) y^16 + ... (Xns31_p13_unipatch_f.m): deg_y 16, deg_x 34 (total degree 34), deg L = 2, coefficients up to 89 bits; monic model Q = L^15 f(x, y/L).
check_finite.log (exact): disc_y f = B_86 * N_227^2, r_Q = B N L of degree 315 = deg (r_Q mod 13), squarefree mod 13; lc(disc), lc(L) units at 13; good disks 21 of #X(F_13) = 21.
=> Admissibility (A) holds: ALL residue disks of X(Q_13) are good.  (B) integral bases: see the next section (the raw NodalOrder probe was stopped; superseded).  (C) fast infinity: structural conditions hold (review/README.md); not run through the engine.
Other mod-13 passes (10 of 271 scanned with E = CM-20, |c| <= 2): scan_CM20_all.txt; also available E = CM-64, CM-112 (patches/ffE_*.log).
## SHRINKING: balanced basis computed directly (balanced/)
* Raw NodalOrder W0: certified, integral at 13, but 632 Mbit (probe.log); the engine would then spend its static stage turning this into a balanced basis (G19: 42,096 s).
* The balanced basis is a reduced basis of L(k D_inf): h0(D)=2, h0(2D)=5, h0(3D)=21 => poles [0,2,2,3^13].  Computed from q-expansions over Q in seconds (balanced/rr.py, basis.py, tables.py).
* Verified (balanced/verify.log, Magma): multiplication tables commute/associate, 0.15 Mbit in total, integral at 13; trace-form discriminant = const * B_86 (squarefree, degree 86 also mod 13) => maximal
  order at 13 and over Q; sum 2*poles = 86 => unramified and maximal at infinity (over Q and mod 13); charpoly(Y) = monic model exactly.
* W0 = P/N: 32 Mbit of numerators over a 609-bit common denominator (balanced/wcfull.py, 14 s); W0^-1 0.96 Mbit; engine/U/driver/write_bases.m: W0^-1*W0 = 1 exactly, all four matrices integral at 13,
  accepted as the engine's "balanced_bases" checkpoint (copy of Xns29-QC/QCMod in engine/QCMod, originals untouched).
* engine setup was started and stopped before the static stage (no static stage wanted).  It had restored the balanced bases (5 s) and done auxpolys 60 s, static_connection 443 s,
  static_gauge_connections 204 s; nothing was saved.  The bases checkpoint engine/U/work/checkpoints/g24_model_balanced_bases.bin remains valid for the unchanged Q.
## REVIEW (second pass; details and commands in ../review/README.md)
* Equation unchanged.  Now PROVED on X_ns^+(31) by exact q-expansion arithmetic (review/exact_f.py); re-derived independently from f alone (review/ff_check.m: genus 28 mod 13, 21 and 260 places of
  degree 1 and 2 = Hecke, r of degree 315 squarefree mod 13 without F_13-roots); bases certified by one algebraic script (review/cert_bases.m).
* Explicit forms for x and y on the canonical model: Xns31_p13_unipatch_map.m.   Rational points in the chart: ../review/ratpts.magma (8 points, 8 distinct good disks, all 13-integral).
* D_inf = P3 + P13 over Q, P3 = cubic CM point of discriminant -907 (over Q_13: places of degrees 3, 5, 8).
* Optimality: all 2,380 classes of y mod 13 tested (87 unipatches); c = (2,2,1,0) is the smallest; other E, recentring, rescaling, the gonal map as y, L(3 D_inf) and L(2 D_inf + P3) are not better.
## OPTIMISATION of (deg_y Q, deg_x Q)  (24 Nov; details: ../opt/README.md)
* New unipatch at 13 with (deg_y, deg_x) = (16, 35): ../unipatch35/ (y with poles only at infinity, in L(3 P3 + 2 P13); Q monic, 36 kbit; r of degree 325; 21/21 good disks; 8 rational points in 8 disks).
  This file's (16, 64) model is kept; by the paper's bound it is 5.9 times more expensive.
* deg_y = 16 is the minimum over unipatches and two-chart covers built on the known maps of degree <= 16 at p <= 19; N=29-style plane charts (deg_y 23-25, deg_x 14-15) screened: no unipatch.
