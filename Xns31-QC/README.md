# Quadratic Chabauty on X_ns⁺(31) at p = 13 (unipatch U35)

This folder computes the rational points of X_ns⁺(31), a curve of genus 28, from empty checkpoints. One affine chart, U35, suffices: all 21 residue disks of X(Q₁₃) are good for it, so no second patch and no covering argument is needed. A successful run recovers the eight rational CM points, of discriminants D = −4, −7, −8, −16, −19, −28, −67, −163. It certifies that the quadratic Chabauty functions have no other common zero in any residue disk.

As for the other levels, the result is conditional on rank J(Q) = g = 28 and on the local-height premises in [../Code/local_height_assumptions.txt](../Code/local_height_assumptions.txt). The rank is supported by [evidence/rank/verify_rank.m](evidence/rank/verify_rank.m), which checks numerically, to 40 digits, that L′(f, 1) ≠ 0 for all 28 embeddings of the four newform orbits of level 961.

## Layout

| Path | Contents |
|---|---|
| `server.py`, `*.sh`, `support/` | the launcher |
| [QCMod/](QCMod) | the engine; `QCMod/g28/` holds the genus-28 phase bodies, with the two QC stages in `qc40_body.m` and `qc_body.m` |
| [driver/](driver) | inputs per curve: `u35` (X_ns⁺(31) at 13) and `n19test` (X_ns⁺(19) at 7, a small test curve) |
| [model/](model) | U35: equation ([patch.m](model/patch.m)), integral basis and the coordinates of y ([algebra.m](model/algebra.m)), rational points ([points.m](model/points.m)), the 25 zero-away polynomials ([zero_away.m](model/zero_away.m)) |
| [evidence/](evidence) | exact checks the launcher runs before any p-adic work (cover, points, heights, rank); [evidence/geometry/provenance/](evidence/geometry/provenance) records how the chart was found and proved |
| [canonical/](canonical) | the canonical model in P²⁷ and its eight rational CM points |
| [logs/](logs) | the final Magma log of the original run, [described below](#log-and-running-time-of-the-original-run) |
| `SOURCE_SHA256SUMS` | hashes of the 102 runtime files; the launcher refuses to run if any file differs |
| [RUN_ON_SERVER.md](RUN_ON_SERVER.md) | the commands for a full run |

## The chart U35

The canonical model [canonical/Xns31_canonical.m](canonical/Xns31_canonical.m) is cut out by 325 quadrics in P²⁷, in the coordinates x1, …, x28. It was computed from traces of products of weight-one Eisenstein series, re-implementing Zywina's method. It agrees with the model from Zywina's `Modular` package (commit 2fc4609) up to an explicit change of coordinates in SL₂₈(Z). [canonical/Xns31_rational_points.m](canonical/Xns31_rational_points.m) gives the eight rational CM points on it, verified exactly on every quadric.

- **x.** x = L₁/L₀ = 1/(x₁₆ − 2), where L₁ = `UnipatchA` and L₀ = `UnipatchB` are the linear forms in [Xns31_p13_unipatch_map.m](evidence/geometry/provenance/Xns31_p13_unipatch_map.m). The map x₁₆ = (L₀ + 2L₁)/L₁ has degree 16. One of its fibres is supported on CM points of discriminants −4, −51, −56, −100, −132, −379. The same file lists 13 equivalent representatives `UnipatchPencilL`/`UnipatchPencilLp` of the pencil. At its base points, among them P₋₁₆ and P₋₁₉, x must be evaluated through another representative. The pole divisor of x is P₃ + P₁₃, where P₃ is the CM point of discriminant −907, and both points are unramified.
- **y.** y ∈ L(3P₃ + 2P₁₃) is y = Σᵢ cᵢ(x) bᵢ, with c = `AlgebraYCoordinates` and b₁, …, b₁₆ the integral basis whose multiplication table is `AlgebraTable` in [model/algebra.m](model/algebra.m). Its pole orders are 0, 2, 2, 3, …, 3. The basis is a reduced basis of the Riemann–Roch spaces L(kD), k ≤ 3, and [algebra_check.m](evidence/geometry/algebra_check.m) certifies exactly that it generates the maximal order over Q[x], at infinity and at 13.
- **From the canonical model to y.** Use the (16, 64) chart of [unipatch64.m](evidence/geometry/models/unipatch64.m). Its coordinate Y₆₄ = L₆₄(x)·`UnipatchYquad`/(`UnipatchYden`·G²), with G = `UnipatchG`, lies in the same algebra (`Unipatch64Coordinates`). Its equation was proved on X_ns⁺(31) by exact q-expansion arithmetic ([exact_f.py](evidence/geometry/provenance/exact_f.py)). At a point P with G(P) ≠ 0 where Y₆₄(P) is a simple eigenvalue of the multiplication matrix of Y₆₄ at x(P), (b₁(P), …, b₁₆(P)) is its eigenvector, normalised to b₁ = 1. This recovers y exactly at the six rational points with G ≠ 0; G vanishes at P₋₁₉ and P₋₆₇.
- **Q.** Q is monic of degree 16 in y and 35 in x, with coefficients in Z[1/2][x]; in the paper's notation (deg_x Q, deg_y Q) = (35, 16). Its y-discriminant is B₈₆·N₂₃₉² (86 simple branch points, 239 nodes). Its radical r_Q has degree 325, is squarefree mod 13 and has no root in F₁₃. All 21 of the 21 residue disks at 13 are good.

| D | (x, y) | role |
|---:|---|---|
| −4 | (0, 235) | base point |
| −7 | (−1/3, −305/9) | fitting |
| −8 | (−1/3, 46/3) | fitting |
| −16 | (−2/3, 193/3) | fitting |
| −19 | (−1/2, 493/4) | fitting |
| −28 | (−1, 83) | fitting |
| −67 | (−2/3, −25/27) | fitting |
| −163 | (−2, −1646) | fitting |

## Heights away from 13

On S₂(961)^new,+, the minimal polynomial of T₁₃ is squarefree of degree 28. Its trace is −7, so X has 13 + 1 + 7 = 21 points over F₁₃. The semistable model at 31 has one ordinary component, of genus 12, and three supersingular components, for j = 1728, 2 and 4, of genera 0, 8 and 8. The dual graph is a tree.

The zero-away constraints have rank 3. This leaves 25 polynomials q₁, …, q₂₅, of degrees 3, …, 27, for which qᵢ(T₁₃) has trace zero and zero local height at 31: `Xns31ZeroAwayPolynomials` in [model/zero_away.m](model/zero_away.m). They were computed by [evidence/height/prepare.m](evidence/height/prepare.m) with `LocalHeights_nsplus_original.m`, which is byte-identical to the copy used for N = 29. The repository's [../Code/LocalHeights_nsplus.m](../Code/LocalHeights_nsplus.m) has since gained a new API, but the evidence keeps its own copy. [verify_height.m](evidence/height/verify_height.m) replays the polynomials independently.

The run requests q₁, …, q₁₅ (degrees 3–17); the original run used q₁, …, q₅. The pairing space of T₁₃-equivariant symmetric pairings has dimension 28. The seven non-base points give seven equations per correspondence, so four correspondences give the 28 fitting equations, and a fifth is withheld whole.

## Running from empty checkpoints

Use Linux or macOS, Python 3.6 or later and a licensed Magma; the original run used V2.29-10. Everything runs on one thread. From this folder:

```bash
bash start.sh --magma /path/to/magma --memgb 96
bash status.sh
```

The launcher detaches and runs these phases:

1. the four evidence scripts and the preflight;
2. `bases` and `setup` (N = 40);
3. the two QC stages described below.

`stop.sh` stops the run. `resume.sh` with the same options continues from the committed checkpoints. A run is bound to its sources and to the Magma version that started it.

Plan for about 150 CPU hours on one thread; the elapsed time is about the same. About 83 of these are the 15 tensor certificates of the height algebra in stage 1, which took from 3.9 hours for the first to 7.3 hours for the last. The estimate is broken down [below](#log-and-running-time-of-the-original-run). In stage 2 the launcher splits the memory cap between the main process and the process that streams the Frobenius structures, giving the stream worker a third of the cap, at most 64 GiB. The launcher advises 100 GiB of free disk.

## Where the precision changes

The run switches from 13⁴⁰ to working precision 13¹⁵ at the engine's `MIXED15_BOUND`, the same place as in the original run.

1. **Stage 1, `qc40`, at 13⁴⁰.** It computes:
   - the Coleman data: the Frobenius lift and the 71 Coleman forms, with N_max = 42, and the Frobenius basis images;
   - the 15 Hecke correspondences, with their checks and their precision certificate (13³⁶);
   - the 300-digit height algebra;
   - the equivariant splitting and the pairing basis.

   It commits these under `work/checkpoints/u35_qc_*` and stops at the switch (`G28_PRECISION_SWITCH_STOP`).
2. **Stage 2, `qc`, at 13¹⁵ (N_max = 17).** It restores the stage-1 results with exact identity checks and never recomputes them. It then computes the Hodge filtrations, from the Hodge data at 13⁴⁰ as before; the Frobenius structures, streamed through the second Magma process; the parallel transport; the local heights; the adaptive fit, with a whole correspondence withheld; and the roots on all 21 disks. It writes under `work/checkpoints/u35_qc15_*`.

In the original run, the first Hodge filtration happened to be computed before the switch and was reused after it. Here all of them are computed after the switch, from the same 13⁴⁰ data and at the same precision as in the original run.

## The Hecke operator certificate

The engine forms the correspondences qᵢ(T) from the Hecke operator T that it recognises from Frobenius. The polynomials qᵢ were verified for the modular-symbols T₁₃ (`Xns31T13`). Both QC stages therefore check that the recognised operator satisfies the modular-symbols minimal polynomial (`HeightMinimalPolynomial`, here `Xns31T13MinimalPolynomial` in [model/zero_away.m](model/zero_away.m)) at the certified precision. The log line is `HECKE_MINPOLY_CERTIFICATE … pass=true`, and a failure stops the run. This is the certificate of [../Xns29-QC](../Xns29-QC), carried over unchanged.

## Expected result

The final log ends with:
- `G28_ADAPTIVE_CERTIFICATE verified=true`;
- `G28_QC_RESULT patch=U35 success=true … remaining_candidates=0 covered_good_disks=21`;
- `MIXED15_PASS source_N=40 working_N=15`;
- `G28_QC_DONE patch=U35 p=13 N=15 … good_disks=21 rational_points=8`.

The launcher requires all of these. The original run had the following values:

| | U35 |
|---|---:|
| Good rational residue disks | 21 of 21 |
| Non-base rational points per fitting correspondence | 7 |
| Correspondences used to fit the rank-28 pairing | q₁–q₄ |
| Whole correspondence withheld for validation | q₅ |
| Digits after the Frobenius structures (`Ncurrent`) | 12 |
| Certified digits of the QC functions | 9 |
| Certified digits of the isolated roots | at least 6 |
| Remaining candidates | 0 |

The small test curve runs every phase from empty checkpoints in about six minutes:

```bash
bash start.sh --curve n19test --foreground --memgb 4 --magma /path/to/magma
```

It ends with `G28_QC_DONE patch=N19T p=7 N=15 … good_disks=13 rational_points=7`.

## Log and running time of the original run

The final Magma log of the original run is included: [logs/qc_U35_p13.log](logs/qc_U35_p13.log) (total CPU 83922 s, wall 84348 s). It is the QC phase after the precision switch, on Magma V2.29-10 at p = 13, with a memory limit of 136 GiB for the main process. It starts by restoring checkpoints:

- the stage-1 results at 13⁴⁰: the Coleman data, the Hecke correspondences, the height algebra, the splitting and the pairing basis;
- the Hodge filtration of q₁, which was computed before the switch;
- the Frobenius structure of q₁ at 13¹⁵, which an earlier process had computed (`V3_RESTORE stage=frobenius correspondence=1`).

It then computes the transport for q₁; the Hodge filtrations, Frobenius structures and transport for q₂–q₅; the local heights, the fit and the roots. It ends with the four lines listed under [Expected result](#expected-result).

The original run used a recovery launcher, so the log's stage-2 checkpoint names (`u35_mixed15_v3_qc_*`) differ from those of this launcher (`u35_qc15_*`). The run predates the Hecke operator certificate, so the log contains no `HECKE_MINPOLY_CERTIFICATE` line. The wall-clock stamps of the `V7_PHASE` lines are given relative to the first one.

From the logs of the original run we estimate about 150 CPU hours for a run from empty checkpoints with this launcher:

| Part | CPU hours |
|---|---:|
| Evidence scripts, preflight, bases and setup | about 1 |
| Stage 1: symplectic basis and Coleman data | 21.6 |
| Stage 1: the 15 Hecke correspondences with their checks | 14.3 |
| Stage 1: height algebra, minimal polynomial and cyclic basis | 1.0 |
| Stage 1: height algebra, 15 tensor certificates | 82.7 |
| Stage 1: 300-digit inverse, splitting and pairing basis | 1.9 |
| Stage 2: the included log | 23.3 |
| Stage 2: Hodge filtration and Frobenius structure of q₁, restored in the log | 1.7 |
| Total | 147.5 |

- All times were measured on the same server, with Magma V2.29-10. The original run was interrupted and resumed several times, so the rows come from several processes. Work that was repeated after an interruption is counted once.
- The tensor certificates took 3.9 hours for the first and 7.3 hours for the fifteenth. In the original run the first four were computed by the main process and the other eleven by separate Magma processes running at the same time. This launcher computes all 15 in the main process.
- In stage 2 the main process waits while the stream worker runs, so the two processes do not add up to more than one thread. In the included log the CPU and wall-clock totals differ by 0.5%.

## Checking the inputs

From this folder, with a licensed Magma on the path:

```bash
python3 server.py preflight --magma magma --memgb 4
```

This needs no checkpoints. It verifies the 102 runtime hashes, runs the four evidence scripts and the Magma preflight, and ends with `PASS: …/summary.json`. It took about 2¼ minutes with Magma V2.29-7. The evidence markers are `XNS31_P13_COVER_PASS`, `XNS31_P13_POINTS_PASS`, `XNS31_P13_HEIGHT_PASS`, `XNS31_P13_ZERO_AWAY_INDEPENDENT_VERIFICATION_PASS` and `XNS31_RANK_PASS`.

## Provenance of the chart

- [unipatch64_NOTES.md](evidence/geometry/provenance/unipatch64_NOTES.md), [review_README.md](evidence/geometry/provenance/review_README.md), [opt_README.md](evidence/geometry/provenance/opt_README.md) and [unipatch35_README.md](evidence/geometry/provenance/unipatch35_README.md) record the search (23–24 November 2026).
- These notes and the scripts beside them (`cert_bases.m`, `exact_f.py`, `exactlib.py`, `ratpts.py`, `u35_final.m`) are kept as a record. They cite, and the scripts load, files of the working tree of the search (`N31/`, `unipatch/`, `balanced/`, `review/`, `opt/`, `x/`), which is not part of this repository, so the scripts do not run from here. The checks that the launcher runs are [algebra_check.m](evidence/geometry/algebra_check.m), [verify_cover.m](evidence/geometry/verify_cover.m) and [verify_points.m](evidence/geometry/verify_points.m).
- Maps of low degree were found as pencils |D| of divisors supported on CM points: the gonal map of degree 14, one map of degree 15 and six of degree 16. Only the degree-16 map `pencil16_1` gives a unipatch at a prime p ≤ 19.
- X_ns⁺(31) has Q-gonality 14, and the degree-14 map is unique up to automorphisms of P¹. The proof uses an exhaustive search over F₂ and 2-adic lifting; its certificate is not part of this folder.
- The equation of the (16, 64) chart was proved on the curve by exact q-expansions. U35 replaces it with a smaller equation in the same certified algebra.

The quadratic Chabauty algorithms are due to Jennifer Balakrishnan, Netan Dogra, Steffen Müller, Jan Tuitman and Jan Vonk. [Upstream QCMod](https://github.com/steffenmueller/QCMod)
