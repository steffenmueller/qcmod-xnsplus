# QCMod for X_ns^+(N)

Quadratic Chabauty for the modular curves X_ns^+(N), N prime, forked from QCMod. 
The example scripts need only Magma; the optional browser interface needs 
Python 3.11 or newer with its standard library. Prepared 26 October 2026; 
interface added 24 November 2026.

The main computations determine the rational points of X_ns^+(N) for
N = 19, 23, 29 and 31:

- X_ns^+(19) at p = 7, on a quintic unipatch;
- X_ns^+(23) at p = 37, on an octic unipatch;
- X_ns^+(29) at p = 13, on two patches that together cover every residue disk;
- X_ns^+(31) at p = 13, on a unipatch of degree 16 in y.

A unipatch is a plane model whose residue disks at p are all good, so that one
affine chart covers the curve over Q_p. The first two are scripts in
`Code/QCMod`. The last two need a large machine and have their own folders,
engines and launchers: `Xns29-QC` and `Xns31-QC`. Each computation recovers
exactly the known rational points, seven for N = 19 and 23 and eight for
N = 29 and 31. Each certifies that no residue disk contains a further common
root of the quadratic Chabauty functions.

## Contents

- `Code/QCMod/`: the Magma engine (the modules loaded by
  `qc_modular.m` and the three X_ns^+(N) helper modules `xnsplus_*.m`) and the
  example scripts `qc_Xns19.m`, `qc_Xns23.m` and `qc_Xns17.m`.
- `Code/LocalHeights_nsplus.m`: local heights away from p for X_ns^+(N)
  (SHA-256 `9bd9a1fce4045ddc64c90e2183f9d8d86a6e1224130eb2b05f88143a46c976c1`).
  The engine loads it through `height_calculations/nsplus_bad_heights.m`.
- `Code/local_height_assumptions.txt`: the adopted mathematical premises
  (local-height formula, sign and base conventions, control policy).
- `Models for X_ns+(N)/`: plane models `Q(x, y) = 0` for N = 13, 17, 19, 23,
  29, 31, 37 with their rational CM points (`CM_points.txt`), the Magma
  functions that resolve CM points to horizontal components of the bad-prime
  graph (`CM_adapter.m`), and `catalogue.json` with degrees, coefficient sizes
  and the primes at which each model satisfies the geometric admissibility
  conditions of the engine. Entries of `catalogue.json` and of the interface
  data that begin with `Geometric certificates/` or `Point data/` name records
  of the model search; that archive is not part of this repository.
  `N=29/canonical_model.m` is the canonical model
  of X_ns^+(29) in P^23 (231 quadrics, computed with Zywina's Modular
  package) in whose coordinates the maps of the other N=29 model files are
  written.
- `start.py` and `Code/qcmod_interactive/`: the local browser interface
  (standard-library Python HTTP server, two HTML pages, bundled KaTeX) that
  generates and runs a Magma driver per submission; `Code/run_bounded.py` and
  `Code/magma_runtime.py` are its bounded Magma runner and Magma discovery.
  `Code/qcmod_interactive/MANUAL.md` is its manual.
- `Models for X_ns+(N)/Interface data/`: source-checked menu exports (models,
  CM points, residue-disk previews) for the interface, one file per level.
- `MANIFEST.json`: the files the interface launcher verifies before it starts
  (`start.py`, `Code/`, `Models for X_ns+(N)/`); `SHA256SUMS`: hashes of every
  tracked file, check with `sha256sum -c SHA256SUMS` (Linux) or
  `shasum -a 256 -c SHA256SUMS` (macOS). After any deliberate change, run
  `python3 update_manifests.py` from the repository root to rewrite both.
- `Xns29-QC/`: the separate engine, charts and drivers of the X_ns^+(29)
  computation at p = 13 (its own README).
- `Xns31-QC/`: the engine, unipatch chart, canonical model and evidence of the
  X_ns^+(31) computation at p = 13, run from empty checkpoints (its own README).

## Requirements

A licensed Magma, version 2.28 or newer, on Linux, macOS or WSL. The runs
below used V2.29-4 for N = 19 and 23, V2.29-7 for N = 29 and V2.29-10 for
N = 31. Each script in `Code/QCMod` is run from the engine directory, because
the engine resolves `load` paths relative to the working directory. The
launchers for N = 29 and N = 31 need Python 3.6 or later and a machine with up
to 96 GiB of memory for Magma.

## X_ns^+(19) at p = 7 (unipatch)

```
cd Code/QCMod
magma qc_Xns19.m
```

Model `Models for X_ns+(N)/N=19/quintic_unipatch_p7.m` (genus 8, degree 5 in
y and 15 in x). All 13 residue disks of this model at p = 7 are good affine
disks, so the affine chart covers the whole curve over Q_7. Working p-adic
precision 30, series truncation 60.

Known rational points (all CM), as (x, y) on this model:

| Point | (x, y) | CM discriminant | Role |
|---|---|---|---|
| P001 | (-1, 2) | -4 | withheld control |
| P002 | (0, 59) | -7 | base point |
| P003 | (0, 46) | -11 | withheld control |
| P004 | (1, 116) | -16 | withheld control |
| P005 | (-2, -377) | -28 | withheld control |
| P006 | (1, -77) | -43 | height fitting |
| P007 | (-1/3, 316/27) | -163 | height fitting |

Result: five Hecke correspondences are used (the exact pairing dimension is
10). The common roots are certified to precision 7^16 in every disk. The seven
known points are the only common roots; the four withheld points are recovered
blindly from the root search, and the remaining disks are certified empty.
About 2 CPU minutes and 0.7 GB of memory. A Magma log of this script is
`Code/QCMod/qc_Xns19_p7.log`.

## X_ns^+(23) at p = 37 (octic unipatch)

```
cd Code/QCMod
magma qc_Xns23.m
```

Model `Models for X_ns+(N)/N=23/octic_unipatch_p37.m` (genus 13, degree 8 in
y and 24 in x). All 31 residue disks of this model at p = 37 are good affine
disks, so the affine chart covers the whole curve over Q_37. Working p-adic
precision 30, series truncation 60.

Known rational points (all CM), as (x, y) on this model:

| Point | (x, y) | CM discriminant | Role |
|---|---|---|---|
| P001 | (-3/4, 42846439/32) | -3 | base point |
| P002 | (-2/3, 30252724/27) | -4 | height fitting |
| P003 | (-1/2, 3019453/4) | -8 | height fitting |
| P004 | (-1/2, 3031117/4) | -12 | withheld control |
| P005 | (-2/3, 30254776/27) | -16 | withheld control |
| P006 | (0, 188498) | -27 | withheld control |
| P007 | (-4/7, 6284004/7) | -163 | withheld control |

Result: seven Hecke correspondences are used (the exact pairing dimension is
13). The common roots are certified to precision 37^20 in every disk. The seven
known points are the only common roots; the four withheld points are recovered
blindly, and the remaining 24 disks are certified empty. About 3 CPU hours,
most of it in the Frobenius structures, 18.5 GB of memory and 14 GB of disk
for the checkpoints. A Magma log of this script is
`Code/QCMod/qc_Xns23_p37.log`. In both logs the wall-clock stamps of the
`V7_PHASE` lines count from the start of the run. The logs predate the last
change to `Code/LocalHeights_nsplus.m`, so the hash on their
`QCI_LOCAL_SOURCE` line is that of the earlier file.

## X_ns^+(29) at p = 13 (two patches)

```
cd Xns29-QC
bash C17/run.sh --check
bash G19/run.sh --check
bash C17/run.sh --memgb 96
bash G19/run.sh --memgb 96
```

Two charts of the genus-24 curve at p = 13:

- `C17m3m4`: degree 17 in y and 12 in x, 14 good residue disks;
- `G19`: degree 19 in y and 12 in x, 16 good residue disks.

Together they cover all 20 residue disks of X_ns^+(29)(Q_13). The canonical
model in P^23 and the maps to both charts are in `Models for X_ns+(N)/N=29/`
and `Xns29-QC/G19/`. Working p-adic precision 40, series truncation 80. Both
charts use the same 15 annihilating polynomials in T_13, whose local heights at
29 vanish (`Xns29-QC/QCMod/g24/zero_away.m`).

Known rational points (all CM), as (x, y) on each chart; a dash means that the
point lies in no good disk of that chart:

| Point | CM discriminant | (x, y) on C17m3m4 | (x, y) on G19 |
|---|---|---|---|
| P001 | -3 | (19/32, 7/24) | - |
| P002 | -8 | (0, 0), base point | - |
| P003 | -11 | (4/3, 1/3) | (0, 1/3), base point |
| P004 | -12 | - | (0, 1/2) |
| P005 | -19 | (1, 1/4) | - |
| P006 | -27 | (1, 1/3) | (1/3, 1/3) |
| P007 | -43 | (1/2, 1/2) | (-3/4, 1/2) |
| P008 | -163 | (30/7, 1) | (0, 1) |

Result: on each chart, every non-base point in a good disk is used to fit the
height pairing, whose exact dimension is 27. C17m3m4 fits with correspondences
1-5 and withholds the 6th whole; G19 fits with 1-7 and withholds the 8th. The
quadratic Chabauty functions are certified to 13^26 and 13^25, respectively.
On each chart, the common roots in the good disks are exactly the known
rational points, with no remaining candidates.

The final logs are in `Xns29-QC/`. From empty checkpoints, the runs are
estimated at about 93 hours (C17m3m4) and 170 hours (G19) on one thread.
The final runs, resumed from saved checkpoints, had a peak
resident memory of 60.5 GiB (C17m3m4) and 83.3 GiB (G19), as sampled by the
launcher. The earlier runs that computed the reused Hodge data peaked at 64.6
GiB and 86.5 GiB. The runs write about 44 GiB and 55 GiB of checkpoints. The
Hecke operator certificate is described in `Xns29-QC/README.md`.

## X_ns^+(31) at p = 13 (unipatch U35)

```
cd Xns31-QC
bash preflight.sh --magma magma --memgb 8     # checks the inputs, a few minutes
bash start.sh --magma magma --memgb 96        # the full run, detached
bash status.sh
```

Model `Xns31-QC/model/patch.m` (genus 28, degree 16 in y and 35 in x). The
canonical model in P^27 and the coordinate maps are in `Xns31-QC/canonical/`
and `Xns31-QC/evidence/`. All 21 residue disks of this model at p = 13 are
good, so the affine chart covers the whole curve over Q_13. The correspondences
are q(T_13) for 15 annihilating polynomials q of degrees 3 to 17, whose local
heights at 31 vanish.

The run starts from empty checkpoints and has two stages:

1. up to the precision switch at 13^40: the Coleman data (N_max = 42), the
   Hecke correspondences (certified to 13^36) and the 300-digit height algebra;
2. after it, at working precision 13^15 (N_max = 17, series truncation 100).

Both stages check that the Hecke operator recognised from Frobenius satisfies
the modular-symbols minimal polynomial of T_13 (`HECKE_MINPOLY_CERTIFICATE`).

Known rational points (all CM), as (x, y) on this model:

| Point | (x, y) | CM discriminant | Role |
|---|---|---|---|
| P001 | (-2, -1646) | -163 | height fitting |
| P002 | (-2/3, -25/27) | -67 | height fitting |
| P003 | (-1/2, 493/4) | -19 | height fitting |
| P004 | (-1/3, -305/9) | -7 | height fitting |
| P005 | (-1/3, 46/3) | -8 | height fitting |
| P006 | (-1, 83) | -28 | height fitting |
| P007 | (-2/3, 193/3) | -16 | height fitting |
| P008 | (0, 235) | -4 | base point |

Result of the original run:

- Five correspondences were used. The first four fit the height pairing on the
  seven non-base points, at its exact dimension 28.
- The fifth was withheld whole and agrees with the fit.
- The quadratic Chabauty functions are certified to 13^9 and the common roots
  to at least 13^6.
- The eight known points are the only common roots; no candidates remain.

The final log is `Xns31-QC/logs/qc_U35_p13.log`. From empty checkpoints, the
run is estimated at about 150 CPU hours on one thread, of which about 83 are
the 15 tensor certificates of the height algebra; `Xns31-QC/README.md` has
the breakdown. The final run, resumed from saved checkpoints, took 23.3 CPU
hours and had a peak resident memory of 74.0 GiB for its two Magma processes
together, as sampled by the launcher. The launcher also runs a small
test curve, X_ns^+(19) at p = 7, through every phase in about six minutes:

```
cd Xns31-QC
bash start.sh --curve n19test --foreground --memgb 4 --magma magma
```

## What the scripts do

Each script in `Code/QCMod` runs the same sequence with fresh arithmetic;
nothing is cached from earlier runs. The launchers for N = 29 and N = 31 are
described in their own READMEs.

1. Checks the model at p: integrality, square-free reduction of the
   discriminant radical, and that the finite and reciprocal maximal orders
   reduce correctly mod p (`QCI_ADMISSIBILITY_PASS`).
2. Computes the cohomology of the model, lists all residue disks and writes
   `coverage.tsv`.
3. Builds the family of monic trace-zero Hecke correspondences
   x^c - Tr(T_p^c)/g from the modular symbols of level N, and computes the
   local heights away from p at N from `Code/LocalHeights_nsplus.m`
   (`QCI_SYSTEMATIC_HEIGHTS_PASS`).
4. Resolves the CM base and fitting points to horizontal components of the
   bad-prime graph through their intrinsic keys in `CM_points.txt`
   (`QCI_CM_COMPONENTS_PASS`), and forms the local-height targets.
5. Prepares the height pairing from the base and the two fitting points only,
   certifies the tensor selection without using height values
   (`QCI_TENSOR_SELECTION_CERTIFICATE`), and chooses the number of
   correspondences.
6. Computes the quadratic Chabauty functions on every residue disk, isolates
   their common roots to certified precision, and matches the withheld points
   against the roots (`QCI_CHART_RESULT`, then `QCI_RUN_PASS`).

Output goes to `output/<example>/` inside the engine directory: `magma.log`,
`roots.txt` (all roots with multiplicities and target indices),
`qc_common_roots.tsv` (status of every disk), `qc_control_recovery.tsv`
(recovery of the withheld points), `timings.tsv`, `coverage.tsv` and the
local-height tables, plus binary checkpoints of the prepared data (about
200 MB for N = 19 and 14 GB for N = 23; delete `output/` afterwards if the
space matters). A run that fails any check stops with a Magma error
instead of printing `QCI_RUN_PASS`.

## What is and is not proved

The scripts prove that, on the covered chart and to the stated precision, the
common roots of the quadratic Chabauty functions are exactly the known
rational points. For N = 19, 23 and 31 a single chart covers every residue
disk; for N = 29 the two charts together do. The runs rely on two premises that
the scripts do not establish:

- rank J(Q) = g for the Jacobian J of X_ns^+(N);
- the local-height formula and conventions in
  `Code/local_height_assumptions.txt`.

The remaining hypothesis of quadratic Chabauty, that the logarithm
J(Q) ⊗ Q_p → H^0(X, Ω^1)^∨ has full rank g, is not a separate premise: given
rank J(Q) = g it is certified by the tensor-selection certificate
(`QCI_TENSOR_SELECTION_CERTIFICATE`, printed by `QCICertifyFrozenPoints` in
`Code/QCMod/xnsplus_checks.m`). That certificate shows that the height-pairing
fit on the training points, with every height value masked, has full rank
equal to the dimension of the space of symmetric Hecke-equivariant pairings.
As explained in the comments of `xnsplus_checks.m`, this forces the Hecke
module generated by the logarithms of the training points to be all of
H^0(X, Ω^1)^∨ (the certified Hecke minimal polynomial is squarefree, so the
module is semisimple). Since the Hecke operators are defined over Q, the image
of the logarithm on J(Q) ⊗ Q_p is then everything, and with rank J(Q) = g the
logarithm is an isomorphism. The scripts record this as
`QCI_LOGARITHM_MODULE_CERTIFICATE`. The optional direct certificate
`verify_logarithm_rank` (rank g of the matrix of logarithms of the known
points themselves) is a stronger sufficient condition that needs at least g
known rational points. It cannot be used here: X_ns^+(19) and X_ns^+(23)
have 7 rational points each and genus 8 and 13, and X_ns^+(29) and X_ns^+(31)
have 8 each and genus 24 and 28. The runs for N = 29 and N = 31 record their
height-pairing fit in `C17_ADAPTIVE_CERTIFICATE` and `G19_ADAPTIVE_CERTIFICATE`
(N = 29) and `G28_ADAPTIVE_CERTIFICATE` (N = 31), each with `verified=true`.
That fit has full rank, equal to the dimension of the space of equivariant
pairings, and a whole further correspondence, withheld from it, must agree
with it.

The sign of the away-height contribution is fixed by the convention in that
file and is never fitted. Withheld points enter only after the root search,
for coordinate matching.

A run on a unipatch that passes every check ends with the line
`QCI_DETERMINATION provable: the rational points of X_ns^+(N) have been
provably computed ...`, which lists the points and the two premises above;
no second model is needed on a unipatch. The interface shows the same statement
on the dashboard and in `report.md`, marked as conditional on rank J(Q) = g
when the rank was not recorded as checked. Any other outcome prints
`QCI_DETERMINATION incomplete`.

## Run the interface

From the repository root, with a licensed local Magma and Python 3.11 or newer
(macOS, Linux or WSL; no Python packages):

```
python3 start.py --check      # verify MANIFEST.json and run a small Magma calculation
python3 start.py              # open the interface (add --magma /path/to/magma if needed)
```

The menu offers the catalogue models of all seven levels with their residue-disk
previews; runs are possible for N = 13, 17, 19, 23 and 29, where a verified
CM-to-graph adapter exists. A submission chooses model, prime, base point,
controls, precisions and a CPU budget. Each run gets a fresh directory under
`Code/Data/interactive_runs/` (ignored by git) containing a copy of the engine
sources, the pinned `Code/LocalHeights_nsplus.m`, the model and CM inputs and
the generated driver, which is the same kind of script as `qc_Xns19.m`: fresh
preparation, then the certified calculation ending in `QCI_RUN_PASS`. The
dashboard shows phase timers, memory and the reports. Read
`Code/qcmod_interactive/MANUAL.md` for the point policy, premises, stopping and
recovery. `start.py` refuses to start if a file pinned in `MANIFEST.json`
changed; after a deliberate change run `python3 update_manifests.py`.

## X_ns^+(17) at p = 31

```
cd Code/QCMod
magma qc_Xns17.m
```

Reproduces Theorem 1.2 of "Quadratic Chabauty for modular curves: algorithms
and examples" on two affine patches of the Mercuri–Schoof model (p = 31,
N = 20). Both patches certify: the quadratic Chabauty functions are correct to
31^12, the isolated roots to at least 31^11 and 31^10, and the common roots are
exactly the known rational points (about 40 CPU minutes). The script passes
`height_pairing_max_points := 3`; without it the training budget is too small
for this curve.

## Running another model or prime

Copy `qc_Xns19.m` or `qc_Xns23.m` and change the model file, `p`, `level`,
`genus`, the base and fitting points, the `cm_expected` entries (taken from the
level's `CM_points.txt`) and the withheld points in `root_recovery_points`.
`catalogue.json` lists for every model the primes at which the geometric
admissibility checks pass. The assertions on `cm_indices`, `components` and
`expected_indices` record the horizontal components found for the chosen
points; on a first run, read them from `point_components.tsv` and fill them in.
The number of fitting points must be two, and the pairing dimension must not
exceed twice the number of available correspondences.

## Engine notes

The engine is a fork of QCMod after the precision audit of 21–23 October
2026: certified root isolation (Lemma 4.7 and Remark 4.8 of the corrected
Section 4), Hodge and splitting precision propagated into the final precision,
exact Hecke-equivariant splitting whenever the rational Sylvester system is
consistent, Frobenius-structure and Coleman-integral bounds, and a series floor
of 2N. Relative to the engine as audited, this repository renames the helper
modules `interactive_{geometry,checks,local}.m` to `xnsplus_*.m`, loads
`LocalHeights_nsplus.m` from `Code/` in `nsplus_bad_heights.m` and gives the
internal checkpoint tags the `qcmod-` prefix; no arithmetic changed. Only
X_ns^+(N) material is included; the X_0^+(N), X_S4(13), X11/X15 and genus 4–6
examples of the full fork are not part of this repository. `Xns29-QC/` and
`Xns31-QC/` carry their own copies of a later version of the engine, with
drivers for genus 24 and 28; their READMEs describe them.

"The corrected Section 4", here and in the engine comments, is the authors'
corrected version of Section 4 (the precision analysis) of "Quadratic Chabauty
for modular curves: algorithms and examples"; it is not distributed with this
repository. Comments in the engine carry tags such as v9, v14 or v15: they mark
the internal revision of the engine in which a passage was introduced.

`QCMod_changes_top10.md` summarises the ten most significant changes from the
published QCMod (github.com/steffenmueller/QCMod, commit `cd7d336`) to this
repository; `QCMod_changes_detailed.md` lists every change by module.

## Citing

This code accompanies J. S. Balakrishnan, J. S. Müller and J. Vonk, *Local
heights on non-split Cartan modular curves* (preprint, 2026).

---

Prepared by Claude Fable 5.2.
