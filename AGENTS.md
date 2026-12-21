# Notes for coding agents

This repository is a self-contained Magma computation. Read README.md first.

## Run

- Magma 2.28 or newer must be on PATH. Run every script from
  `Code/QCMod`, because the engine resolves `load` paths
  relative to the working directory.
- `magma qc_Xns19.m` takes a few minutes; `magma qc_Xns23.m` takes about three
  CPU hours, 18.5 GB of memory and 14 GB of disk; `magma qc_Xns17.m` about
  40 minutes. Do not
  start the long runs unless asked.
- Output goes to `output/<example>/` in the engine directory and is ignored by
  git. A successful run ends with `QCI_RUN_PASS`; any failed check stops Magma
  with an error.
- The browser interface: `python3 start.py --check`, then `python3 start.py`,
  from the repository root (Python 3.11 or newer, standard library only). Its
  runs live under `Code/Data/` and are ignored by git. Read
  `Code/qcmod_interactive/MANUAL.md` before using it. `start.py` verifies the
  files pinned in `MANIFEST.json`; after a deliberate change to `start.py`,
  `Code/` or `Models for X_ns+(N)/`, run `python3 update_manifests.py`, which
  also rewrites `SHA256SUMS`.

## Do not

- Do not change engine modules, `Code/LocalHeights_nsplus.m` or the model files
  to make a failing check pass. Report the exact error instead.
- Do not reuse cached heights, polynomials, cohomology, splittings or
  checkpoints from another run; every run computes them afresh.
- Do not change the point partition, sign, model, prime or precision of a run
  after a failed check without saying so.
- Do not fit or select the away-height sign using the withheld points.
- Do not bypass a `MANIFEST.json` or `SHA256SUMS` mismatch; regenerate the
  manifests only for a deliberate, reported change.

## Report

State the model, prime, point roles, working and series precision, achieved
root precision, number of correspondences, residue-disk coverage, remaining
candidates and recovered withheld points, and the CPU time and memory. The
results are conditional on rank J(Q) = g and the local-height premises in
`Code/local_height_assumptions.txt`; say so. The logarithm-map hypothesis is
certified by the run given the rank (`QCI_LOGARITHM_MODULE_CERTIFICATE`). An exit
code of zero is not by itself a determination of the rational points.
