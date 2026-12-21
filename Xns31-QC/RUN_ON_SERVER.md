# Fresh run of X_ns⁺(31) at p = 13 from empty checkpoints

This folder runs the whole computation in one pass, from empty checkpoints. It uses the same chart, prime, correspondences and precisions as the original run, and switches from 13⁴⁰ to working precision 13¹⁵ at the same place.

1. **Stage 1 (`qc40`), at 13⁴⁰.** The setup; the Coleman data with Frobenius images to 13⁴²; the 15 Hecke correspondences with their 13³⁶ certificate; the 300-digit height algebra; the equivariant splitting and the pairing basis. It stops at the precision switch.
2. **Stage 2 (`qc`), at working precision 13¹⁵.** It restores stage 1 with exact identity checks. It then computes the Hodge filtrations (from the 13⁴⁰ Hodge data, as before), the Frobenius structures (streamed through a second Magma process), transport, local heights, the fit with one withheld correspondence, and the roots on all 21 disks.

## Commands

Clone the repository on the machine that will run it, then:

```bash
cd qcmod-xnsplus/Xns31-QC
bash preflight.sh --magma /path/to/magma --memgb 8     # about 3 minutes; checks the inputs only
bash start.sh --magma /path/to/magma --memgb 96        # the full run, detached
bash status.sh                                          # progress, memory, current log
```

- `stop.sh` stops this run only.
- `resume.sh --magma /path/to/magma --memgb 96` continues from the committed checkpoints. Keep the same Magma: a run is bound to the Magma version and the sources that started it.
- In stage 2 the cap is split between the main process and the stream worker, which gets a third of it, at most 64 GiB. The launcher requires the cap plus 8 GiB to be available, and advises 100 GiB of free disk.

## What to expect

About 150 CPU hours, single-threaded. Of these, about 83 h are the 15 tensor certificates of the height algebra in stage 1, which take from about 4 h for the first to about 7 h for the last. [README.md](README.md#log-and-running-time-of-the-original-run) has the breakdown and the final log of the original run.

Success is the line `G28_QC_DONE patch=U35 p=13 N=15 … good_disks=21 rational_points=8` in the stage-2 log, preceded by `G28_ADAPTIVE_CERTIFICATE verified=true`, `G28_QC_RESULT … success=true … remaining_candidates=0` and `MIXED15_PASS`.
