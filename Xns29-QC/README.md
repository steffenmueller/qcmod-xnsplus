# Quadratic Chabauty on the two patches of X_ns⁺(29)

This folder runs the C17(−3,−4) and G19b1652 patches at p = 13 and working precision 40. Both use the same [QCMod engine](QCMod) and [15 annihilating polynomials](QCMod/g24/zero_away.m). Each patch has its own equation, rational points and driver. [C17 inputs](C17/driver/model.m) · [G19 inputs](G19/driver/model.m)

## Run a patch

Use Linux or macOS, Bash, Python 3.6 or later and a licensed Magma installation. The runs used **Magma V2.29-7**, one thread per patch. Set `MAGMA` to the executable if `magma` is outside your PATH. From this folder, check both patch inputs and the engine:

```bash
bash C17/run.sh --check
bash G19/run.sh --check
```

To run from empty checkpoints or continue saved work, choose the command for your patch:

```bash
bash C17/run.sh --memgb 96
bash G19/run.sh --memgb 96
```

The launcher runs in the foreground and prints the log location. The memory limit is in GiB per process. The earlier runs had already written about 44 GiB of checkpoints on C17 and 55 GiB on G19 before completion. Allow room for the checkpoints to grow. We estimate about 93 elapsed hours for C17 and 170 for G19 from empty checkpoints.

The phases are preflight, integral-basis probe, cohomology setup and QC. Use `--through probe` or `--through setup` to stop at one of those boundaries. Rerunning the same command with the same Magma version reuses completed work. Each patch stores its state, logs and checkpoints in its own `work/` directory. To continue saved work, retain the entire patch-local `work/`, including `run.json`.

## Expected result

The final QC log reports the adaptive height-pairing certificate, the recovered points and the `G24_QC_DONE` line. The driver writes and reads back `work/checkpoints/g24_qc_patch_result.bin` before reporting success.

The final Magma logs of the runs are included: [C17/qc_C17_p13.log](C17/qc_C17_p13.log) (total CPU 92990 s, wall 93734 s) and [G19/qc_G19_p13.log](G19/qc_G19_p13.log) (total CPU 185206 s, wall 186621 s). Both are the QC phase on Magma V2.29-7 at p = 13 and working precision 40, resuming the Hodge correspondences from checkpoints; each ends with `C17_ADAPTIVE_CERTIFICATE` or `G19_ADAPTIVE_CERTIFICATE` `verified=true`, the `G24_QC_RESULT` with `remaining_candidates=0` and the `G24_QC_DONE` line. These runs predate the Hecke operator certificate below, so the logs contain no `HECKE_MINPOLY_CERTIFICATE` line; that check was done afterwards with the read-only probe on the saved Hecke checkpoints. In both logs the wall-clock stamps of the `V7_PHASE` lines are given relative to the first one.

| | C17 | G19 |
|---|---:|---:|
| Good rational residue disks | 14 | 16 |
| Nonbase rational points per fitting correspondence | 6 | 4 |
| Correspondences used to fit the rank-27 pairing | 1–5 | 1–7 |
| Whole correspondence withheld for validation | 6 | 8 |
| Certified digits of the QC functions | 26 | 25 |
| Remaining candidates | 0 | 0 |

## Hecke operator certificate

The away-from-13 local heights were computed for polynomials in the modular-symbols Hecke operator T₁₃, whose minimal polynomial is `Xns29T13MinimalPolynomial` in [zero_away.m](QCMod/g24/zero_away.m). The engine recognises its own T₁₃ from Frobenius. Both drivers now pass that minimal polynomial as `hecke_minimal_polynomial`, and the engine stops with an error unless the recognised operator satisfies it modulo 13 to the certified correspondence precision. The log line is `HECKE_MINPOLY_CERTIFICATE ... pass=true`.

A completed or interrupted run can be certified without rerunning it. From the patch's `driver` directory, point the read-only probe at the saved Hecke result:

```bash
cd C17/driver
magma -b HeckeCheckpoint:=../work/checkpoints/g24_qc_hecke_result_v1.bin ../../QCMod/g24/probe_hecke_minpoly.m
```

The runs saved theirs as `g24_reuse_v1_padic300_hecke_result_v1.bin` (C17) and either `g24_reuse_v1_padic300_splitbound_v1_hecke_result_v1.bin` or `g24_reuse_v1_padic300_hecke_result_v1.bin` (G19) under their `work/checkpoints`; any absolute path works. The probe checks the file's checksum, equation, prime, Hecke prime and polynomials against the patch inputs, then prints `XNS29_HECKE_MINPOLY_PROBE_PASS`. Because the drivers changed, a `work/` directory bound to the earlier sources cannot be resumed by `run.sh`; use the probe on its checkpoints instead.

The shared engine is a later version of the engine in `../Code/QCMod`. It includes Steffen Müller's precision analysis and a checkpoint replay fix. The underlying quadratic Chabauty algorithms are due to Jennifer Balakrishnan, Netan Dogra, Steffen Müller, Jan Tuitman and Jan Vonk. [Upstream QCMod](https://github.com/steffenmueller/QCMod)
