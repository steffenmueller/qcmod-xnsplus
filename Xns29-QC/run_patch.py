#!/usr/bin/env python3
"""Run one Xns+(29) patch with Magma, recording each successful phase."""
import argparse
import fcntl
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import signal
import subprocess
import sys
import tempfile
from datetime import datetime

ROOT = Path(__file__).resolve().parent
MODELS = {"C17": "C17m3m4", "G19": "G19"}
SCRIPTS = {
    "preflight": "../../QCMod/g24/preflight.m",
    "probe": "../../QCMod/g24/probe.m",
    "setup": "../../QCMod/g24/setup.m",
    "qc": "qc_fresh.m",
}
ERROR = re.compile(r"^(?:(?:Runtime|User|Syntax|Internal|Fatal|System) error\b|Assertion failed\b|G24_\w+_ERROR\b)", re.I)


def patch_digest(patch):
    """Bind binary checkpoints to the complete Magma source and model inputs."""
    digest = hashlib.sha256()
    for folder in (ROOT / "QCMod", patch / "driver"):
        for p in sorted(folder.rglob("*.m")):
            digest.update(p.relative_to(ROOT).as_posix().encode() + b"\0")
            digest.update(hashlib.sha256(p.read_bytes()).digest())
    return digest.hexdigest()


def write_json(path, value):
    temp = path.with_suffix(".tmp")
    temp.write_text(json.dumps(value, indent=2, sort_keys=True) + "\n")
    temp.replace(path)


def read_phase_log(path, phase, patch):
    """Magma can exit zero after an error, so require the driver's success lines."""
    model = MODELS[patch]
    required = {
        "preflight": ["G24_MODEL_PASS patch=" + model + " ", "G24_HEIGHT_INPUT_PASS", "G24_PREFLIGHT_PASS"],
        "probe": ["G24_RAW_CHECKPOINT_PASS", "G24_PROBE_DONE "],
        "setup": ["G24_REQUIRED_CHECKPOINTS_PASS", "G24_PILOT_DONE g=24 "],
        "qc": [patch + "_ADAPTIVE_CERTIFICATE verified=true ", "G24_QC_RESULT patch=" + model + " success=true ",
               "G24_QC_DONE patch=" + model + " p=13 N=40 "],
    }[phase]
    found = set()
    version = None
    with path.open(errors="replace") as lines:
        for line in lines:
            if ERROR.match(line):
                raise ValueError("Magma reported {} (see {})".format(line.strip()[:180], path))
            m = re.fullmatch(r"G24_MAGMA_VERSION=(\d+\.\d+\.\d+)\s*", line)
            if m:
                version = m.group(1)
            found.update(marker for marker in required if line.startswith(marker))
    if set(required) != found or not version:
        raise ValueError("Incomplete {} log {}. Missing: {}".format(
            phase, path, ", ".join(sorted(set(required) - found)) or "Magma version"))
    return version


def run_phase(patch, phase, args, magma, logs, version, lock):
    log = logs / (phase + ".log")
    timing = os.path.relpath(str(logs / "timings.tsv"), str(patch / "driver"))
    command = [magma, "-b", "Phase:=" + phase, "N:=40", "SaveStatic:=true",
               "Stop:=" + ("full" if phase == "qc" else "symplectic"),
               "MemGB:=" + str(args.memgb), "Label:=" + patch.name + "_" + phase,
               "ExpectedMagmaVersion:=" + version, "TimingFile:=" + timing,
               "CheckpointPrefix:=" + ("" if phase == "preflight" else "../work/checkpoints/g24"),
               SCRIPTS[phase]]
    print("{} {}: {}".format(patch.name, phase, log), flush=True)
    with log.open("xb") as out:
        proc = subprocess.Popen(command, cwd=str(patch / "driver"), stdin=subprocess.DEVNULL,
                                stdout=out, stderr=subprocess.STDOUT, start_new_session=True,
                                pass_fds=(lock.fileno(),))
        try:
            rc = proc.wait()
        except BaseException:
            try:
                os.killpg(proc.pid, signal.SIGTERM)
                proc.wait(timeout=15)
            except ProcessLookupError:
                pass
            except subprocess.TimeoutExpired:
                os.killpg(proc.pid, signal.SIGKILL)
                proc.wait()
            raise
    if rc:
        raise ValueError("Magma exited with code {}. See {}".format(rc, log))
    return read_phase_log(log, phase, patch.name)


def run(patch, args, magma, lock):
    work = patch / "work"
    checkpoints = work / "checkpoints"
    checkpoints.mkdir(exist_ok=True)
    state_file = work / "run.json"
    state = json.loads(state_file.read_text()) if state_file.exists() else None
    digest = patch_digest(patch)
    if state is None and any(checkpoints.iterdir()):
        raise ValueError("Unbound checkpoints in {}. Use a clean checkout for a new run.".format(checkpoints))
    if state is not None:
        binding = state["source_sha256"]
        compatible = binding == digest
        if state["patch"] != patch.name or not compatible:
            raise ValueError("The patch inputs changed since this run began. Use the original sources to resume.")
    logs_dir = work / "logs"
    logs_dir.mkdir(exist_ok=True)
    logs = Path(tempfile.mkdtemp(prefix=datetime.utcnow().strftime("%Y%m%dT%H%M%SZ-"), dir=str(logs_dir)))
    version = run_phase(patch, "preflight", args, magma, logs,
                        state["magma_version"] if state else "unbound", lock)
    print("Preflight passed on Magma " + version, flush=True)
    if args.check:
        return
    if state is None:
        state = {"patch": patch.name, "magma_version": version, "source_sha256": digest, "completed": {}}
        write_json(state_file, state)
    for phase in ("probe", "setup", "qc"):
        if phase in state["completed"]:
            saved = state["completed"][phase]
            for name in saved["outputs"]:
                if not (checkpoints / name).is_file() or (checkpoints / name).stat().st_size == 0:
                    raise ValueError("Missing completed {} output: {}".format(phase, checkpoints / name))
            print("Completed {}: {}".format(phase, saved["log"]), flush=True)
        else:
            run_phase(patch, phase, args, magma, logs, version, lock)
            names = {
                "probe": ["g24_model_raw_bases.bin"],
                "setup": ["g24_cohomology_static.bin", "g24_h1_bundle.bin", "g24_h1_setup.bin",
                          "g24_h1_ambient_basis.bin", "g24_pilot_ready.bin", "g24_pilot_cpm.bin"],
                "qc": ["g24_qc_adaptive_height_decision.bin", "g24_qc_qc_zeroes.bin",
                       "g24_qc_patch_result.bin"],
            }[phase]
            for name in names:
                if not (checkpoints / name).is_file() or not (checkpoints / name).stat().st_size:
                    raise ValueError("Missing {} output: {}".format(phase, checkpoints / name))
            state["completed"][phase] = {"log": str((logs / (phase + ".log")).relative_to(patch)), "outputs": names}
            write_json(state_file, state)
            print("{} {} passed.".format(patch.name, phase), flush=True)
        if phase == "qc":
            print("Patch result: {}".format(checkpoints / "g24_qc_patch_result.bin"), flush=True)
        if args.through == phase:
            break


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("patch", choices=sorted(MODELS))
    stop = parser.add_mutually_exclusive_group()
    stop.add_argument("--check", action="store_true", help="run only the model and engine preflight")
    stop.add_argument("--through", choices=("probe", "setup", "qc"), default="qc", help="last phase (default qc)")
    parser.add_argument("--memgb", type=int, default=os.environ.get("MAGMA_MEM_GB", "96"),
                        help="Magma ceiling in GiB (default MAGMA_MEM_GB or 96)")
    args = parser.parse_args()
    if args.memgb <= 0:
        parser.error("--memgb must be positive")
    magma = shutil.which(os.environ.get("MAGMA", "magma"))
    if not magma:
        parser.error("set MAGMA to a licensed Magma executable, or place magma on PATH")
    patch = ROOT / args.patch
    work = patch / "work"
    work.mkdir(exist_ok=True)
    with (work / "run.lock").open("a+b") as lock:
        try:
            fcntl.flock(lock, fcntl.LOCK_EX | fcntl.LOCK_NB)
        except BlockingIOError:
            raise ValueError("Another process holds the run lock for " + args.patch)
        run(patch, args, os.path.abspath(magma), lock)


if __name__ == "__main__":
    def interrupt(signum, frame):
        raise KeyboardInterrupt
    signal.signal(signal.SIGTERM, interrupt)
    signal.signal(signal.SIGHUP, interrupt)
    try:
        main()
    except (OSError, ValueError, KeyError) as exc:
        sys.exit(str(exc))
    except KeyboardInterrupt:
        sys.exit("Interrupted. Run the same command to continue from completed checkpoints.")
