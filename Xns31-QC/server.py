"""X_ns^+(31) p=13 unipatch U35 (16,35): evidence, preflight, bases, setup and the
two QC stages (qc40 at N=40 up to the precision switch, qc at working precision 15
from it), from empty checkpoints. Python 3.6+, Linux/macOS."""
import argparse
import csv
import datetime
import fcntl
import json
import os
from pathlib import Path
import re
import resource
import shutil
import signal
import subprocess
import sys
import time
import uuid

ROOT = Path(__file__).resolve().parent
sys.path.insert(0, str(ROOT / "support"))
import run as support
from run import atomic_json

WORK = ROOT / "work"
PHASES = ("bases", "setup", "qc40", "qc")
MARKERS = {"preflight": "G28_PREFLIGHT_PASS", "bases": "G28_BASES_DONE",
           "setup": "G28_SETUP_DONE", "qc40": "G28_QC40_DONE", "qc": "G28_QC_DONE",
           "evidence_geometry": "XNS31_P13_COVER_PASS",
           "evidence_points": "XNS31_P13_POINTS_PASS",
           "evidence_height": "XNS31_P13_HEIGHT_PASS",
           "evidence_rank": "XNS31_RANK_PASS"}
# Further markers a phase log must contain (Magma can exit 0 after an error).
REQUIRED = {"preflight": ("G28_MODEL_PASS ", "G28_HEIGHT_INPUT_PASS "),
            "bases": ("G28_BALANCED_CHECKPOINT_PASS",),
            "setup": ("G28_FAST_INFINITY_PASS ", "G28_REQUIRED_CHECKPOINTS_PASS"),
            "qc40": ("HECKE_MINPOLY_CERTIFICATE ", "G28_PRECISION_SWITCH_STOP "),
            "qc": ("MIXED15_START ", "HECKE_MINPOLY_CERTIFICATE ", "MIXED15_BOUND ", "MIXED15_PASS source_N=40 working_N=15 ",
                   "G28_ADAPTIVE_CERTIFICATE verified=true ", "G28_QC_RESULT ")}
# Checkpoints a completed phase must leave behind, and a resume must still find.
OUTPUTS = {"bases": ("model_balanced_bases",),
           "setup": ("cohomology_static", "h1_bundle", "h1_setup", "h1_ambient_basis",
                     "setup_cpm", "setup_ready"),
           "qc40": ("qc_data", "qc_frob_basis_images", "qc_hecke_result_v1",
                    "qc_precision_correspondences_v1"),
           "qc": ("qc15_adaptive_height_decision", "qc15_qc_zeroes", "qc15_patch_result")}
EVIDENCE = (
    ("evidence_geometry", "geometry", "verify_cover.m", 7200),
    ("evidence_points", "geometry", "verify_points.m", 1800),
    ("evidence_height", "height", "verify_height.m", 1800),
    ("evidence_rank", "rank", "verify_rank.m", 1800),
)
FAILURES = ("G28_BASES_ERROR", "G28_PROBE_ERROR", "G28_SETUP_ERROR", "G28_QC_ERROR",
            "G28_VERSION_MISMATCH")
VERSION = re.compile(r"(?m)^G28_MAGMA_VERSION=(\d+\.\d+\.\d+)\s*$")
# curve -> (prime, label). u35 is the real run; n19test is the small X_ns^+(19)
# model (genus 8) that runs every phase through the full QC in minutes.
CURVES = {"u35": (13, "Xns31_U35_p13"), "n19test": (7, "Xns19_allCM_p7")}


# Hard ceiling; the 80%-of-physical and MemAvailable guards below also apply.
MEMGB_MAX = 512
# Advisory only: estimated checkpoint volume, see README.md.
ADVISED_FREE_GIB = 100


def now():
    return datetime.datetime.now(datetime.timezone.utc).isoformat()


def verify_sources():
    entries = {}
    for line in (ROOT / "SOURCE_SHA256SUMS").read_text().splitlines():
        expected, name = line.split("  ", 1)
        path = (ROOT / name).resolve()
        if ROOT not in path.parents:
            raise ValueError("Unsafe source path: " + name)
        actual = support.sha256(path)
        if actual != expected:
            raise ValueError("Source checksum mismatch: " + name)
        entries[name] = actual
    required = {"server.py", "support/run.py", "QCMod/proof_assembly/qc_modular.m",
                "QCMod/g28/initialize.m", "QCMod/g28/algebra_check.m", "QCMod/g28/bases_body.m",
                "QCMod/g28/setup_body.m", "QCMod/g28/qc40_body.m", "QCMod/g28/qc_body.m",
                "QCMod/g28/check_model.m",
                "driver/preflight.m", "driver/bases_u35.m", "driver/setup_u35.m",
                "driver/qc40_u35.m", "driver/qc_u35.m", "model/patch.m", "model/points.m", "model/algebra.m",
                "model/zero_away.m", "evidence/geometry/verify_cover.m",
                "evidence/geometry/verify_points.m", "evidence/height/verify_height.m",
                "evidence/height/prepared_exact.m", "evidence/rank/verify_rank.m"}
    if not required <= set(entries):
        raise ValueError("Incomplete source manifest")
    unlisted = sorted(f.relative_to(ROOT).as_posix() for name in ("QCMod", "driver", "model", "evidence")
                      for f in (ROOT / name).rglob("*.m")
                      if f.relative_to(ROOT).as_posix() not in entries and "provenance" not in f.parts)
    if unlisted:
        raise ValueError("Magma sources missing from SOURCE_SHA256SUMS: " + ", ".join(unlisted))
    for runtime, evidence in (
            ("model/patch.m", "evidence/geometry/models/patch.m"),
            ("model/points.m", "evidence/geometry/models/points.m"),
            ("model/algebra.m", "evidence/geometry/models/algebra.m"),
            ("QCMod/g28/algebra_check.m", "evidence/geometry/algebra_check.m"),
            ("model/zero_away.m", "evidence/height/prepared_exact.m")):
        if (ROOT / runtime).read_bytes() != (ROOT / evidence).read_bytes():
            raise ValueError("Runtime input differs from checked evidence: " + runtime)
    print("PASS: {} frozen runtime files match their hashes.".format(len(entries)),
          flush=True)
    return entries


def state_path():
    return WORK / "runtime_state.json"


def phase_record(phase):
    return WORK / "phases" / (phase + ".json")


def checkpoint_dir():
    return WORK / "checkpoints"


def assert_fresh_or_resume(args, sources, version=None):
    binding_path = WORK / "binding.json"
    if args.action == "start":
        if binding_path.exists() or any(checkpoint_dir().iterdir()):
            raise ValueError("Fresh start refused: this copy has run state. "
                             "Use resume.sh or extract a separate clean copy.")
    elif args.action == "resume":
        if not binding_path.is_file():
            raise ValueError("No bundle-owned run to resume; use start.sh.")
        binding = json.loads(binding_path.read_text())
        if (binding["sources"] != sources or binding["curve"] != args.curve or
                binding["N"] != args.N or binding.get("working_N") != 15 or binding["schema"] != 1):
            raise ValueError("Source/configuration mismatch; resume refused.")
        if version is not None and version != binding["magma_version"]:
            raise ValueError("Magma version changed; binary resume refused.")
        if (WORK / "completed.json").exists():
            done = json.loads((WORK / "completed.json").read_text())
            if PHASES.index(done["stop_after"]) >= PHASES.index(args.stop_after):
                raise ValueError("This run already completed through {}; use a separate "
                                 "clean copy.".format(done["stop_after"]))


def magma_command(args, phase, version, directory):
    # Relative paths: Magma runs in driver/, and the bundle path may contain spaces.
    relative = os.path.relpath(str(directory), str(ROOT / "driver"))
    prefix = os.path.relpath(str(checkpoint_dir() / args.curve), str(ROOT / "driver"))
    script = ("preflight.m" if phase == "preflight"
              else "{}_{}.m".format(phase, args.curve))
    return [args.magma, "-b", "Phase:=" + phase,
            "CheckpointPrefix:=" + ("" if phase == "preflight" else prefix),
            "TimingFile:=" + relative + "/qcmod_timings.tsv",
            "Label:=" + CURVES[args.curve][1] + "_" + phase,
            "MemGB:=" + str(args.memgb), "N:=" + str(args.N), "Stop:=" + ("full" if phase in ("qc40", "qc") else "symplectic"),
            "SaveStatic:=true",
            "ExpectedMagmaVersion:=" + version, script]


def execute_magma(args, phase, directory, version, report):
    evidence = next((row for row in EVIDENCE if row[0] == phase), None)
    if evidence:
        _, source_name, script, limit = evidence
        working = directory / phase
        working.mkdir()
        source = ROOT / "evidence" / source_name
        for original in source.rglob("*.m"):
            if "provenance" in original.relative_to(source).parts:
                continue
            target = working / original.relative_to(source)
            target.parent.mkdir(parents=True, exist_ok=True)
            shutil.copy2(str(original), str(target))
        (working / "bounded_verifier.m").write_text(
            'SetNthreads(1); SetMemoryLimit(2*2^30); load "{}";\n'.format(script))
        command = [args.magma, "-b", "Phase:=" + phase, "bounded_verifier.m"]
        wall_limit = min(args.timeout, limit)
    else:
        working = ROOT / "driver"
        command = magma_command(args, phase, version, directory)
        wall_limit = min(args.timeout, 7200) if phase == "preflight" else args.timeout
    log = directory / (phase + ".log")
    env = os.environ.copy()
    if phase == "qc":
        for kind in ("data", "frob_basis_images"):
            source = checkpoint_dir() / (args.curve + "_qc_" + kind + ".bin")
            if not source.is_file() or not source.stat().st_size:
                raise ValueError("Stage 2 (qc) needs the stage-1 checkpoint " + str(source))
        if args.memgb < 2:
            raise ValueError("Streaming QC needs memory for the main and worker processes.")
        worker_gb = min(64, max(1, args.memgb // 3))
        main_gb = args.memgb - worker_gb
        command[command.index("MemGB:=" + str(args.memgb))] = "MemGB:=" + str(main_gb)
        env.update(QC_STREAM_MAGMA=args.magma, QC_STREAM_VERSION=version,
                   QC_STREAM_WORKER_GB=str(worker_gb))
        print("Streaming QC memory caps (GiB): main {}, worker {}".format(main_gb, worker_gb),
              flush=True)
    command_info = {"argv": command, "cwd": str(working)}
    if phase == "qc":
        command_info.update(main_gib=main_gb, worker_gib=worker_gb)
    atomic_json(directory / (phase + "_command.json"), command_info)
    started = time.monotonic()
    started_utc = now()
    usage_before = resource.getrusage(resource.RUSAGE_CHILDREN)
    returncode = None
    try:
        with log.open("x") as stream:
            proc = subprocess.Popen(command, cwd=str(working), env=env,
                                    stdin=subprocess.DEVNULL, stdout=stream,
                                    stderr=subprocess.STDOUT, start_new_session=True)
            try:
                print("{}: Magma PID {}; log {}".format(phase, proc.pid, log), flush=True)
                report({"magma_pid": proc.pid, "magma_phase": phase, "log": str(log),
                        "phase_started_utc": started_utc})
                returncode = support.wait_for_magma(
                    proc, wall_limit,
                    [WORK], args.pause_below_gib, args.resume_at_gib, report,
                    args.sample_seconds)
            except BaseException:
                support.terminate(proc)
                returncode = proc.returncode
                raise
    finally:
        wall = time.monotonic() - started
        usage_after = resource.getrusage(resource.RUSAGE_CHILDREN)
        output = log.read_text(errors="replace") if log.exists() else ""
        errors = sorted(set(support.ERROR_LINE.findall(output))) + [
            word for word in FAILURES if word in output]
        missing = [m.strip() for m in REQUIRED.get(phase, ())
                   if not re.search(r"(?m)^" + re.escape(m), output)]
        errors += ["missing marker " + m for m in missing]
        completed = returncode == 0 and MARKERS[phase] in output and not errors
        totals = re.search(r"(?m)^" + MARKERS[phase] +
                           r"[^\n]*total_cpu=([\d.]+) total_wall=([\d.]+)", output)
        attempt = {"phase": phase, "action": args.action, "curve": args.curve, "N": args.N,
                   "p": CURVES[args.curve][0], "threads": 1,
                   "magma_version": version, "driver_completed": completed,
                   "returncode": returncode, "started_utc": started_utc,
                   "finished_utc": now(), "wall_seconds": wall,
                   "launcher_children_cpu_seconds": max(0.0,
                       usage_after.ru_utime + usage_after.ru_stime -
                       usage_before.ru_utime - usage_before.ru_stime),
                   "cpu_scope": "Magma and launcher monitoring subprocesses; observed after wait",
                   "log": str(log), "errors": errors}
        if totals:
            attempt["magma_total_cpu_seconds"] = float(totals.group(1))
            attempt["magma_total_wall_seconds"] = float(totals.group(2))
        if phase == "qc":
            attempt.update(source_N=40, working_N=15)
        atomic_json(directory / (phase + "_attempt.json"), attempt)
    if not completed:
        if "MAGMAPASSFILE" in output:
            raise ValueError("Magma licence startup failed. Use the site's magma "
                             "wrapper, not the raw magma.exe; see " + str(log))
        hint = ""
        if re.search(r"(?i)memory limit|out of memory", output):
            hint = " Magma hit its memory limit (--memgb {}).".format(args.memgb)
        raise ValueError("{} did not complete cleanly (exit {}, errors {}).{} See {}"
                         .format(phase, returncode, errors, hint, log))
    return output, wall


def write_tsv(path, rows, fields):
    with path.open("w", newline="") as stream:
        writer = csv.DictWriter(stream, delimiter="\t", fieldnames=fields,
                                extrasaction="ignore")
        writer.writeheader()
        writer.writerows(rows)


def collect_timings(directory, phases):
    """Flat stage table, nested timing table and balancing steps of every
    phase log in this run directory. Partial logs are parsed too."""
    nested, stages, steps, problems = [], [], [], {}
    for phase in phases:
        log = directory / (phase + ".log")
        if not log.is_file():
            continue
        output = log.read_text(errors="replace")
        rows, active, error = support.parse_events(output)
        for row in rows:
            row["phase"] = phase
        nested += rows
        if active or error:
            problems[phase] = {"unfinished_stages": active, "parse_error": error}
        for row in support.parse_stage_lines(output):
            row["phase"] = phase
            stages.append(row)
        for row in support.parse_balance_steps(output):
            row["phase"] = phase
            steps.append(row)
    write_tsv(directory / "timings.tsv", nested,
              ("phase", "kind", "stage", "cpu_seconds", "wall_seconds", "depth", "parent"))
    write_tsv(directory / "stages.tsv", stages,
              ("phase", "stage", "cpu_seconds", "wall_seconds", "total_cpu_seconds",
               "magma_mem_now_mib", "magma_mem_peak_mib", "notes"))
    write_tsv(directory / "balance_steps.tsv", steps,
              ("phase", "pass", "step", "cpu_seconds", "wall_seconds", "degree_sum"))
    return {"stages": stages, "timing_problems": problems,
            "balance_steps": len(steps)}


def bases_results(output):
    result = {}
    for name in ("W0", "W0^-1", "Winf"):
        match = re.search(r"(?m)^G28_BASES " + re.escape(name) + r": (.*)$", output)
        if match:
            result[name] = {k: int(v) for k, v in re.findall(r"(\w+)=(\d+)", match.group(1))}
    match = re.search(r"(?m)^G28_INTEGRAL_AT_P p=(\d+) integral=(true|false) method=(\S+)", output)
    if match:
        result["integral_at_p"] = match.group(2) == "true"
        result["bases_method"] = match.group(3)
    return result


def phase_outputs(args, phase):
    return [checkpoint_dir() / "{}_{}.bin".format(args.curve, name) for name in OUTPUTS[phase]]


def check_outputs(args, phase):
    missing = [str(p) for p in phase_outputs(args, phase)
               if not p.is_file() or p.stat().st_size == 0]
    if missing:
        raise ValueError("Missing {} checkpoint(s): {}".format(phase, ", ".join(missing)))


def setup_results(output):
    result = {}
    match = re.search(r"(?m)^EFR_BALANCE certified=true poles=(\[[^\]]*\]) steps=(\d+)", output)
    fallback = re.search(r"(?m)^EFR_BALANCE fallback.*$", output)
    if fallback:
        # v15 can certify and then discard the balanced bases (e.g. when their
        # checkpoint write fails); the fallback line is then the outcome.
        result["balancing"] = {"certified": False, "line": fallback.group(0),
                               "certified_then_discarded": match is not None}
    elif match:
        result["balancing"] = {"certified": True, "poles": match.group(1),
                               "steps": int(match.group(2))}
    match = re.search(r"(?m)^EFR9_HODGE_GEOMETRY rational_infinity=(true|false)", output)
    if match:
        result["rational_infinity"] = match.group(1) == "true"
    match = re.search(r"(?m)^G28_SYMPLECTIC standard=(true|false) integral=(true|false)", output)
    if match:
        result["symplectic_basis"] = {"standard": match.group(1) == "true",
                                      "integral": match.group(2) == "true"}
    match = re.search(r"(?m)^G28_SETUP_DONE g=(\d+) total_cpu=(\S+) total_wall=(\S+) "
                      r"mem_peak_MB=(\d+)", output)
    if match:
        result["genus"] = int(match.group(1))
        result["magma_total_cpu_seconds"] = float(match.group(2))
        result["magma_peak_mib"] = int(match.group(4))
    result["restored"] = sorted(set(re.findall(
        r"(?m)^(?:EFR_PREPARATION restored=(\w+)|G28_RESTORED stage=(\w+))", output)))
    result["restored"] = sorted({a or b for a, b in result["restored"]})
    return result


def earlier_balancing(current_directory):
    """After a resume that restored the bases or the static record, the
    balancing line is in the setup.log of the attempt that balanced. Run
    directories start with a UTC stamp, so reverse lexical order is newest first."""
    for log in sorted((WORK / "runs").glob("*/setup.log"), reverse=True):
        if log.parent == current_directory:
            continue
        found = setup_results(log.read_text(errors="replace")).get("balancing")
        if found:
            found["from_log"] = str(log)
            return found
    return None


def worker(args):
    sources = verify_sources()
    WORK.mkdir(exist_ok=True)
    if WORK.resolve().parent != ROOT:
        raise ValueError("work must remain inside this bundle")
    checkpoint_dir().mkdir(exist_ok=True)
    (WORK / "phases").mkdir(exist_ok=True)
    if checkpoint_dir().resolve().parent != WORK:
        raise ValueError("Checkpoint directory must not be a symlink")
    with (WORK / "run.lock").open("a+") as lock:
        try:
            fcntl.flock(lock.fileno(), fcntl.LOCK_EX | fcntl.LOCK_NB)
        except BlockingIOError:
            raise ValueError("Another operation owns this bundle's run lock.")
        if args.action != "preflight":
            assert_fresh_or_resume(args, sources)
        stamp = datetime.datetime.now(datetime.timezone.utc).strftime("%Y%m%d_%H%M%S")
        directory = WORK / "runs" / (stamp + "_" + str(os.getpid()))
        directory.mkdir(parents=True)
        started = time.monotonic()
        state = {"status": "preparing", "source_N": 40, "working_N": 15, "launcher_pid": os.getpid(),
                 "worker_token": args.worker_token, "run_directory": str(directory),
                 "started_utc": now(), "action": args.action, "curve": args.curve,
                 "stop_after": args.stop_after, "memgb": args.memgb,
                 "checkpoint_prefix": str(checkpoint_dir() / args.curve)}
        monitor = directory / "monitor.tsv"
        monitor.write_text("utc\telapsed_wall_seconds\tphase\tstatus\tfree_gib\trss_mib\t"
                           "peak_rss_mib\tcheckpoint_bytes\tlast_completed_stage\t"
                           "last_balance_step\n")
        last_row = [0.0]

        def report(update):
            state.update(update)
            if "pause_count" in update:
                state.setdefault("pauses_by_phase", {})[state.get("magma_phase", "")] = {
                    "count": update["pause_count"],
                    "wall_seconds": update["paused_wall_seconds"]}
            state["updated_utc"] = now()
            state["elapsed_wall_seconds"] = round(time.monotonic() - started, 3)
            if "peak_rss_mib" in update:
                state["run_peak_rss_mib"] = max(state.get("run_peak_rss_mib", 0),
                                                update["peak_rss_mib"])
            atomic_json(state_path(), state)
            atomic_json(directory / "runtime_state.json", state)
            if time.monotonic() - last_row[0] >= args.monitor_seconds or "magma_pid" in update \
                    or update.get("status") in ("complete", "failed"):
                last_row[0] = time.monotonic()
                progress = support.last_progress(support.tail_text(state["log"])) \
                    if state.get("log") else {}
                state["checkpoint_bytes"] = support.directory_bytes(checkpoint_dir())
                with monitor.open("a") as stream:
                    stream.write("\t".join(str(v) for v in (
                        state["updated_utc"], state["elapsed_wall_seconds"],
                        state.get("magma_phase", ""), state["status"],
                        state.get("free_gib", ""), state.get("rss_mib", ""),
                        state.get("run_peak_rss_mib", ""), state["checkpoint_bytes"],
                        progress.get("last_completed_stage", ""),
                        progress.get("last_balance_step", ""))) + "\n")

        report({})
        print("Run directory: " + str(directory), flush=True)
        free_gib = shutil.disk_usage(str(WORK)).free / 1024.0**3
        print("Free space: {:.1f} GiB{}".format(free_gib, "" if free_gib >= ADVISED_FREE_GIB or
              args.curve != "u35" else " (advised for the full run: {} GiB)".format(
                  ADVISED_FREE_GIB)), flush=True)
        summary = {"success": False, "source_N": 40, "working_N": 15, "action": args.action, "curve": args.curve,
                   "p": CURVES[args.curve][0], "N": args.N, "stop_after": args.stop_after,
                   "memgb": args.memgb, "started_utc": state["started_utc"],
                   "resumed": args.action == "resume", "phases": {},
                   "scope": ("Full QC patch attempt through G28_QC_DONE. " if args.stop_after == "qc"
                             else "Setup only through the symplectic basis. ") +
                            "A resumed attempt reuses checkpoints and is not a cold timing."}
        ran = []
        exitcode = 1
        try:
            for evidence_phase, _, _, _ in EVIDENCE:
                ran.append(evidence_phase)
                execute_magma(args, evidence_phase, directory, "unbound", report)
                summary["phases"][evidence_phase] = json.loads(
                    (directory / (evidence_phase + "_attempt.json")).read_text())
            ran.append("preflight")
            output, wall = execute_magma(args, "preflight", directory, "unbound", report)
            matches = VERSION.findall(output)
            if len(matches) != 1:
                raise ValueError("Missing/ambiguous Magma version in preflight.")
            version = matches[0]
            summary["magma_version"] = version
            summary["phases"]["preflight"] = json.loads(
                (directory / "preflight_attempt.json").read_text())
            if args.action != "preflight":
                assert_fresh_or_resume(args, sources, version)
                if args.action == "start":
                    atomic_json(WORK / "binding.json", {
                        "schema": 1, "sources": sources, "curve": args.curve,
                        "p": CURVES[args.curve][0], "N": args.N, "working_N": 15, "magma_version": version,
                        "seed": 1, "threads": 1, "created_utc": now(),
                        "first_run_directory": str(directory)})
                for phase in PHASES[:PHASES.index(args.stop_after) + 1]:
                    if phase_record(phase).is_file():
                        done = json.loads(phase_record(phase).read_text())
                        check_outputs(args, phase)
                        print("{}: already complete in {}; skipped.".format(
                            phase, done["run_directory"]), flush=True)
                        summary["phases"][phase] = {"skipped": True,
                                                    "completed_in": done["run_directory"]}
                        continue
                    ran.append(phase)
                    output, wall = execute_magma(args, phase, directory, version, report)
                    result = (bases_results(output) if phase == "bases" else
                              setup_results(output) if phase == "setup" else
                              {"completed": True})
                    pauses = state.get("pauses_by_phase", {}).get(phase, {})
                    result.update(json.loads((directory / (phase + "_attempt.json")).read_text()))
                    result.update({"wall_seconds": round(wall, 3),
                                   "peak_rss_mib": state.get("peak_rss_mib"),
                                   "storage_pause_count": pauses.get("count", 0),
                                   "storage_paused_wall_seconds": pauses.get("wall_seconds", 0),
                                   "run_directory": str(directory), "finished_utc": now()})
                    check_outputs(args, phase)
                    if phase == "setup" and "balancing" not in result:
                        found = earlier_balancing(directory)
                        if found:
                            result["balancing"] = found
                        elif "balanced_bases" in result.get("restored", []):
                            # balanced_bases is written only after a certified balancing.
                            result["balancing"] = {"certified": True,
                                                   "source": "restored balanced_bases"}
                    atomic_json(phase_record(phase), result)
                    summary["phases"][phase] = result
            if verify_sources() != sources:
                raise ValueError("Runtime source set changed during execution.")
            summary["source_hashes_unchanged"] = True
            summary["success"] = True
            exitcode = 0
        except KeyboardInterrupt:
            summary["error"] = "Interrupted; completed phases and checkpoints are retained."
            exitcode = 130
        except Exception as error:
            summary["error"] = "{}: {}".format(type(error).__name__, error)
        finally:
            try:
                summary["timings"] = collect_timings(directory, ran)
            except Exception as error:
                summary["timings"] = {"error": "{}: {}".format(type(error).__name__, error)}
            summary["phase_attempts"] = {p: json.loads((directory / (p + "_attempt.json")).read_text())
                                         for p in ran if (directory / (p + "_attempt.json")).exists()}
            summary["finished_utc"] = now()
            summary["total_wall_seconds"] = time.monotonic() - started
            summary["peak_rss_mib"] = state.get("run_peak_rss_mib")
            pauses = state.get("pauses_by_phase", {})
            summary["storage_pauses_by_phase"] = pauses
            summary["storage_pause_count"] = sum(v["count"] for v in pauses.values())
            summary["storage_paused_wall_seconds"] = round(
                sum(v["wall_seconds"] for v in pauses.values()), 3)
            for target, value in ((directory / "summary.json", summary),
                                  (WORK / "completed.json", summary)):
                if target.name == "completed.json" and not (
                        summary["success"] and args.action != "preflight"):
                    continue
                try:
                    atomic_json(target, value)
                except OSError as error:
                    print("WARNING: cannot write {}: {}".format(target, error), flush=True)
            try:
                report({"status": "complete" if summary["success"] else "failed",
                        "magma_pid": None, "success": summary["success"],
                        "error": summary.get("error")})
            except OSError as error:
                print("WARNING: cannot write the final state: {}".format(error), flush=True)
        print(("PASS" if summary["success"] else "FAIL") + ": " + str(directory / "summary.json"),
              flush=True)
        if "error" in summary:
            print(summary["error"], flush=True)
        for row in summary["timings"].get("stages", []):
            print("  {phase:8s} {stage:28s} {cpu_seconds:>12.1f} CPU s {wall_seconds:>12.1f} "
                  "wall s  Magma peak {magma_mem_peak_mib} MiB".format(**row), flush=True)
        return exitcode


def detached(args, argv):
    WORK.mkdir(exist_ok=True)
    directory = WORK / "launches" / (
        datetime.datetime.now(datetime.timezone.utc).strftime("%Y%m%d_%H%M%S")
        + "_" + str(os.getpid()))
    directory.mkdir(parents=True)
    token = uuid.uuid4().hex
    # argparse keeps the last --magma: pass the path resolved in this directory.
    command = [sys.executable, str(ROOT / "server.py")] + argv + [
        "--magma", args.magma, "--foreground", "--worker-token", token]
    with (directory / "launcher.log").open("x") as output:
        proc = subprocess.Popen(command, cwd=str(ROOT), stdin=subprocess.DEVNULL,
                                stdout=output, stderr=subprocess.STDOUT,
                                start_new_session=True)
    atomic_json(directory / "launch.json", {
        "pid": proc.pid, "worker_token": token, "command": command, "started_utc": now()})
    print("Background launcher PID: {} (preflight follows in its log).".format(proc.pid))
    print("Launcher log: " + str(directory / "launcher.log"))
    print("Use bash status.sh to check progress.")
    return 0


def status_or_stop(action):
    if not state_path().exists():
        raise ValueError("No recorded run in this bundle.")
    state = json.loads(state_path().read_text())
    if action == "status":
        print(json.dumps(state, indent=2))
        with (WORK / "run.lock").open("a+") as lock:
            try:
                fcntl.flock(lock.fileno(), fcntl.LOCK_EX | fcntl.LOCK_NB)
                print("Run lock: idle (no active worker).")
            except BlockingIOError:
                print("Run lock: held by an active worker.")
        if state.get("log"):
            progress = support.last_progress(support.tail_text(state["log"]))
            for key in sorted(progress):
                print("{}: {}".format(key, progress[key]))
        for phase in PHASES:
            if phase_record(phase).is_file():
                print("{}: complete ({})".format(phase, phase_record(phase)))
        return 0
    pid, token = state["launcher_pid"], state.get("worker_token")
    if state["status"] in ("complete", "failed"):
        raise ValueError("Recorded run has already stopped.")
    if not token:
        raise ValueError("No scoped worker token; stop manually from its foreground terminal.")
    result = subprocess.run(["ps", "-p", str(pid), "-o", "uid=", "-o", "args="],
                            stdout=subprocess.PIPE, stderr=subprocess.PIPE,
                            universal_newlines=True)
    fields = result.stdout.strip().split(None, 1)
    expected = str(ROOT / "server.py")
    if (len(fields) != 2 or fields[0] != str(os.getuid()) or
            expected not in fields[1] or "--worker-token " + token not in fields[1]):
        raise ValueError("PID ownership/command/token check failed; no signal sent.")
    os.kill(pid, signal.SIGTERM)
    print("Requested graceful stop of this bundle only, launcher PID {}.".format(pid))
    print("Completed phases and checkpoints remain in work/. Check status.sh before resume.")
    return 0


def default_memgb():
    """96 GiB when the host guards allow it. The N=29 runs stopped at 32 and
    64 GiB, so nothing smaller is chosen silently on a host whose memory can
    be measured."""
    physical, available = support.physical_memory_gib(), available_memory_gib()
    if physical is None or available is None:
        return min(32, max(1, int(physical * 0.8 / 2))) if physical else 32
    return 96


def available_memory_gib():
    """Linux MemAvailable includes reclaimable cache, unlike MemFree."""
    try:
        for line in Path("/proc/meminfo").read_text().splitlines():
            if line.startswith("MemAvailable:"):
                fields = line.split()
                if len(fields) == 3 and fields[2] == "kB":
                    return int(fields[1]) / 1024.0**2
    except (OSError, ValueError):
        pass
    return None


def validate_memory_limit(memgb, physical_gib, available_gib=None):
    """The cap is not a reservation; leave at least 20% of physical RAM free.
    Operators must separately inspect available RAM before choosing a large cap.
    """
    if not 1 <= memgb <= MEMGB_MAX:
        raise ValueError("Require 1 <= memgb <= {}.".format(MEMGB_MAX))
    if physical_gib is None:
        if memgb > 32:
            raise ValueError("Cannot determine physical RAM; caps above 32 GiB refused.")
    elif memgb > 0.8 * physical_gib:
        raise ValueError("Requested {} GiB exceeds 80% of physical RAM ({:.2f} GiB). "
                         "Choose a lower cap after checking free -h.".format(memgb, physical_gib))
    if available_gib is None:
        if memgb > 32:
            raise ValueError("Cannot determine MemAvailable; caps above 32 GiB refused.")
    elif available_gib < memgb + 8:
        raise ValueError("Requested {} GiB requires at least {} GiB MemAvailable "
                         "(including an 8 GiB reserve); currently {:.2f} GiB. "
                         "Wait for capacity or choose a lower cap after checking free -h."
                         .format(memgb, memgb + 8, available_gib))


def main(argv=None):
    argv = list(sys.argv[1:] if argv is None else argv)
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("action", choices=("preflight", "start", "resume", "status", "stop"))
    parser.add_argument("--magma", default=os.environ.get("MAGMA", "magma"))
    parser.add_argument("--stop-after", choices=PHASES, default="qc",
                        help="Last phase to run (default qc; setup prepares the QC data only)")
    parser.add_argument("--memgb", type=int, default=None,
                        help="Magma memory cap in GiB (default 96 where memory can be measured; "
                             "at most 80%% of physical RAM and MemAvailable-8). Check free -h first.")
    parser.add_argument("--timeout", type=int, default=180 * 86400,
                        help="Wall limit per phase attempt in seconds (default 180 days)")
    parser.add_argument("--pause-below-gib", type=float, default=1.0)
    parser.add_argument("--resume-at-gib", type=float, default=8.0)
    parser.add_argument("--sample-seconds", type=float, default=10.0,
                        help="RSS sampling interval (default 10 s)")
    parser.add_argument("--monitor-seconds", type=float, default=60.0,
                        help="monitor.tsv row interval (default 60 s)")
    parser.add_argument("--N", type=int, default=40, help=argparse.SUPPRESS)
    parser.add_argument("--curve", choices=sorted(CURVES), default="u35", help=argparse.SUPPRESS)
    parser.add_argument("--foreground", action="store_true")
    parser.add_argument("--worker-token", default="", help=argparse.SUPPRESS)
    args = parser.parse_args(argv)
    if args.N != 40:
        parser.error("The run works at N=40 up to the precision switch and at 15 after it. Leave --N unset.")
    if args.action in ("status", "stop"):
        return status_or_stop(args.action)
    if args.memgb is None:
        args.memgb = default_memgb()
    if (args.timeout <= 0 or not 1 <= args.memgb <= MEMGB_MAX or args.sample_seconds <= 0 or
            not 1 <= args.pause_below_gib < args.resume_at_gib < float("inf")):
        parser.error("Require positive timeout/sampling, 1 <= memgb <= {} and "
                     "1 <= pause threshold < resume threshold.".format(MEMGB_MAX))
    try:
        validate_memory_limit(args.memgb, support.physical_memory_gib(), available_memory_gib())
    except ValueError as error:
        parser.error(str(error))
    resolved = shutil.which(args.magma)
    if not resolved:
        parser.error("Magma startup wrapper not found: " + args.magma)
    args.magma = os.path.abspath(resolved)
    if args.action != "preflight" and not args.foreground:
        verify_sources()
        return detached(args, argv)

    def interrupted(signum, frame):
        # Ignore repeats, so a second stop cannot interrupt the cleanup.
        signal.signal(signal.SIGTERM, signal.SIG_IGN)
        signal.signal(signal.SIGINT, signal.SIG_IGN)
        raise KeyboardInterrupt()
    signal.signal(signal.SIGTERM, interrupted)
    signal.signal(signal.SIGINT, interrupted)
    return worker(args)


if __name__ == "__main__":
    try:
        sys.exit(main())
    except (ValueError, OSError) as error:
        print("ERROR: " + str(error), file=sys.stderr)
        sys.exit(1)
