"""Run one owned Magma calculation with explicit budgets and durable evidence.

Clean runs and checkpoint replays require an explicit hashed allowlist. The
runner never restarts, resumes, changes precision, or substitutes arithmetic
inputs. A stopped stage is recorded as incomplete. UTC and monotonic elapsed
times are both retained, since the stopped N29 campaign exposed a discrepancy.
"""
from pathlib import Path
import argparse, datetime, hashlib, json, math, os, re, resource
import signal, subprocess, time, sys
import magma_runtime


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def stamp():
    return datetime.datetime.now(datetime.timezone.utc).isoformat()


def ps_seconds(value):
    days = 0
    if "-" in value:
        day, value = value.split("-")
        days = int(day)
    total = 0
    for part in value.split(":"):
        total = 60 * total + float(part)
    return 86400 * days + total


def run(args):
    script, source, out = map(lambda p: Path(p).resolve(),
                              (args.script, args.source, args.out))
    if out.exists():
        raise ValueError("Use a fresh output directory; evidence is never overwritten")
    allow = json.loads(Path(args.manifest).read_text()) if args.manifest else None
    if args.mode != "unit" and not allow:
        raise ValueError("Clean runs and labelled replays require a hashed allowlist")
    if allow:
        for name, expected in allow["files"].items():
            if digest(Path(name)) != expected:
                raise ValueError("Input/source hash mismatch: " + name)
        if str(script) not in allow["files"]:
            raise ValueError("The executed script must appear in the allowlist")
    frozen = {str(p): digest(p) for p in sorted(source.rglob("*.m"))}
    if allow and args.mode != "unit":
        if allow.get("mode") != args.mode:
            raise ValueError("The allowlist must identify this clean/replay mode")
        if any(allow["files"].get(p) != h for p, h in frozen.items()):
            raise ValueError("Every executed QC source file needs a matching allowlist hash")
        if args.mode in {"clean", "geometry"} and allow.get("arithmetic_checkpoint_files"):
            raise ValueError("Fresh QC/geometry pilots cannot import arithmetic checkpoints")
        if args.mode == "clean":
            local = allow.get("local_height_source", {})
            path = local.get("path", "")
            if Path(path).name != "LocalHeights_nsplus.m" or path not in allow["files"]:
                raise ValueError("A clean QC run requires the pinned LocalHeights_nsplus.m source")
    out.mkdir(parents=True)

    def save(name, value):
        target = out / name
        tmp = out / (name + ".tmp")
        tmp.write_text(json.dumps(value, indent=2))
        tmp.replace(target)

    save("source_manifest.json", frozen)
    save("input_manifest.json", allow or {"mode": "unit", "script": str(script),
                                         "sha256": digest(script)})
    policy = json.loads(Path(args.policy).read_text()) if args.policy else {}
    executable, env = magma_runtime.command()

    def limits():
        magma_runtime.limits(args.cpu)

    utc_start, mono_start, started = time.time(), time.monotonic(), stamp()
    reason = None
    peak = 0
    stages = {}
    offset = 0
    with (out / "magma.log").open("w") as log:
        child = subprocess.Popen([executable, "-b", str(script)],
                                 cwd=source, env=env, stdout=log,
                                 stderr=subprocess.STDOUT, preexec_fn=limits,
                                 start_new_session=True)
        caff = None
        if sys.platform == "darwin" and Path("/usr/bin/caffeinate").is_file():
            try:
                caff = subprocess.Popen(["/usr/bin/caffeinate", "-i", "-s", "-w", str(child.pid)],
                                        stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL)
            except OSError:
                pass
        save("process.json", {"pid": child.pid, "caffeinate_pid": caff.pid if caff else None,
                              "started_at": started, "mode": args.mode,
                              "unlimited": args.unlimited,
                              "cpu_limit": None if not math.isfinite(args.cpu) else args.cpu,
                              "utc_wall_limit": None if not math.isfinite(args.wall) else args.wall,
                              "rss_gb_limit": None if not math.isfinite(args.rss_gb) else args.rss_gb,
                              "stage_cpu_limit": args.stage_cpu, "policy": policy})
        while True:
            pid, status, usage = os.wait4(child.pid, os.WNOHANG)
            if pid:
                break
            raw = subprocess.run(["ps", "-p", str(child.pid), "-o", "time=,rss="],
                                 capture_output=True, text=True).stdout.split()
            cpu, rss = (ps_seconds(raw[0]), int(raw[1]) * 1024) if raw else (0, 0)
            peak = max(peak, rss)
            with (out / "magma.log").open() as reader:
                reader.seek(offset)
                lines = reader.readlines()
                offset = reader.tell()
            for line in lines:
                match = re.search(r"(?:EF_PROFILE|EFR_LATTICE) stage=(\S+).*", line)
                if not match:
                    continue
                stage = match[1]
                if "event=start" in line:
                    stages[stage] = (cpu, time.time())
                elif "event=end" in line or "cpu=" in line:
                    stages.pop(stage, None)
            # Persistent low-overhead evidence: ps is already sampled above.
            # Keep both clocks and open routine names for later memory analysis.
            with (out / "resource_samples.jsonl").open("a") as samples:
                samples.write(json.dumps({"checked_at": stamp(),
                    "monotonic_elapsed_seconds": time.monotonic()-mono_start,
                    "cpu_seconds": cpu, "rss_bytes": rss,
                    "open_stages": list(stages)})+"\n")
            if reason is None:
                if (out / "STOP_REQUEST").exists():
                    reason = "stopped_by_user"
                elif cpu >= args.cpu:
                    reason = "cpu_budget"
                elif time.time() - utc_start >= args.wall:
                    reason = "utc_wall_budget"
                elif rss > args.rss_gb * 1e9:
                    reason = "resident_memory_budget"
                else:
                    for stage, (stage_cpu, stage_wall) in stages.items():
                        cap = policy.get(stage, args.stage_cpu)
                        if cap > 0 and cpu - stage_cpu > cap:
                            reason = "stage_cpu_budget:" + stage
                            break
                if reason:
                    # Signal only the process group owned by this launch.
                    try:
                        os.killpg(child.pid, signal.SIGTERM)
                    except ProcessLookupError:
                        pass  # The child exited between the sample and signal.
            save("progress.json", {"checked_at": stamp(), "status": "running",
                                   "cpu_seconds": cpu, "rss_bytes": rss,
                                   "open_stages": list(stages), "stop_reason": reason})
            time.sleep(0.25)
    code = os.waitstatus_to_exitcode(status)
    child.returncode = code
    text = (out / "magma.log").read_text(errors="replace")
    # A short calculation may exit between polls. Rebuild open stages from
    # the final complete log so a passed calculation cannot retain stale timers.
    final_stages = {}
    for line in text.splitlines():
        match = re.search(r"(?:EF_PROFILE|EFR_LATTICE) stage=(\S+).*", line)
        if match:
            stage = match[1]
            if "event=start" in line:
                final_stages[stage] = True
            elif "event=end" in line or "cpu=" in line:
                final_stages.pop(stage, None)
    # The optional balancing optimization catches its own certificate failure
    # and returns the original integral bases. Preserve that diagnostic, but
    # do not confuse it with an uncaught native error in the calculation.
    handled_balance = [line for line in text.splitlines()
                       if line.startswith("EFR_BALANCE fallback=original_bases reason=balance_certificate_unavailable")]
    error_text = "\n".join(line for line in text.splitlines() if line not in handled_balance)
    fatal = bool(re.search(r"BENCH_ERROR|Runtime error|Assertion failed|User error|syntax error",
                          error_text, re.IGNORECASE))
    source_ok = all(Path(p).is_file() and digest(Path(p)) == h for p, h in frozen.items())
    input_ok = not allow or all(Path(p).is_file() and digest(Path(p)) == h
                               for p, h in allow["files"].items())
    passed = code == 0 and args.marker in text and not fatal and reason is None and source_ok and input_ok
    if code == -signal.SIGXCPU and reason is None:
        reason = "os_cpu_budget"
    result = {"mode": args.mode, "passed": passed, "exit_code": code, "unlimited": args.unlimited,
              "stop_reason": reason, "started_at": started, "ended_at": stamp(),
              "utc_elapsed_seconds": time.time() - utc_start,
              "monotonic_elapsed_seconds": time.monotonic() - mono_start,
              "process_cpu_seconds": usage.ru_utime + usage.ru_stime,
              "peak_rss_bytes": usage.ru_maxrss * (1 if sys.platform == "darwin" else 1024), "sampled_peak_rss_bytes": peak,
              "source_unchanged": source_ok, "input_unchanged": input_ok,
              "open_stages_at_stop": list(final_stages),
              "fatal_marker_seen": fatal, "handled_balancing_fallbacks": handled_balance,
              "script": str(script), "marker": args.marker}
    save("result.json", result)
    save("progress.json", result)
    if caff is not None:
        try:
            caff.wait(timeout=5)
        except subprocess.TimeoutExpired:
            caff.terminate()
            caff.wait(timeout=5)
    print(json.dumps(result))
    return 0 if passed else 1


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    for name in ("script", "source", "out"):
        parser.add_argument("--" + name, required=True)
    parser.add_argument("--mode", choices=("unit", "replay", "geometry", "clean"), default="unit")
    parser.add_argument("--manifest")
    parser.add_argument("--policy")
    parser.add_argument("--marker", default="TEST_PASS")
    parser.add_argument("--cpu", type=float, default=180)
    parser.add_argument("--wall", type=float, default=240)
    parser.add_argument("--stage-cpu", type=float, default=60)
    parser.add_argument("--rss-gb", type=float, default=12)
    parser.add_argument("--unlimited", action="store_true", help="No imposed CPU, wall, stage or RSS budget; explicit stop requests still work")
    arguments = parser.parse_args()
    if arguments.unlimited:
        arguments.cpu = arguments.wall = arguments.rss_gb = math.inf
        arguments.stage_cpu = 0
        if arguments.policy:
            policy = json.loads(Path(arguments.policy).read_text())
            if any(value > 0 for value in policy.values()):
                parser.error("Positive stage policies conflict with --unlimited")
    if min(arguments.cpu, arguments.wall, arguments.rss_gb) <= 0:
        parser.error("CPU, wall and memory budgets must be positive")
    raise SystemExit(run(arguments))
