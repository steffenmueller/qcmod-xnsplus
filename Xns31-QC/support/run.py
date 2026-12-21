"""Process control, storage/memory monitoring and timing parsing. Python 3.6+."""
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import signal
import subprocess
import time


# Magma's uncaught errors start a line. QCMod also prints caught error text
# inside diagnostic lines (e.g. "EFR_BALANCE fallback=... Runtime error in
# assert"), which are not failures, so match only at the start of a line.
ERRORS = ("Runtime error", "User error", "Syntax error", "Internal error",
          "Fatal error", "System error", "System Error")
ERROR_LINE = re.compile(r"(?m)^(?:%s)" % "|".join(re.escape(word) for word in ERRORS))
EVENT = re.compile(
    r"^(EF_BENCH|EF_PROFILE) stage=(\S+) event=(start|end)"
    r"(?: cpu=([0-9.eE+-]+) wall=([0-9.eE+-]+))?\s*$")
WRAPPED_END = re.compile(
    r"(?m)^((?:EF_BENCH|EF_PROFILE) stage=\S+ event=end)"
    r"[ \t\r\n]+cpu=([0-9.eE+-]+)[ \t\r\n]+wall=([0-9.eE+-]+)[ \t]*$")
STAGE_LINE = re.compile(
    r"^G28_STAGE name=(\S+) cpu=(\S+) wall=(\S+) total_cpu=(\S+) "
    r"mem_now_MB=(\d+) mem_peak_MB=(\d+) ?(.*)$")
BALANCE_STEP = re.compile(
    r"^EF_PROFILE stage=v9_balance_step_(\d+) event=end cpu=(\S+) wall=(\S+)\s*$")
BALANCE_SUM = re.compile(r"^EFR_BALANCE step=(\d+) degree_sum=(\d+)")
BALANCE_PASS = re.compile(r"^EF_PROFILE stage=basis_balance_elimination event=start")


def sync_directory(directory):
    fd = os.open(str(directory), os.O_RDONLY)
    try:
        os.fsync(fd)
    finally:
        os.close(fd)


def atomic_json(path, value):
    path = Path(path)
    temporary = path.with_name(path.name + ".partial")
    with temporary.open("w") as stream:
        json.dump(value, stream, indent=2)
        stream.write("\n")
        stream.flush()
        os.fsync(stream.fileno())
    temporary.replace(path)
    sync_directory(path.parent)


def sha256(path):
    digest = hashlib.sha256()
    with Path(path).open("rb") as stream:
        for chunk in iter(lambda: stream.read(1024 * 1024), b""):
            digest.update(chunk)
    return digest.hexdigest()


def physical_memory_gib():
    try:
        return os.sysconf("SC_PAGE_SIZE") * os.sysconf("SC_PHYS_PAGES") / 1024**3
    except (AttributeError, ValueError, OSError):
        return None


def process_group_rss_mib(pgid):
    """Resident memory of every process in the group (the magma wrapper and
    magma.exe), from ps; None if ps fails."""
    try:
        result = subprocess.run(["ps", "-A", "-o", "pgid=", "-o", "rss="],
                                stdout=subprocess.PIPE, stderr=subprocess.DEVNULL,
                                universal_newlines=True, timeout=30)
    except (OSError, subprocess.SubprocessError):
        return None
    total = 0
    for line in result.stdout.splitlines():
        fields = line.split()
        if len(fields) == 2 and fields[0] == str(pgid) and fields[1].isdigit():
            total += int(fields[1])
    return round(total / 1024.0, 1)


def directory_bytes(directory):
    total = 0
    for path in Path(directory).rglob("*"):
        try:
            if path.is_file():
                total += path.stat().st_size
        except OSError:
            pass
    return total


def tail_text(path, size=65536):
    try:
        with Path(path).open("rb") as stream:
            stream.seek(0, os.SEEK_END)
            end = stream.tell()
            stream.seek(max(0, end - size))
            return stream.read().decode(errors="replace")
    except OSError:
        return ""


def _algebra_progress(text):
    """Describe observed log events, not process liveness or files on disk.

    Algebra completion, a caller's saved-stage message, a verified publication
    message, and restoration are deliberately separate. A truncated tail can
    omit any of them. Only the publication marker supplies durable evidence.
    """
    out = {}
    stages, substages, phases = [], [], []
    seen_stage = seen_substage = seen_phase = False
    warnings = []
    pending_commit = []
    pending_prefix = []
    restored_local = set()
    stage_event = re.compile(
        r"^(ALT2_ALGEBRA_STAGE|ALT2_STRUCTURED_INVERSE) "
        r"stage=(\S+) event=(start|end|deferred)(?=\s|$)")
    checkpoint_event = re.compile(
        r"^(ALT2_ALGEBRA_CHECKPOINT|ALT3_PADIC_CHECKPOINT|ALT4_ALGEBRA_CHECKPOINT) "
        r"stage=(\S+) event=(saved|restored)(?=\s|$)")
    phase_event = re.compile(
        r"^V7_PHASE (begin|end) part=(\S+) label=(\S+)(?=\s|$)")
    inverse_event = re.compile(
        r"^ALT3_INVERSE_(CONFIG|BACKEND) method=(structured|padic|native)(?=\s|$)")
    commit_event = re.compile(
        r"\AALT2_ALGEBRA_CHECKPOINT committed=(.+?)[ \t\r\n]+"
        r"verified=true[ \t]*\Z", re.S)
    prefix_event = re.compile(
        r"\A(?:C17|G19)_RECOVERY_PREFIX read=(.+?)[ \t\r\n]+write=(.+?)[ \t\r\n]+"
        r"old_files_read_only=(true|false)"
        r"(?:[ \t\r\n]+algebra_read=.+?[ \t\r\n]+"
        r"inverse_method=padic[ \t\r\n]+inverse_digits=300)?[ \t]*\Z", re.S)
    native_cache_event = re.compile(
        r"^EFR16_FAMILY_CHECKPOINT stage=(inputs|universal) "
        r"event=(saved|restored) verified=true[ \t]*$")

    def close(stack, name, label):
        if name in stack:
            index = len(stack) - 1 - stack[::-1].index(name)
            if index != len(stack) - 1:
                warnings.append(label + " ended before observed child end")
            del stack[index:]

    def record_commit(lines):
        match = commit_event.match("\n".join(lines))
        if match is None:
            return False
        path_text = match.group(1)
        wrapped = "\n" in path_text or "\r" in path_text
        out["last_durable_algebra_checkpoint"] = {
            "path": None if wrapped else path_text,
            "marker_path_text": path_text,
            "path_wrapped": wrapped,
            "evidence": "log_verified_commit_marker",
        }
        # The shared writer also commits Hecke and local-result checkpoints.
        # Keep the historical field and expose a correctly general alias.
        out["last_verified_checkpoint_commit"] = dict(out["last_durable_algebra_checkpoint"])
        return True

    def record_prefix(lines):
        marker = "\n".join(lines)
        match = prefix_event.match(marker)
        if match is None:
            return False
        read_prefix, write_prefix, readonly = match.groups()
        wrapped = any(c in read_prefix + write_prefix for c in "\r\n")
        out["recovery_checkpoint_namespace"] = {
            "read_prefix": None if wrapped else read_prefix,
            "write_prefix": None if wrapped else write_prefix,
            "old_files_read_only": readonly == "true",
            "isolated_reuse_namespace": (None if wrapped else
                                         write_prefix in (read_prefix + "_reuse_v1",
                                                          read_prefix + "_reuse_v1_padic300")),
            "prefix_wrapped": wrapped,
            "marker_text": marker,
            "evidence": "log_namespace_configuration_marker",
        }
        return True

    for line in text.splitlines():
        # Magma can wrap a long marker. Never guess whitespace in a wrapped
        # path; keep its raw text and withhold a usable filesystem path.
        if pending_commit:
            continuation = (line.startswith((" ", "\t")) or
                            line.startswith("verified="))
            if continuation and line.strip() and len(pending_commit) < 16:
                pending_commit.append(line)
                if record_commit(pending_commit) or "verified=" in line:
                    pending_commit = []
                continue
            pending_commit = []
        if line.startswith("ALT2_ALGEBRA_CHECKPOINT committed="):
            if not record_commit([line]) and " verified=" not in line:
                pending_commit = [line]
            continue
        if pending_prefix:
            continuation = (line.startswith((" ", "\t")) or
                            line.startswith(("write=", "old_files_read_only=", "algebra_read=",
                                             "inverse_method=", "inverse_digits=")))
            if continuation and line.strip() and len(pending_prefix) < 16:
                pending_prefix.append(line)
                if record_prefix(pending_prefix):
                    pending_prefix = []
                continue
            pending_prefix = []
        if line.startswith(("C17_RECOVERY_PREFIX read=", "G19_RECOVERY_PREFIX read=")):
            if not record_prefix([line]):
                pending_prefix = [line]
            continue

        match = stage_event.match(line)
        if match:
            family, stage, event = match.groups()
            out["last_algebra_event"] = line.strip()
            if family == "ALT2_ALGEBRA_STAGE":
                seen_stage = True
                if event == "start":
                    stages.append(stage)
                elif event == "end":
                    out["last_completed_algebra_stage"] = stage
                    close(stages, stage, "algebra stage " + stage)
                    if stage == "basis_inverse":
                        if out.get("active_inverse_backend"):
                            out["last_completed_inverse_backend"] = out["active_inverse_backend"]
                        out["active_inverse_backend"] = None
            else:
                seen_substage = True
                if event == "start":
                    substages.append(stage)
                elif event == "end":
                    out["last_completed_algebra_substage"] = stage
                    close(substages, stage, "structured substage " + stage)
                else:
                    out["last_deferred_algebra_substage"] = stage
                    close(substages, stage, "structured substage " + stage)
            continue

        match = checkpoint_event.match(line)
        if match:
            family, stage, event = match.groups()
            key = ("last_saved_algebra_stage" if event == "saved" else
                   "last_restored_algebra_stage")
            out[key] = {"stage": stage,
                        "backend": "padic" if family == "ALT3_PADIC_CHECKPOINT" else "exact",
                        "evidence": "log_stage_" + event + "_marker"}
            if family == "ALT4_ALGEBRA_CHECKPOINT":
                for name in ("index", "count"):
                    value = re.search(r"(?:^|\s)" + name + r"=([0-9]+)(?=\s|$)", line)
                    if value:
                        out[key][name] = int(value.group(1))
                out[key]["marker_family"] = family
            out["last_algebra_event"] = line.strip()
            if family == "ALT3_PADIC_CHECKPOINT" and stage == "complete":
                out["active_inverse_backend"] = None
                if event == "saved":
                    out["last_completed_inverse_backend"] = "padic"
            continue

        match = native_cache_event.match(line)
        if match:
            stage, event = match.groups()
            record = {"stage": stage, "event": event, "verified": True,
                      "path": None,
                      "evidence": "log_verified_native_cache_" + event + "_marker"}
            out["last_native_family_cache_event"] = line.strip()
            out["last_" + event + "_native_family_cache"] = record
            continue
        match = re.match(r"^C17_REUSE local_result correspondence=([1-9][0-9]*) "
                         r"restored=true[ \t]*$", line)
        if match:
            index = int(match.group(1))
            restored_local.add(index)
            out["last_restored_local_result"] = {
                "correspondence": index, "evidence": "log_local_result_restore_marker"}
            out["observed_restored_local_correspondences"] = sorted(restored_local)
            out["last_reuse_event"] = line.strip()
            continue
        if line in ("C17_REUSE h1_bundle reads=1 shared_quotient=true",
                    "C17_REUSE Hecke result restored with exact input identity",
                    "C17_REUSE construction_caches_released=true"):
            out["last_reuse_event"] = line
            continue
        if re.match(r"^ALT4_CYCLIC_SEARCH method=(modular|exact_fallback)(?=\s|$)", line):
            out["last_cyclic_search"] = line.strip()
            out["last_algebra_event"] = line.strip()
            continue

        match = inverse_event.match(line)
        if match:
            kind, method = match.groups()
            out["algebra_inverse_method"] = method
            out["last_inverse_" + kind.lower()] = line.strip()
            out["last_algebra_event"] = line.strip()
            if kind == "BACKEND":
                out["active_inverse_backend"] = method
            continue
        if re.match(r"^ALT2_PADIC_(?:INVERSE precision=\d+|GENERAL working_precision=\d+)(?=\s|$)", line):
            out["last_padic_inverse_progress"] = line.strip()
            out["last_algebra_event"] = line.strip()
            continue
        setup_result = re.match(r"^ALT2_HEIGHT_ALGEBRA enabled=(true|false)(?=\s|$)", line)
        if setup_result:
            out["last_algebra_setup_result"] = line.strip()
            if setup_result.group(1) == "true" and out.get("active_inverse_backend"):
                out["last_completed_inverse_backend"] = out["active_inverse_backend"]
            out["active_inverse_backend"] = None
            continue

        match = phase_event.match(line)
        if match:
            event, part, label = match.groups()
            name = part + "/" + label
            seen_phase = True
            if event == "begin":
                phases.append(name)
            else:
                out["last_completed_qc_phase"] = name
                close(phases, name, "QC phase " + name)
    if seen_stage:
        out["active_algebra_stage"] = stages[-1] if stages else None
    if seen_substage:
        out["active_algebra_substage"] = substages[-1] if substages else None
    if seen_phase:
        out["active_qc_phase"] = phases[-1] if phases else None
    if warnings:
        out["progress_marker_warnings"] = warnings
    return out


def last_progress(text):
    """Legacy EF/G28 fields plus separately evidenced algebra/QC progress."""
    out = {}
    for line in text.splitlines():
        if line.startswith("G28_STAGE name="):
            out["last_completed_stage"] = line.split()[1][5:]
        elif line.startswith(("EF_BENCH stage=", "EF_PROFILE stage=")):
            out["last_timing_event"] = line.strip()
        elif line.startswith("EFR9_HODGE_GEOMETRY rational_infinity="):
            out["rational_infinity"] = "rational_infinity=true" in line
        elif "G28_FAST_INFINITY_REQUIRED" in line:
            out["fast_infinity_gate"] = line.strip()
        match = BALANCE_STEP.match(line)
        if match:
            out["last_balance_step"] = int(match.group(1))
            out["last_balance_step_cpu"] = float(match.group(2))
        match = BALANCE_SUM.match(line)
        if match:
            out["last_balance_degree_sum"] = [int(match.group(1)), int(match.group(2))]
    out.update(_algebra_progress(text))
    return out


def terminate(proc):
    if proc.poll() is not None:
        return
    try:
        os.killpg(proc.pid, signal.SIGTERM)
        proc.wait(timeout=10)
    except subprocess.TimeoutExpired:
        os.killpg(proc.pid, signal.SIGKILL)
        proc.wait()
    except ProcessLookupError:
        proc.wait()


def safe_print(message):
    """Print to the launcher log; on a full disk that can fail too, and a
    monitoring message must never end the job."""
    try:
        print(message, flush=True)
    except OSError:
        pass


def wait_for_magma(proc, timeout, directories, pause_gib, resume_gib, report,
                   sample_seconds):
    """Wait for Magma. Pause it (SIGSTOP) below pause_gib free and resume at
    resume_gib. Sample the process group's RSS every sample_seconds.
    Monitoring is best effort: a failed disk query or state write is reported
    once and never ends the job; only the deadline or a signal does."""
    deadline = time.monotonic() + timeout
    paused = False
    paused_since = None
    paused_seconds = 0.0
    pause_count = 0
    peak_rss = 0.0
    next_sample = 0.0
    warned = False
    try:
        while proc.poll() is None:
            now = time.monotonic()
            if now >= deadline:
                raise subprocess.TimeoutExpired(proc.args, timeout)
            try:
                free_gib = min(shutil.disk_usage(str(path)).free
                               for path in set(directories)) / 1024**3
            except OSError:
                free_gib = None  # unknown: keep the current paused/running state
            if free_gib is not None and not paused and free_gib < pause_gib:
                os.killpg(proc.pid, signal.SIGSTOP)
                paused = True
                paused_since = now
                pause_count += 1
                safe_print("Magma paused for storage: {:.2f} GiB free; resumes at "
                           "{:.2f} GiB.".format(free_gib, resume_gib))
            elif free_gib is not None and paused and free_gib >= resume_gib:
                os.killpg(proc.pid, signal.SIGCONT)
                paused_seconds += now - paused_since
                paused_since = None
                paused = False
                safe_print("Magma resumed: {:.2f} GiB free.".format(free_gib))
            update = {
                "status": "paused_low_space" if paused else "running",
                "free_gib": None if free_gib is None else round(free_gib, 3),
                "pause_count": pause_count,
                "paused_wall_seconds": round(paused_seconds + (
                    now - paused_since if paused else 0), 3),
            }
            if now >= next_sample:
                rss = process_group_rss_mib(proc.pid)
                if rss is not None:
                    peak_rss = max(peak_rss, rss)
                    update["rss_mib"] = rss
                update["peak_rss_mib"] = peak_rss
                next_sample = now + sample_seconds
            try:
                report(update)
            except OSError as error:
                if not warned:
                    warned = True
                    safe_print("WARNING: state/monitor write failed ({}); Magma left {}."
                               .format(error, "paused" if paused else "running"))
            try:
                return proc.wait(timeout=min(5, max(0, deadline - time.monotonic())))
            except subprocess.TimeoutExpired:
                pass
        return proc.returncode
    finally:
        # A stopped child must be resumed so the caller's TERM can take effect.
        if paused:
            try:
                os.killpg(proc.pid, signal.SIGCONT)
            except ProcessLookupError:
                pass


def parse_events(output):
    """Parent timers include their children; preserve nesting, never sum both.
    A start without an end (an error caught inside the region) is reported
    and dropped, and its completed children move up to its parent.
    Returns rows, the still-open stages, and the problems found (or None)."""
    output = WRAPPED_END.sub(
        lambda match: "{} cpu={} wall={}".format(*match.groups()), output)
    stack, rows, problems = [], [], []      # stack entries: (kind, stage, node)
    parent_of, name_of, aborted = {}, {}, set()
    for line in output.splitlines():
        match = EVENT.match(line)
        if not match:
            if re.match(r"^(EF_BENCH|EF_PROFILE) stage=", line):
                problems.append("malformed timing event: " + line)
            continue
        kind, stage, event, cpu, wall = match.groups()
        if event == "start":
            if cpu is not None:
                problems.append("start event has end timings: " + line)
                continue
            node = len(name_of)
            name_of[node] = stage
            parent_of[node] = stack[-1][2] if stack else None
            stack.append((kind, stage, node))
            continue
        hits = [i for i, entry in enumerate(stack) if entry[:2] == (kind, stage)]
        if cpu is None or not hits:
            problems.append("unbalanced timing event: " + line)
            continue
        i = hits[-1]
        for _, inner, node in stack[i + 1:]:
            aborted.add(node)
            problems.append("no end event for " + inner + " (error caught inside it)")
        rows.append({"kind": kind, "stage": stage, "cpu_seconds": float(cpu),
                     "wall_seconds": float(wall), "node": stack[i][2]})
        del stack[i:]

    def live_parent(node):
        parent = parent_of[node]
        while parent is not None and parent in aborted:
            parent = parent_of[parent]
        return parent
    for row in rows:
        parent = live_parent(row.pop("node"))
        row["parent"] = name_of[parent] if parent is not None else ""
        depth = 0
        while parent is not None:
            depth += 1
            parent = live_parent(parent)
        row["depth"] = depth
    return rows, [stage for _, stage, _ in stack], "; ".join(problems) or None


def parse_stage_lines(output):
    rows = []
    for line in output.splitlines():
        match = STAGE_LINE.match(line)
        if match:
            name, cpu, wall, total, now, peak, notes = match.groups()
            rows.append({"stage": name, "cpu_seconds": float(cpu),
                         "wall_seconds": float(wall), "total_cpu_seconds": float(total),
                         "magma_mem_now_mib": int(now), "magma_mem_peak_mib": int(peak),
                         "notes": notes.strip()})
    return rows


def parse_balance_steps(output):
    """Every balancing step in log order. A v15 rerun with p-unit pivots
    (V15_BALANCE_RETRY) starts a new basis_balance_elimination timer and
    repeats step numbers, so rows carry a pass number."""
    rows, index, npass = [], {}, 0
    for line in output.splitlines():
        if BALANCE_PASS.match(line):
            npass += 1
            continue
        match = BALANCE_STEP.match(line)
        if match:
            row = {"pass": npass, "step": int(match.group(1)),
                   "cpu_seconds": float(match.group(2)),
                   "wall_seconds": float(match.group(3)), "degree_sum": ""}
            rows.append(row)
            index[(npass, row["step"])] = row
        match = BALANCE_SUM.match(line)
        if match and (npass, int(match.group(1))) in index:
            index[(npass, int(match.group(1)))]["degree_sum"] = int(match.group(2))
    return rows
