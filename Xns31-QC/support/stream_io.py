"""File integrity and synchronous child process for the U35 stream backend."""
import fcntl
import hashlib
import os
from pathlib import Path
import stat
import subprocess
import sys

MAGIC = b"\nU35-stream-sha256-v1:"
FOOTER = len(MAGIC) + 65


def require(condition, message):
    if not condition:
        raise ValueError(message)


def digest(path, sealed=False):
    require(stat.S_ISREG(path.lstat().st_mode), "expected regular file: " + str(path))
    with path.open("rb") as stream:
        size = os.fstat(stream.fileno()).st_size
        remaining = size - (FOOTER if sealed else 0)
        require(remaining > 0, "truncated " + str(path))
        h = hashlib.sha256()
        while remaining:
            block = stream.read(min(remaining, 4 << 20))
            require(block, "short read " + str(path))
            h.update(block)
            remaining -= len(block)
        value = h.hexdigest()
        if sealed:
            require(stream.read() == MAGIC + value.encode() + b"\n",
                    "checksum mismatch " + str(path))
        return value


def publish(path, temp):
    require(temp.parent == path.parent and temp.name.startswith(path.name + ".partial."),
            "invalid temporary name")
    value = digest(temp)
    with temp.open("ab") as stream:
        stream.write(MAGIC + value.encode() + b"\n")
        stream.flush()
        os.fsync(stream.fileno())
    if path.name.endswith("_progress.bin"):
        os.replace(str(temp), str(path))
    else:
        os.link(str(temp), str(path))
        temp.unlink()
    fd = os.open(str(path.parent), os.O_RDONLY)
    try:
        os.fsync(fd)
    finally:
        os.close(fd)
    return value


def worker(job, expected):
    require(digest(job, True) == expected, "wrong job digest")
    exe = os.environ["QC_STREAM_MAGMA"]
    cap = int(os.environ["QC_STREAM_WORKER_GB"])
    require(cap > 0, "no worker memory budget")
    log = job.with_suffix(".log")
    with job.with_suffix(".lock").open("a") as lock, log.open("ab") as output:
        fcntl.flock(lock.fileno(), fcntl.LOCK_EX | fcntl.LOCK_NB)
        start = output.tell()
        cmd = [exe, "-b", "Phase:=stream", "Job:=" + str(job), "Digest:=" + expected,
               "ExpectedMagmaVersion:=" + os.environ["QC_STREAM_VERSION"],
               "MemGB:=" + str(cap), "stream_worker.m"]
        # Inherit the main run's process group for stop.sh and RSS accounting.
        completed = subprocess.run(cmd, stdin=subprocess.DEVNULL, stdout=output,
                                   stderr=subprocess.STDOUT)
        with log.open("rb") as read:
            read.seek(start)
            tail = read.read().decode("utf-8", errors="replace")
        require(completed.returncode == 0 and
                "STREAM_WORKER_DONE sha256=" + expected in tail.splitlines(),
                "worker failed, see " + str(log))
    return "OK"


def main(action, name, *args):
    path = Path(name)
    if action == "context":
        path.parent.mkdir(exist_ok=True)
        h = hashlib.sha256()
        for source in [Path("../SOURCE_SHA256SUMS"), Path(args[0] + "_data.bin"),
                       Path(args[0] + "_frob_basis_images.bin")]:
            h.update(digest(source).encode())
        return h.hexdigest()
    if action == "verify":
        return digest(path, True) if os.path.lexists(str(path)) else "MISSING"
    if action == "publish":
        return publish(path, Path(args[0]))
    if action == "worker":
        return worker(path, args[0])
    raise ValueError("unknown stream action")


if __name__ == "__main__":
    print(main(*sys.argv[1:]))
