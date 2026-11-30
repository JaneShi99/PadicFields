#!/usr/bin/env python3
"""usage: scripts/guarded_build.py THREADS TARGET...

`lake build TARGET...` with `LEAN_NUM_THREADS=THREADS`, inside the capped slice of
`scripts/run_capped.sh`, with a guard on the memory of the machine.

The build runs in a session of its own. Every 5 s the script looks at the Lean processes of
that session and at the memory that is available; if less than 4000 MB is available it stops
that session, and nothing else. Memory of a process is the part that is not backed by a file
(RssAnon): a file that imports Mathlib shows 6.6 GB resident for the mapped library alone.

It writes, in `.lake/guarded_build/` (which git ignores):

    build.log       the output of the build
    build_mem.log   for each module, the largest memory seen

and prints one line: seconds, the exit status of the build, whether it was stopped, the largest
number of Lean processes, the largest memory of all and of one, the least memory available.
Exit code 0 if the build succeeded, 3 if it was stopped for memory, 1 otherwise.

For example, `python3 scripts/guarded_build.py 2 Enumeration`. A build that is stopped keeps
the files that are done."""
import os
import signal
import subprocess
import sys
import time

HERE = os.path.dirname(os.path.abspath(__file__))
REPO = os.path.dirname(HERE)
LOGS = os.path.join(REPO, ".lake", "guarded_build")
MIN_AVAILABLE_MB = 4000

if len(sys.argv) < 3:
    sys.exit(__doc__)
threads, targets = sys.argv[1], sys.argv[2:]
os.makedirs(LOGS, exist_ok=True)
log = open(os.path.join(LOGS, "build.log"), "w")
t0 = time.time()
proc = subprocess.Popen([os.path.join(HERE, "run_capped.sh"), "lake", "build"] + targets, cwd=REPO,
                        stdout=log, stderr=subprocess.STDOUT,
                        env=dict(os.environ, LEAN_NUM_THREADS=threads), start_new_session=True)


def lean_processes():
    """(module file, anonymous memory in MB) of the Lean processes of this build."""
    out = subprocess.run(["ps", "-o", "pid=,comm=", "--sid", str(proc.pid)], capture_output=True,
                         text=True).stdout
    res = []
    for line in out.splitlines():
        f = line.split()
        if f[1:] != ["lean"]:
            continue
        try:
            anon = next(int(x.split()[1]) // 1024 for x in open("/proc/%s/status" % f[0])
                        if x.startswith("RssAnon"))
            args = open("/proc/%s/cmdline" % f[0]).read().split("\0")
        except (OSError, StopIteration):
            continue
        src = next((a for a in args if a.endswith(".lean")), "?")
        res.append((os.path.relpath(src, REPO) if src.startswith("/") else src, anon))
    return res


maxn = maxsum = maxone = 0
minav, killed, peak = 10 ** 9, 0, {}
while proc.poll() is None:
    ps = lean_processes()
    for src, anon in ps:
        peak[src] = max(peak.get(src, 0), anon)
    rss = [a for _, a in ps]
    av = int(next(x for x in open("/proc/meminfo") if x.startswith("MemAvailable")).split()[1]) // 1024
    maxn, maxsum, maxone = max(maxn, len(rss)), max(maxsum, sum(rss)), max([maxone] + rss)
    minav = min(minav, av)
    if av < MIN_AVAILABLE_MB:
        os.killpg(proc.pid, signal.SIGKILL)
        killed = 1
        break
    time.sleep(5)
st = proc.wait()
with open(os.path.join(LOGS, "build_mem.log"), "w") as out:
    for src, anon in sorted(peak.items(), key=lambda x: -x[1]):
        out.write("%6d MB  %s\n" % (anon, src))
print("seconds=%d status=%d killed=%d max_lean_processes=%d max_total_anon_MB=%d "
      "max_single_anon_MB=%d min_available_MB=%d"
      % (time.time() - t0, st, killed, maxn, maxsum, maxone, minav))
sys.exit(3 if killed else (0 if st == 0 else 1))
