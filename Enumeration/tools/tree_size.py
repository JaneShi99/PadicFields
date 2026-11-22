#!/usr/bin/env python3
"""Count the nodes of the trees of a wild class, before any of it is generated.

    python3 Enumeration/tools/tree_size.py P E F [--cache DIR] [--sample K] [--budget B]
                                           [--timeout S]

For the class of the extensions of Q_P with ramification index E and residue degree F in the
LMFDB, the script runs the checker as compiled code (`Enumeration/SplitPlan.lean`) and prints
the number of fields, the number of nodes of their trees and the time the count took. The
number of nodes is the size of the kernel's work.

With `--sample K` it also plans K fields (the largest, and others spread over the sizes), has
the kernel check their pieces in a scratch file under a memory guard, and prints the kernel's
time per node and its peak memory, the cost of the check of the trie (once for the class), and
the size of the plans as text. From these it estimates the kernel time and the size of the
whole class.

Nothing is written to the library, and nothing here is trusted by Lean.
"""
import argparse
import os
import signal
import subprocess
import sys
import tempfile
import time

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import gen_pairs  # noqa: E402
from gen_case import prepare_class as prepare_tot  # noqa: E402
from gen_rel import GR, lean, prepare_class as prepare_rel  # noqa: E402
from split import REPO, run_planner, run_sizes, check_lines, trie_def  # noqa: E402


def load(p, e, f):
    """The class as Lean text: (data, base, twists, sigma, c, fuel, automorphism counts)."""
    if f == 1:
        rows = gen_pairs.sql("SELECT p, n, e, f, c, aut, new_label, eisen FROM lf_fields "
                             "WHERE p=%d AND n=%d AND e=%d AND f=1 ORDER BY c, new_label" % (p, e, e))
        rows.sort(key=lambda r: (r["c"], r["new_label"]))
        rows, polys, c, fuel, dig, Ds = prepare_tot(p, e, rows)
        base = "natBase %d %d" % (p, c)
        data = ["def listed : List (List Nat) := %s" % lean(polys),
                "def ws : List Nat := %s" % lean([r["aut"] for r in rows])]
        data += trie_def("Nat", [lean(q) for q in polys], dig, Ds, e * c)
        return data, base, "[id]", "Nat", c, fuel, [r["aut"] for r in rows]
    rows = gen_pairs.sql("SELECT p, n, e, f, c, aut, new_label, unram, eisen FROM lf_fields "
                         "WHERE p=%d AND n=%d AND e=%d AND f=%d ORDER BY c, new_label" % (p, e * f, e, f))
    rows.sort(key=lambda r: (r["c"], r["new_label"]))
    rows, nu, polys, c, fuel, Ds, dig = prepare_rel(p, e, f, rows)
    conjs = [list(reversed(s)) for s in GR(p, c, nu).conjugates()]
    base = "grBase %d %d nu" % (p, c)
    data = ["def nu : List Nat := %s" % lean([nu[i] for i in range(f - 1, -1, -1)]),
            "def conjs : List (List Nat) := %s" % lean(conjs),
            "def listed : List (List (List Nat)) := %s" % lean(polys),
            "def ws : List Nat := %s" % lean([r["aut"] for r in rows])]
    data += trie_def("List Nat", [lean(q) for q in polys], dig, Ds, e * c)
    return data, base, "(conjs.map (twist (%s).ops))" % base, "List Nat", c, fuel, [r["aut"] for r in rows]


def kernel_run(lines, floor_mb=2500):
    """Have Lean check a scratch file; returns (seconds, peak memory in MB, output). The run is
    stopped if less than `floor_mb` of memory stays available. Only the processes of this run
    are measured and stopped."""
    with tempfile.TemporaryDirectory() as d:
        path = os.path.join(d, "Sample.lean")
        open(path, "w").write("\n".join(lines) + "\n")
        t0 = time.time()
        proc = subprocess.Popen(["lake", "env", "lean", path], cwd=REPO, stdout=subprocess.PIPE,
                                stderr=subprocess.STDOUT, text=True, start_new_session=True)
        peak = 0
        while proc.poll() is None:
            rss = subprocess.run(["ps", "-o", "rss=", "--sid", str(proc.pid)], capture_output=True,
                                 text=True).stdout
            peak = max([peak] + [int(x) // 1024 for x in rss.split()])
            avail = int(next(l for l in open("/proc/meminfo") if l.startswith("MemAvailable")).split()[1]) // 1024
            if avail < floor_mb:
                os.killpg(proc.pid, signal.SIGKILL)
                proc.wait()
                return time.time() - t0, peak, "stopped: memory"
            time.sleep(1)
        out = proc.stdout.read()
    return time.time() - t0, peak, "\n".join(l for l in out.splitlines() if "local changes" not in l)


def main():
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawTextHelpFormatter)
    ap.add_argument("p", type=int)
    ap.add_argument("e", type=int)
    ap.add_argument("f", type=int)
    ap.add_argument("--cache", help="directory in which the answers of the LMFDB are kept")
    ap.add_argument("--sample", type=int, default=0, help="fields whose pieces the kernel checks")
    ap.add_argument("--budget", type=int, default=40, help="nodes per piece, for the sample")
    ap.add_argument("--timeout", type=int, default=3600, help="seconds allowed for the count")
    args = ap.parse_args()
    p, e, f = args.p, args.e, args.f
    if args.cache:
        gen_pairs.CACHE = args.cache
        os.makedirs(args.cache, exist_ok=True)
    data, base, twists, sigma, c, fuel, auts = load(p, e, f)
    N = len(auts)
    t0 = time.time()
    sizes = run_sizes([], data, base, c, e, fuel, twists, args.timeout)
    secs = time.time() - t0
    assert sorted(sizes) == list(range(N)), "the count stopped early"
    nodes = [sizes[t][0] for t in range(N)]
    bad = [t for t in range(N) if sizes[t][1] != auts[t]]
    order = sorted(range(N), key=lambda t: nodes[t])
    print("(%d, %d) class (%d, %d): %d fields, precision c = %d, fuel = %d" % (e * f, p, e, f, N, c, fuel))
    print("  nodes: %d in all; per field: least %d, median %d, largest %d (field %d)"
          % (sum(nodes), nodes[order[0]], nodes[order[N // 2]], nodes[order[-1]], order[-1]))
    print("  counted in %.0f s as compiled code; fields whose tree does not give the LMFDB's"
          " automorphism count: %d" % (secs, len(bad)))
    if bad:
        print("  the first of them: %s" % bad[:10])
    if not args.sample:
        return
    k = min(args.sample, N)
    targets = sorted({order[-1]} | {order[(N - 1) * i // max(1, k - 1)] for i in range(k)})
    plans = run_planner([], data, base, c, e, twists, args.budget, targets)
    head = ["import Enumeration.SplitChecker", "namespace Enumeration.Sample"] + data
    end = ["end Enumeration.Sample"]
    lines = check_lines(base, c, e, fuel, twists, sigma, plans)
    start, _, out0 = kernel_run(head + end)
    trie, trie_peak, out1 = kernel_run(head + [
        "example : trieOK (%s) %d %d listed trie = true := by decide +kernel" % (base, c, e)] + end)
    secs, peak, out = kernel_run(head + lines + end)
    pieces = sum(plans[t][0] for t in targets)
    snodes = sum(nodes[t] for t in targets)
    print("  sample: fields %s: %d nodes in %d pieces" % (targets, snodes, pieces))
    if (out0 + out1 + out).strip():
        print("  the kernel did not accept the sample:\n" + (out0 + out1 + out)[-1500:])
        return
    rate = max(0.0, secs - start) / snodes
    scale = sum(nodes) / snodes
    size = sum(len(l.encode()) + 1 for l in lines) * scale
    print("  kernel: %.0f s and %d MB at the peak for the sample; %.0f s to read the data"
          % (secs, peak, start))
    print("  so about %.3f s for each node; the check of the trie, once: %.0f s and %d MB"
          % (rate, max(0.0, trie - start), trie_peak))
    total = sum(nodes) * rate + max(0.0, trie - start)
    print("  estimate for the class: %.0f pieces, %.2f MB of plans, %s of kernel time"
          % (pieces * scale, size / 1e6,
             "%.1f hours" % (total / 3600) if total >= 3600 else "%.0f minutes" % (total / 60)))


if __name__ == "__main__":
    main()
