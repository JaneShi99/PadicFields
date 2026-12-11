"""Split every class into dry-run jobs of about 90 s: python3 plan_jobs.py OUTDIR [CLS ...]
Writes OUTDIR/jobs.txt ("cls a b"), most expensive first. The ms per field are from probes."""
import os, sys
LAB = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
MS = {'Q2E10F2': 2, 'Q2E16': 4, 'Q2E18': 0.8, 'Q2E20': 2.5, 'Q2E22': 1.2, 'Q2E2F10': 300,
      'Q2E2F11': 900, 'Q2E2F8': 40, 'Q2E2F9': 100, 'Q2E4F4': 2, 'Q2E4F5': 5, 'Q2E6F3': 1.4,
      'Q2E8F2': 1, 'Q3E18': 4, 'Q3E21': 2, 'Q3E3F6': 45, 'Q3E3F7': 170, 'Q3E6F3': 2,
      'Q3E9F2': 0.3, 'Q5E10F2': 0.3, 'Q5E20': 3, 'Q5E5F4': 12, 'Q7E21': 5, 'Q7E7F3': 4}
out = sys.argv[1]
classes = sys.argv[2:] or sorted(MS)
jobs = []
for c in classes:
    n = len(open(f"{LAB}/data/{c}/listed.txt").read().split("\n"))
    chunk = max(1, int(90000 / MS[c]))
    for a in range(0, n, chunk):
        b = min(n, a + chunk)
        jobs.append(((b - a) * MS[c], c, a, b))
jobs.sort(reverse=True)
os.makedirs(out, exist_ok=True)
with open(f"{out}/jobs.txt", "w") as fh:
    for _, c, a, b in jobs:
        fh.write(f"{c} {a} {b}\n")
print(len(jobs), "jobs")
