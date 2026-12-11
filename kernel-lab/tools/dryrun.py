"""Run the dry-run exe on [a, b) of a class: python3 dryrun.py CLS a b outprefix"""
import json, os, subprocess, sys
LAB = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
cls, a, b, out = sys.argv[1], sys.argv[2], sys.argv[3], sys.argv[4]
m = json.load(open(f"{LAB}/data/{cls}/meta.json"))
f = len(m["nu"]) if m["nu"] else 1
args = [f"{LAB}/.lake/build/bin/dry", f"{LAB}/data/{cls}", str(m["p"]), str(m["c"]), str(m["e"]),
        str(f), str(m["fuel"]), a, b, out]
if f > 1:
    args += [" ".join(map(str, m["nu"])), ";".join(" ".join(map(str, r)) for r in m["conjs"])]
sys.exit(subprocess.call(args))
