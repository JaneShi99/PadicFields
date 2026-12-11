"""Write kernel files Lab/K/CLS_t.lean: python3 kgen.py CLS t1 t2 ... (env MODE, see Lab/KGen.lean)"""
import json, os, subprocess, sys
LAB = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
cls, ts = sys.argv[1], sys.argv[2:]
m = json.load(open(f"{LAB}/data/{cls}/meta.json"))
f = len(m["nu"]) if m["nu"] else 1
args = [f"{LAB}/.lake/build/bin/kgen", f"{LAB}/data/{cls}", str(m["p"]), str(m["c"]), str(m["e"]),
        str(f), str(m["fuel"])]
if f > 1:
    args += [" ".join(map(str, m["nu"])), ";".join(" ".join(map(str, r)) for r in m["conjs"])]
sys.exit(subprocess.call(args, cwd=LAB, env=dict(os.environ, TS=" ".join(ts))))
