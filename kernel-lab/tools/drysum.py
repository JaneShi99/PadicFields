"""Summarize the dry run: python3 drysum.py [dir]"""
import glob, json, os, sys
LAB = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
d = sys.argv[1] if len(sys.argv) > 1 else f"{LAB}/dry/full"
K = ["t", "ok", "w", "leaves", "nodes", "expanded", "kidsZ", "kidsNZ", "roots", "tested", "depth", "bad", "us"]
rows = {}
for fn in glob.glob(f"{d}/*.stats"):
    cls = os.path.basename(fn).split("_")[0]
    for line in open(fn):
        if line.startswith("#"):
            continue
        r = dict(zip(K, map(int, line.split())))
        rows.setdefault(cls, {})[r["t"]] = r
out = {}
tot = dict(fields=0, ok=0, bad=0, nodes=0, kidsNZ=0, us=0)
print(f"{'class':8} {'fields':>7} {'notok':>5} {'bad':>3} {'nodes':>9} {'expand':>9} {'certs':>8} "
      f"{'roots':>8} {'tested':>10} {'maxNZ':>5} {'maxN':>5} {'dep':>3} {'cpu s':>7}")
for cls in sorted(rows):
    R = rows[cls]
    m = json.load(open(f"{LAB}/data/{cls}/meta.json"))
    n = len(open(f"{LAB}/data/{cls}/listed.txt").read().split("\n"))
    assert sorted(R) == list(range(n)), (cls, len(R), n)
    s = {k: sum(r[k] for r in R.values()) for k in K[1:]}
    worstNZ = max(R.values(), key=lambda r: (r["kidsNZ"], r["nodes"]))
    worstN = max(R.values(), key=lambda r: (r["nodes"], r["kidsNZ"]))
    worstT = max(R.values(), key=lambda r: r["us"])
    out[cls] = dict(meta=m, fields=n, **s, maxNZ=worstNZ["kidsNZ"], tNZ=worstNZ["t"],
                    maxNodes=worstN["nodes"], tN=worstN["t"], tT=worstT["t"],
                    maxDepth=max(r["depth"] for r in R.values()),
                    notok=[r["t"] for r in R.values() if not r["ok"]][:20])
    print(f"{cls:8} {n:7} {n - s['ok']:5} {s['bad']:3} {s['nodes']:9} {s['expanded']:9} {s['kidsNZ']:8} "
          f"{s['roots']:8} {s['tested']:10} {worstNZ['kidsNZ']:5} {worstN['nodes']:5} "
          f"{out[cls]['maxDepth']:3} {s['us'] / 1e6:7.0f}")
    for k in ("fields", "ok", "bad", "nodes", "kidsNZ", "us"):
        tot[k] += n if k == "fields" else s[k]
print("TOTAL", tot)
json.dump(out, open(f"{d}/summary.json", "w"), indent=1)
