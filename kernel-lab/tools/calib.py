"""Pick calibration fields per class (random + heaviest) and write their kernel files.
python3 calib.py  -> dry/calib/fields.txt (cls t), Lab/K/<cls>_<t>.lean (classes with q >= 256 get
2 random fields and no heaviest)"""
import glob, json, os, random, subprocess
LAB = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
K = ["t", "ok", "w", "leaves", "nodes", "expanded", "kidsZ", "kidsNZ", "roots", "tested", "depth", "bad", "us"]
random.seed(20261211)
os.makedirs(f"{LAB}/dry/calib", exist_ok=True)
stats = {}
for fn in glob.glob(f"{LAB}/dry/full/*.stats"):
    cls = os.path.basename(fn).split("_")[0]
    for line in open(fn):
        if not line.startswith("#"):
            r = dict(zip(K, map(int, line.split())))
            stats.setdefault(cls, []).append(r)
big = {"Q2E16": 30, "Q2E20": 30, "Q3E18": 30, "Q2E8F2": 20, "Q2E4F5": 20, "Q3E9F2": 12}
skip_big_q = {"Q2E2F8", "Q2E2F9", "Q2E2F10", "Q2E2F11", "Q3E3F6", "Q3E3F7", "Q5E5F4", "Q7E7F3"}
picked = []
for cls, R in sorted(stats.items()):
    n = 2 if cls in skip_big_q else big.get(cls, 10)
    ts = set(r["t"] for r in random.sample(R, min(n, len(R))))
    if cls not in skip_big_q:
        ts.add(max(R, key=lambda r: (r["kidsNZ"], r["nodes"]))["t"])
        ts.add(max(R, key=lambda r: (r["nodes"], r["kidsNZ"]))["t"])
    ts = sorted(ts)
    subprocess.check_call(["python3", f"{LAB}/tools/kgen.py", cls] + list(map(str, ts)))
    picked += [(cls, t) for t in ts]
with open(f"{LAB}/dry/calib/fields.txt", "w") as fh:
    for cls, t in picked:
        fh.write(f"{cls} {t}\n")
print(len(picked), "fields")
