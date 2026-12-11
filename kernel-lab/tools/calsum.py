"""Kernel budget from the calibration sample and the dry-run counts.
python3 calsum.py  (reads dry/calib/times.txt, dry/full/*.stats, dry/full/summary.json)"""
import glob, json, os

def mean_(xs):
    return sum(xs) / len(xs)

def lstsq(X, y):
    k = len(X[0])
    A = [[sum(r[i] * r[j] for r in X) for j in range(k)] for i in range(k)]
    b = [sum(r[i] * v for r, v in zip(X, y)) for i in range(k)]
    for i in range(k):  # Gaussian elimination with partial pivoting
        piv = max(range(i, k), key=lambda r: abs(A[r][i]))
        A[i], A[piv], b[i], b[piv] = A[piv], A[i], b[piv], b[i]
        if abs(A[i][i]) < 1e-12:
            return [0.0] * k
        for r in range(i + 1, k):
            f = A[r][i] / A[i][i]
            A[r] = [x - f * y_ for x, y_ in zip(A[r], A[i])]
            b[r] -= f * b[i]
    x = [0.0] * k
    for i in reversed(range(k)):
        x[i] = (b[i] - sum(A[i][j] * x[j] for j in range(i + 1, k))) / A[i][i]
    return x
LAB = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
S0 = 0.27  # CPU seconds of an empty file importing the traversal
K = ["t", "ok", "w", "leaves", "nodes", "expanded", "kidsZ", "kidsNZ", "roots", "tested", "depth", "bad", "us"]
stats = {}
for fn in glob.glob(f"{LAB}/dry/full/*.stats"):
    cls = os.path.basename(fn).split("_")[0]
    for line in open(fn):
        if not line.startswith("#"):
            r = dict(zip(K, map(int, line.split())))
            stats[(cls, r["t"])] = r
summ = json.load(open(f"{LAB}/dry/full/summary.json"))
meas = {}
for line in open(f"{LAB}/dry/calib/times.txt"):
    x = line.split()
    if len(x) < 7:
        continue
    cls, t, real, user, sys_, rss, rc = x[0], int(x[1]), float(x[2]), float(x[3]), float(x[4]), int(x[5]), x[6]
    meas.setdefault(cls, []).append(dict(t=t, cpu=user + sys_, real=real, rss=rss, rc=rc))
tot_mean = tot_reg = 0.0
print(f"{'class':8} {'fields':>7} {'n':>3} {'fail':>4} {'mean s':>7} {'max s':>6} {'maxGB':>5} "
      f"{'a/node ms':>9} {'b/cert ms':>9} {'c ms':>6} {'est h (mean)':>12} {'est h (reg)':>11}")
out = {}
for cls in sorted(meas):
    M = meas[cls]
    sm = summ[cls]
    worst = {sm["tNZ"], sm["tN"]}
    fails = [m for m in M if m["rc"] != "rc=0"]
    ok = [m for m in M if m["rc"] == "rc=0"]
    rnd = [m for m in ok if m["t"] not in worst] or ok
    mean = mean_([m["cpu"] - S0 for m in rnd])
    X = [[stats[(cls, m["t"])]["nodes"], stats[(cls, m["t"])]["kidsNZ"], 1.0] for m in ok]
    y = [m["cpu"] - S0 for m in ok]
    coef = lstsq(X, y)
    if min(coef) < 0:  # fall back to a fit on nodes and certificates only, clipped at 0
        coef = [max(0.0, v) for v in lstsq([r[:2] for r in X], y)] + [0.0]
    n = sm["fields"]
    est_mean = n * mean / 3600
    est_reg = (coef[0] * sm["nodes"] + coef[1] * sm["kidsNZ"] + coef[2] * n) / 3600
    tot_mean += est_mean
    tot_reg += est_reg
    out[cls] = dict(n=len(M), fails=len(fails), mean=mean, max=max(m["cpu"] for m in M),
                    maxrss=max(m["rss"] for m in M), coef=list(coef), est_mean_h=est_mean, est_reg_h=est_reg)
    print(f"{cls:8} {n:7} {len(M):3} {len(fails):4} {mean:7.2f} {max(m['cpu'] for m in M):6.1f} "
          f"{max(m['rss'] for m in M) / 1024:5.1f} {coef[0] * 1e3:9.1f} {coef[1] * 1e3:9.1f} "
          f"{coef[2] * 1e3:6.0f} {est_mean:12.1f} {est_reg:11.1f}")
print(f"TOTAL kernel CPU-hours: mean-based {tot_mean:.0f}, regression-based {tot_reg:.0f}")
json.dump(out, open(f"{LAB}/dry/calib/summary.json", "w"), indent=1)
