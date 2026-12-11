"""Extract a native class's list, automorphism counts and parameters into plain text."""
import re, sys, glob, os, json
LAB = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
REPO = os.path.dirname(LAB)
def strings(path, prefix):
    txt = open(path).read()
    out = []
    for m in re.finditer(r'def (%s)(\d+) : String := "(.*?)"' % prefix, txt, re.S):
        out.append((int(m.group(2)), m.group(3)))
    return out
def main(cls, outdir):
    d = f"{REPO}/EnumerationNative/Cases/{cls}"
    files = sorted(glob.glob(f"{d}/Data*.lean"), key=lambda s: int(re.search(r"Data(\d+)", s).group(1)))
    rows, auts = [], []
    for f in files:
        rows += strings(f, "rows"); auts += strings(f, "auts")
    rows.sort(); auts.sort()
    os.makedirs(outdir, exist_ok=True)
    with open(f"{outdir}/listed.txt", "w") as fh:
        fh.write("\n".join(s for _, s in rows))
    with open(f"{outdir}/auts.txt", "w") as fh:
        fh.write("\n".join(s for _, s in auts))
    r1 = open(f"{d}/Range1.lean").read()
    m = re.search(r"checkTargets \((natBase|grBase) (\d+) (\d+)(?: Unram\.(Q\d+)\.(nu\d+))?\)\)? (\d+) (\d+) (\d+)", r1)
    kind, p, c, uq, nu, c2, e, fuel = m.groups()
    meta = dict(cls=cls, p=int(p), c=int(c), e=int(e), fuel=int(fuel), nu=None, conjs=None)
    if kind == "grBase":
        for uf in glob.glob(f"{REPO}/Enumeration/Unram*/{uq}/Check.lean") + glob.glob(f"{REPO}/EnumerationNative/Unram/{uq}/Check.lean"):
            mm = re.search(r"def %s : List Nat := (\[.*?\])" % nu, open(uf).read())
            if mm: meta["nu"] = json.loads(mm.group(1)); break
        mm = re.search(r"def conjs : List \(List Nat\) := (\[.*?\])\n", open(f"{d}/Check.lean").read(), re.S)
        meta["conjs"] = json.loads(mm.group(1).replace("\n", " "))
    with open(f"{outdir}/meta.json", "w") as fh: json.dump(meta, fh)
    n = sum(s.count("\n") + 1 for _, s in rows)
    print(cls, meta, "polys", n)
if __name__ == "__main__":
    for cls in sys.argv[1:]:
        main(cls, f"{LAB}/data/{cls}")
