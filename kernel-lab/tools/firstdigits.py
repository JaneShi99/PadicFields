"""The first digits (level e) of each class's listed polynomials: python3 firstdigits.py CLS ..."""
import json, os, sys
LAB = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
from collections import Counter
def load(cls):
    m = json.load(open(f"{LAB}/data/{cls}/meta.json"))
    rows = open(f"{LAB}/data/{cls}/listed.txt").read().split("\n")
    return m, rows
for cls in sys.argv[1:]:
    m, rows = load(cls)
    p, e, f = m["p"], m["e"], (len(m["nu"]) if m["nu"] else 1)
    q = p ** f
    def dig1(code):  # digit 1 of a code (list of f numbers, highest power first) as F_q vector
        return tuple((x // p) % p for x in code)
    D0 = Counter(); pref = Counter()
    for r in rows:
        if f == 1:
            co = [[int(x)] for x in r.split()]
        else:
            co = [[int(x) for x in c.split()] for c in r.split(";")]
        D0[dig1(co[0])] += 1
        pref[tuple(dig1(c) for c in co)] += 1
    print(f"{cls}: q={q} fields={len(rows)} distinct level-e digits |D_e|={len(D0)} ; distinct full digit-1 rows={len(pref)}; top D_e: {D0.most_common(4)}")
