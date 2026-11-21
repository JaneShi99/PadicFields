#!/usr/bin/env python3
"""Generate the Lean files of one tame class (ramification index prime to p) from the LMFDB.

    python3 Enumeration/tools/gen_tame.py P E F [--date D]

writes, for the extensions of Q_P with ramification index E (not divisible by P) and residue
degree F >= 1 listed by the LMFDB (table `lf_fields`, n = E * F, columns `unram` and `eisen`),

    Enumeration/Cases/Q{P}E{E}F{F}/Check.lean   the data and the kernel's computation
    Enumeration/Cases/Q{P}E{E}F{F}.lean         the root bounds of the class

The unramified polynomial of degree F must be present in `Enumeration/Unram/Q{P}/Check.lean` (written
by `gen_pairs.py`). The polynomials must be binomials x^E + P a; the script stops otherwise.
Nothing here is trusted by Lean: `Check.lean` only contains the polynomials, the claimed numbers
of automorphisms, the conjugates of `t` and `by decide +kernel`; a wrong entry makes the build
fail.

The root bounds come from the power test (`Enumeration.tameOK`), not from trees, so the cost
does not grow with the size P^F of the residue field. A coefficient is a polynomial in `t` of
degree below F with natural coefficients, written as the list of its coefficients of
t^(F-1), ..., t, 1; for F = 1 it is a list of one number.
"""
import argparse
import datetime
import os
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from gen_case import parse_poly  # noqa: E402
from gen_rel import GR, fetch_class, lean  # noqa: E402

HERE = os.path.dirname(os.path.abspath(__file__))
C = 2    # the precision: the power test works modulo p, the checks of shape modulo p^2


def prepare_tame(p, e, f, rows):
    """(rows, nu, polys, conjs) in the LMFDB's order; nu lists the coefficients of
    1, t, ..., t^f; a polynomial is the list of the codes of its coefficients of
    1, x, ..., x^(e-1); conjs lists the codes of the f roots of nu modulo p^C."""
    assert e % p != 0 and e >= 2
    d = parse_poly(rows[0]["unram"])
    assert all(r["unram"] == rows[0]["unram"] for r in rows)
    assert d.get((0, f)) == 1 and all(k[0] == 0 and 0 <= k[1] <= f for k in d)
    nu = [d.get((0, i), 0) for i in range(f + 1)]
    assert all(0 <= a < p for a in nu[:f])
    M = p ** C
    polys = []
    for r in rows:
        assert r["c"] == f * (e - 1), "not a tame discriminant: " + r["new_label"]
        d = parse_poly(r["eisen"])
        assert d.get((e, 0)) == 1 and all(k[0] in (0, e) for k in d), "not a binomial: " + r["eisen"]
        assert all(0 <= k[1] < f for k in d if k[0] == 0), r["eisen"]
        a0 = [d.get((0, j), 0) for j in range(f - 1, -1, -1)]
        assert all(0 <= v < M and v % p == 0 for v in a0), r["eisen"]
        assert any(v % (p * p) for v in a0), r["eisen"]
        polys.append([a0] + [[0] * f for _ in range(e - 1)])
    if f == 1:
        conjs = [[(-nu[0]) % M]]
    else:
        conjs = [list(reversed(s)) for s in GR(p, C, nu).conjugates()]
    return rows, nu, polys, conjs


def main():
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawTextHelpFormatter)
    ap.add_argument("p", type=int)
    ap.add_argument("e", type=int)
    ap.add_argument("f", type=int)
    ap.add_argument("--date", help="retrieval date to record (default: today)")
    args = ap.parse_args()
    p, e, f = args.p, args.e, args.f
    date = args.date or datetime.date.today().isoformat()
    name = "Q%dE%dF%d" % (p, e, f)
    rows = fetch_class(p, e, f)
    assert rows, "the LMFDB has no such field"
    rows, nu, polys, conjs = prepare_tame(p, e, f, rows)
    N = len(rows)
    nuname = "Unram.Q%d.nu%d" % (p, f)
    unram_file = os.path.join(HERE, "..", "Unram", "Q%d" % p, "Check.lean")
    want = "def nu%d : List Nat := %s" % (f, lean(list(reversed(nu[:f]))))
    assert os.path.exists(unram_file) and want in open(unram_file).read(), \
        "run gen_pairs.py first: %s lacks `%s`" % (os.path.normpath(unram_file), want)
    base = "grBase %d %d %s" % (p, C, nuname)
    cmd = "Enumeration/tools/gen_tame.py %d %d %d" % (p, e, f)
    root = os.path.join(HERE, "..", "Cases")
    os.makedirs(os.path.join(root, name), exist_ok=True)

    out = ["import Enumeration.TameChecker", "import Enumeration.Unram.Q%d.Check" % p, "", "/-!",
           "# The extensions of `ℚ_%d` with `e = %d` and `f = %d`: data and computation" % (p, e, f),
           "",
           "The %d fields of the LMFDB (table `lf_fields`, `p = %d`, `n = %d`, `e = %d`, `f = %d`;"
           % (N, p, e * f, e, f),
           "retrieved %s), each given by a binomial `x ^ %d + %d a` over `ℤ_%d[t] / (ν)`, `ν` the"
           % (date, e, p, p),
           "polynomial `%s` (`%s`): `listed` holds the coefficients of `1, x, …`," % (rows[0]["unram"], nuname),
           "each the list of its coefficients of `t ^ %d, …, 1`; `ws` the numbers of automorphisms." % (f - 1),
           "The class is tame (`%d` does not divide `%d`), so the root bounds come from the power test" % (p, e),
           "`tameOK`, with the arithmetic of the residue field on packed numbers (`packedRes`).",
           "Generated by `%s`." % cmd,
           "",
           "This file imports only the checkers, so that the Lean kernel evaluates the tests in a small",
           "environment.",
           "-/", "", "namespace Enumeration.%s" % name, "",
           "/-- The conjugates of `t` modulo `%d ^ %d`. -/" % (p, C),
           "def conjs : List (List Nat) := %s" % lean(conjs), "",
           "def listed : List (List (List Nat)) := ["]
    for i, (r, q) in enumerate(zip(rows, polys)):
        out.append("  %s%s  -- %d: %s" % (lean(q), "," if i < N - 1 else "", i, r["new_label"]))
    out += ["]", "",
            "def ws : List Nat := %s" % lean([r["aut"] for r in rows]), "",
            "theorem conjOK_conjs : conjOK %d %d %s conjs = true := by decide +kernel" % (p, C, nuname),
            "",
            "theorem classOK_listed :",
            "    classOK (%s) (%d ^ %s.length) %s.length %d %d" % (base, p, nuname, nuname, C, e),
            "      listed ws = true := by",
            "  decide +kernel", "",
            "theorem tameOK_listed :",
            "    tameOK (packedRes %d %s) %d %d %d %s conjs listed ws = true := by"
            % (p, nuname, p, C, e, nuname),
            "  decide +kernel", "",
            "end Enumeration.%s" % name]
    open(os.path.join(root, name, "Check.lean"), "w").write("\n".join(out) + "\n")

    out = ["import Enumeration.Tame", "import Enumeration.Unram.Q%d" % p,
           "import Enumeration.Cases.%s.Check" % name, "", "/-!",
           "# The extensions of `ℚ_%d` with `e = %d` and `f = %d`: the root bounds" % (p, e, f),
           "",
           "`bound`: the list `Enumeration.%s.listed` has root bounds (`Enumeration.ClassBound`)," % name,
           "from the power test. With `classOK_listed` this gives the completeness of the class",
           "(`Enumeration.isCompleteClass_rel`).",
           "",
           "Generated by `%s`." % cmd,
           "-/", "", "namespace Enumeration.%s" % name, ""]
    out += ["/-- The root bounds of the list: the power test. -/",
            "theorem bound : ClassBound %d %d %s conjs listed ws :=" % (p, C, nuname),
            "  classBound_of_tameOK_packed Unram.Q%d.irred%d conjOK_conjs classOK_listed tameOK_listed"
            % (p, f),
            "", "end Enumeration.%s" % name]
    open(os.path.join(root, name + ".lean"), "w").write("\n".join(out) + "\n")
    print("%s: %d binomials, conjugates %s" % (name, N, lean(conjs)))


if __name__ == "__main__":
    main()
