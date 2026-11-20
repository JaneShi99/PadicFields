#!/usr/bin/env python3
"""Generate the Lean files of whole pairs (n, p) from the LMFDB.

    python3 Enumeration/tools/gen_pairs.py P:N[,N...] [P:N[,N...] ...] [--date D]

for example `gen_pairs.py 2:2,4 3:2,3 5:5`. All the pairs are given in one call, and it writes

    Enumeration/Unram/Q{P}.lean   the unramified polynomials of Q_P and their irreducibility tests
    Enumeration/Pairs/Q{P}.lean   one list and one theorem for each pair (N, P)
    Enumeration/Pairs.lean        the table of the pairs of prime degree and its theorem

The extensions of degree N of Q_P fall into classes (e, f) with e f = N, and the classes with
e > 1 must have been generated before: `gen_case.py P N` for f = 1 and `gen_rel.py P e f` for
1 < f < N. If one is missing, the script writes the unramified polynomials (which `gen_rel.py`
needs), says which commands to run, and stops.

* For a prime N every field is given by one polynomial over Z_P: the list of the pair is the
  unramified polynomial followed by the list of the totally ramified class, and the theorem is
  an `IsCompleteList`. These pairs are the rows of the table.
* For a composite N every field is given by an unramified polynomial and an Eisenstein polynomial
  over it (`Entry`), class by class, and the theorem is an `IsCompletePair`.

Nothing here is trusted by Lean: a wrong polynomial makes the build fail. The script also checks
that the polynomials of the pairs of prime degree are the LMFDB's defining polynomials (column
`coeffs`).
"""
import argparse
import datetime
import os
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from gen_case import run_sql, parse_poly, prepare_class  # noqa: E402
from gen_rel import prepare_class as prepare_rel  # noqa: E402

HERE = os.path.dirname(os.path.abspath(__file__))


def is_prime(n):
    return n >= 2 and all(n % k for k in range(2, n))


def load_unram(p, f):
    """The LMFDB's unramified extension of degree f of Q_p: its row and the coefficients of
    1, t, ..., t^(f-1) of its polynomial."""
    rows = run_sql("SELECT p, n, e, f, c, aut, new_label, unram, eisen, coeffs FROM lf_fields "
                   "WHERE p=%d AND n=%d AND e=1" % (p, f))
    assert len(rows) == 1, "expected one unramified field"
    u = rows[0]
    assert u["f"] == f and u["c"] == 0 and parse_poly(u["eisen"]) == {(1, 0): 1, (0, 0): -p}
    d = parse_poly(u["unram"])
    assert d.get((0, f)) == 1 and all(k[0] == 0 and 0 <= k[1] <= f for k in d), u["unram"]
    nu = [d.get((0, i), 0) for i in range(f)]
    assert all(0 <= a < p for a in nu), u["unram"]
    assert u["coeffs"] == nu + [1], "the unramified polynomial is not the defining polynomial"
    return u, nu


def load_pair(p, n, unram):
    """The classes of the pair (n, p), by increasing e: tuples (e, f, kind, data)."""
    rows = run_sql("SELECT p, n, e, f, c, aut, new_label, unram, eisen, coeffs FROM lf_fields "
                   "WHERE p=%d AND n=%d ORDER BY c, new_label" % (p, n))
    classes, missing = [], []
    for e in [d for d in range(1, n + 1) if n % d == 0]:
        f = n // e
        cls = [r for r in rows if r["e"] == e and r["f"] == f]
        assert cls, "the LMFDB has no field with e = %d, f = %d" % (e, f)
        if e == 1:
            assert len(cls) == 1 and cls[0]["new_label"] == unram[f][0]["new_label"]
            classes.append((e, f, "unram", cls[0]))
        elif f == 1:
            cls, polys, _, _, _, _ = prepare_class(p, n, cls)
            d = parse_poly(cls[0]["unram"])
            assert all(r["unram"] == cls[0]["unram"] for r in cls)
            assert d.get((0, 1)) == 1 and set(d) <= {(0, 0), (0, 1)}, cls[0]["unram"]
            a = d.get((0, 0), 0)
            assert 0 <= a
            if is_prime(n):
                for r, q in zip(cls, polys):
                    assert r["coeffs"] == q + [1], "an Eisenstein polynomial is not the defining polynomial"
            if not os.path.exists(os.path.join(HERE, "..", "Cases", "Q%dE%d.lean" % (p, n))):
                missing.append("gen_case.py %d %d" % (p, n))
            classes.append((e, f, "tot", (len(cls), a, cls[0]["unram"])))
        else:
            cls, nu, _, _, _, _ = prepare_rel(p, e, f, cls)
            assert nu[:f] == unram[f][1], "the unramified polynomials differ"
            if not os.path.exists(os.path.join(HERE, "..", "Cases", "Q%dE%dF%d.lean" % (p, e, f))):
                missing.append("gen_rel.py %d %d %d" % (p, e, f))
            classes.append((e, f, "rel", len(cls)))
    assert sum(len([r for r in rows if r["e"] == e]) for e, _, _, _ in classes) == len(rows)
    return classes, missing


def main():
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawTextHelpFormatter)
    ap.add_argument("spec", nargs="+", help="P:N[,N...]")
    ap.add_argument("--date", help="retrieval date to record (default: today)")
    args = ap.parse_args()
    date = args.date or datetime.date.today().isoformat()
    spec = []
    for s in args.spec:
        p, ns = s.split(":")
        spec.append((int(p), sorted(int(x) for x in ns.split(","))))
    spec.sort()
    cmd = "Enumeration/tools/gen_pairs.py " + " ".join(
        "%d:%s" % (p, ",".join(map(str, ns))) for p, ns in spec)
    for d in ("Unram", "Pairs"):
        os.makedirs(os.path.join(HERE, "..", d), exist_ok=True)

    # ---- the unramified polynomials --------------------------------------------------------
    unrams = {}
    for p, ns in spec:
        fs = sorted({f for n in ns for f in range(2, n + 1) if n % f == 0})
        unrams[p] = {f: load_unram(p, f) for f in fs}
        out = ["import Enumeration.Checker", "", "/-!",
               "# The unramified polynomials of `ℚ_%d`: data and computation" % p,
               "",
               "The polynomials that the LMFDB uses for the unramified extensions of `ℚ_%d` (table" % p,
               "`lf_fields`, column `unram`; retrieved %s), and the kernel's computation showing that" % date,
               "each is irreducible modulo %d. `nu f` lists the coefficients of `t ^ (f - 1), …, t, 1`" % p,
               "(highest first, without the leading coefficient `1`). Generated by",
               "`%s`." % cmd,
               "",
               "This file imports only `Enumeration.Checker`, so that the Lean kernel evaluates the tests in a",
               "small environment.",
               "-/", "", "namespace Enumeration.Unram.Q%d" % p, ""]
        for f in fs:
            u, nu = unrams[p][f]
            out += ["/-- `%s`, LMFDB label `%s`. -/" % (u["unram"], u["new_label"]),
                    "def nu%d : List Nat := [%s]" % (f, ", ".join(str(a) for a in reversed(nu))),
                    "theorem irredOK_nu%d : irredOK %d nu%d = true := by decide +kernel" % (f, p, f),
                    ""]
        out.append("end Enumeration.Unram.Q%d" % p)
        open(os.path.join(HERE, "..", "Unram", "Q%d.lean" % p), "w").write("\n".join(out) + "\n")

    # ---- the classes of the pairs ----------------------------------------------------------
    pairs, missing = {}, []
    for p, ns in spec:
        for n in ns:
            pairs[(p, n)], miss = load_pair(p, n, unrams[p])
            missing += [m for m in miss if m not in missing]
    if missing:
        print("the unramified polynomials are written; these classes are missing:")
        for m in missing:
            print("  python3 Enumeration/tools/" + m)
        sys.exit(1)

    # ---- the pairs (n, p) ------------------------------------------------------------------
    table = []
    for p, ns in spec:
        imports = []
        if any(is_prime(n) for n in ns):
            imports.append("import Enumeration.PrimeDegree")
        if any(not is_prime(n) for n in ns):
            imports.append("import Enumeration.CompositeDegree")
        imports.append("import Enumeration.Unram.Q%d" % p)
        for n in ns:
            for e, f, kind, _ in pairs[(p, n)]:
                if kind == "tot":
                    imports.append("import Enumeration.Cases.Q%dE%d" % (p, n))
                elif kind == "rel":
                    imports.append("import Enumeration.Cases.Q%dE%dF%d" % (p, e, f))
        out = imports + ["", "/-!",
                         "# The extensions of `ℚ_%d`, degree by degree" % p,
                         "",
                         "Data of the LMFDB (table `lf_fields`; retrieved %s). Generated by" % date,
                         "`%s`." % cmd,
                         "",
                         "For a prime degree `n`, `deg n` is the list of the LMFDB's defining polynomials of the",
                         "extensions of degree `n` of `ℚ_%d` (column `coeffs`): the unramified polynomial, then" % p,
                         "the Eisenstein polynomials of the totally ramified class in the order of",
                         "`Enumeration.Q%dE‹n›.listed`; `complete n` says that it is a complete list without" % p,
                         "repetition (`Enumeration.IsCompleteList`).",
                         "",
                         "For a composite degree `n`, `deg n` lists the fields class by class, by increasing",
                         "ramification index `e`, each field as an unramified polynomial and an Eisenstein",
                         "polynomial over it (`Enumeration.Entry`; columns `unram` and `eisen`), and `complete n`",
                         "says that these lists together are a complete list without repetition",
                         "(`Enumeration.IsCompletePair`). The entry of the unramified field has `x + %d` where the" % p,
                         "LMFDB has `x - %d`: the coefficients here are natural numbers, and both have their root" % p,
                         "in `ℚ_%d`." % p,
                         "-/", "", "namespace Enumeration.Pairs.Q%d" % p, ""]
        for n in ns:
            classes = pairs[(p, n)]
            if is_prime(n):
                u = unrams[p][n][0]
                nram = classes[1][3][0]
                cls = "Q%dE%d" % (p, n)
                out += ["/-- The %d extensions of degree %d of `ℚ_%d`: `%s` and the %d of `%s.listed`. -/"
                        % (1 + nram, n, p, u["new_label"], nram, cls),
                        "def deg%d : List (List ℕ) := Unram.Q%d.nu%d.reverse :: %s.listed" % (n, p, n, cls),
                        "theorem complete%d : IsCompleteList %d %d deg%d :=" % (n, p, n, n),
                        "  isCompleteList_prime (by norm_num) Unram.Q%d.irredOK_nu%d rfl %s.classOK_listed"
                        % (p, n, cls),
                        "    %s.trieOK_listed %s.check" % (cls, cls),
                        ""]
                table.append((n, p, 1 + nram))
                continue
            total, doc, lists, proofs = 0, [], [], []
            for e, f, kind, data in classes:
                if kind == "unram":
                    total += 1
                    doc.append("* `e = 1`, `f = %d`: the unramified field `%s`;" % (f, data["new_label"]))
                    lists.append("[(Unram.Q%d.nu%d, [[%s]])]"
                                 % (p, f, ", ".join(["0"] * (f - 1) + [str(p)])))
                    proofs.append(["isCompleteClass_unram Unram.Q%d.irredOK_nu%d _" % (p, f)])
                elif kind == "rel":
                    cls = "Q%dE%dF%d" % (p, e, f)
                    total += data
                    doc.append("* `e = %d`, `f = %d`: the %d fields of `%s.listed`, over `Unram.Q%d.nu%d`;"
                               % (e, f, data, cls, p, f))
                    lists.append("%s.listed.map fun phi => (Unram.Q%d.nu%d, phi)" % (cls, p, f))
                    proofs.append(["isCompleteClass_rel Unram.Q%d.irredOK_nu%d %s.conjOK_conjs" % (p, f, cls),
                                   "  %s.classOK_listed %s.trieOK_listed %s.check" % (cls, cls, cls)])
                else:
                    cls = "Q%dE%d" % (p, n)
                    N, a, ustr = data
                    total += N
                    doc.append("* `e = %d`, `f = 1`: the %d fields of `%s.listed`, over `%s` as in the LMFDB."
                               % (e, N, cls, ustr))
                    lists.append("%s.listed.map fun phi => ([%d], phi.map fun b => [b])" % (cls, a))
                    proofs.append(["isCompleteClass_tot %d %s.classOK_listed %s.trieOK_listed %s.check"
                                   % (a, cls, cls, cls)])
            out += ["/-- The %d extensions of degree %d of `ℚ_%d`, class by class:" % (total, n, p), ""]
            out += doc
            out += ["-/", "def deg%d : List (List Entry) := [" % n]
            out += ["  %s%s" % (l, "," if i < len(lists) - 1 else "") for i, l in enumerate(lists)]
            out += ["]",
                    "theorem complete%d : IsCompletePair %d %d deg%d :=" % (n, p, n, n),
                    "  isCompletePair_of_classes (by norm_num)",
                    "    (efs := [%s])" % ", ".join("(%d, %d)" % (e, f) for e, f, _, _ in classes)]
            for i, pr in enumerate(proofs):
                head = "    (" if i == 0 else "      "
                out.append("%s.cons (%s%s" % (head, pr[0], ") <|" if len(pr) == 1 else ""))
                for extra in pr[1:]:
                    out.append("      %s) <|" % extra)
            out += ["      .nil)", "    (by decide) (by decide) (by decide)", ""]
        out.append("end Enumeration.Pairs.Q%d" % p)
        open(os.path.join(HERE, "..", "Pairs", "Q%d.lean" % p), "w").write("\n".join(out) + "\n")

    # ---- the table -----------------------------------------------------------------------
    table.sort()
    composite = sorted((n, p) for p, ns in spec for n in ns if not is_prime(n))
    out = ["import Enumeration.Pairs.Q%d" % p for p, _ in spec]
    out += ["", "/-!",
            "# The table of the pairs `(n, p)` that are complete",
            "",
            "`table` has one row `(n, p, polys)` for each pair of prime degree treated so far, and",
            "`table_complete` says that every row is a complete list, without repetition, of the",
            "extensions of degree `n` of `ℚ_p` (`Enumeration.IsCompleteTable`). Rows: %d; fields: %d."
            % (len(table), sum(t[2] for t in table))]
    if composite:
        out += ["",
                "The pairs of composite degree are stated with `Enumeration.IsCompletePair`, and are not rows",
                "of this table: " + ", ".join("`Pairs.Q%d.complete%d`" % (p, n) for n, p in composite) + "."]
    out += ["",
            "Generated by `%s`." % cmd,
            "-/", "", "namespace Enumeration", "",
            "/-- The rows `(n, p, polys)`. -/",
            "def table : List (ℕ × ℕ × List (List ℕ)) := ["]
    for i, (n, p, N) in enumerate(table):
        out.append("  (%d, %d, Pairs.Q%d.deg%d)%s  -- %d fields" % (n, p, p, n, "," if i < len(table) - 1 else "", N))
    out += ["]", "",
            "/-- **Every row of the table is a complete list.** -/",
            "theorem table_complete : IsCompleteTable table :="]
    for n, p, _ in table:
        out.append("  .cons Pairs.Q%d.complete%d <|" % (p, n))
    out += ["  .nil", "", "end Enumeration"]
    open(os.path.join(HERE, "..", "Pairs.lean"), "w").write("\n".join(out) + "\n")
    print("%d pairs of prime degree, %d fields; composite: %s"
          % (len(table), sum(t[2] for t in table), composite))


if __name__ == "__main__":
    main()
