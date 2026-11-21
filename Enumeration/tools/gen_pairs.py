#!/usr/bin/env python3
"""Generate the Lean files of whole pairs (n, p) from the LMFDB.

    python3 Enumeration/tools/gen_pairs.py P:N[,N...] [P:N[,N...] ...] [--date D]

for example `gen_pairs.py 2:2,4 3:2,3 5:5`. All the pairs are given in one call, and it writes

    Enumeration/Unram/Q{P}/Check.lean  the unramified polynomials of Q_P and their irreducibility tests
    Enumeration/Unram/Q{P}.lean        their irreducibility modulo P, as theorems
    Enumeration/Pairs/Q{P}.lean   the lists and the theorems of each pair (N, P)
    Enumeration/Pairs.lean        the table of the pairs and its theorem

The extensions of degree N of Q_P fall into classes (e, f) with e f = N, and the classes with
e > 1 must have been generated before. The method of a class is the form of its file:

    Cases/Q{P}E{e}F{f}.lean   a list over Z_P[t]/(nu) with root bounds `bound`, from the power
                              test (`gen_tame.py P e f`, tame classes, any f) or from trees
                              (`gen_rel.py P e f`, f > 1)
    Cases/Q{P}E{N}.lean       a list over Z_P checked by trees (`gen_case.py P N`, f = 1)

If a class has no file, the script writes the unramified polynomials (which the class generators
need), proposes the power test for a tame class and trees for a wild one, and stops.

* Every field is given by an unramified polynomial and an Eisenstein polynomial over it with
  integer coefficients (`Entry`), class by class, and the theorem of a pair is an
  `IsCompletePair`. All the pairs are the rows of the table `table`.
* For a prime N every field is also given by one polynomial over Z_P: the list is the unramified
  polynomial followed by the list of the totally ramified class, and the theorem is an
  `IsCompleteList`. These pairs are the rows of the table `listTable`.

The entries must be the LMFDB's text. The script stops if a polynomial of a class with e > 1 has
a negative coefficient (the checker's lists are natural numbers), or if the Eisenstein polynomial
of an unramified field is not `x - P`. In the LMFDB of 2026-11-20 no row is refused: no `unram`
and no `eisen` with e > 1 has a negative coefficient, and every `eisen` with e = 1 is `x - p`.

For each pair the script also writes the LMFDB's defining polynomials over Z (column `coeffs`)
and the theorem that each is a defining polynomial of the fields of its entry (`IsLinkedPair`).
For e = 1 and for f = 1 it checks that `coeffs` is the unramified, respectively the Eisenstein
polynomial. A class with e > 1 and f > 1 needs the file written by `gen_link.py P e f`; without
it the pair gets no such theorem and the script says so.

Nothing here is trusted by Lean: a wrong polynomial makes the build fail.
"""
import argparse
import datetime
import os
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from gen_case import run_sql, parse_poly, prepare_class  # noqa: E402
from gen_rel import GR, prepare_class as prepare_rel  # noqa: E402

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


def inverses(p, f, nu):
    """For Rabin's test: for each maximal proper divisor d of f, the inverse of t^(p^d) - t in
    F_p[t] / (nu), as its coefficients of t^(f-1), ..., 1."""
    if f == 1:
        return []
    R = GR(p, 1, nu + [1])
    out = []
    for ell in range(2, f + 1):
        if f % ell == 0 and is_prime(ell):
            d = f // ell
            out.append((d, list(reversed(R.inv(R.sub(R.pow(R.t, p ** d), R.t))))))
    return sorted(out)


def wrap(text, width=100):
    """Break a line at spaces, the continuation lines indented."""
    words = text.split(" ")
    lines, cur = [], words[0]
    for w in words[1:]:
        if len(cur) + 1 + len(w) > width:
            lines.append(cur)
            cur = "  " + w
        else:
            cur += " " + w
    return lines + [cur]


def load_pair(p, n, unram):
    """The classes of the pair (n, p), by increasing e: tuples (e, f, kind, data)."""
    rows = run_sql("SELECT p, n, e, f, c, aut, new_label, unram, eisen, coeffs FROM lf_fields "
                   "WHERE p=%d AND n=%d ORDER BY c, new_label" % (p, n))
    classes, missing = [], []
    for e in [d for d in range(1, n + 1) if n % d == 0]:
        f = n // e
        cls = [r for r in rows if r["e"] == e and r["f"] == f]
        assert cls, "the LMFDB has no field with e = %d, f = %d" % (e, f)
        have_codes = os.path.exists(os.path.join(HERE, "..", "Cases", "Q%dE%dF%d.lean" % (p, e, f)))
        have_tot = f == 1 and os.path.exists(os.path.join(HERE, "..", "Cases", "Q%dE%d.lean" % (p, n)))
        if e == 1:
            assert len(cls) == 1 and cls[0]["new_label"] == unram[f][0]["new_label"]
            classes.append((e, f, "unram", cls[0]))
        elif have_tot and not have_codes:
            # a class over Z_p, checked by trees (`gen_case.py`)
            cls, polys, _, _, _, _ = prepare_class(p, n, cls)
            d = parse_poly(cls[0]["unram"])
            assert all(r["unram"] == cls[0]["unram"] for r in cls)
            assert d.get((0, 1)) == 1 and set(d) <= {(0, 0), (0, 1)}, cls[0]["unram"]
            a = d.get((0, 0), 0)
            assert 0 <= a
            for r, q in zip(cls, polys):
                assert r["coeffs"] == q + [1], "an Eisenstein polynomial is not the defining polynomial"
            classes.append((e, f, "tot", (len(cls), a, cls[0]["unram"])))
        elif have_codes:
            # a class over Z_p[t]/(nu), any f: trees (`gen_rel.py`) or the power test (`gen_tame.py`)
            assert all(r["unram"] == cls[0]["unram"] for r in cls)
            d = parse_poly(cls[0]["unram"])
            assert [d.get((0, i), 0) for i in range(f)] == unram[f][1], "the unramified polynomials differ"
            classes.append((e, f, "codes", (len(cls), cls[0]["unram"])))
        else:
            # which method: the power test for a tame class, trees otherwise
            if e % p != 0:
                missing.append("gen_tame.py %d %d %d" % (p, e, f))
            elif f == 1:
                missing.append("gen_case.py %d %d" % (p, n))
            else:
                missing.append("gen_rel.py %d %d %d" % (p, e, f))
            classes.append((e, f, "missing", None))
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
        fs = sorted({f for n in ns for f in range(1, n + 1) if n % f == 0})
        unrams[p] = {f: load_unram(p, f) for f in fs}
        os.makedirs(os.path.join(HERE, "..", "Unram", "Q%d" % p), exist_ok=True)
        out = ["import Enumeration.Checker", "", "/-!",
               "# The unramified polynomials of `ℚ_%d`: data and computation" % p,
               "",
               "The polynomials that the LMFDB uses for the unramified extensions of `ℚ_%d` (table" % p,
               "`lf_fields`, column `unram`; retrieved %s), and the kernel's computation of the test" % date,
               "`irredOK` (Rabin's test) on each. `nu f` lists the coefficients of `t ^ (f - 1), …, t, 1`",
               "(highest first, without the leading coefficient `1`). `inv f` lists, for each maximal",
               "proper divisor `d` of `f`, the inverse of `t ^ (%d ^ d) - t` modulo %d and `nu f`, which the" % (p, p),
               "test only has to multiply. The inverses are found by the generator; a wrong one makes the",
               "test fail. The arithmetic is on packed numbers (`packedRes`). Generated by",
               "`%s`." % cmd,
               "",
               "This file imports only `Enumeration.Checker`, so that the Lean kernel evaluates the tests in a",
               "small environment.",
               "-/", "", "namespace Enumeration.Unram.Q%d" % p, ""]
        thms = ["import Enumeration.Packed", "import Enumeration.Unram.Q%d.Check" % p, "", "/-!",
                "# The unramified polynomials of `ℚ_%d` are irreducible modulo %d" % (p, p),
                "",
                "`irred f`: the polynomial `Enumeration.Unram.Q%d.nu f` is irreducible modulo %d, by the" % (p, p),
                "kernel's computation of Rabin's test in `Enumeration.Unram.Q%d.Check`. Generated by" % p,
                "`%s`." % cmd,
                "-/", "", "namespace Enumeration.Unram.Q%d" % p, ""]
        for f in fs:
            u, nu = unrams[p][f]
            invs = ", ".join("(%d, [%s])" % (d, ", ".join(map(str, v))) for d, v in inverses(p, f, nu))
            out += ["/-- `%s`, LMFDB label `%s`. -/" % (u["unram"], u["new_label"])]
            out += wrap("def nu%d : List Nat := [%s]" % (f, ", ".join(str(a) for a in reversed(nu))))
            out += wrap("def inv%d : List (Nat × List Nat) := [%s]" % (f, invs))
            out += ["theorem irredOK_nu%d : irredOK (packedRes %d nu%d) %d nu%d inv%d = true := by"
                    % (f, p, f, p, f, f),
                    "  decide +kernel",
                    ""]
            thms += ["theorem irred%d : Irreducible (nuBar %d nu%d) :=" % (f, p, f),
                     "  irreducible_of_irredOK_packed irredOK_nu%d" % f]
        out.append("end Enumeration.Unram.Q%d" % p)
        thms += ["", "end Enumeration.Unram.Q%d" % p]
        open(os.path.join(HERE, "..", "Unram", "Q%d" % p, "Check.lean"), "w").write("\n".join(out) + "\n")
        open(os.path.join(HERE, "..", "Unram", "Q%d.lean" % p), "w").write("\n".join(thms) + "\n")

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
    table, list_table, not_linked = [], [], []
    for p, ns in spec:
        imports = ["import Enumeration.Link", "import Enumeration.Unram.Q%d" % p]
        linkable = {}
        for n in ns:
            linkable[n] = True
            for e, f, kind, _ in pairs[(p, n)]:
                if kind == "tot":
                    imports.append("import Enumeration.Cases.Q%dE%d" % (p, n))
                elif kind == "codes":
                    imports.append("import Enumeration.Cases.Q%dE%dF%d" % (p, e, f))
                    if f == 1:
                        pass
                    elif os.path.exists(os.path.join(HERE, "..", "Cases", "Q%dE%dF%d" % (p, e, f),
                                                     "Link.lean")):
                        imports.append("import Enumeration.Cases.Q%dE%dF%d.Link" % (p, e, f))
                    else:
                        linkable[n] = False
                        not_linked.append("(%d, %d): class (e, f) = (%d, %d)" % (n, p, e, f))
        out = imports + ["", "/-!",
                         "# The extensions of `ℚ_%d`, degree by degree" % p,
                         "",
                         "Data of the LMFDB (table `lf_fields`; retrieved %s). Generated by" % date,
                         "`%s`." % cmd,
                         "",
                         "For a degree `n`, `deg n` lists the fields class by class, by increasing ramification",
                         "index `e`, each field as an unramified polynomial and an Eisenstein polynomial over it",
                         "with integer coefficients (`Enumeration.Entry`; the LMFDB's columns `unram` and",
                         "`eisen`), and `complete n` says that these lists together are a complete list without",
                         "repetition of the extensions of degree `n` of `ℚ_%d` (`Enumeration.IsCompletePair`)." % p,
                         "",
                         "The checker works with natural numbers. The polynomials of the classes with `e > 1`",
                         "have no negative coefficient in the LMFDB, so their entries are the checker's lists",
                         "read as integers (`Enumeration.Entry.ofNat`). The entry of an unramified field has the",
                         "LMFDB's `x - %d`, written out." % p,
                         "",
                         "`coeffs n` lists, in the same order, the polynomials over `ℤ` of the LMFDB's column",
                         "`coeffs`, and `linked n` says that each of them is a defining polynomial of the fields",
                         "of its entry (`Enumeration.IsLinkedPair`). For `e = 1` it is the unramified polynomial",
                         "and for `f = 1` the Eisenstein polynomial; the other classes have a file `Link.lean`.",
                         "With `complete n`: every extension of degree `n` is generated by a root of exactly one",
                         "of these polynomials (`Enumeration.IsCompletePair.existsUnique_root`).",
                         "",
                         "For a prime degree `n`, `polys n` is in addition the list of the LMFDB's defining",
                         "polynomials (column `coeffs`): the unramified polynomial, then the Eisenstein",
                         "polynomials of the totally ramified class in the order of `Enumeration.Q%dE‹n›.listed`;" % p,
                         "`completeList n` says that it is a complete list without repetition",
                         "(`Enumeration.IsCompleteList`).",
                         "-/", "", "namespace Enumeration.Pairs.Q%d" % p, ""]
        for n in ns:
            classes = pairs[(p, n)]
            total, doc, lists, proofs, clists, cproofs = 0, [], [], [], [], []
            for e, f, kind, data in classes:
                if kind == "unram":
                    clists.append("[(Unram.Q%d.nu%d.reverse ++ [1]).map Nat.cast]" % (p, f))
                    cproofs.append([".cons (isDefiningPoly_unram _ _) .nil"])
                elif kind == "codes" and f == 1:
                    cls = "Q%dE%dF%d" % (p, e, f)
                    clists.append("%s.listed.map fun phi => (phi.flatten ++ [1]).map Nat.cast" % cls)
                    cproofs.append(["forall₂_isDefiningPoly_codes _ %s.classOK_listed" % cls])
                elif kind == "codes":
                    cls = "Q%dE%dF%d" % (p, e, f)
                    clists.append("%s.coeffs.map (List.map Nat.cast)" % cls)
                    cproofs.append(["forall₂_isDefiningPoly_class Unram.Q%d.irred%d %s.conjOK_conjs"
                                    % (p, f, cls),
                                    "  %s.classOK_listed %s.linksOK_listed" % (cls, cls)])
                else:
                    clists.append("Q%dE%d.listed.map fun phi => (phi ++ [1]).map Nat.cast" % (p, n))
                    cproofs.append(["forall₂_isDefiningPoly_tot %d _" % data[1]])
                if kind == "unram":
                    total += 1
                    doc.append("* `e = 1`, `f = %d`: the unramified field `%s`, with `%s`;"
                               % (f, data["new_label"], data["eisen"]))
                    lists.append("[(Unram.Q%d.nu%d.map Nat.cast, [[%s]])]"
                                 % (p, f, ", ".join(["0"] * (f - 1) + [str(-p)])))
                    proofs.append(["isCompleteClass_unram Unram.Q%d.irred%d _" % (p, f)])
                elif kind == "codes":
                    cls = "Q%dE%dF%d" % (p, e, f)
                    data = data[0]
                    total += data
                    doc.append("* `e = %d`, `f = %d`: the %d fields of `%s.listed`, over `Unram.Q%d.nu%d`;"
                               % (e, f, data, cls, p, f))
                    lists.append("%s.listed.map fun phi => Entry.ofNat Unram.Q%d.nu%d phi" % (cls, p, f))
                    proofs.append(["isCompleteClass_rel Unram.Q%d.irred%d %s.conjOK_conjs" % (p, f, cls),
                                   "  %s.classOK_listed %s.bound" % (cls, cls)])
                else:
                    cls = "Q%dE%d" % (p, n)
                    N, a, ustr = data
                    total += N
                    doc.append("* `e = %d`, `f = 1`: the %d fields of `%s.listed`, over `%s` as in the LMFDB."
                               % (e, N, cls, ustr))
                    lists.append("%s.listed.map fun phi => Entry.ofNat [%d] (phi.map fun b => [b])" % (cls, a))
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
            table.append((n, p, total))
            if linkable[n]:
                out += ["/-- The LMFDB's defining polynomials of the %d extensions of degree %d of `ℚ_%d`, in the"
                        % (total, n, p),
                        "order of `deg%d`: the coefficients of `1, x, …, x ^ %d`. -/" % (n, n),
                        "def coeffs%d : List (List (List ℤ)) := [" % n]
                out += ["  %s%s" % (l, "," if i < len(clists) - 1 else "") for i, l in enumerate(clists)]
                out += ["]",
                        "theorem linked%d : IsLinkedPair %d coeffs%d deg%d :=" % (n, p, n, n),
                        "  isLinkedPair_of_classes"]
                for i, pr in enumerate(cproofs):
                    head = "    (" if i == 0 else "      "
                    out.append("%s.cons (%s%s" % (head, pr[0], ") <|" if len(pr) == 1 else ""))
                    for extra in pr[1:]:
                        out.append("      %s) <|" % extra)
                out += ["      .nil)", ""]
            if is_prime(n) and classes[1][2] == "tot":
                u = unrams[p][n][0]
                nram = classes[1][3][0]
                cls = "Q%dE%d" % (p, n)
                out += ["/-- The defining polynomials of the %d extensions of degree %d of `ℚ_%d`: that of"
                        % (1 + nram, n, p),
                        "`%s` and the %d of `%s.listed`. -/" % (u["new_label"], nram, cls),
                        "def polys%d : List (List ℕ) := Unram.Q%d.nu%d.reverse :: %s.listed" % (n, p, n, cls),
                        "theorem completeList%d : IsCompleteList %d %d polys%d :=" % (n, p, n, n),
                        "  isCompleteList_prime (by norm_num) Unram.Q%d.irred%d rfl %s.classOK_listed"
                        % (p, n, cls),
                        "    %s.trieOK_listed %s.check" % (cls, cls),
                        ""]
                list_table.append((n, p, 1 + nram))
        out.append("end Enumeration.Pairs.Q%d" % p)
        open(os.path.join(HERE, "..", "Pairs", "Q%d.lean" % p), "w").write("\n".join(out) + "\n")

    # ---- the tables ----------------------------------------------------------------------
    table.sort()
    list_table.sort()
    out = ["import Enumeration.Pairs.Q%d" % p for p, _ in spec]
    out += ["", "/-!",
            "# The table of the pairs `(n, p)` that are complete",
            "",
            "`table` has one row `(n, p, classes)` for each pair treated so far, and `table_complete`",
            "says that every row is a complete list, without repetition, of the extensions of degree",
            "`n` of `ℚ_p`, each field being given as in the LMFDB by an unramified polynomial and an",
            "Eisenstein polynomial over it (`Enumeration.IsCompleteTable`). Rows: %d; fields: %d."
            % (len(table), sum(t[2] for t in table)),
            "",
            "`listTable` has one row `(n, p, polys)` for each pair of prime degree, where every field is",
            "also given by one polynomial over `ℤ_p`, the LMFDB's defining polynomial, and",
            "`listTable_complete` says that every row is a complete list without repetition",
            "(`Enumeration.IsCompleteListTable`). Rows: %d; fields: %d."
            % (len(list_table), sum(t[2] for t in list_table)),
            "",
            "Generated by `%s`." % cmd,
            "-/", "", "namespace Enumeration", "",
            "/-- The rows `(n, p, classes)`. -/",
            "def table : List (ℕ × ℕ × List (List Entry)) := ["]
    for i, (n, p, N) in enumerate(table):
        out.append("  (%d, %d, Pairs.Q%d.deg%d)%s  -- %d fields" % (n, p, p, n, "," if i < len(table) - 1 else "", N))
    out += ["]", "",
            "/-- **Every row of the table is a complete list.** -/",
            "theorem table_complete : IsCompleteTable table :="]
    for n, p, _ in table:
        out.append("  .cons Pairs.Q%d.complete%d <|" % (p, n))
    out += ["  .nil", "",
            "/-- The rows `(n, p, polys)` of the pairs of prime degree. -/",
            "def listTable : List (ℕ × ℕ × List (List ℕ)) := ["]
    for i, (n, p, N) in enumerate(list_table):
        out.append("  (%d, %d, Pairs.Q%d.polys%d)%s  -- %d fields"
                   % (n, p, p, n, "," if i < len(list_table) - 1 else "", N))
    out += ["]", "",
            "/-- **Every row of the table of prime degrees is a complete list of polynomials.** -/",
            "theorem listTable_complete : IsCompleteListTable listTable :="]
    for n, p, _ in list_table:
        out.append("  .cons Pairs.Q%d.completeList%d <|" % (p, n))
    out += ["  .nil", "", "end Enumeration"]
    open(os.path.join(HERE, "..", "Pairs.lean"), "w").write("\n".join(out) + "\n")
    print("%d pairs, %d fields; of prime degree: %d pairs, %d fields"
          % (len(table), sum(t[2] for t in table), len(list_table), sum(t[2] for t in list_table)))
    if not_linked:
        print("no theorem `linked` for the pairs with these classes (no file `Link.lean`):")
        for m in not_linked:
            print("  " + m)


if __name__ == "__main__":
    main()
