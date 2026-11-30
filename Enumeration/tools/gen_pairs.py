#!/usr/bin/env python3
"""Generate the Lean files of whole pairs (n, p) from the LMFDB.

    python3 Enumeration/tools/gen_pairs.py P:N[,N...] [P:N[,N...] ...] [--date D] [--cache DIR]
    python3 Enumeration/tools/gen_pairs.py --all [--date D] [--cache DIR]

for example `gen_pairs.py 2:2,4 3:2,3 5:5`. All the pairs are given in one call, and it writes,
for each prime P,

    Enumeration/Unram/Q{P}/Check.lean  the unramified polynomials of Q_P, their irreducibility
                                       tests and the conjugates of t
    Enumeration/Unram/Q{P}.lean        their irreducibility modulo P, as theorems
    Enumeration/TameCases/Q{P}.lean    the tame classes of the pairs: data and power tests
    Enumeration/Pairs/Q{P}.lean        the lists and the theorems of each pair (N, P)

and `Enumeration/Pairs.lean`, the table of the pairs and its theorem.

The file `Enumeration/Unram/Q{P}/Check.lean` has what the pairs of the table of 2026-11-21 need
(all the pairs but `LATER_PAIRS`), and stays so: every class with f > 1 of the prime imports it,
and Lake checks a class again when a file that it imports changes (in November 2026 that was 43
hours of the kernel for the 18 such classes, and 19 hours of `native_decide`). What a pair that
came into the table later needs beyond it goes, in the same form and the same namespace, to

    Enumeration/UnramMore/Q{P}/Check.lean   more unramified polynomials, more conjugates of t
    Enumeration/UnramMore/Q{P}.lean         the irreducibility of these polynomials modulo P

which no class imports: a class with f > 1 has f at most 11, and the first file has these degrees.
A file of `Enumeration/Unram` that exists is never written again, not even its comment with the
date: the script compares what it would write with what the file has apart from that comment (the
imports and everything from the namespace on), and stops before it writes anything if they differ
(`--rewrite-unram` writes these files anyway).

The extensions of degree N of Q_P fall into classes (e, f) with e f = N. The method of a class
is decided by the class alone:

* e = 1: the unramified field; its polynomial is irreducible modulo P (Rabin's test).
* A class with a file of its own, generated before, is checked by trees:
      Cases/Q{P}E{e}F{f}.lean   a list over Z_P[t]/(nu) with root bounds (`gen_rel.py P e f`)
      Cases/Q{P}E{N}.lean       a list over Z_P (`gen_case.py P N`, f = 1)
* Any other tame class (P does not divide e) is checked by the power test, and its data goes
  to the file of the tame classes of P. Its polynomials must be binomials x^e + P a.
* A wild class (P divides e) without a file is missing. With explicit pairs the script writes
  the unramified polynomials (which the class generators need), proposes the commands and
  stops. With `--all` it leaves that pair out and says so.

`--all` treats every prime below 200 and every degree up to 23 in this way.

* Every field is given by an unramified polynomial and an Eisenstein polynomial over it with
  integer coefficients (`Entry`), class by class, and the theorem of a pair is an
  `IsCompletePair`. All the pairs are the rows of the table `table`.
* For a prime N whose totally ramified class is checked by trees over Z_P, every field is also
  given by one polynomial over Z_P, and the theorem is an `IsCompleteList`. These pairs are the
  rows of the table `listTable`.

The entries must be the LMFDB's text. The script stops if a polynomial of a class with e > 1 has
a negative coefficient (the checker's lists are natural numbers), or if the Eisenstein polynomial
of an unramified field is not `x - P`. In the LMFDB of 2026-11-20 no row is refused: no `unram`
and no `eisen` with e > 1 has a negative coefficient, and every `eisen` with e = 1 is `x - p`.

For each pair the script also writes the LMFDB's defining polynomials over Z (column `coeffs`)
and the theorem that each is a defining polynomial of the fields of its entry (`IsLinkedPair`).
For e = 1 and for f = 1 it checks that `coeffs` is the unramified, respectively the Eisenstein
polynomial. A class with e > 1 and f > 1 needs the file written by `gen_link.py P e f`; without
it the pair gets no such theorem and the script says so.

`--cache DIR` keeps the answers of the LMFDB in DIR and reuses them.

`--native P:N[,N...] ...` is for the pairs with a wild class that is too large for the kernel,
whose wild classes are checked by `native_decide` (`gen_case.py --native`, `gen_rel.py --native`,
run before). All these pairs are given in one call. Their files go to the library
EnumerationNative, in the same layout:

    EnumerationNative/Unram/Q{P}/Check.lean  the unramified polynomials and the conjugates of t
    EnumerationNative/Unram/Q{P}.lean        that Enumeration does not have
    EnumerationNative/TameCases/Q{P}.lean    the tame classes of these pairs
    EnumerationNative/Pairs/Q{P}.lean        the lists and the theorems of each pair
    EnumerationNative/Pairs.lean             `nativeTable`, and the table of all the pairs

No file of Enumeration is written: a new unramified polynomial in `Enumeration/Unram/Q{P}/Check.lean`
would make Lake check again every class with f > 1 of that prime. The unramified class and the
tame classes of these pairs are checked by the kernel, as everywhere. `--all` leaves these pairs
out, as before, and gives the files of Enumeration byte for byte.

Nothing here is trusted by Lean. The theorems are about the lists as they are written in the files:
a list that is not complete, or that has a field twice, makes the build fail. That the lists are
the LMFDB's is how they are made here, and is not proved.
"""
import argparse
import datetime
import hashlib
import json
import os
import re
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from gen_case import run_sql, parse_poly, prepare_class  # noqa: E402
from gen_rel import GR, lean  # noqa: E402
import native  # noqa: E402

HERE = os.path.dirname(os.path.abspath(__file__))
LIB = "Enumeration"               # the library written: the prefix of its modules ...
ROOT = os.path.join(HERE, "..")   # ... and its folder; `--native` writes EnumerationNative
COLS = "p, n, e, f, c, aut, new_label, unram, eisen, coeffs"
C = 2            # the precision of the tame classes: the shape of a binomial is seen modulo p^2
MAXN = 23        # the LMFDB lists the extensions of degree up to 23 ...
MAXP = 200       # ... of Q_p for the primes p below 200
CACHE = None


def sql(query):
    """A query to the LMFDB, kept in the cache directory if there is one."""
    if CACHE is None:
        return run_sql(query)
    path = os.path.join(CACHE, hashlib.sha256(query.encode()).hexdigest()[:24] + ".json")
    if os.path.exists(path):
        return json.load(open(path))["rows"]
    rows = run_sql(query)
    json.dump({"sql": query, "rows": rows}, open(path, "w"))
    return rows


def fields(n):
    return "field" if n == 1 else "%d fields" % n


def is_prime(n):
    return n >= 2 and all(n % k for k in range(2, n))


def wrap(text, width=100, indent="  "):
    """Break a line at spaces, the continuation lines indented."""
    words = text.split(" ")
    lines, cur = [], words[0]
    for w in words[1:]:
        if len(cur) + 1 + len(w) > width:
            lines.append(cur)
            cur = indent + w
        else:
            cur += " " + w
    return lines + [cur]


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


def conjugates(p, f, nu):
    """The codes of the f roots of nu modulo p^C, each as its coefficients of t^(f-1), ..., 1."""
    if f == 1:
        return [[(-nu[0]) % p ** C]]
    return [list(reversed(s)) for s in GR(p, C, nu + [1]).conjugates()]


def parse_unram(u, f, p):
    """The coefficients of 1, t, ..., t^(f-1) of an unramified polynomial."""
    d = parse_poly(u)
    assert d.get((0, f)) == 1 and all(k[0] == 0 and 0 <= k[1] <= f for k in d), u
    nu = [d.get((0, i), 0) for i in range(f)]
    assert all(0 <= a < p for a in nu), u
    return nu


def load_prime(p):
    """What the LMFDB has for Q_p: the number of fields of each class (n, e, f), the unramified
    fields {f: (row, nu)} and the fields of the tame classes {(e, f): rows}."""
    counts = {(r["n"], r["e"], r["f"]): r["cnt"] for r in sql(
        "SELECT n, e, f, COUNT(*) AS cnt FROM lf_fields WHERE p=%d GROUP BY n, e, f" % p)}
    assert all(e * f == n for n, e, f in counts)
    unram = {}
    for u in sql("SELECT %s FROM lf_fields WHERE p=%d AND e=1" % (COLS, p)):
        f = u["f"]
        assert f not in unram and u["n"] == f and u["c"] == 0, "expected one unramified field"
        assert parse_poly(u["eisen"]) == {(1, 0): 1, (0, 0): -p}, u["eisen"]
        nu = parse_unram(u["unram"], f, p)
        assert u["coeffs"] == nu + [1], "the unramified polynomial is not the defining polynomial"
        unram[f] = (u, nu)
    assert all(counts[(f, 1, f)] == 1 for f in unram)
    tame = {}
    for r in sql("SELECT %s FROM lf_fields WHERE p=%d AND e>1 AND MOD(e, %d) <> 0" % (COLS, p, p)):
        tame.setdefault((r["e"], r["f"]), []).append(r)
    for (e, f), rows in tame.items():
        rows.sort(key=lambda r: (r["c"], r["new_label"]))
        assert len(rows) == counts[(e * f, e, f)]
    return counts, unram, tame


def prepare_tame(p, e, f, rows, nu):
    """The binomials x^e + p a of a tame class, in the LMFDB's order: each as the list of the
    codes of its coefficients of 1, x, ..., x^(e-1), a code being the list of the coefficients
    of t^(f-1), ..., 1. Also whether `coeffs` is the Eisenstein polynomial (f = 1)."""
    assert e % p != 0 and e >= 2
    M = p ** C
    polys = []
    for r in rows:
        assert parse_unram(r["unram"], f, p) == nu, "the unramified polynomials differ"
        assert r["c"] == f * (e - 1), "not a tame discriminant: " + r["new_label"]
        d = parse_poly(r["eisen"])
        assert d.get((e, 0)) == 1 and all(k[0] in (0, e) for k in d), "not a binomial: " + r["eisen"]
        assert all(0 <= k[1] < f for k in d if k[0] == 0), r["eisen"]
        a0 = [d.get((0, j), 0) for j in range(f - 1, -1, -1)]
        assert all(0 <= v < M and v % p == 0 for v in a0), r["eisen"]
        assert any(v % (p * p) for v in a0), r["eisen"]
        if f == 1:
            assert r["coeffs"] == a0 + [0] * (e - 1) + [1], \
                "an Eisenstein polynomial is not the defining polynomial"
        polys.append([a0] + [[0] * f for _ in range(e - 1)])
    return polys


def load_pair(p, n, counts, unram, tame):
    """The classes of the pair (n, p), by increasing e: tuples (e, f, kind, data), and the
    commands for the missing classes."""
    classes, missing = [], []
    for e in [d for d in range(1, n + 1) if n % d == 0]:
        f = n // e
        size = counts.get((n, e, f))
        assert size, "the LMFDB has no field with e = %d, f = %d" % (e, f)
        have_codes = os.path.exists(os.path.join(ROOT, "Cases", "Q%dE%dF%d.lean" % (p, e, f)))
        have_tot = f == 1 and os.path.exists(os.path.join(ROOT, "Cases", "Q%dE%d.lean" % (p, n)))
        if e == 1:
            classes.append((e, f, "unram", unram[f][0]))
        elif have_tot or have_codes:
            if LIB == "Enumeration":
                cls = sql("SELECT %s FROM lf_fields WHERE p=%d AND n=%d AND e=%d ORDER BY c, new_label"
                          % (COLS, p, n, e))
            else:
                # a long class: in pages, counted
                cls = native.fetch("p=%d AND n=%d AND e=%d" % (p, n, e), COLS, CACHE)
                cls.sort(key=lambda r: (r["c"], r["new_label"]))
            assert len(cls) == size and all(r["unram"] == cls[0]["unram"] for r in cls)
            if have_codes:
                # a class over Z_p[t]/(nu) checked by trees (`gen_rel.py`)
                assert parse_unram(cls[0]["unram"], f, p) == unram[f][1], \
                    "the unramified polynomials differ"
                classes.append((e, f, "codes", (size, cls[0]["unram"])))
            else:
                # a class over Z_p checked by trees (`gen_case.py`)
                cls, polys, _, _, _, _ = prepare_class(p, n, cls)
                d = parse_poly(cls[0]["unram"])
                assert d.get((0, 1)) == 1 and set(d) <= {(0, 0), (0, 1)}, cls[0]["unram"]
                a = d.get((0, 0), 0)
                assert 0 <= a
                for r, q in zip(cls, polys):
                    assert r["coeffs"] == q + [1], "an Eisenstein polynomial is not the defining polynomial"
                classes.append((e, f, "tot", (size, a, cls[0]["unram"])))
        elif e % p != 0:
            classes.append((e, f, "tame", (size, tame[(e, f)])))
        else:
            missing.append("gen_case.py %d %d" % (p, n) if f == 1 else "gen_rel.py %d %d %d" % (p, e, f))
            classes.append((e, f, "missing", (size, None)))
    assert sum(counts[k] for k in counts if k[0] == n) == sum(
        (1 if kind == "unram" else data[0]) for _, _, kind, data in classes)
    return classes, missing


def poly_lines(p, f, unram):
    """The unramified polynomial of degree f, with the kernel's computation of Rabin's test."""
    u, nu = unram[f]
    invs = ", ".join("(%d, [%s])" % (d, ", ".join(map(str, v))) for d, v in inverses(p, f, nu))
    out = wrap("/-- `%s`, LMFDB label `%s`. -/" % (u["unram"], u["new_label"]), indent="")
    out += wrap("def nu%d : List Nat := [%s]" % (f, ", ".join(str(a) for a in reversed(nu))))
    out += wrap("def inv%d : List (Nat × List Nat) := [%s]" % (f, invs))
    out += ["theorem irredOK_nu%d : irredOK (packedRes %d nu%d) %d nu%d inv%d = true := by"
            % (f, p, f, p, f, f),
            "  decide +kernel"]
    return out


def conj_lines(p, f, unram):
    """The conjugates of t for the unramified polynomial of degree f, with the kernel's test."""
    out = wrap("def conj%d : List (List Nat) := %s" % (f, lean(conjugates(p, f, unram[f][1]))))
    out += ["theorem conjOK_nu%d : conjOK %d %d nu%d conj%d = true := by decide +kernel"
            % (f, p, C, f, f)]
    return out


def irred_lines(p, f):
    return ["theorem irred%d : Irreducible (nuBar %d nu%d) :=" % (f, p, f),
            "  irreducible_of_irredOK_packed irredOK_nu%d" % f]


def more_dirs():
    """Where more unramified polynomials are: (module prefix, folder) of `UnramMore` of
    Enumeration, and of `Unram` of the library written if that is another one."""
    dirs = [("Enumeration.UnramMore", os.path.join(HERE, "..", "UnramMore"))]
    if LIB != "Enumeration":
        dirs.append(("%s.Unram" % LIB, os.path.join(ROOT, "Unram")))
    return dirs


def has_unram(folder, p):
    """What a file `Q{p}/Check.lean` of unramified polynomials has: the degrees of its polynomials
    and of its conjugates; nothing if there is no such file."""
    path = os.path.join(folder, "Q%d" % p, "Check.lean")
    if not os.path.exists(path):
        return set(), set()
    text = open(path).read()
    return ({int(m) for m in re.findall(r"^def nu(\d+) ", text, re.M)},
            {int(m) for m in re.findall(r"^theorem conjOK_nu(\d+) ", text, re.M)})


def kernel_unram(p):
    """What the files of Enumeration have for Q_p, in `Unram` and in `UnramMore`: the degrees of
    the polynomials and of the conjugates."""
    fs, conj = has_unram(os.path.join(HERE, "..", "Unram"), p)
    more_fs, more_conj = has_unram(os.path.join(HERE, "..", "UnramMore"), p)
    return fs | more_fs, conj | more_conj


def more_modules(p, conj_fs=None):
    """The modules with more unramified polynomials of Q_p that exist: `….Q{p}`, with the
    theorems `irred f`, which imports the data `….Q{p}.Check`; the latter itself where there are
    conjugates and no polynomial. With `conj_fs`, residue degrees: the modules `….Q{p}.Check`
    that have the conjugates of `t` for one of them."""
    out = []
    for prefix, folder in more_dirs():
        fs, conj = has_unram(folder, p)
        if conj_fs is not None:
            if conj & set(conj_fs):
                out.append("%s.Q%d.Check" % (prefix, p))
        elif fs:
            out.append("%s.Q%d" % (prefix, p))
        elif conj:
            out.append("%s.Q%d.Check" % (prefix, p))
    return out


def write_unram_more(p, fs, conj_fs, unram, date, cmd):
    """The unramified polynomials `fs` and the conjugates `conj_fs` that
    `Enumeration/Unram/Q{p}` does not have: in `Enumeration/UnramMore`, or, for the pairs checked
    by `native_decide`, what Enumeration does not have at all, in `EnumerationNative/Unram`. The
    file `Enumeration/Unram/Q{p}/Check.lean` is not written again, so nothing that imports it is
    checked again. Without `fs` and `conj_fs` there is no file."""
    prefix, folder = more_dirs()[-1]
    check = os.path.join(folder, "Q%d" % p, "Check.lean")
    thm = os.path.join(folder, "Q%d.lean" % p)
    if not fs and not conj_fs:
        for path in (check, thm):
            if os.path.exists(path):
                os.remove(path)
        return
    os.makedirs(os.path.dirname(check), exist_ok=True)
    before = ["Enumeration.Unram.Q%d" % p]
    if LIB != "Enumeration" and any(has_unram(more_dirs()[0][1], p)):
        before.append("Enumeration.UnramMore.Q%d" % p)
    out = ["import %s.Check" % m for m in before] + ["", "/-!",
           "# More unramified polynomials of `ℚ_%d`: data and computation" % p, ""]
    what = (["the polynomials `nu f` of the degrees %s with the test `irredOK`"
             % ", ".join(map(str, fs))] if fs else []) + (
            ["the conjugates `conj f` of `t` for the residue degrees %s, which a tame class of these "
             "pairs needs, with the test `conjOK`" % ", ".join(map(str, sorted(conj_fs)))]
            if conj_fs else [])
    out += native.para(
        "What the pairs %s need beyond %s, in the same form and in the same namespace, checked by "
        "the kernel in the same way (data of the LMFDB, table `lf_fields`, column `unram`; retrieved "
        "%s): %s. They are in a file of their own so that `Enumeration.Unram.Q%d.Check` is not "
        "written again: Lake would then check again every class that imports it. Generated by `%s`."
        % ("that came into `Enumeration.table` after 2026-11-21" if LIB == "Enumeration"
           else "of `%s`" % LIB,
           " and ".join("`%s.Check`" % m for m in before), date, ", and ".join(what), p, cmd))
    out += ["-/", "", "namespace Enumeration.Unram.Q%d" % p, ""]
    for f in fs:
        out += poly_lines(p, f, unram) + [""]
    for f in sorted(conj_fs):
        out += conj_lines(p, f, unram) + [""]
    out.append("end Enumeration.Unram.Q%d" % p)
    open(check, "w").write("\n".join(out) + "\n")
    if not fs:
        if os.path.exists(thm):
            os.remove(thm)
        return
    thms = ["import Enumeration.Packed", "import Enumeration.Unram.Q%d" % p,
            "import %s.Q%d.Check" % (prefix, p), "", "/-!",
            "# More unramified polynomials of `ℚ_%d` are irreducible modulo %d" % (p, p), ""]
    thms += native.para(
        "`irred f` for the degrees %s: the polynomial `Enumeration.Unram.Q%d.nu f` is irreducible "
        "modulo %d, by the kernel's computation of Rabin's test in `%s.Q%d.Check`. Generated by "
        "`%s`." % (", ".join(map(str, fs)), p, p, prefix, p, cmd))
    thms += ["-/", "", "namespace Enumeration.Unram.Q%d" % p, ""]
    for f in fs:
        thms += irred_lines(p, f)
    thms += ["", "end Enumeration.Unram.Q%d" % p]
    open(thm, "w").write("\n".join(thms) + "\n")


def without_comment(text):
    """A file of unramified polynomials without the comment at its head, which has the date and
    the command: its imports, and everything from the namespace on."""
    return text[:text.index("\n/-!")] + text[text.index("\nnamespace Enumeration.Unram."):]


def write_unram(p, fs, conj_fs, unram, date, cmd, rewrite=False):
    """`Enumeration/Unram/Q{p}/Check.lean` and `Enumeration/Unram/Q{p}.lean`, as the list of the
    files to write, (path, text). Every class with f > 1 of the prime imports the first, and
    Lake checks a class again when a file that it imports changes, were it only the date in
    its header. So a file that exists is not written again: it keeps the date and the command
    of the day it was written, and what would be written now must be what it has apart from
    that comment (the imports, the polynomials, the inverses, the conjugates, the tests). If it
    is not, the script stops, and nothing is written yet. `rewrite` (`--rewrite-unram`) writes
    the files anyway."""
    out = ["import Enumeration.Checker", "", "/-!",
           "# The unramified polynomials of `ℚ_%d`: data and computation" % p,
           "",
           "The polynomials that the LMFDB uses for the unramified extensions of `ℚ_%d` (table" % p,
           "`lf_fields`, column `unram`; retrieved %s), and the kernel's computation of the test" % date,
           "`irredOK` (Rabin's test) on each. `nu f` lists the coefficients of `t ^ (f - 1), …, t, 1`",
           "(highest first, without the leading coefficient `1`). `inv f` lists, for each maximal",
           "proper divisor `d` of `f`, the inverse of `t ^ (%d ^ d) - t` modulo %d and `nu f`, which the" % (p, p),
           "test only has to multiply. The arithmetic is on packed numbers (`packedRes`).",
           "",
           "`conj f` lists the `f` roots of `nu f` in `ℤ_%d[t] / (nu f)` modulo `%d ^ %d` (the conjugates" % (p, p, C),
           "of `t`), each as its coefficients of `t ^ (f - 1), …, 1`, and `conjOK_nu f` is the kernel's",
           "computation of the test `conjOK` on them. They serve the tame classes with residue degree",
           "`f`, and are present for those `f` only.",
           "",
           "The inverses and the conjugates are found by the generator; a wrong one makes its test",
           "fail. Generated by `%s`." % cmd,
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
        out += poly_lines(p, f, unram)
        if f in conj_fs:
            out += conj_lines(p, f, unram)
        out.append("")
        thms += irred_lines(p, f)
    out.append("end Enumeration.Unram.Q%d" % p)
    thms += ["", "end Enumeration.Unram.Q%d" % p]
    todo = []
    for path, lines in ((os.path.join(HERE, "..", "Unram", "Q%d" % p, "Check.lean"), out),
                        (os.path.join(HERE, "..", "Unram", "Q%d.lean" % p), thms)):
        text = "\n".join(lines) + "\n"
        if rewrite or not os.path.exists(path):
            todo.append((path, text))
        elif without_comment(open(path).read()) != without_comment(text):
            sys.exit("%s would change, apart from the comment at its head. Lake would then check "
                     "again every class with f > 1 of Q_%d. Nothing is written. If that is "
                     "meant: --rewrite-unram."
                     % (os.path.relpath(path), p))
    return todo


def write_tame(p, tame_classes, unram, date, cmd):
    """The file of the tame classes of Q_p: `tame_classes` lists (e, f, rows)."""
    path = os.path.join(ROOT, "TameCases", "Q%d.lean" % p)
    if not tame_classes:
        if os.path.exists(path):
            os.remove(path)
        return
    os.makedirs(os.path.dirname(path), exist_ok=True)
    nfields = sum(len(rows) for _, _, rows in tame_classes)
    more = more_modules(p, {f for _, f, _ in tame_classes})
    out = ["import Enumeration.TameChecker", "import Enumeration.Unram.Q%d.Check" % p] + [
           "import %s" % m for m in more] + ["", "/-!",
           "# The tame classes of extensions of `ℚ_%d`: data and computation" % p,
           "",
           "The %d fields of the LMFDB (table `lf_fields`; retrieved %s) in %d class%s with" % (
               nfields, date, len(tame_classes), "" if len(tame_classes) == 1 else "es"),
           "ramification index `e` prime to %d. The fields of a class with residue degree `f` are given" % p,
           "by binomials `x ^ e + %d a` over `ℤ_%d[t] / (ν)`, `ν` the polynomial `Unram.Q%d.nu f`. In the" % (p, p, p),
           "namespace `Enumeration.Q%dE‹e›F‹f›` of the class, `listed` holds for each field the" % p,
           "coefficients of `1, x, …, x ^ (e - 1)`, each the list of its coefficients of",
           "`t ^ (f - 1), …, 1` (all zero but the first), and `ws` the numbers of automorphisms.",
           "`classOK_listed` is the kernel's computation of the static check, and `tameOK_listed` that",
           "of the power test `Enumeration.tameOK`, with the residue field on packed numbers",
           "(`packedRes`) and the conjugates `Unram.Q%d.conj f` of `t`." % p,
           "Generated by `%s`." % cmd,
           "",
           "This file imports only the checkers and the unramified polynomials, so that the Lean kernel",
           "evaluates the tests in a small environment.",
           "-/", "", "open Enumeration.Unram.Q%d" % p, ""]
    for e, f, rows in tame_classes:
        polys = prepare_tame(p, e, f, rows, unram[f][1])
        name = "Enumeration.Q%dE%dF%d" % (p, e, f)
        out += ["namespace %s" % name, "", "def listed : List (List (List Nat)) := ["]
        for i, (r, q) in enumerate(zip(rows, polys)):
            entry = "  %s%s" % (lean(q), "," if i < len(rows) - 1 else "")
            label = "-- %d: %s" % (i, r["new_label"])
            if len(entry) + 2 + len(label) <= 100:
                out.append("%s  %s" % (entry, label))
            else:
                out.append("  " + label)
                out += ["  " + x.strip() if k == 0 else "  " + x for k, x in enumerate(wrap(entry, 98))]
        out += ["]"]
        out += wrap("def ws : List Nat := %s" % lean([r["aut"] for r in rows]))
        out += ["theorem classOK_listed :",
                "    classOK (grBase %d %d nu%d) (%d ^ nu%d.length) nu%d.length %d %d listed ws = true := by"
                % (p, C, f, p, f, f, C, e),
                "  decide +kernel",
                "theorem tameOK_listed :",
                "    tameOK (packedRes %d nu%d) %d %d %d nu%d conj%d listed ws = true := by"
                % (p, f, p, C, e, f, f),
                "  decide +kernel", "",
                "end %s" % name, ""]
    open(path, "w").write("\n".join(out[:-1]) + "\n")


def has_bound(p, n):
    """Whether the class with f = 1 of the pair (n, p) is checked by the traversal with rules
    (`gen_case.py --traversal`): its file then proves `bound`, a `NatClassBound`, where a class
    of the first checker has `check` on `trie`."""
    text = open(os.path.join(ROOT, "Cases", "Q%dE%d.lean" % (p, n))).read()
    return re.search(r"^theorem bound :", text, re.M) is not None


def write_pairs(p, ns, pairs, unram, date, cmd):
    """`Enumeration/Pairs/Q{p}.lean`; returns the rows of the two tables and the pairs without
    the theorem `linked`."""
    table, list_table, not_linked = [], [], []
    imports = ["import Enumeration.Link", "import Enumeration.Unram.Q%d" % p] + [
        "import %s" % m for m in more_modules(p)]
    space = "Enumeration.Pairs.Q%d" % p if LIB == "Enumeration" else "Enumeration.Pairs.Native.Q%d" % p
    linkable = {}
    for n in ns:
        linkable[n] = True
        for e, f, kind, _ in pairs[(p, n)]:
            imp = None
            if kind == "tot":
                imp = "import %s.Cases.Q%dE%d" % (LIB, p, n)
            elif kind == "tame":
                imp = "import %s.TameCases.Q%d" % (LIB, p)
                if f > 1:
                    linkable[n] = False
            elif kind == "codes":
                imp = "import %s.Cases.Q%dE%dF%d" % (LIB, p, e, f)
                link = os.path.join(ROOT, "Cases", "Q%dE%dF%d" % (p, e, f), "Link.lean")
                if f > 1 and os.path.exists(link):
                    imports.append("import %s.Cases.Q%dE%dF%d.Link" % (LIB, p, e, f))
                elif f > 1:
                    linkable[n] = False
            if imp and imp not in imports:
                imports.append(imp)
        if not linkable[n]:
            not_linked.append((n, p))
    have_list = any(is_prime(n) and pairs[(p, n)][1][2] == "tot" for n in ns)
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
                     "and for `f = 1` the Eisenstein polynomial; a class with `e > 1` and `f > 1` needs a file",
                     "`Link.lean`, and a degree with such a class without that file has no `coeffs n`.",
                     "With `complete n`: every extension of degree `n` is generated by a root of exactly one",
                     "of these polynomials (`Enumeration.IsCompletePair.existsUnique_root`).",
                     "",
                     "`rows` is the table of the rows `(n, %d, deg n)`, and `rows_complete` says that every" % p,
                     "row is a complete list (`Enumeration.IsCompleteTable`)."]
    if have_list:
        out += ["",
                "For a prime degree `n` whose totally ramified class is checked by trees over `ℤ_%d`," % p,
                "`polys n` is in addition the list of the LMFDB's defining polynomials (column `coeffs`):",
                "the unramified polynomial, then the Eisenstein polynomials in the order of",
                "`Enumeration.Q%dE‹n›.listed`; `completeList n` says that it is a complete list without" % p,
                "repetition (`Enumeration.IsCompleteList`)."]
    if LIB != "Enumeration":
        out += [""] + native.para(
            "These are the degrees with a wild class that is too large for the kernel. The trees of "
            "these classes are checked by `native_decide`, in `%s.Cases`, so the theorems here rest on "
            "the axioms of those computations. The unramified class and the tame classes are checked "
            "by the kernel, as everywhere." % LIB)
    out += ["-/", "", "namespace %s" % space, ""]
    for n in ns:
        classes = pairs[(p, n)]
        total, doc, lists, proofs, clists, cproofs = 0, [], [], [], [], []
        for e, f, kind, data in classes:
            cls = "Q%dE%d" % (p, n) if kind == "tot" else "Q%dE%dF%d" % (p, e, f)
            # the defining polynomials
            if kind == "unram":
                clists.append("[(Unram.Q%d.nu%d.reverse ++ [1]).map Nat.cast]" % (p, f))
                cproofs.append([".cons (isDefiningPoly_unram _ _) .nil"])
            elif kind == "tot":
                clists.append("%s.listed.map fun phi => (phi ++ [1]).map Nat.cast" % cls)
                cproofs.append(["forall₂_isDefiningPoly_tot %d _" % data[1]])
            elif f == 1:
                clists.append("%s.listed.map fun phi => (phi.flatten ++ [1]).map Nat.cast" % cls)
                cproofs.append(["forall₂_isDefiningPoly_codes _ %s.classOK_listed" % cls])
            elif kind == "codes":
                clists.append("%s.coeffs.map (List.map Nat.cast)" % cls)
                cproofs.append(["forall₂_isDefiningPoly_class Unram.Q%d.irred%d %s.conjOK_conjs" % (p, f, cls),
                                "  %s.classOK_listed %s.linksOK_listed" % (cls, cls)])
            # the entries
            if kind == "unram":
                total += 1
                doc.append("* `e = 1`, `f = %d`: the unramified field `%s`, with `%s`;"
                           % (f, data["new_label"], data["eisen"]))
                lists.append("[(Unram.Q%d.nu%d.map Nat.cast, [[%s]])]"
                             % (p, f, ", ".join(["0"] * (f - 1) + [str(-p)])))
                proofs.append(["isCompleteClass_unram Unram.Q%d.irred%d _" % (p, f)])
            elif kind == "tot":
                N, a, ustr = data
                total += N
                doc.append("* `e = %d`, `f = 1`: the %s of `%s.listed`, over `%s` as in the LMFDB;"
                           % (e, fields(N), cls, ustr))
                lists.append("%s.listed.map fun phi => Entry.ofNat [%d] (phi.map fun b => [b])" % (cls, a))
                if has_bound(p, n):
                    proofs.append(["isCompleteClass_tot_nb %d %s.classOK_listed %s.bound" % (a, cls, cls)])
                else:
                    proofs.append(["isCompleteClass_tot %d %s.classOK_listed %s.trieOK_listed %s.check"
                                   % (a, cls, cls, cls)])
            else:
                total += data[0]
                doc.append("* `e = %d`, `f = %d`: the %s of `%s.listed`, over `Unram.Q%d.nu%d`;"
                           % (e, f, fields(data[0]), cls, p, f))
                lists.append("%s.listed.map fun phi => Entry.ofNat Unram.Q%d.nu%d phi" % (cls, p, f))
                if kind == "tame":
                    proofs.append(["isCompleteClass_tame Unram.Q%d.irred%d Unram.Q%d.conjOK_nu%d" % (p, f, p, f),
                                   "  %s.classOK_listed %s.tameOK_listed" % (cls, cls)])
                else:
                    proofs.append(["isCompleteClass_rel Unram.Q%d.irred%d %s.conjOK_conjs" % (p, f, cls),
                                   "  %s.classOK_listed %s.bound" % (cls, cls)])
        doc[-1] = doc[-1][:-1] + "."
        out += ["/-- The %d extension%s of degree %d of `ℚ_%d`, class by class:"
                % (total, "" if total == 1 else "s", n, p), ""]
        out += doc
        out += ["-/", "def deg%d : List (List Entry) := [" % n]
        for i, l in enumerate(lists):
            out += wrap("  %s%s" % (l, "," if i < len(lists) - 1 else ""), indent="    ")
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
            out += ["/-- The LMFDB's defining polynomial%s of the %d extension%s of degree %d of `ℚ_%d`, in the"
                    % ("" if total == 1 else "s", total, "" if total == 1 else "s", n, p),
                    "order of `deg%d`: the coefficients of `%s`. -/"
                    % (n, "1, x" if n == 1 else "1, x, …, x ^ %d" % n),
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
            u = unram[n][0]
            nram = classes[1][3][0]
            cls = "Q%dE%d" % (p, n)
            out += ["/-- The defining polynomials of the %d extensions of degree %d of `ℚ_%d`: that of"
                    % (1 + nram, n, p),
                    "`%s` and the %d of `%s.listed`. -/" % (u["new_label"], nram, cls),
                    "def polys%d : List (List ℕ) := Unram.Q%d.nu%d.reverse :: %s.listed" % (n, p, n, cls),
                    "theorem completeList%d : IsCompleteList %d %d polys%d :=" % (n, p, n, n)]
            if has_bound(p, n):
                out += ["  isCompleteList_prime_nb (by norm_num) Unram.Q%d.irred%d rfl %s.classOK_listed"
                        % (p, n, cls),
                        "    %s.bound" % cls,
                        ""]
            else:
                out += ["  isCompleteList_prime (by norm_num) Unram.Q%d.irred%d rfl %s.classOK_listed"
                        % (p, n, cls),
                        "    %s.trieOK_listed %s.check" % (cls, cls),
                        ""]
            list_table.append((n, p, 1 + nram))
    out += ["/-- The rows `(n, %d, deg n)` of the degrees `n` treated: %d rows, %d fields. -/"
            % (p, len(table), sum(t[2] for t in table)),
            "def rows : List (ℕ × ℕ × List (List Entry)) := ["]
    for i, (n, _, N) in enumerate(table):
        out.append("  (%d, %d, deg%d)%s  -- %d field%s"
                   % (n, p, n, "," if i < len(table) - 1 else "", N, "" if N == 1 else "s"))
    out += ["]", "theorem rows_complete : IsCompleteTable rows :="]
    out += ["  .cons complete%d <|" % n for n, _, _ in table]
    out += ["  .nil", "", "end %s" % space]
    open(os.path.join(ROOT, "Pairs", "Q%d.lean" % p), "w").write("\n".join(out) + "\n")
    return table, list_table, not_linked


def write_table(primes, table, list_table, cmd):
    list_table.sort()
    out = ["import Enumeration.Pairs.Q%d" % p for p in primes]
    out += ["", "/-!",
            "# The table of the pairs `(n, p)` that are complete",
            "",
            "`table` has one row `(n, p, classes)` for each pair treated so far, prime by prime, and",
            "`table_complete` says that every row is a complete list, without repetition, of the",
            "extensions of degree `n` of `ℚ_p`, each field being given as in the LMFDB by an unramified",
            "polynomial and an Eisenstein polynomial over it (`Enumeration.IsCompleteTable`). The rows",
            "of a prime are `Enumeration.Pairs.Qp.rows`. Rows: %d; fields: %d."
            % (len(table), sum(t[2] for t in table)),
            "",
            "`listTable` has one row `(n, p, polys)` for each pair of prime degree whose totally ramified",
            "class is checked by trees over `ℤ_p`, where every field is also given by one polynomial",
            "over `ℤ_p`, the LMFDB's defining polynomial, and `listTable_complete` says that every row is",
            "a complete list without repetition (`Enumeration.IsCompleteListTable`). Rows: %d;"
            % len(list_table),
            "fields: %d." % sum(t[2] for t in list_table),
            "",
            "Generated by `%s`." % cmd,
            "-/", "", "namespace Enumeration", "",
            "/-- The rows `(n, p, classes)`, prime by prime. -/",
            "def table : List (ℕ × ℕ × List (List Entry)) :="]
    for i, p in enumerate(primes):
        rows = [t for t in table if t[1] == p]
        out.append("  %sPairs.Q%d.rows%s  -- %d rows, %d fields"
                   % ("" if i == 0 else "  ", p, " ++" if i < len(primes) - 1 else "",
                      len(rows), sum(t[2] for t in rows)))
    out += ["",
            "/-- **Every row of the table is a complete list.** -/",
            "theorem table_complete : IsCompleteTable table :=",
            "  Pairs.Q%d.rows_complete" % primes[0]]
    out += ["    |>.append Pairs.Q%d.rows_complete" % p for p in primes[1:]]
    out += ["",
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


# The pairs that were not in `Enumeration.table` as it was generated on 2026-11-21: each has a
# wild class that was then too large for the kernel. An unramified polynomial or a list of
# conjugates that only these pairs need is not in `Enumeration/Unram/Q{P}/Check.lean`, which
# every class with f > 1 of the prime imports and which therefore stays as it was built, but in
# `Enumeration/UnramMore` (the pairs that have come into the table since) or in EnumerationNative.
LATER_PAIRS = [(12, 2), (16, 2), (18, 2), (20, 2), (22, 2), (15, 3), (18, 3), (21, 3), (15, 5),
               (20, 5), (14, 7), (21, 7), (22, 11), (17, 17), (19, 19), (23, 23)]

# Those of them with a wild class still checked by `native_decide`, in the order of the tables
# (prime by prime); `Enumeration/Coverage.lean` has the same list, and proves that `table` has
# the others.
NATIVE_PAIRS = [(16, 2), (18, 2), (20, 2), (22, 2), (18, 3), (21, 3), (20, 5), (21, 7)]


def write_native_table(primes, table, list_table, cmd):
    """`EnumerationNative/Pairs.lean`: the table of the pairs checked by `native_decide`, and the
    table of all the pairs."""
    list_table.sort()
    done = [(n, p) for n, p, _ in table]
    left = [k for k in NATIVE_PAIRS if k not in done]
    assert all(k in NATIVE_PAIRS for k in done)
    out = ["import Enumeration.Pairs", "import Enumeration.Coverage"]
    out += ["import %s.Pairs.Q%d" % (LIB, p) for p in primes]
    out += ["", "/-!", "# The table of the pairs checked by `native_decide`, and the whole table", ""]
    out += native.para(
        "`nativeTable` has one row `(n, p, classes)` for each pair treated in this library, prime by "
        "prime: the pairs with a wild class that is too large for the kernel. Rows: %d; fields: %d. "
        "`nativeTable_complete` says that every row is a complete list, without repetition, of the "
        "extensions of degree `n` of `ℚ_p` (`Enumeration.IsCompleteTable`), and `fullTable_complete` "
        "says the same of `table ++ nativeTable`, with the rows of `Enumeration.table`, which the "
        "kernel checks. The theorems here rest on the axioms of the computations of `native_decide`; "
        "`Enumeration.table_complete` does not."
        % (len(table), sum(t[2] for t in table)))
    out += [""]
    if left:
        out += native.para(
            "`tableKeys_nativeTable` lists the pairs of the rows. Not treated yet: %s. Until they are, "
            "the whole table lacks these pairs." % ", ".join("(%d, %d)" % k for k in left))
    else:
        out += native.para(
            "`tableKeys_fullTable`: the pairs of the rows of the whole table are the degrees 1 to 23 "
            "for each prime below 200, each pair once (`Enumeration.allPairs`).")
    if list_table:
        out += [""] + native.para(
            "`nativeListTable` has one row `(n, p, polys)` for each of these pairs of prime degree, "
            "where every field is also given by one polynomial over `ℤ_p`, the LMFDB's defining "
            "polynomial (`Enumeration.IsCompleteListTable`). Rows: %d; fields: %d."
            % (len(list_table), sum(t[2] for t in list_table)))
    out += ["", "Generated by `%s`." % cmd, "-/", "", "namespace Enumeration", "",
            "/-- The rows `(n, p, classes)` of the pairs checked by `native_decide`, prime by prime. -/",
            "def nativeTable : List (ℕ × ℕ × List (List Entry)) :="]
    for i, p in enumerate(primes):
        rows = [t for t in table if t[1] == p]
        out.append("  %sPairs.Native.Q%d.rows%s  -- %d row%s, %d fields"
                   % ("" if i == 0 else "  ", p, " ++" if i < len(primes) - 1 else "",
                      len(rows), "" if len(rows) == 1 else "s", sum(t[2] for t in rows)))
    out += ["",
            "/-- **Every row of the table of this library is a complete list.** -/",
            "theorem nativeTable_complete : IsCompleteTable nativeTable :=",
            "  Pairs.Native.Q%d.rows_complete" % primes[0]]
    out += ["    |>.append Pairs.Native.Q%d.rows_complete" % p for p in primes[1:]]
    out += ["",
            "/-- **Every row of the whole table is a complete list**: the rows checked by the kernel and",
            "the rows checked by `native_decide`. -/",
            "theorem fullTable_complete : IsCompleteTable (table ++ nativeTable) :=",
            "  table_complete.append nativeTable_complete",
            "",
            "/-- The pairs `(n, p)` of the rows of this library. -/"]
    if left:
        out += ["theorem tableKeys_nativeTable : tableKeys nativeTable ="]
        cur = "    ["
        for i, k in enumerate(done):
            piece = "(%d, %d)%s" % (k[0], k[1], "," if i < len(done) - 1 else "] := by")
            if len(cur) + len(piece) + 1 > 100:
                out.append(cur)
                cur = "      " + piece
            else:
                cur += ("" if cur.endswith("[") else " ") + piece
        out += [cur, "  decide +kernel"]
    else:
        out += ["theorem tableKeys_nativeTable : tableKeys nativeTable = nativePairs := by decide +kernel",
                "",
                "/-- **The whole table has every pair once**: the degrees 1 to 23 for each prime below 200. -/",
                "theorem tableKeys_fullTable : (tableKeys (table ++ nativeTable)).Perm allPairs := by",
                "  rw [tableKeys, List.map_append, ← tableKeys, ← tableKeys, tableKeys_table,",
                "    tableKeys_nativeTable]",
                "  exact perm_allPairs"]
    if list_table:
        out += ["",
                "/-- The rows `(n, p, polys)` of the pairs of prime degree of this library. -/",
                "def nativeListTable : List (ℕ × ℕ × List (List ℕ)) := ["]
        for i, (n, p, N) in enumerate(list_table):
            out.append("  (%d, %d, Pairs.Native.Q%d.polys%d)%s  -- %d fields"
                       % (n, p, p, n, "," if i < len(list_table) - 1 else "", N))
        out += ["]", "",
                "/-- **Every row of that table is a complete list of polynomials.** -/",
                "theorem nativeListTable_complete : IsCompleteListTable nativeListTable :="]
        out += ["  .cons Pairs.Native.Q%d.completeList%d <|" % (p, n) for n, p, _ in list_table]
        out += ["  .nil"]
    out += ["", "end Enumeration"]
    open(os.path.join(ROOT, "Pairs.lean"), "w").write("\n".join(out) + "\n")


def main():
    global CACHE, LIB, ROOT
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawTextHelpFormatter)
    ap.add_argument("spec", nargs="*", help="P:N[,N...]")
    ap.add_argument("--all", action="store_true",
                    help="every prime below %d and every degree up to %d" % (MAXP, MAXN))
    ap.add_argument("--date", help="retrieval date to record (default: today)")
    ap.add_argument("--cache", help="directory in which the answers of the LMFDB are kept")
    ap.add_argument("--rewrite-unram", action="store_true",
                    help="write the files Enumeration/Unram/Q{P} also where they exist; Lake then "
                         "checks again every class with f > 1 of these primes")
    ap.add_argument("--native", action="store_true",
                    help="the pairs given are checked by `native_decide`: write their files in the "
                         "library EnumerationNative, and leave the files of Enumeration as they are")
    args = ap.parse_args()
    date = args.date or datetime.date.today().isoformat()
    if args.cache:
        CACHE = args.cache
        os.makedirs(CACHE, exist_ok=True)
    assert bool(args.spec) != args.all, "give either the pairs or --all"
    assert not (args.native and args.all), "--native takes the pairs"
    if args.native:
        LIB, ROOT = native.LIB, native.ROOT
    if args.all:
        spec = [(p, list(range(1, MAXN + 1))) for p in range(2, MAXP) if is_prime(p)]
        cmd = "Enumeration/tools/gen_pairs.py --all"
    else:
        spec = []
        for s in args.spec:
            p, ns = s.split(":")
            spec.append((int(p), sorted(int(x) for x in ns.split(","))))
        spec.sort()
        cmd = "Enumeration/tools/gen_pairs.py " + ("--native " if args.native else "") + " ".join(
            "%d:%s" % (p, ",".join(map(str, ns))) for p, ns in spec)
    for d in ("Unram", "Pairs"):
        os.makedirs(os.path.join(ROOT, d), exist_ok=True)

    # ---- the classes of the pairs ----------------------------------------------------------
    loaded, pairs, missing, left_out = {}, {}, [], []
    for i, (p, ns) in enumerate(spec):
        counts, unram, tame = loaded[p] = load_prime(p)
        keep = []
        for n in ns:
            classes, miss = load_pair(p, n, counts, unram, tame)
            if miss and args.all:
                left_out.append((n, p, [(e, f) for e, f, kind, _ in classes if kind == "missing"]))
                continue
            pairs[(p, n)] = classes
            keep.append(n)
            missing += [m for m in miss if m not in missing]
        spec[i] = (p, keep)

    # ---- the unramified polynomials --------------------------------------------------------
    spec = [(p, ns) for p, ns in spec if ns]
    def degrees(ns):
        return sorted({f for n in ns for f in range(1, n + 1) if n % f == 0})

    def tame_degrees(p, ns):
        return {f for n in ns for e, f, kind, _ in pairs[(p, n)] if kind == "tame"}

    more, todo = {}, []
    for p, ns in spec:
        _, unram, _ = loaded[p]
        fs, conj_fs = degrees(ns), tame_degrees(p, ns)
        if args.native:
            have_fs, have_conj = kernel_unram(p)
        else:
            # the file of the prime has what the pairs of the first table need, as on 2026-11-21
            first = [n for n in ns if (n, p) not in LATER_PAIRS]
            have_fs, have_conj = degrees(first), tame_degrees(p, first)
            todo += write_unram(p, have_fs, have_conj, unram, date, cmd, args.rewrite_unram)
        more[p] = ([f for f in fs if f not in have_fs], conj_fs - set(have_conj))
    # every file of `Enumeration/Unram` that exists has been compared: now the files are written
    for path, text in todo:
        os.makedirs(os.path.dirname(path), exist_ok=True)
        open(path, "w").write(text)
    for p, ns in spec:
        write_unram_more(p, more[p][0], more[p][1], loaded[p][1], date, cmd)
    if missing:
        print("the unramified polynomials are written; these classes are missing:")
        for m in missing:
            print("  python3 Enumeration/tools/" + m + (" --native" if args.native else ""))
        sys.exit(1)

    # ---- the tame classes and the pairs ----------------------------------------------------
    table, list_table, not_linked = [], [], []
    for p, ns in spec:
        _, unram, _ = loaded[p]
        tame_classes = [(e, f, data[1]) for n in ns for e, f, kind, data in pairs[(p, n)]
                        if kind == "tame"]
        write_tame(p, sorted(tame_classes, key=lambda x: (x[0] * x[1], x[0])), unram, date, cmd)
        t, lt, nl = write_pairs(p, ns, pairs, unram, date, cmd)
        table += t
        list_table += lt
        not_linked += nl
    if args.native:
        write_native_table([p for p, _ in spec], table, list_table, cmd)
    else:
        write_table([p for p, _ in spec], table, list_table, cmd)
    print("%d pairs, %d fields; of prime degree, by trees: %d pairs, %d fields"
          % (len(table), sum(t[2] for t in table), len(list_table), sum(t[2] for t in list_table)))
    print("with the theorem `linked`: %d pairs; without (a class with e, f > 1 and no `Link.lean`): %d"
          % (len(table) - len(not_linked), len(not_linked)))
    if left_out:
        print("left out, for lack of the files of their wild classes: %d pairs" % len(left_out))
        for n, p, cl in left_out:
            print("  (%d, %d): %s" % (n, p, " ".join("(%d,%d)" % c for c in cl)))


if __name__ == "__main__":
    main()
