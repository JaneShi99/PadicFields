#!/usr/bin/env python3
"""Generate the Lean files of one class with residue degree f > 1 from the LMFDB.

    python3 Enumeration/tools/gen_rel.py P E F [--chunk N] [--json FILE] [--save FILE] [--date D]

writes, for the extensions of Q_P with ramification index E and residue degree F listed by the
LMFDB (table `lf_fields`, n = E * F, columns `unram` and `eisen`),

    Enumeration/Cases/Q{P}E{E}F{F}/Check.lean   the data and the kernel's computation
    Enumeration/Cases/Q{P}E{E}F{F}.lean         the statements about fields

The unramified polynomial of degree F must be present in `Enumeration/Unram/Q{P}/Check.lean` (written
by `gen_pairs.py`). Nothing here is trusted by Lean: `Check.lean` only contains the polynomials,
the claimed numbers of automorphisms, the conjugates of `t` and `by decide +kernel`; a wrong
entry makes the build fail.

A coefficient of an Eisenstein polynomial is a polynomial in `t` of degree below F with natural
coefficients; it is written as the list of its coefficients of t^(F-1), ..., t, 1. The
polynomials are listed in the order of their p-adic digits, which is the order of the leaves of
the trie. The trie is computed in Lean from the list, or written as data (with --literal-trie,
and always with --budget); `trieOK` checks it in both cases. The conjugates of `t` are the F
roots of the unramified polynomial modulo p^c, found here by Newton's method from t, t^p,
t^(p^2), ...

With `--native [--ranges R]` the class is checked by `native_decide` instead of the kernel, and
its files go to the library EnumerationNative: see `native.py`. The statements are the same.
The rows are then fetched in pages and counted against the database.

With `--traversal RULES` the kernel checks each field by one computation of the traversal of
`Enumeration/Traversal.lean` with the named rules (`s`: rule S; `sc`: the rules S and C): see `traversal.py`. With
`--budget N` as well, the fields whose trees compute more than `N` children are checked in
pieces of at most `N` children. The statements are the same; `bound` comes from
`Enumeration/TraversalRel.lean`.
"""
import argparse
import datetime
import json
import os
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from gen_case import run_sql, parse_poly  # noqa: E402
import native  # noqa: E402
import traversal  # noqa: E402
from split import (run_planner, defs_lines, write_parts, statement_lines, class_lines,  # noqa: E402
                   trie_def, long_list_option)

HERE = os.path.dirname(os.path.abspath(__file__))


class GR:
    """(Z / p^c)[t] / (nu); elements are tuples of the coefficients of 1, t, ..., t^(f-1)."""

    def __init__(self, p, c, nu):
        self.p, self.c, self.mod = p, c, p ** c
        self.nu, self.f = list(nu), len(nu) - 1
        self.zero = (0,) * self.f
        self.one = (1,) + (0,) * (self.f - 1)
        self.t = (0, 1) + (0,) * (self.f - 2)

    def add(self, a, b):
        return tuple((x + y) % self.mod for x, y in zip(a, b))

    def sub(self, a, b):
        return tuple((x - y) % self.mod for x, y in zip(a, b))

    def smul(self, n, a):
        return tuple((n * x) % self.mod for x in a)

    def mul(self, a, b):
        f, mod = self.f, self.mod
        r = [0] * (2 * f - 1)
        for i, x in enumerate(a):
            for j, y in enumerate(b):
                r[i + j] += x * y
        for k in range(2 * f - 2, f - 1, -1):
            ck = r[k] % mod
            for i in range(f):
                r[k - f + i] -= ck * self.nu[i]
        return tuple(x % mod for x in r[:f])

    def pow(self, a, n):
        r = self.one
        while n:
            if n & 1:
                r = self.mul(r, a)
            a = self.mul(a, a)
            n >>= 1
        return r

    def inv(self, a):
        """The inverse of a unit: modulo p by Fermat, then lifted."""
        x = self.pow(a, self.p ** self.f - 2)
        for _ in range(self.c.bit_length() + 1):
            x = self.mul(x, self.sub(self.smul(2, self.one), self.mul(a, x)))
        assert self.mul(a, x) == self.one
        return x

    def eval(self, poly, a):
        """The value at a of a polynomial with integer coefficients (low to high)."""
        r = self.zero
        for cf in reversed(poly):
            r = self.add(self.mul(r, a), self.smul(cf, self.one))
        return r

    def conjugates(self):
        """The f roots of nu, starting from t."""
        dnu = [i * self.nu[i] for i in range(1, len(self.nu))]
        out, s = [], self.t
        for _ in range(self.f):
            assert self.eval(self.nu, s) == self.zero
            out.append(s)
            s = self.pow(s, self.p)
            for _ in range(self.c.bit_length() + 1):
                s = self.sub(s, self.mul(self.eval(self.nu, s), self.inv(self.eval(dnu, s))))
        assert s == self.t and len(set(out)) == self.f
        return out


def fetch_class(p, e, f, json_file=None):
    if json_file:
        rows = json.load(open(json_file))["rows"]
        rows = [r for r in rows if r["p"] == p and r["e"] == e and r["f"] == f]
    else:
        rows = run_sql("SELECT p, n, e, f, c, aut, new_label, unram, eisen FROM lf_fields "
                       "WHERE p=%d AND n=%d AND e=%d AND f=%d ORDER BY c, new_label"
                       % (p, e * f, e, f))
    rows.sort(key=lambda r: (r["c"], r["new_label"]))
    return rows


def prepare_class(p, e, f, rows):
    """The polynomials in the order of the generated list, with the checker's parameters.

    Returns (rows, nu, polys, c, fuel, Ds, dig): nu lists the coefficients of 1, t, ..., t^f; a
    polynomial is the list of its coefficients of 1, x, ..., x^(e-1), each the list of the
    coefficients of t^(f-1), ..., 1 (a code of the checker); Ds are the different exponents
    over the unramified base and dig the digits in level order.
    """
    d = parse_poly(rows[0]["unram"])
    assert all(r["unram"] == rows[0]["unram"] for r in rows)
    assert d.get((0, f)) == 1 and all(k[0] == 0 and 0 <= k[1] <= f for k in d)
    nu = [d.get((0, i), 0) for i in range(f + 1)]
    assert all(0 <= a < p for a in nu[:f])
    Dmax = max(r["c"] // f for r in rows)
    c = (2 * Dmax + 2 + e - 1) // e + 2          # precision: p-adic digits
    fuel = 4 * Dmax + 20                         # depth bound of the trees
    M, levels = p ** c, e * c
    polys = []
    for r in rows:
        d = parse_poly(r["eisen"])
        assert d.get((e, 0)) == 1 and all(k[0] < e or k == (e, 0) for k in d), r["eisen"]
        assert all(0 <= k[1] < f for k in d), r["eisen"]
        assert all(0 <= v < M for v in d.values()), r["eisen"]
        polys.append([[d.get((i, j), 0) for j in range(f - 1, -1, -1)] for i in range(e)])

    def digit(a, k):                             # the checker's digit of a code
        acc = 0
        for x in a:
            acc = acc * p + (x // p ** k) % p
        return acc

    def digits(q):
        return [digit(q[H % e], H // e) for H in range(levels)]

    def vp(a):                                   # the checker's valuation of a code
        best = c
        for x in a:
            k = 0
            while k < c and x % p == 0:
                x //= p
                k += 1
            best = min(best, k)
        return best

    def disc_exp(q):                             # the checker's `discExp`
        one = [0] * (f - 1) + [1]
        return min([e * c] + [e * vp([(i * x) % M for x in a]) + (i - 1)
                              for i, a in enumerate(q + [one]) if i])

    order = sorted(range(len(rows)), key=lambda i: digits(polys[i]))
    rows, polys = [rows[i] for i in order], [polys[i] for i in order]
    Ds = [disc_exp(q) for q in polys]
    assert [D * f for D in Ds] == [r["c"] for r in rows], \
        "the discriminant exponents differ from the LMFDB's"
    return rows, nu, polys, c, fuel, Ds, [digits(q) for q in polys]


def lean(x):
    if isinstance(x, (list, tuple)):
        return "[" + ", ".join(lean(y) for y in x) + "]"
    return str(x)


def field_statements(p, e, f, c, N, name, nuname, bound=None):
    """The theorems `bound`, `sound` and `complete` of a class, from `conjOK_conjs`,
    `classOK_listed`, `trieOK_listed` and `check`, however these are proved; `bound`, if given,
    replaces the lines of the theorem `bound`."""
    bound = bound or [
        "/-- The root bounds of the list: the leaves of the trees. -/",
        "theorem bound : ClassBound %d %d %s conjs listed ws :=" % (p, c, nuname),
        "  classBound_of_checkTargets Unram.Q%d.irred%d conjOK_conjs classOK_listed trieOK_listed check"
        % (p, f)]
    return [""] + bound + [
            "",
            "open Polynomial IntermediateField ValuativeRel in",
            "/-- The fields of the %d listed polynomials have degree `%d` and residue degree `%d` over `ℚ_%d`,"
            % (N, e * f, f, p),
            "at most the listed numbers of automorphisms, and are pairwise non-isomorphic. -/",
            "theorem sound {t : ℕ} (ht : t < listed.length) {ζ x : SeparableClosure ℚ_[%d]}" % p,
            "    (hζ : aeval ζ (nuPoly %d %s) = 0)" % (p, nuname),
            "    (hx : aeval x (monicPoly (grι hζ) (listed.getD t [])) = 0) :",
            "    relField ζ x ∈ GeneralMassFormula.partition ℚ_[%d] %d %d ∧" % (p, e, f),
            "      MassFormula.w (relField ζ x) ≤ ws.getD t 0 ∧",
            "      ∀ j < listed.length, j ≠ t → ∀ (ζ' y : SeparableClosure ℚ_[%d])" % p,
            "        (hζ' : aeval ζ' (nuPoly %d %s) = 0)," % (p, nuname),
            "        aeval y (monicPoly (grι hζ') (listed.getD j [])) = 0 →",
            "          IsEmpty (↥(relField ζ' y) ≃ₐ[ℚ_[%d]] ↥(relField ζ x)) :=" % p,
            "  relClass_sound Unram.Q%d.irred%d conjOK_conjs classOK_listed bound ht hζ hx" % (p, f),
            "",
            "open Polynomial IntermediateField ValuativeRel in",
            "/-- **The extensions of `ℚ_%d` with `e = %d` and `f = %d`.** Every extension of `ℚ_%d` of degree"
            % (p, e, f, p),
            "`%d` and residue degree `%d` inside the separable closure is `ℚ_%d(ζ, x)` for a root `ζ` of `ν`"
            % (e * f, f, p),
            "and a root `x` of exactly one of the %d listed polynomials. -/" % N,
            "theorem complete (E : IntermediateField ℚ_[%d] (SeparableClosure ℚ_[%d]))" % (p, p),
            "    (hE : E ∈ GeneralMassFormula.partition ℚ_[%d] %d %d) :" % (p, e, f),
            "    ∃! t, t < listed.length ∧ ∃ (ζ x : SeparableClosure ℚ_[%d])" % p,
            "      (hζ : aeval ζ (nuPoly %d %s) = 0)," % (p, nuname),
            "      aeval x (monicPoly (grι hζ) (listed.getD t [])) = 0 ∧ E = relField ζ x :=",
            "  relComplete Unram.Q%d.irred%d conjOK_conjs classOK_listed bound E hE" % (p, f),
            "", "end Enumeration.%s" % name]


def write_native(args, p, e, f, rows, polys, c, fuel, conjs, date, name, nuname, base):
    """The class checked by `native_decide` (see native.py)."""
    N = len(rows)
    root = args.root or native.ROOT
    cmd = "Enumeration/tools/gen_rel.py %d %d %d --native" % (p, e, f) + (
        " --ranges %d" % args.ranges if args.ranges != 1 else "")
    heading = "The extensions of `ℚ_%d` with `e = %d` and `f = %d`" % (p, e, f)
    source = ("The %d Eisenstein polynomials of degree %d over `ℤ_%d[t] / (ν)`, `ν = %s`, listed by the "
              "LMFDB (table `lf_fields`, `p = %d`, `e = %d`, `f = %d`, column `eisen`; retrieved %s), in "
              "the order of their `p`-adic digits, with the LMFDB's automorphism counts over `ℚ_%d` "
              "(column `aut`). A polynomial is the list of its coefficients of `1, x, …, x ^ %d`, each "
              "the list of the coefficients of `t ^ %d, …, 1`; `conjs` lists the roots of `ν` modulo "
              "`%d ^ %d` in the same way."
              % (N, e, p, rows[0]["unram"], p, e, f, date, p, e - 1, f - 1, p, c))
    pre = ["/-- The roots of `ν` modulo `%d ^ %d`, as lists of the coefficients of `t ^ %d, …, 1`. -/"
           % (p, c, f - 1)]
    cur = "def conjs : List (List Nat) := ["
    for k, sg in enumerate(conjs):
        piece = lean(sg) + ("," if k < len(conjs) - 1 else "]")
        if len(cur) + len(piece) + 1 > 100:
            pre.append(cur)
            cur = "  " + piece
        else:
            cur += ("" if cur.endswith("[") else " ") + piece
    pre += [cur, ""]
    static = [("conjOK_conjs", ["conjOK %d %d %s conjs" % (p, c, nuname)]),
              ("classOK_listed", ["classOK (%s) (%d ^ %s.length) %s.length %d %d listed"
                                  % (base, p, nuname, nuname, c, e), "ws"]),
              ("trieOK_listed", ["trieOK (%s) %d %d listed trie" % (base, c, e)])]
    call = ["checkTargets (%s) %d %d %d" % (base, c, e, fuel),
            "(conjs.map (twist (%s).ops)) trie listed" % base]
    mods, check = native.write_class(root, name, heading, source, cmd,
                                     ["Enumeration.Unram.Q%d.Check" % p], "List Nat", "decodeCodeRows",
                                     pre, base, c, e, static, call, polys, [r["aut"] for r in rows],
                                     args.ranges)
    mod = "%s.Cases.%s" % (native.LIB, name)
    out = ["import Enumeration.RelComplete", "import Enumeration.Ranges",
           "import Enumeration.Unram.Q%d" % p, "import %s.Check" % mod]
    out += ["import " + m for m in mods] + ["", "/-!", "# " + heading, ""]
    out += native.para(
        "The %d Eisenstein polynomials `Enumeration.%s.listed` of degree %d over `ℤ_%d[t] / (ν)` are "
        "those of the LMFDB. The computations on them are in `%s.Check` and in the files of the ranges, "
        "and are done by `native_decide`: every theorem here rests on the axioms of those computations. "
        "Here the kernel puts the ranges together, and the general theorems turn the computations into "
        "statements about fields, for a root `ζ` of `ν` and a root `x` of a listed polynomial:"
        % (N, name, e, p, mod))
    out += ["",
            "* `sound`: the field `ℚ_%d(ζ, x)` has degree `%d` and residue degree `%d`, at most the LMFDB's"
            % (p, e * f, f),
            "  number of automorphisms, and is not isomorphic to the field of another listed polynomial;",
            "* `complete`: every extension of `ℚ_%d` of degree `%d` and residue degree `%d` is `ℚ_%d(ζ, x)`"
            % (p, e * f, f, p),
            "  for a root `x` of exactly one listed polynomial.",
            "",
            "Generated by `%s`." % cmd,
            "-/", "", "namespace Enumeration.%s" % name, ""]
    out += check + field_statements(p, e, f, c, N, name, nuname)
    open(os.path.join(root, "Cases", name + ".lean"), "w").write("\n".join(out) + "\n")
    print("%s: %d polynomials, precision c = %d, fuel = %d, native, %d range(s)" % (
        name, N, c, fuel, args.ranges))


def write_traversal(args, p, e, f, rows, c, fuel, N, name, nuname, base, root, date, data, trie=None):
    """The class checked field by field by the traversal with rules (see traversal.py). `trie`:
    the trie in parts (`traversal.trie_parts`), if it is written so."""
    called = traversal.RULES[args.traversal]["called"]
    twists = "(conjs.map (twist (%s).ops))" % base
    data = traversal.long_data(data, N)
    cmd = "Enumeration/tools/gen_rel.py %d %d %d --traversal %s" % (p, e, f, args.traversal) + (
        " --budget %d" % args.budget if args.budget else "") + (
        " --roots %d" % args.roots if args.roots else "") + (
        " --part %d" % args.part if args.part != 200 else "") + (
        " --trie-parts %d" % args.trie_parts if args.trie_parts else "")
    cuts = traversal.run_cuts(["Enumeration.Unram.Q%d.Check" % p], data, base, c, e, fuel,
                              args.traversal, twists, args.budget, args.roots) if args.budget else None
    heading = "The extensions of `ℚ_%d` with `e = %d` and `f = %d`" % (p, e, f)
    source = ["The %d Eisenstein polynomials of degree %d over `ℤ_%d[t] / (ν)`, `ν = %s`, listed by the"
              % (N, e, p, rows[0]["unram"]),
              "LMFDB (table `lf_fields`, `p = %d`, `e = %d`, `f = %d`, column `eisen`; retrieved %s), in"
              % (p, e, f, date),
              "the order of their `p`-adic digits, with the LMFDB's automorphism counts over `ℚ_%d` (column" % p,
              "`aut`). Generated by `%s`." % cmd]
    if len(source[-1]) > 100:  # a long command gets a line of its own
        source[-1:] = ["`aut`). Generated by", "`%s`." % cmd]
    static = ["theorem conjOK_conjs : conjOK %d %d %s conjs = true := by decide +kernel" % (p, c, nuname),
              "theorem classOK_listed :",
              "    classOK (%s) (%d ^ %s.length) %s.length %d %d listed" % (base, p, nuname, nuname, c, e),
              "      ws = true := by decide +kernel",
              "theorem trieOK_listed : trieOK (%s) %d %d listed trie = true := by" % (base, c, e),
              "  decide +kernel"]
    if trie:
        static[-2:] = trie[1]
    parts = traversal.write_checks(
        os.path.join(root, name), name, heading, source, cmd, data, static, base, c, e, fuel, twists,
        "List Nat", N, args.traversal, args.part, imports=["Enumeration.Unram.Q%d.Check" % p],
        env="only `Enumeration.Traversal` and the unramified polynomials",
        checked="`conjOK_conjs` says that `conjs` lists the roots of `ν` modulo `%d ^ %d`, "
                "`classOK_listed` is the static check, `trieOK_listed` says that `trie` is a trie of "
                "`listed`" % (p, c), cuts=cuts, trie_in_parts=bool(trie))
    out = ["import Enumeration.TraversalRel"]
    out += ["import " + m for m in traversal.RULES[args.traversal]["proof"]]
    out += ["import Enumeration.TriePartsSpec"] if trie else []
    out += ["import Enumeration.RelComplete",
            "import Enumeration.Unram.Q%d" % p, "import Enumeration.Cases.%s.Check" % name]
    out += ["import " + m for m in parts] + ["", "/-!", "# " + heading, ""]
    out += native.para(
        "The %d Eisenstein polynomials `Enumeration.%s.listed` of degree %d over `ℤ_%d[t] / (ν)` are "
        "those of the LMFDB. The kernel checks each field by one computation of the traversal with %s "
        "(`Enumeration/Traversal.lean`), in `Enumeration.Cases.%s.Check` and the files of the parts. "
        "Here the general theorems turn those computations into statements about fields, for a root "
        "`ζ` of `ν` and a root `x` of a listed polynomial:" % (N, name, e, p, called, name))
    out += ["",
            "* `bound`: what the computations prove about the roots of the listed polynomials",
            "  (`ClassBound`);",
            "* `sound`: the field `ℚ_%d(ζ, x)` has degree `%d` and residue degree `%d`, at most the LMFDB's"
            % (p, e * f, f),
            "  number of automorphisms, and is not isomorphic to the field of another listed polynomial;",
            "* `complete`: every extension of `ℚ_%d` of degree `%d` and residue degree `%d` is `ℚ_%d(ζ, x)`"
            % (p, e * f, f, p),
            "  for a root `x` of exactly one listed polynomial.",
            "",
            *traversal.generated_by(cmd),
            "-/", "", "namespace Enumeration.%s" % name, ""]
    out += (trie[2] if trie else []) + traversal.check_lines(N, twists, cuts)
    bound = ["/-- The bounds for the roots of the listed polynomials that the computations prove. -/",
             "theorem bound : ClassBound %d %d %s conjs listed ws :=" % (p, c, nuname),
             "  classBound_of_checkTargetsBy Unram.Q%d.irred%d conjOK_conjs classOK_listed" % (p, f),
             "    (leafSound_rootLeavesR (fun _ hj => classOK_polyOK classOK_listed hj) trieOK_listed",
             "      (%s)) check" % traversal.rules_sound(args.traversal, base, p, c, e)]
    out += field_statements(p, e, f, c, N, name, nuname, bound=bound)
    open(os.path.join(root, name + ".lean"), "w").write("\n".join(out) + "\n")
    print("%s: %d polynomials, precision c = %d, fuel = %d, traversal %s, %d field(s) in %d file(s)" % (
        name, N, c, fuel, args.traversal, N, len(parts)) + (
        "; %d field(s) in %d piece(s)" % (len(cuts), sum(k for k, _ in cuts.values())) if cuts else ""))


def main():
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawTextHelpFormatter)
    ap.add_argument("p", type=int)
    ap.add_argument("e", type=int)
    ap.add_argument("f", type=int)
    ap.add_argument("--chunk", type=int, default=12, help="targets per kernel computation")
    ap.add_argument("--json", help="read the LMFDB rows from this file instead of the network")
    ap.add_argument("--save", help="save the LMFDB rows to this file")
    ap.add_argument("--date", help="retrieval date to record (default: today)")
    ap.add_argument("--part", type=int, default=200,
                    help="with --budget: pieces per file `Part k.lean` (default 200); "
                         "with --traversal: computations (fields or pieces) per file")
    ap.add_argument("--literal-trie", action="store_true",
                    help="write the trie as data instead of computing it from the list")
    ap.add_argument("--budget", type=int,
                    help="check the trees of each field in pieces of about this many nodes "
                         "(see split.py); needed where one field is too much for the kernel. "
                         "With --traversal: only the fields whose trees compute more children "
                         "than this, in pieces of at most so many (see traversal.py)")
    ap.add_argument("--native", action="store_true",
                    help="check the class by `native_decide`, in the library EnumerationNative "
                         "(see native.py)")
    ap.add_argument("--ranges", type=int, default=1,
                    help="with --native: the number of ranges of fields, one computation each")
    ap.add_argument("--root", help="with --native: write under this folder instead of EnumerationNative")
    ap.add_argument("--cache", help="with --native: keep the answers of the LMFDB in this folder")
    ap.add_argument("--traversal", choices=sorted(traversal.RULES),
                    help="check each field by one computation of the traversal of "
                         "Enumeration/Traversal.lean with these rules (s: rule S; sc: the rules "
                         "S and C); see traversal.py")
    ap.add_argument("--roots", type=int,
                    help="with --traversal and --budget: count a root of a tree as the R-th part "
                         "of a child (default: the roots are not counted)")
    ap.add_argument("--trie-parts", type=int,
                    help="with --traversal: write the trie in parts of at most this many polynomials "
                         "and check each part by one computation (for a class of some thousand "
                         "fields; see traversal.py)")
    ap.add_argument("--out", help="with --traversal: write the class under this folder instead of "
                                  "Enumeration/Cases (for trials; the imports still name the library)")
    args = ap.parse_args()
    p, e, f = args.p, args.e, args.f
    assert e >= 2 and f >= 2
    if args.traversal:
        assert not args.native
        args.literal_trie = True
    if args.native:
        assert not (args.budget or args.json or args.literal_trie)
        rows = native.fetch("p=%d AND n=%d AND e=%d AND f=%d" % (p, e * f, e, f),
                            "p, n, e, f, c, aut, new_label, unram, eisen", args.cache)
        rows.sort(key=lambda r: (r["c"], r["new_label"]))
    else:
        rows = fetch_class(p, e, f, args.json)
    if args.save:
        json.dump({"rows": rows}, open(args.save, "w"))
    date = args.date or datetime.date.today().isoformat()
    N = len(rows)
    if N == 0:
        sys.exit("no fields found")
    rows, nu, polys, c, fuel, Ds, dig = prepare_class(p, e, f, rows)
    gr = GR(p, c, nu)
    conjs = [list(reversed(s)) for s in gr.conjugates()]
    if args.budget:
        args.chunk = 1
        args.literal_trie = True
    chunks = [list(range(a, min(a + args.chunk, N))) for a in range(0, N, args.chunk)]
    cmd = "Enumeration/tools/gen_rel.py %d %d %d" % (p, e, f) + (
        " --budget %d" % args.budget if args.budget else "")
    if args.budget and args.part != 200:
        cmd += " --part %d" % args.part
    name = "Q%dE%dF%d" % (p, e, f)
    nuname = "Unram.Q%d.nu%d" % (p, f)
    unram_file = os.path.join(HERE, "..", "Unram", "Q%d" % p, "Check.lean")
    want = "def nu%d : List Nat := %s" % (f, lean([nu[i] for i in range(f - 1, -1, -1)]))
    assert os.path.exists(unram_file) and want in open(unram_file).read(), \
        "`%s` is missing from Enumeration/Unram/Q%d/Check.lean: run gen_pairs.py first" % (want, p)
    base = "grBase %d %d %s" % (p, c, nuname)
    if args.native:
        return write_native(args, p, e, f, rows, polys, c, fuel, conjs, date, name, nuname, base)
    root = os.path.join(HERE, "..", "Cases")
    if args.traversal and args.out:
        root = args.out
    os.makedirs(os.path.join(root, name), exist_ok=True)

    def wrap(prefix, items, width=100):
        lines, cur = [], prefix + "["
        for k, it in enumerate(items):
            piece = it + ("," if k < len(items) - 1 else "]")
            if len(cur) + len(piece) + 1 > width:
                lines.append(cur)
                cur = "  " + piece
            else:
                cur += ("" if cur.endswith("[") else " ") + piece
        return lines + [cur]

    # ---- Check.lean ----------------------------------------------------------------------
    pieces_doc = [
        "trie of `listed`, and `check0`, … are the trees of the fields, one for each conjugate, in",
        "pieces of at most %d fields. What these computations mean is stated in" % args.chunk,
        "`Enumeration.Cases.%s`." % name]
    if args.budget:
        pieces_doc = [
            "trie of `listed`. The trees of a field, one for each conjugate, are too large for one",
            "computation of the kernel, so they are checked in pieces",
            "(`Enumeration/SplitChecker.lean`): `cutOK` is one piece of a plan and `planFits` its",
            "bookkeeping. The plans and the computations are in the files `Part1`, … next to this one.",
            "The plans were found by `Enumeration/SplitPlan.lean` with the budget %d, and nothing of"
            % args.budget,
            "them is trusted. What these computations mean is stated in `Enumeration.Cases.%s`." % name]
    out = (["import Enumeration.SplitChecker"] if args.budget else []) + [
           "import Enumeration.Unram.Q%d.Check" % p, "", "/-!",
           "# The extensions of `ℚ_%d` with `e = %d` and `f = %d`: data and computation" % (p, e, f),
           "",
           "The %d Eisenstein polynomials of degree %d over `ℤ_%d[t] / (ν)`, `ν = %s`, listed by the"
           % (N, e, p, rows[0]["unram"]),
           "LMFDB (table `lf_fields`, `p = %d`, `e = %d`, `f = %d`, column `eisen`; retrieved %s), in"
           % (p, e, f, date),
           "the order of their `p`-adic digits, with the LMFDB's automorphism counts over `ℚ_%d` (column" % p,
           "`aut`). Generated by `%s`." % cmd,
           "",
           "This file imports only the checker and the unramified polynomials, so that the Lean kernel",
           "evaluates in a small environment: `conjOK_conjs` says that `conjs` lists the roots of `ν`",
           "modulo `%d ^ %d`, `classOK_listed` is the static check, `trieOK_listed` says that `trie` is a"
           % (p, c),
           ] + pieces_doc + [
           "-/", "", "namespace Enumeration.%s" % name, "",
           "/-- The roots of `ν` modulo `%d ^ %d`, as lists of the coefficients of `t ^ %d, …, 1`. -/"
           % (p, c, f - 1)]
    out += wrap("def conjs : List (List Nat) := ", [lean(s) for s in conjs])
    out += ["",
            "/-- The coefficients of `1, x, …, x ^ %d` of the listed monic polynomials of degree %d, each the"
            % (e - 1, e),
            "list of the coefficients of `t ^ %d, …, 1`; the comment gives the LMFDB label. -/" % (f - 1),
            "def listed : List (List (List Nat)) := ["]
    for i, (r, q) in enumerate(zip(rows, polys)):
        out.append("  %s%s  -- %d: %s" % (lean(q), "," if i < N - 1 else "", i, r["new_label"]))
    out += ["]", "", "/-- The LMFDB's automorphism counts. -/"]
    out += wrap("def ws : List Nat := ", [str(r["aut"]) for r in rows])
    out.append("")
    trie = None
    if args.traversal and args.trie_parts:
        trie = traversal.trie_parts("List Nat", [lean(q) for q in polys], dig, Ds, e * c,
                                    args.trie_parts, base, c, e)
        out += trie[0]
    elif args.literal_trie:
        out += trie_def("List Nat", [lean(q) for q in polys], dig, Ds, e * c)
    else:
        out += ["/-- A trie of `listed`, computed from the list. -/",
                "def trie : Trie (List Nat) := mkTrie (%s) %d %d listed" % (base, c, e)]
    data = out[out.index("namespace Enumeration.%s" % name) + 1:]
    if args.traversal:
        return write_traversal(args, p, e, f, rows, c, fuel, N, name, nuname, base, root, date, data, trie)
    twists = "(conjs.map (twist (%s).ops))" % base
    auts = [r["aut"] for r in rows]
    out += ["",
            "theorem conjOK_conjs : conjOK %d %d %s conjs = true := by decide +kernel" % (p, c, nuname)]
    out += long_list_option(len(rows)) + [
            "theorem classOK_listed :",
            "    classOK (%s) (%d ^ %s.length) %s.length %d %d listed" % (base, p, nuname, nuname, c, e),
            "      ws = true := by decide +kernel",
            "theorem trieOK_listed : trieOK (%s) %d %d listed trie = true := by" % (base, c, e),
            "  decide +kernel",
            ""]
    if args.budget:
        plans = run_planner(["Enumeration.Unram.Q%d.Check" % p], data, base, c, e, twists,
                            args.budget, list(range(N)))
        out += defs_lines(base, c, e, fuel, twists, "List Nat")
    for k, ch in enumerate([] if args.budget else chunks):
        out += ["theorem check%d :" % k,
                "    checkTargets (%s) %d %d %d" % (base, c, e, fuel),
                "      (conjs.map (twist (%s).ops)) trie listed %d" % (base, ch[0]),
                "      [%s] = true := by decide +kernel"
                % ", ".join(str(rows[i]["aut"]) for i in ch)]
    out += ["", "end Enumeration.%s" % name]
    open(os.path.join(root, name, "Check.lean"), "w").write("\n".join(out) + "\n")
    parts = write_parts(os.path.join(root, name), name, cmd, plans, "List Nat", args.part) \
        if args.budget else []

    # ---- the statements ------------------------------------------------------------------
    out = ["import Enumeration.RelComplete"] + (["import Enumeration.Split"] if args.budget else []) + [
           "import Enumeration.Unram.Q%d" % p,
           "import Enumeration.Cases.%s.Check" % name] + ["import " + m for m in parts] + ["", "/-!",
           "# The extensions of `ℚ_%d` with `e = %d` and `f = %d`" % (p, e, f),
           "",
           "The %d Eisenstein polynomials `Enumeration.%s.listed` of degree %d over `ℤ_%d[t] / (ν)` are"
           % (N, name, e, p),
           "those of the LMFDB; the kernel's computation on them is in",
           "`Enumeration.Cases.%s.Check`. Here the general theorems turn that computation into" % name,
           "statements about fields, for a root `ζ` of `ν` and a root `x` of a listed polynomial:",
           "",
           "* `sound`: the field `ℚ_%d(ζ, x)` has degree `%d` and residue degree `%d`, at most the LMFDB's"
           % (p, e * f, f),
           "  number of automorphisms, and is not isomorphic to the field of another listed polynomial;",
           "* `complete`: every extension of `ℚ_%d` of degree `%d` and residue degree `%d` is `ℚ_%d(ζ, x)`"
           % (p, e * f, f, p),
           "  for a root `x` of exactly one listed polynomial.",
           "",
           "Generated by `%s`." % cmd,
           "-/", "", "namespace Enumeration.%s" % name, ""]
    if args.budget:
        out += statement_lines(base, c, e, fuel, twists, plans)
    out += ["/-- The pieces of the kernel's computation, put together. -/",
            "theorem check :",
            "    checkTargets (%s) %d %d %d" % (base, c, e, fuel),
            "      (conjs.map (twist (%s).ops)) trie listed 0 ws = true :=" % base]
    if args.budget:
        out += class_lines(N)
    elif len(chunks) == 1:
        out.append("  check0")
    else:
        out.append("  by")
        out.append("    have h0 := check0")
        for k in range(1, len(chunks)):
            out.append("    have h%d := checkTargets_append _ _ 0 h%d check%d" % (k, k - 1, k))
        out.append("    exact h%d" % (len(chunks) - 1))
    out += field_statements(p, e, f, c, N, name, nuname)
    open(os.path.join(root, name + ".lean"), "w").write("\n".join(out) + "\n")
    pieces = sum(plans[t][0] for t in plans) if args.budget else len(chunks)
    print("%s: %d polynomials, precision c = %d, fuel = %d, %d piece(s), conjugates %s"
          % (name, N, c, fuel, pieces, lean(conjs)))


if __name__ == "__main__":
    main()
