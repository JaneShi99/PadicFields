#!/usr/bin/env python3
"""Generate the Lean files of one totally ramified class from the LMFDB.

    python3 Enumeration/tools/gen_case.py P E [--chunk N] [--json FILE]

writes, for the Eisenstein polynomials of degree E over Q_P listed by the LMFDB (table
`lf_fields`, n = e = E, f = 1, column `eisen`),

    Enumeration/Cases/Q{P}E{E}/Check.lean   the data and the kernel's computation
    Enumeration/Cases/Q{P}E{E}.lean         the statements about fields

The data are read from the LMFDB's public read-only mirror through its MCP endpoint
(https://mcp.lmfdb.org/mcp), or from a JSON file saved earlier with --save. Nothing here is
trusted by Lean: the generated `Check.lean` only contains the polynomials, the claimed numbers of
automorphisms and `by decide +kernel`; a wrong entry makes the build fail. The trie of the
polynomials is computed in Lean from the list, or written as data (with --literal-trie, and
always with --budget); `trieOK` checks it in both cases.

The polynomials are listed in the order of their p-adic digits (the digit of level H is the digit
number H // e of the coefficient number H % e), which is the order of the leaves of the trie.

The LMFDB strings are parsed by a small recursive-descent parser (no `eval`).

With `--native [--ranges R]` the class is checked by `native_decide` instead of the kernel, and
its files go to the library EnumerationNative: see `native.py`. The statements are the same.
The rows are then fetched in pages and counted against the database.

With `--traversal RULES` the kernel checks each field by one computation of the traversal of
`Enumeration/Traversal.lean` with the named rules (`s`: rule S; `sc`: the rules S and C): see `traversal.py`. With
`--budget N` as well, the fields whose trees compute more than `N` children are checked in
pieces of at most `N` children. The statements are the same; they come from
`Enumeration/TraversalNat.lean`.
"""
import argparse
import datetime
import json
import os
import sys
import urllib.request

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from split import (run_planner, defs_lines, write_parts, statement_lines, class_lines,  # noqa: E402
                   trie_def, long_list_option)
import native  # noqa: E402
import traversal  # noqa: E402

URL = "https://mcp.lmfdb.org/mcp"
HEADERS = {
    "Content-Type": "application/json",
    "Accept": "application/json, text/event-stream",
    "User-Agent": "cli-client/0.1",
}


def _post(payload, session=None):
    headers = dict(HEADERS)
    if session:
        headers["Mcp-Session-Id"] = session
    req = urllib.request.Request(URL, data=json.dumps(payload).encode(), headers=headers)
    with urllib.request.urlopen(req, timeout=180) as resp:
        sid = resp.headers.get("Mcp-Session-Id")
        body = resp.read().decode()
    msgs = [json.loads(line[5:].strip()) for line in body.splitlines() if line.startswith("data:")]
    if not msgs and body.strip().startswith("{"):
        msgs.append(json.loads(body))
    return sid, msgs


def run_sql(sql, limit=100000):
    sid, _ = _post({"jsonrpc": "2.0", "id": 1, "method": "initialize",
                    "params": {"protocolVersion": "2025-03-26", "capabilities": {},
                               "clientInfo": {"name": "cli-client", "version": "0.1"}}})
    if sid:
        try:
            _post({"jsonrpc": "2.0", "method": "notifications/initialized"}, sid)
        except Exception:
            pass
    _, msgs = _post({"jsonrpc": "2.0", "id": 2, "method": "tools/call",
                     "params": {"name": "run_sql", "arguments": {"sql": sql, "limit": limit}}}, sid)
    for m in msgs:
        if "result" in m:
            for c in m["result"].get("content", []):
                if c.get("type") == "text":
                    return json.loads(c["text"])["rows"]
    raise RuntimeError("no result from the LMFDB endpoint: %r" % (msgs,))


# --------------------------------------------------------------------------------------------
# parser for LMFDB polynomial strings in x (and t)
# --------------------------------------------------------------------------------------------
def _tokenize(s):
    toks, i = [], 0
    while i < len(s):
        ch = s[i]
        if ch.isspace():
            i += 1
        elif ch.isdigit():
            j = i
            while j < len(s) and s[j].isdigit():
                j += 1
            toks.append(("int", int(s[i:j])))
            i = j
        elif ch in "xt":
            toks.append(("var", ch))
            i += 1
        elif ch in "+-*^()":
            toks.append((ch, ch))
            i += 1
        else:
            raise ValueError("unexpected character %r in %r" % (ch, s))
    return toks


def _add(a, b, sign=1):
    r = dict(a)
    for k, v in b.items():
        r[k] = r.get(k, 0) + sign * v
    return {k: v for k, v in r.items() if v}


def _mul(a, b):
    r = {}
    for (i1, j1), v1 in a.items():
        for (i2, j2), v2 in b.items():
            k = (i1 + i2, j1 + j2)
            r[k] = r.get(k, 0) + v1 * v2
    return {k: v for k, v in r.items() if v}


def parse_poly(s):
    """Parse into a dict {(degree in x, degree in t): integer}."""
    toks = _tokenize(s)
    pos = [0]

    def peek():
        return toks[pos[0]][0] if pos[0] < len(toks) else None

    def take():
        tok = toks[pos[0]]
        pos[0] += 1
        return tok

    def expr():
        if peek() == "-":
            take()
            r = _add({}, term(), -1)
        else:
            if peek() == "+":
                take()
            r = term()
        while peek() in ("+", "-"):
            op = take()[0]
            r = _add(r, term(), 1 if op == "+" else -1)
        return r

    def term():
        r = factor()
        while peek() == "*":
            take()
            r = _mul(r, factor())
        return r

    def factor():
        kind, val = take()
        if kind == "int":
            b = {(0, 0): val} if val else {}
        elif kind == "var":
            b = {(1, 0): 1} if val == "x" else {(0, 1): 1}
        elif kind == "(":
            b = expr()
            if take()[0] != ")":
                raise ValueError("expected )")
        elif kind == "-":
            return _add({}, factor(), -1)
        else:
            raise ValueError("unexpected token %r" % (kind,))
        if peek() == "^":
            take()
            kind, n = take()
            if kind != "int":
                raise ValueError("expected an exponent")
            r = {(0, 0): 1}
            for _ in range(n):
                r = _mul(r, b)
            return r
        return b

    r = expr()
    if pos[0] != len(toks):
        raise ValueError("trailing tokens in %r" % s)
    return r


# --------------------------------------------------------------------------------------------
def fetch_class(p, e, json_file=None):
    """The LMFDB rows of the totally ramified extensions of degree e of Q_p."""
    if json_file:
        rows = json.load(open(json_file))["rows"]
        rows = [r for r in rows if r["p"] == p and r["e"] == e and r["f"] == 1 and r["n"] == e]
    else:
        rows = run_sql("SELECT p, n, e, f, c, aut, new_label, eisen FROM lf_fields "
                       "WHERE p=%d AND n=%d AND e=%d AND f=1 ORDER BY c, new_label" % (p, e, e))
    rows.sort(key=lambda r: (r["c"], r["new_label"]))
    return rows


def prepare_class(p, e, rows):
    """The polynomials in the order of the generated list, with the checker's parameters.

    Returns (rows, polys, c, fuel, dig, Ds): the rows and the lists of coefficients in the order of
    their p-adic digits, the precision, the depth bound, the digits and the different exponents.
    """
    polys = []
    for r in rows:
        d = parse_poly(r["eisen"])
        assert d.get((e, 0)) == 1 and all(k[1] == 0 for k in d), r["eisen"]
        assert all(v >= 0 for v in d.values()), r["eisen"]
        polys.append([d.get((i, 0), 0) for i in range(e)])
    Dmax = max(r["c"] for r in rows)
    c = (2 * Dmax + 2 + e - 1) // e + 2          # precision: p-adic digits
    fuel = 4 * Dmax + 20                         # depth bound of the trees
    M, levels = p ** c, e * c
    assert all(a < M for q in polys for a in q)

    # the order of the digits
    def digits(q):
        return [(q[H % e] // p ** (H // e)) % p for H in range(levels)]

    def vp(n):
        k = 0
        while k < c and n % p == 0:
            n //= p
            k += 1
        return k

    def disc_exp(q):                             # the checker's `discExp`
        return min([e * c] + [e * vp((i * a) % M) + (i - 1) for i, a in enumerate(q + [1]) if i])

    order = sorted(range(len(rows)), key=lambda i: digits(polys[i]))
    rows, polys = [rows[i] for i in order], [polys[i] for i in order]
    dig = [digits(q) for q in polys]
    Ds = [disc_exp(q) for q in polys]
    assert Ds == [r["c"] for r in rows], "the different exponents differ from the LMFDB's"
    return rows, polys, c, fuel, dig, Ds


def field_statements(p, e, c, N, name, bound=False):
    """The theorems `sound` and `complete` of a class, from `classOK_listed`, `trieOK_listed` and
    `check`, however these are proved; with `bound`, from `classOK_listed` and `bound`."""
    by = ("class_sound_nb classOK_listed bound", "complete_sigma_nb classOK_listed bound") if bound \
        else ("class_sound classOK_listed trieOK_listed check",
              "complete_sigma classOK_listed trieOK_listed check")
    return ["",
            "open Polynomial IntermediateField ValuativeRel in",
            "/-- The fields defined by the %d listed polynomials are totally ramified extensions of degree" % N,
            "`%d` of `ℚ_%d`, pairwise non-isomorphic, with at most the listed numbers of automorphisms. -/" % (e, p),
            "theorem sound {t : ℕ} (ht : t < listed.length) {x : SeparableClosure ℚ_[%d]}" % p,
            "    (hx : aeval x (monicPoly (natι %d) (listed.getD t [])) = 0) :" % p,
            "    Module.finrank ℚ_[%d] ℚ_[%d]⟮x⟯ = %d ∧ MassFormula.IsTotallyRamified ℚ_[%d]⟮x⟯ ∧" % (p, p, e, p),
            "      MassFormula.w ℚ_[%d]⟮x⟯ ≤ ws.getD t 0 ∧" % p,
            "      ∀ j < listed.length, j ≠ t → ∀ y : SeparableClosure ℚ_[%d]," % p,
            "        aeval y (monicPoly (natι %d) (listed.getD j [])) = 0 →" % p,
            "          IsEmpty (↥ℚ_[%d]⟮y⟯ ≃ₐ[ℚ_[%d]] ↥ℚ_[%d]⟮x⟯) :=" % (p, p, p),
            "  %s ht hx" % by[0],
            "",
            "open IntermediateField in",
            "/-- **The totally ramified extensions of degree `%d` of `ℚ_%d`.** Every totally ramified" % (e, p),
            "extension of `ℚ_%d` of degree `%d` inside the separable closure is isomorphic to the field of" % (p, e),
            "exactly one of the %d listed polynomials. -/" % N,
            "theorem complete (E : IntermediateField ℚ_[%d] (SeparableClosure ℚ_[%d]))" % (p, p),
            "    (hE : E ∈ MassFormula.sigma ℚ_[%d] %d) :" % (p, e),
            "    ∃! t, t < listed.length ∧ Nonempty (E ≃ₐ[ℚ_[%d]] ℚ_[%d]⟮root %d %d %d listed t⟯) :=" % (p, p, p, c, e),
            "  %s E hE" % by[1],
            "", "end Enumeration.%s" % name]


def write_native(args, p, e, rows, polys, c, fuel, date):
    """The class checked by `native_decide` (see native.py)."""
    N, name = len(rows), "Q%dE%d" % (p, e)
    root = args.root or native.ROOT
    base = "natBase %d %d" % (p, c)
    cmd = "Enumeration/tools/gen_case.py %d %d --native" % (p, e) + (
        " --ranges %d" % args.ranges if args.ranges != 1 else "")
    heading = "The totally ramified extensions of degree %d of `ℚ_%d`" % (e, p)
    source = ("The %d Eisenstein polynomials of degree %d over `ℚ_%d` listed by the LMFDB (table "
              "`lf_fields`, `p = %d`, `n = e = %d`, `f = 1`, column `eisen`; retrieved %s), in the order "
              "of their `p`-adic digits, each as its coefficients of `1, x, …, x^%d`, with the LMFDB's "
              "automorphism counts (column `aut`)." % (N, e, p, p, e, date, e - 1))
    static = [("classOK_listed", ["classOK (%s) %d 1 %d %d listed ws" % (base, p, c, e)]),
              ("trieOK_listed", ["trieOK (%s) %d %d listed trie" % (base, c, e)])]
    call = ["checkTargets (%s) %d %d %d [id] trie listed" % (base, c, e, fuel)]
    mods, check = native.write_class(root, name, heading, source, cmd, ["Enumeration.Checker"], "Nat",
                                     "decodeRows", [], base, c, e, static, call, polys,
                                     [r["aut"] for r in rows], args.ranges)
    mod = "%s.Cases.%s" % (native.LIB, name)
    out = ["import Enumeration.Complete", "import Enumeration.Ranges", "import %s.Check" % mod]
    out += ["import " + m for m in mods] + ["", "/-!", "# " + heading, ""]
    out += native.para(
        "The %d Eisenstein polynomials `Enumeration.%s.listed` of degree %d over `ℚ_%d` are those of the "
        "LMFDB. The computations on them are in `%s.Check` and in the files of the ranges, and are done "
        "by `native_decide`: every theorem here rests on the axioms of those computations. Here the "
        "kernel puts the ranges together, and the general theorems turn the computations into "
        "statements about fields:" % (N, name, e, p, mod))
    out += ["",
            "* `sound`: the fields defined by the listed polynomials are totally ramified of degree `%d`," % e,
            "  pairwise non-isomorphic, and have at most the LMFDB's numbers of automorphisms;",
            "* `complete`: every totally ramified extension of `ℚ_%d` of degree `%d` is isomorphic to the" % (p, e),
            "  field of exactly one listed polynomial.",
            "",
            "Generated by `%s`." % cmd,
            "-/", "", "namespace Enumeration.%s" % name, ""]
    out += check + field_statements(p, e, c, N, name)
    open(os.path.join(root, "Cases", name + ".lean"), "w").write("\n".join(out) + "\n")
    print("%s: %d polynomials, precision c = %d, fuel = %d, native, %d range(s)" % (
        name, N, c, fuel, args.ranges))


def write_traversal(args, p, e, c, fuel, N, name, root, date, data, trie=None):
    """The class checked field by field by the traversal with rules (see traversal.py). `trie`:
    the trie in parts (`traversal.trie_parts`), if it is written so."""
    base = "natBase %d %d" % (p, c)
    called = traversal.RULES[args.traversal]["called"]
    data = traversal.long_data(data, N)
    cmd = "Enumeration/tools/gen_case.py %d %d --traversal %s" % (p, e, args.traversal) + (
        " --budget %d" % args.budget if args.budget else "") + (
        " --roots %d" % args.roots if args.roots else "") + (
        " --part %d" % args.part if args.part != 200 else "") + (
        " --trie-parts %d" % args.trie_parts if args.trie_parts else "")
    cuts = traversal.run_cuts([], data, base, c, e, fuel, args.traversal, "[id]",
                              args.budget, args.roots) if args.budget else None
    heading = "The totally ramified extensions of degree %d of `ℚ_%d`" % (e, p)
    source = ["The %d Eisenstein polynomials of degree %d over `ℚ_%d` listed by the LMFDB (table" % (N, e, p),
              "`lf_fields`, `p = %d`, `n = e = %d`, `f = 1`, column `eisen`; retrieved %s), in the order" % (p, e, date),
              "of their `p`-adic digits, with the LMFDB's automorphism counts (column `aut`). Generated by",
              "`%s`." % cmd]
    static = ["theorem classOK_listed : classOK (%s) %d 1 %d %d listed ws = true := by decide +kernel"
              % (base, p, c, e),
              "theorem trieOK_listed : trieOK (%s) %d %d listed trie = true := by decide +kernel"
              % (base, c, e)]
    if trie:
        static[-1:] = trie[1]
    parts = traversal.write_checks(os.path.join(root, name), name, heading, source, cmd, data, static,
                                   base, c, e, fuel, "[id]", "Nat", N, args.traversal, args.part,
                                   cuts=cuts, trie_in_parts=bool(trie))
    out = ["import Enumeration.TraversalNat"]
    out += ["import " + m for m in traversal.RULES[args.traversal]["proof"]]
    out += ["import Enumeration.TriePartsSpec"] if trie else []
    out += ["import Enumeration.Cases.%s.Check" % name]
    out += ["import " + m for m in parts] + ["", "/-!", "# " + heading, ""]
    out += native.para(
        "The %d Eisenstein polynomials `Enumeration.%s.listed` of degree %d over `ℚ_%d` are those of the "
        "LMFDB. The kernel checks each field by one computation of the traversal with %s "
        "(`Enumeration/Traversal.lean`), in `Enumeration.Cases.%s.Check` and the files of the parts. "
        "Here the general theorems turn those computations into statements about fields:"
        % (N, name, e, p, called, name))
    out += ["",
            "* `bound`: what the computations prove about the roots of the listed polynomials",
            "  (`NatClassBound`);",
            "* `sound`: the fields defined by the listed polynomials are totally ramified of degree `%d`," % e,
            "  pairwise non-isomorphic, and have at most the LMFDB's numbers of automorphisms;",
            "* `complete`: every totally ramified extension of `ℚ_%d` of degree `%d` is isomorphic to the" % (p, e),
            "  field of exactly one listed polynomial.",
            "",
            *traversal.generated_by(cmd),
            "-/", "", "namespace Enumeration.%s" % name, ""]
    out += (trie[2] if trie else []) + traversal.check_lines(N, "[id]", cuts) + [
        "",
        "/-- The bounds for the roots of the listed polynomials that the computations prove. -/",
        "theorem bound : NatClassBound %d %d %d listed ws :=" % (p, c, e),
        "  natClassBound_of_checkTargetsBy classOK_listed",
        "    (leafSound_rootLeavesR (fun _ hj => classOK_polyOK classOK_listed hj) trieOK_listed",
        "      (%s)) check" % traversal.rules_sound(args.traversal, base, p, c, e)]
    out += field_statements(p, e, c, N, name, bound=True)
    open(os.path.join(root, name + ".lean"), "w").write("\n".join(out) + "\n")
    print("%s: %d polynomials, precision c = %d, fuel = %d, traversal %s, %d field(s) in %d file(s)" % (
        name, N, c, fuel, args.traversal, N, len(parts)) + (
        "; %d field(s) in %d piece(s)" % (len(cuts), sum(k for k, _ in cuts.values())) if cuts else ""))


def main():
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawTextHelpFormatter)
    ap.add_argument("p", type=int)
    ap.add_argument("e", type=int)
    ap.add_argument("--chunk", type=int, default=12, help="targets per kernel computation")
    ap.add_argument("--json", help="read the LMFDB rows from this file instead of the network")
    ap.add_argument("--save", help="save the LMFDB rows to this file")
    ap.add_argument("--date", help="retrieval date to record (default: today)")
    ap.add_argument("--budget", type=int,
                    help="check the tree of each field in pieces of about this many nodes "
                         "(see split.py); needed where one field is too much for the kernel. "
                         "With --traversal: only the fields whose trees compute more children "
                         "than this, in pieces of at most so many (see traversal.py)")
    ap.add_argument("--part", type=int, default=200,
                    help="with --budget: pieces per file `Part k.lean` (default 200); "
                         "with --traversal: computations (fields or pieces) per file")
    ap.add_argument("--literal-trie", action="store_true",
                    help="write the trie as data instead of computing it from the list")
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
    p, e = args.p, args.e
    if args.traversal:
        assert not args.native
        args.literal_trie = True
    if args.native:
        assert not (args.budget or args.json or args.literal_trie)
        rows = native.fetch("p=%d AND n=%d AND e=%d AND f=1" % (p, e, e),
                            "p, n, e, f, c, aut, new_label, eisen", args.cache)
        rows.sort(key=lambda r: (r["c"], r["new_label"]))
    else:
        rows = fetch_class(p, e, args.json)
    if args.save:
        json.dump({"rows": rows}, open(args.save, "w"))
    date = args.date or datetime.date.today().isoformat()
    N = len(rows)
    if N == 0:
        sys.exit("no fields found")
    # the list in the order of the digits, and the trie (untrusted: Lean checks it with `trieOK`)
    rows, polys, c, fuel, dig, Ds = prepare_class(p, e, rows)
    levels = e * c
    if args.native:
        return write_native(args, p, e, rows, polys, c, fuel, date)

    if args.budget:
        args.chunk = 1
        args.literal_trie = True
    chunks = [list(range(a, min(a + args.chunk, N))) for a in range(0, N, args.chunk)]
    name = "Q%dE%d" % (p, e)
    root = os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "Cases")
    if args.traversal and args.out:
        root = args.out
    os.makedirs(os.path.join(root, name), exist_ok=True)
    coeffs = ", ".join(["1"] + ["x"] + ["x^%d" % i for i in range(2, e)][: max(0, e - 2)])
    if e > 5:
        coeffs = "1, x, …, x^%d" % (e - 1)

    # ---- Check.lean ----------------------------------------------------------------------
    def wrap(prefix, items, width=100):
        """`prefix[a, b, …]`, broken over lines of at most `width` characters."""
        lines, cur = [], prefix + "["
        for k, it in enumerate(items):
            piece = it + ("," if k < len(items) - 1 else "]")
            if len(cur) + len(piece) + 1 > width:
                lines.append(cur)
                cur = "  " + piece
            else:
                cur += ("" if cur.endswith("[") else " ") + piece
        return lines + [cur]

    base = "natBase %d %d" % (p, c)
    cmd = "Enumeration/tools/gen_case.py %d %d" % (p, e) + (" --budget %d" % args.budget if args.budget else "")
    if args.budget and args.part != 200:
        cmd += " --part %d" % args.part
    pieces_doc = [
        "This file imports only `Enumeration.Checker`, so that the Lean kernel evaluates the checker in a",
        "small environment: `classOK_listed` is the static check, `trieOK_listed` says that `trie` is a",
        "trie of `listed`, and `check0`, … are the trees of the fields, in pieces of at most %d. What" % args.chunk,
        "these computations mean is stated in `Enumeration.Cases.%s`." % name]
    if args.budget:
        pieces_doc = [
            "This file imports only the checkers, so that the Lean kernel evaluates in a small",
            "environment: `classOK_listed` is the static check, and `trieOK_listed` says that `trie` is",
            "a trie of `listed`. The tree of a field is too large for one computation of the kernel, so",
            "it is checked in pieces (`Enumeration/SplitChecker.lean`): `cutOK` is one piece of a plan",
            "and `planFits` its bookkeeping. The plans and the computations are in the files `Part1`, …",
            "next to this one. The plans were found by `Enumeration/SplitPlan.lean` with the budget %d," % args.budget,
            "and nothing of them is trusted. What these computations mean is stated in",
            "`Enumeration.Cases.%s`." % name]
    out = ["import Enumeration.SplitChecker" if args.budget else "import Enumeration.Checker", "", "/-!",
           "# The totally ramified extensions of degree %d of `ℚ_%d`: data and computation" % (e, p),
           "",
           "The %d Eisenstein polynomials of degree %d over `ℚ_%d` listed by the LMFDB (table" % (N, e, p),
           "`lf_fields`, `p = %d`, `n = e = %d`, `f = 1`, column `eisen`; retrieved %s), in the order" % (p, e, date),
           "of their `p`-adic digits, with the LMFDB's automorphism counts (column `aut`). Generated by",
           "`%s`." % cmd,
           ""] + pieces_doc + [
           "-/", "", "namespace Enumeration.%s" % name, "",
           "/-- The coefficients of `%s` of the listed monic polynomials of degree %d; the comment" % (coeffs, e),
           "gives the LMFDB label. -/",
           "def listed : List (List Nat) := ["]
    for i, (r, q) in enumerate(zip(rows, polys)):
        out.append("  [%s]%s  -- %d: %s" % (", ".join(map(str, q)), "," if i < N - 1 else "", i,
                                           r["new_label"]))
    out += ["]", "", "/-- The LMFDB's automorphism counts. -/"]
    out += wrap("def ws : List Nat := ", [str(r["aut"]) for r in rows])
    out.append("")
    trie = None
    if args.traversal and args.trie_parts:
        trie = traversal.trie_parts("Nat", ["[%s]" % ", ".join(map(str, q)) for q in polys], dig, Ds, levels,
                                    args.trie_parts, base, c, e)
        out += trie[0]
    elif args.literal_trie:
        out += trie_def("Nat", ["[%s]" % ", ".join(map(str, q)) for q in polys], dig, Ds, levels)
    else:
        out += ["/-- A trie of `listed`, computed from the list. -/",
                "def trie : Trie Nat := mkTrie (%s) %d %d listed" % (base, c, e)]
    data = out[out.index("namespace Enumeration.%s" % name) + 1:]
    if args.traversal:
        return write_traversal(args, p, e, c, fuel, N, name, root, date, data, trie)
    out += [""] + long_list_option(len(rows)) + [
            "theorem classOK_listed : classOK (%s) %d 1 %d %d listed ws = true := by decide +kernel"
            % (base, p, c, e),
            "theorem trieOK_listed : trieOK (%s) %d %d listed trie = true := by decide +kernel"
            % (base, c, e),
            ""]
    auts = [r["aut"] for r in rows]
    if args.budget:
        plans = run_planner([], data, base, c, e, "[id]", args.budget, list(range(N)))
        out += defs_lines(base, c, e, fuel, "[id]", "Nat")
    for k, ch in enumerate([] if args.budget else chunks):
        head = "theorem check%d :" % k
        call = "checkTargets (%s) %d %d %d [id] trie listed %d" % (base, c, e, fuel, ch[0])
        piece = "[%s] = true := by decide +kernel" % ", ".join(str(rows[i]["aut"]) for i in ch)
        if len(head) + len(call) + len(piece) + 2 <= 100:
            out.append("%s %s %s" % (head, call, piece))
        elif len(call) + len(piece) + 5 <= 100:
            out += [head, "    %s %s" % (call, piece)]
        else:
            out += [head, "    " + call, "      " + piece]
    out += ["", "end Enumeration.%s" % name]
    open(os.path.join(root, name, "Check.lean"), "w").write("\n".join(out) + "\n")
    parts = write_parts(os.path.join(root, name), name, cmd, plans, "Nat", args.part) if args.budget else []

    # ---- the statements ------------------------------------------------------------------
    out = ["import Enumeration.Complete"] + (["import Enumeration.Split"] if args.budget else []) + [
           "import Enumeration.Cases.%s.Check" % name] + ["import " + m for m in parts] + ["", "/-!",
           "# The totally ramified extensions of degree %d of `ℚ_%d`" % (e, p),
           "",
           "The %d Eisenstein polynomials `Enumeration.%s.listed` of degree %d over `ℚ_%d` are those of" % (N, name, e, p),
           "the LMFDB; the kernel's computation on them is in `Enumeration.Cases.%s.Check`. Here the" % name,
           "general theorems turn that computation into statements about fields:",
           "",
           "* `sound`: the fields defined by the listed polynomials are totally ramified of degree `%d`," % e,
           "  pairwise non-isomorphic, and have at most the LMFDB's numbers of automorphisms;",
           "* `complete`: every totally ramified extension of `ℚ_%d` of degree `%d` is isomorphic to the" % (p, e),
           "  field of exactly one listed polynomial.",
           "",
           "Generated by `%s`." % cmd,
           "-/", "", "namespace Enumeration.%s" % name, ""]
    if args.budget:
        out += statement_lines(base, c, e, fuel, "[id]", plans)
    out.append("/-- The pieces of the kernel's computation, put together. -/")
    out.append("theorem check :")
    out.append("    checkTargets (natBase %d %d) %d %d %d [id] trie listed 0 ws = true :=" % (p, c, c, e, fuel))
    expr = "check0"
    for k in range(1, len(chunks)):
        expr = "checkTargets_append _ _ 0 (%s) check%d" % (expr, k) if k > 1 else \
            "checkTargets_append _ _ 0 check0 check1"
    # break the nested term over lines
    if args.budget:
        out += class_lines(N)
    elif len(expr) + 2 <= 100:
        out.append("  " + expr)
    else:
        out.append("  by")
        out.append("    have h0 := check0")
        for k in range(1, len(chunks)):
            out.append("    have h%d := checkTargets_append _ _ 0 h%d check%d" % (k, k - 1, k))
        out.append("    exact h%d" % (len(chunks) - 1))
    out += field_statements(p, e, c, N, name)
    open(os.path.join(root, name + ".lean"), "w").write("\n".join(out) + "\n")
    pieces = sum(plans[t][0] for t in plans) if args.budget else len(chunks)
    print("%s: %d polynomials, precision c = %d, fuel = %d, %d piece(s)%s" % (
        name, N, c, fuel, pieces, " in %d file(s)" % len(parts) if parts else ""))


if __name__ == "__main__":
    main()
