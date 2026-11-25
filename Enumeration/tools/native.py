#!/usr/bin/env python3
"""The native mode of the class generators: a wild class checked by `native_decide`.

`gen_case.py P E --native` and `gen_rel.py P E F --native` write, for a class X, under
`EnumerationNative/Cases/`:

    X/Data1.lean, ...   the polynomials and the automorphism counts as text: strings of at most
                        4,096 fields, at most 65,536 fields to a file; no imports
    X/Check.lean        the list, read from the text by `Enumeration/Rows.lean`; the trie, computed
                        by `mkTrie`; the static checks, one `native_decide`
    X/Range1.lean, ...  the trees of the fields, a range of fields in each file, one
                        `native_decide` each (`--ranges R`, default 1)
    X.lean              the ranges put together by the kernel (`Enumeration/Ranges.lean`), and
                        the same theorems `sound` and `complete` as for a class checked by the kernel

The statements are those of the classes checked by the kernel: the general theorems take the
Boolean facts `classOK_listed`, `trieOK_listed`, `check` (and `conjOK_conjs`), and only the way
these are proved differs. See `nov-24-native-design.md`.

Here: the rows of a class from the LMFDB, fetched in pages and counted; and the writers of the
files. Nothing here is trusted by Lean: a wrong list fails the checks.
"""
import glob
import hashlib
import json
import os

HERE = os.path.dirname(os.path.abspath(__file__))
LIB = "EnumerationNative"
ROOT = os.path.join(HERE, "..", "..", LIB)
STRING_ROWS = 4096        # fields to a string
FILE_ROWS = 65536         # fields to a file
PAGE = 50000              # rows to a query: the endpoint returns at most 100,000


def fetch(where, cols, cache=None, page=PAGE):
    """All the rows of `lf_fields` with the condition `where`: fetched in pages in the order of
    the labels, each page after the last label of the one before. The labels must be distinct
    and their number the database's count for `where`."""
    from gen_case import run_sql
    assert "new_label" in cols

    def ask(sql):
        if cache:
            path = os.path.join(cache, hashlib.sha256(sql.encode()).hexdigest()[:24] + ".json")
            if os.path.exists(path):
                return json.load(open(path))["rows"]
        rows = run_sql(sql, limit=page + 1)
        if cache:
            os.makedirs(cache, exist_ok=True)
            json.dump({"sql": sql, "rows": rows}, open(path, "w"))
        return rows

    count = ask("SELECT COUNT(*) AS cnt FROM lf_fields WHERE %s" % where)[0]["cnt"]
    rows, last = [], ""
    while True:
        part = ask("SELECT %s FROM lf_fields WHERE %s AND new_label > '%s' ORDER BY new_label LIMIT %d"
                   % (cols, where, last, page))
        assert len(part) <= page, "the endpoint returned more rows than asked for"
        rows += part
        if len(part) < page:
            break
        last = part[-1]["new_label"]
    labels = [r["new_label"] for r in rows]
    assert len(set(labels)) == len(labels), "a label occurs twice in the pages"
    assert len(rows) == count, "%d rows fetched, the database counts %d" % (len(rows), count)
    return rows


def para(text, width=100):
    """A paragraph of a comment, broken at spaces."""
    lines, cur = [], ""
    for w in text.split():
        if cur and len(cur) + 1 + len(w) > width:
            lines.append(cur)
            cur = w
        else:
            cur = (cur + " " + w) if cur else w
    return lines + [cur]


def names(prefix, fn, items, width=100):
    """`prefix[fn items…]`, broken over lines."""
    lines, cur = [], prefix + "["
    for k, it in enumerate(items):
        piece = "%s %s%s" % (fn, it, "," if k < len(items) - 1 else "]")
        if len(cur) + len(piece) + 1 > width:
            lines.append(cur)
            cur = "  " + piece
        else:
            cur += ("" if cur.endswith("[") else " ") + piece
    return lines + [cur]


def row_text(q):
    """A polynomial as a line of text: numbers separated by spaces; for a list of codes, the
    codes separated by `;`."""
    if q and isinstance(q[0], list):
        return ";".join(" ".join(map(str, a)) for a in q)
    return " ".join(map(str, q))


def write_class(root, name, heading, source, cmd, check_imports, sigma, decoder, pre_defs, base,
                c, e, static, call, polys, auts, nranges):
    """The files `Data*.lean`, `Check.lean` and `Range*.lean` of the class `name`.

    `static` lists (theorem, lines of a Boolean term): the static checks, proved together by one
    `native_decide`. `call` is the lines of `checkTargets … trie listed`, without the first
    field and the claims. Returns the modules of the ranges and the lines of the theorem
    `check`."""
    N = len(polys)
    assert N == len(auts) and 1 <= nranges <= N
    folder = os.path.join(root, "Cases", name)
    os.makedirs(folder, exist_ok=True)
    for old in glob.glob(os.path.join(folder, "Data*.lean")) + glob.glob(os.path.join(folder, "Range*.lean")):
        os.remove(old)
    mod = "%s.Cases.%s" % (LIB, name)
    ns = "Enumeration.%s" % name

    # ---- Data*.lean ----------------------------------------------------------------------
    strings = [(a, min(a + STRING_ROWS, N)) for a in range(0, N, STRING_ROWS)]
    per_file = FILE_ROWS // STRING_ROWS
    files = [strings[i:i + per_file] for i in range(0, len(strings), per_file)]
    k = 0
    for m, group in enumerate(files, 1):
        out = ["/-!", "# %s: the list, file %d of %d" % (heading, m, len(files)), ""]
        out += para("The fields %d to %d of the %d of `%s`: `rows k` holds the polynomials of at most %d "
                    "fields as text, one polynomial on a line, and `auts k` the automorphism counts of the "
                    "same fields, in the same order. The text is read in `%s.Check`. Generated by `%s`."
                    % (group[0][0], group[-1][1] - 1, N, ns, STRING_ROWS, mod, cmd))
        out += ["-/", "", "namespace %s" % ns, ""]
        for a, b in group:
            k += 1
            out += ["/-- The polynomials of the fields %d to %d. -/" % (a, b - 1),
                    'def rows%d : String := "%s"' % (k, "\n".join(row_text(q) for q in polys[a:b])),
                    "",
                    "/-- The automorphism counts of the fields %d to %d. -/" % (a, b - 1)]
            nums, lines, cur = [str(w) for w in auts[a:b]], [], ""
            for w in nums:
                if cur and len(cur) + 1 + len(w) > 96:
                    lines.append(cur)
                    cur = w
                else:
                    cur = (cur + " " + w) if cur else w
            out += ['def auts%d : String := "%s"' % (k, "\n".join(lines + [cur])), ""]
        out += ["end %s" % ns]
        open(os.path.join(folder, "Data%d.lean" % m), "w").write("\n".join(out) + "\n")

    # ---- Check.lean ----------------------------------------------------------------------
    out = ["import Enumeration.Rows"] + ["import " + m for m in check_imports]
    out += ["import %s.Data%d" % (mod, m) for m in range(1, len(files) + 1)]
    out += ["", "/-!", "# %s: data and computation" % heading, ""]
    out += para(source + " Generated by `%s`." % cmd)
    out += [""]
    out += para("The class is checked by `native_decide`: the checker runs as compiled code, and each "
                "computation is taken on trust through an axiom of its own. The polynomials are text, in "
                "the files `Data1`, … next to this one, read by `Enumeration.%s`; the trie is computed "
                "from the list. `static` is the static checks in one computation, and its parts follow "
                "from it in the kernel. The trees of the fields are checked in the files `Range1`, … "
                "next to this one, a range of fields in each. What these computations mean is stated "
                "in `%s`." % (decoder, mod))
    out += ["-/", "", "namespace %s" % ns, ""] + pre_defs
    out += ["/-- The listed polynomials, read from the text. -/"]
    sig = "(%s)" % sigma if " " in sigma else sigma
    out += names("def listed : List (List %s) := List.flatten " % sig, decoder,
                 ["rows%d" % i for i in range(1, len(strings) + 1)])
    out += ["", "/-- The LMFDB's automorphism counts. -/"]
    out += names("def ws : List Nat := List.flatten ", "decodeNums",
                 ["auts%d" % i for i in range(1, len(strings) + 1)])
    out += ["", "/-- A trie of `listed`, computed from the list. -/",
            "def trie : Trie %s := mkTrie (%s) %d %d listed" % (sig, base, c, e),
            "", "/-- The static checks, run as compiled code. -/", "theorem static :"]
    for i, (_, t) in enumerate(static):
        out.append("    %s%s" % ("(" if i == 0 else "  ", t[0]))
        out += ["        " + x for x in t[1:]]
        out[-1] += " &&" if i < len(static) - 1 else ") = true := by"
    out += ["  native_decide", ""]
    assert len(static) in (2, 3)
    if len(static) == 2:
        proofs = ["(Bool.and_eq_true_iff.1 static).1", "(Bool.and_eq_true_iff.1 static).2"]
    else:
        proofs = ["(Bool.and_eq_true_iff.1 (Bool.and_eq_true_iff.1 static).1).1",
                  "(Bool.and_eq_true_iff.1 (Bool.and_eq_true_iff.1 static).1).2",
                  "(Bool.and_eq_true_iff.1 static).2"]
    for (thm, t), pr in zip(static, proofs):
        out += ["theorem %s :" % thm, "    " + t[0]] + ["      " + x for x in t[1:]]
        out[-1] += " = true :="
        out.append("  " + pr)
    out += ["", "end %s" % ns]
    open(os.path.join(folder, "Check.lean"), "w").write("\n".join(out) + "\n")

    # ---- Range*.lean ---------------------------------------------------------------------
    bounds = [N * i // nranges for i in range(nranges + 1)]
    mods = []
    for k in range(1, nranges + 1):
        a, b = bounds[k - 1], bounds[k]
        claims = "(ws.drop %d)" % a if k == nranges else "((ws.drop %d).take %d)" % (a, b - a)
        out = ["import %s.Check" % mod, "", "/-!",
               "# %s: the fields %d to %d" % (heading, a, b - 1), ""]
        out += para("The trees of these fields, in one computation of `native_decide`. Generated by `%s`."
                    % cmd)
        out += ["-/", "", "namespace %s" % ns, "", "theorem range%d :" % k, "    " + call[0]]
        out += ["      " + x for x in call[1:]]
        out[-1] += " %d" % a
        out += ["      %s = true := by" % claims, "  native_decide", "", "end %s" % ns]
        open(os.path.join(folder, "Range%d.lean" % k), "w").write("\n".join(out) + "\n")
        mods.append("%s.Range%d" % (mod, k))

    # ---- the theorem `check` -------------------------------------------------------------
    lines = ["/-- The ranges of fields, put together. -/", "theorem check :", "    " + call[0]]
    lines += ["      " + x for x in call[1:]]
    lines[-1] += " 0 ws = true :="
    if nranges == 1:
        lines.append("  checkTargets_of_drop_zero range1")
    else:
        lines.append("  checkTargets_of_drop_zero <|")
        lines += ["    checkTargets_drop_of_take range%d <|" % k for k in range(1, nranges)]
        lines.append("    range%d" % nranges)
    return mods, lines
