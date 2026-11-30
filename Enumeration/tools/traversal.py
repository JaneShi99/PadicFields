"""The files of a class checked by the traversal of `Enumeration/Traversal.lean`.

Used by `gen_case.py --traversal RULES` and `gen_rel.py --traversal RULES`. The kernel checks
each field by one computation, `fieldOK t = true`, where `fieldOK t` runs `rootLeavesR` with the
chosen rules on the listed polynomial `t`.

    Cases/{name}/Check.lean     the data, the static checks, `leaves` and `fieldOK`
    Cases/{name}/Part k.lean    the computations `field t : fieldOK t = true`
    Cases/{name}.lean           the statements (written by the caller, from `check_lines`)

With `--budget N` a field whose trees compute more than `N` children is checked in pieces
instead, because the memory of the kernel grows with one computation: `cut t` says where its
trees are cut (`Enumeration/TraversalCut.lean`), the files of the parts have one computation
`cut t_i` for each piece, and the statement file puts them together to `field t`
(`checkTargetsBy_of_cut`). The cuts are found by running `Enumeration/TraversalPlan.lean` as
compiled code (`run_cuts`); Lean trusts none of it.

With `--roots R` as well, a root of a tree counts as the `R`-th part of a child. A field with
residue degree `f` has `(q - 1) f` roots, `q = p ^ f`, and with rule C few children; the roots
are then most of the work, and a field without children can still be too much for one
computation. Without `--roots` only the children are counted.

With `--trie-parts N` the trie of the class is written in parts of at most `N` polynomials
(`trie_parts`). The check `trieOK` of the trie is one computation, and for a class of some
thousand fields it takes more memory than the fields do. `Check.lean` then has one computation
`triePart k` for each part (`Trie.partOK`, `Enumeration/TrieParts.lean`), and the statement file
puts them together to `trieOK_listed` (`trieOK_of_parts`, `Enumeration/TriePartsSpec.lean`).

The rules are named as on the command line (`RULES`): `s` is rule S alone (`Rules.sOnly`), `sc`
the rules S and C (`Rules.sc`, `Enumeration/RuleC.lean`). Each name comes with the modules of
its code and of the proof that the rules are sound, and with that proof, which the statement
file uses.
"""
import os
import re

from split import tree, wrap_words, long_list_option, long_term_option, run_lean, trie_lines

# The rules, as named on the command line. `name`: the function that gives the value of `Rules`;
# `value`: that value; `called`: what the rules are called in the texts; `code`: the modules that
# `Check.lean` imports for them besides the traversal; `proof`: the modules that the statement
# file imports for `sound`; `sound`: the proof of `Rules.Sound`. `value` and `sound` are formats
# of the base, `p`, `c` and `e`.
RULES = {
    "s": dict(name="Rules.sOnly", value="Rules.sOnly (%(base)s)", called="rule S", code=[], proof=[],
              sound="Rules.sOnly_sound (%(base)s) %(p)d %(c)d %(e)d trie listed"),
    "sc": dict(name="Rules.sc", value="Rules.sc (%(base)s) %(c)d %(e)d", called="the rules S and C",
               code=["Enumeration.RuleC"], proof=["Enumeration.RuleCSound"],
               sound="Rules.sc_sound (fun _ hj => classOK_polyOK classOK_listed hj) trieOK_listed"),
}


def rules_value(rules, base, c, e):
    """The value of `Rules` of the rules named `rules`, as a Lean term."""
    return RULES[rules]["value"] % dict(base=base, c=c, e=e)


def rules_sound(rules, base, p, c, e):
    """The proof that the rules named `rules` are sound, as a Lean term of the statement file."""
    return RULES[rules]["sound"] % dict(base=base, p=p, c=c, e=e)


def groups(n, limit, cuts=None):
    """The fields `0, …, n - 1` in consecutive groups of at most `limit` computations (a group
    has at least one field): a field is one computation, or as many as its cut has pieces."""
    out, cur, size = [], [], 0
    for t in range(n):
        k = cuts[t][0] if cuts and t in cuts else 1
        if cur and size + k > limit:
            out.append(cur)
            cur, size = [], 0
        cur.append(t)
        size += k
    return out + ([cur] if cur else [])


def long_data(data, n):
    """The lines `data` (the definitions of `listed`, `ws` and `trie`) with the options that a
    class of `n` fields needs. The recursion of Lean's compiler follows the size of the list:
    the default limit was enough for 529 fields of degree 23 ((23, 23)) and not for 1,562 of
    degree 22 ((22, 11)), where 16 times the number of fields was enough and 8 times was not.
    Above about 2,100 fields the elaboration of the list and of the trie also runs out of
    heartbeats ((21, 7), (12, 2)). The list `ws` of the automorphism counts needs the option
    too when it is long: the default limit was enough for 4,565 fields ((20, 5)) and not for
    8,188 ((16, 2)), where twice the number of fields was enough and once was not. Classes of at
    most 1,000 fields get no option, so that the files already checked stay as they were."""
    if n <= 1000:
        return data
    out = list(data)
    i = next(k for k, l in enumerate(out) if l.startswith("def listed"))
    start = max(k for k in range(i) if out[k].startswith("/--"))
    end = next(k for k in range(i, len(out)) if out[k] == "]")
    words = sum(len(l.split()) for l in out[i:end + 1])
    trie = next((k for k in range(end, len(out)) if out[k].startswith("set_option maxRecDepth")), None)
    if n > 2000 and trie is not None and not any(l.startswith("def trieP0 ") for l in out):
        out[trie:trie] = ["set_option maxHeartbeats 0 in"]
    out[start:start] = ["-- The compiler's recursion follows the size of the list."] + (
        ["set_option maxHeartbeats 0 in"] if n > 2000 else []) + [
        "set_option maxRecDepth %d in" % (4 * words)]
    if n > 4000:
        ws = next(k for k, l in enumerate(out) if l.startswith("def ws"))
        ws = max(k for k in range(ws) if out[k].startswith("/--"))
        out[ws:ws] = ["set_option maxRecDepth %d in" % (4 * n)]
    return out


def trie_parts(sigma, polys, dig, Ds, levels, limit, base, c, e):
    """The trie of a class in parts of at most `limit` polynomials (`--trie-parts`).

    The arguments are those of `trie_def` in split.py, the limit, and the base and the numbers
    `c`, `e` of the class. A node that holds more than `limit` polynomials stays in `trie`, and
    each of its children that holds at most `limit` is a part. Returns `(data, static, proof)`:
    the lines that define the parts `trieP0`, … and `trie`; the theorems `triePart k`, each the
    check of a part by one computation of the kernel (`Trie.partOK`); and the theorem
    `trieOK_listed` of the statement file, which puts them together (`trieOK_of_parts`). Lean
    trusts nothing of this: the term of `Trie.Parts` is checked like any proof."""
    n = len(polys)
    if n <= limit:
        raise SystemExit("--trie-parts %d: the class has only %d fields" % (limit, n))
    ty = "Trie " + ("(%s)" % sigma if " " in sigma else sigma)
    parts = []  # (the polynomials, the depth bound, the path, the bound of the node above)

    def walk(group, H, path, D):
        """The children of the node of the polynomials `group`, which have the digits `path`
        (the last one first) below the level `H`; `D` is the bound of the node. Returns the
        children as Lean text and the term of `Trie.Parts` for them."""
        assert H < levels, "two listed polynomials have the same digits"
        kids = [[i for i in group if dig[i][H] == d] for d in range(max(dig[i][H] for i in group) + 1)]
        items, proof = [], []
        for d, kid in enumerate(kids):
            if not kid:
                items.append(".empty")
                proof.append(".empty")
            elif len(kid) <= limit:
                items.append("trieP%d" % len(parts))
                proof.append(".part triePart%d" % len(parts))
                parts.append((kid, levels - H, [d] + path, D))
            else:
                below = max(Ds[i] for i in kid)
                its, prf = walk(kid, H + 1, [d] + path, below)
                items.append(".node %d [%s]" % (below, its))
                proof.append(".node (by decide) (%s)" % prf)
        term = ".nil"
        for step in reversed(proof):
            term = "%s %s" % (step, term if term == ".nil" else "(%s)" % term)
        return ", ".join(items), term

    top = max(Ds)
    items, proof = walk(list(range(n)), 0, [], top)
    data, static = [], []
    for k, (kid, f, path, D) in enumerate(parts):
        assert kid == list(range(kid[0], kid[0] + len(kid)))
        lines = trie_lines(polys, dig, Ds, levels, group=kid, H=len(path))
        words = sum(len(l.split()) for l in lines)
        which = "polynomial %d" % kid[0] if len(kid) == 1 else "polynomials %d to %d" % (kid[0], kid[-1])
        data += (["set_option maxRecDepth %d in" % (4 * words)] if 4 * words > 1024 else []) + [
            "/-- A part of `trie`: the listed %s. -/" % which,
            "def trieP%d : %s :=" % (k, ty)] + lines + [""]
        static += ["theorem triePart%d :" % k] + wrap_words(
            "    Trie.partOK (%s) %d %d listed %d %d [%s] %d %d trieP%d = true := by"
            % (base, c, e, D, f, ", ".join(map(str, path)), kid[0], len(kid), k),
            indent="      ") + ["  decide +kernel"]
    data += ["/-- A trie of `listed`, written out in the parts `trieP0`, …: each leaf gives the index, the",
             "different exponent and the coefficients of a listed polynomial; each node gives a bound for",
             "the different exponents below it. -/",
             "def trie : %s :=" % ty] + wrap_words("  .node %d [%s]" % (top, items), indent="    ")
    proof = ["/-- `trie` is a trie of `listed`: the checks of its %d parts, put together. -/" % len(parts),
             "theorem trieOK_listed : trieOK (%s) %d %d listed trie = true :=" % (base, c, e),
             "  trieOK_of_parts (n := %d) (by decide +kernel)" % n] + wrap_words(
        "    (%s)" % proof, indent="      ") + [""]
    return data, static, proof


def generated_by(cmd):
    """The lines that record the command. A long command gets a line of its own."""
    line = "Generated by `%s`." % cmd
    return [line] if len(line) <= 100 else ["Generated by", "`%s`." % cmd]


def how_checked(called, name, cuts):
    """The sentence of a statement file that says how the kernel checks the fields; `cuts`: the
    fields checked in pieces, if any."""
    if cuts:
        return ("The kernel checks each field by the traversal with %s (`Enumeration/Traversal.lean`), in "
                "one computation, or in several for a field checked in pieces "
                "(`Enumeration/TraversalCut.lean`), in `Enumeration.Cases.%s.Check` and the files of the "
                "parts. " % (called, name))
    return ("The kernel checks each field by one computation of the traversal with %s "
            "(`Enumeration/Traversal.lean`), in `Enumeration.Cases.%s.Check` and the files of the parts. "
            % (called, name))


def run_cuts(imports, data, base, c, e, fuel, rules, twists, budget, roots=None):
    """Run `printCuts` on a class: the fields whose trees compute more than `budget` children,
    each with its number of pieces and its cut as a Lean term. `data` is the Lean text that
    defines `listed` and `trie`; `imports` are the modules it needs. With `roots`, a root counts
    as the `roots`-th part of a child."""
    cost = "%d" % budget if not roots else "%d (kid := %d) (root := 1)" % (budget * roots, roots)
    out, err = run_lean(["Enumeration.TraversalPlan"] + RULES[rules]["code"] + list(imports), data,
                        "printCuts (%s) %d %d %d (%s) %s trie listed %s" % (
                            base, c, e, fuel, rules_value(rules, base, c, e), twists, cost))
    cuts, seen = {}, 0
    for line in out.splitlines():
        if line.startswith("CUT "):
            _, t, _, pieces, text = line.split(" ", 4)
            cuts[int(t)] = (int(pieces), text)
        elif line.startswith("FAIL "):
            raise SystemExit("no cut for the field number " + line.split()[1])
        seen += line.startswith(("CUT ", "WHOLE "))
    if not seen:
        raise SystemExit("the planner failed:\n" + out[-2000:] + err[-2000:])
    return cuts


def write_checks(folder, name, heading, source, cmd, data, static, base, c, e, fuel, twists, sigma,
                 n, rules, limit, imports=(), env="only `Enumeration.Traversal`",
                 checked="`classOK_listed` is the static check, `trieOK_listed` says that `trie` "
                         "is a trie of `listed`", cuts=None, trie_in_parts=False):
    """Write `Check.lean` and the files `Part k.lean` of the class `name` to `folder`.

    `source` are the lines saying where the data come from; `data` the lines defining `listed`,
    `ws` and `trie`; `static` the lines of the static checks (`classOK_listed`,
    `trieOK_listed`, …), which the caller knows; `twists` the Lean term for the list of twists
    (`[id]` for residue degree 1). `imports` are the modules that `Check.lean` imports besides
    `Enumeration.Traversal` and the code of the rules, `env` says in words what it imports and
    `checked` what the static checks say (the defaults are those of residue degree 1). `cuts` are
    the fields checked in pieces (`run_cuts`); `Check.lean` then imports
    `Enumeration.TraversalCut` and defines `cutOK` and `cutFits`. With `trie_in_parts` the trie
    is written in parts (`trie_parts`), and `Check.lean` imports `Enumeration.TrieParts`. Part
    files left by an earlier run are removed. Returns the names of the modules of the parts.
    """
    value, called, code = rules_value(rules, base, c, e), RULES[rules]["called"], RULES[rules]["code"]
    if trie_in_parts:
        code = code + ["Enumeration.TrieParts"]
        checked = checked.replace(
            "`trieOK_listed` says that `trie` is a trie of `listed`",
            "`triePart k` is the check of the part `trieP k` of the trie (`Trie.partOK`)")
    os.makedirs(folder, exist_ok=True)
    for old in os.listdir(folder):
        if old.startswith("Part") and old.endswith(".lean") and old[4:-5].isdigit():
            os.remove(os.path.join(folder, old))
    parts = groups(n, limit, cuts)
    if cuts:
        env = env.replace("`Enumeration.Traversal`", "`Enumeration.TraversalCut`")
    if code:  # "only `A`" becomes "only `A` and `B`"; "only `A` and the …", "only `A`, `B` and the …"
        mods = "".join(", `%s`" % x for x in code)
        env = re.sub(r"(`Enumeration\.Traversal(Cut)?`)( and )?",
                     lambda m: m.group(1) + (mods + m.group(3) if m.group(3)
                                             else mods[:-len(", `%s`" % code[-1])] + " and `%s`" % code[-1]),
                     env, count=1)
    out = ["import Enumeration.TraversalCut" if cuts else "import Enumeration.Traversal"]
    out += ["import " + m for m in code + list(imports)]
    out += ["", "/-!", "# %s: data and computation" % heading, ""]
    out += source + [""] + wrap_words(
        "This file imports %s, so that the Lean kernel evaluates in a small environment: %s, and "
        "`fieldOK t` is the check of the field `t`: the tree of its polynomial, searched by "
        "`rootLeavesR` with %s (`%s`), has the leaves that the field claims. The computations "
        "`fieldOK t = true`, one of the kernel for each field, are in the files `Part1`, … next to "
        "this one. %sWhat they mean is stated in `Enumeration.Cases.%s`."
        % (env, checked, called, RULES[rules]["name"],
           "A field whose trees are too much for one computation is checked in pieces: `cutOK t C i` "
           "is the piece `i` of the cut `C` of its trees, and `cutFits` the bookkeeping of the cut. "
           if cuts else "", name), indent="")
    while data and not data[0]:
        data = data[1:]
    out += ["-/", "", "namespace Enumeration.%s" % name, ""] + data + [""]
    # the option for the long list goes before the static check that needs it
    at = next(k for k, l in enumerate(static) if l.startswith("theorem classOK_listed"))
    out += static[:at] + long_list_option(n) + static[at:] + [
        ""] + (["set_option maxHeartbeats 0 in"] if n > 2000 else []) + [
        "/-- The leaves of the tree of a polynomial, by the traversal with %s. -/" % called,
        "def leaves : Nat → List %s → Option (List Nat) :=" % ("(%s)" % sigma if " " in sigma else sigma),
        "  rootLeavesR (%s) %d %d %d trie (%s)" % (base, c, e, fuel, value),
        "",
        "/-- The check of the field `t`, with its claimed number of automorphisms. -/",
        ] + field_def(twists)
    if cuts:
        out += ["",
                "/-- The piece number `i` of the cut `C` of the trees of the field `t`. -/",
                "def cutOK (t : Nat) (C : Cut) (i : Nat) : Bool :="] + wrap_words(
            "  pieceR (%s) %d %d (pascalRows %d [1]) trie (%s) t C %d 1 (rootsR (%s) %d (%s) %s "
            "(listed.getD t [])) i" % (base, c, e, e, value, fuel, base, e, value, twists),
            indent="    ") + [
                "",
                "/-- The bookkeeping of the cut `C` of the trees of the field `t`: its leaves are the "
                "claimed",
                "automorphisms `ws[t]`, and it has `n` pieces. -/",
                "def cutFits (t : Nat) (C : Cut) (n : Nat) : Bool := C.fits (ws.getD t 0) n"]
    out += ["", "end Enumeration.%s" % name]
    open(os.path.join(folder, "Check.lean"), "w").write("\n".join(out) + "\n")
    modules = []
    for k, fields in enumerate(parts, 1):
        which = "field %d" % fields[0] if len(fields) == 1 else "fields %d to %d" % (fields[0], fields[-1])
        out = ["import Enumeration.Cases.%s.Check" % name, "", "/-!",
               "# `%s`: the %s" % (name, which), "",
               "Part %d of %d. `field t` is the check of the field number `t` of" % (k, len(parts)),
               "`Enumeration.%s.listed` (`fieldOK`), one computation of the kernel." % name]
        if cuts and any(t in cuts for t in fields):
            out += ["For a field checked in pieces, `cut t` says where its trees are cut, `cut t_fits` is "
                    "the",
                    "bookkeeping of the cut (`cutFits`), and `cut t_i` are its pieces (`cutOK`), each one",
                    "computation of the kernel. Nothing of the cuts is trusted."]
        out += [""] + generated_by(cmd) + ["-/", "", "namespace Enumeration.%s" % name, ""]
        for t in fields:
            if cuts and t in cuts:
                pieces, text = cuts[t]
                lines = wrap_words("def cut%d : Cut := %s" % (t, text))
                out += long_term_option(lines) + lines
                out += ["theorem cut%d_fits : cutFits %d cut%d %d = true := by decide +kernel"
                        % (t, t, t, pieces)]
                out += ["theorem cut%d_%d : cutOK %d cut%d %d = true := by decide +kernel" % (t, i, t, t, i)
                        for i in range(pieces)]
            else:
                out.append("theorem field%d : fieldOK %d = true := by decide +kernel" % (t, t))
        out += ["", "end Enumeration.%s" % name]
        open(os.path.join(folder, "Part%d.lean" % k), "w").write("\n".join(out) + "\n")
        modules.append("Enumeration.Cases.%s.Part%d" % (name, k))
    return modules


def field_def(twists, width=100):
    """The definition of `fieldOK`, on one line if it fits."""
    line = "def fieldOK (t : Nat) : Bool := checkTargetsBy leaves %s listed t [ws.getD t 0]" % twists
    if len(line) <= width:
        return [line]
    return ["def fieldOK (t : Nat) : Bool :="] + wrap_words(
        "  checkTargetsBy leaves %s listed t [ws.getD t 0]" % twists, width, indent="    ")


def check_lines(n, twists, cuts=None):
    """The theorem `check` of the statement file: the fields put together. Before it, the
    theorems `field t` of the fields checked in pieces, from their pieces."""
    out = []
    for t in sorted(cuts or {}):
        out += ["theorem field%d : fieldOK %d = true :=" % (t, t),
                "  checkTargetsBy_of_cut cut%d_fits" % t]
        out += wrap_words("    " + tree(["cut%d_%d" % (t, i) for i in range(cuts[t][0])]),
                          indent="      ")
    if out:
        out = ["/-! ### The fields checked in pieces -/", ""] + out + [""]
    line = "theorem check : checkTargetsBy leaves %s listed 0 ws = true :=" % twists
    if len(line) > 100:
        line = "theorem check :\n    checkTargetsBy leaves %s listed 0 ws = true :=" % twists
    return out + ["/-- The computations of the kernel, one for each field, put together. -/",
            line,
            "  checkTargetsBy_of_allIn (n := %d) (by decide +kernel)" % n] + \
        wrap_words("    " + tree(["field%d" % t for t in range(n)]), indent="      ")
