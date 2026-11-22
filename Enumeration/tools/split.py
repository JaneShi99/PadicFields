"""The trees of a class in pieces: shared by `gen_case.py` and `gen_rel.py` (option `--budget`).

The plans (where the trees are cut, and the nodes at the cuts) are found by running the
checker's own functions as compiled code (`Enumeration/SplitPlan.lean`). Lean trusts none of it:
the kernel recomputes every piece (`Enumeration/SplitChecker.lean`), and
`Enumeration.checkTargets_of_plan` turns the pieces into the checker's verdict on the field.

With pieces the trie of the class is written out as data (`trie_lines`), because a trie
computed from the list would be computed again in every piece. The checker's `trieOK` checks it
once.
"""
import os
import subprocess
import tempfile

REPO = os.path.normpath(os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", ".."))


def wrap_words(text, width=100, indent="  "):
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


def trie_lines(polys, dig, Ds, levels, width=100):
    """A trie of the listed polynomials as a Lean term, in lines of at most `width` characters.

    `polys[i]` is the polynomial number `i` as Lean text, `dig[i]` lists its digits in level
    order and `Ds[i]` is its different exponent. A node lists its children up to the last one
    that is not empty. Lean trusts none of it: `trieOK` checks the trie against the list."""
    tokens = []

    def walk(group, H, tail):
        if not group:
            tokens.append(".empty" + tail)
        elif len(group) == 1:
            i = group[0]
            tokens.append(".leaf %d %d %s%s" % (i, Ds[i], polys[i], tail))
        else:
            assert H < levels, "two listed polynomials have the same digits"
            kids = [[i for i in group if dig[i][H] == d] for d in range(max(dig[i][H] for i in group) + 1)]
            tokens.append(".node %d [" % max(Ds[i] for i in group))
            for k, kid in enumerate(kids):
                walk(kid, H + 1, "," if k < len(kids) - 1 else "]" + tail)

    walk(list(range(len(polys))), 0, "")
    lines, cur = [], " "
    for tok in tokens:
        if len(cur) + 1 + len(tok) > width and cur.strip():
            lines.append(cur)
            cur = " "
        cur += " " + tok
        if len(cur) > width:
            lines += wrap_words(cur, width, "    ")
            cur = " "
    return lines + ([cur] if cur.strip() else [])


def trie_def(sigma, polys, dig, Ds, levels):
    """The definition of `trie` as data. The recursion of Lean's compiler follows the size of
    the term, hence the option."""
    lines = trie_lines(polys, dig, Ds, levels)
    words = sum(len(l.split()) for l in lines)
    return ["set_option maxRecDepth %d in" % max(1024, 4 * words),
            "/-- A trie of `listed`, written out: each leaf gives the index, the different exponent and the",
            "coefficients of a listed polynomial; each node gives a bound for the different exponents",
            "below it. -/",
            "def trie : Trie %s :=" % ("(%s)" % sigma if " " in sigma else sigma)] + lines


def run_lean(imports, data, command, timeout=None):
    """Run one `#eval` on a class as compiled code, and return what it prints. `data` is the
    Lean text that defines `listed` and `trie` (and what they need); `imports` are the modules
    it needs."""
    subprocess.run(["lake", "build", "Enumeration.SplitPlan"] + imports, cwd=REPO, check=True,
                   stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL)
    src = ["import Enumeration.SplitPlan"] + ["import " + m for m in imports]
    src += ["namespace Enumeration.Planning"] + data + ["#eval " + command, "end Enumeration.Planning"]
    with tempfile.TemporaryDirectory() as d:
        path = os.path.join(d, "Planning.lean")
        open(path, "w").write("\n".join(src) + "\n")
        res = subprocess.run(["lake", "env", "lean", path], cwd=REPO, capture_output=True, text=True,
                             timeout=timeout)
    return res.stdout, res.stderr


def run_planner(imports, data, base, c, e, twists, budget, targets):
    """Run `printPlans` on the fields `targets` of a class. Returns, for each of them, the
    number of pieces and the plan as a Lean term."""
    out, err = run_lean(imports, data, "printPlans (%s) %d %d %s trie listed %d [%s]" % (
        base, c, e, twists, budget, ", ".join(map(str, targets))))
    plans = {}
    for line in out.splitlines():
        if line.startswith("PLAN "):
            _, t, pieces, _, text = line.split(" ", 4)
            plans[int(t)] = (int(pieces), text)
        elif line.startswith("FAIL "):
            raise SystemExit("no plan for the field number " + line.split()[1])
    if sorted(plans) != sorted(targets):
        raise SystemExit("the planner failed:\n" + out[-2000:] + err[-2000:])
    return plans


def run_sizes(imports, data, base, c, e, fuel, twists, timeout=None):
    """Run `printSizes` on a class. Returns, for each field, the number of nodes of its trees
    and the number of leaves at which it survives (`None` if the tree fails)."""
    out, err = run_lean(imports, data, "printSizes (%s) %d %d %d %s trie listed" % (
        base, c, e, fuel, twists), timeout)
    sizes = {}
    for line in out.splitlines():
        if line.startswith("SIZE "):
            _, t, nodes, leaves = line.split()
            sizes[int(t)] = (int(nodes), None if leaves == "FAIL" else int(leaves))
    if not sizes:
        raise SystemExit("the count failed:\n" + out[-2000:] + err[-2000:])
    return sizes


def check_lines(base, c, e, fuel, twists, sigma, plans, ws):
    """The part of `Check.lean` that replaces the theorems `check k`."""
    if " " in sigma:
        sigma = "(%s)" % sigma
    out = ["/-- The piece number `i` of the plan `plan` for the trees of the field number `t`. -/",
           "def cutOK (t : Nat) (plan : List (Level %s)) (i : Nat) : Bool :=" % sigma,
           "  pieceOK (%s) %d %d (pascalRows %d [1]) trie t" % (base, c, e, e)]
    out += wrap_words("    (treeRoots (%s) %d %s (listed.getD t [])) plan i" % (base, e, twists),
                      indent="      ")
    out += ["",
            "/-- The bookkeeping of the plan `plan` for the field number `t`, with `w` automorphisms and",
            "`n` pieces. -/",
            "def planFits (t : Nat) (plan : List (Level %s)) (w n : Nat) : Bool :=" % sigma]
    out += wrap_words("  planOK (%s).reps.length (treeRoots (%s) %d %s (listed.getD t [])) plan %d w n"
                      % (base, base, e, twists, fuel), indent="    ")
    out.append("")
    for t in sorted(plans):
        pieces, text = plans[t]
        out += wrap_words("def plan%d : List (Level %s) := %s" % (t, sigma, text))
        out += ["theorem plan%d_fits : planFits %d plan%d %d %d = true := by decide +kernel"
                % (t, t, t, ws[t], pieces)]
        for i in range(pieces):
            out += ["theorem cut%d_%d : cutOK %d plan%d %d = true := by decide +kernel" % (t, i, t, t, i)]
        out.append("")
    return out


def statement_lines(base, c, e, fuel, twists, plans, ws):
    """The theorems `check t` of the statement file, one for each field, from its pieces."""
    out = []
    for t in range(len(ws)):
        pieces = plans[t][0]
        head = "theorem check%d :" % t
        stmt = "checkTargets (%s) %d %d %d %s trie listed %d [%d] = true :=" % (
            base, c, e, fuel, twists, t, ws[t])
        if len(head) + 1 + len(stmt) <= 100:
            out.append(head + " " + stmt)
        else:
            out += [head] + wrap_words("    " + stmt, indent="      ")
        chain = "(AllBelow.zero (P := fun i => cutOK %d plan%d i = true)" % (t, t)
        chain += "".join(" |>.succ cut%d_%d" % (t, i) for i in range(pieces)) + ")"
        out += ["  checkTargets_of_plan plan%d_fits" % t]
        out += wrap_words("    " + chain, indent="      ")
    out.append("")
    return out
