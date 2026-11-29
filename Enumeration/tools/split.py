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


def trie_lines(polys, dig, Ds, levels, width=100, group=None, H=0):
    """A trie of the listed polynomials as a Lean term, in lines of at most `width` characters.

    `polys[i]` is the polynomial number `i` as Lean text, `dig[i]` lists its digits in level
    order and `Ds[i]` is its different exponent. A node lists its children up to the last one
    that is not empty. Lean trusts none of it: `trieOK` checks the trie against the list.
    With `group` and `H`: the part of the trie that holds the polynomials `group`, which have
    the same digits below the level `H`."""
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

    walk(list(range(len(polys))) if group is None else group, H, "")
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


def long_list_option(n):
    """The lines to put before the static check `classOK_listed` of a class of `n` fields. The
    kernel's recursion there follows the length of the list: the default limit was enough for
    753 fields ((9, 3) class (9, 1)) and not for 1,544 ((8, 2) class (8, 1)). Classes of at
    most 1,000 fields get no option, so their files stay as they were checked."""
    if n <= 1000:
        return []
    return ["-- The kernel's recursion follows the length of the list.",
            "set_option maxRecDepth %d in" % (4 * n)]


def long_term_option(lines, limit=1600):
    """The lines to put before a definition written as the lines `lines`. The recursion of
    Lean's compiler follows the size of the term: the default limit was enough for a plan of
    1,516 words ((11, 11) class (11, 1)) and not for one of 4,922 ((13, 13) class (13, 1)).
    Definitions of at most `limit` words get no option, so the files already checked stay as
    they were."""
    words = sum(len(l.split()) for l in lines)
    return ["set_option maxRecDepth %d in" % (4 * words)] if words > limit else []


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


def defs_lines(base, c, e, fuel, twists, sigma):
    """The definitions of `Check.lean` for a class in pieces: one piece of a plan, and the
    bookkeeping of a plan."""
    if " " in sigma:
        sigma = "(%s)" % sigma
    out = ["/-- The piece number `i` of the plan `plan` for the trees of the field number `t`. -/",
           "def cutOK (t : Nat) (plan : List (Level %s)) (i : Nat) : Bool :=" % sigma,
           "  pieceOK (%s) %d %d (pascalRows %d [1]) trie t" % (base, c, e, e)]
    out += wrap_words("    (treeRoots (%s) %d %s (listed.getD t [])) plan i" % (base, e, twists),
                      indent="      ")
    out += ["",
            "/-- The bookkeeping of the plan `plan` for the field number `t`, with its claimed number of",
            "automorphisms `ws[t]` and `n` pieces. -/",
            "def planFits (t : Nat) (plan : List (Level %s)) (n : Nat) : Bool :=" % sigma]
    out += wrap_words("  planOK (%s).reps.length (treeRoots (%s) %d %s (listed.getD t [])) plan %d"
                      " (ws.getD t 0) n" % (base, base, e, twists, fuel), indent="    ")
    return out


def plan_lines(plans, fields, sigma):
    """The plans of the fields `fields` and the kernel's computations on them."""
    if " " in sigma:
        sigma = "(%s)" % sigma
    out = []
    for t in fields:
        pieces, text = plans[t]
        lines = wrap_words("def plan%d : List (Level %s) := %s" % (t, sigma, text))
        out += long_term_option(lines) + lines
        out += ["theorem plan%d_fits : planFits %d plan%d %d = true := by decide +kernel"
                % (t, t, t, pieces)]
        for i in range(pieces):
            out += ["theorem cut%d_%d : cutOK %d plan%d %d = true := by decide +kernel" % (t, i, t, t, i)]
        out.append("")
    return out[:-1]


def check_lines(base, c, e, fuel, twists, sigma, plans):
    """The definitions and the plans together, for a scratch file."""
    return defs_lines(base, c, e, fuel, twists, sigma) + [""] + plan_lines(plans, sorted(plans), sigma)


def part_ranges(plans, limit):
    """The fields in consecutive groups of at most `limit` pieces (a group has at least one
    field)."""
    groups, cur, size = [], [], 0
    for t in sorted(plans):
        if cur and size + plans[t][0] > limit:
            groups.append(cur)
            cur, size = [], 0
        cur.append(t)
        size += plans[t][0]
    return groups + ([cur] if cur else [])


def write_parts(folder, name, cmd, plans, sigma, limit):
    """Write the plans and the computations of a class to the files `Part1.lean`, ... of
    `folder`, each with at most `limit` pieces, so that Lake checks them separately. Part files
    left by an earlier run are removed. Returns the names of the modules."""
    for old in os.listdir(folder):
        if old.startswith("Part") and old.endswith(".lean") and old[4:-5].isdigit():
            os.remove(os.path.join(folder, old))
    groups = part_ranges(plans, limit)
    modules = []
    for k, fields in enumerate(groups, 1):
        which = "field %d" % fields[0] if len(fields) == 1 else "fields %d to %d" % (fields[0], fields[-1])
        out = ["import Enumeration.Cases.%s.Check" % name, "", "/-!",
               "# `%s`: the trees of the %s, in pieces" % (name, which),
               "",
               "Part %d of %d. For each field number `t` of `Enumeration.%s.listed` in this range," % (
                   k, len(groups), name),
               "`plan t` says where its trees are cut and lists the nodes at the cuts, `plan t_fits` is the",
               "bookkeeping of the plan (`planFits`), and `cut t_i` are its pieces (`cutOK`), each one",
               "computation of the kernel. Nothing of the plans is trusted.",
               "",
               "Generated by `%s`." % cmd,
               "-/", "", "namespace Enumeration.%s" % name, ""]
        out += plan_lines(plans, fields, sigma)
        out += ["", "end Enumeration.%s" % name]
        open(os.path.join(folder, "Part%d.lean" % k), "w").write("\n".join(out) + "\n")
        modules.append("Enumeration.Cases.%s.Part%d" % (name, k))
    return modules


def tree(names):
    """The theorems `names`, about 0, 1, ..., as one proof of `AllIn P 0 n`: a balanced tree of
    `AllIn.join`, each with its middle point, so that a long list is not a deep term."""
    def build(a, b):
        if b - a == 1:
            return "(.one %s)" % names[a]
        mid = (a + b) // 2
        return "(.join %d %s %s)" % (mid, build(a, mid), build(mid, b))
    return ".nil" if not names else build(0, len(names))


def class_lines(n):
    """The proof of the theorem `check` of a class with `n` fields from the theorems `check t`
    of the fields."""
    return ["  checkTargets_of_allIn (n := %d) (by decide +kernel)" % n] + \
        wrap_words("    " + tree(["check%d" % t for t in range(n)]), indent="      ")


def statement_lines(base, c, e, fuel, twists, plans):
    """The theorems `check t` of the statement file, one for each field, from its pieces."""
    out = []
    for t in sorted(plans):
        pieces = plans[t][0]
        head = "theorem check%d :" % t
        stmt = "checkTargets (%s) %d %d %d %s trie listed %d [ws.getD %d 0] = true :=" % (
            base, c, e, fuel, twists, t, t)
        if len(head) + 1 + len(stmt) <= 100:
            out.append(head + " " + stmt)
        else:
            out += [head] + wrap_words("    " + stmt, indent="      ")
        out += ["  checkTargets_of_plan plan%d_fits" % t]
        out += wrap_words("    " + tree(["cut%d_%d" % (t, i) for i in range(pieces)]), indent="      ")
    out.append("")
    return out
