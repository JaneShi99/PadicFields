#!/usr/bin/env python3
"""Generate the Lean file that links one class with residue degree f > 1 to the LMFDB's defining
polynomials over Q_p.

    python3 Enumeration/tools/gen_link.py P E F [--date D]

writes, for the extensions of Q_P with ramification index E and residue degree F listed by the
LMFDB (table `lf_fields`, n = E * F),

    Enumeration/Cases/Q{P}E{E}F{F}/Link.lean

with the defining polynomials (column `coeffs`), in the order of `listed` of
`Enumeration/Cases/Q{P}E{E}F{F}/Check.lean` (which `gen_rel.py P E F` must have written), one
approximate root of each of them in the field of the same row, and `by decide +kernel` for the
test `linksOK`. Nothing here is trusted by Lean: a wrong polynomial or a wrong approximate root
makes the build fail.

An approximate root is an element of the ring of integers B of the field given by the row's
unramified and Eisenstein polynomials, modulo p^c. It is written as the list of its coefficients
of pi^(E-1), ..., pi, 1 (pi a root of the Eisenstein polynomial), each a polynomial in t of degree
below F given by its coefficients of t^(F-1), ..., t, 1. The root is found here digit by digit;
this search tries all p^F residues at each step, so it is meant for small classes.
"""
import argparse
import datetime
import os
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from gen_case import run_sql  # noqa: E402
from gen_rel import GR, fetch_class, prepare_class, lean  # noqa: E402

HERE = os.path.dirname(os.path.abspath(__file__))


class Ext:
    """A[x] / (phi) for A = (Z / p^c)[t] / (nu); elements are lists of the coefficients of
    1, x, ..., x^(e-1)."""

    def __init__(self, A, phi):
        self.A, self.phi, self.e = A, phi, len(phi)
        self.zero = [A.zero] * self.e
        self.one = [A.one] + [A.zero] * (self.e - 1)
        self.x = [A.zero, A.one] + [A.zero] * (self.e - 2)

    def add(self, a, b):
        return [self.A.add(u, v) for u, v in zip(a, b)]

    def scal(self, s, a):
        return [self.A.mul(s, u) for u in a]

    def mul(self, a, b):
        A, e = self.A, self.e
        r = [A.zero] * (2 * e - 1)
        for i, u in enumerate(a):
            for j, v in enumerate(b):
                r[i + j] = A.add(r[i + j], A.mul(u, v))
        for k in range(2 * e - 2, e - 1, -1):
            ck = r[k]
            for i in range(e):
                r[k - e + i] = A.sub(r[k - e + i], A.mul(ck, self.phi[i]))
        return r[:e]

    def eval(self, poly, a):
        """The value at a of a polynomial with integer coefficients (low to high)."""
        r = self.zero
        for cf in reversed(poly):
            r = self.add(self.mul(r, a), self.scal(self.A.smul(cf, self.A.one), self.one))
        return r

    def val(self, a):
        """The checker's `valExt`: min (e c) (min over i of e v_p(a_i) + i)."""
        A = self.A

        def vp(u):
            best = A.c
            for y in u:
                k = 0
                while k < A.c and y % A.p == 0:
                    y //= A.p
                    k += 1
                best = min(best, k)
            return best
        return min([self.e * A.c] + [self.e * vp(u) + i for i, u in enumerate(a)])


def deriv(poly):
    return [i * a for i, a in enumerate(poly)][1:]


def link_ok(B, nu, g, th):
    """The checker's `linkOK`, for the element th of B."""
    k, m = B.val(B.eval(deriv(g), th)), B.val(B.eval(g, th))
    return (2 * k + 1 <= m and k + 2 <= m and B.val(B.eval(nu, th)) == 1
            and B.val(B.eval(deriv(nu), th)) == 0)


def approx_root(B, nu, g):
    """An element of B that passes `link_ok`, found digit by digit: the candidates at depth m
    are the sums of m digits whose value under g has valuation at least m."""
    A = B.A
    reps, cur = [A.zero], [()]
    for _ in range(A.f):
        cur = [(d,) + s for s in cur for d in range(A.p)]
    reps = sorted(set(cur))
    pw, cands = B.one, [B.zero]
    for m in range(B.e * A.c):
        nxt = []
        for th in cands:
            for d in reps:
                th2 = B.add(th, B.scal(d, pw))
                if B.val(B.eval(g, th2)) >= m + 1:
                    if link_ok(B, nu, g, th2):
                        return th2
                    nxt.append(th2)
        assert nxt, "the polynomial has no root in the field of its row"
        cands, pw = nxt, B.mul(pw, B.x)
    raise AssertionError("the precision is too small for this row")


def main():
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawTextHelpFormatter)
    ap.add_argument("p", type=int)
    ap.add_argument("e", type=int)
    ap.add_argument("f", type=int)
    ap.add_argument("--date", help="retrieval date to record (default: today)")
    args = ap.parse_args()
    p, e, f = args.p, args.e, args.f
    assert e >= 2 and f >= 2
    date = args.date or datetime.date.today().isoformat()
    name = "Q%dE%dF%d" % (p, e, f)
    rows, nu, polys, c, _, _, _ = prepare_class(p, e, f, fetch_class(p, e, f))
    crows = run_sql("SELECT new_label, coeffs FROM lf_fields WHERE p=%d AND n=%d AND e=%d AND f=%d"
                    % (p, e * f, e, f))
    coeffs = {r["new_label"]: r["coeffs"] for r in crows}
    A = GR(p, c, nu)
    gs, ths = [], []
    for r, q in zip(rows, polys):
        g = coeffs[r["new_label"]]
        assert len(g) == e * f + 1 and g[-1] == 1, r["new_label"]
        assert all(a >= 0 for a in g), "negative coefficient in the defining polynomial of " + r["new_label"]
        B = Ext(A, [tuple(reversed(code)) for code in q])
        th = approx_root(B, nu, g)
        gs.append(g)
        ths.append([list(reversed(u)) for u in reversed(th)])
    cmd = "Enumeration/tools/gen_link.py %d %d %d" % (p, e, f)
    base = "grBase %d %d Unram.Q%d.nu%d" % (p, c, p, f)
    out = ["import Enumeration.LinkChecker",
           "import Enumeration.Cases.%s.Check" % name,
           "", "/-!",
           "# The defining polynomials over `ℚ_%d` of the fields with `e = %d`, `f = %d`: data and" % (p, e, f),
           "computation",
           "",
           "The LMFDB (table `lf_fields`; retrieved %s) gives each of these %d fields twice: by an" % (date, len(rows)),
           "unramified and an Eisenstein polynomial (columns `unram` and `eisen`, in",
           "`Enumeration.%s.listed`) and by one polynomial of degree %d over `ℤ` (column `coeffs`," % (name, e * f),
           "in `coeffs` below, in the same order). `approx` gives, for each field, an element of its",
           "ring of integers modulo %d ^ %d that is close to a root of the second polynomial: the list" % (p, c),
           "of its coefficients of `π ^ %d, …, 1`, `π` a root of the Eisenstein polynomial, each a" % (e - 1),
           "code of the base. `linksOK_listed` is the kernel's computation of the test",
           "`Enumeration.linksOK`. Generated by `%s`." % cmd,
           "-/", "", "namespace Enumeration.%s" % name, "",
           "/-- The defining polynomials: the coefficients of `1, x, …, x ^ %d`. -/" % (e * f),
           "def coeffs : List (List Nat) := ["]
    for i, (r, g) in enumerate(zip(rows, gs)):
        out.append("  %s%s  -- %d: %s" % (lean(g), "," if i < len(rows) - 1 else "", i, r["new_label"]))
    out += ["]", "",
            "/-- An approximate root of each defining polynomial, in the field of the same row. -/",
            "def approx : List (List (List Nat)) := ["]
    for i, (r, th) in enumerate(zip(rows, ths)):
        out.append("  %s%s  -- %d" % (lean(th), "," if i < len(rows) - 1 else "", i))
    out += ["]", "",
            "theorem linksOK_listed :",
            "    linksOK (%s) %d %d Unram.Q%d.nu%d coeffs listed approx = true := by" % (base, c, e, p, f),
            "  decide +kernel", "",
            "end Enumeration.%s" % name]
    path = os.path.join(HERE, "..", "Cases", name, "Link.lean")
    open(path, "w").write("\n".join(out) + "\n")
    print("%s: %d fields, precision %d^%d" % (os.path.normpath(path), len(rows), p, c))


if __name__ == "__main__":
    main()
