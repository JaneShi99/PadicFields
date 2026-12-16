# Two examples for the author

These are study notes for the [paper plan](README.md). Try the questions before looking
at the answers. The calculations below need no software.

## Three quadratics over the 3-adic numbers

**Question 1. Could two different polynomials describe the same extension?**

Yes. If α satisfies X² + 2X + 2 = 0, then −α satisfies X² − 2X + 2 = 0.
Adjoining either one gives the same field since each is the negative of the other.
What matters is whether the fields are isomorphic by a map fixing the base field.
Consider three candidates for degree 2 over ℚ₃. Write this pair as `(n, p) = (2, 3)`.

For this calculation, think of the 3-adic numbers as allowing arithmetic to successively
higher powers of 3. A **valuation** counts factors of a chosen prime element. For instance,
12 has 3-adic valuation 1 and 9 has valuation 2. A nonzero number is integral when its
valuation is at least zero. A field **automorphism** here is an invertible map preserving
addition and multiplication that fixes every element of the base field.

| Polynomial | Ramification index e | Residue degree f | Automorphisms w | Discriminant exponent d | Weight 1/(w · 3ᵈ) |
|---|---:|---:|---:|---:|---:|
| X² + 3 | 2 | 1 | 2 | 1 | 1/6 |
| X² + 6 | 2 | 1 | 2 | 1 | 1/6 |
| X² + 2X + 2 | 1 | 2 | 2 | 0 | 1/2 |

In an extension a local prime element, called a **uniformizer**, can replace 3 as the
unit of measurement. Multiples of this element in the ring of integers form the maximal
ideal. Reducing modulo this ideal gives the **residue field**. Its degree over the field
with three elements is `f`. The **ramification index** `e` is the valuation of 3 when
the uniformizer has valuation 1. Here `ef = 2`.
The last polynomial has no root modulo 3. It gives the unramified quadratic with nine
residue elements. The other two each have three. That separates the last candidate from
both of the others.

To separate the first two, work in the first field. Let π² = −3. Here π is a
uniformizer and 3 has valuation 2. If the second field were isomorphic to
the first, the image of its generator would satisfy X² + 6 = 0 there.

1. Such a root would be integral because the polynomial is monic with integral coefficients.
   Modulo π the equation becomes X² = 0. Only the residue 0 works.
2. Write X = πY. Then X² + 6 = π²(Y² − 2).
3. The squares modulo 3 are 0 and 1. No Y can work.

This is the entire hand-built Panayi certificate. The finite branches exhaust the
possibilities. See [the certificate](../Cases/Q3Deg2/Certificate.lean).

**Question 2. What rules out a fourth field?**

The **mass** is a sum of weights, one positive term for each isomorphism class.
The starting point is Serre’s formula for totally ramified extensions. Hyeon Seung-Hyeon
formalized it in Lean in the external [MassFormula library](https://github.com/0stellensatz/MassFormula/tree/e9c4983120f9c3477c28acd0dd03d38fdad57fec).
This project’s [GeneralMassFormula](../GeneralMassFormula/README.md) applies that result
over unramified bases to handle all residue degrees.

Each quadratic has two automorphisms, the identity and the map interchanging the roots.
The polynomial discriminants are −12, −24 and −4. Their valuations give the field
discriminant exponents in this example. The mass formula gives 1/3 for the ramified class
and 1/2 for the unramified class. Our three distinct candidates contribute
**1/6 + 1/6 + 1/2 = 5/6**, the entire mass. Any missing class would add a positive amount.

**Check yourself.** Cross out X² + 6 and repeat X² + 3. The sum is still 5/6.
The list now misses a field. This is why a proof of distinctness must accompany the sum.
The [quadratic theorem](../Cases/Q3Deg2/Completeness.lean) gives an actual classification
up to isomorphism for this example.

## From exact weights to bounds

The word **class** has two uses. A class `(e, f)` groups all fields with the same two
invariants. Within it, an **isomorphism class** groups the different copies of one field.
The two ramified quadratics above belong to one `(e, f)` class and two isomorphism classes.

Fix the ramification index and residue degree `(e, f)`. Write `q = p^f` for the residue
field size of the unramified base. A representative L has `w(L)` automorphisms over ℚₚ and
discriminant exponent `d(L)` over ℚₚ. Its weight is $1/(w(L)p^{d(L)})$.

**Where does the factor 1/f come from?** Serre's formula over the unramified base gives
the transported sum $e/q^{e-1}$ over embedded fields, with weight $p^{-d(L)}$.
Each isomorphism class appears $ef/w(L)$ times. There are $ef$ embeddings, and $w(L)$
of them give the same image. Dividing by $ef$ gives the mass over isomorphism classes

$$
M_{e,f} = \frac{1}{f q^{e-1}}.
$$

**Why are upper bounds enough?** The checker verifies an upper bound $W_i$ on the
automorphism count and a bound $d(L_i) \le f D_i$. A larger denominator means a smaller
weight. Choose one field for each candidate and establish that they belong to the class
and are pairwise non-isomorphic. The crucial calculation is then

$$
M_{e,f}
= \sum_i \frac{1}{W_i q^{D_i}}
\le \sum_i \frac{1}{w(L_i)p^{d(L_i)}}
\le M_{e,f}.
$$

The first equality is a finite arithmetic check. The first inequality uses the two
bounds. The last inequality uses pairwise non-isomorphism. Each candidate contributes
a different term of the full sum, so their true weights cannot exceed the total.
If the lower bounds already reach that total, every inequality is an equality. There
is no room for a missing field or even a single strictly underestimated weight.
See [the lower-bound criterion](../Enumeration/Complete.lean).

## One target in a class of ten

**Question 3. How can a search in one field say anything about the other nine?**

Look at [the quartic row](../Enumeration/Pairs/Q2.lean), `(n, p) = (4, 2)`. Its 59 entries
fall into three classes. There is one in `(1, 4)`, ten in `(2, 2)` and 48 in `(4, 1)`.
Use the middle class. The [first entry, index 0](../Enumeration/Cases/Q2E2F2/Check.lean)
specifies two steps.

- Adjoin ζ with ζ² + ζ + 1 = 0. The unramified base has residue field of size 4.
- Adjoin π with π² + 2 = 0. This gives our target field of degree 4 over ℚ₂.

An isomorphism into this target would send a candidate's generator to a root in the
target, allowing for the way the isomorphism moves ζ. Every such root is a uniformizer.

**The tree** divides possible roots into regions. At depth 1, start around each
multiple δπ with δ representing a nonzero residue. At depth `m`, a center α stands for
all elements congruent to α modulo $\alpha^{m+1}$. The children refine that region by one digit,
using centers $\alpha+\gamma\alpha^{m+1}$ for the four residues γ.

**The trie** stores the candidate polynomials by their coefficient digits. It puts
polynomials that begin alike on the same path. A bound at a tree node tells us how far
to follow a path in the trie. We can discard a whole group on a single mismatch.

**Why is this safe?** Let χ describe the center to working precision. A Taylor expansion
gives a lower bound V for the valuation of χ(β) throughout the region. If ψ has a root β
there, then χ(β) = (χ − ψ)(β). The leading terms cancel because both polynomials are monic
of degree e. The remaining nonzero terms have valuations

$$
e\,v_p(\chi_i-\psi_i)+i, \qquad 0 \le i < e,
$$

where the valuation on the unramified base gives p value 1. These values are distinct
modulo e. The smallest cannot cancel, so all must be at least V. Digit k of coefficient i
has level $i+ek$, starting both indices at zero. All digits below V must agree, up to
the working precision. For e = 2, read the first digit of the constant, the first digit
of the linear coefficient, then their second digits, and so on. Agreement keeps a
possibility alive. It does not construct a root.

**Try the first step.** For χ = X² + 2 and β = π + h with valuation of h at least 2,
χ(β) = 2πh + h². In the target π has value 1 and 2 has value 2. The terms have values
at least 5 and 4, so V = 4 works. The constant and linear coefficients must each match
modulo 4. Entries 0–5 do. Entries 6–9 have linear coefficient 2 or 2ζ and drop out.

**Figure 1 working data** for one base conjugate. Each line lists the indices that
remain possible in that region. Here a bar over ζ denotes its residue.

```text
All ten candidates
  δ = 1, V = 4                       0 1 2 3 4 5
    γ = 0, V = 6                     0 1
      next γ = 0, V = 7              0    first leaf
      next γ = 1, V = 7              0    second leaf
      next γ = ζ̄ or ζ̄ + 1           empty
    γ = 1, ζ̄ or ζ̄ + 1                empty
  δ = ζ̄ or ζ̄ + 1                     empty
```

At V = 6 the coefficients must agree modulo 8. At V = 7 the constant must agree
modulo 16, which separates 2 from 2 + 8ζ. The two leaves represent different regions.
Each admits at most one root of polynomial 0. No other label survives. The two roots
π and −π explain these leaves. Their difference 2π has valuation 3, so they agree
modulo π³ and separate modulo π⁴.

**Question 4. Why count the two leaves twice?** An isomorphism fixing ℚ₂ can send ζ to ζ
or to −1 − ζ. The checker accounts for each choice by transforming the coefficients of
the target polynomial, a **twist**. Here X² + 2 stays the same, so both runs return
`[0, 0]`. This gives an upper bound of four automorphisms over ℚ₂. A coefficient involving
ζ can change. For instance, 4ζ becomes −4 − 4ζ. Ignoring that choice could miss an
isomorphism.

Repeat the check with each of the ten targets. The resulting bounds give this arithmetic.

| Indices | Number | D | W | Contribution with q = 4 |
|---|---:|---:|---:|---:|
| 0–3 | 4 | 3 | 4 | 4/256 |
| 4–5 | 2 | 3 | 2 | 2/128 |
| 6–7 | 2 | 2 | 4 | 2/64 |
| 8–9 | 2 | 2 | 2 | 2/32 |

The sum is **1/8**, exactly $1/(2\cdot4)$. This closes the middle class. The
[proof of the class](../Enumeration/Cases/Q2E2F2.lean) and the other two class proofs
feed `Pairs.Q2.complete4`. The theorem `linked4` additionally relates the entries to
quartic polynomials over the integers.

**Two later improvements.** Rule S allows an earlier stop when the linear Taylor term
strictly dominates higher terms within precision and the other leaf conditions hold.
Rule C predicts the next coefficient digit for each residue before constructing its
child. In the picture it would keep only 0 at the first split, then 0 and 1.
The committed quartic proof uses the original traversal. The [optional replay](Quartic.lean)
checks the displayed numbers and illustrates C separately. All the output needed here is
already above.

## Three questions before drafting

1. **Where did the quadratic cost arise?** In a group of b candidates with matching
   invariants there are $b(b-1)/2$ possible unordered comparisons. Grouping the quartic
   example by class and checker exponent gives group sizes 6 and 4 in the middle class,
   and 20, 8, 8, 3, 8 and 1 in the last. That gives 21 + 277 = 298 comparisons.
   The tree method processes 10 + 48 targets with two twists and one twist respectively.
   These counts describe different tasks. They give no time ratio.
2. **What does “exactly one” modify?** Fix an embedded field E. Exactly one position in
   the appropriate row represents E. If instead we fix a position, we still need to know
   that it represents something and that all its choices of roots give isomorphic fields.
   The [claim list](Evidence.md#claims-and-their-support) sketches that extra argument.
3. **Why is moving the last eight rows to the kernel a major part of the work?**
   On 30 November, those eight rows contained 98.23% of all entries. The single row
   `(16, 2)` contained 890,111 entries, more than half of the table.

## What changes when verification moves to the kernel?

Consider a program that reports that a root search passed. With `native_decide`, Lean
accepts the compiled program’s answer as an extra assumption. In a kernel proof, a
program can still suggest a shortcut or supply data, but Lean checks the evidence for
the answer. For example, finding a polynomial for a child can be expensive. Checking
that it vanishes at the proposed element to the required precision is a smaller task.

The aim is to remove every such extra assumption from the completeness proof. Work on
the last eight rows is under way. The mathematical question stays the same throughout.
Even a proof checked entirely by the kernel still concerns the lists written in the
repository. Matching those lists to a particular database release is a separate check.
