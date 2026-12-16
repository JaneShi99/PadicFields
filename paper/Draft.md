# Certifying completeness of lists of $p$-adic fields in Lean 4

David Roe and Jia Shi

**Abstract.** We give an algorithm for verifying the completeness of
a list of extensions of $\mathbb Q_p$ of a given degree. For a fixed
target field and an embedding of the unramified base, we use a trie
of coefficient digits to bound the numbers of roots of the listed
Eisenstein polynomials in a single search. We use these bounds together with Serre’s mass
formula to certify lists of $p$-adic fields in Lean 4. Our table contains
1,393,286 entries for $1\le n\le 23$ and all primes $p<200$. Each
degree $n$ subfield of a fixed separable closure of $\mathbb Q_p$ is
represented by a unique position in the corresponding list. For 1,050
of the 1,058 pairs $(n,p)$ the proof uses only the standard axioms of
Lean. For eight pairs it also relies on compiled computations.

## 1. Introduction

There are 5,493 entries in the list of degree 12 extensions of
$\mathbb Q_2$ in the L-functions and Modular Forms Database (LMFDB).
Suppose we would like to check that no two of these entries define
isomorphic fields. Even if we only compare fields with the same
ramification index, residue degree and discriminant exponent, we are left with
1,346,264 pairs.

For a fixed field $L$ on the list we can ask, for each of the other
entries, whether a defining polynomial has a root in $L$. How much
of this computation depends on the polynomial? In this paper we
describe how to organize the search so that a single computation in
$L$ can rule out roots of many polynomials at once.

The idea is to construct a tree whose branches correspond to successive
digits of a possible root. These digits in turn determine some of the
digits of the coefficients of its minimal polynomial. We store the
coefficient digits of the given polynomials in a trie, i.e., a tree in
which polynomials with the same initial digits share a path. Thus at
each step we can look up all the polynomials that may still have a root.
By including the defining polynomial of $L$ itself, we also obtain a
bound on the number of automorphisms of $L$.

How do we know that we have found all the extensions? Serre’s mass
formula gives a sum over the extensions in terms of their discriminants
and numbers of automorphisms. An upper bound on the discriminant
exponent and on the number of automorphisms gives a lower bound on
the corresponding summand. If these lower bounds already add up to the
full sum and the fields are pairwise non-isomorphic, our list is complete.

We apply this algorithm to lists obtained from the [LMFDB](https://www.lmfdb.org/padicField/Completeness).
For the construction of the database and its subsequent expansion,
see [Jones and Roberts](https://doi.org/10.1016/j.jsc.2005.09.003) and
[Guàrdia and coauthors](https://arxiv.org/abs/2507.02360), respectively.
We illustrate the method for the quadratic extensions of $\mathbb Q_3$
in Section 2 and state our main result in Section 3. In Sections 4
and 5 we explain why upper bounds suffice to prove completeness and
how to compute them. Sections 6 and 7 describe the formal verification
and its cost.

## 2. Quadratic extensions of $\mathbb Q_3$

We first consider the case of degree $n=2$ and prime $p=3$. Given
the three polynomials
$X^2+3$, $X^2+6$ and $X^2+2X+2$, we would like to verify that every
quadratic extension of $\mathbb Q_3$ is isomorphic to the field generated
by a root of exactly one of these polynomials. In this case we only need
to perform one isomorphism test.

### 2.1. Testing for isomorphism

Let $K=\mathbb Q_3(\pi)$ and $L=\mathbb Q_3(\rho)$, where $\pi^2=-3$
and $\rho^2=-6$. Since $X^2+3$ and $X^2+6$ are both Eisenstein at $3$,
$K$ and $L$ are totally ramified quadratic extensions of $\mathbb Q_3$.
In particular, $\pi$ is a uniformizer of $K$, i.e., it generates the
maximal ideal of the ring of integers of $K$. The residue field of $K$
is $\mathbb F_3$.

To determine whether $K$ and $L$ are isomorphic over $\mathbb Q_3$,
it suffices to determine whether $X^2+6$ has a root in $K$. Suppose
$x\in K$ is such a root. Then $x$ is integral, and reducing $x^2+6$
modulo $\pi$ gives $x^2\equiv 0\pmod{\pi}$. Hence we can write
$x=\pi y$ for some integral $y\in K$. Since $\pi^2=-3$, we have

$$
(\pi y)^2+6=\pi^2(y^2-2).
\tag{1}
$$

It follows that $y^2\equiv 2\pmod{\pi}$, which is impossible since
$2$ is not a square in $\mathbb F_3$. Hence $K$ and $L$ are
non-isomorphic over $\mathbb Q_3$.

This is a particularly simple example of Panayi’s root finding algorithm
(see [Pauli and Roblot, Section 8](https://mat112.uncg.edu/pauli/publications/all_ext_padic.pdf#page=11)).
Of the three possible values of $x$ modulo $\pi$, we eliminate $1$ and
$2$ in the first step. For $x\equiv 0\pmod{\pi}$, we make the substitution
in (1) and eliminate all three possible values of $y$ modulo $\pi$.
For this example we wrote the certificate by hand and verified both
steps in Lean.

### 2.2. Completeness of the list

Let $U$ be the extension of $\mathbb Q_3$ generated by a root of
$X^2+2X+2$. Since this polynomial is irreducible modulo $3$, $U$ is
an unramified quadratic extension with residue field $\mathbb F_9$.
In particular, $U$ is isomorphic to neither $K$ nor $L$.

It remains to show that we have accounted for all the quadratic
extensions of $\mathbb Q_3$. For a quadratic extension $E$ of $\mathbb Q_3$,
let $w(E)$ denote the number of $\mathbb Q_3$-automorphisms of $E$ and
let $d(E)$ denote the exponent of $3$ in its discriminant. We assign
$E$ the weight $1/(w(E)\,3^{d(E)})$. Summing over the isomorphism
classes gives the *mass*.

In Section 4 we use [Serre’s mass formula for totally ramified extensions](https://www.college-de-france.fr/sites/default/files/media/document/2023-03/1977-1978_serre.pdf#page=4)
to compute the mass for a fixed ramification index and residue degree.
We use Hyeon Seung-Hyeon’s Lean formalization of Serre’s theorem in
[MassFormula](https://github.com/0stellensatz/MassFormula/tree/e9c4983120f9c3477c28acd0dd03d38fdad57fec).
For $(n,p)=(2,3)$, the ramified and unramified extensions contribute
$1/3$ and $1/2$, respectively.

Table 1 gives the invariants of $K$, $L$ and $U$. Here $e$ denotes
the ramification index (the valuation of $3$ normalized so that a
uniformizer has valuation $1$) and $f$ denotes the degree of the residue
field over $\mathbb F_3$. We have $w=2$ in all three cases since every
quadratic extension of $\mathbb Q_3$ is Galois. The three polynomials
have discriminants $-12$, $-24$ and $-4$, respectively. Since none is
divisible by $3^2$, the discriminant–index formula gives $d=1,1,0$,
respectively.

**Table 1. Contributions to the quadratic mass over $\mathbb Q_3$**

| Field | Defining polynomial | $e$ | $f$ | $w$ | $d$ | Weight |
|:------|:--------------------|----:|----:|----:|----:|-------:|
| $K$ | $X^2+3$ | 2 | 1 | 2 | 1 | $1/6$ |
| $L$ | $X^2+6$ | 2 | 1 | 2 | 1 | $1/6$ |
| $U$ | $X^2+2X+2$ | 1 | 2 | 2 | 0 | $1/2$ |
| **Total** | | | | | | **$5/6$** |

We have thus obtained three pairwise non-isomorphic extensions whose
weights sum to $1/6+1/6+1/2=5/6$. Since this is the full mass and each
weight is positive, our list is complete. Note that if we replace $L$
by a second copy of $K$, we still obtain $5/6$. This is why we need the
isomorphism test in Subsection 2.1.

### 2.3. Performing several isomorphism tests simultaneously

Our original approach was to use Panayi’s algorithm to generate a
certificate for each pair of fields having the same ramification index,
residue degree and discriminant exponent. For a list of $b$ such fields
this requires $b(b-1)/2$ tests. For example, summing over the groups
with the same invariants in the LMFDB gives 298 pairs for $(n,p)=(4,2)$ and 1,346,264 pairs for
$(n,p)=(12,2)$.

Given the number of certificates we would have to generate and check,
we initially set this approach aside. On reconsidering the computation,
we observed that when testing several polynomials for roots in the same
field, we would often repeat the same steps. This suggested using a trie
to keep track of the polynomials to which a given computation applies.[^trie]

For example, in Subsection 2.1, how much of the computation depends on
the choice of $X^2+6$? Let $g(X)=X^2+3uX+3a$ be any Eisenstein quadratic
over the ring $\mathbb Z_3$ of $3$-adic integers. As before, any root of
$g$ in $K$ must be of the form $\pi y$, and we have

$$
g(\pi y)=\pi^2\bigl(y^2-u\pi y-a\bigr).
\tag{2}
$$

If $g(\pi y)=0$, then $y^2\equiv a\pmod{\pi}$. Since $3\nmid a$ and
the only nonzero square in $\mathbb F_3$ is 1, we must have
$a\equiv 1\pmod 3$. Thus we can eliminate all the
polynomials with constant coefficient congruent to $6$ modulo $9$
in one step, independently of $u$.

We now describe how to access the remaining polynomials. For each
polynomial we first record the lowest base-$3$ digit of its constant
coefficient, then that of its linear coefficient, followed by the
second digit of each coefficient in the same order, and so on. We store
these sequences in a *trie*, a tree in which two sequences follow the
same path up to the first digit at which they differ.

In our example, the first two digits are always $(0,0)$. The third
digit is $a$ modulo $3$. Hence it suffices to look up the polynomials
starting with $(0,0,1)$ in the trie. We would obtain the same list by
checking the constant coefficient of each polynomial modulo $9$. The
advantage of the trie is that we can retrieve this list without having
to go through all the polynomials. In Section 5 we show how to determine
which digits to look up for arbitrary $e$ and $f$.

[^trie]: Jia Shi proposed using a trie. Claude worked out how to apply it to the root search.

## 3. Representing extensions of $\mathbb Q_p$

### 3.1. Defining polynomials

Let $E$ be an extension of $\mathbb Q_p$ of degree $n$, ramification
index $e$ and residue degree $f$. Recall that $n=ef$ and that $E$
contains a unique unramified extension $F$ of $\mathbb Q_p$ of degree
$f$. The extension $E/F$ is totally ramified of degree $e$.

We represent $E$ by a pair of monic polynomials $(\nu,\varphi)$.
We choose $\nu(T)$ of degree $f$, irreducible modulo $p$, such that
$F=\mathbb Q_p(\zeta)$ for a root $\zeta$ of $\nu$. We then choose
$\varphi(T,X)$ such that $\varphi(\zeta,X)$ is an Eisenstein polynomial
of degree $e$ over $F$ and $E=F(x)$ for a root $x$ of $\varphi(\zeta,X)$.

For each $(n,p)$ we group the entries in the corresponding row by
$(e,f)$ and refer to each group as an *$(e,f)$ class*. For example,
of the 59 entries for $(n,p)=(4,2)$, one has $(e,f)=(1,4)$, ten have
$(e,f)=(2,2)$ and 48 have $(e,f)=(4,1)$. For all ten entries in the
$(2,2)$ class, $\nu(T)=T^2+T+1$. We index these entries from 0 to 9.
The first two polynomials over $F$ are given by

$$
\varphi_0(X)=X^2+2,\qquad
\varphi_1(X)=X^2+2+8\zeta .
\tag{3}
$$

Note that $\varphi_0$ and $\varphi_1$ have the same reduction modulo
$8$. In Subsection 5.3 we determine at which step of the algorithm we
can rule out a root of $\varphi_1$ in the field defined by $\varphi_0$.

### 3.2. Statement of the main theorem

Fix a separable closure $\Omega$ of $\mathbb Q_p$. We specify the
position of an entry in a row by the index of its $(e,f)$ class and its
index within this class. We say that an entry $(\nu,\varphi)$
*represents* an intermediate field $E$ of $\Omega/\mathbb Q_p$ if there
exist $\zeta,x\in\Omega$ satisfying

$$
\nu(\zeta)=0,\qquad \varphi(\zeta,x)=0,\qquad
E=\mathbb Q_p(\zeta,x).
\tag{4}
$$

**Theorem 3.1.** The rows of the combined table are indexed by the
pairs $(n,p)$ with $1\le n\le 23$ and $p<200$ prime, each occurring
exactly once. For each such pair, every field represented by an entry
in the corresponding row has degree $n$ over $\mathbb Q_p$. Conversely,
for every intermediate field $E$ of $\Omega/\mathbb Q_p$ of degree $n$
over $\mathbb Q_p$, there is a unique position in this row whose entry
represents $E$.

We prove Theorem 3.1 in Lean in two parts. We verify that the table
contains precisely the desired pairs (`tableKeys_fullTable`) and prove
the two assertions concerning the fields for each row
(`fullTable_complete`).

**Remark 3.2.** The 1,058 rows contain a total of 1,393,286 entries.
In Theorem 3.1 we fix $E$ and obtain a unique position. To deduce that
there are 1,393,286 isomorphism classes in total, we would also need to
show that each position represents a field and that any two fields
represented by the same position are isomorphic over $\mathbb Q_p$.
We have yet to formalize these two statements for the full table.

We generated our lists from the LMFDB using the relative defining
polynomials described by [Guàrdia and coauthors](https://arxiv.org/abs/2507.02360).
Theorem 3.1 applies to the lists in the repository. Verifying that these
lists agree with a particular release of the LMFDB is a separate task.

**Verification of Theorem 3.1.** Lean checks a proof by means of a
small program called the *kernel*. For example, the kernel can verify
an equality of integers by evaluating both sides. At revision `cc27a38`, the completeness
proofs for 1,050 pairs use only the standard axioms of Lean. For the
remaining eight pairs we use `native_decide` for some of the computations.
This introduces additional axioms recording the results of the compiled
code. The completeness proof for the full table therefore also relies
on the compilers and the runtime. The proof that the table contains
each pair exactly once uses only the standard axioms.

## 4. Using the mass formula to verify completeness

### 4.1. The mass of an $(e,f)$ class

In order to apply the argument in Subsection 2.2 to a single $(e,f)$
class, we first compute its mass. For example, when $(n,p)=(4,2)$,
this allows us to verify the list of ten entries with $(e,f)=(2,2)$
independently of the other 49 entries.

Let $F$ be the unramified extension of $\mathbb Q_p$ of degree $f$ in
$\Omega$ and let $q=p^f$ be the cardinality of its residue field.
The fields $E$ in $\Omega$ with ramification index $e$ and residue degree
$f$ over $\mathbb Q_p$ are precisely the totally ramified extensions of
$F$ of degree $e$ in $\Omega$. Let $d_F(E)$ and $d(E)$ denote the
discriminant exponents of $E$ over $F$ and $\mathbb Q_p$, respectively.
Since $F/\mathbb Q_p$ is unramified and the norm of the ideal $(p)$
of $F$ is $(p^f)$, the tower formula for discriminants gives
$d(E)=f d_F(E)$.

By Serre’s formula over $F$, the sum of $q^{-(d_F(E)-e+1)}$ over all
such $E$ in $\Omega$ is $e$. Dividing both sides by $q^{e-1}$ gives

$$
\sum_E p^{-d(E)}=\sum_E q^{-d_F(E)}=\frac{e}{q^{e-1}}.
\tag{5}
$$

We would like to sum over $\mathbb Q_p$-isomorphism classes. Let $w(E)$
denote the number of $\mathbb Q_p$-automorphisms of $E$. Of the $ef$
embeddings of $E$ into $\Omega$ over $\mathbb Q_p$, exactly $w(E)$
have a given image, since any two such embeddings differ by an
automorphism of $E$. Hence each isomorphism class occurs $ef/w(E)$
times in (5). Grouping the summands and dividing by $ef$, we obtain

$$
M_{e,f}=\sum_{[E]}\frac{1}{w(E)\,p^{d(E)}}
       =\frac{1}{f q^{e-1}},
\tag{6}
$$

where $[E]$ runs through the $\mathbb Q_p$-isomorphism classes in the
$(e,f)$ class. For example, when $p=2$ we have $M_{2,2}=1/8$. Summing
(6) over all $f$ dividing $n$ gives the mass of the extensions of
degree $n$, namely $\sum_{f\mid n}1/(f p^{n-f})$. For $(n,p)=(2,3)$
this gives $1/3+1/2=5/6$, as claimed in Subsection 2.2.

### 4.2. Verifying completeness using upper bounds

In Subsection 2.2 we knew a priori that each field had exactly two
automorphisms. In general, the algorithm in Section 5 gives us an upper
bound on the number of automorphisms. The following proposition shows
that for our purposes it suffices to have upper bounds on both $w(E)$
and $d(E)$.

**Proposition 4.1.** Let $E_1,\ldots,E_N$ be pairwise non-isomorphic
extensions of $\mathbb Q_p$ with ramification index $e$ and residue
degree $f$. For each $i$, let $W_i$ and $D_i$ be integers satisfying
$w(E_i)\le W_i$ and $d(E_i)\le fD_i$. If

$$
\sum_{i=1}^{N}\frac{1}{W_i q^{D_i}}=M_{e,f},
\tag{7}
$$

then every extension of $\mathbb Q_p$ with ramification index $e$ and
residue degree $f$ is isomorphic over $\mathbb Q_p$ to exactly one $E_i$.

*Proof.* Since $q=p^f$, we have $w(E_i)p^{d(E_i)}\le W_i q^{D_i}$
for each $i$. Furthermore, since the $E_i$ are pairwise non-isomorphic,
each occurs in a distinct summand of (6). Hence

$$
M_{e,f}=\sum_{i=1}^{N}\frac{1}{W_i q^{D_i}}
\le \sum_{i=1}^{N}\frac{1}{w(E_i)\,p^{d(E_i)}}
\le M_{e,f}.
\tag{8}
$$

It follows that both inequalities in (8) are equalities. If we had
missed an isomorphism class, the second inequality would be strict,
since all the summands in (6) are positive. This proves the proposition.
$\square$

**Remark 4.2.** We also obtain $w(E_i)=W_i$ and $d(E_i)=fD_i$ for
each $i$. Indeed, if either bound were strict for even one $i$, the
first inequality in (8) would be strict. In particular, we can verify
the number of automorphisms of each $E_i$ without explicitly computing
any of them.

## 5. Simultaneous bounds on the number of roots

### 5.1. Overview of the algorithm

Let $\varphi_0,\ldots,\varphi_{N-1}$ be the list of Eisenstein polynomials
for a fixed $(e,f)$ class, and let $F$ be as in Subsection 4.1. Fix an
index $t$, let $\pi$ be a root of $\varphi_t$ and put $L=F(\pi)$.
We would like to show that $\varphi_i$ has no root in $L$ for $i\ne t$
and to bound the number of roots of $\varphi_t$ in $L$. Indeed, each
root of $\varphi_i$ in $L$ determines an $F$-isomorphism from the field
defined by $\varphi_i$ to $L$, and conversely. For $i=t$ we are thus
counting $F$-automorphisms of $L$. We account for the action on $F$ in
Subsection 5.4.

Since the $\varphi_i$ are Eisenstein, all their roots in $L$ are
uniformizers. The main idea is to use the first $m$ digits of a
uniformizer to determine an initial segment of the coefficient digits
of its minimal polynomial. We look up this segment in the trie. If no
candidate remains, we can eliminate all the uniformizers with these
first $m$ digits.

For example, consider the 298 pairs for $(n,p)=(4,2)$ in Subsection 2.3.
Grouping the ten entries with $(e,f)=(2,2)$ by discriminant exponent
gives groups of sizes 6 and 4, accounting for $6\cdot5/2+4\cdot3/2=21$
pairs. The group sizes for $(e,f)=(4,1)$ are $20,8,8,3,8,1$, accounting
for the other 277 pairs. For the first of these two classes we run
our algorithm for each of the ten choices of $t$ and both actions on
$F$. The number of nodes visited in each run depends on the candidates
that remain at each step.

### 5.2. Eliminating candidates

Let $v$ and $v_F$ denote the valuations on $L$ and $F$ normalized so
that $v(\pi)=v_F(p)=1$. We have $v=e v_F$ on $F$ and set
$v(0)=v_F(0)=\infty$. Let $\mathcal O_L$ and $\mathcal O_F$ denote the
corresponding rings of integers. For a uniformizer $\alpha$ of $L$ and
an integer $m\ge 1$, let

$$
B_m(\alpha)=\{\beta\in\mathcal O_L : v(\beta-\alpha)\ge m+1\}.
\tag{9}
$$

Choose a set of representatives in $\mathcal O_F$ for the $q$ elements
of the common residue field. We start with the sets $B_1(\delta\pi)$,
where $\delta$ runs through the nonzero residue representatives. Each
uniformizer $\beta$ occurs in exactly one such set, determined by the
reduction of $\beta/\pi$. Given $B_m(\alpha)$, we partition it into the
$q$ sets $B_{m+1}(\alpha+\gamma\alpha^{m+1})$ by considering all possible
residues $\gamma$ of $(\beta-\alpha)/\alpha^{m+1}$.

Suppose we have computed a monic polynomial $\chi$ of degree $e$ over
$\mathcal O_F$ such that $\chi(\alpha)\equiv 0\pmod{p^c}$, where $c$ is
our working precision. We first compute a lower bound $V$ on
$v(\chi(\beta))$ for all $\beta\in B_m(\alpha)$. Write $\beta=\alpha+h$,
so that $v(h)\ge m+1$. Let $\chi_i$ denote the coefficient of $X^i$ in
$\chi$. For $1\le j\le i\le e$, the term in $h^j$ in the expansion of
$\chi_i(\alpha+h)^i$ has valuation at least

$$
e\,v_F\left(\binom{i}{j}\chi_i\right)+(i-j)+(m+1)j .
\tag{10}
$$

Since the constant term in the expansion of $\chi(\alpha+h)$ in powers
of $h$ is $\chi(\alpha)$, its valuation is at least $ec$. We take $V$
to be the minimum of $ec$ and the quantities in (10). We can now use
the same value of $V$ for every polynomial in the list.

**Lemma 5.1.** Let $\psi$ be one of the listed polynomials and let
$\psi_i$ denote the coefficient of $X^i$ in $\psi$. If $\psi$ has a
root $\beta\in B_m(\alpha)$, then

$$
e\,v_F(\chi_i-\psi_i)+i\ge V\qquad (0\le i<e).
\tag{11}
$$

*Proof.* Since $\psi(\beta)=0$, we have $\chi(\beta)=(\chi-\psi)(\beta)$.
Both polynomials are monic of degree $e$, so the terms on the right
are of the form $(\chi_i-\psi_i)\beta^i$ for $0\le i<e$. Since
$v(\beta)=1$, the valuation of each nonzero term is congruent to $i$
modulo $e$. In particular, no two nonzero terms have the same valuation.
If one of the inequalities in (11) failed, the term of smallest valuation
would give $v(\chi(\beta))<V$, a contradiction. $\square$

For background on distinguishing extensions by their Eisenstein
polynomials, see [Monge](https://arxiv.org/abs/1109.4617). Compare
[Guàrdia and coauthors, Proposition 6.6(1)](https://link.springer.com/article/10.1007/s40993-026-00812-4).
For our implementation it is useful that we only need
$\chi(\alpha)\equiv 0\pmod{p^c}$. In particular, we need not compute
the minimal polynomial of each new uniformizer exactly.

### 5.3. Looking up the remaining candidates

For each $\psi$ we store the $k$th base-$p$ digit of $\psi_i$ at level
$i+ek$ in the trie, where we index both the coefficients and their digits
starting at 0. By Lemma 5.1, the digits of $\psi$ and $\chi$ at levels
$i+ek<V$ must agree if $\psi$ has a root in $B_m(\alpha)$. Thus it
suffices to look up the first $V$ digits of $\chi$ in the trie.

We illustrate this using the ten polynomials in Subsection 3.1.
Take $t=0$, so $\pi^2=-2$, and choose $0,1,\zeta,\zeta+1$ as our residue
representatives. Consider $B_1(\pi)$ and take $\chi=\varphi_0=X^2+2$.
For $\pi+h\in B_1(\pi)$ we have $v(h)\ge 2$. Since $v(2)=2$, the
two terms on the right-hand side of

$$
\chi(\pi+h)=2\pi h+h^2
\tag{12}
$$

have valuations at least 5 and 4, respectively. Hence $V=4$.
By (11), both coefficients must agree with those of $\varphi_0$
modulo $4$. This eliminates $\varphi_6,\ldots,\varphi_9$, whose linear
coefficients are either $2$ or $2\zeta$.

For $B_2(\pi)$, we have $v(h)\ge 3$ and obtain $V=6$. We are left with
$\varphi_0$ and $\varphi_1$, which agree modulo $8$. Of the four children
of $B_2(\pi)$, only the two centered at $\pi$ and $\pi+\pi^3=-\pi$ have
any remaining candidates (see Figure 1). For both we obtain $V=7$.
The digit at level 6 is the fourth digit of the constant coefficient.
Thus we compare $2$ and $2+8\zeta$ modulo $16$ and eliminate $\varphi_1$
in both cases.

![Figure 1. Search for roots of the ten polynomials in the field defined by entry 0, with the identity action on the unramified base. We omit branches for which no candidates remain.](quartic-search.svg)

Note that the output of this search is $[0,0]$. Indeed, $\pi$ and
$-\pi$ are both roots of $\varphi_0$. Since $v(2\pi)=3$, they agree
modulo $\pi^3$ and are distinct modulo $\pi^4$. Thus they occur in
two different leaves of the tree.

### 5.4. Bounding the number of automorphisms

In general, a polynomial may remain a candidate even if it has no root
in the corresponding region. To bound the number of roots, we need to
know when we can stop. Suppose $v(\psi'(\beta))\le D$ for every root
$\beta$ of $\psi$ in $L$. If $\beta$ and $\beta'$ are distinct roots in
$B_m(\alpha)$, then $(X-\beta)(X-\beta')$ divides $\psi$ in
$\mathcal O_L[X]$. Hence $D\ge v(\psi'(\beta))\ge v(\beta-\beta')\ge m+1$.
It follows that $\psi$ has at most one root in $B_m(\alpha)$ whenever
$m+1>D$. In our example $D=v(2\pi)=3$ for $\varphi_0$, so this holds
for both leaves in Figure 1.

At each nonempty leaf we record the index of each remaining candidate
once. Since each root belongs to exactly one branch at each step and
Lemma 5.1 guarantees that we never eliminate its index along this branch,
the number of occurrences of $i$ in the output bounds the number of
roots of $\varphi_i$ in $L$.

So far we have only considered isomorphisms fixing $F$. Recall that a
$\mathbb Q_p$-isomorphism restricts to one of the $f$ automorphisms of
$F$ over $\mathbb Q_p$. If this restriction is $\sigma$, the image of
a root of $\varphi_i$ is a root of $\sigma(\varphi_i)$, where $\sigma$
acts on the coefficients. Equivalently, we can apply $\sigma^{-1}$ to
the coefficients of the target polynomial $\varphi_t$ and keep the list
of $\varphi_i$ fixed. We use this latter approach, which allows us to
use the same trie for all $f$ choices of $\sigma$. We call each such
change of the target polynomial a *twist*.

For example, when $(e,f)=(2,2)$ and $p=2$, we can map $\zeta$ to
$\zeta$ or to $-1-\zeta$. The latter map sends $4\zeta$ to $-4-4\zeta$
but fixes $X^2+2$. Hence for $t=0$ we obtain $[0,0]$ twice. This rules
out isomorphisms with the other nine fields and gives an upper bound
of four on the number of $\mathbb Q_2$-automorphisms of $L$, since each
is determined by the images of $\zeta$ and $\pi$.

For each of the ten choices of $t$, the only index that occurs in the
output is $t$. Summing the multiplicities over the two twists gives
$W_i=4$ for $i=0,1,2,3,6,7$ and $W_i=2$ otherwise. To compute $D_i$,
write $\varphi_i=X^2+a_iX+b_i$ and let $x_i$ be a root. Normalize the
valuation on $E_i=F(x_i)$ by $v(x_i)=1$. Then $v(2x_i)=3$, whereas
$v(a_i)\ge 4$ for $0\le i\le 5$ and $v(a_i)=2$ for $6\le i\le 9$.
Hence $D_i=v(2x_i+a_i)$ is 3 for the first six entries and 2 for
the remaining four.

Up to sign, the discriminant of the power basis over $F$ is the norm
of $\varphi_i'(x_i)$, which has valuation $D_i$ in $F$ since $E_i/F$
is totally ramified. The field discriminant divides the discriminant
of this basis, so $d(E_i)\le fD_i$ by Subsection 4.1. Grouping the ten
terms in (7) according to $(D_i,W_i)$, we obtain

$$
\frac{4}{4\cdot4^3}+\frac{2}{2\cdot4^3}
+\frac{2}{4\cdot4^2}+\frac{2}{2\cdot4^2}
=\frac18=M_{2,2}.
\tag{13}
$$

By Proposition 4.1, our list of ten quartic extensions of $\mathbb Q_2$
with ramification index 2 and residue degree 2 is complete.

## 6. Verification in Lean

### 6.1. Checking an $(e,f)$ class

In the example in Subsection 5.3, we could have supplied just the two
leaves in Figure 1, together with their labels. How would we verify
that we had accounted for all the roots? For instance, omitting one of
these leaves would still give us the correct set of indices, but we
would obtain an incorrect bound on the number of automorphisms.

For the search in Figure 1, we supply the polynomials and proposed
bounds $W_i$. We check the trie against the list of polynomials and
perform the root search in Lean. We first describe the checks common
to the ramified classes and then explain how to simplify the computation
in the tame case.

Let $A=\mathcal O_F=\mathbb Z_p[\zeta]$. We perform the arithmetic in
$A/p^cA$ by representing an element by its $f$ coefficients with respect
to $1,\zeta,\ldots,\zeta^{f-1}$, reduced modulo $p^c$. For instance, in
the quartic example we use $\zeta^2=-1-\zeta$ to multiply two such
elements. When $f>1$, we verify that $\nu$ is irreducible modulo $p$
and check that the proposed $f$ conjugates of $\zeta$ are distinct
roots of $\nu$ modulo $p^c$. Since the reduction of $\nu$ is separable,
each root modulo $p$ lifts uniquely. We can thus compute all the twists
in Subsection 5.4 to the required precision.

For each monic polynomial $\varphi_i$ we check the Eisenstein condition
and compute the valuation $D_i$ of its derivative at a root. As in the
proof of Lemma 5.1, the valuations of the nonzero terms of the derivative
at a uniformizer are distinct modulo $e$. We require $D_i<ec$ so that
our precision suffices to determine this minimum. We check (7) by
clearing denominators.

**Unramified and tame extensions.** For $e=1$, we check that the single
entry defines the unramified extension of degree $f$, which is unique.
Suppose now that $e>1$, $p\nmid e$ and each polynomial has the form
$X^e+pa_i$ with $a_i\in A^\times$. Put $g=\gcd(e,q-1)$ and let
$\theta(a_i)=\overline{a_i}^{(q-1)/g}$ in $\mathbb F_q^\times$.

Suppose that $x$ is a root of $X^e+pa_i$ in $F(\pi)$, where
$\pi^e=-pa_t$. Then $x/\pi$ is a unit and $(x/\pi)^e=a_i/a_t$.
Reducing modulo $\pi$ and raising both sides to the power $(q-1)/g$
gives $\theta(a_i)=\theta(a_t)$. Moreover, there are at most $g$
choices for the residue of $x/\pi$, since $\mathbb F_q^\times$ is cyclic.
Each lifts uniquely by Hensel’s lemma, since $p\nmid e$.

We therefore compare each $\theta(a_i)$ with all the conjugates of
$\theta(a_t)$. We require that only $i=t$ gives a match and that $g$
times the number of matching actions on $F$ is at most $W_t$. For
example, for the two ramified quadratics in Section 2 we have $g=2$,
$\theta(1)=1$ and $\theta(2)=-1$ in $\mathbb F_3$. This gives another
way of distinguishing the two fields. For this particular class we
used the tree in the formal proof.

### 6.2. From the root search to Theorem 3.1

For the remaining classes we use the algorithm in Section 5. We first
check that each polynomial in the trie has the digits specified by
the path to its leaf. We then compare the list of leaves, including
their indices and exponents $D_i$, with the list obtained from the
input polynomials. In particular, omitting a polynomial when building
the trie would cause the second check to fail.

It remains to explain how we obtain a polynomial for the child centered
at $\alpha'=\alpha+\gamma\alpha^{m+1}$. If $\gamma=0$, we keep $\chi$.
Otherwise, in the ring $R=(A/p^cA)[X]/(\chi)$, put $u=X+\gamma X^{m+1}$.
We compute $1,u,\ldots,u^e$ in the basis $1,X,\ldots,X^{e-1}$ and
solve for the coefficients of a monic polynomial $P$ satisfying

$$
P(u)=u^e+\sum_{i=0}^{e-1}P_i u^i=0\qquad\mathrm{in}\ R.
\tag{14}
$$

We check (14) by substitution. Since $\chi(\alpha)\equiv 0\pmod{p^c}$,
we can evaluate elements of $R$ at $\alpha$ modulo $p^c$. This sends
$u$ to $\alpha'$, so $P(\alpha')\equiv 0\pmod{p^c}$. We can now apply
Lemma 5.1 at the child regardless of how we found the solution of (14).

For a fixed $t$ we concatenate the lists of indices obtained for the
$f$ twists. We require that the resulting list have length $W_t$ and
that every index in it be $t$. If the search runs out of steps before
we can justify stopping, the check fails. In particular, we cannot
interpret an unfinished search as an empty list of roots.

Both the power test and the tree give the two assertions we need for
Proposition 4.1. Distinct indices give non-isomorphic extensions and
$w(E_t)\le W_t$ for each $t$. Together with the discriminant bounds
and the mass equality, this proves completeness for the $(e,f)$ class.
Given an embedded copy of a field on our list, we transport the pair
of generators along the isomorphism to obtain (4). Finally, a degree
$n$ extension determines its residue degree $f$ uniquely. Checking that
each divisor $f$ of $n$ occurs exactly once, with $e=n/f$, gives the
assertion for the entire row.

### 6.3. Reducing the size of the search

We can use (10) in two further ways. In the first we stop the search
earlier. In the second we determine which children to consider before
computing a polynomial for each child.

**Rule S.** Let $U_1$ and $U_2$ be the minima in (10) for $j=1$ and
$j\ge 2$, respectively. Suppose $U_1<\min(U_2,ec)$. We claim that each
remaining polynomial $\psi$ has at most one root in $B_m(\alpha)$.

Indeed, suppose $\beta$ and $\beta+h$ are two distinct roots in this
region, and put $s=v(h)-(m+1)\ge 0$. In the expansion of
$\chi(\beta+h)-\chi(\beta)$ the term of least valuation among the
terms linear in $h$ is unique, since their valuations are distinct
modulo $e$. Its valuation is $U_1+s$. All terms of higher order have
valuation at least $U_2+2s$. By (11), every term of positive order $j$
in the corresponding expansion for $\psi-\chi$ has valuation at least
$U_1+j(m+s)$. Since $m\ge 1$, the term of valuation $U_1+s$ cannot
cancel. This contradicts $\psi(\beta+h)-\psi(\beta)=0$.

**Rule C.** By Lemma 5.1 we know the digits at levels less than $V$.
If $V<ec$, we can often rule out a child using the digit at level $V$.
We illustrate the rule on the tree in Figure 1, which we originally
checked without either reduction. If a root $\beta=\pi+h$ in $B_1(\pi)$
lies in the child indexed by $\gamma$, then $v(h-\gamma\pi^2)\ge 3$.
By (12), the only term that can contribute at level 4 is $h^2$.
By (11), $\psi_1$ is divisible by 4, so $v(\psi_1\beta)\ge 5$. Thus
in $\chi(\beta)=(2-\psi_0)-\psi_1\beta$ only $2-\psi_0$ can contribute
at level 4. Since $\pi^4=4$, we obtain $\psi_0\equiv 2-4\gamma^2$
modulo $8$. All six remaining candidates
have constant coefficient congruent to $2$ modulo $8$. Thus we need
only consider $\gamma=0$.

At $B_2(\pi)$, write $h=\gamma\pi^3$ up to terms of valuation at least
4. Now both $2\pi h$ and $h^2$ contribute at level 6. Their sum is
congruent to $8(\gamma-\gamma^2)$ modulo $\pi^7$. Hence the fourth
digit of the constant coefficient must be $\bar\gamma^2-\bar\gamma$.
In $\mathbb F_4$ this is either 0 or 1, whereas the two candidates in
(3) have fourth digits 0 and $\bar\zeta$. Thus only $\varphi_0$ can
have a root, and the only possible residues are 0 and 1. These are
precisely the two children shown in Figure 1.

In general, write $V=ea+i$ with $0\le i<e$. In $(\chi-\psi)(\beta)$
only the coefficient of degree $i$ can contribute at level $V$. In
$\chi(\alpha+h)$ we need only the terms attaining the minimum in (10)
and the residue of $h/\alpha^{m+1}$. Equating the two contributions
determines the digit of $\psi_i$ at level $V$. We omit a child if no
remaining candidate has this digit. Compare [Guàrdia and coauthors, Proposition 6.6(2)](https://doi.org/10.1007/s40993-026-00812-4).

**Splitting the computation.** We can also stop at selected nodes,
check the subtrees separately and concatenate their outputs. This
changes the amount of memory needed for a single check. The proof
that we recover the output of the original traversal allows us to
choose different subdivisions for different targets.

### 6.4. Which computations does the kernel check?

For 1,050 pairs, Lean’s proof kernel checks the computations used in
the completeness proof. For the other eight pairs we use compiled code
to check 24 wildly ramified classes. For each class we check the data
common to all targets once and divide the targets into ranges. The
tactic `native_decide` records each successful computation as an axiom.
There are 24 such axioms for the common data and 153 for the ranges.
The same soundness theorems then apply to the results of these checks.

One way to remove these 177 assumptions is to reduce the cost of
arithmetic in $A/p^cA$. Another is to reduce the number of residues we
test when $q$ is large. David Roe has investigated both approaches,
including packing coefficients into integers and evaluating the digit
test on a basis of $\mathbb F_q$ over $\mathbb F_p$. These experiments
are separate from the proof of Theorem 3.1 at revision `cc27a38`.

## 7. Coverage and resource costs

### 7.1. Verification of the 1,058 rows

There are 46 primes less than 200. For each such prime we consider
the extensions of $\mathbb Q_p$ of degrees 1 through 23, giving us
$46\cdot 23=1{,}058$ rows. To see how much work remains to verify all
the computations in the kernel, we count both the rows and the entries
in each row.

We call a row a *kernel row* if its completeness proof uses only the
three standard axioms listed in Appendix A. We call it a *native row*
if any part of its proof uses `native_decide`. Table 2 gives the counts
at two stages of the verification. The range of degrees and primes
is the same at both stages.

**Table 2.** Rows and entries by method of verification in November
2026. We count an entry in the column corresponding to its entire row.

| Date | Kernel rows | Entries | Native rows | Entries |
|:---|---:|---:|---:|---:|
| 25 November | 1,042 | 12,818 | 16 | 1,380,468 |
| 30 November | 1,050 | 24,677 | 8 | 1,368,609 |

Of the 16 native rows on 25 November, we subsequently verified eight
in the kernel using the reductions in Subsection 6.3. These eight rows
contain 11,859 entries. The eight remaining native rows correspond to
$(16,2)$, $(18,2)$, $(20,2)$, $(22,2)$, $(18,3)$, $(21,3)$, $(20,5)$
and $(21,7)$. The second line of Table 2 gives the counts at revision
`cc27a38`.

Thus 99.24% of the rows are kernel rows, but they contain only 1.77%
of the entries. The row for $(16,2)$ alone contains 890,111 entries.
Of the 1,368,609 entries in native rows, 27 are unramified or tamely
ramified and already have kernel proofs. The remaining 1,368,582
entries belong to the 24 wild classes in Subsection 6.4.

Over the entire table, we check 1,058 unramified classes and use the
power test for 2,372 tame classes. We use the tree for 65 wild classes
and for the ramified quadratics over $\mathbb Q_3$. Hence only 66
classes require a tree in our implementation.

### 7.2. Time, storage and memory

Consider the row for $(n,p)=(17,17)$. Of its 290 entries, one gives
the unramified extension. Table 3 gives the cost of checking the other
289 entries, all of which have $(e,f)=(17,1)$.

**Table 3.** Verification of the totally ramified extensions of
$\mathbb Q_{17}$ of degree 17. The last two columns give the sizes in
bytes of the Lean source files and the compiled `.olean` files.

| Method | Time | Peak memory | Lines | Source | Compiled |
|:---|---:|---:|---:|---:|---:|
| Kernel, S | 21 min | 6.5 GB | 1,163 | 77,919 | Unavailable |
| Kernel, S and C | 11 min | 1.1 GB | 1,445 | 95,306 | 6,392,840 |
| Native, original | 72 s | Below 0.7 GB | 445 | 17,449 | 150,992 |

For the two kernel computations we sum the times reported by the
build tool for the individual files. For the native computation we
have the CPU time spent on the trees. Peak memory refers to a single
file, with only an upper bound available for the native range files.
Since the times cover different parts of the verification and the
proofs have different assumptions, we compare the two kernel
computations with each other.

In the second kernel computation we used rule C in addition to rule S
and split the searches for 17 of the targets into a total of 119 pieces.
The time decreased by about 48% and the peak memory by about 83%.
The generated source grew by about 22%. We do not have the size of
the compiled files for the first computation.

We made the same comparison for four other classes. Over all five
classes the total time decreased from approximately 5.6 hours to
1.8 hours, and the size of the source decreased from 768,277 to
696,026 bytes. We give the individual measurements in Appendix B.
Both the choice of rules and the subdivision of the computations
changed between the two runs.

**TO DISCUSS** — How to weigh verification time against storage
requirements for certificates with the same trust assumptions.

## 8. Limitations and conclusions

### 8.1. What else would we like to verify?

The input to Theorem 3.1 consists of pairs of polynomials. A user of
the LMFDB may instead work with a single defining polynomial over
$\mathbb Z$. How do we know that this polynomial defines the same
extension as the corresponding pair?

For 461 rows we prove in Lean that the fields generated by roots of
the single polynomial are precisely those represented by the pair in
the same position. These are the rows of degree 1, the rows of prime
degree and the row for $(4,2)$. The first two cases account for
$46(1+9)=460$ rows. Theorem 3.1 uses the pairs throughout and does
not require this additional verification.

There is also a distinction between counting entries and counting
isomorphism classes (Remark 3.2). One way to address this is to verify
for every entry that the two monic polynomials have positive degrees
whose product is $n$. Choose roots $\zeta$ and $x$ as in (4). By
Theorem 3.1, the degree of $\mathbb Q_p(\zeta,x)$ is $n$. The two
degrees in the tower are bounded above by $\deg\nu$ and
$\deg_X\varphi$, respectively. Since their products agree, both
bounds are attained. Thus $\nu$ and $\varphi(\zeta,X)$ are minimal
polynomials over the respective base fields. We can send one choice
of $\zeta$ to another and extend this isomorphism by sending one
choice of $x$ to the other. Formalizing this argument for the full
table would allow us to count isomorphism classes directly.

Finally, to identify the verified lists with a specified release of
the LMFDB, we would need to compare the polynomials in that release
with the inputs to the theorem. This question of provenance is
independent of how we verify the computations in Section 6.

### 8.2. Conclusions

We began by asking how much of an isomorphism test we could reuse.
For a fixed target field, a lower bound on the valuation of a single
polynomial on a region determines initial coefficient digits for every
candidate with a root in that region. Looking up these digits in a
trie gives a simultaneous test for all the candidates. Counting the
occurrences of the surviving indices also gives the automorphism
bounds needed for the mass formula.

We used this method to certify lists for all 1,058 pairs in Theorem 3.1.
The remaining task for kernel verification is concentrated in 24 wild
classes in eight rows. Removing the 177 additional assumptions for
these classes would allow us to verify completeness of the entire
table under the same assumptions as the present 1,050 kernel rows.

## Appendix A. The formal statements and their proofs

### A.1. Locating the statements

We give the names of the main definitions and theorems at revision
`cc27a38` of PadicFields. A convenient starting point is
`Enumeration/Statement.lean`. Here `IsGenerated` is the relation in (4)
and `IsCompletePair` has two fields, `finrank` and `existsUnique`,
corresponding to the two assertions about a row in Theorem 3.1. The
arguments of `IsCompletePair` are $p,n$ and the list of classes, in that
order. We write $(n,p)$ throughout the paper.

**Mass formula.** In `GeneralMassFormula`, the theorem `tsum_partition`
in `Transport.lean` gives the sum over embedded fields. The embedding
count `ncard_isoClass_mul_w` and the theorem
`tsum_one_div_w_mul_q_pow_d` in `Partition.lean` give the passage to
(6). The application to upper bounds in Proposition 4.1 uses
`weightSum_eq_of_massOK` and `existsUnique_of_le_sum_partition` in
`Enumeration/Complete.lean`.

**Finite arithmetic.** The definitions in `Enumeration/Checker.lean`
operate on codes for the coefficients. For example, the code $[8,2]$
in the quartic calculation represents $8\zeta+2$, since we store the
coefficients in decreasing order of the powers of $\zeta$. The
definition `Base.Model` specifies how the operations on codes must
correspond to arithmetic modulo $p^c$. The theorem `grBase_model`
establishes this correspondence for the unramified base. In the search,
`child_inv` gives the assertion following (14).

**The search.** In `Enumeration`, `le_coeff_sub_of_root` gives the
coefficient bound in Lemma 5.1. The theorems `Trie.lookup_spec` and
`rootLeaves_sound` connect the digit test with the bound on the number
of roots. For the relative extensions, `classBound_of_checkTargets`
combines the results of the searches. The corresponding theorem for
the power test is `classBound_of_tameOK`. The two reductions in
Subsection 6.3 use `card_rootsNear_le_one_of_S` and `kidsC_sound`.
The theorems `checkTargetsBy_of_cut` and `trieOK_of_parts` allow us to
verify the search and the trie in pieces.

**From classes to rows.** For the relative case, `d_relField_le` bounds
the discriminant exponent and `relComplete` proves completeness.
The theorem `isCompletePair_of_classes` assembles a row. To follow the
quartic example, compare the data in `Cases/Q2E2F2/Check.lean` with
the proof in `Cases/Q2E2F2.lean` and the row in `Pairs/Q2.lean`, all
under `Enumeration`.

### A.2. Data and software

We used [Lean 4.34.0](https://github.com/leanprover/lean4/tree/v4.34.0)
and [mathlib 4.34.0](https://github.com/leanprover-community/mathlib4/tree/5ed2965256430c3649e86755f9576b54eca72435).
The file `lake-manifest.json` specifies the dependency revisions.
For [MassFormula](https://github.com/0stellensatz/MassFormula/tree/e9c4983120f9c3477c28acd0dd03d38fdad57fec)
we applied `massformula-lean4-34.patch` as described in
`dependency-notes.md`.

The scripts in `Enumeration/tools` generate Lean files from the table
`lf_fields` of the LMFDB. We use the columns `unram` and `eisen` for
the two polynomials and `aut` for the proposed automorphism counts.
For example, the header of `Q2E2F2/Check.lean` records a retrieval
date of 20 November 2026. The entries are ordered by coefficient
digits. The column `coeffs` supplies the single polynomials in
Subsection 8.1. The formal statement relating the two descriptions is
`IsLinkedPair`.

Checking the committed files does not require querying the LMFDB.
To reproduce the inputs from the database one would also need the
original responses or a database snapshot, the queries and the order
and transformations used by the generators.

### A.3. Checking the table and its dependencies

The two libraries `Enumeration` and `EnumerationNative` contain the
kernel rows and the native rows, respectively. The proof of
`fullTable_complete` applies to their concatenation. The proof of
`tableKeys_fullTable` shows that the list of keys of this concatenation
is a permutation of the required list of pairs. Both statements are
needed. For instance, every row of the empty table satisfies the
completeness condition.

The repository README gives the build instructions. Once both
libraries have been built, the command
`lake env lean scripts/EnumerationAudit.lean` checks the statements of
seven theorems, computes the row and entry counts and examines the
axioms on which the proofs depend. We count each entry in the combined
table once. The separate table `listTable` covers some of the same
extensions.

The proof of `table_complete` for the kernel rows and the proof of
`tableKeys_fullTable` use at most `propext`, `Classical.choice` and
`Quot.sound`. For the 177 additional axioms used by `fullTable_complete`,
the audit checks that each has the expected type for the specified
computation. It does not repeat the compiled computation. We rely on
the recorded November audit and build logs. We have yet to repeat
the entire verification from a clean checkout.

## Appendix B. Details of the resource comparisons

### B.1. From 16 native rows to eight

We originally divided the rows into five groups according to the
estimated cost of the verification. Table B.1 gives the sizes of
these groups. On 25 November we had verified the first three groups
in the kernel and used `native_decide` for the wild classes of groups
C and D. The label C for the group is independent of rule C in
Subsection 6.3.

**Table B.1.** Original groups and number of native rows remaining in
each group on 30 November 2026.

| Group | Rows | Entries | Native rows |
|:---|---:|---:|---:|
| No wild class | 1,027 | 7,843 | 0 |
| A | 7 | 274 | 0 |
| B | 8 | 4,701 | 0 |
| C | 13 | 45,167 | 5 |
| D | 3 | 1,335,301 | 3 |

The eight rows in group C that we subsequently verified in the
kernel were $(12,2)$, $(14,7)$, $(15,3)$, $(15,5)$, $(17,17)$,
$(19,19)$, $(22,11)$ and $(23,23)$. Their 15 wild classes account
for 11,843 of the 11,859 entries in these rows. Only the checks for
these classes changed.

For these 15 classes the native proofs occupied 516,850 bytes of
source and 3,118,720 bytes of compiled files. The corresponding
figures for the kernel proofs were 4,537,385 and 220,273,480 bytes.
The native trees took 6,406 seconds of CPU time. The kernel file
times summed to 16.5 hours. The native runs used four jobs and the
kernel runs used one or two. We have no elapsed time for a separate
build of just these 15 classes under both methods.

### B.2. The cost of finding the candidates

Suppose that for each of $N$ targets we visit $k$ nodes on average,
including all twists. Filtering the list of $N$ polynomials at every
node requires $kN^2$ tests. With a trie we follow at most $ec$ digits
at a node. For example, for target 0 among the 1,544 entries with
$(e,f)=(8,1)$ over $\mathbb Q_2$, checking the tree took 59 seconds
with filtering and about one second with a trie. The mean time with
a trie for a sample of 16 targets was about ten seconds.

These measurements compare two ways of finding the candidates in
the same search. We still need to construct and check the trie, find
the target polynomials, test residues and compute the polynomials
for the surviving children. In particular, accessing the $t$th target
in a linked list takes time proportional to $t+1$. Even the cost of
accessing each target once can therefore be quadratic in $N$.

### B.3. Comparing the two kernel computations

Table B.2 gives the measurements underlying the five-class comparison
in Subsection 7.2. In each of the last three columns we give the
measurement with rule S first, followed by the measurement with both
rules and the revised subdivision of the computations.

**Table B.2.** Summed file time in minutes, peak memory per file in GB
and source size in bytes, for S alone and for S with C.

| $(n,p)$ | $(e,f)$ | Minutes | GB | Source bytes |
|:---|:---|---:|---:|---:|
| $(17,17)$ | $(17,1)$ | 21 / 11 | 6.5 / 1.1 | 77,919 / 95,306 |
| $(19,19)$ | $(19,1)$ | 37 / 21 | 5.9 / 1.1 | 132,693 / 129,557 |
| $(23,23)$ | $(23,1)$ | 93 / 53 | 5.7 / 1.8 | 221,648 / 230,499 |
| $(14,7)$ | $(14,1)$ | 77 / 8 | 6.4 / 1.2 | 171,466 / 142,918 |
| $(14,7)$ | $(7,2)$ | 111 / 16 | 5.8 / 1.0 | 164,551 / 97,746 |

The two classes over $\mathbb Q_7$ account for 164 of the approximately
230 minutes saved. Together their source shrank by 95,353 bytes.
For the three prime degrees combined, the source grew by 23,102 bytes.

To isolate the effect of the two rules on the tree, we also ran a
compiled version of the search on the 289 targets of Table 3. The
original search constructed 258,672 children. With rule S, only
49 nodes required subdivision, giving $49\cdot17=833$ children.
Rule C eliminated 512 of these before we computed the child
polynomials. The resulting 321 children illustrate the distinct roles
of the two rules. Rule S reduces the number of nodes we subdivide. Rule C
reduces the number of children we construct at each such node.

The recorded times in seconds were 72.7 for the original search, 2.76
with C alone, 0.291 with S alone and 0.140 with both rules. These
timings measure the compiled search. Table 3 gives the corresponding
evidence for the cost of checking proofs.

**Measurement sources.** The files `nov-19.md`, `Nov26.md` and
`nov-30-comparison.md` record the experiments. We counted the class
statement and its Lean submodules at revisions `99a5e77` for the
native version, `e37b7b1` for S and `9089c7a` for S with C. The
compiled sizes include only the corresponding `.olean` files in the
local build directory. A directory total can include obsolete files.

## Acknowledgments

We thank Hyeon Seung-Hyeon for the formalization of Serre’s mass
formula. The proof that a finite extension of a
nonarchimedean local field is a local field in
`GeneralMassFormula/LocalFieldExtension.lean` adapts a proof by the
Tau Ceti contributors. We thank the contributors to the LMFDB, Lean
and mathlib.

**Use of AI tools.** Jia Shi suggested using a trie to share work
between isomorphism tests. Claude developed the details of the search
and assisted with the implementation and the analysis of the
computations. Jia Shi used Codex to prepare examples, organize the
evidence and draft the manuscript.

## References

J. Guàrdia, J. W. Jones, K. Keating, S. Pauli, D. P. Roberts and
D. Roe. [Families of $p$-adic fields](https://arxiv.org/abs/2507.02360).
arXiv:2507.02360 (2025).

J. Guàrdia, J. W. Jones, K. Keating, S. Pauli, D. P. Roberts and
D. Roe. [Distinguished defining polynomials for extensions of $p$-adic fields](https://doi.org/10.1007/s40993-026-00812-4).
*Research in Number Theory* **13** (2027), article 1.
Published online 2 December 2026.

Hyeon Seung-Hyeon. [MassFormula](https://github.com/0stellensatz/MassFormula/tree/e9c4983120f9c3477c28acd0dd03d38fdad57fec).
Lean formalization of Serre’s mass formula, revision `e9c4983`.
See Appendix A for the compatibility patch.

J. W. Jones and D. P. Roberts.
[A database of local fields](https://doi.org/10.1016/j.jsc.2005.09.003).
*Journal of Symbolic Computation* **41** (2006), 80–97.

The LMFDB Collaboration. [Completeness of $p$-adic field data](https://www.lmfdb.org/padicField/Completeness).
*The L-functions and Modular Forms Database*.

M. Monge. [A family of Eisenstein polynomials generating totally ramified extensions, identification of extensions and construction of class fields](https://arxiv.org/abs/1109.4617).
arXiv:1109.4617 (2011).

S. Pauli and X.-F. Roblot. [On the computation of all extensions of a $p$-adic field of a given degree](https://doi.org/10.1090/S0025-5718-01-01306-0).
*Mathematics of Computation* **70** (2001), 1641–1659.

J.-P. Serre. [Une « formule de masse » pour les extensions totalement ramifiées de degré donné d’un corps local](https://www.college-de-france.fr/sites/default/files/media/document/2023-03/1977-1978_serre.pdf#page=4).
*C. R. Acad. Sci. Paris Sér. A* **286** (1978), 1031–1036.
