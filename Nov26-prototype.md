# Prototype of change C: a filter on the first new digit (unverified)

28 November 2026. **Status: an unverified prototype with measurements, in scratch.** Nothing in
the library was changed or built; no proof was attempted. Source: `Nov26-filter-prototype.lean.txt`
(module `ProtoFilter` plus the kernel pieces). The milestone rule stands: G4–G6 may not be added
to, split, renamed, weakened or replaced without the user's approval; GPT reviews before COMPLETE.

## 1. What the prototype does

`exploreF` is `explore` (Checker.lean) with one change. At an expanding node (χ, depth m), with
`V = levelBound Bs c e m rows χ` and `T = trie.lookup Bs c e V χ`, if `V < e c`:

- `S(T) = Σ s_j T^j` over the terms `d = C(r, j) χ_r`, `1 ≤ j ≤ r ≤ e`, `χ_e = 1`, with
  `e v_p(d) + r + m j = V`; `s_j = (residue of d / p^v) · η^(-v)`, `v = v_p(d)`,
  `η = residue of -χ_0 / p` (`sTerms`).
- Predicted digit of level V of the child for γ: `digit_V(χ) - η^a S(γ̄)`, `V = e a + i`, in
  `F_p[t]/(ν̄)` on lists, encoded as the trie digit (`digitV1`).
- `D = allowedList T`: the digits of the nonempty children of T if T is a node, or the digit
  at level V of the leaf's polynomial if T is a leaf (computed once for the node).
- Only γ (in the order of `Bs.reps`, γ = 0 included) with predicted digit in D get `child` and
  the recursive call; the others contribute `[]`. If `V ≥ e c` all γ are expanded, as today.
- The first level (`scalePoly` roots in `rootLeavesF`) and the stopping rules are unchanged.

Variants: **V1** evaluates S on all q residues, as asked (`keepV1`). **V1-lin** checks that every
exponent j of S is a power of p, then evaluates S on the basis `t^k` only and extends by
F_p-linearity (`keepV1lin`; else falls back to V1). **V2** (cross-check only) computes the full
children for γ = 0 and the basis `t^k` and extends their true digits by affinity (`digitV2`).

What a prover must show (for a proof by implication to the frozen checker): at such a node, for
every γ whose predicted digit is not in D, (a) `child` succeeds (the old checker returns `none`
if any child fails; the prototype never computes skipped children), and (b) `explore` of the child
returns `some []`, i.e. its `lookup` is empty. (b) needs the identity of section 7 of `Nov26.md`
(child digits agree with χ below V, digit at V as above) and `V_child > V`.

## 2. Validation

The instrumented traversal (`exploreI`) runs the old traversal with all children and, at every
expanding node with V < e c, compares for every γ the V1, V1-lin and V2 digits with the digit of
the true child, and the filter with the child's own lookup.

| Class (pair) | Fields checked | Expanding nodes | γ checked | V1 ≠ true | V2 ≠ true |
|---|---|---|---|---|---|
| Q17E17 ((17,17), class (17,1)) | all 289 | 15,216 | 258,672 | 0 | 0 |
| Q7E7 ((7,7), class (7,1)) | all 49 | 876 | 6,132 | 0 | 0 |
| Q2E2F7 ((14,2), class (2,7)) | all 78 | 394 | 50,432 | 0 | 0 |
| Q2E2F11 ((22,2), class (2,11)) | 10 (sample) | 75 | 153,600 | 0 | 0 |
| Q3E3F7 ((21,3), class (3,7)) | 10 (sample) | 87 | 190,269 | 0 | 0 |

- **V1 held at every node and every γ checked. No node with V = e c was expanding** (count 0),
  so the fallback never ran. S always had p-power exponents only. V1-lin = true digit at all
  nodes where checked (the two samples). `child` never failed. `V_child > V` at every child.
- Filter never unsound: no skipped γ had a nonempty child lookup. It is not always tight: 216
  (Q2E2F7), 40 (Q2E2F11), 12 (Q3E3F7) kept children (γ = 0 counted) had an empty lookup at
  the child; they cost one child each and are then rejected as today.
- Leaves: identical lists to the old traversal on all fields of Q17E17, Q7E7, Q2E2F7 and on the
  20 sampled fields; `checkTargetF = true` with the LMFDB counts on **every field of all five
  classes** (V1-lin), and with V1 on all of Q17E17, Q7E7, Q2E2F7, Q2E2F11 0–124, Q3E3F7 0–103.

## 3. Compiled speed (one core)

Prototype compiled from C into its own shared library (`lean -c`, `leanc`, `--load-dynlib`), so
both sides are native. Old: `checkTargets` over the class.

| Class | Old | V1 | V1-lin | Gain V1 / lin | First level (part of lin) |
|---|---|---|---|---|---|
| Q17E17 (289 fields) | 72.3 s | 2.70 s | 2.63 s | 27× / 27× | 0.04 s |
| Q7E7 (49) | 0.175 s | 0.021 s | 0.019 s | 8× / 9× | – |
| Q2E2F7 (78) | 12.9 s | 1.74 s | 1.13 s | 7.4× / 11× | 0.98 s |
| Q2E2F11 (750) | 7,854 s (known) | ≈ 1,065 s * | 553 s | 7.4× / 14× | ≈ 89 % ** |
| Q3E3F7 (1,257) | 10,036 s (known) | ≈ 835 s * | 530 s | 12× / 19× | not measured |

\* inferred: V1 measured on fields 0–124 (177 s, lin 97 s) and 0–103 (72 s, lin 46 s), scaled.
\*\* measured on fields 0–24: first level 17.2 s of 19.3 s.
The old Q2E2F11 and Q3E3F7 times are the recorded ones, not rerun. Old Q17E17, Q7E7 and Q2E2F7
were rerun here. An interpreted copy of the prototype took 3.5 s on Q17E17 (compiled 2.7 s): the
cost left there is in the compiled `child` of the kept children.

- For f > 1, V1 on all q residues with list arithmetic costs about as much as the first level;
  V1-lin removes that. With V1-lin the time left for (2, 11) and (2, 7) is almost all the first
  level (the q − 1 `scalePoly` roots per twist), which change C does not touch.

## 4. Kernel speed (`decide +kernel`, profiler "type checking", one run each)

Same plans, same statements; `cutOKF` replaces `exploreTop`/`childTop` in `pieceOK` by the
filtered versions (in a level cut by children, `childTopF` tests the one γ with V1).

| Piece | Old | V1 | V1-lin | Gain |
|---|---|---|---|---|
| Q7E7 `cut14_0` (6 roots, depth 1) | 0.63 s | 0.73 s | 0.63 s | none |
| Q7E7 `cut14_1` (one node, depth 5) | 3.21 s | 0.057 s | 0.055 s | 56× |
| Q7E7 `cut14_8` (one node, depth 5) | 3.24 s | 0.057 s | 0.055 s | 57× |
| Q2E2F7 `cut0_56` (16 pairs, by child) | 7.72 s | 0.67 s | 0.67 s | 11.5× |
| Q2E2F7 `cut0_57` (16 pairs, by child) | 8.23 s | 0.67 s | 0.70 s | 12× |
| Q2E2F7 `cut0_112` (16 pairs, 2 leaves) | 7.89 s | 3.28 s | 3.29 s | 2.4× |
| Q2E2F7 whole node, depth 1 (128 γ) | ≈ 64 s, 8 pieces | 3.81 s | 0.55 s | ≈ 17× / 115× |

- The whole node in one old computation ran out of memory (12.8 GB, killed by the system; this
  run had no memory guard, my error); its old time is inferred as 8 slices of about 8 s.
- In by-child pieces each pair recomputes the parent's level bound, lookup and S: about 40 ms a
  pair. With the filter, plans should cut by node, not by child.
- In the kernel V1 on all 128 residues of F_2^7 costs 3.3 s more than V1-lin for one node.

## 5. Measured, inferred, limits

Measured: the tables except the starred entries, and the validation counts. Inferred: V1 on the
whole of Q2E2F11 and Q3E3F7, and the old whole-node kernel time. Limits: no proof; one kernel run
per piece; 20 of 2,007 fields of the two large classes instrumented (the rest checked only by
`checkTargetF = true`); the `allowedList` and leaf comparison at V assume `V_child > V`, measured
but not proved; skipped children are not checked to succeed. The first level now dominates for
large q and needs its own idea.
