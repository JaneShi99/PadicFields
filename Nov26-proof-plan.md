# Proof plan for change C (filter the children of a node on one digit)

28 November 2026. **Status: a plan, IN PROGRESS.** Nothing in the library was changed. The
rule: G4–G6 may not be added to, split, renamed, weakened or replaced without the user's
explicit approval; partial work stays IN PROGRESS; GPT reviews before COMPLETE; the user
handles commits. Tags: **[Lean]** checked by `lake env lean`, **[read]** checked by reading the
code, **[expected]** not checked.

## 1. The theorem

Node `(π', χ, m)` as in `explore_sound` (`Enumeration/Tree.lean`): `okL … e chi`,
`addVal B π' = 1`, `(p : B) ^ c ∣ π' ^ e + evalL … π' chi`, `1 ≤ m`. Put
`V := levelBound Bs c e m (pascalRows e [1]) chi`, `a := V / e`, `i := V % e`. Guard: `2 ≤ c`
and `V < e * c`. For a residue `γ`, the **predicted code**
`z(γ) = χ_i - ∑ C(r, j) χ_r (-χ_0) ^ (a - v_rj) γ ^ j`, summed over the `(r, j)`,
`1 ≤ j ≤ r ≤ e`, whose `rowBound` weight `e * v_rj + (r - j) + (m + 1) * j` equals `V`, with
`v_rj = Bs.vp (Bs.ops.nsmul (r.choose j) χ_r)` and `χ_e = Bs.ops.one`. The digit lemma:

```lean
theorem digit_of_root_in_child (hs : Setting Bs p c e A B ι) (hm : 1 ≤ m) (hc : 2 ≤ c)
    (hchi : okL (fun a => Bs.ok a = true) e chi) (hpsi : okL (fun a => Bs.ok a = true) e psi)
    (hπ : addVal B π' = 1)
    (hinv : (p : B) ^ c ∣ π' ^ e + evalL (fun a => algebraMap A B (ι a)) π' chi)
    (hV : levelBound Bs c e m (pascalRows e [1]) chi < e * c) (hγ : Bs.ok γ = true)
    (hβ : ((m + 2 : ℕ) : ℕ∞) ≤
      addVal B (β - (π' + algebraMap A B (ι γ) * π' ^ (m + 1))))
    (hroot : aeval β (monicPoly ι psi) = 0) :
    digit Bs e psi (levelBound Bs c e m (pascalRows e [1]) chi) =
      Bs.digit (predCode Bs c e m (pascalRows e [1]) chi γ)
        (levelBound Bs c e m (pascalRows e [1]) chi / e)
```

This is the "at least" form of the task, stated as a digit equality. It is **[expected]** at code
level; its mathematical core is **[Lean]** (section 4). The new checker skips `γ` when that digit
is not allowed by the parent's lookup `T`. Then `card (rootsNear ι psi (child γ) (m + 1)) = 0`
for every listed `psi` (`lookup_spec` puts `psi` in `T`).

**Route (a), a direct root count, fits best.** `explore_sound` already goes through
`card_rootsNear_le_sum` and `collect_count` **[read]**; a skipped `γ` adds one case with bound 0.
Route (b) (new verdict implies `checkTargets = true`) is not just costly: it is **false in
general**. The old checker rejects a skipped child only if the child's own `levelBound` exceeds
`V`. Otherwise it goes on and may stop at leaves listing `self` where `self` has no root (the
leaf test `T.maxD < m + 1 && T.isOnly self` does not ask for a root) **[read]**. Then the leaf
counts differ and `l.length == w` can fail for one and hold for the other. Route (b) also needs
every skipped `child` to succeed (`findMinpoly`, `Bs.inv`; `Base.Model` says nothing about
`inv` **[read]**), and the growth of `levelBound` in `m` for every uniformizer.

## 2. What exists and what is missing

Exists **[read]**: `le_addVal_aeval_of_close` (Taylor expansion with Hasse derivatives, the bound
behind `levelBound_sound`); `le_coeff_sub_of_root`, `le_coeff_of_le_addVal_aeval`,
`addVal_aeval_eq` (distinct valuations mod `e`); `levelBound_le_term`, `isPascal_pascalRows`;
`Base.Model.vp_eq_of_dvd`, `vp_le_of_dvd`, `nsmul_dvd`, `eqMod_of_le`, `digit_eq`; `Setting.semB`;
`Trie.lookup_spec`, `mem_descend`, `exists_child`, `digit_of_mem_child`; `collect_count`.
The digit needs no new field of `Base.Model`. `eqMod_of_le` turns `p ^ (a + 1) ∣ ψ_i - z` into
`eqMod (a + 1)`, then `digit_eq` gives equal digits below `a + 1`. So **one proof covers `natBase`
and `grBase`** through `Setting`/`Base.Model`, as `explore_sound` does.

Missing, file by file (new files only; sizes **[expected]**):
1. `Enumeration/FilterChecker.lean` (~90 lines, no Mathlib): `selTerms` (node level: the selected
   `(j, code)` pairs, same recursion as `levelBoundAux`), `predCode`, `allowedDigits`,
   `explore'`, `rootLeaves'`, `checkTarget'`, `checkTargets'`.
2. `Enumeration/DigitRing.lean` (~350): the scratch file of section 4, cleaned. Its double sum
   (`j, k < e + 1`, `r = k + j`) is re-indexed to the code's order (`r ≤ e`, `1 ≤ j ≤ r`).
3. `Enumeration/FilterSpec.lean` (~200): the semantics of `selTerms`/`predCode` modulo `p ^ c`
   (list induction with `Ops.Sem`); `hsel`/`hnsel`/`hw` from `vp_eq_of_dvd`, `vp_le_of_dvd`,
   `levelBound_le_term` (a weight `= V < e c` forces `vp < c`); node Eisenstein from `hinv`
   and `2 ≤ c`; then `digit_of_root_in_child`.
4. `Enumeration/FilterTrie.lean` (~80): `wf_descend` (if `descend chi n H t` is a node, it is
   well formed with a path of length `H + n`); `mem_allowedDigits`: a listed `psi` below `T`
   has `digit Bs e psi V ∈ allowedDigits Bs e V T` (node: `exists_child` and
   `digit_of_mem_child`; leaf: `psi` is the leaf).
5. `Enumeration/FilterTree.lean` (~120): `explore'_sound` and `rootLeaves'_sound`, with the same
   statements as `explore_sound` and `rootLeaves_sound`.
6. Downstream (~300 to 400, copies): `checkTarget'_elim`, `checkTarget'_of_checkTargets'`,
   `Ranges`; for f > 1, `card_le_count_of_twist` (60 lines) and `classBound_of_checkTargets`
   (25) give `ClassBound`; `isCompleteClass_rel` and the rest are then reused **[read]**. For
   f = 1 `class_sound`, `complete`, `complete_tot`, `isCompleteClass_tot` take `checkTargets
   (natBase …)`: add one interface `NatClassBound` like `ClassBound`, prove the f = 1 chain once
   from it (~200), and let both checkers produce it. `Split.lean` is specific to `explore`; a
   split version is a separate item (400 to 500), not needed for the first milestone.

## 3. Shape of the new checker (chosen to make the proof easy)

- `explore'` is `explore` with one change: under `collect`, `γ` goes to `child` only if
  `keep γ`, and otherwise gives `some []`. The empty and leaf tests stay as they are.
- `keep γ := (allowedDigits Bs e V T).contains (Bs.digit (predCode … γ) (V / e))` when
  `2 ≤ c ∧ V < e * c`, otherwise `true`. This is the fallback for `V = e c`. `T` is the parent's
  lookup, which is already computed.
- `allowedDigits`: for `node _ cs` the `d` with `cs[d]` not empty, once per node (a `getD` per
  `γ` costs about q² list steps per node); for `leaf _ _ ψ`, `[digit Bs e ψ V]`; else `[]`.
- `selTerms` once per node; a `γ` then costs a few products and one digit, against about
  `2 e³ + (c + 1) e²` products for a child.
- No residue polynomial is solved, and the shape of its support is never assumed: `z(γ)` is
  evaluated for every `γ` (the "evaluate on all q inputs" option of `Nov26.md` §7). So no
  fallback is needed for unusual supports. Solving `A(γ) = d` over a coset would need the
  additivity (Frobenius) in the residue field, which `Base.Model` does not describe. Defer it.
- The checker works for `native_decide`: plain recursion on `Nat` and lists.

## 4. Scratch attempt [Lean]

File: `/tmp/claude-1000/-home-janeshi-Desktop-PadicFields/2138b688-67bf-497f-8d1e-60b17e715cf3/
scratchpad/plan/DigitLemma.lean`, 375 lines, `import Enumeration.Valuation`. It checks with **no
`sorry`**; `#print axioms` lists only `propext, Classical.choice, Quot.sound`. Contents:
(A) `le_addVal_aeval_sub`: the change of `χ(β)` under a move of valuation `≥ M`. (B)
`addVal_pow_add_coeff_zero`: `v(χ(π')) > e` gives `v(π'^e + χ_0) > e`. (P) `le_addVal_pow_sub`:
replacing `π'^(e k)` by `(-χ_0)^k` costs one valuation. (R) reading off a coefficient. (D)
`le_addVal_aeval_sub_term`: modulo `π'^(H+1)`, `χ(β) ≡ (χ_i - ψ_i) β^i`. The main theorem
`coeff_congr`, over abstract `A, B` with `IsRamified A B e`, is:

```lean
theorem coeff_congr (hram : IsRamified A B e) (he : e ≠ 0) (hπ : addVal B π' = 1) (hm : 1 ≤ m)
    (γ : A) (hβ : ((m + 2 : ℕ) : ℕ∞) ≤
      addVal B (β - (π' + algebraMap A B γ * π' ^ (m + 1))))
    (hχ : χ.Monic) (hψ : ψ.Monic) (hχd : χ.natDegree = e) (hψd : ψ.natDegree = e)
    (hroot : aeval β ψ = 0) (hi : i < e)
    (h0 : ((e * a + i + 1 : ℕ) : ℕ∞) ≤ addVal B (aeval π' χ))
    (hχ0 : ((e + 1 : ℕ) : ℕ∞) ≤ addVal B (π' ^ e + algebraMap A B (χ.coeff 0)))
    (sel : ℕ → ℕ → Prop) [DecidableRel sel] (vv : ℕ → ℕ → ℕ)
    (hw : ∀ r j, 1 ≤ j → j ≤ r →
      (e * a + i : ℕ) ≤ e * v(C(r,j) χ_r) + (r - j) + (m + 1) j)
    (hsel : ∀ r j, 1 ≤ j → j ≤ r → sel r j →
      e * vv r j + r + m * j = e * a + i ∧ vv r j ≤ v(C(r,j) χ_r))
    (hnsel : ∀ r j, 1 ≤ j → j ≤ r → ¬ sel r j →
      (e * a + i + 1 : ℕ) ≤ (the same weight)) :
    ((a + 1 : ℕ) : ℕ∞) ≤ addVal A (χ.coeff i - ψ.coeff i - ∑ j ∈ range (e + 1),
      ∑ k ∈ range (e + 1), if 1 ≤ j ∧ sel (k + j) j then
        C(k + j, j) * χ.coeff (k + j) * (-χ.coeff 0) ^ (a - vv (k + j) j) * γ ^ j else 0)
```

(Weights abbreviated; in full in the file, as in `le_addVal_aeval_of_close`.) This is the
formula of `Nov26.md` §7: `-χ_0 = p η`, so `d (-χ_0)^(a-v) = (d/p^v) p^a η^(a-v)`.

## 5. Effort, risks, first milestone

Effort **[expected]**: about 1,200 to 1,400 new lines, plus about 450 for a split version: 2 to
4 sessions for items 1 to 5, 1 to 2 for the copies. No data file imports the new files.

Risks: (1) the code-to-`Finset` bookkeeping for `selTerms` (moderate; `levelBound_le_term`
shows the pattern); (2) `wf_descend` (small); (3) the amount of downstream copying, mostly for
f = 1 and `Split` (mechanical, large); (4) the kernel cost of the filter itself is not measured
(q evaluations per node); if `V = e c` at many nodes the fallback prunes nothing there.
`checkTarget'` should pass wherever `checkTarget` did **[expected]**: the new leaf count is at
most the old (`= w`) and at least the number of roots (`= w`), but this is not proved.

**First milestone (small, checkable):** items 2 and 3 only, ending with
`digit_of_root_in_child`, about 550 lines. Add an `#eval` on one stored node of (17, 17) class
(17, 1) and one of (22, 2) class (2, 11): the `γ` kept by `allowedDigits`/`predCode` should be
the survivors of `Nov26.md` §8. The checker and class theorems stay untouched; G4–G6 unchanged.
