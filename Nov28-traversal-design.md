# Design note: the new traversal (rule S now, C and U later)

28 November 2026. Step 2 of `Nov26.md` §17, for review by Codex. **Status: IN PROGRESS; a
proposal.** No file of the library was changed; nothing was built or committed.

*Later the same day:* the part for rule S was implemented and (17, 17) class (17, 1) was checked
by the kernel. `Nov26.md` §21 records what was built and where it differs from this note; §22
records the pieces (option (b) below, made general: `Enumeration/TraversalCut.lean`). This note
is kept as it was written.

The rule of the project stands: G4–G6 may not be added to, split, renamed, weakened or replaced
without the user's explicit approval; partial work stays IN PROGRESS; GPT reviews before
COMPLETE; the user handles commits. The accepted 1,058-pair enumeration is a completed
milestone and is not changed by this note.

Tags: **[Lean]** elaborated or run by `lake env lean` (with `sorry`, scratch only); **[read]**
read in the code; **[measured]** `Nov26.md` §18–19; **[expected]** not checked. Scratch, in
`SCR/design/` (`SCR` is the scratchpad): `Statements.lean` (every statement in full, 459
lines, 32 s), `Traversal.lean`, `TestQ7.lean`, `TestQ17.lean`, `deps.py`.

## 1. The new traversal

New file `Enumeration/Traversal.lean`, importing only `Enumeration.Checker` (no Mathlib).
`levelBound2` is that of `Nov26-step1a-traversal.lean.txt`: one pass gives `(W₁, W₂)`, the
minima of the `rowBound` terms with `j = 1` and with `j ≥ 2`, capped at `e c`. S is built in;
C and U are *values* of two fields of `Rules`. **[Lean]**

```lean
structure Rules (σ : Type) where
  useS : Bool                                   -- the leaf of rule S
  kids : Nat → List σ → Nat → Trie σ → List σ   -- (m, χ, V, T) ↦ residues γ to expand (rule C)
  firsts : List σ → List σ                      -- φ ↦ unit multiples δ to start from (rule U)
def Rules.sOnly (Bs : Base σ) : Rules σ :=
  { useS := true, kids := fun _ _ _ _ => Bs.reps, firsts := fun _ => Bs.reps.tail }
def Rules.none (Bs : Base σ) : Rules σ := { Rules.sOnly Bs with useS := false }
def exploreR (Bs : Base σ) (c e : Nat) (rows : List (List Nat)) (trie : Trie σ) (R : Rules σ)
    (self : Nat) : Nat → Nat → List σ → Option (List Nat)
  | 0, _, _ => none
  | fuel + 1, m, chi =>
    let W := levelBound2 Bs c e m rows chi
    let V := min W.1 W.2
    let T := trie.lookup Bs c e V chi
    if T.isEmpty then some []
    else if ((R.useS && W.1 < W.2 && W.1 < e * c) || T.maxD < m + 1) &&
        (T.isOnly self || e * c ≤ V) then some (T.indices (e * c + 1))
    else collect (fun gamma => match child Bs c e chi m gamma with
        | none => none
        | some chi' => exploreR Bs c e rows trie R self fuel (m + 1) chi') (R.kids m chi V T)
def rootLeavesR (Bs : Base σ) (c e fuel : Nat) (trie : Trie σ) (R : Rules σ) (self : Nat)
    (phi : List σ) : Option (List Nat) :=
  collect (fun delta => exploreR Bs c e (pascalRows e [1]) trie R self fuel 1
    (scalePoly Bs.ops e delta 0 phi)) (R.firsts phi)
```
`checkTargetBy` and `checkTargetsBy` take `leaves : Nat → List σ → Option (List Nat)`. They are
`checkTarget` and `checkTargets` with `rootLeaves … trie` replaced by `leaves`.

**The rule as an argument works**, with two changes to the suggested
`keep : Nat → List σ → Trie σ → σ → Bool`. First, `kids` also gets `V`, which the node has
already computed. Second, it returns the *list* of residues to expand: `keep` is the case
`Bs.reps.filter (keep m chi V T)`, and a table that yields the δ directly (U2) also fits. Its
soundness is then a covering condition (§2), about 20 lines more **[expected]**.

**Stability.** An S-alone class depends only on `Traversal.lean` and `Rules.sOnly`; C
(`kidsC`, `Rules.sc`) and U (`firstsU`) come in new files, so no built class is rebuilt
**[read]**. Limit: the three fields are fixed; a rule of another kind needs a new traversal.
`useS` exists so that `Rules.none` is the old checker (`exploreR_none`); every class would use S
(about 1 % where useless **[measured]**). *Separate functions per rule set* need a soundness
proof each (~200 lines) and new definitions per combination, only to avoid closures, which
have no measured cost. **Recommendation: one traversal with `Rules`.**

**Checks [Lean].** In the interpreter, on (7, 7) class (7, 1) (all 49 fields) and on (17, 17)
class (17, 1) (fields 0 and 32), `Rules.none` and `Rules.sOnly` give the leaf lists of
`rootLeaves`. `checkTargetsBy … Rules.sOnly` is `true` on all of (7, 7) and on all 289 fields of
(17, 17) (143 s). `decide +kernel` passes on whole fields 0 and 12 of (7, 7), which today are
in pieces (14 s, 0.8 GB). `checkTargets_eq_by : checkTargets … t ws = checkTargetsBy (rootLeaves
Bs c e fuel trie) twists listed t ws` is *proved* (3 lines; `rfl` on data hits the recursion limit).

## 2. The statements (all elaborate with `sorry` **[Lean]**; sizes **[expected]**)

The blocks below abbreviate (`[...]`, `…`, `τ`). The full forms that elaborate are in
`Statements.lean`.

**Code facts, `TraversalSpec.lean` (~180 lines, no fields):** `min_levelBound2 : min W.1 W.2 =
levelBound …` (40); `levelBound2_fst_le_term`, `levelBound2_snd_le_term` (copies of
`levelBound_le_term`, 50); `exists_levelBound2_fst_eq` (`W₁ < e c` is attained, 20);
`exploreR_none` (25); `checkTargetBy_elim`, `checkTargetBy_of_checkTargetsBy`,
`checkTargetsBy_of_allIn` (copied from `Target`/`Split`, 60).

**Rule S, `RuleS.lean` (~300).** The reviewer asked for the bound for each candidate with a
root in the region. Such a candidate agrees with χ at the level `W₁`. The core merges S1 and
S2 over abstract `A`, `B`. Here `τ(i, j) := e·v(C(i,j) χ_i) + (i − j) + (m + 1) j` uses true
valuations, in `ℕ∞`.
```lean
theorem eq_of_roots_of_linear_dominant (hram : IsRamified A B e) (he : e ≠ 0) (hπ : addVal B π' = 1)
    (hm : 1 ≤ m) (hχ : χ.Monic) (hψ : ψ.Monic) (hχd : χ.natDegree = e) (hψd : ψ.natDegree = e)
    (hW : W₁ < W₂) (h1 : ∀ i, 1 ≤ i → i ≤ e → W₁ ≤ τ(i, 1)) (h1' : ∃ i, 1 ≤ i ∧ i ≤ e ∧ W₁ = τ(i, 1))
    (h2 : ∀ i j, 2 ≤ j → j ≤ i → i ≤ e → W₂ ≤ τ(i, j))
    (hagree : ∀ k < e, (W₁ : ℕ∞) ≤ e * addVal A (χ.coeff k - ψ.coeff k) + k)
    (hβ : m + 1 ≤ addVal B (β - π')) (hβ' : m + 1 ≤ addVal B (β' - π'))
    (hr : aeval β ψ = 0) (hr' : aeval β' ψ = 0) : β = β'
```
Proof by hand (~200 lines). Let `s = v(β' − β)` and split `ψ = χ + (ψ − χ)` in the Taylor
expansion of `le_addVal_aeval_of_close`. The `j = 1` part of χ has valuation exactly
`W₁ + s − m − 1`, because its terms are distinct modulo e (`addVal_aeval_eq`). The `j ≥ 2` parts
have valuation at least `W₂ + j(s − m − 1)`, and the parts of `ψ − χ` at least `W₁ + j(s − 1)`,
which is larger as `m ≥ 1`. The node lemma (~100 lines) works on codes:
```lean
theorem card_rootsNear_le_one_of_S (hs : Setting Bs p c e A B ι) (hok : polyOK Bs c e psi = true)
    (hchi : okL (fun a => Bs.ok a = true) e chi) (hπ : addVal B π' = 1) (hm : 1 ≤ m)
    (hinv : (p : B) ^ c ∣ π' ^ e + evalL (fun a => algebraMap A B (ι a)) π' chi)
    (h12 : (levelBound2 Bs c e m (pascalRows e [1]) chi).1 < (levelBound2 …).2)
    (h1c : (levelBound2 Bs c e m (pascalRows e [1]) chi).1 < e * c) : (rootsNear ι psi π' m).card ≤ 1
```
It uses `levelBound_sound` and `le_coeff_sub_of_root` for `hagree` (with `V = W₁`),
`vp_le_of_dvd` and `nsmul_dvd` for `h1` and `h2`, and `vp_eq_of_dvd` for `h1'` (`W₁ < e c` forces
`vp < c` at the minimum). At the precision cap S does not fire; `T.isOnly self || e c ≤ V`
stays; S3 is not used.

**The rules as hypotheses, `TraversalTree.lean` (~200).**
```lean
def KidsSound (Bs) (p c e) (trie) (listed) (kids : ℕ → List σ → ℕ → Trie σ → List σ) : Prop :=
  (∀ m chi V T γ, γ ∈ kids m chi V T → γ ∈ Bs.reps) ∧
  ∀ (A B : Type) [...] ι, Setting Bs p c e A B ι → ∀ m chi π', 1 ≤ m → okL … e chi → addVal B π' = 1 →
    (p : B) ^ c ∣ π' ^ e + evalL … π' chi → ∀ γ ∈ Bs.reps, γ ∉ kids m chi V T →  -- V, T: levelBound, lookup
    ∀ j < listed.length, rootsNear ι (listed.getD j []) (π' + algebraMap A B (ι γ) * π' ^ (m + 1)) (m + 1) = ∅
def FirstsSound … firsts : Prop :=  -- δ ∈ firsts φ → δ ∈ Bs.reps.tail; and for a root π₀ of φ mod p ^ c:
  ∀ δ ∈ Bs.reps.tail, δ ∉ firsts phi → ∀ j < listed.length, rootsNear ι (listed.getD j []) (ι δ * π₀) 1 = ∅
def Rules.Sound … R := KidsSound … R.kids ∧ FirstsSound … R.firsts
```
`Rules.sOnly_sound` takes 10 lines. `exploreR_sound (hs) (hlisted) (htrie) (hR : R.Sound …)
self` has the conclusion of `explore_sound`. It copies that proof and adds the S leaf (by
`card_rootsNear_le_one_of_S`) and the covering (130). `rootLeavesR_sound` has the conclusion
of `rootLeaves_sound`, by `card_le_sum_of_subset`, `scale_inv` and `addVal_rep` (50).

**One interface for every leaf function, `TraversalNat.lean`.** **[Lean]**
```lean
def LeafSound (Bs) (p c e) (listed) (leaves : ℕ → List σ → Option (List ℕ)) : Prop :=
  ∀ (A B : Type) [...] ι, Setting Bs p c e A B ι → ∀ self phi (π₀ : B), okL … e phi → addVal B π₀ = 1 →
    (p : B) ^ c ∣ π₀ ^ e + evalL … π₀ phi → ∀ L, leaves self phi = some L →
    ∀ j < listed.length, (allRoots ι B (listed.getD j [])).card ≤ L.count j
def NatClassBound (p) [Fact p.Prime] (c e) (listed : List (List ℕ)) (ws : List ℕ) : Prop :=
  ∀ t < listed.length, ∀ (B : Type) [...] [Algebra 𝒪[ℚ_[p]] B], Setting (natBase p c) p c e 𝒪[ℚ_[p]] B (natι p) →
    ∀ π₀ : B, aeval π₀ (monicPoly (natι p) (listed.getD t [])) = 0 →
    (allRoots (natι p) B (listed.getD t [])).card ≤ ws.getD t 0 ∧
    ∀ j < listed.length, j ≠ t → allRoots (natι p) B (listed.getD j []) = ∅
```
`NatClassBound` is for f = 1 what `ClassBound` is for f > 1: the conclusion of
`checkTarget_sound_id` in the setting of `exists_setting` **[read]**.

| statement | from | uses | lines |
|---|---|---|---|
| `leafSound_rootLeaves`, `leafSound_rootLeavesR` | `hlisted`, `htrie` (`R.Sound`) | `rootLeaves_sound`, `rootLeavesR_sound` | 20 |
| `natClassBound_of_checkTargetsBy` | `classOK`, `LeafSound F`, `checkTargetsBy F [id] listed 0 ws` | `checkTargetBy_elim`, as `checkTarget_sound_id` | 45 |
| `natClassBound_of_checkTargets` (old checker, optional) | `classOK`, `trieOK`, `checkTargets` | `checkTarget_sound_id` | 15 |
| `class_sound_nb`, `complete_nb`, `complete_sigma_nb` | `classOK`, `NatClassBound` | copies of `class_sound` (with `w_le_of_checkTarget`, `isEmpty_algEquiv_of_checkTarget`), `complete`, `complete_sigma` | 160 |
| `complete_tot_nb`, `isCompleteClass_tot_nb` | same | copies | 60 |
| `isCompleteList_prime_nb` | same, `hn hirr hnu` | copy of PrimeDegree's `Prime` section | 100 |
| `classBound_of_checkTargetsBy` (f > 1, `TraversalRel.lean`) | `conjOK`, `classOK`, `LeafSound F`, `checkTargetsBy F (conjs.map twist) …` | copy of `card_le_count_of_twist` with `LeafSound` for `rootLeaves_sound` (its one use, l. 395) **[read]** | 95 |

**Reused unchanged:** for f > 1 all after `ClassBound` (`isCompleteClass_rel`, `relClass_sound`,
`relComplete`); for both `exists_setting`, `finrank_adjoin`, `isTotallyRamified_adjoin`, the
mass part of `complete`, `isCompletePair_of_classes`, `Statement.lean`.

**New versions (f = 1 only)** of each theorem taking `checkTargets (natBase …)`: `class_sound`,
`complete`, `complete_sigma`, `complete_tot`, `isCompleteClass_tot`, `finrank_adjoin_prime`,
`index_eq_of_adjoin_eq`, `complete_prime`, `isCompleteList_prime`. The old checker reaches
them through `natClassBound_of_checkTargets`. Typechecked **[Lean]**: `checkTargetsBy
(rootLeavesR … Rules.sOnly) ⇒ NatClassBound`, and `… ⇒ ClassBound ⇒ IsCompleteClass`.

**Why copies.** A refactor of `Fields`, `Complete`, `PrimeDegree`, `CompositeDegree` and
`RelIso` through the bounds would rebuild 137 modules, including 58 class top files and 8
native pair files (not their `Check`/`Part`; §4). The copies rebuild nothing.

## 3. Pieces or whole fields

No `Split` is needed: with S no (17, 17) tree is deeper than 2 and a field takes ≤ 21 s. Each of
the 49 expanding nodes has 16 costly children (784 / 49); such a check peaks at 6.1 GB, and C
does not lower it (field 32: 21.0 s, 6.1 GB with C and S) **[measured]**.

| option | definitions | proof | effect |
|---|---|---|---|
| (a) one check per field, Lake `-j2` | none | none | ≤ 6.1 GB a check; 15 GB machine **[expected]** |
| (b) one check per child of the expanding node | depth-one plan: δ, χ of the node, claimed leaves per γ (untrusted) | unfold `exploreR` once, `collect` over children: 150–250 | ~1.3 s, well under 6 GB **[expected]** |
| (c) general `Split` for `exploreR` | as `SplitChecker` | 400–500 (proof plan) | deep trees (p = 2), not (17, 17) |

**Recommendation:** (a) for (17, 17); (b) above about twice this memory; (c) for deep trees.

## 4. A class file and the generators

There are no per-case proofs. For (17, 17) class (17, 1):
- **`Enumeration/Cases/Q17E17/Check.lean`** imports only `Enumeration.Traversal`. It holds
  `listed`, `ws`, a literal `trie` (`--literal-trie`: `mkTrie` would be recomputed at each use
  **[expected]**), `classOK_listed` and `trieOK_listed` by `decide +kernel`,
  `def leaves := rootLeavesR (natBase 17 6) 6 17 152 trie (Rules.sOnly (natBase 17 6))` and
  `def fieldOK (t : Nat) := checkTargetsBy leaves [id] listed t [ws.getD t 0]`.
- **`Part1.lean`, …**: one `theorem field_t : fieldOK t = true := by decide +kernel` per field.
- **`Enumeration/Cases/Q17E17.lean`** holds `check`, from
  `checkTargetsBy_of_allIn (n := 289) (by decide +kernel) (.join …)`, and
  `bound := natClassBound_of_checkTargetsBy classOK_listed (leafSound_rootLeavesR
  (classOK_polyOK classOK_listed ·) trieOK_listed (Rules.sOnly_sound …)) check`. Then
  `sound := class_sound_nb classOK_listed bound …` and
  `complete := complete_sigma_nb classOK_listed bound …`, statements unchanged. f > 1: the
  same with `conjs.map (twist …)` and `bound : ClassBound`.

**Generators** get one planned switch. `gen_case.py` and `gen_rel.py` get `--traversal s`
(later `sc`), with ranges of fields and no `SplitPlan`. `gen_pairs.py` already emits
`isCompleteClass_rel … cls.bound` for f > 1 **[read]**. For an f = 1 class with `bound` it
emits `isCompleteClass_tot_nb a cls.classOK_listed cls.bound` and
`isCompleteList_prime_nb … cls.bound`, and drops `17:17` from its native list.

**Moving (17, 17) to the kernel table** is the user's later decision. Phase 1 builds the class
alone; nothing imports it. Phase 2 edits `Enumeration/Pairs/Q17.lean` (`deg17` …
`completeList17`, the row in `n` order), `Enumeration/Pairs.lean` (`listTable`, counts),
`Enumeration/Coverage.lean` (`nativePairs`) and `EnumerationNative/Pairs.lean` (Q17's import,
rows, `nativeListTable` entry). It deletes `EnumerationNative/Pairs/Q17.lean` and
`EnumerationNative/Cases/Q17E17{.lean,/}`, whose namespace `Enumeration.Q17E17` would clash.
`irred17` (degree-17 unramified class) is a kernel check but lives in
`EnumerationNative/Unram/Q17*` **[read]**; `Enumeration` may not import `EnumerationNative`,
so it moves under `Enumeration/Unram/`.

**What is rebuilt [Lean]** (`deps.py`, the imports of 916 modules). Phase 1: nothing existing.
Phase 2: `Enumeration.Pairs.Q17`, `Enumeration.Pairs`, `Enumeration.Coverage`,
`EnumerationNative.Pairs`; no class. All 350 `Check`/`Part` files of `Cases` (kernel and
native) import only `Checker`, `Rows`, `SplitChecker`, none of which changes.

## 5. Rule C on top

`kidsC Bs c e m chi V T` is the rule of the proof plan, as timed in
`Nov26-step1b-traversal.lean.txt`: if `2 ≤ c && V < e * c`, the `g` of `Bs.reps` with
`(allowedDigits Bs e V T).contains (Bs.digit (predCodeT Bs (selTerms …) (chi.getD (V % e) 0) g) (V / e))`,
otherwise `Bs.reps`. Then `Rules.sc := { Rules.sOnly Bs with kids := kidsC Bs c e }`.

Hypothesis: `kidsC_sound (hlisted) (htrie) : KidsSound Bs p c e trie listed (kidsC Bs c e)`
(then `Rules.sc_sound`, 2 lines). `digit_of_root_in_child` and `mem_allowedDigits` (a listed
`j` under `T` has its level-`V` digit allowed) elaborate against these definitions **[Lean]**.

| proof-plan file | here | lines |
|---|---|---|
| FilterChecker | `RuleC.lean`, code: `selTerms`, `predCode`, `allowedDigits`, `kidsC`, `Rules.sc` | 70 |
| DigitRing | `DigitRing.lean`, as planned | 350 |
| FilterSpec | `RuleCSpec.lean`, to `digit_of_root_in_child` | 200 |
| FilterTrie | `RuleCTrie.lean`: `wf_descend`, `mem_allowedDigits` | 80 |
| FilterTree (120) | `kidsC_sound` only; `exploreR_sound` exists | 60 |
| downstream copies (300–400) | none: done once, for S | 0 |

U later: `firstsU1` (a filter) or a checked table (U2), with `FirstsSound`, ~100 lines.

## 6. Sizes and order **[expected]**

| file | holds | lines | depends on |
|---|---|---|---|
| `Traversal.lean` | §1 | 90 | `Checker` |
| `TraversalSpec.lean` | code facts | 180 | `Traversal`, `Spec`, `Split` (`AllIn`) |
| `RuleS.lean` | core, node lemma | 300 | `Traversal`, `Sound`, `Tree` |
| `TraversalTree.lean` | `KidsSound`, `FirstsSound`, soundness | 200 | `RuleS` |
| `TraversalNat.lean` | `LeafSound`, `NatClassBound`, f = 1 chain | 400 | `TraversalTree`, `CompositeDegree` |
| `TraversalRel.lean` | `classBound_of_checkTargetsBy` | 100 | `TraversalNat`, `RelIso` |
| generators | `--traversal` | ~150 Python | |
| **S alone, (17, 17) end to end** | all but `TraversalRel` | **~1,170** | kernel ~20–25 min (Nov26 §18) |
| **adding C** | §5 | **~760** | |

Order: the five files in table order; Codex review; (17, 17) class (17, 1); phase 2 (user); C.

## 7. Risks and questions for the reviewer

1. Only `checkTargets_eq_by` is proved; S is proved by hand. Is the merged core the right
   form, and are `m ≥ 1`, `W₁ < W₂`, `W₁ < e c` enough? (By hand: yes.)
2. The `Sound` predicates quantify over `A B : Type`; all current settings are in `Type` **[read]**.
3. The per-node data of `kidsC` sits under the filter's lambda. Unless the kernel caches it,
   it is recomputed for each γ. That pattern measured 49.1 s on (7, 7) **[measured]**, not on e = 17.
4. About 400 lines of f = 1 copies, or a refactor that re-elaborates 58 top files (no `Part`
   rerun)?
5. 6.1 GB a check: is (a) with `-j2` enough, or should (b) come first?
6. Phase 2 deletes native files and moves `irred17`; it needs the user's approval.
7. A native class on `exploreR` needs `+Enumeration.Traversal:dynlib`. Changing the
   precompiled libraries makes Lake recheck (`nov-24-native-design.md`).
