import Enumeration.TraversalCut
import Enumeration.Spec
import Enumeration.Split

/-!
# Facts about the code of the traversal with rules

Statements about `Enumeration/Traversal.lean` as code, with no fields:

* `min_levelBound2`: the level bound is the smaller of `W₁` and `W₂`, the two components of
  `levelBound2`; `levelBound2_snd_le_term`: `W₂` is at most each term with `j ≥ 2`;
  `exists_levelBound2_fst_eq`: below the precision, `W₁` is one of the terms with `j = 1`;
* `exploreR_none`: with no rule, the traversal is `explore`;
* `checkTargets_eq_by`, `checkTargetBy_elim`, `checkTargetBy_of_checkTargetsBy`,
  `checkTargetsBy_of_allIn`: the check of a field and of a class, for any leaf function;
* `good_of_pieceR`, `checkTargetsBy_of_cut`: the pieces of a cut
  (`Enumeration/TraversalCut.lean`) give the check of the field.
-/

namespace Enumeration

variable {σ : Type}

section Bounds

variable (Bs : Base σ)

theorem min_rowBound2 (e m i : ℕ) (a : σ) : ∀ (bs : List ℕ) (j w1 w2 : ℕ),
    min (rowBound2 Bs e m i a j bs w1 w2).1 (rowBound2 Bs e m i a j bs w1 w2).2 =
      rowBound Bs e m i a j bs (min w1 w2)
  | [], _, _, _ => rfl
  | b :: bs, j, w1, w2 => by
    rw [rowBound2, rowBound]
    split_ifs
    · rw [min_rowBound2 e m i a bs, min_right_comm]
    · rw [min_rowBound2 e m i a bs, min_assoc]

theorem min_levelBound2Aux (e m : ℕ) : ∀ (as : List σ) (rs : List (List ℕ)) (i w1 w2 : ℕ),
    min (levelBound2Aux Bs e m i as rs w1 w2).1 (levelBound2Aux Bs e m i as rs w1 w2).2 =
      levelBoundAux Bs e m i as rs (min w1 w2)
  | [], _, _, _, _ => by simp [levelBound2Aux, levelBoundAux]
  | _ :: _, [], _, _, _ => by simp [levelBound2Aux, levelBoundAux]
  | a :: as, r :: rs, i, w1, w2 => by
    rw [levelBound2Aux, levelBoundAux, min_levelBound2Aux e m as rs, min_rowBound2]

theorem rowBound2_snd_le_acc (e m i : ℕ) (a : σ) : ∀ (bs : List ℕ) (j w1 w2 : ℕ),
    (rowBound2 Bs e m i a j bs w1 w2).2 ≤ w2
  | [], _, _, _ => le_rfl
  | b :: bs, j, w1, w2 => by
    rw [rowBound2]
    split_ifs
    · exact rowBound2_snd_le_acc e m i a bs (j + 1) _ _
    · exact (rowBound2_snd_le_acc e m i a bs (j + 1) _ _).trans (min_le_left _ _)

theorem rowBound2_snd_le_term (e m i : ℕ) (a : σ) :
    ∀ (bs : List ℕ) (j w1 w2 k : ℕ), k < bs.length → j + k ≠ 1 →
      (rowBound2 Bs e m i a j bs w1 w2).2 ≤
        e * Bs.vp (Bs.ops.nsmul (bs.getD k 0) a) + (i - (j + k)) + (m + 1) * (j + k)
  | b :: bs, j, w1, w2, 0, _, hj => by
    rw [rowBound2]
    simp only [List.getD_cons_zero, Nat.add_zero, beq_iff_eq]
    split_ifs with h
    · exact absurd h (by simpa using hj)
    · exact (rowBound2_snd_le_acc Bs e m i a bs (j + 1) _ _).trans (min_le_right _ _)
  | b :: bs, j, w1, w2, k + 1, hk, hj => by
    have hjk : j + (k + 1) = j + 1 + k := by omega
    rw [rowBound2, hjk, List.getD_cons_succ]
    split_ifs
    · exact rowBound2_snd_le_term e m i a bs (j + 1) _ _ k (by simpa using hk) (by omega)
    · exact rowBound2_snd_le_term e m i a bs (j + 1) _ _ k (by simpa using hk) (by omega)

theorem levelBound2Aux_snd_le_acc (e m : ℕ) : ∀ (as : List σ) (rs : List (List ℕ)) (i w1 w2 : ℕ),
    (levelBound2Aux Bs e m i as rs w1 w2).2 ≤ w2
  | [], _, _, _, _ => by simp [levelBound2Aux]
  | _ :: _, [], _, _, _ => by simp [levelBound2Aux]
  | a :: as, r :: rs, i, w1, w2 => by
    rw [levelBound2Aux]
    exact (levelBound2Aux_snd_le_acc e m as rs (i + 1) _ _).trans
      (rowBound2_snd_le_acc Bs e m i a r.tail 1 w1 w2)

theorem levelBound2Aux_snd_le_term (e m : ℕ) (d : σ) :
    ∀ (as : List σ) (rs : List (List ℕ)) (i₀ w1 w2 k j : ℕ), k < as.length → k < rs.length →
      j < (rs.getD k []).tail.length → j ≠ 0 →
      (levelBound2Aux Bs e m i₀ as rs w1 w2).2 ≤
        e * Bs.vp (Bs.ops.nsmul ((rs.getD k []).tail.getD j 0) (as.getD k d)) +
          (i₀ + k - (1 + j)) + (m + 1) * (1 + j)
  | a :: as, r :: rs, i₀, w1, w2, 0, j, _, _, hj, hj0 => by
    rw [levelBound2Aux]
    have h := rowBound2_snd_le_term Bs e m i₀ a r.tail 1 w1 w2 j (by simpa using hj) (by omega)
    simpa using (levelBound2Aux_snd_le_acc Bs e m as rs (i₀ + 1) _ _).trans h
  | a :: as, r :: rs, i₀, w1, w2, k + 1, j, hk, hk', hj, hj0 => by
    rw [levelBound2Aux]
    have h := levelBound2Aux_snd_le_term e m d as rs (i₀ + 1)
      (rowBound2 Bs e m i₀ a 1 r.tail w1 w2).1 (rowBound2 Bs e m i₀ a 1 r.tail w1 w2).2 k j
      (by simpa using hk) (by simpa using hk') (by simpa using hj) hj0
    have hik : i₀ + 1 + k = i₀ + (k + 1) := by omega
    rw [hik] at h
    simpa using h

theorem rowBound2_fst_eq (e m i : ℕ) (a : σ) : ∀ (bs : List ℕ) (j w1 w2 : ℕ),
    (rowBound2 Bs e m i a j bs w1 w2).1 = w1 ∨ ∃ k < bs.length, j + k = 1 ∧
      (rowBound2 Bs e m i a j bs w1 w2).1 =
        e * Bs.vp (Bs.ops.nsmul (bs.getD k 0) a) + (i - (j + k)) + (m + 1) * (j + k)
  | [], _, _, _ => Or.inl rfl
  | b :: bs, j, w1, w2 => by
    rw [rowBound2]
    split_ifs with hj
    · have hj : j = 1 := by simpa using hj
      rcases rowBound2_fst_eq e m i a bs (j + 1) (min w1
          (e * Bs.vp (Bs.ops.nsmul b a) + (i - j) + (m + 1) * j)) w2 with h | ⟨k, -, hk, -⟩
      · rw [h]
        rcases min_choice w1 (e * Bs.vp (Bs.ops.nsmul b a) + (i - j) + (m + 1) * j) with h' | h'
        · exact Or.inl h'
        · exact Or.inr ⟨0, by simp, by omega, by simpa using h'⟩
      · omega
    · rcases rowBound2_fst_eq e m i a bs (j + 1) w1 _ with h | ⟨k, hk, hjk, h⟩
      · exact Or.inl h
      · refine Or.inr ⟨k + 1, by simpa using hk, by omega, ?_⟩
        have hjk' : j + (k + 1) = j + 1 + k := by omega
        rw [h, hjk']
        simp

theorem levelBound2Aux_fst_eq (e m : ℕ) (d : σ) :
    ∀ (as : List σ) (rs : List (List ℕ)) (i₀ w1 w2 : ℕ),
      (levelBound2Aux Bs e m i₀ as rs w1 w2).1 = w1 ∨
        ∃ k < as.length, k < rs.length ∧ 0 < (rs.getD k []).tail.length ∧
          (levelBound2Aux Bs e m i₀ as rs w1 w2).1 =
            e * Bs.vp (Bs.ops.nsmul ((rs.getD k []).tail.getD 0 0) (as.getD k d)) +
              (i₀ + k - 1) + (m + 1)
  | [], _, _, _, _ => by simp [levelBound2Aux]
  | _ :: _, [], _, _, _ => by simp [levelBound2Aux]
  | a :: as, r :: rs, i₀, w1, w2 => by
    rw [levelBound2Aux]
    rcases levelBound2Aux_fst_eq e m d as rs (i₀ + 1) _ _ with h | ⟨k, hk, hk', hl, h⟩
    · rw [h]
      rcases rowBound2_fst_eq Bs e m i₀ a r.tail 1 w1 w2 with h' | ⟨k, hk, hk1, h'⟩
      · exact Or.inl h'
      · obtain rfl : k = 0 := by omega
        exact Or.inr ⟨0, by simp, by simp, by simpa using hk, by simpa using h'⟩
    · refine Or.inr ⟨k + 1, by simpa using hk, by simpa using hk', by simpa using hl, ?_⟩
      have hik : i₀ + 1 + k = i₀ + (k + 1) := by omega
      rw [h, hik]
      simp

end Bounds

/-- `levelBound` is the smaller of the two components of `levelBound2`. -/
theorem min_levelBound2 (Bs : Base σ) (c e m : ℕ) (rows : List (List ℕ)) (chi : List σ) :
    min (levelBound2 Bs c e m rows chi).1 (levelBound2 Bs c e m rows chi).2 =
      levelBound Bs c e m rows chi := by
  rw [levelBound2, levelBound, min_levelBound2Aux, min_self]

/-- `W₂` is at most each term with `j ≥ 2`. -/
theorem levelBound2_snd_le_term {Bs : Base σ} {c e m : ℕ} {rows : List (List ℕ)}
    (hrows : IsPascal rows e) {chi : List σ} (hlen : chi.length = e) {i j : ℕ} (hj : 2 ≤ j)
    (hji : j ≤ i) (hi : i ≤ e) :
    (levelBound2 Bs c e m rows chi).2 ≤
      e * Bs.vp (Bs.ops.nsmul (i.choose j) ((chi ++ [Bs.ops.one]).getD i Bs.ops.zero)) +
        (i - j) + (m + 1) * j := by
  obtain ⟨j, rfl⟩ : ∃ j', j = 1 + j' := ⟨j - 1, by omega⟩
  obtain ⟨hrl, hrc⟩ := hrows.2 i hi
  have hget : (rows.getD i []).tail.getD j 0 = i.choose (1 + j) := by
    rw [← hrc (1 + j)]
    generalize rows.getD i [] = r at hrl
    cases r with
    | nil => simp at hrl
    | cons a l => rw [Nat.add_comm 1 j]; rfl
  have h := levelBound2Aux_snd_le_term Bs e m Bs.ops.zero (chi ++ [Bs.ops.one]) rows 0 (e * c)
    (e * c) i j (by simp [hlen]; omega) (by have := hrows.1; omega)
    (by rw [List.length_tail, hrl]; omega) (by omega)
  rw [hget] at h
  simpa [levelBound2] using h

/-- Below `e * c`, `W₁` is the term of some index `i` with `j = 1`. -/
theorem exists_levelBound2_fst_eq {Bs : Base σ} {c e m : ℕ} {rows : List (List ℕ)}
    (hrows : IsPascal rows e) {chi : List σ} (hlen : chi.length = e)
    (h : (levelBound2 Bs c e m rows chi).1 < e * c) :
    ∃ i, 1 ≤ i ∧ i ≤ e ∧ (levelBound2 Bs c e m rows chi).1 =
      e * Bs.vp (Bs.ops.nsmul i ((chi ++ [Bs.ops.one]).getD i Bs.ops.zero)) + (i - 1) +
        (m + 1) := by
  rcases levelBound2Aux_fst_eq Bs e m Bs.ops.zero (chi ++ [Bs.ops.one]) rows 0 (e * c) (e * c)
    with h' | ⟨k, hk, hk', hl, h'⟩
  · exact absurd h (by rw [levelBound2, h']; exact lt_irrefl _)
  · have hke : k ≤ e := by simp [hlen] at hk; omega
    obtain ⟨hrl, hrc⟩ := hrows.2 k hke
    have hget : (rows.getD k []).tail.getD 0 0 = k := by
      have h1 := hrc 1
      rw [Nat.choose_one_right] at h1
      refine Eq.trans ?_ h1
      generalize rows.getD k [] = r at hrl
      cases r with
      | nil => simp at hrl
      | cons a l => rfl
    rw [List.length_tail, hrl] at hl
    refine ⟨k, by omega, hke, ?_⟩
    rw [levelBound2, h', hget]
    simp

/-- With no rule the new traversal is the old one (a statement about code only). -/
theorem exploreR_none (Bs : Base σ) (c e : ℕ) (rows : List (List ℕ)) (trie : Trie σ)
    (self : ℕ) : ∀ fuel m chi, exploreR Bs c e rows trie (Rules.none Bs) self fuel m chi =
      explore Bs c e rows trie self fuel m chi
  | 0, _, _ => rfl
  | fuel + 1, m, chi => by
    simp only [exploreR, explore, min_levelBound2, exploreR_none _ _ _ _ _ _ fuel]
    rfl

theorem checkTargets_eq_by {Bs : Base σ} {c e fuel : ℕ} {twists : List (σ → σ)}
    {trie : Trie σ} {listed : List (List σ)} : ∀ (t : ℕ) (ws : List ℕ),
    checkTargets Bs c e fuel twists trie listed t ws =
      checkTargetsBy (rootLeaves Bs c e fuel trie) twists listed t ws
  | _, [] => rfl
  | t, w :: ws => by rw [checkTargets, checkTargetsBy, checkTargets_eq_by (t + 1) ws]; rfl

/-- What a successful `checkTargetBy` says, twist by twist. -/
theorem checkTargetBy_elim {leaves : ℕ → List σ → Option (List ℕ)} {twists : List (σ → σ)}
    {listed : List (List σ)} {w t : ℕ} (h : checkTargetBy leaves twists listed w t = true) :
    ∃ Ls : List (List ℕ),
      List.Forall₂ (fun tw L => leaves t ((listed.getD t []).map tw) = some L) twists Ls ∧
      (∀ L ∈ Ls, ∀ x ∈ L, x = t) ∧ (Ls.map List.length).sum = w := by
  unfold checkTargetBy at h
  split at h
  · exact absurd h (by simp)
  · rename_i l hl
    rw [Bool.and_eq_true, List.all_eq_true, beq_iff_eq] at h
    obtain ⟨Ls, h1, rfl⟩ := collect_eq_some hl
    refine ⟨Ls, h1, fun L hL x hx => by simpa using h.1 x (List.mem_flatten.2 ⟨L, hL, hx⟩), ?_⟩
    rw [← h.2, List.length_flatten]

/-- `checkTargetsBy` checks every target. -/
theorem checkTargetBy_of_checkTargetsBy {leaves : ℕ → List σ → Option (List ℕ)}
    {twists : List (σ → σ)} {listed : List (List σ)} :
    ∀ {ws : List ℕ} {t₀ : ℕ}, checkTargetsBy leaves twists listed t₀ ws = true →
      ∀ k < ws.length, checkTargetBy leaves twists listed (ws.getD k 0) (t₀ + k) = true
  | [], _, _, k, hk => by simp at hk
  | w :: ws, t₀, h, 0, _ => by
    rw [checkTargetsBy, Bool.and_eq_true] at h
    simpa using h.1
  | w :: ws, t₀, h, k + 1, hk => by
    rw [checkTargetsBy, Bool.and_eq_true] at h
    have := checkTargetBy_of_checkTargetsBy h.2 k (by simpa using hk)
    have hk' : t₀ + 1 + k = t₀ + (k + 1) := by omega
    rw [hk'] at this
    simpa using this

/-- The targets from `t₀` on, checked one by one, give `checkTargetsBy`. -/
theorem checkTargetsBy_of_allIn_from {leaves : ℕ → List σ → Option (List ℕ)}
    {twists : List (σ → σ)} {listed : List (List σ)} : ∀ {ws : List ℕ} {t₀ : ℕ},
    AllIn (fun t => checkTargetsBy leaves twists listed t [ws.getD (t - t₀) 0] = true)
      t₀ (t₀ + ws.length) →
    checkTargetsBy leaves twists listed t₀ ws = true
  | [], _, _ => rfl
  | w :: ws, t₀, h => by
    rw [checkTargetsBy, Bool.and_eq_true]
    constructor
    · have h0 := h t₀ (Nat.le_refl _) (by simp)
      simpa [checkTargetsBy] using h0
    · refine checkTargetsBy_of_allIn_from (ws := ws) (t₀ := t₀ + 1) (fun i hi hi' => ?_)
      have hi0 : checkTargetsBy leaves twists listed i [(w :: ws).getD (i - t₀) 0] = true :=
        h i (by omega) (by simp only [List.length_cons]; omega)
      have he : i - t₀ = i - (t₀ + 1) + 1 := by omega
      rwa [he, List.getD_cons_succ] at hi0

/-- A class checked field by field gives `checkTargetsBy`. -/
theorem checkTargetsBy_of_allIn {leaves : ℕ → List σ → Option (List ℕ)}
    {twists : List (σ → σ)} {listed : List (List σ)} {ws : List ℕ} {n : ℕ} (hn : ws.length = n)
    (h : AllIn (fun t => checkTargetsBy leaves twists listed t [ws.getD t 0] = true) 0 n) :
    checkTargetsBy leaves twists listed 0 ws = true :=
  checkTargetsBy_of_allIn_from (t₀ := 0) (fun i hi hi' => h i hi (by omega))

/-! ### A field in pieces -/

theorem good_collect_append {α : Type} {f : α → Option (List ℕ)} {self a b : ℕ} {l₁ l₂ : List α}
    (h₁ : good self a (collect f l₁) = true) (h₂ : good self b (collect f l₂) = true) :
    good self (a + b) (collect f (l₁ ++ l₂)) = true := by
  rw [collect_append_eq]
  cases h₁' : collect f l₁ with
  | none => simp [h₁', good] at h₁
  | some L₁ =>
    cases h₂' : collect f l₂ with
    | none => simp [h₂', good] at h₂
    | some L₂ =>
      simp only [h₁', h₂', good, Bool.and_eq_true, beq_iff_eq] at h₁ h₂
      simp only [Option.bind_some, Option.map_some, good, Bool.and_eq_true, beq_iff_eq,
        List.all_append, List.length_append, h₁.1, h₁.2, h₂.1, h₂.2, and_self]

theorem Cut.pieces_pos : ∀ C : Cut, 0 < C.pieces
  | .piece _ => Nat.one_pos
  | .seq _ a _ => Nat.add_pos_left a.pieces_pos _
  | .down a => a.pieces_pos

section Pieces

variable (Bs : Base σ) (c e : ℕ) (rows : List (List ℕ)) (trie : Trie σ) (R : Rules σ) (self : ℕ)

/-- At a node where `exploreR` does not stop, its leaves are those below the children. -/
theorem collect_exploreO_of_kidsR {fuel m : ℕ} {N K : List (Option (List σ))}
    (h : kidsR Bs c e rows trie R self m N = some K) :
    collect (exploreO Bs c e rows trie R self (fuel + 1) m) N =
      collect (exploreO Bs c e rows trie R self fuel (m + 1)) K := by
  unfold kidsR at h
  split at h
  · simp only at h
    split_ifs at h with h1 h2
    obtain rfl := Option.some.inj h
    rw [collect_map, collect_cons_eq]
    simp only [collect, exploreO, exploreR, h1, h2, Bool.false_eq_true, ite_false, Option.map_some,
      List.append_nil]
    generalize collect _ _ = x
    cases x <;> rfl
  · exact absurd h (by simp)

/-- **The pieces of a cut give the leaves below its nodes**: they are all `self`, and there
are as many as the cut says. -/
theorem good_of_pieceR : ∀ (C : Cut) (fuel m : ℕ) (N : List (Option (List σ))),
    (∀ i < C.pieces, pieceR Bs c e rows trie R self C fuel m N i = true) →
    good self C.leaves (collect (exploreO Bs c e rows trie R self fuel m) N) = true
  | .piece n, fuel, m, N, h => h 0 Nat.one_pos
  | .seq k a b, fuel, m, N, h => by
    have ha := good_of_pieceR a fuel m (N.take k) (fun i hi => by
      have := h i (Nat.lt_add_right _ hi)
      rwa [pieceR, ite_eq_left hi] at this)
    have hb := good_of_pieceR b fuel m (N.drop k) (fun i hi => by
      have := h (a.pieces + i) (Nat.add_lt_add_left hi _)
      rwa [pieceR, ite_eq_right (by omega), Nat.add_sub_cancel_left] at this)
    have := good_collect_append ha hb
    rwa [List.take_append_drop] at this
  | .down a, 0, m, N, h => absurd (h 0 a.pieces_pos) (by simp [pieceR])
  | .down a, fuel + 1, m, N, h => by
    cases hK : kidsR Bs c e rows trie R self m N with
    | none => exact absurd (h 0 a.pieces_pos) (by simp [pieceR, hK])
    | some K =>
      rw [collect_exploreO_of_kidsR Bs c e rows trie R self hK]
      exact good_of_pieceR a fuel (m + 1) K (fun i hi => by
        have := h i hi
        rwa [pieceR, hK] at this)

end Pieces

/-- **A field checked in pieces.** If the bookkeeping of a cut is right (`Cut.fits`) and its
`n` pieces all hold (`pieceR`), then the field passes its check: `checkTargetsBy` holds for
the target `t` with `w` automorphisms. No field theory is involved. -/
theorem checkTargetsBy_of_cut {Bs : Base σ} {c e fuel : ℕ} {trie : Trie σ} {R : Rules σ}
    {twists : List (σ → σ)} {listed : List (List σ)} {t w n : ℕ} {C : Cut}
    (hfits : C.fits w n = true)
    (hpieces : AllIn (fun i => pieceR Bs c e (pascalRows e [1]) trie R t C fuel 1
      (rootsR Bs e R twists (listed.getD t [])) i = true) 0 n) :
    checkTargetsBy (rootLeavesR Bs c e fuel trie R) twists listed t [w] = true := by
  simp only [Cut.fits, Bool.and_eq_true, beq_iff_eq] at hfits
  obtain ⟨rfl, rfl⟩ := hfits
  have hgood := good_of_pieceR Bs c e (pascalRows e [1]) trie R t C fuel 1 _
    (fun i hi => hpieces i (Nat.zero_le i) hi)
  have hroots : collect (fun tw => rootLeavesR Bs c e fuel trie R t ((listed.getD t []).map tw))
      twists = collect (exploreO Bs c e (pascalRows e [1]) trie R t fuel 1)
        (rootsR Bs e R twists (listed.getD t [])) := by
    rw [rootsR, collect_flatMap]
    congr 1
    funext tw
    rw [collect_map]
    rfl
  rw [checkTargetsBy, checkTargetsBy, Bool.and_true, checkTargetBy, hroots]
  exact hgood

end Enumeration
