import Enumeration.Target
import Enumeration.SplitChecker

/-!
# The trees of a field, in pieces: proofs

`Enumeration/SplitChecker.lean` cuts the trees of a field into levels and slices, the nodes at
the cuts being data. This file proves that the pieces give back the checker's verdict on the
whole tree, so that nothing else changes: the result is a `checkTargets` for the field.

* `explore_succ`, `explore_mono`: one step of `explore`; more fuel does not change a result.
* `GoodAll fuel nodes cnt`: within `fuel`, the trees below `nodes` have `cnt` leaves with a
  survivor, and the survivor is always the field's own polynomial.
* `exists_explore_of_exploreTop`, `goodAll_of_exploreTops`: a cut exploration, and good nodes at
  the cut, give a good tree.
* `exploreTops_of_childTasks`: a level cut by children gives the same exploration, one level
  deeper.
* `collect2_of_slices`: the slices of a level give the level.
* `goodAll_of_plan`: the pieces of a plan give good roots.
* `checkTargets_of_plan`: **a plan whose bookkeeping is right and whose pieces all hold gives
  `checkTargets` for the field.** No field theory is involved: this is a statement about the
  checker's functions.
* `AllIn`: the form in which the pieces are listed, as a balanced tree of ranges.
* `checkTargets_of_allIn`: the fields of a class, checked one by one, give `checkTargets` for
  the class.
-/

namespace Enumeration

variable {σ : Type}

/-! ### `collect` and `collect2` -/

theorem collect_cons_eq {α : Type} (f : α → Option (List ℕ)) (a : α) (as : List α) :
    collect f (a :: as) = (f a).bind fun l => (collect f as).map (l ++ ·) := by
  rw [collect]
  cases f a <;> cases collect f as <;> rfl

theorem collect_append_eq {α : Type} (f : α → Option (List ℕ)) : ∀ l₁ l₂ : List α,
    collect f (l₁ ++ l₂) = (collect f l₁).bind fun a => (collect f l₂).map (a ++ ·)
  | [], l₂ => by
    rw [List.nil_append, collect]
    cases collect f l₂ <;> simp
  | a :: l₁, l₂ => by
    rw [List.cons_append, collect_cons_eq, collect_cons_eq, collect_append_eq f l₁ l₂]
    cases f a <;> cases collect f l₁ <;> cases collect f l₂ <;> simp

theorem collect_map {α β : Type} (f : β → Option (List ℕ)) (g : α → β) : ∀ l : List α,
    collect f (l.map g) = collect (fun a => f (g a)) l
  | [] => rfl
  | a :: l => by rw [List.map_cons, collect_cons_eq, collect_cons_eq, collect_map f g l]

theorem collect_flatMap {α β : Type} (f : β → Option (List ℕ)) (h : α → List β) :
    ∀ l : List α, collect f (l.flatMap h) = collect (fun a => collect f (h a)) l
  | [] => rfl
  | a :: l => by
    rw [List.flatMap_cons, collect_append_eq, collect_cons_eq, collect_flatMap f h l]

/-- If `g` gives what `f` gives wherever `f` succeeds, then so does `collect`. -/
theorem collect_congr_some {α : Type} {f g : α → Option (List ℕ)}
    (h : ∀ a r, f a = some r → g a = some r) : ∀ {l : List α} {L : List ℕ},
      collect f l = some L → collect g l = some L
  | [], L, hL => by simpa [collect] using hL
  | a :: l, L, hL => by
    rw [collect_cons_eq] at hL ⊢
    cases hf : f a with
    | none => rw [hf] at hL; simp at hL
    | some r =>
      rw [hf] at hL
      cases hc : collect f l with
      | none => rw [hc] at hL; simp at hL
      | some rs =>
        rw [hc] at hL
        rw [h a r hf, collect_congr_some h hc]
        exact hL

theorem collect2_cons_eq {α β : Type} (f : α → Option (ℕ × List β)) (a : α) (as : List α) :
    collect2 f (a :: as) =
      (f a).bind fun x => (collect2 f as).map fun y => (x.1 + y.1, x.2 ++ y.2) := by
  rw [collect2]
  cases f a <;> cases collect2 f as <;> rfl

theorem collect2_append_eq {α β : Type} (f : α → Option (ℕ × List β)) : ∀ l₁ l₂ : List α,
    collect2 f (l₁ ++ l₂) =
      (collect2 f l₁).bind fun x => (collect2 f l₂).map fun y => (x.1 + y.1, x.2 ++ y.2)
  | [], l₂ => by
    rw [List.nil_append, collect2]
    cases collect2 f l₂ <;> simp
  | a :: l₁, l₂ => by
    rw [List.cons_append, collect2_cons_eq, collect2_cons_eq, collect2_append_eq f l₁ l₂]
    cases f a <;> cases collect2 f l₁ <;> cases collect2 f l₂ <;> simp [Nat.add_assoc]

theorem collect2_map {α β γ : Type} (f : β → Option (ℕ × List γ)) (g : α → β) : ∀ l : List α,
    collect2 f (l.map g) = collect2 (fun a => f (g a)) l
  | [] => rfl
  | a :: l => by rw [List.map_cons, collect2_cons_eq, collect2_cons_eq, collect2_map f g l]

/-! ### One step of `explore` -/

section Explore

variable (Bs : Base σ) (c e : ℕ) (rows : List (List ℕ)) (trie : Trie σ) (self : ℕ)

/-- `explore` at a node: it stops, or goes on to the children. -/
theorem explore_succ (fuel m : ℕ) (chi : List σ) :
    explore Bs c e rows trie self (fuel + 1) m chi =
      match stopAt Bs c e rows trie self m chi with
      | some l => some l
      | none =>
        collect (fun gamma =>
          match child Bs c e chi m gamma with
          | none => none
          | some chi' => explore Bs c e rows trie self fuel (m + 1) chi') Bs.reps := by
  simp only [explore, stopAt]
  split_ifs <;> rfl

/-- More fuel does not change a result. -/
theorem explore_mono : ∀ (fuel m : ℕ) (chi : List σ) {L : List ℕ},
    explore Bs c e rows trie self fuel m chi = some L →
      explore Bs c e rows trie self (fuel + 1) m chi = some L
  | 0, m, chi, L, h => by simp [explore] at h
  | fuel + 1, m, chi, L, h => by
    rw [explore_succ] at h ⊢
    cases hs : stopAt Bs c e rows trie self m chi with
    | some l =>
      rw [hs] at h
      exact h
    | none =>
      rw [hs] at h
      refine collect_congr_some (fun gamma r hr => ?_) h
      cases hc : child Bs c e chi m gamma with
      | none =>
        rw [hc] at hr
        exact absurd hr (by simp)
      | some chi' =>
        rw [hc] at hr
        exact explore_mono fuel (m + 1) chi' hr

theorem explore_mono_add (fuel m : ℕ) (chi : List σ) {L : List ℕ}
    (h : explore Bs c e rows trie self fuel m chi = some L) :
    ∀ k, explore Bs c e rows trie self (fuel + k) m chi = some L
  | 0 => h
  | k + 1 => explore_mono Bs c e rows trie self (fuel + k) m chi (explore_mono_add fuel m chi h k)

/-- Within `fuel`, the trees below `nodes` have `cnt` leaves with a survivor, and the survivor
is always `self`. -/
def GoodAll (fuel : ℕ) (nodes : List (ℕ × List σ)) (cnt : ℕ) : Prop :=
  ∃ L, collect (fun n => explore Bs c e rows trie self fuel n.1 n.2) nodes = some L ∧
    L.all (· == self) = true ∧ L.length = cnt

variable {Bs c e rows trie self}

theorem goodAll_nil (fuel : ℕ) : GoodAll Bs c e rows trie self fuel [] 0 :=
  ⟨[], rfl, rfl, rfl⟩

theorem eq_zero_of_goodAll_nil {fuel cnt : ℕ} (h : GoodAll Bs c e rows trie self fuel [] cnt) :
    cnt = 0 := by
  obtain ⟨L, hL, -, rfl⟩ := h
  obtain rfl : [] = L := by simpa [collect] using hL
  rfl

theorem goodAll_append {fuel a b : ℕ} {N₁ N₂ : List (ℕ × List σ)}
    (h₁ : GoodAll Bs c e rows trie self fuel N₁ a) (h₂ : GoodAll Bs c e rows trie self fuel N₂ b) :
    GoodAll Bs c e rows trie self fuel (N₁ ++ N₂) (a + b) := by
  obtain ⟨L₁, hL₁, hall₁, rfl⟩ := h₁
  obtain ⟨L₂, hL₂, hall₂, rfl⟩ := h₂
  refine ⟨L₁ ++ L₂, ?_, by rw [List.all_append, hall₁, hall₂]; rfl, List.length_append⟩
  rw [collect_append_eq, hL₁, hL₂]
  rfl

theorem goodAll_append_elim {fuel cnt : ℕ} {N₁ N₂ : List (ℕ × List σ)}
    (h : GoodAll Bs c e rows trie self fuel (N₁ ++ N₂) cnt) :
    ∃ a b, GoodAll Bs c e rows trie self fuel N₁ a ∧ GoodAll Bs c e rows trie self fuel N₂ b ∧
      cnt = a + b := by
  obtain ⟨L, hL, hall, rfl⟩ := h
  rw [collect_append_eq] at hL
  cases h₁ : collect (fun n => explore Bs c e rows trie self fuel n.1 n.2) N₁ with
  | none => rw [h₁] at hL; simp at hL
  | some L₁ =>
    rw [h₁] at hL
    cases h₂ : collect (fun n => explore Bs c e rows trie self fuel n.1 n.2) N₂ with
    | none => rw [h₂] at hL; simp at hL
    | some L₂ =>
      rw [h₂] at hL
      obtain rfl : L₁ ++ L₂ = L := by simpa using hL
      rw [List.all_append, Bool.and_eq_true] at hall
      exact ⟨L₁.length, L₂.length, ⟨L₁, h₁, hall.1, rfl⟩, ⟨L₂, h₂, hall.2, rfl⟩,
        List.length_append⟩

theorem goodAll_singleton {fuel cnt m : ℕ} {chi : List σ} :
    GoodAll Bs c e rows trie self fuel [(m, chi)] cnt ↔
      ∃ L, explore Bs c e rows trie self fuel m chi = some L ∧ L.all (· == self) = true ∧
        L.length = cnt := by
  constructor
  · rintro ⟨L, hL, hall, hlen⟩
    rw [collect_cons_eq] at hL
    cases hx : explore Bs c e rows trie self fuel m chi with
    | none => rw [hx] at hL; simp at hL
    | some L' =>
      rw [hx] at hL
      obtain rfl : L' = L := by simpa [collect] using hL
      exact ⟨L', rfl, hall, hlen⟩
  · rintro ⟨L, hL, hall, hlen⟩
    refine ⟨L, ?_, hall, hlen⟩
    rw [collect_cons_eq, hL]
    simp [collect]

theorem goodAll_mono {fuel cnt : ℕ} {N : List (ℕ × List σ)}
    (h : GoodAll Bs c e rows trie self fuel N cnt) (k : ℕ) :
    GoodAll Bs c e rows trie self (fuel + k) N cnt := by
  obtain ⟨L, hL, hall, hlen⟩ := h
  exact ⟨L, collect_congr_some
    (fun n r hr => explore_mono_add Bs c e rows trie self fuel n.1 n.2 hr k) hL, hall, hlen⟩

/-! ### A cut exploration and good nodes at the cut -/

theorem stopCount_eq_some {l : List ℕ} {cnt : ℕ} {F : List (ℕ × List σ)}
    (h : stopCount self l = some (cnt, F)) :
    l.all (· == self) = true ∧ cnt = l.length ∧ F = [] := by
  unfold stopCount at h
  split_ifs at h with hl
  obtain ⟨rfl, rfl⟩ : l.length = cnt ∧ [] = F := by simpa using h
  exact ⟨hl, rfl, rfl⟩

/-- **A cut exploration.** If `exploreTop` finds `cnt` leaves and leaves the nodes `F`, and the
trees below `F` are good with `cF` leaves, then `explore` at the node succeeds with `cnt + cF`
survivors, all equal to `self`. -/
theorem exists_explore_of_exploreTop : ∀ (d m : ℕ) (chi : List σ) {cnt : ℕ}
    {F : List (ℕ × List σ)}, exploreTop Bs c e rows trie self d m chi = some (cnt, F) →
    ∀ {fuel cF : ℕ}, GoodAll Bs c e rows trie self fuel F cF →
      ∃ L, explore Bs c e rows trie self (fuel + d + 1) m chi = some L ∧
        L.all (· == self) = true ∧ L.length = cnt + cF
  | 0, m, chi, cnt, F, h, fuel, cF, hF => by
    rw [exploreTop] at h
    rw [explore_succ]
    cases hs : stopAt Bs c e rows trie self m chi with
    | some l =>
      rw [hs] at h
      obtain ⟨hall, rfl, rfl⟩ := stopCount_eq_some h
      obtain rfl := eq_zero_of_goodAll_nil hF
      exact ⟨l, rfl, hall, rfl⟩
    | none =>
      rw [hs] at h
      obtain ⟨rfl, rfl⟩ : 0 = cnt ∧ [(m, chi)] = F := by simpa using h
      obtain ⟨L, hL, hall, hlen⟩ := goodAll_singleton.1 hF
      have h1 := explore_mono Bs c e rows trie self fuel m chi hL
      rw [explore_succ, hs] at h1
      exact ⟨L, h1, hall, by rw [hlen, Nat.zero_add]⟩
  | d + 1, m, chi, cnt, F, h, fuel, cF, hF => by
    rw [exploreTop] at h
    rw [explore_succ]
    cases hs : stopAt Bs c e rows trie self m chi with
    | some l =>
      rw [hs] at h
      obtain ⟨hall, rfl, rfl⟩ := stopCount_eq_some h
      obtain rfl := eq_zero_of_goodAll_nil hF
      exact ⟨l, rfl, hall, rfl⟩
    | none =>
      rw [hs] at h
      -- the children, one by one
      have key : ∀ (l : List σ) {cnt : ℕ} {F : List (ℕ × List σ)} {cF : ℕ},
          collect2 (fun gamma =>
            match child Bs c e chi m gamma with
            | none => none
            | some chi' => exploreTop Bs c e rows trie self d (m + 1) chi') l = some (cnt, F) →
          GoodAll Bs c e rows trie self fuel F cF →
          ∃ L, collect (fun gamma =>
            match child Bs c e chi m gamma with
            | none => none
            | some chi' => explore Bs c e rows trie self (fuel + (d + 1)) (m + 1) chi') l =
              some L ∧ L.all (· == self) = true ∧ L.length = cnt + cF := by
        intro l
        induction l with
        | nil =>
          intro cnt F cF hl hF
          obtain ⟨rfl, rfl⟩ : 0 = cnt ∧ [] = F := by simpa [collect2] using hl
          obtain rfl := eq_zero_of_goodAll_nil hF
          exact ⟨[], rfl, rfl, rfl⟩
        | cons gamma l ih =>
          intro cnt F cF hl hF
          rw [collect2_cons_eq] at hl
          cases hc : child Bs c e chi m gamma with
          | none => rw [hc] at hl; simp at hl
          | some chi' =>
            simp only [hc] at hl
            cases hx : exploreTop Bs c e rows trie self d (m + 1) chi' with
            | none => rw [hx] at hl; simp at hl
            | some x =>
              rw [hx] at hl
              cases hy : collect2 (fun gamma =>
                  match child Bs c e chi m gamma with
                  | none => none
                  | some chi' => exploreTop Bs c e rows trie self d (m + 1) chi') l with
              | none => rw [hy] at hl; simp at hl
              | some y =>
                rw [hy] at hl
                obtain ⟨rfl, rfl⟩ : x.1 + y.1 = cnt ∧ x.2 ++ y.2 = F := by simpa using hl
                obtain ⟨a, b, ha, hb, rfl⟩ := goodAll_append_elim hF
                obtain ⟨L₁, hL₁, hall₁, hlen₁⟩ :=
                  exists_explore_of_exploreTop d (m + 1) chi' (cnt := x.1) (F := x.2) hx ha
                obtain ⟨L₂, hL₂, hall₂, hlen₂⟩ := ih (cnt := y.1) (F := y.2) hy hb
                refine ⟨L₁ ++ L₂, ?_, by rw [List.all_append, hall₁, hall₂]; rfl, ?_⟩
                · rw [collect_cons_eq, hc]
                  have hL₁' : explore Bs c e rows trie self (fuel + (d + 1)) (m + 1) chi' =
                      some L₁ := hL₁
                  simp only [hL₁', hL₂]
                  rfl
                · rw [List.length_append, hlen₁, hlen₂]
                  omega
      exact key Bs.reps h hF

/-- The same for a list of nodes. -/
theorem goodAll_of_exploreTops (d : ℕ) : ∀ (N : List (ℕ × List σ)) {cnt : ℕ}
    {F : List (ℕ × List σ)}, exploreTops Bs c e rows trie self d N = some (cnt, F) →
    ∀ {fuel cF : ℕ}, GoodAll Bs c e rows trie self fuel F cF →
      GoodAll Bs c e rows trie self (fuel + d + 1) N (cnt + cF)
  | [], cnt, F, h, fuel, cF, hF => by
    obtain ⟨rfl, rfl⟩ : 0 = cnt ∧ [] = F := by simpa [exploreTops, collect2] using h
    obtain rfl := eq_zero_of_goodAll_nil hF
    exact goodAll_nil _
  | n :: N, cnt, F, h, fuel, cF, hF => by
    rw [exploreTops, collect2_cons_eq] at h
    cases hx : exploreTop Bs c e rows trie self d n.1 n.2 with
    | none => rw [hx] at h; simp at h
    | some x =>
      rw [hx] at h
      cases hy : collect2 (fun n => exploreTop Bs c e rows trie self d n.1 n.2) N with
      | none => rw [hy] at h; simp at h
      | some y =>
        rw [hy] at h
        obtain ⟨rfl, rfl⟩ : x.1 + y.1 = cnt ∧ x.2 ++ y.2 = F := by simpa using h
        obtain ⟨a, b, ha, hb, rfl⟩ := goodAll_append_elim hF
        have h1 := goodAll_singleton.2
          (exists_explore_of_exploreTop d n.1 n.2 (cnt := x.1) (F := x.2) hx ha)
        have h2 := goodAll_of_exploreTops d N (cnt := y.1) (F := y.2) hy hb
        have h3 := goodAll_append h1 h2
        have he : x.1 + a + (y.1 + b) = x.1 + y.1 + (a + b) := by omega
        rw [he] at h3
        exact h3

/-! ### A level cut by children -/

theorem childTasks_cons (Bs : Base σ) (n : ℕ × List σ) (N : List (ℕ × List σ)) :
    childTasks Bs (n :: N) = Bs.reps.map (fun gamma => (n, gamma)) ++ childTasks Bs N := by
  rw [childTasks, List.flatMap_cons]
  rfl

theorem length_childTasks (Bs : Base σ) : ∀ N : List (ℕ × List σ),
    (childTasks Bs N).length = N.length * Bs.reps.length
  | [] => by simp [childTasks]
  | n :: N => by
    rw [childTasks_cons, List.length_append, List.length_map, length_childTasks Bs N,
      List.length_cons, Nat.succ_mul, Nat.add_comm]

/-- **A level cut by children.** The pairs of a node and a representative, worked one by one in
the order of `childTasks`, give the exploration of the nodes one level deeper. -/
theorem exploreTops_of_childTasks (d : ℕ) (hq : 0 < Bs.reps.length) :
    ∀ (N : List (ℕ × List σ)) {r : ℕ × List (ℕ × List σ)},
    collect2 (childTop Bs c e rows trie self d) (childTasks Bs N) = some r →
      exploreTops Bs c e rows trie self (d + 1) N = some r
  | [], r, h => h
  | n :: N, r, h => by
    rw [childTasks_cons, collect2_append_eq, collect2_map] at h
    rw [exploreTops, collect2_cons_eq]
    cases hs : stopAt Bs c e rows trie self n.1 n.2 with
    | some l =>
      -- a node that stops has no child task that succeeds
      exfalso
      obtain ⟨g, tl, hreps⟩ := List.exists_cons_of_length_pos hq
      rw [hreps, collect2_cons_eq] at h
      simp [childTop, hs] at h
    | none =>
      have hn : collect2 (fun gamma => childTop Bs c e rows trie self d (n, gamma)) Bs.reps =
          exploreTop Bs c e rows trie self (d + 1) n.1 n.2 := by
        rw [exploreTop, hs]
        congr 1
        funext gamma
        simp only [childTop, hs]
      rw [hn] at h
      cases hx : exploreTop Bs c e rows trie self (d + 1) n.1 n.2 with
      | none => rw [hx] at h; simp at h
      | some x =>
        rw [hx] at h
        cases hy : collect2 (childTop Bs c e rows trie self d) (childTasks Bs N) with
        | none => rw [hy] at h; simp at h
        | some y =>
          rw [hy] at h
          have ih := exploreTops_of_childTasks d hq N hy
          rw [exploreTops] at ih
          rw [ih]
          exact h

end Explore

/-! ### Listing the pieces -/

/-- `P i` for all `a ≤ i < b`. Pieces are listed in this form, as a balanced tree of ranges
(`AllIn.join`), so that a long list is not a deep term. -/
def AllIn (P : ℕ → Prop) (a b : ℕ) : Prop := ∀ i, a ≤ i → i < b → P i

theorem AllIn.nil {P : ℕ → Prop} {a : ℕ} : AllIn P a a :=
  fun _ h₁ h₂ => absurd h₂ (Nat.not_lt.2 h₁)

theorem AllIn.one {P : ℕ → Prop} {a : ℕ} (h : P a) : AllIn P a (a + 1) := fun i h₁ h₂ => by
  obtain rfl : i = a := by omega
  exact h

theorem AllIn.join {P : ℕ → Prop} {a c : ℕ} (b : ℕ) (h₁ : AllIn P a b) (h₂ : AllIn P b c) :
    AllIn P a c := fun i ha hc => by
  rcases Nat.lt_or_ge i b with hb | hb
  · exact h₁ i ha hb
  · exact h₂ i hb hc

/-! ### Levels and plans -/

section Plan

variable [BEq σ] [LawfulBEq σ] {Bs : Base σ} {c e : ℕ} {rows : List (List ℕ)} {trie : Trie σ}
  {self : ℕ}

/-- **The slices of a level give the level**, whatever the items and the work on each. -/
theorem collect2_of_slices {α : Type} (step : α → Option (ℕ × List (ℕ × List σ))) :
    ∀ (slices : List (ℕ × ℕ × ℕ)) (N : List α) (N' : List (ℕ × List σ)),
    (slices.map (·.1)).sum = N.length → (slices.map (·.2.2)).sum = N'.length →
    (∀ s < slices.length, sliceOK step N N' slices s = true) →
    collect2 step N = some ((slices.map (·.2.1)).sum, N')
  | [], N, N', hN, hN', _ => by
    obtain rfl : N = [] := List.length_eq_zero_iff.1 (by simpa using hN.symm)
    obtain rfl : N' = [] := List.length_eq_zero_iff.1 (by simpa using hN'.symm)
    rfl
  | (k, cnt, l) :: rest, N, N', hN, hN', hs => by
    simp only [List.map_cons, List.sum_cons] at hN hN' ⊢
    have h0 := hs 0 (by simp)
    rw [sliceOK, beq_iff_eq] at h0
    have ih := collect2_of_slices step rest (N.drop k) (N'.drop l)
      (by rw [List.length_drop]; omega) (by rw [List.length_drop]; omega)
      (fun s hs' => by
        have := hs (s + 1) (by simpa using hs')
        rwa [sliceOK] at this)
    have hsplit : N = N.take k ++ N.drop k := (List.take_append_drop k N).symm
    rw [hsplit, collect2_append_eq, h0, ih]
    simp only [Option.bind_some, Option.map_some, List.take_append_drop]

/-- **The slices of a level of a plan give the exploration of its nodes**, whether the level is
cut by nodes or by children. -/
theorem exploreTops_of_level {q : ℕ} (hq : q = Bs.reps.length) (L : Level σ)
    (N : List (ℕ × List σ))
    (hk : (L.slices.map (·.1)).sum = if L.byChild then N.length * q else N.length)
    (hchild : (!L.byChild || decide (0 < q ∧ 0 < L.d)) = true)
    (hl : (L.slices.map (·.2.2)).sum = L.next.length)
    (hs : ∀ s < L.slices.length, levelOK Bs c e rows trie self N L s = true) :
    exploreTops Bs c e rows trie self L.d N = some ((L.slices.map (·.2.1)).sum, L.next) := by
  subst hq
  cases hb : L.byChild with
  | false =>
    rw [hb] at hk
    exact collect2_of_slices _ L.slices N L.next (by simpa using hk) hl (fun s hs' => by
      have := hs s hs'
      simpa [levelOK, hb] using this)
  | true =>
    rw [hb] at hk hchild
    obtain ⟨hq, hd⟩ : 0 < Bs.reps.length ∧ 0 < L.d := by simpa using hchild
    obtain ⟨d, hd'⟩ : ∃ d, L.d = d + 1 := ⟨L.d - 1, by omega⟩
    rw [hd']
    refine exploreTops_of_childTasks d hq N ?_
    refine collect2_of_slices _ L.slices (childTasks Bs N) L.next ?_ hl (fun s hs' => ?_)
    · rw [length_childTasks]
      simpa using hk
    · have := hs s hs'
      rw [levelOK, hb, hd'] at this
      simpa using this

/-- **The pieces of a plan give good roots.** -/
theorem goodAll_of_plan : ∀ (plan : List (Level σ)) (N : List (ℕ × List σ)),
    levelsOK Bs.reps.length N plan = true →
    (∀ i < (plan.map (·.slices.length)).sum, pieceOK Bs c e rows trie self N plan i = true) →
    GoodAll Bs c e rows trie self (plan.map (·.d + 1)).sum N
      ((plan.flatMap (·.slices)).map (·.2.1)).sum
  | [], N, hN, _ => by
    obtain rfl : N = [] := by simpa [levelsOK] using hN
    exact goodAll_nil _
  | L :: Ls, N, hN, hp => by
    simp only [levelsOK, Bool.and_eq_true, beq_iff_eq] at hN
    obtain ⟨⟨⟨hk, hchild⟩, hl⟩, hLs⟩ := hN
    simp only [List.map_cons, List.sum_cons] at hp
    have htop := exploreTops_of_level (c := c) (e := e) (rows := rows) (trie := trie)
      (self := self) rfl L N hk hchild hl (fun s hs => by
        have := hp s (by omega)
        rwa [pieceOK, ite_eq_left hs] at this)
    have ih := goodAll_of_plan Ls L.next hLs (fun i hi => by
        have := hp (i + L.slices.length) (by omega)
        rwa [pieceOK, ite_eq_right (by omega), Nat.add_sub_cancel] at this)
    have h := goodAll_of_exploreTops L.d N htop ih
    simp only [List.map_cons, List.sum_cons, List.flatMap_cons, List.map_append, List.sum_append]
    have he : (Ls.map (·.d + 1)).sum + L.d + 1 = L.d + 1 + (Ls.map (·.d + 1)).sum := by omega
    rw [he] at h
    exact h

/-- **A field checked in pieces.** If the bookkeeping of a plan is right (`planOK`) and its `n`
pieces all hold (`pieceOK`), then the checker accepts the field: `checkTargets` holds for the
target `t` with `w` automorphisms. -/
theorem checkTargets_of_plan {fuel : ℕ} {twists : List (σ → σ)} {listed : List (List σ)}
    {t w n : ℕ} {plan : List (Level σ)}
    (hplan : planOK Bs.reps.length (treeRoots Bs e twists (listed.getD t [])) plan fuel w n = true)
    (hpieces : AllIn (fun i => pieceOK Bs c e (pascalRows e [1]) trie t
      (treeRoots Bs e twists (listed.getD t [])) plan i = true) 0 n) :
    checkTargets Bs c e fuel twists trie listed t [w] = true := by
  simp only [planOK, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hplan
  obtain ⟨⟨⟨hlev, hw⟩, hfuel⟩, hn⟩ := hplan
  have hgood := goodAll_of_plan plan _ hlev (fun i hi => hpieces i (Nat.zero_le i) (hn ▸ hi))
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hfuel
  have hgood' := goodAll_mono hgood k
  rw [← hk, hw] at hgood'
  obtain ⟨L, hL, hall, hlen⟩ := hgood'
  have hroots : collect (fun tw => rootLeaves Bs c e fuel trie t ((listed.getD t []).map tw))
      twists = some L := by
    rw [← hL, treeRoots, collect_flatMap]
    congr 1
    funext tw
    rw [rootLeaves, collect_map]
  rw [checkTargets, checkTargets, Bool.and_true, checkTarget, hroots]
  simp only [hall, hlen, Bool.true_and, beq_self_eq_true]

end Plan

/-! ### A class, field by field -/

section Class

variable {Bs : Base σ} {c e : ℕ} {trie : Trie σ}

/-- The fields of a class, checked one by one from the target `t₀` on, give `checkTargets`. -/
theorem checkTargets_of_allIn_from {fuel : ℕ} {twists : List (σ → σ)} {listed : List (List σ)} :
    ∀ {ws : List ℕ} {t₀ : ℕ},
    AllIn (fun t => checkTargets Bs c e fuel twists trie listed t [ws.getD (t - t₀) 0] = true)
      t₀ (t₀ + ws.length) →
    checkTargets Bs c e fuel twists trie listed t₀ ws = true
  | [], _, _ => rfl
  | w :: ws, t₀, h => by
    rw [checkTargets, Bool.and_eq_true]
    constructor
    · have h0 := h t₀ (Nat.le_refl _) (by simp)
      simpa [checkTargets] using h0
    · refine checkTargets_of_allIn_from (ws := ws) (t₀ := t₀ + 1) (fun i hi hi' => ?_)
      have hi0 : checkTargets Bs c e fuel twists trie listed i [(w :: ws).getD (i - t₀) 0] = true :=
        h i (by omega) (by simp only [List.length_cons]; omega)
      have he : i - t₀ = i - (t₀ + 1) + 1 := by omega
      rwa [he, List.getD_cons_succ] at hi0

/-- **A class checked field by field.** If `checkTargets` holds for each target `t` alone, with
its claimed number of automorphisms `ws[t]`, then it holds for the class. `n` is the number of
fields. -/
theorem checkTargets_of_allIn {fuel : ℕ} {twists : List (σ → σ)} {listed : List (List σ)}
    {ws : List ℕ} {n : ℕ} (hn : ws.length = n)
    (h : AllIn (fun t => checkTargets Bs c e fuel twists trie listed t [ws.getD t 0] = true) 0 n) :
    checkTargets Bs c e fuel twists trie listed 0 ws = true :=
  checkTargets_of_allIn_from (t₀ := 0) (fun i hi hi' => h i hi (by omega))

end Class

end Enumeration
