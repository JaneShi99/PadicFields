import Enumeration.TraversalTree
import Enumeration.RelIso

/-!
# Classes with residue degree `f > 1` checked by any sound leaf function

The versions of `card_le_count_of_twist` and `classBound_of_checkTargets` (in `RelIso.lean`)
for any leaf function satisfying `LeafSound`, in place of the old traversal `rootLeaves` with a
trie accepted by `trieOK`. The class theorems for `f > 1` then follow from `ClassBound` as before.
-/

noncomputable section

open Polynomial ValuativeRel IntermediateField MassFormula GeneralMassFormula

namespace Enumeration

variable {p : ℕ} [Fact p.Prime] {c e : ℕ}

section Twisted

variable {nuR : List ℕ} {listed : List (List (List ℕ))}
  {leaves : ℕ → List (List ℕ) → Option (List ℕ)}
  (he : 0 < e) (hnu : ∀ a ∈ nuR, a < p ^ c) (hirr : Irreducible (nuBar p nuR))
  (hlisted : ∀ j < listed.length, polyOK (grBase p c nuR) c e (listed.getD j []) = true)
  (hF : LeafSound (grBase p c nuR) p c e listed leaves)
  {ζ x : SeparableClosure ℚ_[p]} (hζ : aeval ζ (nuPoly p nuR) = 0) {t : ℕ}
  (ht : t < listed.length) (hx : aeval x (monicPoly (grι hζ) (listed.getD t [])) = 0)

include he hnu hirr hlisted hF ht hx

set_option synthInstance.maxHeartbeats 400000 in
-- Instance search in the `integralClosure` subtype is expensive.
set_option maxHeartbeats 4000000 in
-- Same reason.
/-- **The leaves of a twist.** Let `ψ` embed `ℚ_[p]⟮ζ'⟯` in `ℚ_[p]⟮ζ, x⟯`, let `z'` be the integer
of `ℚ_[p]⟮ζ'⟯` that `ψ` sends to `ζ`, and `s` a code congruent to `z'` modulo `p ^ c`. If a sound
leaf function, run on the listed polynomial `t` twisted by `s`, returns the leaves `L`, then a
listed polynomial `j` has at most `L.count j` roots in the ring of integers of `ℚ_[p]⟮ζ, x⟯` for
its structure of algebra through `ψ`. -/
theorem card_le_count_of_twist_by {ζ' : SeparableClosure ℚ_[p]}
    (hζ' : aeval ζ' (nuPoly p nuR) = 0) (ψ : ↥ℚ_[p]⟮ζ'⟯ →ₐ[ℚ_[p]] ↥(relField ζ x))
    {z' : ↥(MassFormula.integers ℚ_[p]⟮ζ'⟯)}
    (hgz : intVal (relField ζ x) (mapIntegers ψ z') = ζ) {s : List ℕ}
    (hs : (grBase p c nuR).ok s = true)
    (hsz : ((p : ℕ) : ↥(MassFormula.integers ℚ_[p]⟮ζ'⟯)) ^ c ∣ grι hζ' s - z') {L : List ℕ}
    (hL : leaves t ((listed.getD t []).map (twist (grBase p c nuR).ops s)) = some L)
    {j : ℕ} (hj : j < listed.length) (T : Finset ↥(MassFormula.integers (relField ζ x)))
    (hT : ∀ η ∈ T, eval₂ (mapIntegers ψ) η (monicPoly (grι hζ') (listed.getD j [])) = 0) :
    T.card ≤ L.count j := by
  classical
  rcases T.eq_empty_or_nonempty with rfl | ⟨η₀, hη₀⟩
  · simp
  have hokt := hlisted t ht
  have hokj := hlisted j hj
  obtain ⟨hA', hB, hs', hπ1, -, hval⟩ :=
    exists_twistSetting he hnu hirr hζ hokt hx hζ' ψ hgz hokj (hT η₀ hη₀)
  let _ : Algebra ↥(MassFormula.integers ℚ_[p]⟮ζ'⟯) ↥(MassFormula.integers (relField ζ x)) :=
    (mapIntegers ψ).toAlgebra
  have hm' := hs'.model
  have h0 : (rootInt hx) ^ e +
      evalL (fun a => toIntegers ζ x (grι hζ a)) (rootInt hx) (listed.getD t []) = 0 := by
    have := eval₂_rootInt hx
    rwa [eval₂_monicPoly, polyOK_length hokt] at this
  have hcoef : ∀ a : List ℕ, ((p : ℕ) : ↥(MassFormula.integers (relField ζ x))) ^ c ∣
      mapIntegers ψ (grι hζ' (twist (grBase p c nuR).ops s a)) - toIntegers ζ x (grι hζ a) := by
    intro a
    have h1 := map_dvd (mapIntegers ψ) (twist_dvd hm' hs hsz a).2
    rw [map_pow, map_natCast, map_sub] at h1
    rwa [hval a] at h1
  have hphi : okL (fun a => (grBase p c nuR).ok a = true) e
      ((listed.getD t []).map (twist (grBase p c nuR).ops s)) :=
    ⟨by rw [List.length_map, polyOK_length hokt], fun a ha => by
      obtain ⟨b, -, rfl⟩ := List.mem_map.1 ha
      exact (twist_dvd hm' hs hsz b).1⟩
  have hinv : ((p : ℕ) : ↥(MassFormula.integers (relField ζ x))) ^ c ∣ (rootInt hx) ^ e +
      evalL (fun a => algebraMap ↥(MassFormula.integers ℚ_[p]⟮ζ'⟯)
        ↥(MassFormula.integers (relField ζ x)) (grι hζ' a)) (rootInt hx)
        ((listed.getD t []).map (twist (grBase p c nuR).ops s)) := by
    have h1 := dvd_evalL_map_sub
      (fun a => algebraMap ↥(MassFormula.integers ℚ_[p]⟮ζ'⟯)
        ↥(MassFormula.integers (relField ζ x)) (grι hζ' a))
      (fun a => toIntegers ζ x (grι hζ a)) (twist (grBase p c nuR).ops s) _ (rootInt hx)
      (listed.getD t []) (fun a _ => hcoef a)
    have h2 : (rootInt hx) ^ e +
        evalL (fun a => algebraMap ↥(MassFormula.integers ℚ_[p]⟮ζ'⟯)
          ↥(MassFormula.integers (relField ζ x)) (grι hζ' a)) (rootInt hx)
          ((listed.getD t []).map (twist (grBase p c nuR).ops s)) =
        evalL (fun a => algebraMap ↥(MassFormula.integers ℚ_[p]⟮ζ'⟯)
          ↥(MassFormula.integers (relField ζ x)) (grι hζ' a)) (rootInt hx)
          ((listed.getD t []).map (twist (grBase p c nuR).ops s)) -
        evalL (fun a => toIntegers ζ x (grι hζ a)) (rootInt hx) (listed.getD t []) := by
      linear_combination h0
    rw [h2]
    exact h1
  have key := hF _ _ _ hs' t _ _ hphi hπ1 hinv L hL j hj
  exact le_trans (Finset.card_le_card fun η hη =>
    mem_allRoots.2 (by rw [aeval_def]; exact hT η hη)) key

end Twisted

/-- **The root bounds of a sound leaf function.** A list that passes `checkTargetsBy` for a sound
leaf function, for the twists by the conjugates, has root bounds: the numbers of leaves. -/
theorem classBound_of_checkTargetsBy {nuR : List ℕ} {listed : List (List (List ℕ))}
    {ws : List ℕ} {conjs : List (List ℕ)} {leaves : ℕ → List (List ℕ) → Option (List ℕ)}
    (hirr : Irreducible (nuBar p nuR)) (hconj : conjOK p c nuR conjs = true)
    (hclass : classOK (grBase p c nuR) (p ^ nuR.length) nuR.length c e listed ws = true)
    (hF : LeafSound (grBase p c nuR) p c e listed leaves)
    (hcheck : checkTargetsBy leaves (conjs.map (twist (grBase p c nuR).ops)) listed 0 ws = true) :
    ClassBound p c nuR conjs listed ws := by
  intro t ht
  have he : 0 < e := lt_of_lt_of_le two_pos (classOK_two_le hclass)
  have hnu := nu_lt_of_conjOK hconj
  have hlisted : ∀ j < listed.length,
      polyOK (grBase p c nuR) c e (listed.getD j []) = true := fun j hj => classOK_polyOK hclass hj
  have h := checkTargetBy_of_checkTargetsBy hcheck t (by rw [classOK_length hclass]; exact ht)
  rw [Nat.zero_add] at h
  obtain ⟨Ls, h1, h2, h3⟩ := checkTargetBy_elim h
  rw [List.forall₂_map_left_iff] at h1
  refine ⟨Ls.map fun L j => L.count j, List.forall₂_map_right_iff.2 (h1.imp ?_), ?_, ?_⟩
  · intro s L hL hsok ζ x hζ hx ζ' hζ' ψ z' hgz hsz j hj T hT
    exact card_le_count_of_twist_by he hnu hirr hlisted hF hζ ht hx hζ' ψ hgz hsok hsz hL hj T hT
  · intro N hN j hjt
    obtain ⟨L, hL, rfl⟩ := List.mem_map.1 hN
    exact List.count_eq_zero.2 fun hmem => hjt (h2 L hL j hmem)
  · rw [List.map_map, ← h3]
    exact List.sum_le_sum fun L _ => List.count_le_length

end Enumeration

end
