import Enumeration.GRModel
import Mathlib.FieldTheory.Perfect
import Mathlib.FieldTheory.Separable
import Mathlib.Algebra.Polynomial.Identities
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.RingTheory.LocalRing.ResidueField.Basic

/-!
# The roots of `ν` in the unramified base

Let `A` be a discrete valuation ring with uniformizer `p` of which `grBase p c nuR` is a
`Base.Model`, `ν` the monic polynomial with the natural coefficients `nuR`, irreducible modulo
`p`. The automorphisms of the base permute the roots of `ν` in `A`, and the checker is given the
codes `conjs` of these roots modulo `p ^ c` (`conjOK`).

* `twist_spec`: `twist G s a` is the value at the code `s` of the list `a`, so it is the image of
  the code `a` under the automorphism that sends the generator to `s`.
* `isUnit_derivative_nu`: `ν'(z)` is a unit at every root `z` of `ν` in `A`.
* `eq_of_root_of_dvd`: two roots of `ν` in `A` that are congruent modulo `p` are equal.
* `exists_conj_of_root`: every root of `ν` in `A` is congruent modulo `p ^ c` to the value of one
  of the codes of `conjs`.
* `twist_dvd`: if the code `s` is congruent to the root `z` modulo `p ^ c`, then the value of
  `twist G s a` is congruent to `∑ aⱼ z ^ j`.
-/

open Polynomial IsDiscreteValuationRing

namespace Enumeration

/-! ### The twist on codes -/

section Twist

variable {S : Type*} [CommRing S] {G : Ops (List ℕ)} {ok : List ℕ → Prop} {ι : List ℕ → S}
  (hG : G.Sem ok ι)

include hG

theorem constCode_spec (n : ℕ) : ok (constCode G n) ∧ ι (constCode G n) = n :=
  ⟨hG.ok_nsmul n hG.ok_one, by rw [constCode, hG.map_nsmul n hG.ok_one, hG.map_one, mul_one]⟩

/-- `twist G s a` is the value at `s` of the list `a` (highest coefficient first). -/
theorem twist_spec {s : List ℕ} (hs : ok s) (a : List ℕ) :
    ok (twist G s a) ∧ ι (twist G s a) = evalR (fun n : ℕ => (n : S)) (ι s) a := by
  have key : ∀ (a acc : List ℕ), ok acc →
      ok (a.foldl (fun acc x => G.add (G.mul acc s) (constCode G x)) acc) ∧
      ι (a.foldl (fun acc x => G.add (G.mul acc s) (constCode G x)) acc) =
        ι acc * ι s ^ a.length + evalR (fun n : ℕ => (n : S)) (ι s) a := by
    intro a
    induction a with
    | nil =>
      intro acc hacc
      exact ⟨hacc, by simp⟩
    | cons x a ih =>
      intro acc hacc
      have hc := constCode_spec hG x
      obtain ⟨h1, h2⟩ := ih _ (hG.ok_add (hG.ok_mul hacc hs) hc.1)
      refine ⟨h1, ?_⟩
      rw [List.foldl_cons, h2, hG.map_add (hG.ok_mul hacc hs) hc.1, hG.map_mul hacc hs, hc.2]
      simp only [List.length_cons, evalR_cons, pow_succ]
      ring
  obtain ⟨h1, h2⟩ := key a G.zero hG.ok_zero
  exact ⟨h1, by rw [twist, h2, hG.map_zero, zero_mul, zero_add]⟩

end Twist

/-- What `pairwiseDistinct` checks. -/
theorem pairwise_of_pairwiseDistinct {Bs : Base (List ℕ)} : ∀ {l : List (List ℕ)},
    pairwiseDistinct Bs l = true → l.Pairwise fun s s' => Bs.eqMod 1 s s' = false
  | [], _ => List.Pairwise.nil
  | s :: l, h => by
    rw [pairwiseDistinct, Bool.and_eq_true, List.all_eq_true] at h
    exact List.Pairwise.cons (fun s' hs' => by simpa using h.1 s' hs')
      (pairwise_of_pairwiseDistinct h.2)

/-! ### The roots of `ν` -/

section Roots

variable {A : Type*} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A] {p : ℕ}
  [Fact p.Prime] {nuR : List ℕ}

/-- The polynomial `ν` over `A`. -/
noncomputable abbrev nuA (A : Type*) [CommRing A] (nuR : List ℕ) : A[X] :=
  monicPoly (fun n : ℕ => (n : A)) nuR.reverse

omit [IsDomain A] [IsDiscreteValuationRing A] in
theorem eval_nuA (z : A) :
    (nuA A nuR).eval z = z ^ nuR.length + evalR (fun n : ℕ => (n : A)) z nuR := by
  rw [← eval₂_id, eval₂_monicPoly, List.length_reverse, ← evalR_reverse, List.reverse_reverse]
  rfl

variable (hirr : Irreducible (nuBar p nuR)) (hp : Irreducible (p : A))

include hirr hp

/-- `ν'(z)` is a unit at every root `z` of `ν`: `ν` is separable modulo `p`. -/
theorem isUnit_derivative_nu {z : A} (hz : (nuA A nuR).eval z = 0) :
    IsUnit ((derivative (nuA A nuR)).eval z) := by
  have hprime := (Fact.out : p.Prime)
  set I : Ideal A := Ideal.span {(p : A)} with hI
  have hne : I ≠ ⊤ := by
    rw [hI, Ne, Ideal.span_singleton_eq_top]
    exact hp.not_isUnit
  have : Nontrivial (A ⧸ I) := Ideal.Quotient.nontrivial_iff.2 hne
  have hp0 : ((p : ℕ) : A ⧸ I) = 0 := by
    rw [← map_natCast (Ideal.Quotient.mk I)]
    exact Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton_self _)
  have : CharP (A ⧸ I) p := (CharP.charP_iff_prime_eq_zero hprime).2 hp0
  set g : ZMod p →+* A ⧸ I := ZMod.castHom (dvd_refl p) (A ⧸ I) with hg
  have hmap : (nuBar p nuR).map g = (nuA A nuR).map (Ideal.Quotient.mk I) := by
    rw [map_monicPoly, map_monicPoly]
    congr 1
    funext n
    simp
  have hev : ∀ P : A[X], (P.map (Ideal.Quotient.mk I)).eval (Ideal.Quotient.mk I z) =
      Ideal.Quotient.mk I (P.eval z) := fun P => by rw [eval_map, eval₂_at_apply]
  have hroot : ((nuA A nuR).map (Ideal.Quotient.mk I)).eval (Ideal.Quotient.mk I z) = 0 := by
    rw [hev, hz, map_zero]
  have hder : (derivative (nuBar p nuR)).map g =
      (derivative (nuA A nuR)).map (Ideal.Quotient.mk I) := by
    rw [← derivative_map, hmap, derivative_map]
  obtain ⟨a, b, hab⟩ := (separable_def' _).1 (PerfectField.separable_of_irreducible hirr)
  have h1 := congrArg (fun P : (ZMod p)[X] => (P.map g).eval (Ideal.Quotient.mk I z)) hab
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_one, eval_add, eval_mul,
    eval_one, hmap, hder, hroot, mul_zero, zero_add, hev] at h1
  by_contra hnu
  have hmem : (derivative (nuA A nuR)).eval z ∈ I := by
    rw [hI, ← hp.maximalIdeal_eq]
    exact (IsLocalRing.mem_maximalIdeal _).2 hnu
  rw [Ideal.Quotient.eq_zero_iff_mem.2 hmem, mul_zero] at h1
  exact zero_ne_one h1

/-- Near a root `z` of `ν`, `ν(a) = (a - z) u` with a unit `u`. -/
theorem exists_eval_nuA_eq_mul {z : A} (hz : (nuA A nuR).eval z = 0) {a : A}
    (ha : (p : A) ∣ a - z) : ∃ u : A, IsUnit u ∧ (nuA A nuR).eval a = (a - z) * u := by
  obtain ⟨k, hk⟩ := (nuA A nuR).binomExpansion z (a - z)
  refine ⟨(derivative (nuA A nuR)).eval z + k * (a - z), ?_, ?_⟩
  · by_contra hu
    have h1 : (derivative (nuA A nuR)).eval z + k * (a - z) ∈ IsLocalRing.maximalIdeal A :=
      (IsLocalRing.mem_maximalIdeal _).2 hu
    have h2 : k * (a - z) ∈ IsLocalRing.maximalIdeal A := by
      rw [hp.maximalIdeal_eq]
      exact Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton.2 ha)
    have h3 := Ideal.sub_mem _ h1 h2
    rw [add_sub_cancel_right] at h3
    exact (IsLocalRing.mem_maximalIdeal _).1 h3 (isUnit_derivative_nu hirr hp hz)
  · rw [show a = z + (a - z) by ring, hk, hz]
    ring

/-- A root of `ν` modulo `p ^ c` that is congruent modulo `p` to a root `z` is congruent to it
modulo `p ^ c`. -/
theorem pow_dvd_sub_of_root {z : A} (hz : (nuA A nuR).eval z = 0) {a : A}
    (ha : (p : A) ∣ a - z) {c : ℕ} (hc : (p : A) ^ c ∣ (nuA A nuR).eval a) :
    (p : A) ^ c ∣ a - z := by
  obtain ⟨u, hu, h⟩ := exists_eval_nuA_eq_mul hirr hp hz ha
  rw [h] at hc
  exact (hu.dvd_mul_right).1 hc

/-- Two roots of `ν` that are congruent modulo `p` are equal. -/
theorem eq_of_root_of_dvd {z a : A} (hz : (nuA A nuR).eval z = 0) (ha : (nuA A nuR).eval a = 0)
    (h : (p : A) ∣ a - z) : a = z := by
  obtain ⟨u, hu, h'⟩ := exists_eval_nuA_eq_mul hirr hp hz h
  rw [ha] at h'
  exact sub_eq_zero.1 ((hu.mul_left_eq_zero).1 h'.symm)

end Roots

/-! ### The conjugates -/

section Conj

variable {A : Type*} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A] {p c : ℕ}
  [Fact p.Prime] {nuR : List ℕ} {ι : List ℕ → A} (hm : (grBase p c nuR).Model p c A ι)

include hm

omit [Fact p.Prime] in
/-- The value of `twist G s a` is congruent modulo `p ^ c` to `∑ aⱼ z ^ j`, if the value of `s`
is congruent to `z`. -/
theorem twist_dvd {s : List ℕ} (hs : (grBase p c nuR).ok s = true) {z : A}
    (hsz : (p : A) ^ c ∣ ι s - z) (a : List ℕ) :
    (grBase p c nuR).ok (twist (grBase p c nuR).ops s a) = true ∧
      (p : A) ^ c ∣ ι (twist (grBase p c nuR).ops s a) - evalR (fun n : ℕ => (n : A)) z a := by
  obtain ⟨h1, h2⟩ := twist_spec hm.sem hs a
  refine ⟨h1, Ideal.mem_span_singleton.1 (Ideal.Quotient.eq.1 ?_)⟩
  rw [h2, map_evalR, Ideal.Quotient.eq.2 (Ideal.mem_span_singleton.2 hsz)]
  simp only [map_natCast]

omit [Fact p.Prime] in
/-- The value of a code of `conjs` is a root of `ν` modulo `p ^ c`. -/
theorem conj_root {conjs : List (List ℕ)} (hconj : conjOK p c nuR conjs = true) {s : List ℕ}
    (hs : s ∈ conjs) :
    (grBase p c nuR).ok s = true ∧ (p : A) ^ c ∣ (nuA A nuR).eval (ι s) := by
  simp only [conjOK, Bool.and_eq_true, List.all_eq_true] at hconj
  obtain ⟨hok, hzero⟩ := hconj.1.2 s hs
  refine ⟨hok, Ideal.mem_span_singleton.1 (Ideal.Quotient.eq_zero_iff_mem.1 ?_)⟩
  obtain ⟨h1, h2⟩ := twist_spec hm.sem hok (1 :: nuR)
  have h3 := hm.sem.eq_zero h1 hzero
  rw [h2] at h3
  rw [eval_nuA, map_add, map_pow, map_evalR]
  simpa using h3

variable (hirr : Irreducible (nuBar p nuR))

include hirr

/-- **The conjugates.** Every root of `ν` in `A` is congruent modulo `p ^ c` to the value of one
of the codes of `conjs`: these are `f` roots modulo `p ^ c` that are pairwise distinct modulo
`p`, and `ν` has at most `f` roots in the residue field. -/
theorem exists_conj_of_root (hc : 0 < c) {conjs : List (List ℕ)}
    (hconj : conjOK p c nuR conjs = true) {z : A} (hz : (nuA A nuR).eval z = 0) :
    ∃ s ∈ conjs, (grBase p c nuR).ok s = true ∧ (p : A) ^ c ∣ ι s - z := by
  classical
  have hp := hm.irreducible
  have hmax : IsLocalRing.maximalIdeal A = Ideal.span {(p : A)} := hp.maximalIdeal_eq
  have hlen : conjs.length = nuR.length := by
    simp only [conjOK, Bool.and_eq_true, beq_iff_eq] at hconj
    exact hconj.1.1.2
  have hdist := pairwise_of_pairwiseDistinct (by
    simp only [conjOK, Bool.and_eq_true] at hconj
    exact hconj.2)
  set k := IsLocalRing.ResidueField A
  set res : A →+* k := IsLocalRing.residue A with hres
  set νk : k[X] := (nuA A nuR).map res with hνk
  have hmonic : νk.Monic := (monicPoly_monic _ _).map _
  have hdeg : νk.natDegree = nuR.length := by
    rw [hνk, (monicPoly_monic _ _).natDegree_map, natDegree_monicPoly, List.length_reverse]
  have hres0 : ∀ x : A, res x = 0 ↔ (p : A) ∣ x := fun x => by
    rw [hres, IsLocalRing.residue_eq_zero_iff, hmax, Ideal.mem_span_singleton]
  have hevk : ∀ x : A, νk.eval (res x) = res ((nuA A nuR).eval x) := fun x => by
    rw [hνk, eval_map, eval₂_at_apply]
  -- the classes of the conjugates are roots, pairwise distinct
  have hroots : ∀ s ∈ conjs, res (ι s) ∈ νk.roots := fun s hs => by
    rw [mem_roots hmonic.ne_zero, IsRoot.def, hevk, hres0]
    exact (dvd_pow_self _ hc.ne').trans (conj_root hm hconj hs).2
  have hnodup : (conjs.map fun s => res (ι s)).Nodup := by
    rw [List.Nodup, List.pairwise_map]
    refine List.Pairwise.imp_of_mem ?_ hdist
    intro s s' hs hs' hne heq
    have h1 : (p : A) ∣ ι s - ι s' := by rw [← hres0, map_sub, heq, sub_self]
    have h2 := hm.eqMod_of_le (conj_root hm hconj hs).1 (conj_root hm hconj hs').1
      (Nat.one_le_iff_ne_zero.2 hc.ne') (k := 1)
      (by rw [Nat.cast_one, ← Nat.cast_one, le_addVal_iff_pow_dvd hp, pow_one]; exact h1)
    rw [hne] at h2
    exact Bool.false_ne_true h2
  -- so they are all the roots
  set S : Finset k := (conjs.map fun s => res (ι s)).toFinset with hS
  have hScard : S.card = nuR.length := by
    rw [hS, List.toFinset_card_of_nodup hnodup, List.length_map, hlen]
  have hsub : S ⊆ νk.roots.toFinset := fun y hy => by
    rw [hS, List.mem_toFinset, List.mem_map] at hy
    obtain ⟨s, hs, rfl⟩ := hy
    exact Multiset.mem_toFinset.2 (hroots s hs)
  have hle : νk.roots.toFinset.card ≤ S.card := by
    rw [hScard, ← hdeg]
    exact (Multiset.toFinset_card_le _).trans (card_roots' νk)
  have hmemz : res z ∈ S := by
    rw [Finset.eq_of_subset_of_card_le hsub hle, Multiset.mem_toFinset,
      mem_roots hmonic.ne_zero, IsRoot.def, hevk, hz, map_zero]
  rw [hS, List.mem_toFinset, List.mem_map] at hmemz
  obtain ⟨s, hs, hsz⟩ := hmemz
  have hdvd : (p : A) ∣ ι s - z := by rw [← hres0, map_sub, hsz, sub_self]
  exact ⟨s, hs, (conj_root hm hconj hs).1,
    pow_dvd_sub_of_root hirr hp hz hdvd (conj_root hm hconj hs).2⟩

end Conj

end Enumeration
