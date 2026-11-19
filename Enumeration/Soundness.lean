import Enumeration.Poly
import MassFormula.RootLifting

/-!
# Soundness of the root-counting checker

The setting (`Enumeration.Setting`): discrete valuation rings `A ⊆ B`, the prime number `p` a
uniformizer of `A`, `B` ramified of index `e` over `A`, and every residue class of `B` represented
by one of `0, …, p - 1`. In the application `A = ℤ_p` and `B` is the ring of integers of a totally
ramified extension of `ℚ_p` of degree `e`.

For a listed polynomial `ψ` (a list of `e` natural numbers accepted by `polyOK`), a uniformizer
`π'` of `B` and a depth `m`, `rootsNear A ψ π' m` is the set of roots `β ∈ B` of `ψ` with
`β ≡ π' mod π' ^ (m + 1)`.

* `explore_sound`: if `explore` returns the list `L` at a node `(π', χ, m)` whose polynomial
  satisfies `χ(π') ≡ 0 mod p ^ c`, then every candidate `j` has at most `L.count j` roots near
  `π'`.
* `rootLeaves_sound`: if `π₀` is a uniformizer of `B` and a root of the listed polynomial `self`,
  and `rootLeaves` returns `L`, then every listed polynomial `j` has at most `L.count j` roots
  in `B`.
* `checkTarget_sound`: a successful `checkTarget … w t` means that the listed polynomial `t` has
  at most `w` roots in `B` and no other listed polynomial has any.
-/

open Polynomial IsDiscreteValuationRing

namespace Enumeration

/-! ### The invariant of a node, through the quotient `B / p ^ c B` -/

section Quotient

variable {B : Type*} [CommRing B] {p c e : ℕ}

/-- The polynomial of a child satisfies the invariant at the child's uniformizer. -/
theorem child_inv (hp : 0 < p) (he : 0 < e) {chi chi' : List ℕ} (hlen : chi.length = e) {π' : B}
    (hinv : (p : B) ^ c ∣ π' ^ e + evalL π' chi) {m gamma : ℕ}
    (h : child p c (p ^ c) e chi m gamma = some chi') :
    chi'.length = e ∧ (p : B) ^ c ∣
      (π' + gamma * π' ^ (m + 1)) ^ e + evalL (π' + gamma * π' ^ (m + 1)) chi' := by
  set I : Ideal B := Ideal.span {(p : B) ^ c} with hI
  have hM : ((p ^ c : ℕ) : B ⧸ I) = 0 := by
    rw [← map_natCast (Ideal.Quotient.mk I), Nat.cast_pow]
    exact Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton_self _)
  have hroot : (Ideal.Quotient.mk I π') ^ e + evalL (Ideal.Quotient.mk I π') chi = 0 := by
    rw [← map_evalL, ← map_pow, ← map_add]
    exact Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton.2 hinv)
  obtain ⟨hlen', hroot'⟩ := child_spec hM (Nat.pow_pos hp) he hlen hroot h
  refine ⟨hlen', Ideal.mem_span_singleton.1 (Ideal.Quotient.eq_zero_iff_mem.1 ?_)⟩
  rw [map_add, map_pow, map_evalL, map_add, map_mul, map_pow, map_natCast]
  exact hroot'

/-- The polynomial `δ ^ e φ(X / δ)` satisfies the invariant at `δ π₀` for a root `π₀` of `φ`. -/
theorem scale_inv {phi : List ℕ} (hlen : phi.length = e) {π₀ : B}
    (hroot : π₀ ^ e + evalL π₀ phi = 0) (delta : ℕ) :
    (p : B) ^ c ∣ (delta * π₀) ^ e + evalL (delta * π₀) (scalePoly (p ^ c) e delta 0 phi) := by
  set I : Ideal B := Ideal.span {(p : B) ^ c} with hI
  have hM : ((p ^ c : ℕ) : B ⧸ I) = 0 := by
    rw [← map_natCast (Ideal.Quotient.mk I), Nat.cast_pow]
    exact Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton_self _)
  have hroot' : (Ideal.Quotient.mk I π₀) ^ e + evalL (Ideal.Quotient.mk I π₀) phi = 0 := by
    rw [← map_evalL, ← map_pow, ← map_add, hroot, map_zero]
  refine Ideal.mem_span_singleton.1 (Ideal.Quotient.eq_zero_iff_mem.1 ?_)
  rw [map_add, map_pow, map_evalL, map_mul, map_natCast]
  exact scalePoly_root hM hlen hroot' delta

end Quotient

/-! ### The setting -/

variable {A B : Type*} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  [CommRing B] [IsDomain B] [IsDiscreteValuationRing B] [Algebra A B]

/-- The situation of the checker: `p` is a uniformizer of `A`, `B` is ramified of index `e` over
`A`, and the residue classes of `B` are represented by `0, …, p - 1`. -/
structure Setting (A B : Type*) [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
    [CommRing B] [IsDomain B] [IsDiscreteValuationRing B] [Algebra A B] (p e : ℕ) : Prop where
  prime : p.Prime
  irreducible : Irreducible (p : A)
  ram : IsRamified A B e
  pos : 0 < e
  residue : ∀ b : B, ∃ n < p, 1 ≤ addVal B (b - (n : B))

variable {p e c : ℕ}

namespace Setting

variable (hs : Setting A B p e)

include hs

theorem addVal_natCast (n : ℕ) : addVal B (n : B) = e * addVal A (n : A) := by
  rw [← hs.ram, map_natCast (algebraMap A B)]

theorem addVal_p : addVal B (p : B) = e := by
  rw [hs.addVal_natCast, addVal_uniformizer hs.irreducible, mul_one]

/-- Membership in `p ^ c B` as a valuation inequality. -/
theorem le_addVal_iff_dvd (c : ℕ) (x : B) :
    ((e * c : ℕ) : ℕ∞) ≤ addVal B x ↔ (p : B) ^ c ∣ x := by
  rw [← addVal_le_iff_dvd, addVal_pow, hs.addVal_p, nsmul_eq_mul, Nat.cast_mul, mul_comm]

/-- The numbers `1, …, p - 1` are units of `B`. -/
theorem addVal_natCast_eq_zero {n : ℕ} (hn0 : 0 < n) (hn : n < p) : addVal B (n : B) = 0 := by
  have h : ¬ (1 : ℕ∞) ≤ addVal A (n : A) := by
    rw [← Nat.cast_one, le_addVal_natCast_iff hs.prime hs.irreducible, pow_one]
    exact Nat.not_dvd_of_pos_of_lt hn0 hn
  have h0 : addVal A (n : A) = 0 := by
    by_contra hne
    exact h (Order.one_le_iff_ne_zero.2 hne)
  rw [hs.addVal_natCast, h0, mul_zero]

end Setting

/-! ### What `polyOK` gives -/

theorem polyOK_length {phi : List ℕ} (h : polyOK p c e phi = true) : phi.length = e := by
  simp only [polyOK, Bool.and_eq_true, beq_iff_eq] at h
  exact h.1.1.1

theorem polyOK_dvd {phi : List ℕ} (h : polyOK p c e phi = true) {a : ℕ} (ha : a ∈ phi) :
    p ∣ a := by
  simp only [polyOK, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  exact Nat.dvd_of_mod_eq_zero (h.1.1.2 a ha).2

theorem polyOK_head {phi : List ℕ} (h : polyOK p c e phi = true) : ¬ p * p ∣ phi.headD 0 := by
  simp only [polyOK, Bool.and_eq_true, bne_iff_ne, ne_eq] at h
  exact fun hd => h.1.2 (Nat.mod_eq_zero_of_dvd hd)

theorem polyOK_discExp {phi : List ℕ} (h : polyOK p c e phi = true) :
    discExp p c (p ^ c) e phi < e * c := by
  simp only [polyOK, Bool.and_eq_true, decide_eq_true_eq] at h
  exact h.2

section Sound

variable (hs : Setting A B p e)

include hs

/-- The lower coefficients of a listed polynomial are divisible by `p`. -/
theorem one_le_addVal_coeff {phi : List ℕ} (hok : polyOK p c e phi = true) {i : ℕ} (hi : i < e) :
    1 ≤ addVal A ((monicPoly A phi).coeff i) := by
  have hlen := polyOK_length hok
  rw [coeff_monicPoly, List.getD_append _ _ _ _ (hlen ▸ hi), ← Nat.cast_one,
    le_addVal_natCast_iff hs.prime hs.irreducible, pow_one, getD_of_lt _ _ (hlen ▸ hi)]
  exact polyOK_dvd hok (List.getElem_mem _)

/-- The constant coefficient of a listed polynomial is a uniformizer of `A`. -/
theorem addVal_coeff_zero {phi : List ℕ} (hok : polyOK p c e phi = true) :
    addVal A ((monicPoly A phi).coeff 0) = 1 := by
  have hlen := polyOK_length hok
  refine le_antisymm ?_ (one_le_addVal_coeff hs hok hs.pos)
  have h0 : phi.getD 0 0 = phi.headD 0 := by cases phi <;> rfl
  have h2 : ¬ ((2 : ℕ) : ℕ∞) ≤ addVal A ((phi.getD 0 0 : ℕ) : A) := by
    rw [le_addVal_natCast_iff hs.prime hs.irreducible, pow_two, h0]
    exact polyOK_head hok
  rw [coeff_monicPoly, List.getD_append _ _ _ _ (hlen ▸ hs.pos)]
  rw [not_le] at h2
  exact (ENat.lt_add_one_iff ENat.one_ne_top).1 (by simpa [one_add_one_eq_two] using h2)

/-- A root in `B` of a listed polynomial is a uniformizer. -/
theorem addVal_root_eq_one {phi : List ℕ} (hok : polyOK p c e phi = true) {β : B}
    (hβ : aeval β (monicPoly A phi) = 0) : addVal B β = 1 :=
  addVal_eq_one_of_eisenstein hs.ram hs.pos.ne' (monicPoly_monic A phi)
    ((natDegree_monicPoly A phi).trans (polyOK_length hok))
    (fun _ hi => one_le_addVal_coeff hs hok hi) (addVal_coeff_zero hs hok) hβ

/-- The valuation of the derivative at a root of a listed polynomial is at most `discExp`. -/
theorem addVal_derivative_le {phi : List ℕ} (hok : polyOK p c e phi = true) {β : B}
    (hβ : aeval β (monicPoly A phi) = 0) :
    addVal B (aeval β (derivative (monicPoly A phi))) ≤ (discExp p c (p ^ c) e phi : ℕ) := by
  have hlen := polyOK_length hok
  obtain ⟨i, hi, hD⟩ := discExp_eq_term hlen (polyOK_discExp hok)
  rw [addVal_aeval_derivative hs.ram hs.pos.ne' (addVal_root_eq_one hs hok hβ)
    ((natDegree_monicPoly A phi).trans hlen)]
  refine (Finset.inf_le (Finset.mem_range.2 hi)).trans ?_
  have hlt : vp p c (((i + 1) * (phi ++ [1]).getD (i + 1) 0) % p ^ c) < c := by
    by_contra hge
    rw [not_lt] at hge
    have := polyOK_discExp hok
    rw [hD] at this
    exact absurd (lt_of_le_of_lt (Nat.le_add_right _ _) this)
      (not_lt.2 (Nat.mul_le_mul_left e hge))
  rw [vp_mod hs.prime.one_lt] at hlt
  have hcast : (((phi ++ [1]).getD (i + 1) 0 : ℕ) : A) * ((i : A) + 1) =
      (((i + 1) * (phi ++ [1]).getD (i + 1) 0 : ℕ) : A) := by push_cast; ring
  rw [hD, vp_mod hs.prime.one_lt, coeff_monicPoly, hcast,
    addVal_eq_vp hs.prime hs.irreducible hlt]
  push_cast
  exact le_rfl

/-- **Soundness of the level bound.** -/
theorem levelBound_sound {π' β : B} (hπ : addVal B π' = 1) {m : ℕ}
    (hβ : ((m + 1 : ℕ) : ℕ∞) ≤ addVal B (β - π')) {chi : List ℕ} (hchi : chi.length = e)
    (hinv : (p : B) ^ c ∣ π' ^ e + evalL π' chi) :
    ((levelBound p c (p ^ c) e m (pascalRows e [1]) chi : ℕ) : ℕ∞) ≤
      addVal B (aeval β (monicPoly A chi)) := by
  refine le_addVal_aeval_of_close hs.ram hπ hβ _ ?_ fun i j hj hji => ?_
  · rw [aeval_monicPoly, hchi]
    exact (Nat.cast_le.2 (levelBound_le ..)).trans ((hs.le_addVal_iff_dvd c _).2 hinv)
  · rw [coeff_monicPoly]
    by_cases hi : i ≤ e
    · have h1 := levelBound_le_term (p := p) (c := c) (M := p ^ c) (m := m)
        (isPascal_pascalRows e) hchi hj hji hi
      rw [vp_mod hs.prime.one_lt] at h1
      have h2 := vp_le_addVal hs.prime hs.irreducible (A := A) c
        (i.choose j * (chi ++ [1]).getD i 0)
      rw [Nat.cast_mul] at h2
      calc ((levelBound p c (p ^ c) e m (pascalRows e [1]) chi : ℕ) : ℕ∞)
          ≤ ((e * vp p c (i.choose j * (chi ++ [1]).getD i 0) + (i - j) + (m + 1) * j : ℕ) : ℕ∞) :=
            Nat.cast_le.2 h1
        _ = (e : ℕ∞) * (vp p c (i.choose j * (chi ++ [1]).getD i 0) : ℕ) + ((i - j : ℕ) : ℕ∞) +
              (((m + 1) * j : ℕ) : ℕ∞) := by push_cast; rfl
        _ ≤ _ := by gcongr
    · rw [getD_of_le _ _ (by simp [hchi]; omega), Nat.cast_zero, mul_zero, addVal_zero,
        ENat.mul_top (by exact_mod_cast hs.pos.ne'), top_add, top_add]
      exact le_top

/-- **Soundness of the agreement test.** A listed polynomial with a root `β` passes `agrees`
against any `χ` with `v_B(χ(β)) ≥ V`. -/
theorem agrees_of_root {β : B} (hβ1 : addVal B β = 1) {chi psi : List ℕ} (hchi : chi.length = e)
    (hpsi : psi.length = e) (hroot : aeval β (monicPoly A psi) = 0) {V : ℕ}
    (hV : (V : ℕ∞) ≤ addVal B (aeval β (monicPoly A chi))) :
    agrees p c e V 0 chi psi = true := by
  refine agrees_of_forall p c e V 0 chi psi (hchi.trans hpsi.symm) fun k hk => ?_
  rw [hchi] at hk
  have h := le_coeff_sub_of_root hs.ram hs.pos.ne' hβ1 (monicPoly_monic A chi)
    (monicPoly_monic A psi) ((natDegree_monicPoly A chi).trans hchi)
    ((natDegree_monicPoly A psi).trans hpsi) hroot hV hk
  rw [coeff_monicPoly, coeff_monicPoly, List.getD_append _ _ _ _ (hchi ▸ hk),
    List.getD_append _ _ _ _ (hpsi ▸ hk)] at h
  rw [Nat.zero_add]
  refine mod_eq_of_le_addVal_sub hs.prime hs.irreducible
    ((Nat.cast_le.2 (min_le_right _ _)).trans ?_)
  generalize addVal A (((chi.getD k 0 : ℕ) : A) - ((psi.getD k 0 : ℕ) : A)) = v at h
  rcases eq_or_ne v ⊤ with rfl | hv
  · exact le_top
  · lift v to ℕ using hv
    have h' : V ≤ e * v + k := by exact_mod_cast h
    rw [Nat.cast_le]
    refine Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul hs.pos).2 ?_)
    have h3 : (v + 1) * e = e * v + e := by ring
    change V - k + (e - 1) < (v + 1) * e
    rw [h3]
    have := hs.pos
    omega

end Sound

/-! ### Roots near a uniformizer -/

open Classical in
/-- The roots in `B` of the listed polynomial `psi` that are congruent to `π'` modulo
`π' ^ (m + 1)`. -/
noncomputable def rootsNear (A : Type*) {B : Type*} [CommRing A] [CommRing B] [IsDomain B]
    [IsDiscreteValuationRing B] [Algebra A B] (psi : List ℕ) (π' : B) (m : ℕ) : Finset B :=
  ((monicPoly A psi).aroots B).toFinset.filter fun β => ((m + 1 : ℕ) : ℕ∞) ≤ addVal B (β - π')

open Classical in
/-- All the roots in `B` of the listed polynomial `psi`. -/
noncomputable def allRoots (A : Type*) (B : Type*) [CommRing A] [CommRing B] [IsDomain B]
    [Algebra A B] (psi : List ℕ) : Finset B :=
  ((monicPoly A psi).aroots B).toFinset

omit [IsDomain A] [IsDiscreteValuationRing A] [IsDiscreteValuationRing B] in
theorem mem_allRoots {psi : List ℕ} {β : B} :
    β ∈ allRoots A B psi ↔ aeval β (monicPoly A psi) = 0 := by
  classical
  rw [allRoots, Multiset.mem_toFinset, mem_aroots',
    and_iff_right ((monicPoly_monic A psi).map (algebraMap A B)).ne_zero]

omit [IsDomain A] [IsDiscreteValuationRing A] in
theorem mem_rootsNear {psi : List ℕ} {π' β : B} {m : ℕ} :
    β ∈ rootsNear A psi π' m ↔
      aeval β (monicPoly A psi) = 0 ∧ ((m + 1 : ℕ) : ℕ∞) ≤ addVal B (β - π') := by
  classical
  rw [rootsNear, Finset.mem_filter, Multiset.mem_toFinset, mem_aroots',
    and_iff_right ((monicPoly_monic A psi).map (algebraMap A B)).ne_zero]

section Tree

variable (hs : Setting A B p e)

include hs

/-- Two roots of a listed polynomial in a region deeper than its different exponent coincide. -/
theorem card_rootsNear_le_one {psi : List ℕ} (hok : polyOK p c e psi = true) (π' : B) {m : ℕ}
    (hm : discExp p c (p ^ c) e psi < m + 1) : (rootsNear A psi π' m).card ≤ 1 := by
  rw [Finset.card_le_one]
  intro β hβ β' hβ'
  rw [mem_rootsNear] at hβ hβ'
  by_contra hne
  have h1 : ((m + 1 : ℕ) : ℕ∞) ≤ addVal B (β - β') := by
    rw [show β - β' = (β - π') - (β' - π') by ring]
    exact (le_min hβ.2 hβ'.2).trans ((addVal B).map_sub _ _)
  have hr : ∀ {x : B}, aeval x (monicPoly A psi) = 0 →
      ((monicPoly A psi).map (algebraMap A B)).IsRoot x := fun hx => by
    rwa [IsRoot.def, eval_map, ← aeval_def]
  have h2 := MassFormula.addVal_sub_le_of_isRoot (hr hβ.1) (hr hβ'.1) hne
  rw [derivative_map, eval_map, ← aeval_def] at h2
  have h3 := (h1.trans h2).trans (addVal_derivative_le hs hok hβ.1)
  exact absurd (Nat.cast_le.1 h3) (not_le.2 hm)

open Classical in
/-- The region of a node is covered by the regions of its `p` children. -/
theorem rootsNear_subset_biUnion (psi : List ℕ) {π' : B} (hπ : addVal B π' = 1) (m : ℕ) :
    rootsNear A psi π' m ⊆ (Finset.range p).biUnion fun gamma =>
      rootsNear A psi (π' + gamma * π' ^ (m + 1)) (m + 1) := by
  classical
  intro β hβ
  rw [mem_rootsNear] at hβ
  have hdvd : π' ^ (m + 1) ∣ β - π' := by
    rw [← addVal_le_iff_dvd, addVal_pow, hπ, nsmul_eq_mul, mul_one]
    exact hβ.2
  obtain ⟨b, hb⟩ := hdvd
  obtain ⟨gamma, hgamma, hg⟩ := hs.residue b
  rw [Finset.mem_biUnion]
  refine ⟨gamma, Finset.mem_range.2 hgamma, mem_rootsNear.2 ⟨hβ.1, ?_⟩⟩
  rw [show β - (π' + gamma * π' ^ (m + 1)) = π' ^ (m + 1) * (b - gamma) by rw [mul_sub, ← hb]; ring,
    addVal_mul, addVal_pow, hπ, nsmul_eq_mul, mul_one]
  push_cast
  gcongr

omit [CommRing A] [IsDomain A] [IsDiscreteValuationRing A] [Algebra A B] hs in
/-- The children of a uniformizer are uniformizers. -/
theorem addVal_child {π' : B} (hπ : addVal B π' = 1) {m : ℕ} (hm : 1 ≤ m) (gamma : ℕ) :
    addVal B (π' + gamma * π' ^ (m + 1)) = 1 := by
  rw [(addVal B).map_add_eq_of_lt_left, hπ]
  rw [hπ, addVal_mul, addVal_pow, hπ, nsmul_eq_mul, mul_one]
  refine lt_of_lt_of_le ?_ le_add_self
  exact_mod_cast Nat.lt_succ_of_le hm

/-- **Soundness of the tree search.** -/
theorem explore_sound (c : ℕ) {listed : List (List ℕ)}
    (hlisted : ∀ j < listed.length, polyOK p c e (listed.getD j []) = true) (self : ℕ) :
    ∀ (fuel m : ℕ) (chi cands L : List ℕ) (π' : B),
      explore p c (p ^ c) e (pascalRows e [1]) listed (listed.map (discExp p c (p ^ c) e)) self
        fuel m chi cands = some L →
      1 ≤ m → chi.length = e → addVal B π' = 1 → (p : B) ^ c ∣ π' ^ e + evalL π' chi →
      (∀ j ∈ cands, j < listed.length) →
      ∀ j ∈ cands, (rootsNear A (listed.getD j []) π' m).card ≤ L.count j
  | 0, _, _, _, _, _, h, _, _, _, _, _, _, _ => by simp [explore] at h
  | fuel + 1, m, chi, cands, L, π', h, hm, hchi, hπ, hinv, hcands, j, hj => by
    classical
    rw [explore] at h
    set V := levelBound p c (p ^ c) e m (pascalRows e [1]) chi with hV
    set cands' := cands.filter fun j => agrees p c e V 0 chi (listed.getD j []) with hcands'
    -- a candidate with a root in the region survives the filter
    have key : ∀ j ∈ cands, j ∉ cands' → rootsNear A (listed.getD j []) π' m = ∅ := by
      intro j hj hj'
      rw [Finset.eq_empty_iff_forall_notMem]
      intro β hβ
      rw [mem_rootsNear] at hβ
      refine hj' (List.mem_filter.2 ⟨hj, ?_⟩)
      have hok := hlisted j (hcands j hj)
      exact agrees_of_root hs (addVal_root_eq_one hs hok hβ.1) hchi (polyOK_length hok) hβ.1
        (levelBound_sound hs hπ hβ.2 hchi hinv)
    by_cases hjc : j ∈ cands'
    swap
    · rw [key j hj hjc, Finset.card_empty]
      exact Nat.zero_le _
    have hjlen : j < listed.length := hcands j hj
    split_ifs at h with h1 h2
    · rw [List.isEmpty_iff] at h1
      rw [h1] at hjc
      exact absurd hjc List.not_mem_nil
    · -- a leaf
      obtain rfl : cands' = L := by simpa using h
      refine le_trans ?_ (List.count_pos_iff.2 hjc)
      rw [Bool.and_eq_true, List.all_eq_true] at h2
      have hD := h2.1 j hjc
      rw [decide_eq_true_eq, getD_of_lt _ _ (by simpa using hjlen), List.getElem_map,
        ← getD_of_lt _ [] hjlen] at hD
      exact card_rootsNear_le_one hs (hlisted j hjlen) π' hD
    · -- the children
      refine (Finset.card_le_card (rootsNear_subset_biUnion hs _ hπ m)).trans
        (Finset.card_biUnion_le.trans ?_)
      refine collect_count j _ h fun gamma _ l hl => ?_
      split at hl
      · exact absurd hl (by simp)
      · rename_i chi' hchild
        obtain ⟨hlen', hinv'⟩ := child_inv hs.prime.pos hs.pos hchi hinv hchild
        exact explore_sound c hlisted self fuel (m + 1) chi' cands' l _ hl (Nat.le_add_left 1 m)
          hlen' (addVal_child hπ hm gamma) hinv'
          (fun j hj => hcands j (List.mem_of_mem_filter hj)) j hjc

open Classical in
/-- Every root in `B` of a listed polynomial lies in the region of depth `1` around `δ π₀` for
some `δ ∈ {1, …, p - 1}`, where `π₀` is a uniformizer. -/
theorem allRoots_subset_biUnion {psi : List ℕ} (hok : polyOK p c e psi = true) {π₀ : B}
    (hπ₀ : addVal B π₀ = 1) :
    allRoots A B psi ⊆ (Finset.range (p - 1)).biUnion fun d =>
      rootsNear A psi (((d + 1 : ℕ) : B) * π₀) 1 := by
  intro β hβ
  rw [mem_allRoots] at hβ
  have hβ1 := addVal_root_eq_one hs hok hβ
  obtain ⟨b, hb⟩ : π₀ ∣ β := by rw [← addVal_le_iff_dvd, hπ₀, hβ1]
  have hb0 : ¬ (1 : ℕ∞) ≤ addVal B b := fun h1 => by
    have h2 : (1 : ℕ∞) + 1 ≤ addVal B β := by
      rw [hb, addVal_mul, hπ₀]
      gcongr
    rw [hβ1] at h2
    exact absurd h2 (by norm_num)
  obtain ⟨n, hn, hres⟩ := hs.residue b
  obtain ⟨d, rfl⟩ : ∃ d, n = d + 1 := by
    rcases Nat.eq_zero_or_pos n with rfl | hpos
    · rw [Nat.cast_zero, sub_zero] at hres
      exact absurd hres hb0
    · exact ⟨n - 1, by omega⟩
  rw [Finset.mem_biUnion]
  refine ⟨d, Finset.mem_range.2 (by omega), mem_rootsNear.2 ⟨hβ, ?_⟩⟩
  rw [show β - ((d + 1 : ℕ) : B) * π₀ = π₀ * (b - ((d + 1 : ℕ) : B)) by rw [hb]; ring,
    addVal_mul, hπ₀]
  push_cast at hres ⊢
  calc (2 : ℕ∞) = 1 + 1 := by norm_num
    _ ≤ 1 + addVal B (b - ((d : B) + 1)) := by gcongr

/-- **Soundness of the whole tree.** If `π₀ ∈ B` is a root of the listed polynomial `self` and
`rootLeaves` returns `L`, then every listed polynomial `j` has at most `L.count j` roots in `B`. -/
theorem rootLeaves_sound (c fuel : ℕ) {listed : List (List ℕ)}
    (hlisted : ∀ j < listed.length, polyOK p c e (listed.getD j []) = true) {self : ℕ}
    (hself : self < listed.length) {π₀ : B}
    (hroot : aeval π₀ (monicPoly A (listed.getD self [])) = 0) {L : List ℕ}
    (h : rootLeaves p c e fuel listed self = some L) {j : ℕ} (hj : j < listed.length) :
    (allRoots A B (listed.getD j [])).card ≤ L.count j := by
  classical
  have hok := hlisted self hself
  have hlen := polyOK_length hok
  have hπ₀ := addVal_root_eq_one hs hok hroot
  have hroot' : π₀ ^ e + evalL π₀ (listed.getD self []) = 0 := by
    rw [aeval_monicPoly, hlen] at hroot
    exact hroot
  refine (Finset.card_le_card (allRoots_subset_biUnion hs (hlisted j hj) hπ₀)).trans
    (Finset.card_biUnion_le.trans ?_)
  refine collect_count j _ h fun d hd l hl => ?_
  refine explore_sound hs c hlisted self fuel 1 _ _ l _ hl le_rfl
    ((length_scalePoly _ e (d + 1) 0 _).trans hlen) ?_ (scale_inv hlen hroot' (d + 1))
    (fun j hj => List.mem_range.1 hj) j (List.mem_range.2 hj)
  rw [addVal_mul, hπ₀, hs.addVal_natCast_eq_zero (Nat.succ_pos d) (by omega), zero_add]

/-- **Soundness of the check of one field.** If `π₀ ∈ B` is a root of the listed polynomial `t`
and `checkTarget … w t` succeeds, then `t` has at most `w` roots in `B` and no other listed
polynomial has a root in `B`. -/
theorem checkTarget_sound (c fuel : ℕ) {listed : List (List ℕ)}
    (hlisted : ∀ j < listed.length, polyOK p c e (listed.getD j []) = true) {w t : ℕ}
    (ht : t < listed.length) {π₀ : B} (hroot : aeval π₀ (monicPoly A (listed.getD t [])) = 0)
    (h : checkTarget p c e fuel listed w t = true) :
    (allRoots A B (listed.getD t [])).card ≤ w ∧
      ∀ j < listed.length, j ≠ t → allRoots A B (listed.getD j []) = ∅ := by
  unfold checkTarget at h
  split at h
  · exact absurd h (by simp)
  · rename_i l hl
    rw [Bool.and_eq_true, List.all_eq_true, beq_iff_eq] at h
    obtain ⟨hall, rfl⟩ := h
    refine ⟨(rootLeaves_sound hs c fuel hlisted ht hroot hl ht).trans List.count_le_length,
      fun j hj hjt => ?_⟩
    have hcount : l.count j = 0 :=
      List.count_eq_zero.2 fun hmem => hjt (by simpa using hall j hmem)
    exact Finset.card_eq_zero.1
      (Nat.le_zero.1 (hcount ▸ rootLeaves_sound hs c fuel hlisted ht hroot hl hj))

end Tree

/-- `checkTargets` checks every target. -/
theorem checkTarget_of_checkTargets {fuel : ℕ} {listed : List (List ℕ)} :
    ∀ {ws : List ℕ} {t₀ : ℕ}, checkTargets p c e fuel listed t₀ ws = true →
      ∀ k < ws.length, checkTarget p c e fuel listed (ws.getD k 0) (t₀ + k) = true
  | [], _, _, k, hk => by simp at hk
  | w :: ws, t₀, h, 0, _ => by
    rw [checkTargets, Bool.and_eq_true] at h
    simpa using h.1
  | w :: ws, t₀, h, k + 1, hk => by
    rw [checkTargets, Bool.and_eq_true] at h
    have := checkTarget_of_checkTargets h.2 k (by simpa using hk)
    have hk' : t₀ + 1 + k = t₀ + (k + 1) := by omega
    rw [hk'] at this
    simpa using this

/-- `checkTargets` on a concatenated list of claims splits into two runs, so that a class can be
checked in several pieces. -/
theorem checkTargets_append {fuel : ℕ} {listed : List (List ℕ)} :
    ∀ (ws₁ ws₂ : List ℕ) (t₀ : ℕ), checkTargets p c e fuel listed t₀ ws₁ = true →
      checkTargets p c e fuel listed (t₀ + ws₁.length) ws₂ = true →
      checkTargets p c e fuel listed t₀ (ws₁ ++ ws₂) = true
  | [], ws₂, t₀, _, h₂ => by simpa using h₂
  | w :: ws₁, ws₂, t₀, h₁, h₂ => by
    rw [checkTargets, Bool.and_eq_true] at h₁
    rw [List.cons_append, checkTargets, Bool.and_eq_true]
    refine ⟨h₁.1, checkTargets_append ws₁ ws₂ (t₀ + 1) h₁.2 ?_⟩
    have : t₀ + 1 + ws₁.length = t₀ + (w :: ws₁).length := by simp; omega
    rw [this]
    exact h₂

end Enumeration
