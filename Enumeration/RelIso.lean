import Enumeration.RelFields
import Enumeration.Conjugates
import Enumeration.Unramified
import Enumeration.Target

/-!
# Isomorphisms between the fields of a class with residue degree `f > 1`

Let `ν` be irreducible modulo `p` of degree `f`, `ζ` a root of `ν` in the separable closure of
`ℚ_[p]`, `A` the ring of integers of `ℚ_[p]⟮ζ⟯`, and `x` a root of a listed polynomial over `A`.

A `ℚ_[p]`-isomorphism `σ` from another such field `ℚ_[p]⟮ζ', y⟯` onto `ℚ_[p]⟮ζ, x⟯` maps
`ℚ_[p]⟮ζ'⟯` onto `ℚ_[p]⟮ζ⟯`. So the ring of integers `B` of `ℚ_[p]⟮ζ, x⟯` is an algebra over the
ring of integers `A'` of `ℚ_[p]⟮ζ'⟯` through `σ`, and for this structure `σ y` is a root in `B`
of the listed polynomial of `y`, while `x` is a root modulo `p ^ c` of its own polynomial with
`twist` applied to the coefficients, for the conjugate `s` of `conjs` that is congruent to
`σ⁻¹ ζ`. The soundness of the tree (`rootLeaves_sound`) applies to this structure.

* `mem_partition_relField`: `ℚ_[p]⟮ζ, x⟯` has degree `e f` and residue degree `f`.
* `card_le_count_of_twist`: the roots in `B`, for the structure through `σ`, of a listed
  polynomial `j` are counted by the leaves of the tree of the twist `s`.
* `isEmpty_algEquiv_relField`: the fields of two different listed polynomials are not
  isomorphic.
* `w_relField_le`: the field of the listed polynomial `t` has at most `w` automorphisms.
* `relClass_sound`: the three together, for a class accepted by the checker.
-/

noncomputable section

open Polynomial ValuativeRel IntermediateField IsDiscreteValuationRing MassFormula
  GeneralMassFormula

namespace Enumeration

attribute [local instance] Ideal.Quotient.field

/-! ### Generalities -/

/-- If two lists of coefficients are congruent term by term, so are their values. -/
theorem dvd_evalL_map_sub {B : Type*} [CommRing B] {σ τ : Type} (F : σ → B) (G : τ → B)
    (h : τ → σ) (d s : B) :
    ∀ l : List τ, (∀ a ∈ l, d ∣ F (h a) - G a) → d ∣ evalL F s (l.map h) - evalL G s l
  | [], _ => by simp
  | a :: l, hl => by
    have h1 := hl a List.mem_cons_self
    have h2 := dvd_evalL_map_sub F G h d s l fun b hb => hl b (List.mem_cons_of_mem _ hb)
    have h3 : evalL F s ((a :: l).map h) - evalL G s (a :: l) =
        (F (h a) - G a) + s * (evalL F s (l.map h) - evalL G s l) := by
      simp only [List.map_cons, evalL_cons]
      ring
    rw [h3]
    exact dvd_add h1 (Dvd.dvd.mul_left h2 s)

theorem exists_mem_of_forall₂ {α β : Type*} {R : α → β → Prop} :
    ∀ {l₁ : List α} {l₂ : List β}, List.Forall₂ R l₁ l₂ → ∀ {a : α}, a ∈ l₁ → ∃ b ∈ l₂, R a b
  | _, _, .nil, _, ha => by simp at ha
  | _, _, .cons h ht, a, ha => by
    rcases List.mem_cons.1 ha with rfl | ha
    · exact ⟨_, List.mem_cons_self, h⟩
    · obtain ⟨b, hb, hab⟩ := exists_mem_of_forall₂ ht ha
      exact ⟨b, List.mem_cons_of_mem _ hb, hab⟩

/-- A finite set whose elements are each related to a member of a list, where the elements
related to one member `a` are at most `g b` for the object `b` attached to `a`, has at most as
many elements as the sum of the `g b`. -/
theorem card_le_sum_of_forall₂ {α β γ : Type*} {R : α → β → Prop} (g : β → ℕ)
    (Rel : γ → α → Prop) :
    ∀ {l₁ : List α} {l₂ : List β}, List.Forall₂ R l₁ l₂ →
      (∀ a b, R a b → ∀ T : Finset γ, (∀ x ∈ T, Rel x a) → T.card ≤ g b) →
      ∀ T : Finset γ, (∀ x ∈ T, ∃ a ∈ l₁, Rel x a) → T.card ≤ (l₂.map g).sum
  | _, _, .nil, _, T, hT => by
    have : T = ∅ := Finset.eq_empty_of_forall_notMem fun x hx => by
      obtain ⟨a, ha, -⟩ := hT x hx
      simp at ha
    simp [this]
  | _, _, .cons (a := a) (b := b) h ht, hfib, T, hT => by
    classical
    have h1 := hfib a b h (T.filter fun x => Rel x a) fun x hx => (Finset.mem_filter.1 hx).2
    have h2 := card_le_sum_of_forall₂ g Rel ht
      (fun a' b' hab => hfib a' b' hab) (T.filter fun x => ¬ Rel x a)
      fun x hx => by
        obtain ⟨hxT, hxa⟩ := Finset.mem_filter.1 hx
        obtain ⟨a', ha', hxa'⟩ := hT x hxT
        rcases List.mem_cons.1 ha' with rfl | ha'
        · exact absurd hxa' hxa
        · exact ⟨a', ha', hxa'⟩
    rw [List.map_cons, List.sum_cons, ← Finset.card_filter_add_card_filter_not (fun x => Rel x a)]
    exact Nat.add_le_add h1 h2

variable {p : ℕ} [Fact p.Prime] {c e : ℕ} {nuR : List ℕ}

/-! ### Integers of subfields of the separable closure -/

section Integers

variable {E E' : IntermediateField ℚ_[p] (SeparableClosure ℚ_[p])}

/-- A `ℚ_[p]`-homomorphism between subfields of the separable closure maps integers to
integers. -/
def mapIntegers (φ : ↥E →ₐ[ℚ_[p]] ↥E') :
    ↥(MassFormula.integers E) →+* ↥(MassFormula.integers E') :=
  (AlgHom.mapIntegralClosure (φ.restrictScalars 𝒪[ℚ_[p]])).toRingHom

theorem coe_mapIntegers (φ : ↥E →ₐ[ℚ_[p]] ↥E') (a : ↥(MassFormula.integers E)) :
    ((mapIntegers φ a : ↥(MassFormula.integers E')) : ↥E') = φ (a : ↥E) := rfl

/-- The value in the separable closure of an integer of a subfield. -/
def intVal (E : IntermediateField ℚ_[p] (SeparableClosure ℚ_[p])) :
    ↥(MassFormula.integers E) →+* SeparableClosure ℚ_[p] :=
  (algebraMap ↥E (SeparableClosure ℚ_[p])).comp (algebraMap ↥(MassFormula.integers E) ↥E)

theorem intVal_apply (a : ↥(MassFormula.integers E)) :
    intVal E a = ((a : ↥E) : SeparableClosure ℚ_[p]) := rfl

theorem intVal_injective : Function.Injective (intVal E) := fun _ _ h =>
  Subtype.ext (Subtype.ext h)

theorem intVal_mapIntegers (φ : ↥E →ₐ[ℚ_[p]] ↥E') (a : ↥(MassFormula.integers E)) :
    intVal E' (mapIntegers φ a) = ((φ (a : ↥E) : ↥E') : SeparableClosure ℚ_[p]) := rfl

/-- A `ℚ_[p]`-homomorphism of subfields carries a root in the separable closure of a polynomial
over `𝒪[ℚ_[p]]` to a root. -/
theorem aeval_algHom_val (φ : ↥E →ₐ[ℚ_[p]] ↥E') {v : ↥E} {g : 𝒪[ℚ_[p]][X]}
    (hv : aeval (v : SeparableClosure ℚ_[p]) g = 0) :
    aeval ((φ v : ↥E') : SeparableClosure ℚ_[p]) g = 0 := by
  have hv' : aeval v g = 0 := by
    apply (algebraMap ↥E (SeparableClosure ℚ_[p])).injective
    rw [← aeval_algebraMap_apply, map_zero]
    exact hv
  have h := aeval_algHom_apply ((E'.val.comp φ).restrictScalars 𝒪[ℚ_[p]]) v g
  rw [hv', map_zero] at h
  exact h

end Integers

/-! ### The codes in the ring of integers of `ℚ_[p]⟮ζ⟯` -/

section Codes

variable {ζ : SeparableClosure ℚ_[p]} (hζ : aeval ζ (nuPoly p nuR) = 0)

/-- The interpretation of the codes of `grBase p c nuR` in the ring of integers of
`ℚ_[p]⟮ζ⟯`: the list `[a_{f-1}, …, a₀]` stands for `∑ aⱼ ζ ^ j`. -/
abbrev grι : List ℕ → ↥(MassFormula.integers ℚ_[p]⟮ζ⟯) :=
  evalR (fun n : ℕ => ((n : ℕ) : ↥(MassFormula.integers ℚ_[p]⟮ζ⟯))) (zetaInt hζ)

theorem intVal_zetaInt : intVal ℚ_[p]⟮ζ⟯ (zetaInt hζ) = ζ := rfl

theorem intVal_grι (a : List ℕ) :
    intVal ℚ_[p]⟮ζ⟯ (grι hζ a) = evalR (fun n : ℕ => (n : SeparableClosure ℚ_[p])) ζ a := by
  rw [grι, map_evalR, intVal_zetaInt]
  simp only [map_natCast]

/-- The image of a code under a ring homomorphism to the integers of another subfield. -/
theorem intVal_map_grι {E : IntermediateField ℚ_[p] (SeparableClosure ℚ_[p])}
    (g : ↥(MassFormula.integers ℚ_[p]⟮ζ⟯) →+* ↥(MassFormula.integers E)) (a : List ℕ) :
    intVal E (g (grι hζ a)) =
      evalR (fun n : ℕ => (n : SeparableClosure ℚ_[p])) (intVal E (g (zetaInt hζ))) a := by
  rw [grι, map_evalR, map_evalR]
  simp only [map_natCast]

/-- `ν(z) = 0` for an integer `z` of a subfield whose value is a root of `ν`. -/
theorem eval_nuA_of_intVal {E : IntermediateField ℚ_[p] (SeparableClosure ℚ_[p])}
    {z : ↥(MassFormula.integers E)} (hz : aeval (intVal E z) (nuPoly p nuR) = 0) :
    (nuA ↥(MassFormula.integers E) nuR).eval z = 0 := by
  apply intVal_injective
  rw [map_zero, ← hz, aeval_def, ← eval_map, map_monicPoly, ← eval₂_at_apply, ← eval_map,
    map_monicPoly]
  simp only [map_natCast]

end Codes

/-! ### The roots of `ν` in the separable closure -/

section Normal

variable (hirr : Irreducible (nuBar p nuR))

include hirr

/-- `ℚ_[p]⟮ζ⟯` contains every root of `ν`: it is the unramified extension of degree `f`. -/
theorem mem_adjoin_zeta_of_aeval_eq_zero {ζ₁ ζ₂ : SeparableClosure ℚ_[p]}
    (h₁ : aeval ζ₁ (nuPoly p nuR) = 0) (h₂ : aeval ζ₂ (nuPoly p nuR) = 0) : ζ₂ ∈ ℚ_[p]⟮ζ₁⟯ := by
  have : NeZero nuR.length := ⟨(length_pos_of_irreducible hirr).ne'⟩
  rw [adjoin_zeta_eq_unramifiedField hirr h₁, ← adjoin_zeta_eq_unramifiedField hirr h₂]
  exact mem_adjoin_simple_self ℚ_[p] ζ₂

/-- Two homomorphisms that agree on a root of `ν` agree on every root of `ν`. -/
theorem algHom_apply_eq_of_root {E E' : IntermediateField ℚ_[p] (SeparableClosure ℚ_[p])}
    (σ σ₀ : ↥E →ₐ[ℚ_[p]] ↥E') {u v : ↥E}
    (hu : aeval (u : SeparableClosure ℚ_[p]) (nuPoly p nuR) = 0)
    (hv : aeval (v : SeparableClosure ℚ_[p]) (nuPoly p nuR) = 0) (h : σ u = σ₀ u) :
    σ v = σ₀ v := by
  obtain ⟨r, s, hrs⟩ := (mem_adjoin_simple_iff ℚ_[p] (v : SeparableClosure ℚ_[p])).1
    (mem_adjoin_zeta_of_aeval_eq_zero hirr hu hv)
  have hv' : v = aeval u r / aeval u s := by
    apply Subtype.ext
    rw [hrs, IntermediateField.coe_div, ← IntermediateField.aeval_coe,
      ← IntermediateField.aeval_coe]
  rw [hv', map_div₀, map_div₀, ← aeval_algHom_apply σ u r, ← aeval_algHom_apply σ u s,
    ← aeval_algHom_apply σ₀ u r, ← aeval_algHom_apply σ₀ u s, h]

end Normal

/-! ### Membership in the partition -/

section Member

variable {ζ x : SeparableClosure ℚ_[p]} {phi : List (List ℕ)}

set_option synthInstance.maxHeartbeats 400000 in
-- Instance search in the `integralClosure` subtype and its quotients is expensive.
set_option maxHeartbeats 2000000 in
-- Same reason.
/-- `ℚ_[p]⟮ζ, x⟯` has degree `e f` and residue degree `f`. -/
theorem mem_partition_relField (he : 0 < e) (hnu : ∀ a ∈ nuR, a < p ^ c)
    (hirr : Irreducible (nuBar p nuR)) (hζ : aeval ζ (nuPoly p nuR) = 0)
    (hok : polyOK (grBase p c nuR) c e phi = true)
    (hx : aeval x (monicPoly (grι hζ) phi) = 0) :
    relField ζ x ∈ partition ℚ_[p] e nuR.length := by
  obtain ⟨hfin, -⟩ := finrank_relField_le hirr hζ (polyOK_length hok) hx
  obtain ⟨_, _, -, hfr, hcard⟩ := exists_relSetting he hnu hirr hζ hok hx
  refine ⟨hfr, ?_⟩
  have hquot : ∀ J : Ideal (B (relField ζ x)),
      J = IsLocalRing.maximalIdeal (B (relField ζ x)) →
      Nat.card (B (relField ζ x) ⧸ J) = p ^ nuR.length := by
    rintro J rfl
    exact hcard
  have h := Module.natCard_eq_pow_finrank (K := 𝒪[ℚ_[p]] ⧸ 𝓂[ℚ_[p]])
    (V := B (relField ζ x) ⧸ maximalIdealAbove (relField ζ x))
  rw [finrank_quotient_maximalIdealAbove, PadicFields.Qp.natCard_residueField,
    hquot _ (maximalIdealAbove_eq _)] at h
  exact (Nat.pow_right_injective (Fact.out : p.Prime).two_le h).symm

end Member

/-! ### The structure of algebra through an embedding of the base -/

section TwistSetting

variable {ζ x : SeparableClosure ℚ_[p]} {phi phi' : List (List ℕ)}

set_option synthInstance.maxHeartbeats 400000 in
-- Instance search in the `integralClosure` subtype is expensive.
set_option maxHeartbeats 4000000 in
-- Same reason.
/-- **The setting through an embedding of the base.** Let `x` be a root of a listed polynomial
over `ℚ_[p]⟮ζ⟯`, let `ψ` embed `ℚ_[p]⟮ζ'⟯` in `ℚ_[p]⟮ζ, x⟯`, and let `z'` be the integer of
`ℚ_[p]⟮ζ'⟯` that `ψ` sends to `ζ`. If a listed polynomial `φ'` over `ℚ_[p]⟮ζ'⟯` has a root `η₀`
in the ring of integers `B` of `ℚ_[p]⟮ζ, x⟯` for its structure of algebra through `ψ`, then this
structure is a setting of the checker, `x` is a uniformizer of `B`, the residue field of `B` has
`p ^ f` elements, and the coefficients over `ℚ_[p]⟮ζ⟯` are those over `ℚ_[p]⟮ζ'⟯` read at `z'`.
Both methods for root bounds (the trees and the power test) start from here. -/
theorem exists_twistSetting (he : 0 < e) (hnu : ∀ a ∈ nuR, a < p ^ c)
    (hirr : Irreducible (nuBar p nuR)) (hζ : aeval ζ (nuPoly p nuR) = 0)
    (hok : polyOK (grBase p c nuR) c e phi = true)
    (hx : aeval x (monicPoly (grι hζ) phi) = 0) {ζ' : SeparableClosure ℚ_[p]}
    (hζ' : aeval ζ' (nuPoly p nuR) = 0) (ψ : ↥ℚ_[p]⟮ζ'⟯ →ₐ[ℚ_[p]] ↥(relField ζ x))
    {z' : ↥(MassFormula.integers ℚ_[p]⟮ζ'⟯)}
    (hgz : intVal (relField ζ x) (mapIntegers ψ z') = ζ)
    (hok' : polyOK (grBase p c nuR) c e phi' = true)
    {η₀ : ↥(MassFormula.integers (relField ζ x))}
    (hη₀ : eval₂ (mapIntegers ψ) η₀ (monicPoly (grι hζ') phi') = 0) :
    ∃ (_ : IsDiscreteValuationRing ↥(MassFormula.integers ℚ_[p]⟮ζ'⟯))
      (_ : IsDiscreteValuationRing ↥(MassFormula.integers (relField ζ x))),
      letI := (mapIntegers ψ).toAlgebra
      Setting (grBase p c nuR) p c e ↥(MassFormula.integers ℚ_[p]⟮ζ'⟯)
        ↥(MassFormula.integers (relField ζ x)) (grι hζ') ∧
      addVal ↥(MassFormula.integers (relField ζ x)) (rootInt hx) = 1 ∧
      Nat.card (↥(MassFormula.integers (relField ζ x)) ⧸
        IsLocalRing.maximalIdeal ↥(MassFormula.integers (relField ζ x))) = p ^ nuR.length ∧
      ∀ a : List ℕ, mapIntegers ψ
          (evalR (fun n : ℕ => ((n : ℕ) : ↥(MassFormula.integers ℚ_[p]⟮ζ'⟯))) z' a) =
        toIntegers ζ x (grι hζ a) := by
  have hc : 0 < c := Nat.zero_lt_of_lt (polyOK_prec hok)
  have hf := length_pos_of_irreducible hirr
  obtain ⟨hA', hm'⟩ := unramifiedBase_model (c := c) hζ' hc hnu hirr
  obtain ⟨hfin, hle⟩ := finrank_relField_le hirr hζ (polyOK_length hok) hx
  have hfinU' : FiniteDimensional ℚ_[p] ↥ℚ_[p]⟮ζ'⟯ :=
    IntermediateField.adjoin.finiteDimensional (isIntegral_zeta hζ').tower_top
  have hB := isDiscreteValuationRing_integers (relField ζ x)
  have hcardA' : Nat.card (↥(MassFormula.integers ℚ_[p]⟮ζ'⟯) ⧸
      Ideal.span {((p : ℕ) : ↥(MassFormula.integers ℚ_[p]⟮ζ'⟯))}) = p ^ nuR.length := by
    rw [natCard_quotient_span_p, finrank_adjoin_zeta hirr hζ']
  -- the root `x` is a uniformizer of `B`
  have hπ1 : addVal ↥(MassFormula.integers (relField ζ x)) (rootInt hx) = 1 := by
    obtain ⟨_, _, hs0, -, -⟩ := exists_relSetting he hnu hirr hζ hok hx
    let _ := (toIntegers ζ x).toAlgebra
    exact addVal_root_eq_one hs0 hok (by rw [aeval_def]; exact eval₂_rootInt hx)
  -- the coefficients, through `ψ`
  have hval : ∀ a : List ℕ, mapIntegers ψ
      (evalR (fun n : ℕ => ((n : ℕ) : ↥(MassFormula.integers ℚ_[p]⟮ζ'⟯))) z' a) =
      toIntegers ζ x (grι hζ a) := by
    intro a
    have hl : intVal (relField ζ x) (mapIntegers ψ
        (evalR (fun n : ℕ => ((n : ℕ) : ↥(MassFormula.integers ℚ_[p]⟮ζ'⟯))) z' a)) =
        evalR (fun n : ℕ => (n : SeparableClosure ℚ_[p])) ζ a := by
      rw [map_evalR, map_evalR, hgz]
      simp only [map_natCast]
    have hr : intVal (relField ζ x) (toIntegers ζ x (grι hζ a)) =
        evalR (fun n : ℕ => (n : SeparableClosure ℚ_[p])) ζ a := by
      rw [intVal_map_grι hζ (toIntegers ζ x) a]
      rfl
    exact intVal_injective (hl.trans hr.symm)
  refine ⟨hA', hB, ?_⟩
  -- the structure of algebra through `ψ`
  let _ : Algebra ↥(MassFormula.integers ℚ_[p]⟮ζ'⟯) ↥(MassFormula.integers (relField ζ x)) :=
    (mapIntegers ψ).toAlgebra
  obtain ⟨hs', -, hres⟩ := setting_of_card hm' he hf hcardA'
    (natCard_quotient_span_p (relField ζ x)) hle (not_isUnit_natCast_p _) (natCast_p_ne_zero _)
    hok' (x := η₀) (by rw [aeval_def]; exact hη₀)
  exact ⟨hs', hπ1, hres, hval⟩

end TwistSetting

/-! ### The tree of a twist counts the roots for the twisted structure -/

section Twisted

variable {fuel : ℕ} {listed : List (List (List ℕ))} {trie : Trie (List ℕ)}
  (he : 0 < e) (hnu : ∀ a ∈ nuR, a < p ^ c) (hirr : Irreducible (nuBar p nuR))
  (hlisted : ∀ j < listed.length, polyOK (grBase p c nuR) c e (listed.getD j []) = true)
  (htrie : trieOK (grBase p c nuR) c e listed trie = true)
  {ζ x : SeparableClosure ℚ_[p]} (hζ : aeval ζ (nuPoly p nuR) = 0) {t : ℕ}
  (ht : t < listed.length) (hx : aeval x (monicPoly (grι hζ) (listed.getD t [])) = 0)

include he hnu hirr hlisted htrie ht hx

set_option synthInstance.maxHeartbeats 400000 in
-- Instance search in the `integralClosure` subtype is expensive.
set_option maxHeartbeats 4000000 in
-- Same reason.
/-- **The tree of a twist.** Let `ψ` embed `ℚ_[p]⟮ζ'⟯` in `ℚ_[p]⟮ζ, x⟯`, let `z'` be the integer
of `ℚ_[p]⟮ζ'⟯` that `ψ` sends to `ζ`, and `s` a code congruent to `z'` modulo `p ^ c`. If the tree
of the listed polynomial `t`, started from its polynomial twisted by `s`, has the leaves `L`,
then a listed polynomial `j` has at most `L.count j` roots in the ring of integers of
`ℚ_[p]⟮ζ, x⟯` for its structure of algebra through `ψ`. -/
theorem card_le_count_of_twist {ζ' : SeparableClosure ℚ_[p]}
    (hζ' : aeval ζ' (nuPoly p nuR) = 0) (ψ : ↥ℚ_[p]⟮ζ'⟯ →ₐ[ℚ_[p]] ↥(relField ζ x))
    {z' : ↥(MassFormula.integers ℚ_[p]⟮ζ'⟯)}
    (hgz : intVal (relField ζ x) (mapIntegers ψ z') = ζ) {s : List ℕ}
    (hs : (grBase p c nuR).ok s = true)
    (hsz : ((p : ℕ) : ↥(MassFormula.integers ℚ_[p]⟮ζ'⟯)) ^ c ∣ grι hζ' s - z') {L : List ℕ}
    (hL : rootLeaves (grBase p c nuR) c e fuel trie t
      ((listed.getD t []).map (twist (grBase p c nuR).ops s)) = some L)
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
  -- the coefficients of the twisted polynomial, through `ψ`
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
  have key := rootLeaves_sound hs' fuel hlisted htrie t hphi hπ1 hinv hL hj
  exact le_trans (Finset.card_le_card fun η hη =>
    mem_allRoots.2 (by rw [aeval_def]; exact hT η hη)) key

end Twisted

/-! ### Isomorphisms -/

section Iso

variable {ζ x ζ' y : SeparableClosure ℚ_[p]}

/-- `ζ` as an element of `ℚ_[p]⟮ζ, x⟯`. -/
def zetaRel (ζ x : SeparableClosure ℚ_[p]) : ↥(relField ζ x) :=
  ⟨ζ, adjoin_le_relField ζ x (mem_adjoin_simple_self ℚ_[p] ζ)⟩

/-- `x` as an element of `ℚ_[p]⟮ζ, x⟯`. -/
def xRel (ζ x : SeparableClosure ℚ_[p]) : ↥(relField ζ x) := ⟨x, mem_relField ζ x⟩

/-- The restriction to `ℚ_[p]⟮ζ'⟯` of a homomorphism from `ℚ_[p]⟮ζ', y⟯`. -/
abbrev baseHom (σ : ↥(relField ζ' y) →ₐ[ℚ_[p]] ↥(relField ζ x)) :
    ↥ℚ_[p]⟮ζ'⟯ →ₐ[ℚ_[p]] ↥(relField ζ x) :=
  σ.comp (IntermediateField.inclusion (adjoin_le_relField ζ' y))

theorem mapIntegers_comp_toIntegers (σ : ↥(relField ζ' y) →ₐ[ℚ_[p]] ↥(relField ζ x)) :
    (mapIntegers σ).comp (toIntegers ζ' y) = mapIntegers (baseHom σ) :=
  RingHom.ext fun _ => rfl

theorem intVal_mapIntegers_zetaInt (σ : ↥(relField ζ' y) →ₐ[ℚ_[p]] ↥(relField ζ x))
    (hζ' : aeval ζ' (nuPoly p nuR) = 0) :
    intVal (relField ζ x) (mapIntegers (baseHom σ) (zetaInt hζ')) =
      ((σ (zetaRel ζ' y) : ↥(relField ζ x)) : SeparableClosure ℚ_[p]) := rfl

set_option synthInstance.maxHeartbeats 400000 in
-- Instance search in the `integralClosure` subtype is expensive.
set_option maxHeartbeats 1000000 in
-- Same reason.
/-- The image under `σ` of a root of a listed polynomial is a root for the structure through
`σ`. -/
theorem eval₂_mapIntegers_rootInt (σ : ↥(relField ζ' y) →ₐ[ℚ_[p]] ↥(relField ζ x))
    {phi : List (List ℕ)} {ι : List ℕ → ↥(MassFormula.integers ℚ_[p]⟮ζ'⟯)}
    (hy : aeval y (monicPoly ι phi) = 0) :
    eval₂ (mapIntegers (baseHom σ)) (mapIntegers σ (rootInt hy)) (monicPoly ι phi) = 0 := by
  have h := hom_eval₂ (monicPoly ι phi) (toIntegers ζ' y) (mapIntegers σ) (rootInt hy)
  rw [eval₂_rootInt hy, map_zero, mapIntegers_comp_toIntegers] at h
  exact h.symm

/-- Two ring homomorphisms that agree on `ζ` give the same values to the polynomials of lists
of codes. -/
theorem eval₂_monicPoly_grι_congr {R : Type*} [CommRing R]
    (hζ : aeval ζ (nuPoly p nuR) = 0) {g₁ g₂ : ↥(MassFormula.integers ℚ_[p]⟮ζ⟯) →+* R}
    (h : g₁ (zetaInt hζ) = g₂ (zetaInt hζ)) (η : R) (phi : List (List ℕ)) :
    eval₂ g₁ η (monicPoly (grι hζ) phi) = eval₂ g₂ η (monicPoly (grι hζ) phi) := by
  rw [eval₂_monicPoly, eval₂_monicPoly]
  congr 2
  funext a
  rw [grι, map_evalR, map_evalR, h]
  simp only [map_natCast]

variable (hirr : Irreducible (nuBar p nuR))

include hirr

/-- For an isomorphism `σ` onto `ℚ_[p]⟮ζ, x⟯`, the element `σ⁻¹ ζ` is an integer of
`ℚ_[p]⟮ζ'⟯` and a root of `ν`. -/
theorem exists_preimage_zeta (hζ : aeval ζ (nuPoly p nuR) = 0)
    (hζ' : aeval ζ' (nuPoly p nuR) = 0) (σ : ↥(relField ζ' y) ≃ₐ[ℚ_[p]] ↥(relField ζ x)) :
    ∃ z' : ↥(MassFormula.integers ℚ_[p]⟮ζ'⟯),
      (nuA ↥(MassFormula.integers ℚ_[p]⟮ζ'⟯) nuR).eval z' = 0 ∧
      intVal ℚ_[p]⟮ζ'⟯ z' =
        ((σ.symm (zetaRel ζ x) : ↥(relField ζ' y)) : SeparableClosure ℚ_[p]) := by
  have hu : aeval ((σ.symm (zetaRel ζ x) : ↥(relField ζ' y)) : SeparableClosure ℚ_[p])
      (nuPoly p nuR) = 0 := aeval_algHom_val σ.symm.toAlgHom (v := zetaRel ζ x) hζ
  have hmem := mem_adjoin_zeta_of_aeval_eq_zero hirr hζ' hu
  have hu' : aeval (⟨_, hmem⟩ : ↥ℚ_[p]⟮ζ'⟯) (nuPoly p nuR) = 0 := by
    apply (algebraMap ↥ℚ_[p]⟮ζ'⟯ (SeparableClosure ℚ_[p])).injective
    rw [← aeval_algebraMap_apply, map_zero]
    exact hu
  exact ⟨integralRoot (psi := nuR.reverse) hu', eval_nuA_of_intVal hu, rfl⟩

/-- The code `s` is congruent modulo `p ^ c` to `σ⁻¹ ζ`, an integer of `ℚ_[p]⟮ζ'⟯`. -/
def ConjOf (hζ' : aeval ζ' (nuPoly p nuR) = 0) (c : ℕ)
    (σ : ↥(relField ζ' y) ≃ₐ[ℚ_[p]] ↥(relField ζ x)) (s : List ℕ) : Prop :=
  (grBase p c nuR).ok s = true ∧ ∃ z' : ↥(MassFormula.integers ℚ_[p]⟮ζ'⟯),
    (nuA ↥(MassFormula.integers ℚ_[p]⟮ζ'⟯) nuR).eval z' = 0 ∧
    intVal ℚ_[p]⟮ζ'⟯ z' =
      ((σ.symm (zetaRel ζ x) : ↥(relField ζ' y)) : SeparableClosure ℚ_[p]) ∧
    ((p : ℕ) : ↥(MassFormula.integers ℚ_[p]⟮ζ'⟯)) ^ c ∣ grι hζ' s - z'

omit hirr in
/-- The integer `σ⁻¹ ζ` is sent to `ζ` by the restriction of `σ`. -/
theorem intVal_mapIntegers_of_preimage (σ : ↥(relField ζ' y) ≃ₐ[ℚ_[p]] ↥(relField ζ x))
    {z' : ↥(MassFormula.integers ℚ_[p]⟮ζ'⟯)}
    (hz : intVal ℚ_[p]⟮ζ'⟯ z' =
      ((σ.symm (zetaRel ζ x) : ↥(relField ζ' y)) : SeparableClosure ℚ_[p])) :
    intVal (relField ζ x) (mapIntegers (baseHom σ.toAlgHom) z') = ζ := by
  have h1 : IntermediateField.inclusion (adjoin_le_relField ζ' y) (z' : ↥ℚ_[p]⟮ζ'⟯) =
      σ.symm (zetaRel ζ x) := Subtype.ext hz
  rw [intVal_mapIntegers]
  change ((σ (IntermediateField.inclusion (adjoin_le_relField ζ' y) (z' : ↥ℚ_[p]⟮ζ'⟯)) :
    ↥(relField ζ x)) : SeparableClosure ℚ_[p]) = ζ
  rw [h1, AlgEquiv.apply_symm_apply]
  rfl

/-- Every isomorphism has a conjugate in a list accepted by `conjOK`. -/
theorem exists_conjOf (hc : 0 < c) (hnu : ∀ a ∈ nuR, a < p ^ c) {conjs : List (List ℕ)}
    (hconj : conjOK p c nuR conjs = true) (hζ : aeval ζ (nuPoly p nuR) = 0)
    (hζ' : aeval ζ' (nuPoly p nuR) = 0) (σ : ↥(relField ζ' y) ≃ₐ[ℚ_[p]] ↥(relField ζ x)) :
    ∃ s ∈ conjs, ConjOf hζ' c σ s := by
  obtain ⟨z', hz', hzσ⟩ := exists_preimage_zeta hirr hζ hζ' σ
  obtain ⟨hA', hm'⟩ := unramifiedBase_model (c := c) hζ' hc hnu hirr
  obtain ⟨s, hs, hsok, hsz⟩ := exists_conj_of_root hm' hirr hc hconj hz'
  exact ⟨s, hs, hsok, z', hz', hzσ, hsz⟩

end Iso

/-! ### Root bounds: what a method must prove about a class -/

set_option synthInstance.maxHeartbeats 400000 in
-- Instance search in the `integralClosure` subtype is expensive.
set_option maxHeartbeats 1000000 in
-- Same reason.
/-- **A root bound for one twist.** `N j` bounds the number of roots of the listed polynomial
`j` in the ring of integers of the field `ℚ_[p]⟮ζ, x⟯` of the listed polynomial `t`, for its
structure of algebra through any embedding `ψ` of `ℚ_[p]⟮ζ'⟯` whose inverse sends `ζ` to an
integer congruent to the code `s` modulo `p ^ c`. -/
def TwistBound (p : ℕ) [Fact p.Prime] (c : ℕ) (nuR : List ℕ) (listed : List (List (List ℕ)))
    (t : ℕ) (s : List ℕ) (N : ℕ → ℕ) : Prop :=
  (grBase p c nuR).ok s = true →
  ∀ ⦃ζ x : SeparableClosure ℚ_[p]⦄ (hζ : aeval ζ (nuPoly p nuR) = 0),
    aeval x (monicPoly (grι hζ) (listed.getD t [])) = 0 →
    ∀ ⦃ζ' : SeparableClosure ℚ_[p]⦄ (hζ' : aeval ζ' (nuPoly p nuR) = 0)
      (ψ : ↥ℚ_[p]⟮ζ'⟯ →ₐ[ℚ_[p]] ↥(relField ζ x)) ⦃z' : ↥(MassFormula.integers ℚ_[p]⟮ζ'⟯)⦄,
      intVal (relField ζ x) (mapIntegers ψ z') = ζ →
      ((p : ℕ) : ↥(MassFormula.integers ℚ_[p]⟮ζ'⟯)) ^ c ∣ grι hζ' s - z' →
      ∀ ⦃j : ℕ⦄, j < listed.length → ∀ T : Finset ↥(MassFormula.integers (relField ζ x)),
        (∀ η ∈ T, eval₂ (mapIntegers ψ) η (monicPoly (grι hζ') (listed.getD j [])) = 0) →
        T.card ≤ N j

/-- **Root bounds for a class.** For every listed polynomial `t` there are root bounds `N_s`,
one for each conjugate `s`, which vanish at every other listed polynomial and whose values at
`t` add up to at most the claimed number of automorphisms. This is what a method (the tree of
`checkTargets`, the power test of the tame classes) proves about a list; everything else about
the class follows from it and from `classOK`. -/
def ClassBound (p : ℕ) [Fact p.Prime] (c : ℕ) (nuR : List ℕ) (conjs : List (List ℕ))
    (listed : List (List (List ℕ))) (ws : List ℕ) : Prop :=
  ∀ t < listed.length, ∃ Ns : List (ℕ → ℕ),
    List.Forall₂ (TwistBound p c nuR listed t) conjs Ns ∧
      (∀ N ∈ Ns, ∀ j, j ≠ t → N j = 0) ∧ (Ns.map fun N => N t).sum ≤ ws.getD t 0

section Bounds

variable {listed : List (List (List ℕ))} {conjs : List (List ℕ)} (he : 0 < e)
  (hnu : ∀ a ∈ nuR, a < p ^ c) (hirr : Irreducible (nuBar p nuR))
  (hconj : conjOK p c nuR conjs = true)
  (hlisted : ∀ j < listed.length, polyOK (grBase p c nuR) c e (listed.getD j []) = true)
  {ζ x : SeparableClosure ℚ_[p]} (hζ : aeval ζ (nuPoly p nuR) = 0) {t : ℕ}
  (ht : t < listed.length) (hx : aeval x (monicPoly (grι hζ) (listed.getD t [])) = 0)

include hnu hirr hlisted ht hx

set_option synthInstance.maxHeartbeats 400000 in
-- Instance search in the `integralClosure` subtype is expensive.
set_option maxHeartbeats 2000000 in
-- Same reason.
/-- The automorphisms `σ` of `ℚ_[p]⟮ζ, x⟯` with `σ⁻¹ ζ` congruent to one code `s` are at most
`N t` for a root bound `N` of the twist `s`: they agree on `ℚ_[p]⟮ζ⟯`, and the `σ x` are distinct
roots, for one structure of algebra, of the polynomial of `x`. -/
theorem card_fiber_le {s : List ℕ} {N : ℕ → ℕ} (hN : TwistBound p c nuR listed t s N)
    (T : Finset (↥(relField ζ x) ≃ₐ[ℚ_[p]] ↥(relField ζ x)))
    (hT : ∀ σ ∈ T, ConjOf hζ c σ s) : T.card ≤ N t := by
  classical
  rcases T.eq_empty_or_nonempty with rfl | ⟨σ₀, hσ₀⟩
  · simp
  obtain ⟨hsok, z₀, hz₀, hzσ₀, hsz₀⟩ := hT σ₀ hσ₀
  have hc : 0 < c := Nat.zero_lt_of_lt (polyOK_prec (hlisted t ht))
  obtain ⟨hA, hm⟩ := unramifiedBase_model (c := c) hζ hc hnu hirr
  -- every `σ` of the fibre agrees with `σ₀` at `ζ`
  have hagree : ∀ σ ∈ T, σ (zetaRel ζ x) = σ₀ (zetaRel ζ x) := by
    intro σ hσ
    obtain ⟨-, z, hz, hzσ, hsz⟩ := hT σ hσ
    have hdvd : ((p : ℕ) : ↥(MassFormula.integers ℚ_[p]⟮ζ⟯)) ∣ z - z₀ := by
      have h1 := dvd_sub hsz₀ hsz
      rw [sub_sub_sub_cancel_left] at h1
      exact (dvd_pow_self _ hc.ne').trans h1
    have hzz : z = z₀ := eq_of_root_of_dvd hirr hm.irreducible hz₀ hz hdvd
    have hsymm : σ.symm (zetaRel ζ x) = σ₀.symm (zetaRel ζ x) :=
      Subtype.ext (by rw [← hzσ, ← hzσ₀, hzz])
    have hu : aeval ((σ.symm (zetaRel ζ x) : ↥(relField ζ x)) : SeparableClosure ℚ_[p])
        (nuPoly p nuR) = 0 := aeval_algHom_val σ.symm.toAlgHom (v := zetaRel ζ x) hζ
    exact algHom_apply_eq_of_root hirr σ.toAlgHom σ₀.toAlgHom hu (v := zetaRel ζ x) hζ (by
      change σ (σ.symm (zetaRel ζ x)) = σ₀ (σ.symm (zetaRel ζ x))
      rw [AlgEquiv.apply_symm_apply, hsymm, AlgEquiv.apply_symm_apply])
  -- the roots `σ x`
  set F : (↥(relField ζ x) ≃ₐ[ℚ_[p]] ↥(relField ζ x)) →
      ↥(MassFormula.integers (relField ζ x)) :=
    fun σ => mapIntegers σ.toAlgHom (rootInt hx) with hF
  have hinj : Set.InjOn F T := by
    intro σ hσ τ hτ hστ
    have hxx : σ (xRel ζ x) = τ (xRel ζ x) :=
      congrArg (fun b : ↥(MassFormula.integers (relField ζ x)) => (b : ↥(relField ζ x))) hστ
    have hzz : σ (zetaRel ζ x) = τ (zetaRel ζ x) := (hagree σ hσ).trans (hagree τ hτ).symm
    apply AlgEquiv.coe_toAlgHom_injective
    refine algHom_ext_of_eq_adjoin ℚ_[p] (adjoin_adjoin_left ℚ_[p] {ζ} {x}) ?_
    intro v hv
    rcases hv with hv | hv
    · obtain rfl : v = ζ := hv
      exact hzz
    · obtain rfl : v = x := hv
      exact hxx
  have hroots : ∀ η ∈ T.image F, eval₂ (mapIntegers (baseHom σ₀.toAlgHom)) η
      (monicPoly (grι hζ) (listed.getD t [])) = 0 := by
    intro η hη
    obtain ⟨σ, hσ, rfl⟩ := Finset.mem_image.1 hη
    have hg : mapIntegers (baseHom σ₀.toAlgHom) (zetaInt hζ) =
        mapIntegers (baseHom σ.toAlgHom) (zetaInt hζ) := by
      apply intVal_injective
      rw [intVal_mapIntegers_zetaInt, intVal_mapIntegers_zetaInt]
      exact congrArg (fun v : ↥(relField ζ x) => (v : SeparableClosure ℚ_[p])) (hagree σ hσ).symm
    rw [eval₂_monicPoly_grι_congr hζ hg]
    exact eval₂_mapIntegers_rootInt σ.toAlgHom hx
  have hcount := hN hsok hζ hx hζ (baseHom σ₀.toAlgHom)
    (intVal_mapIntegers_of_preimage σ₀ hzσ₀) hsz₀ ht (T.image F) hroots
  rwa [Finset.card_image_of_injOn hinj] at hcount

include hconj

/-- **Non-isomorphism from root bounds.** If the root bounds of the listed polynomial `t` vanish
at another listed polynomial `j`, the field of `j` is not isomorphic to the field of `t`,
whatever the roots chosen. -/
theorem isEmpty_algEquiv_relField {Ns : List (ℕ → ℕ)}
    (hNs : List.Forall₂ (TwistBound p c nuR listed t) conjs Ns) {j : ℕ} (hj : j < listed.length)
    (hzero : ∀ N ∈ Ns, N j = 0) {ζ' y : SeparableClosure ℚ_[p]}
    (hζ' : aeval ζ' (nuPoly p nuR) = 0)
    (hy : aeval y (monicPoly (grι hζ') (listed.getD j [])) = 0) :
    IsEmpty (↥(relField ζ' y) ≃ₐ[ℚ_[p]] ↥(relField ζ x)) := by
  refine ⟨fun σ => ?_⟩
  have hc : 0 < c := Nat.zero_lt_of_lt (polyOK_prec (hlisted t ht))
  obtain ⟨s, hs, hsok, z', -, hzσ, hsz⟩ := exists_conjOf hirr hc hnu hconj hζ hζ' σ
  obtain ⟨N, hNmem, hN⟩ := exists_mem_of_forall₂ hNs hs
  have hcount := hN hsok hζ hx hζ' (baseHom σ.toAlgHom)
    (intVal_mapIntegers_of_preimage σ hzσ) hsz hj
    {mapIntegers σ.toAlgHom (rootInt hy)} (fun η hη => by
      rw [Finset.mem_singleton.1 hη]
      exact eval₂_mapIntegers_rootInt σ.toAlgHom hy)
  rw [Finset.card_singleton, hzero N hNmem] at hcount
  exact absurd hcount (by norm_num)

/-- **The automorphism bound from root bounds.** The field of the listed polynomial `t` has at
most as many automorphisms over `ℚ_[p]` as the values at `t` of its root bounds together. -/
theorem w_relField_le {Ns : List (ℕ → ℕ)}
    (hNs : List.Forall₂ (TwistBound p c nuR listed t) conjs Ns) :
    MassFormula.w (relField ζ x) ≤ (Ns.map fun N => N t).sum := by
  classical
  have hc : 0 < c := Nat.zero_lt_of_lt (polyOK_prec (hlisted t ht))
  obtain ⟨hfin, -⟩ := finrank_relField_le hirr hζ (polyOK_length (hlisted t ht)) hx
  have key := card_le_sum_of_forall₂ (fun N : ℕ → ℕ => N t)
    (fun (σ : ↥(relField ζ x) ≃ₐ[ℚ_[p]] ↥(relField ζ x)) (s : List ℕ) => ConjOf hζ c σ s) hNs
    (fun s N hN T hT => card_fiber_le hnu hirr hlisted hζ ht hx hN T hT) Finset.univ
    (fun σ _ => exists_conjOf hirr hc hnu hconj hζ hζ σ)
  rw [Finset.card_univ] at key
  rw [MassFormula.w, Nat.card_eq_fintype_card]
  exact key

end Bounds

/-! ### A whole class -/

omit [Fact p.Prime] in
theorem nu_lt_of_conjOK {conjs : List (List ℕ)} (h : conjOK p c nuR conjs = true) :
    ∀ a ∈ nuR, a < p ^ c := by
  simp only [conjOK, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
  exact h.1.1.1

/-- **The fields of a class with root bounds.** Let `ν` be irreducible modulo `p`, with
conjugates `conjs` accepted by `conjOK`, and let the list `listed` of Eisenstein polynomials of
degree `e` over `ℤ_p[ζ]` with claimed automorphism counts `ws` pass `classOK` and have root
bounds. Then for every root `ζ` of `ν` and every root `x` of the listed polynomial `t` in the
separable closure of `ℚ_[p]`: the field `ℚ_[p]⟮ζ, x⟯` has degree `e f` and residue degree `f`,
it has at most `ws[t]` automorphisms, and it is not isomorphic to the field of any other listed
polynomial. -/
theorem relClass_sound {listed : List (List (List ℕ))} {ws : List ℕ}
    {conjs : List (List ℕ)} (hirr : Irreducible (nuBar p nuR))
    (hconj : conjOK p c nuR conjs = true)
    (hclass : classOK (grBase p c nuR) (p ^ nuR.length) nuR.length c e listed ws = true)
    (hb : ClassBound p c nuR conjs listed ws) {t : ℕ} (ht : t < listed.length)
    {ζ x : SeparableClosure ℚ_[p]} (hζ : aeval ζ (nuPoly p nuR) = 0)
    (hx : aeval x (monicPoly (grι hζ) (listed.getD t [])) = 0) :
    relField ζ x ∈ partition ℚ_[p] e nuR.length ∧
      MassFormula.w (relField ζ x) ≤ ws.getD t 0 ∧
      ∀ j < listed.length, j ≠ t → ∀ (ζ' y : SeparableClosure ℚ_[p])
        (hζ' : aeval ζ' (nuPoly p nuR) = 0),
        aeval y (monicPoly (grι hζ') (listed.getD j [])) = 0 →
          IsEmpty (↥(relField ζ' y) ≃ₐ[ℚ_[p]] ↥(relField ζ x)) := by
  have he : 0 < e := lt_of_lt_of_le two_pos (classOK_two_le hclass)
  have hnu := nu_lt_of_conjOK hconj
  have hlisted : ∀ j < listed.length,
      polyOK (grBase p c nuR) c e (listed.getD j []) = true := fun j hj => classOK_polyOK hclass hj
  obtain ⟨Ns, hNs, hzero, hsum⟩ := hb t ht
  exact ⟨mem_partition_relField he hnu hirr hζ (hlisted t ht) hx,
    (w_relField_le hnu hirr hconj hlisted hζ ht hx hNs).trans hsum,
    fun j hj hjt ζ' y hζ' hy =>
      isEmpty_algEquiv_relField hnu hirr hconj hlisted hζ ht hx hNs hj
        (fun N hN => hzero N hN j hjt) hζ' hy⟩

/-- **The root bounds of the trees.** A list that passes `checkTargets`, for the twists by the
conjugates and with a trie accepted by `trieOK`, has root bounds: the numbers of leaves. -/
theorem classBound_of_checkTargets {fuel : ℕ} {listed : List (List (List ℕ))} {ws : List ℕ}
    {trie : Trie (List ℕ)} {conjs : List (List ℕ)} (hirr : Irreducible (nuBar p nuR))
    (hconj : conjOK p c nuR conjs = true)
    (hclass : classOK (grBase p c nuR) (p ^ nuR.length) nuR.length c e listed ws = true)
    (htrie : trieOK (grBase p c nuR) c e listed trie = true)
    (hcheck : checkTargets (grBase p c nuR) c e fuel (conjs.map (twist (grBase p c nuR).ops))
      trie listed 0 ws = true) : ClassBound p c nuR conjs listed ws := by
  intro t ht
  have he : 0 < e := lt_of_lt_of_le two_pos (classOK_two_le hclass)
  have hnu := nu_lt_of_conjOK hconj
  have hlisted : ∀ j < listed.length,
      polyOK (grBase p c nuR) c e (listed.getD j []) = true := fun j hj => classOK_polyOK hclass hj
  have h := checkTarget_of_checkTargets hcheck t (by rw [classOK_length hclass]; exact ht)
  rw [Nat.zero_add] at h
  obtain ⟨Ls, h1, h2, h3⟩ := checkTarget_elim h
  rw [List.forall₂_map_left_iff] at h1
  refine ⟨Ls.map fun L j => L.count j, List.forall₂_map_right_iff.2 (h1.imp ?_), ?_, ?_⟩
  · intro s L hL hsok ζ x hζ hx ζ' hζ' ψ z' hgz hsz j hj T hT
    exact card_le_count_of_twist he hnu hirr hlisted htrie hζ ht hx hζ' ψ hgz hsok hsz hL hj T hT
  · intro N hN j hjt
    obtain ⟨L, hL, rfl⟩ := List.mem_map.1 hN
    exact List.count_eq_zero.2 fun hmem => hjt (h2 L hL j hmem)
  · rw [List.map_map, ← h3]
    exact List.sum_le_sum fun L _ => List.count_le_length

end Enumeration

end
