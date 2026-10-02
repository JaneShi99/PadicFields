import GeneralMassFormula.BaseCompatibility

/-!
# The unramified extension of degree `f`

Step G2c of the general mass formula. Let `K` be a nonarchimedean local field with residue field
`𝓀[K]` of cardinality `q`, and `f ≥ 1`.

* `residuePoly K f` is a monic irreducible polynomial of degree `f` over `𝓀[K]` (the minimal
  polynomial of a primitive element of an extension of degree `f`), and `liftPoly K f` is a monic
  lift to `𝒪[K]`, irreducible and separable over `K` (`irreducible_liftPolyK`,
  `separable_liftPolyK`): separability of the reduction forces the derivative to be nonzero.
* `unramifiedField K f = K⟮x⟯` for a root `x` of the lift in the separable closure. It has degree
  `f` (`finrank_unramifiedField`) and residue degree `f` (`inertiaDeg_unramifiedField`): the
  residue field contains a copy of `𝓀[K][X]/(residuePoly)`, so it has at least `q ^ f` elements,
  while `f(K_f) ≤ [K_f : K] = f`. Hence `e(K_f) = 1` (`ramificationIdx_unramifiedField`).

* **Hensel's lemma** on the integers of any finite extension `E` with a compatible local-field
  structure (`exists_eval_eq_zero_of_residue`, from Mathlib's `IsAdicComplete 𝓂[E] 𝒪[E]`), and
  the existence of a root of an irreducible polynomial of degree `f` over `𝓀[K]` in every
  extension with `q ^ f` elements (`exists_aeval_eq_zero_of_natCard`).
* **Normality** (`mem_unramifiedField_of_aeval_eq_zero`): every root of the lift in the separable
  closure lies in `K_f`, since the `f` roots of the residue polynomial in `𝓀[K_f]` lift to `f`
  distinct roots in `K_f`.
* **Inclusion and uniqueness**: `K_f ≤ E` for every finite subextension `E` of residue degree `f`
  (`unramifiedField_le`), and an unramified subextension of degree `f` is `K_f`
  (`eq_unramifiedField`).

The relative statement that `E` is totally ramified over `K_f` belongs to the tower step.
-/

noncomputable section

open ValuativeRel MassFormula Polynomial IsLocalRing

namespace GeneralMassFormula

attribute [local instance] Ideal.Quotient.field

/-! ### A monic irreducible polynomial of each degree over the residue field, and its lift -/

section ResiduePolynomial

variable {K : Type*} [Field K] [ValuativeRel K] [UniformSpace K] [IsNonarchimedeanLocalField K]
variable (K) (f : ℕ) [NeZero f]

/-- There is a monic irreducible polynomial of degree `f` over the residue field: the minimal
polynomial of a primitive element of an extension of degree `f`. -/
theorem exists_monic_irreducible_natDegree_eq :
    ∃ g : 𝓀[K][X], g.Monic ∧ Irreducible g ∧ g.natDegree = f := by
  have : Fact (ringChar 𝓀[K]).Prime := ⟨CharP.char_is_prime 𝓀[K] (ringChar 𝓀[K])⟩
  have : FiniteDimensional 𝓀[K] (FiniteField.Extension 𝓀[K] (ringChar 𝓀[K]) f) :=
    Module.finite_of_finrank_pos (by rw [FiniteField.finrank_extension]; exact NeZero.pos f)
  obtain ⟨α, hα⟩ :=
    Field.exists_primitive_element 𝓀[K] (FiniteField.Extension 𝓀[K] (ringChar 𝓀[K]) f)
  have hint : IsIntegral 𝓀[K] α := IsIntegral.of_finite _ _
  refine ⟨minpoly 𝓀[K] α, minpoly.monic hint, minpoly.irreducible hint, ?_⟩
  rw [← IntermediateField.adjoin.finrank hint, hα, IntermediateField.finrank_top',
    FiniteField.finrank_extension]

variable {K f}

/-- A monic polynomial over the residue field lifts to a monic polynomial over `𝒪[K]` of the same
degree. -/
theorem exists_monic_lift {gbar : 𝓀[K][X]} (hmon : gbar.Monic) :
    ∃ g : 𝒪[K][X], g.Monic ∧ g.map (residue 𝒪[K]) = gbar ∧ g.natDegree = gbar.natDegree := by
  obtain ⟨g, hg, hdeg, hgm⟩ := lifts_and_natDegree_eq_and_monic
    ((lifts_iff_coeff_lifts _).2 fun n => residue_surjective _) hmon
  exact ⟨g, hgm, hg, hdeg⟩

/-- A monic polynomial over `𝒪[K]` whose reduction is irreducible is irreducible over `K`. -/
theorem irreducible_map_of_irreducible_map_residue {g : 𝒪[K][X]} (hmon : g.Monic)
    (hirr : Irreducible (g.map (residue 𝒪[K]))) : Irreducible (g.map (algebraMap 𝒪[K] K)) :=
  (hmon.irreducible_iff_irreducible_map_fraction_map (K := K)).1
    (hmon.irreducible_of_irreducible_map _ _ hirr)

/-- A monic polynomial over `𝒪[K]` whose reduction is irreducible is separable over `K`: its
derivative is nonzero because the derivative of the reduction is. -/
theorem separable_map_of_irreducible_map_residue {g : 𝒪[K][X]} (hmon : g.Monic)
    (hirr : Irreducible (g.map (residue 𝒪[K]))) : (g.map (algebraMap 𝒪[K] K)).Separable := by
  rw [separable_iff_derivative_ne_zero (irreducible_map_of_irreducible_map_residue hmon hirr),
    derivative_map]
  intro h
  rw [Polynomial.map_eq_zero_iff (IsFractionRing.injective 𝒪[K] K)] at h
  refine (separable_iff_derivative_ne_zero hirr).1 (PerfectField.separable_of_irreducible hirr) ?_
  rw [derivative_map, h, Polynomial.map_zero]

variable (K f)

/-- A chosen monic irreducible polynomial of degree `f` over the residue field. -/
def residuePoly : 𝓀[K][X] := Classical.choose (exists_monic_irreducible_natDegree_eq K f)

theorem residuePoly_monic : (residuePoly K f).Monic :=
  (Classical.choose_spec (exists_monic_irreducible_natDegree_eq K f)).1

theorem irreducible_residuePoly : Irreducible (residuePoly K f) :=
  (Classical.choose_spec (exists_monic_irreducible_natDegree_eq K f)).2.1

theorem natDegree_residuePoly : (residuePoly K f).natDegree = f :=
  (Classical.choose_spec (exists_monic_irreducible_natDegree_eq K f)).2.2

/-- A chosen monic lift of `residuePoly K f` to `𝒪[K]`. -/
def liftPoly : 𝒪[K][X] := Classical.choose (exists_monic_lift (residuePoly_monic K f))

theorem liftPoly_monic : (liftPoly K f).Monic :=
  (Classical.choose_spec (exists_monic_lift (residuePoly_monic K f))).1

theorem map_liftPoly : (liftPoly K f).map (residue 𝒪[K]) = residuePoly K f :=
  (Classical.choose_spec (exists_monic_lift (residuePoly_monic K f))).2.1

theorem natDegree_liftPoly : (liftPoly K f).natDegree = f :=
  (Classical.choose_spec (exists_monic_lift (residuePoly_monic K f))).2.2.trans
    (natDegree_residuePoly K f)

/-- The lift, as a polynomial over `K`. -/
abbrev liftPolyK : K[X] := (liftPoly K f).map (algebraMap 𝒪[K] K)

theorem liftPolyK_monic : (liftPolyK K f).Monic := (liftPoly_monic K f).map _

theorem natDegree_liftPolyK : (liftPolyK K f).natDegree = f := by
  rw [liftPolyK, natDegree_map_eq_of_injective (IsFractionRing.injective 𝒪[K] K),
    natDegree_liftPoly]

theorem irreducible_liftPolyK : Irreducible (liftPolyK K f) :=
  irreducible_map_of_irreducible_map_residue (liftPoly_monic K f)
    (by rw [map_liftPoly]; exact irreducible_residuePoly K f)

theorem separable_liftPolyK : (liftPolyK K f).Separable :=
  separable_map_of_irreducible_map_residue (liftPoly_monic K f)
    (by rw [map_liftPoly]; exact irreducible_residuePoly K f)

theorem degree_liftPolyK_ne_zero : (liftPolyK K f).degree ≠ 0 := by
  rw [degree_eq_natDegree (liftPolyK_monic K f).ne_zero, natDegree_liftPolyK]
  exact_mod_cast NeZero.ne f

end ResiduePolynomial

/-! ### The unramified extension of degree `f` -/

section Construction

variable {K : Type*} [Field K] [ValuativeRel K] [UniformSpace K] [IsUniformAddGroup K]
  [IsNonarchimedeanLocalField K]
variable (K) (f : ℕ) [NeZero f]

/-- A chosen root of `liftPoly K f` in the separable closure. -/
def unramifiedGen : SeparableClosure K :=
  Classical.choose (IsSepClosed.exists_aeval_eq_zero (SeparableClosure K) (liftPolyK K f)
    (degree_liftPolyK_ne_zero K f) (separable_liftPolyK K f))

omit [IsUniformAddGroup K] in
theorem aeval_unramifiedGen : aeval (unramifiedGen K f) (liftPolyK K f) = 0 :=
  Classical.choose_spec (IsSepClosed.exists_aeval_eq_zero (SeparableClosure K) (liftPolyK K f)
    (degree_liftPolyK_ne_zero K f) (separable_liftPolyK K f))

omit [IsUniformAddGroup K] in
theorem aeval_unramifiedGen' : aeval (unramifiedGen K f) (liftPoly K f) = 0 := by
  rw [← aeval_map_algebraMap K]
  exact aeval_unramifiedGen K f

omit [IsUniformAddGroup K] in
theorem isIntegral_unramifiedGen : IsIntegral 𝒪[K] (unramifiedGen K f) :=
  ⟨liftPoly K f, liftPoly_monic K f, aeval_unramifiedGen' K f⟩

omit [IsUniformAddGroup K] in
theorem minpoly_unramifiedGen : liftPolyK K f = minpoly K (unramifiedGen K f) :=
  minpoly.eq_of_irreducible_of_monic (irreducible_liftPolyK K f) (aeval_unramifiedGen K f)
    (liftPolyK_monic K f)

/-- The unramified extension of degree `f` of `K` inside the separable closure. -/
def unramifiedField : IntermediateField K (SeparableClosure K) :=
  IntermediateField.adjoin K {unramifiedGen K f}

omit [IsUniformAddGroup K] in
theorem finrank_unramifiedField : Module.finrank K (unramifiedField K f) = f := by
  rw [unramifiedField, IntermediateField.adjoin.finrank (isIntegral_unramifiedGen K f).tower_top,
    ← minpoly_unramifiedGen, natDegree_liftPolyK]

instance : FiniteDimensional K (unramifiedField K f) :=
  Module.finite_of_finrank_pos (by rw [finrank_unramifiedField]; exact NeZero.pos f)

/-- The generator, as an element of `unramifiedField K f`. -/
def unramifiedGen' : unramifiedField K f := IntermediateField.AdjoinSimple.gen K (unramifiedGen K f)

omit [IsUniformAddGroup K] in
theorem coe_unramifiedGen' : (unramifiedGen' K f : SeparableClosure K) = unramifiedGen K f := rfl

omit [IsUniformAddGroup K] in
theorem aeval_unramifiedGen'' : aeval (unramifiedGen' K f) (liftPoly K f) = 0 :=
  (algebraMap (unramifiedField K f) (SeparableClosure K)).injective
    (by rw [← aeval_algebraMap_apply, map_zero]; exact aeval_unramifiedGen' K f)

omit [IsUniformAddGroup K] in
theorem isIntegral_unramifiedGen' : IsIntegral 𝒪[K] (unramifiedGen' K f) :=
  ⟨liftPoly K f, liftPoly_monic K f, aeval_unramifiedGen'' K f⟩

/-- The residue degree of `unramifiedField K f` is at most `f`, its degree. -/
theorem inertiaDeg_unramifiedField_le :
    (maximalIdealAbove (unramifiedField K f)).inertiaDeg 𝒪[K] ≤ f := by
  have h := ramificationIdx_mul_inertiaDeg (unramifiedField K f)
  rw [finrank_unramifiedField] at h
  calc (maximalIdealAbove (unramifiedField K f)).inertiaDeg 𝒪[K]
      ≤ ramificationIdx (unramifiedField K f) *
          (maximalIdealAbove (unramifiedField K f)).inertiaDeg 𝒪[K] :=
        Nat.le_mul_of_pos_left _ (ramificationIdx_pos _)
    _ = f := h

end Construction

/-! ### Hensel's lemma on the integers of a finite extension -/

section Hensel

variable {K : Type*} [Field K] [ValuativeRel K] [UniformSpace K] [IsNonarchimedeanLocalField K]
variable {E : Type*} [Field E] [Algebra K E] [ValuativeRel E] [UniformSpace E]
  [IsUniformAddGroup E] [IsNonarchimedeanLocalField E] [ValuativeExtension K E]

omit [UniformSpace K] [IsNonarchimedeanLocalField K] [UniformSpace E] [IsUniformAddGroup E]
  [IsNonarchimedeanLocalField E] in
/-- The structure maps `𝒪[K] → 𝒪[E] → E` compose to `𝒪[K] → E`. -/
theorem algebraMap_integer_comp :
    (algebraMap 𝒪[E] E).comp (algebraMap 𝒪[K] 𝒪[E]) = algebraMap 𝒪[K] E :=
  RingHom.ext fun _ => rfl

omit [UniformSpace K] [IsNonarchimedeanLocalField K] [UniformSpace E] [IsUniformAddGroup E]
  [IsNonarchimedeanLocalField E] in
/-- A root in `𝒪[E]` of a polynomial over `𝒪[K]` is a root in `E` of the polynomial over `K`. -/
theorem aeval_algebraMap_of_eval_map_eq_zero {g : 𝒪[K][X]} {a : 𝒪[E]}
    (h : (g.map (algebraMap 𝒪[K] 𝒪[E])).eval a = 0) :
    aeval (algebraMap 𝒪[E] E a) (g.map (algebraMap 𝒪[K] K)) = 0 := by
  rw [aeval_map_algebraMap, aeval_def, ← algebraMap_integer_comp, ← hom_eval₂, ← eval_map, h,
    map_zero]

/-- The residue field of `E` as a `𝓀[K]`-algebra, through the local homomorphism
`𝒪[K] → 𝒪[E]`. It is fixed by name because Mathlib offers two such instances. -/
abbrev residueAlgebra : Algebra 𝓀[K] 𝓀[E] := Ideal.Quotient.algebraOfLiesOver 𝓂[E] 𝓂[K]

attribute [local instance] residueAlgebra

omit [IsUniformAddGroup E] in
/-- Reduction modulo `𝓂[E]` commutes with evaluating a polynomial over `𝒪[K]`. -/
theorem residue_eval_map (g : 𝒪[K][X]) (a : 𝒪[E]) :
    residue 𝒪[E] ((g.map (algebraMap 𝒪[K] 𝒪[E])).eval a) =
      aeval (residue 𝒪[E] a) (g.map (residue 𝒪[K])) := by
  rw [aeval_def, eval₂_map, eval_map, hom_eval₂]
  rfl

/-- **Hensel's lemma.** A simple root modulo `𝓂[E]` of a monic polynomial over `𝒪[K]` lifts to a
root in `𝒪[E]` with the same residue. -/
theorem exists_eval_eq_zero_of_residue {g : 𝒪[K][X]} (hmon : g.Monic) {a₀ : 𝒪[E]}
    (h₁ : aeval (residue 𝒪[E] a₀) (g.map (residue 𝒪[K])) = 0)
    (h₂ : aeval (residue 𝒪[E] a₀) (derivative (g.map (residue 𝒪[K]))) ≠ 0) :
    ∃ a : 𝒪[E], (g.map (algebraMap 𝒪[K] 𝒪[E])).eval a = 0 ∧ residue 𝒪[E] a = residue 𝒪[E] a₀ := by
  obtain ⟨a, ha, haa₀⟩ := HenselianRing.is_henselian (I := 𝓂[E]) (g.map (algebraMap 𝒪[K] 𝒪[E]))
    (hmon.map _) a₀
    (by rw [← Ideal.Quotient.eq_zero_iff_mem]; exact (residue_eval_map g a₀).trans h₁)
    (by
      refine (isUnit_iff_ne_zero (G₀ := 𝒪[E] ⧸ 𝓂[E])).2 ?_
      rw [derivative_map]
      exact (residue_eval_map (derivative g) a₀).trans_ne (by rwa [← derivative_map]))
  exact ⟨a, ha, (Ideal.Quotient.eq (I := 𝓂[E])).2 haa₀⟩

end Hensel

/-! ### Roots of the residue polynomial in a field with `q ^ f` elements -/

section Roots

variable {K : Type*} [Field K] [ValuativeRel K] [UniformSpace K] [IsNonarchimedeanLocalField K]

/-- An irreducible polynomial of degree `f` over the residue field `𝓀[K]` splits in every field
extension of `𝓀[K]` with `q ^ f` elements: it divides `X ^ (q ^ f) - X`, whose roots are all the
elements of that field. -/
theorem splits_map_of_natCard {F : Type*} [Field F] [Algebra 𝓀[K] F] [Finite F] {gbar : 𝓀[K][X]}
    (hirr : Irreducible gbar) (hcard : Nat.card F = Nat.card 𝓀[K] ^ gbar.natDegree) :
    (gbar.map (algebraMap 𝓀[K] F)).Splits := by
  have : Fintype F := Fintype.ofFinite F
  have hdvd : gbar ∣ X ^ Nat.card 𝓀[K] ^ gbar.natDegree - X :=
    hirr.natDegree_dvd_iff_dvd_X_pow_card_pow_sub_X.1 dvd_rfl
  have hne : (X ^ Nat.card 𝓀[K] ^ gbar.natDegree - X : 𝓀[K][X]) ≠ 0 :=
    FiniteField.X_pow_card_pow_sub_X_ne_zero _ (hirr.natDegree_pos.ne') Finite.one_lt_card
  refine Splits.of_dvd ?_ (Polynomial.map_ne_zero hne) (Polynomial.map_dvd _ hdvd)
  rw [Polynomial.map_sub, Polynomial.map_pow, map_X, ← hcard, Nat.card_eq_fintype_card,
    splits_iff_card_roots, FiniteField.roots_X_pow_card_sub_X,
    FiniteField.X_pow_card_sub_X_natDegree_eq F Fintype.one_lt_card]
  exact Finset.card_univ

theorem exists_aeval_eq_zero_of_natCard {F : Type*} [Field F] [Algebra 𝓀[K] F] [Finite F]
    {gbar : 𝓀[K][X]} (hirr : Irreducible gbar)
    (hcard : Nat.card F = Nat.card 𝓀[K] ^ gbar.natDegree) : ∃ y : F, aeval y gbar = 0 := by
  obtain ⟨y, hy⟩ := (splits_map_of_natCard hirr hcard).exists_eval_eq_zero (by
    rw [degree_map, degree_eq_natDegree hirr.ne_zero]
    exact_mod_cast hirr.natDegree_pos.ne')
  exact ⟨y, by rwa [eval_map, ← aeval_def] at hy⟩

end Roots

/-! ### The residue degree of `unramifiedField K f`, and its normality -/

section Invariants

variable {K : Type*} [Field K] [ValuativeRel K] [UniformSpace K] [IsUniformAddGroup K]
  [IsNonarchimedeanLocalField K]
variable (K) (f : ℕ) [NeZero f]

set_option synthInstance.maxHeartbeats 400000 in
-- Instance search on the residue field of `unramifiedField K f` is expensive.
set_option maxHeartbeats 1000000 in
-- Same reason.
/-- The residue field of `unramifiedField K f` contains a copy of `𝓀[K][X]/(residuePoly K f)`,
so it has at least `q ^ f` elements. -/
theorem le_inertiaDeg_unramifiedField :
    f ≤ (maximalIdealAbove (unramifiedField K f)).inertiaDeg 𝒪[K] := by
  let L := unramifiedField K f
  let _ := extValuativeRel K L
  let _ := extUniformSpace K L
  have := ext_isUniformAddGroup K L
  have := ext_isNonarchimedeanLocalField K L
  have := ext_valuativeExtension K L
  have : Fact (Irreducible (residuePoly K f)) := ⟨irreducible_residuePoly K f⟩
  have : Module.Finite 𝓀[K] (AdjoinRoot (residuePoly K f)) :=
    (residuePoly_monic K f).finite_adjoinRoot
  let _ : Algebra 𝓀[K] 𝓀[L] := residueAlgebra
  -- the generator, as an element of `𝒪[L]`, is a root of the lift
  have hx : unramifiedGen' K f ∈ 𝒪[L] :=
    (Valuation.mem_integer_iff _ _).2
      ((isIntegral_iff_valuation_le_one K L _).1 (isIntegral_unramifiedGen' K f))
  have hξ : ((liftPoly K f).map (algebraMap 𝒪[K] 𝒪[L])).eval ⟨unramifiedGen' K f, hx⟩ = 0 := by
    refine Subtype.ext ?_
    change algebraMap 𝒪[L] L _ = 0
    rw [eval_map, hom_eval₂, algebraMap_integer_comp]
    exact aeval_unramifiedGen'' K f
  -- the residue of the generator is a root of `residuePoly K f`, which embeds the field
  -- `𝓀[K][X]/(residuePoly K f)` into the residue field of `L`
  let φ : AdjoinRoot (residuePoly K f) →ₐ[𝓀[K]] 𝓀[L] :=
    AdjoinRoot.liftAlgHom _ (Algebra.ofId _ _) (residue 𝒪[L] ⟨unramifiedGen' K f, hx⟩) (by
      change aeval (residue 𝒪[L] ⟨unramifiedGen' K f, hx⟩) (residuePoly K f) = 0
      rw [← map_liftPoly, ← residue_eval_map, hξ, map_zero])
  have hfr : Module.finrank 𝓀[K] (AdjoinRoot (residuePoly K f)) = f :=
    finrank_quotient_span_eq_natDegree.trans (natDegree_residuePoly K f)
  have hle := Nat.card_le_card_of_injective φ φ.toRingHom.injective
  rw [Module.natCard_eq_pow_finrank (K := 𝓀[K]) (V := AdjoinRoot (residuePoly K f)), hfr,
    natCard_residueField] at hle
  exact (Nat.pow_le_pow_iff_right (one_lt_q K)).1 hle

/-- **The residue degree of `unramifiedField K f` is `f`.** -/
theorem inertiaDeg_unramifiedField :
    (maximalIdealAbove (unramifiedField K f)).inertiaDeg 𝒪[K] = f :=
  le_antisymm (inertiaDeg_unramifiedField_le K f) (le_inertiaDeg_unramifiedField K f)

/-- `unramifiedField K f` is unramified: `e = 1`. -/
theorem ramificationIdx_unramifiedField : ramificationIdx (unramifiedField K f) = 1 := by
  have h := ramificationIdx_mul_inertiaDeg (unramifiedField K f)
  rw [inertiaDeg_unramifiedField, finrank_unramifiedField] at h
  exact (mul_eq_right₀ (NeZero.ne f)).1 h

end Invariants

/-! ### Normality, the inclusion `K_f ≤ E`, and uniqueness -/

section Uniqueness

variable {K : Type*} [Field K] [ValuativeRel K] [UniformSpace K] [IsUniformAddGroup K]
  [IsNonarchimedeanLocalField K]
variable (K) (f : ℕ) [NeZero f]

set_option synthInstance.maxHeartbeats 400000 in
-- Instance search on the residue field of `unramifiedField K f` is expensive.
set_option maxHeartbeats 1000000 in
-- Same reason.
/-- **Normality.** Every root of `liftPolyK K f` in the separable closure lies in
`unramifiedField K f`: the `f` roots of the residue polynomial in the residue field lift by
Hensel's lemma to `f` distinct roots in `unramifiedField K f`, which is all of them. -/
theorem mem_unramifiedField_of_aeval_eq_zero {y : SeparableClosure K}
    (hy : aeval y (liftPolyK K f) = 0) : y ∈ unramifiedField K f := by
  classical
  set L := unramifiedField K f with hL
  let _ := extValuativeRel K L
  let _ := extUniformSpace K L
  have := ext_isUniformAddGroup K L
  have := ext_isNonarchimedeanLocalField K L
  have := ext_valuativeExtension K L
  let _ : Algebra 𝓀[K] 𝓀[L] := residueAlgebra
  have hsep : (residuePoly K f).Separable :=
    PerfectField.separable_of_irreducible (irreducible_residuePoly K f)
  -- the residue polynomial has `f` roots in the residue field of `L`
  have hcard₁ : Fintype.card ((residuePoly K f).rootSet 𝓀[L]) = f :=
    (card_rootSet_eq_natDegree hsep (splits_map_of_natCard (irreducible_residuePoly K f)
      (by rw [natCard_residueField, inertiaDeg_unramifiedField, natDegree_residuePoly]))).trans
      (natDegree_residuePoly K f)
  -- each of them lifts to a root of the lift in `𝒪[L]`
  have hlift : ∀ z ∈ (residuePoly K f).rootSet 𝓀[L], ∃ a : 𝒪[L],
      ((liftPoly K f).map (algebraMap 𝒪[K] 𝒪[L])).eval a = 0 ∧ residue 𝒪[L] a = z := by
    intro z hz
    obtain ⟨a₀, rfl⟩ := residue_surjective z
    rw [mem_rootSet] at hz
    exact exists_eval_eq_zero_of_residue (liftPoly_monic K f) (by rw [map_liftPoly]; exact hz.2)
      (by rw [map_liftPoly]; exact hsep.aeval_derivative_ne_zero hz.2)
  choose lift hlift_root hlift_res using hlift
  let F : (residuePoly K f).rootSet 𝓀[L] → (liftPolyK K f).rootSet L := fun z =>
    ⟨algebraMap 𝒪[L] L (lift z.1 z.2), (mem_rootSet).2 ⟨(liftPolyK_monic K f).ne_zero,
      aeval_algebraMap_of_eval_map_eq_zero (hlift_root z.1 z.2)⟩⟩
  have hF : Function.Injective F := fun z z' h => by
    have h₀ : (F z).1 = (F z').1 := congrArg Subtype.val h
    have h' : lift z.1 z.2 = lift z'.1 z'.2 := Subtype.ext h₀
    exact Subtype.ext (by rw [← hlift_res z.1 z.2, ← hlift_res z'.1 z'.2, h'])
  -- so `liftPolyK K f` has at least `f` roots in `L`, hence all its roots in the closure
  have hcard₂ : Fintype.card ((liftPolyK K f).rootSet (SeparableClosure K)) = f :=
    (card_rootSet_eq_natDegree (separable_liftPolyK K f)
      (IsSepClosed.splits_codomain _ (separable_liftPolyK K f))).trans (natDegree_liftPolyK K f)
  let G : (liftPolyK K f).rootSet L → (liftPolyK K f).rootSet (SeparableClosure K) := fun t =>
    ⟨L.val t.1, rootSet_maps_to' (fun h => absurd h (Polynomial.map_ne_zero
      (liftPolyK_monic K f).ne_zero)) L.val t.2⟩
  have hG : Function.Injective G := fun t t' h => by
    have h₀ : (G t).1 = (G t').1 := congrArg Subtype.val h
    exact Subtype.ext (Subtype.val_injective h₀)
  have hcard₃ : Fintype.card ((liftPolyK K f).rootSet L) = f :=
    le_antisymm ((Fintype.card_le_of_injective G hG).trans_eq hcard₂)
      (hcard₁.symm.trans_le (Fintype.card_le_of_injective F hF))
  obtain ⟨t, ht⟩ := ((Fintype.bijective_iff_injective_and_card G).2
    ⟨hG, hcard₃.trans hcard₂.symm⟩).2 ⟨y, (mem_rootSet).2 ⟨(liftPolyK_monic K f).ne_zero, hy⟩⟩
  rw [← show (G t : SeparableClosure K) = y from congrArg Subtype.val ht]
  exact t.1.2

set_option synthInstance.maxHeartbeats 400000 in
-- Instance search on the residue field of `E` is expensive.
set_option maxHeartbeats 1000000 in
-- Same reason.
/-- **`unramifiedField K f` is contained in every finite subextension of residue degree `f`.**
The residue polynomial has a root in the residue field of `E`, Hensel's lemma lifts it to a root
of the lift in `E`, and by normality this root generates `unramifiedField K f`. -/
theorem unramifiedField_le (E : IntermediateField K (SeparableClosure K)) [FiniteDimensional K E]
    (hE : (maximalIdealAbove E).inertiaDeg 𝒪[K] = f) : unramifiedField K f ≤ E := by
  let _ := extValuativeRel K E
  let _ := extUniformSpace K E
  have := ext_isUniformAddGroup K E
  have := ext_isNonarchimedeanLocalField K E
  have := ext_valuativeExtension K E
  let _ : Algebra 𝓀[K] 𝓀[E] := residueAlgebra
  have hsep : (residuePoly K f).Separable :=
    PerfectField.separable_of_irreducible (irreducible_residuePoly K f)
  obtain ⟨z, hz⟩ := exists_aeval_eq_zero_of_natCard (F := 𝓀[E]) (irreducible_residuePoly K f)
    (by rw [natCard_residueField, hE, natDegree_residuePoly])
  obtain ⟨a₀, rfl⟩ := residue_surjective z
  obtain ⟨a, ha, -⟩ := exists_eval_eq_zero_of_residue (liftPoly_monic K f) (by rwa [map_liftPoly])
    (by rw [map_liftPoly]; exact hsep.aeval_derivative_ne_zero hz)
  -- the root `a`, seen in the separable closure, generates `unramifiedField K f`
  set y : SeparableClosure K := algebraMap E (SeparableClosure K) (algebraMap 𝒪[E] E a) with hy
  have hyΩ : aeval y (liftPolyK K f) = 0 := by
    rw [hy, aeval_algebraMap_apply, aeval_algebraMap_of_eval_map_eq_zero ha, map_zero]
  have hmem : y ∈ unramifiedField K f := mem_unramifiedField_of_aeval_eq_zero K f hyΩ
  have h₁ : IntermediateField.adjoin K {y} ≤ unramifiedField K f :=
    IntermediateField.adjoin_le_iff.2 (Set.singleton_subset_iff.2 hmem)
  have h₂ : IntermediateField.adjoin K {y} ≤ E :=
    IntermediateField.adjoin_le_iff.2 (Set.singleton_subset_iff.2 (algebraMap 𝒪[E] E a).2)
  have hfr : Module.finrank K (IntermediateField.adjoin K {y}) = f := by
    rw [IntermediateField.adjoin.finrank ⟨liftPolyK K f, liftPolyK_monic K f, hyΩ⟩,
      ← minpoly.eq_of_irreducible_of_monic (irreducible_liftPolyK K f) hyΩ (liftPolyK_monic K f),
      natDegree_liftPolyK]
  rw [← IntermediateField.eq_of_le_of_finrank_eq h₁ (hfr.trans (finrank_unramifiedField K f).symm)]
  exact h₂

/-- **Uniqueness.** An unramified subextension of degree `f` is `unramifiedField K f`. -/
theorem eq_unramifiedField (L : IntermediateField K (SeparableClosure K)) [FiniteDimensional K L]
    (hL : Module.finrank K L = f) (hf : (maximalIdealAbove L).inertiaDeg 𝒪[K] = f) :
    L = unramifiedField K f :=
  (IntermediateField.eq_of_le_of_finrank_eq (unramifiedField_le K f L hf)
    (by rw [finrank_unramifiedField, hL])).symm

end Uniqueness

end GeneralMassFormula

end
