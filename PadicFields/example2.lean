import MassFormula
import PadicFields.example1

/-!
# Ramification index and residue degree of `ℚ₃[x]/(x² + 3)` and `ℚ₃[x]/(x² + 6)`

We work in the framework of `MassFormula`: `ℚ_[p]` is a nonarchimedean local field with valuation
ring `𝒪[ℚ_[p]]`, and a finite extension is a subfield `ℚ_[p]⟮x⟯` of `SeparableClosure ℚ_[p]`.
For a root `x` of an Eisenstein quadratic `X² + a` (`p ∣ a`, `p² ∤ a`) MassFormula's
`isTotallyRamified_adjoin` gives `e = 2`; the residue degree `f = 1` and the identification of the
residue field with `ZMod p` come from the surjectivity of `𝒪[ℚ_[p]] → integers ⧸ (x)`.
The fields `K`, `L` of `PadicFields.Example1` are identified with `ℚ_[3]⟮√-3⟯`, `ℚ_[3]⟮√-6⟯`.
-/

noncomputable section

open Polynomial ValuativeRel IntermediateField

namespace PadicFields.Example2

/-! ### `ℤ_[p]` is the valuation ring `𝒪[ℚ_[p]]` -/

section PadicInt

variable {p : ℕ} [Fact p.Prime]

theorem norm_le_one_iff_valuation_le_one (x : ℚ_[p]) : ‖x‖ ≤ 1 ↔ valuation ℚ_[p] x ≤ 1 := by
  rw [(isEquiv (valuation ℚ_[p]) (Padic.mulValuation (p := p))).le_one_iff_le_one, ← not_lt,
    ← not_lt, ← map_one (Padic.mulValuation (p := p)), ← Padic.norm_lt_norm_iff_mulValuation_lt,
    norm_one]

/-- `ℤ_[p]` and `𝒪[ℚ_[p]]` are the same subring of `ℚ_[p]`. -/
def padicIntEquiv : ℤ_[p] ≃+* 𝒪[ℚ_[p]] where
  toFun x := ⟨x, (Valuation.mem_integer_iff _ _).2 ((norm_le_one_iff_valuation_le_one _).1 x.2)⟩
  invFun y := ⟨y, (norm_le_one_iff_valuation_le_one _).2 ((Valuation.mem_integer_iff _ _).1 y.2)⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl
  map_add' _ _ := rfl

@[simp] theorem coe_padicIntEquiv (x : ℤ_[p]) : (padicIntEquiv x : ℚ_[p]) = x := rfl

theorem irreducible_p : Irreducible (p : 𝒪[ℚ_[p]]) := by
  simpa using (MulEquiv.irreducible_iff padicIntEquiv).2 (PadicInt.irreducible_p (p := p))

theorem pow_p_dvd_int_iff (n : ℕ) (a : ℤ) :
    (p : 𝒪[ℚ_[p]]) ^ n ∣ (a : 𝒪[ℚ_[p]]) ↔ (p : ℤ) ^ n ∣ a := by
  rw [← PadicInt.pow_p_dvd_int_iff n a, ← map_dvd_iff padicIntEquiv, map_pow, map_natCast,
    map_intCast]

theorem maximalIdeal_eq : 𝓂[ℚ_[p]] = Ideal.span {(p : 𝒪[ℚ_[p]])} :=
  irreducible_p.maximalIdeal_eq

theorem map_maximalIdeal :
    Ideal.map (padicIntEquiv (p := p) : ℤ_[p] →+* 𝒪[ℚ_[p]]) (IsLocalRing.maximalIdeal ℤ_[p]) =
      𝓂[ℚ_[p]] := by
  rw [PadicInt.maximalIdeal_eq_span_p, Ideal.map_span, Set.image_singleton, maximalIdeal_eq]
  simp

/-- The residue field of `𝒪[ℚ_[p]]` is `𝔽_p`. -/
def residueFieldEquiv : 𝓀[ℚ_[p]] ≃+* ZMod p :=
  (Ideal.quotientEquiv _ _ padicIntEquiv map_maximalIdeal.symm).symm.trans PadicInt.residueField

end PadicInt

/-! ### Eisenstein quadratics -/

theorem isEisensteinAt_X_sq_add_C_of_dvd {R : Type*} [CommRing R] [Nontrivial R] {q : R}
    (hq : Ideal.span {q} ≠ ⊤) (a : ℤ) (h1 : q ∣ (a : R)) (h2 : ¬ q ^ 2 ∣ (a : R)) :
    (X ^ 2 + C (a : R)).IsEisensteinAt (Ideal.span {q}) := by
  have h0 : (X ^ 2 + C (a : R)).coeff 0 = (a : R) := by
    rw [coeff_add, coeff_X_pow, coeff_C_zero]; norm_num
  have hc1 : (X ^ 2 + C (a : R)).coeff 1 = 0 := by
    rw [coeff_add, coeff_X_pow, coeff_C_of_ne_zero one_ne_zero]; norm_num
  refine (monic_X_pow_add_C _ two_ne_zero).isEisensteinAt_of_mem_of_notMem hq ?_ ?_
  · intro i hi
    rw [natDegree_X_pow_add_C] at hi
    rw [Ideal.mem_span_singleton]
    interval_cases i
    · rw [h0]; exact h1
    · rw [hc1]; exact dvd_zero _
  · rwa [Ideal.span_singleton_pow, Ideal.mem_span_singleton, h0]

/-! ### A root of `X² + a` in the separable closure of `ℚ_[p]` -/

section Root

variable {p : ℕ} [Fact p.Prime] (a : ℤ) (h1 : (p : ℤ) ∣ a) (h2 : ¬ (p : ℤ) ^ 2 ∣ a)
  {x : SeparableClosure ℚ_[p]} (hx : aeval x (X ^ 2 + C (a : ℚ_[p])) = 0)

include hx

theorem isIntegral : IsIntegral 𝒪[ℚ_[p]] x :=
  ⟨X ^ 2 + C (a : 𝒪[ℚ_[p]]), monic_X_pow_add_C _ two_ne_zero, by
    rw [eval₂_add, eval₂_X_pow, eval₂_C, map_intCast]; simpa using hx⟩

include h1 h2

theorem minpoly_eq_of_field : X ^ 2 + C (a : ℚ_[p]) = minpoly ℚ_[p] x :=
  minpoly.eq_of_irreducible_of_monic (Example1.irreducible_X_sq_add_C a h1 h2) hx
    (monic_X_pow_add_C _ two_ne_zero)

theorem minpoly_eq : minpoly 𝒪[ℚ_[p]] x = X ^ 2 + C (a : 𝒪[ℚ_[p]]) := by
  have : IsFractionRing 𝒪[ℚ_[p]] ℚ_[p] :=
    inferInstanceAs (IsFractionRing (valuation ℚ_[p]).valuationSubring ℚ_[p])
  apply Polynomial.map_injective (algebraMap 𝒪[ℚ_[p]] ℚ_[p]) (IsFractionRing.injective _ _)
  rw [← minpoly.isIntegrallyClosed_eq_field_fractions' ℚ_[p] (isIntegral a hx),
    ← minpoly_eq_of_field a h1 h2 hx]
  simp

theorem isEisensteinAt :
    (minpoly 𝒪[ℚ_[p]] x).IsEisensteinAt (Submodule.span 𝒪[ℚ_[p]] {(p : 𝒪[ℚ_[p]])}) := by
  rw [minpoly_eq a h1 h2 hx]
  refine isEisensteinAt_X_sq_add_C_of_dvd ?_ a ?_ ?_
  · exact (Ideal.span_singleton_eq_top.not).2 irreducible_p.not_isUnit
  · exact_mod_cast Int.cast_dvd_cast _ _ h1
  · exact (pow_p_dvd_int_iff 2 a).not.2 h2

theorem finrank_adjoin : Module.finrank ℚ_[p] ℚ_[p]⟮x⟯ = 2 := by
  rw [IntermediateField.adjoin.finrank (isIntegral a hx).tower_top,
    ← minpoly_eq_of_field a h1 h2 hx, natDegree_X_pow_add_C]

theorem isTotallyRamified_adjoin : MassFormula.IsTotallyRamified ℚ_[p]⟮x⟯ :=
  MassFormula.isTotallyRamified_adjoin irreducible_p (isIntegral a hx) (isEisensteinAt a h1 h2 hx)

/-- The ramification index `e(ℚ_[p]⟮x⟯ / ℚ_[p]) = 2`. -/
theorem ramificationIdx_adjoin : MassFormula.ramificationIdx ℚ_[p]⟮x⟯ = 2 :=
  (isTotallyRamified_adjoin a h1 h2 hx).trans (finrank_adjoin a h1 h2 hx)

/-- `ℚ_[p]⟮x⟯` is a totally ramified quadratic extension: it lies in the set `sigma ℚ_[p] 2` over
which the mass formula sums. -/
theorem mem_sigma_adjoin : ℚ_[p]⟮x⟯ ∈ MassFormula.sigma ℚ_[p] 2 :=
  ⟨finrank_adjoin a h1 h2 hx, isTotallyRamified_adjoin a h1 h2 hx⟩

theorem isMaximal_span_integralGen :
    (Ideal.span {MassFormula.integralGen (isIntegral a hx)}).IsMaximal :=
  MassFormula.isMaximal_span_integralGen irreducible_p (isIntegral a hx) (isEisensteinAt a h1 h2 hx)

theorem span_integralGen_sq :
    Ideal.span {MassFormula.integralGen (isIntegral a hx)} ^ 2 =
      Ideal.span {algebraMap 𝒪[ℚ_[p]] (MassFormula.integers ℚ_[p]⟮x⟯) (p : 𝒪[ℚ_[p]])} := by
  have h := MassFormula.span_integralGen_pow_eq irreducible_p (isIntegral a hx)
    (isEisensteinAt a h1 h2 hx)
  rwa [minpoly_eq a h1 h2 hx, natDegree_X_pow_add_C] at h

/-- The root is a uniformizer: it generates the maximal ideal of the ring of integers. -/
theorem maximalIdealAbove_eq :
    MassFormula.maximalIdealAbove ℚ_[p]⟮x⟯ =
      Ideal.span {MassFormula.integralGen (isIntegral a hx)} := by
  unfold MassFormula.maximalIdealAbove
  rw [maximalIdeal_eq, Ideal.map_span, Set.image_singleton, ← span_integralGen_sq a h1 h2 hx,
    Ideal.radical_pow _ two_ne_zero, (isMaximal_span_integralGen a h1 h2 hx).isPrime.radical]

theorem liesOver_span_integralGen :
    (Ideal.span {MassFormula.integralGen (isIntegral a hx)}).LiesOver 𝓂[ℚ_[p]] := ⟨by
  refine (IsLocalRing.maximalIdeal.isMaximal _).eq_of_le
    (Ideal.comap_ne_top _ (isMaximal_span_integralGen a h1 h2 hx).ne_top) ?_
  rw [← Ideal.map_le_iff_le_comap, maximalIdeal_eq, Ideal.map_span, Set.image_singleton,
    ← span_integralGen_sq a h1 h2 hx]
  exact Ideal.pow_le_self two_ne_zero⟩

set_option synthInstance.maxHeartbeats 400000 in
-- The ring of integers is an `integralClosure` subtype, where instance search is expensive.
set_option maxHeartbeats 2000000 in
-- Same reason: elaboration inside the `integralClosure` subtype.
/-- Reduction modulo the uniformizer identifies the residue field of `ℚ_[p]⟮x⟯` with that of
`ℚ_[p]`. -/
theorem bijective_algebraMap_residue :
    letI := liesOver_span_integralGen a h1 h2 hx
    Function.Bijective (algebraMap (𝒪[ℚ_[p]] ⧸ 𝓂[ℚ_[p]]) (MassFormula.integers ℚ_[p]⟮x⟯ ⧸
      Ideal.span {MassFormula.integralGen (isIntegral a hx)})) := by
  have := liesOver_span_integralGen a h1 h2 hx
  refine ⟨Ideal.quotientMap_injective' (le_of_eq (Ideal.over_def _ _).symm), fun y => ?_⟩
  obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective y
  set e := MassFormula.adjoinRootEquiv irreducible_p (isIntegral a hx) (isEisensteinAt a h1 h2 hx)
  obtain ⟨w, rfl⟩ := e.surjective z
  obtain ⟨Q, rfl⟩ := AdjoinRoot.mk_surjective w
  have hQ : e (AdjoinRoot.mk _ Q) = aeval (MassFormula.integralGen (isIntegral a hx)) Q := by
    rw [← AdjoinRoot.aeval_eq, ← aeval_algHom_apply, MassFormula.adjoinRootEquiv_root]
  refine ⟨Ideal.Quotient.mk _ (Q.coeff 0), ?_⟩
  rw [hQ]
  change Ideal.Quotient.mk _ (algebraMap 𝒪[ℚ_[p]] _ (Q.coeff 0)) = _
  rw [Ideal.Quotient.eq, Ideal.mem_span_singleton, dvd_sub_comm]
  simpa using map_dvd (aeval (MassFormula.integralGen (isIntegral a hx))) (X_dvd_sub_C (p := Q))

set_option synthInstance.maxHeartbeats 400000 in
-- Same subtype-heavy instance search as above.
/-- The residue degree `f(ℚ_[p]⟮x⟯ / ℚ_[p]) = 1`. -/
theorem inertiaDeg_adjoin :
    Ideal.inertiaDeg (MassFormula.maximalIdealAbove ℚ_[p]⟮x⟯) 𝒪[ℚ_[p]] = 1 := by
  rw [maximalIdealAbove_eq a h1 h2 hx]
  have := liesOver_span_integralGen a h1 h2 hx
  have := isMaximal_span_integralGen a h1 h2 hx
  have : Nontrivial (𝒪[ℚ_[p]] ⧸ 𝓂[ℚ_[p]]) := inferInstanceAs (Nontrivial 𝓀[ℚ_[p]])
  rw [Ideal.inertiaDeg_eq_of_isMaximal (p := 𝓂[ℚ_[p]]),
    ← (AlgEquiv.ofBijective (Algebra.ofId _ _) (bijective_algebraMap_residue a h1 h2 hx))
      |>.toLinearEquiv.finrank_eq, Module.finrank_self]

/-- The residue field of `ℚ_[p]⟮x⟯` is `𝔽_p`. -/
def residueEquiv :
    MassFormula.integers ℚ_[p]⟮x⟯ ⧸ MassFormula.maximalIdealAbove ℚ_[p]⟮x⟯ ≃+* ZMod p :=
  letI := liesOver_span_integralGen a h1 h2 hx
  ((Ideal.quotEquivOfEq (maximalIdealAbove_eq a h1 h2 hx)).trans
    (RingEquiv.ofBijective (algebraMap (𝒪[ℚ_[p]] ⧸ 𝓂[ℚ_[p]])
      (MassFormula.integers ℚ_[p]⟮x⟯ ⧸ Ideal.span {MassFormula.integralGen (isIntegral a hx)}))
      (bijective_algebraMap_residue a h1 h2 hx)).symm).trans residueFieldEquiv

/-- `ℚ_[p][X]/(X² + a)` is `ℚ_[p]⟮x⟯`. -/
def adjoinRootEquiv : AdjoinRoot (X ^ 2 + C (a : ℚ_[p])) ≃ₐ[ℚ_[p]] ℚ_[p]⟮x⟯ :=
  (AdjoinRoot.algEquivOfEq ℚ_[p] _ _ (minpoly_eq_of_field a h1 h2 hx)).trans
    (adjoinRootEquivAdjoin ℚ_[p] (isIntegral a hx).tower_top)

end Root

/-! ### The two quadratic fields over `ℚ₃` -/

section Three

theorem degree_X_sq_add_C_ne_zero (a : ℚ_[3]) : (X ^ 2 + C a).degree ≠ 0 := by
  rw [degree_X_pow_add_C two_pos]; decide

/-- A root of `x² + 3` in the separable closure of `ℚ₃`. -/
def root3 : SeparableClosure ℚ_[3] :=
  Classical.choose (IsSepClosed.exists_aeval_eq_zero (SeparableClosure ℚ_[3])
    (X ^ 2 + C (3 : ℚ_[3])) (degree_X_sq_add_C_ne_zero 3) Example1.irreducible_three.separable)

theorem aeval_root3 : aeval root3 (X ^ 2 + C (3 : ℚ_[3])) = 0 :=
  Classical.choose_spec (IsSepClosed.exists_aeval_eq_zero (SeparableClosure ℚ_[3])
    (X ^ 2 + C (3 : ℚ_[3])) (degree_X_sq_add_C_ne_zero 3) Example1.irreducible_three.separable)

/-- A root of `x² + 6` in the separable closure of `ℚ₃`. -/
def root6 : SeparableClosure ℚ_[3] :=
  Classical.choose (IsSepClosed.exists_aeval_eq_zero (SeparableClosure ℚ_[3])
    (X ^ 2 + C (6 : ℚ_[3])) (degree_X_sq_add_C_ne_zero 6) Example1.irreducible_six.separable)

theorem aeval_root6 : aeval root6 (X ^ 2 + C (6 : ℚ_[3])) = 0 :=
  Classical.choose_spec (IsSepClosed.exists_aeval_eq_zero (SeparableClosure ℚ_[3])
    (X ^ 2 + C (6 : ℚ_[3])) (degree_X_sq_add_C_ne_zero 6) Example1.irreducible_six.separable)

/-- `K' = ℚ₃(√-3)`, as a subfield of the separable closure. -/
abbrev K' : IntermediateField ℚ_[3] (SeparableClosure ℚ_[3]) := ℚ_[3]⟮root3⟯

/-- `L' = ℚ₃(√-6)`, as a subfield of the separable closure. -/
abbrev L' : IntermediateField ℚ_[3] (SeparableClosure ℚ_[3]) := ℚ_[3]⟮root6⟯

theorem ramificationIdx_K' : MassFormula.ramificationIdx K' = 2 :=
  ramificationIdx_adjoin 3 (by decide) (by decide) aeval_root3

theorem ramificationIdx_L' : MassFormula.ramificationIdx L' = 2 :=
  ramificationIdx_adjoin 6 (by decide) (by decide) aeval_root6

theorem inertiaDeg_K' : Ideal.inertiaDeg (MassFormula.maximalIdealAbove K') 𝒪[ℚ_[3]] = 1 :=
  inertiaDeg_adjoin 3 (by decide) (by decide) aeval_root3

theorem inertiaDeg_L' : Ideal.inertiaDeg (MassFormula.maximalIdealAbove L') 𝒪[ℚ_[3]] = 1 :=
  inertiaDeg_adjoin 6 (by decide) (by decide) aeval_root6

/-- `√-3` is a uniformizer of `K'`. -/
theorem maximalIdealAbove_K' : MassFormula.maximalIdealAbove K' =
    Ideal.span {MassFormula.integralGen (isIntegral 3 aeval_root3)} :=
  maximalIdealAbove_eq 3 (by decide) (by decide) aeval_root3

/-- `√-6` is a uniformizer of `L'`. -/
theorem maximalIdealAbove_L' : MassFormula.maximalIdealAbove L' =
    Ideal.span {MassFormula.integralGen (isIntegral 6 aeval_root6)} :=
  maximalIdealAbove_eq 6 (by decide) (by decide) aeval_root6

theorem K'_mem_sigma : K' ∈ MassFormula.sigma ℚ_[3] 2 :=
  mem_sigma_adjoin 3 (by decide) (by decide) aeval_root3

theorem L'_mem_sigma : L' ∈ MassFormula.sigma ℚ_[3] 2 :=
  mem_sigma_adjoin 6 (by decide) (by decide) aeval_root6

/-- The residue field of `K'` is `𝔽₃`. -/
def residueEquiv_K' : MassFormula.integers K' ⧸ MassFormula.maximalIdealAbove K' ≃+* ZMod 3 :=
  residueEquiv 3 (by decide) (by decide) aeval_root3

/-- The residue field of `L'` is `𝔽₃`. -/
def residueEquiv_L' : MassFormula.integers L' ⧸ MassFormula.maximalIdealAbove L' ≃+* ZMod 3 :=
  residueEquiv 6 (by decide) (by decide) aeval_root6

/-- The field `K` of `Example1` is `K'`. -/
def equiv_K : Example1.K ≃ₐ[ℚ_[3]] K' := adjoinRootEquiv 3 (by decide) (by decide) aeval_root3

/-- The field `L` of `Example1` is `L'`. -/
def equiv_L : Example1.L ≃ₐ[ℚ_[3]] L' := adjoinRootEquiv 6 (by decide) (by decide) aeval_root6

end Three

end PadicFields.Example2
