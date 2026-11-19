import Enumeration.GRModel
import Enumeration.Fields
import GeneralMassFormula.Unramified
import Mathlib.RingTheory.DiscreteValuationRing.TFAE

/-!
# The unramified base over `ℚ_p`

Let `ν` be a monic polynomial of degree `f` with natural coefficients `nuR`, irreducible modulo
`p`, and `ζ` a root of `ν` in the separable closure of `ℚ_[p]`.

* `finrank_adjoin_zeta`: `[ℚ_[p]⟮ζ⟯ : ℚ_[p]] = f`.
* `isDiscreteValuationRing_integers`: the ring of integers of a finite extension of `ℚ_[p]` inside
  the separable closure is a discrete valuation ring.
* `unramifiedBase_model`: `grBase p c nuR` is a `Base.Model` of the ring of integers of
  `ℚ_[p]⟮ζ⟯` modulo `p ^ c`, with `ζ` as the generator.
-/

noncomputable section

open Polynomial ValuativeRel IntermediateField IsDiscreteValuationRing GeneralMassFormula

namespace Enumeration

attribute [local instance] Ideal.Quotient.field

variable {σ : Type}

theorem map_lowPoly {R T : Type*} [CommRing R] [CommRing T] (ι : σ → R) (g : R →+* T) :
    ∀ l : List σ, (lowPoly ι l).map g = lowPoly (fun a => g (ι a)) l
  | [] => by simp [lowPoly]
  | a :: l => by simp [lowPoly, map_lowPoly ι g l]

theorem map_monicPoly {R T : Type*} [CommRing R] [CommRing T] (ι : σ → R) (g : R →+* T)
    (l : List σ) : (monicPoly ι l).map g = monicPoly (fun a => g (ι a)) l := by
  simp [monicPoly, map_lowPoly]

variable {p : ℕ} [Fact p.Prime] {c : ℕ} {nuR : List ℕ}

/-- The polynomial `ν` over `𝒪[ℚ_[p]]`. -/
abbrev nuPoly (p : ℕ) [Fact p.Prime] (nuR : List ℕ) : 𝒪[ℚ_[p]][X] :=
  monicPoly (natι p) nuR.reverse

/-- The reduction of `ν` is irreducible over the residue field of `ℚ_[p]`. -/
theorem irreducible_map_residue_nuPoly (hirr : Irreducible (nuBar p nuR)) :
    Irreducible ((nuPoly p nuR).map (IsLocalRing.residue 𝒪[ℚ_[p]])) := by
  have h : ((nuPoly p nuR).map (IsLocalRing.residue 𝒪[ℚ_[p]])).map
      (PadicFields.Qp.residueFieldEquiv (p := p) : 𝓀[ℚ_[p]] →+* ZMod p) = nuBar p nuR := by
    rw [map_monicPoly, map_monicPoly]
    congr 1
    funext n
    simp
  rw [← h] at hirr
  exact (MulEquiv.irreducible_iff
    (Polynomial.mapEquiv (PadicFields.Qp.residueFieldEquiv (p := p))).toMulEquiv).1 hirr

section Root

variable (hirr : Irreducible (nuBar p nuR)) {ζ : SeparableClosure ℚ_[p]}
  (hζ : aeval ζ (nuPoly p nuR) = 0)

include hζ in
theorem isIntegral_zeta : IsIntegral 𝒪[ℚ_[p]] ζ :=
  ⟨nuPoly p nuR, monicPoly_monic _ _, by rwa [← aeval_def]⟩

include hirr hζ

/-- `[ℚ_[p]⟮ζ⟯ : ℚ_[p]] = f`. -/
theorem finrank_adjoin_zeta : Module.finrank ℚ_[p] ℚ_[p]⟮ζ⟯ = nuR.length := by
  have hmon : (nuPoly p nuR).Monic := monicPoly_monic _ _
  have hirrK := irreducible_map_of_irreducible_map_residue hmon
    (irreducible_map_residue_nuPoly hirr)
  have hmin : minpoly ℚ_[p] ζ = (nuPoly p nuR).map (algebraMap 𝒪[ℚ_[p]] ℚ_[p]) :=
    (minpoly.eq_of_irreducible_of_monic hirrK (by rwa [aeval_map_algebraMap]) (hmon.map _)).symm
  rw [IntermediateField.adjoin.finrank (isIntegral_zeta hζ).tower_top, hmin, hmon.natDegree_map,
    natDegree_monicPoly, List.length_reverse]

end Root

/-! ### The ring of integers of a finite extension -/

section Integers

variable (E : IntermediateField ℚ_[p] (SeparableClosure ℚ_[p])) [FiniteDimensional ℚ_[p] E]

set_option synthInstance.maxHeartbeats 400000 in
-- Instance search in the `integralClosure` subtype is expensive.
/-- The ring of integers of a finite extension of `ℚ_[p]` is a discrete valuation ring. -/
theorem isDiscreteValuationRing_integers :
    IsDiscreteValuationRing ↥(MassFormula.integers E) := by
  have hnf : ¬ IsField (B E) := Ring.not_isField_iff_exists_ideal_bot_lt_and_lt_top.2
    ⟨I E, bot_lt_iff_ne_bot.2 (I_ne_bot E), lt_top_iff_ne_top.2 (I_ne_top E)⟩
  have h : IsDiscreteValuationRing (B E) ↔ IsDedekindDomain (B E) :=
    (IsDiscreteValuationRing.TFAE (B E) hnf).out 1 3
  exact h.2 inferInstance

omit [FiniteDimensional ℚ_[p] E] in
theorem I_eq_span : I E = Ideal.span {((p : ℕ) : B E)} := by
  rw [I, PadicFields.Qp.maximalIdeal_eq, Ideal.map_span, Set.image_singleton, map_natCast]

set_option synthInstance.maxHeartbeats 400000 in
-- Same reason.
theorem not_isUnit_natCast_p : ¬ IsUnit ((p : ℕ) : B E) := by
  rw [← Ideal.span_singleton_eq_top, ← I_eq_span]
  exact I_ne_top E

omit [FiniteDimensional ℚ_[p] E] in
theorem natCast_p_ne_zero : ((p : ℕ) : B E) ≠ 0 := by
  have h := I_ne_bot E
  rw [I_eq_span, Ne, Ideal.span_singleton_eq_bot] at h
  exact h

set_option synthInstance.maxHeartbeats 400000 in
-- Same reason.
set_option maxHeartbeats 1000000 in
-- Same reason.
/-- The ring of integers modulo `p` has `p ^ [E : ℚ_[p]]` elements. -/
theorem natCard_quotient_span_p :
    Nat.card (B E ⧸ Ideal.span {((p : ℕ) : B E)}) = p ^ Module.finrank ℚ_[p] E := by
  rw [← I_eq_span, Module.natCard_eq_pow_finrank (K := 𝒪[ℚ_[p]] ⧸ 𝓂[ℚ_[p]]), finrank_quotient,
    PadicFields.Qp.natCard_residueField]

end Integers

/-! ### The model -/

section Model

variable {ζ : SeparableClosure ℚ_[p]} (hζ : aeval ζ (nuPoly p nuR) = 0)

/-- The root `ζ`, as an element of the ring of integers of `ℚ_[p]⟮ζ⟯`. -/
def zetaInt : ↥(MassFormula.integers ℚ_[p]⟮ζ⟯) :=
  integralRoot (psi := nuR.reverse) (aeval_algEquiv_gen hζ AlgEquiv.refl)

theorem zetaInt_root : (zetaInt hζ) ^ nuR.length +
    evalR (fun n : ℕ => ((n : ℕ) : ↥(MassFormula.integers ℚ_[p]⟮ζ⟯))) (zetaInt hζ) nuR = 0 := by
  have h := aeval_integralRoot (psi := nuR.reverse) (aeval_algEquiv_gen hζ AlgEquiv.refl)
  rw [aeval_monicPoly, List.length_reverse, ← evalR_reverse, List.reverse_reverse] at h
  simpa [zetaInt] using h

/-- **The unramified base over `ℚ_[p]`.** The ring of integers of `ℚ_[p]⟮ζ⟯` is a discrete
valuation ring with uniformizer `p`, and the lists of `f` natural numbers below `p ^ c` are codes
of its elements modulo `p ^ c`. -/
theorem unramifiedBase_model (hc : 0 < c) (hnu : ∀ a ∈ nuR, a < p ^ c)
    (hirr : Irreducible (nuBar p nuR)) :
    ∃ _ : IsDiscreteValuationRing ↥(MassFormula.integers ℚ_[p]⟮ζ⟯),
      (grBase p c nuR).Model p c ↥(MassFormula.integers ℚ_[p]⟮ζ⟯)
        (evalR (fun n : ℕ => ((n : ℕ) : ↥(MassFormula.integers ℚ_[p]⟮ζ⟯))) (zetaInt hζ)) := by
  have : FiniteDimensional ℚ_[p] ↥ℚ_[p]⟮ζ⟯ :=
    IntermediateField.adjoin.finiteDimensional (isIntegral_zeta hζ).tower_top
  have hdvr := isDiscreteValuationRing_integers ℚ_[p]⟮ζ⟯
  refine ⟨hdvr, grBase_model hc hnu hirr (zetaInt_root hζ) (not_isUnit_natCast_p _)
    (natCast_p_ne_zero _) ?_⟩
  rw [natCard_quotient_span_p, finrank_adjoin_zeta hirr hζ]

end Model

end Enumeration
