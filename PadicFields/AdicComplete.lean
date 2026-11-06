import Mathlib.RingTheory.AdicCompletion.Basic
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.Artinian.Module
import Mathlib.RingTheory.Idempotents
import Mathlib.RingTheory.LocalRing.RingHom.Basic
import Mathlib.NumberTheory.LegendreSymbol.Basic
import Mathlib.Tactic.ComputeDegree
import Mathlib.Tactic.LinearCombination

/-!
# Complete local rings: precompleteness, Hensel lifts, idempotents and locality

Commutative-algebra lemmas about a ring complete for the `J`-adic topology. They are the general
ingredients of the structure theory of the ring of integers of a finite extension of a local field
(`GeneralMassFormula/DegreeFormula.lean`: completeness and locality) and of the uniqueness of the
unramified quadratic extension (a Hensel lift of `√−1`).

* `isPrecomplete_of_basis`: `IsPrecomplete` passes from a ring to a module with a finite basis;
  a coherent sequence is coherent coefficientwise (`mem_smul_top_iff_of_basis`), each coefficient
  sequence has a limit, and the vector of limits is the limit.
* `eq_of_le_of_natCard_quotient_le`: an ideal `J ⊇ I` with `S ⧸ I` finite and
  `#(S ⧸ I) ≤ #(S ⧸ J)` equals `I`.
* `exists_sq_add_one_eq_zero_of_natCard`: Hensel's lemma for `X² + 1` in a `J`-adically complete
  ring whose residue field has nine elements and characteristic `3`.
* `eq_zero_or_eq_one_of_isIdempotentElem`: in a domain complete at `J`, the idempotents of
  `S ⧸ J` are `0` and `1` (Hensel's lemma for `X² − X`).
* `isLocalRing_of_isIdempotentElem`: a nontrivial Artinian ring whose only idempotents are `0`
  and `1` is local. `isUnit_of_isUnit_mk`: units lift along the quotient by an ideal in the
  Jacobson radical. `isLocalRing_of_quotient`: a ring complete at `J` with `S ⧸ J` local is local.
-/

noncomputable section

open Polynomial

namespace PadicFields.AdicComplete

attribute [local instance] Ideal.Quotient.field

/-! ### Precompleteness of finite free modules -/

section Module

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M] {ι : Type*} [Finite ι]

/-- Membership in `J • ⊤` reads coefficientwise in any basis. -/
theorem mem_smul_top_iff_of_basis (J : Ideal R) (b : Module.Basis ι R M) (z : M) :
    z ∈ (J • ⊤ : Submodule R M) ↔ ∀ i, b.repr z i ∈ J := by
  cases nonempty_fintype ι
  refine ⟨fun hz => Submodule.smul_induction_on hz (fun r hr m _ i => ?_) fun y₁ y₂ h₁ h₂ i => ?_,
    fun hz => ?_⟩
  · rw [← b.sum_repr z]
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem_smul (hz i) Submodule.mem_top
  · rw [map_smul, Finsupp.smul_apply, smul_eq_mul]
    exact Ideal.mul_mem_right _ _ hr
  · rw [map_add, Finsupp.add_apply]
    exact J.add_mem (h₁ i) (h₂ i)

/-- `IsPrecomplete` passes from the base ring to any module with a finite basis: a coherent
sequence is coherent coefficientwise, each coefficient sequence has a limit, and the vector of
limits is the limit. -/
theorem isPrecomplete_of_basis (I : Ideal R) (b : Module.Basis ι R M) [hR : IsPrecomplete I R] :
    IsPrecomplete I M := by
  cases nonempty_fintype ι
  refine ⟨fun s hs => ?_⟩
  have hcoord : ∀ i, ∃ ℓ : R, ∀ j, b.repr (s j) i ≡ ℓ [SMOD (I ^ j • ⊤ : Submodule R R)] := by
    intro i
    refine hR.prec fun {m j} hmj => ?_
    have h := (mem_smul_top_iff_of_basis (I ^ m) b _).mp (SModEq.sub_mem.1 (hs hmj)) i
    rwa [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top, ← Finsupp.sub_apply, ← map_sub]
  choose ℓ hℓ using hcoord
  refine ⟨∑ i, ℓ i • b i, fun j => ?_⟩
  rw [SModEq.sub_mem, mem_smul_top_iff_of_basis _ b]
  intro i
  have h := hℓ i j
  rw [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top] at h
  rwa [map_sub, Finsupp.sub_apply, congrFun (b.repr_sum_self ℓ) i]

end Module

/-! ### Ideals of equal finite index -/

/-- An ideal `J ⊇ I` with `S ⧸ I` finite and `#(S ⧸ I) ≤ #(S ⧸ J)` is equal to `I`: the surjection
`S ⧸ I → S ⧸ J` is then injective. -/
theorem eq_of_le_of_natCard_quotient_le {S : Type*} [CommRing S] {I J : Ideal S} (h : I ≤ J)
    [Finite (S ⧸ I)] (hc : Nat.card (S ⧸ I) ≤ Nat.card (S ⧸ J)) : J = I := by
  refine le_antisymm (fun x hx => ?_) h
  rw [← Ideal.Quotient.eq_zero_iff_mem] at hx ⊢
  exact ((Ideal.Quotient.factor_surjective h).bijective_of_nat_card_le hc).1
    (by rw [map_zero, Ideal.Quotient.factor_mk, hx])

/-! ### Hensel's lemma for `X² + 1` over a complete ring with residue field `𝔽₉` -/

section Hensel

variable {S : Type*} [CommRing S] (J : Ideal S) [J.IsMaximal] [IsAdicComplete J S]

/-- If `S` is `J`-adically complete with residue field of nine elements and characteristic `3`,
then `S` contains a square root of `−1`: `−1` is a square in `𝔽₉`, its square root is a simple root
of `X² + 1`, and Hensel's lemma lifts it. -/
theorem exists_sq_add_one_eq_zero_of_natCard [Finite (S ⧸ J)] (hcard : Nat.card (S ⧸ J) = 9)
    (h3 : Ideal.Quotient.mk J 3 = 0) : ∃ β : S, β ^ 2 + 1 = 0 := by
  have : Fintype (S ⧸ J) := Fintype.ofFinite _
  rw [map_ofNat] at h3
  -- a nonzero square root `i` of `−1` in `𝔽₉`, where `2 ≠ 0` since the characteristic is `3`
  obtain ⟨i, hi⟩ := (FiniteField.isSquare_neg_one_iff (F := S ⧸ J)).2
    (by rw [← Nat.card_eq_fintype_card, hcard]; decide)
  have h2 : (2 : S ⧸ J) ≠ 0 := fun h => one_ne_zero (by linear_combination h3 - h)
  have hi0 : i ≠ 0 := fun h => by simp [h] at hi
  obtain ⟨a₀, rfl⟩ := Ideal.Quotient.mk_surjective i
  -- Hensel's lemma: `i` is a simple root of `X² + 1`
  obtain ⟨β, hβ, -⟩ := HenselianRing.is_henselian (I := J) (X ^ 2 + 1) (by monicity!) a₀
    (by rw [← Ideal.Quotient.eq_zero_iff_mem]; simp [sq, ← hi])
    (by
      rw [derivative_add, derivative_X_sq, derivative_one, add_zero, eval_mul, eval_C, eval_X,
        map_mul, map_ofNat]
      exact (isUnit_iff_ne_zero (G₀ := S ⧸ J)).2 (mul_ne_zero h2 hi0))
  exact ⟨β, by simpa using hβ⟩

end Hensel

/-! ### Idempotents and locality -/

section Local

variable {S : Type*} [CommRing S]

/-- In a domain `S` complete at `J`, the idempotents of `S ⧸ J` are `0` and `1`: Hensel's lemma for
`X² − X`, whose derivative `2X − 1` squares to `1` at an idempotent, lifts them to idempotents of
`S`. -/
theorem eq_zero_or_eq_one_of_isIdempotentElem [IsDomain S] (J : Ideal S) [IsAdicComplete J S]
    {e : S ⧸ J} (he : IsIdempotentElem e) : e = 0 ∨ e = 1 := by
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective e
  obtain ⟨b, hb, hba⟩ := HenselianRing.is_henselian (I := J) (X ^ 2 - X) (by monicity!) a
    (by rw [← Ideal.Quotient.eq_zero_iff_mem, eval_sub, eval_pow, eval_X, map_sub, map_pow, sq,
      he.eq, sub_self])
    (by
      rw [derivative_sub, derivative_X_sq, derivative_X, eval_sub, eval_mul, eval_C, eval_X,
        eval_one, map_sub, map_mul, map_ofNat, map_one]
      exact isUnit_iff_exists_inv.2
        ⟨2 * Ideal.Quotient.mk J a - 1, by linear_combination 4 * he.eq⟩)
  rw [IsRoot.def, eval_sub, eval_pow, eval_X, sub_eq_zero, sq] at hb
  rw [← Ideal.Quotient.eq.2 hba]
  rcases IsIdempotentElem.iff_eq_zero_or_one.1 hb with rfl | rfl <;> simp

/-- A nontrivial Artinian ring whose only idempotents are `0` and `1` is local: two maximal ideals
would give a coordinate idempotent in the product decomposition of the reduction, which lifts
along the nilradical. -/
theorem isLocalRing_of_isIdempotentElem [Nontrivial S] [IsArtinianRing S]
    (h : ∀ e : S, IsIdempotentElem e → e = 0 ∨ e = 1) : IsLocalRing S := by
  classical
  obtain ⟨m, hm⟩ := Ideal.exists_maximal S
  refine IsLocalRing.of_unique_max_ideal ⟨m, hm, fun m' (hm' : m'.IsMaximal) =>
    by_contra fun hne => ?_⟩
  let M : MaximalSpectrum S := ⟨m, hm⟩
  let M' : MaximalSpectrum S := ⟨m', hm'⟩
  have hMM' : M ≠ M' := fun h => hne (congrArg MaximalSpectrum.asIdeal h).symm
  -- the coordinate idempotent at `m'`, pulled back to `S ⧸ nilradical S` and lifted to `S`
  let ε : ∀ N : MaximalSpectrum S, S ⧸ N.asIdeal := Pi.single M' 1
  have hε : IsIdempotentElem ε := by rw [IsIdempotentElem, ← Pi.single_mul, one_mul]
  obtain ⟨e, he, hee⟩ := exists_isIdempotentElem_eq_of_ker_isNilpotent
    (Ideal.Quotient.mk (nilradical S))
    (fun x hx => mem_nilradical.1 (by rwa [Ideal.mk_ker] at hx))
    ((IsArtinianRing.quotNilradicalEquivPi (R := S)).symm ε)
    (RingHom.mem_range.2 (Ideal.Quotient.mk_surjective _)) (hε.map _)
  have hε' := congrArg (IsArtinianRing.quotNilradicalEquivPi (R := S)) hee
  rw [AlgEquiv.apply_symm_apply] at hε'
  rcases h e he with rfl | rfl
  · rw [map_zero, map_zero] at hε'
    exact zero_ne_one ((congrFun hε' M').trans (Pi.single_eq_same M' 1))
  · rw [map_one, map_one] at hε'
    exact one_ne_zero ((congrFun hε' M).trans (Pi.single_eq_of_ne hMM' 1))

/-- Units lift along the quotient by an ideal contained in the Jacobson radical. -/
theorem isUnit_of_isUnit_mk {J : Ideal S} (hJ : J ≤ (⊥ : Ideal S).jacobson) {a : S}
    (h : IsUnit (Ideal.Quotient.mk J a)) : IsUnit a := by
  obtain ⟨b, hb⟩ := h.exists_right_inv
  obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective b
  have h1 := Ideal.mem_jacobson_bot.1 (hJ (Ideal.Quotient.eq_zero_iff_mem.1
    (by rw [map_sub, map_mul, hb, map_one, sub_self] : Ideal.Quotient.mk J (a * b - 1) = 0))) 1
  rw [mul_one, sub_add_cancel] at h1
  exact isUnit_of_mul_isUnit_left h1

/-- A ring complete at `J` with `S ⧸ J` local is local. -/
theorem isLocalRing_of_quotient (J : Ideal S) [IsAdicComplete J S] [IsLocalRing (S ⧸ J)] :
    IsLocalRing S :=
  haveI : IsLocalHom (Ideal.Quotient.mk J) :=
    ⟨fun _ => isUnit_of_isUnit_mk (IsAdicComplete.le_jacobson_bot J)⟩
  (Ideal.Quotient.mk J).domain_isLocalRing

end Local

end PadicFields.AdicComplete

end
