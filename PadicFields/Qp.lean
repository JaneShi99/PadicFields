import MassFormula

/-!
# The local field `ℚ_[p]`: valuation ring, residue field, residue cardinality

Mathlib makes `ℚ_[p]` a nonarchimedean local field, with valuation ring `𝒪[ℚ_[p]]`, maximal ideal
`𝓂[ℚ_[p]]` and residue field `𝓀[ℚ_[p]]`, and `MassFormula` is stated in these terms. This file
identifies them with the classical objects; a case over `ℚ_[p]` uses these identifications to
compute in `𝒪[ℚ_[p]]`.

* `padicIntEquiv : ℤ_[p] ≃+* 𝒪[ℚ_[p]]`: `ℤ_[p]` is the valuation ring (`‖x‖ ≤ 1 ↔ v x ≤ 1`).
* `irreducible_p`, `maximalIdeal_eq`: `p` is a uniformizer and `𝓂[ℚ_[p]] = (p)`;
  `pow_p_dvd_int_iff` reads divisibility of integers in `𝒪[ℚ_[p]]`.
* `residueFieldEquiv : 𝓀[ℚ_[p]] ≃+* ZMod p`: the residue field is `𝔽_p`.
* `q_eq : q ℚ_[p] = p`, `natCard_residueField`, `ringChar_residueField`: the residue cardinality
  and the residue characteristic.
-/

noncomputable section

open ValuativeRel MassFormula

namespace PadicFields.Qp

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

/-- The residue field of `ℚ_[p]` has cardinality `p`. -/
theorem q_eq : q ℚ_[p] = p := by
  rw [q, Nat.card_congr (residueFieldEquiv (p := p)).toEquiv, Nat.card_zmod]

theorem natCard_residueField : Nat.card (𝒪[ℚ_[p]] ⧸ 𝓂[ℚ_[p]]) = p := q_eq

/-- The residue characteristic of `ℚ_[p]` is `p`. -/
theorem ringChar_residueField : ringChar 𝓀[ℚ_[p]] = p :=
  ringChar.eq_iff.2
    (charP_of_injective_ringHom (residueFieldEquiv (p := p)).symm.toRingHom.injective p)

end PadicFields.Qp

end
