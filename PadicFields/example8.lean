import PadicFields.example7

/-!
# The expected mass of the totally ramified quadratic extensions of `ℚ₃`

Part 2, step 1. MassFormula's second mass formula, `tsum_one_div_w_mul_q_pow_c`, says that for any
complete set `R` of representatives of the `ℚ₃`-isomorphism classes in `sigma ℚ_[3] 2` (the totally
ramified quadratic subextensions of a separable closure),
`∑ E ∈ R, 1 / (w E * q ^ c E) = 1`, where `q` is the residue cardinality, `w E` the number of
`ℚ₃`-automorphisms, and `c E = d E + 1 - 2` the normalized discriminant exponent.

Here `q = 3` (`q_eq`), the residue characteristic is `3` (`ringChar_residueField`), and every `E` in
the class is tame since `3 ∤ 2`, so `c E = 0` and, with the bound `1 ≤ d E`, `d E = 1`
(`c_eq_zero`, `d_eq_one`). The formula therefore specializes to `∑ E ∈ R, 1 / w E = 1`
(`tsum_one_div_w`), and the discriminant-weighted sum `∑ E ∈ R, 1 / (w E * 3 ^ d E)` is `1 / 3`
(`tsum_one_div_w_mul_three_pow_d`). `R` stays an arbitrary representative set: that `{K', L'}` is
one, and that `w K' = w L' = 2`, are later steps.
-/

open ValuativeRel MassFormula
open scoped ENNReal

noncomputable section

namespace PadicFields.Example8

/-- The residue field of `ℚ₃` has cardinality `3`. -/
theorem q_eq : q ℚ_[3] = 3 := by
  rw [q, Nat.card_congr (Example2.residueFieldEquiv (p := 3)).toEquiv, Nat.card_zmod]

/-- The residue characteristic of `ℚ₃` is `3`. -/
theorem ringChar_residueField : ringChar 𝓀[ℚ_[3]] = 3 :=
  ringChar.eq_iff.2
    (charP_of_injective_ringHom (Example2.residueFieldEquiv (p := 3)).symm.toRingHom.injective 3)

variable {E : IntermediateField ℚ_[3] (SeparableClosure ℚ_[3])}

/-- Totally ramified quadratic extensions of `ℚ₃` are tame: `c E = 0`. -/
theorem c_eq_zero (hE : E ∈ sigma ℚ_[3] 2) : c E = 0 :=
  (c_eq_zero_iff ℚ_[3] 2 two_pos E hE).2 (by rw [ringChar_residueField]; decide)

/-- Totally ramified quadratic extensions of `ℚ₃` have discriminant exponent `d E = 1`. -/
theorem d_eq_one (hE : E ∈ sigma ℚ_[3] 2) : d E = 1 := by
  have h1 := sub_one_le_d ℚ_[3] 2 two_pos E hE
  have h2 := c_eq_zero hE
  unfold c at h2
  rw [(mem_sigma.1 hE).1] at h2
  omega

variable (R : Set (IntermediateField ℚ_[3] (SeparableClosure ℚ_[3])))
  (hR : IsRepresentativeSet 2 R)
include hR

/-- The mass formula for `ℚ₃` with the residue cardinality written out. -/
theorem tsum_one_div_w_mul_three_pow_c : ∑' M : R, 1 / ((w M.1 : ℝ≥0∞) * 3 ^ c M.1) = 1 := by
  have h := tsum_one_div_w_mul_q_pow_c ℚ_[3] 2 two_pos R hR
  rwa [q_eq, Nat.cast_ofNat] at h

/-- **The expected mass.** Over a complete set of representatives of the totally ramified
quadratic extensions of `ℚ₃`, `∑ 1 / w E = 1`. -/
theorem tsum_one_div_w : ∑' M : R, 1 / (w M.1 : ℝ≥0∞) = 1 :=
  (tsum_congr fun M => by rw [c_eq_zero (hR.1 M.2), pow_zero, mul_one]).trans
    (tsum_one_div_w_mul_three_pow_c R hR)

/-- The discriminant-weighted mass `∑ 1 / (w E * 3 ^ d E)` of the same class is `1 / 3`. -/
theorem tsum_one_div_w_mul_three_pow_d :
    ∑' M : R, 1 / ((w M.1 : ℝ≥0∞) * 3 ^ d M.1) = 1 / 3 := by
  calc ∑' M : R, 1 / ((w M.1 : ℝ≥0∞) * 3 ^ d M.1)
      = ∑' M : R, 1 / (w M.1 : ℝ≥0∞) * (1 / 3) := by
        refine tsum_congr fun M => ?_
        rw [d_eq_one (hR.1 M.2), pow_one, one_div, one_div, one_div,
          ENNReal.mul_inv (Or.inr (by simp)) (Or.inl (by simp))]
    _ = 1 / 3 := by rw [ENNReal.tsum_mul_right, tsum_one_div_w R hR, one_mul]

end PadicFields.Example8

end
