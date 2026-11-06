import Cases.Q3Deg2.Fields

/-!
# Invariants of the ramified pair `K' = ℚ₃(√−3)`, `L' = ℚ₃(√−6)`

Everything here is read off from `PadicFields.Eisenstein` with `p = 3` and `a = 3, 6`: the
ramification index `e = 2` (`ramificationIdx_K'`, `ramificationIdx_L'`), the residue degree
`f = 1` (`inertiaDeg_K'`, `inertiaDeg_L'`), membership in MassFormula's totally ramified class
`sigma ℚ_[3] 2` (`K'_mem_sigma`, `L'_mem_sigma`), the uniformizers `√−3`, `√−6`
(`maximalIdealAbove_K'`, `maximalIdealAbove_L'`), and the residue fields `𝔽₃`
(`residueEquiv_K'`, `residueEquiv_L'`). The last two are the residue data that the Panayi
certificate of `Certificate.lean` is checked against.
-/

noncomputable section

open Polynomial ValuativeRel IntermediateField PadicFields

namespace Q3Deg2.Ramified

theorem ramificationIdx_K' : MassFormula.ramificationIdx K' = 2 :=
  Eisenstein.ramificationIdx_adjoin 3 (by decide) (by decide) aeval_root3

theorem ramificationIdx_L' : MassFormula.ramificationIdx L' = 2 :=
  Eisenstein.ramificationIdx_adjoin 6 (by decide) (by decide) aeval_root6

theorem inertiaDeg_K' : Ideal.inertiaDeg (MassFormula.maximalIdealAbove K') 𝒪[ℚ_[3]] = 1 :=
  Eisenstein.inertiaDeg_adjoin 3 (by decide) (by decide) aeval_root3

theorem inertiaDeg_L' : Ideal.inertiaDeg (MassFormula.maximalIdealAbove L') 𝒪[ℚ_[3]] = 1 :=
  Eisenstein.inertiaDeg_adjoin 6 (by decide) (by decide) aeval_root6

/-- `√-3` is a uniformizer of `K'`. -/
theorem maximalIdealAbove_K' : MassFormula.maximalIdealAbove K' =
    Ideal.span {MassFormula.integralGen (Eisenstein.isIntegral 3 aeval_root3)} :=
  Eisenstein.maximalIdealAbove_eq 3 (by decide) (by decide) aeval_root3

/-- `√-6` is a uniformizer of `L'`. -/
theorem maximalIdealAbove_L' : MassFormula.maximalIdealAbove L' =
    Ideal.span {MassFormula.integralGen (Eisenstein.isIntegral 6 aeval_root6)} :=
  Eisenstein.maximalIdealAbove_eq 6 (by decide) (by decide) aeval_root6

theorem K'_mem_sigma : K' ∈ MassFormula.sigma ℚ_[3] 2 :=
  Eisenstein.mem_sigma_adjoin 3 (by decide) (by decide) aeval_root3

theorem L'_mem_sigma : L' ∈ MassFormula.sigma ℚ_[3] 2 :=
  Eisenstein.mem_sigma_adjoin 6 (by decide) (by decide) aeval_root6

/-- The residue field of `K'` is `𝔽₃`. -/
def residueEquiv_K' : MassFormula.integers K' ⧸ MassFormula.maximalIdealAbove K' ≃+* ZMod 3 :=
  Eisenstein.residueEquiv 3 (by decide) (by decide) aeval_root3

/-- The residue field of `L'` is `𝔽₃`. -/
def residueEquiv_L' : MassFormula.integers L' ⧸ MassFormula.maximalIdealAbove L' ≃+* ZMod 3 :=
  Eisenstein.residueEquiv 6 (by decide) (by decide) aeval_root6

end Q3Deg2.Ramified

end
