import PadicFields.example2
import PadicFields.example4

/-!
# The Panayi certificate for `X² + 6` over `ℚ₃(√−3)`

We equip `O = MassFormula.integers Example2.K'`, the ring of integers of our model of `ℚ₃(√−3)`,
with the residue data of `PadicFields.Panayi`: the uniformizer is `π = √−3`, the reduction map is
the quotient by the maximal ideal followed by `Example2.residueEquiv_K' : _ ≃+* ZMod 3`, and the
representatives are `0, 1, 2`. The main result, `valid_certXSqAddSix`, is that the tree
`Panayi.certXSqAddSix O` of `example4.lean` is valid for this data:

* at the root, `H = X² + 6` reduces to `X²`, so the residues `1` and `2` are rejected, and at
  residue `0` the exact identity `H (0 + π Y) = π² (Y² − 2)` holds because `π² = −3`;
* at the child, `G = Y² − 2` takes the nonzero values `1, 2, 2`, so every residue is rejected.

Soundness of a valid certificate, and the resulting non-isomorphism, are later steps.
-/

noncomputable section

open Polynomial ValuativeRel

namespace PadicFields.Example5

/-- The ring of integers of `K' = ℚ₃(√−3)`. -/
abbrev OK : Type := MassFormula.integers Example2.K'

/-- The uniformizer `√−3` of `OK`. -/
def unif : OK := MassFormula.integralGen (Example2.isIntegral 3 Example2.aeval_root3)

theorem root3_sq : Example2.root3 ^ 2 = -3 := by
  have h := Example2.aeval_root3
  simp [map_ofNat] at h
  linear_combination h

/-- The defining relation `π² = −3`. The two `Subtype.ext`s cross the coercions
`OK → K' → SeparableClosure ℚ_[3]`, along which `π` is `root3` by definition. -/
theorem unif_sq : unif ^ 2 = -3 := Subtype.ext (Subtype.ext root3_sq)

theorem unif_ne_zero : unif ≠ 0 := fun h => absurd unif_sq (by simp [h])

/-- Reduction `OK → 𝔽₃`: the quotient by the maximal ideal, followed by the identification of the
residue field certified in milestone 2. -/
def red : OK →+* ZMod 3 :=
  (Example2.residueEquiv_K' : _ ≃+* ZMod 3).toRingHom.comp
    (Ideal.Quotient.mk (MassFormula.maximalIdealAbove Example2.K'))

theorem red_apply (x : OK) :
    red x = Example2.residueEquiv_K' (Ideal.Quotient.mk _ x) :=
  rfl

theorem ker_red : RingHom.ker red = Ideal.span {unif} := by
  have hspan : Ideal.span {unif} = MassFormula.maximalIdealAbove Example2.K' :=
    Example2.maximalIdealAbove_K'.symm
  rw [hspan]
  ext x
  rw [RingHom.mem_ker, red_apply, EmbeddingLike.map_eq_zero_iff, Ideal.Quotient.eq_zero_iff_mem]

/-- The residue data of `OK`: uniformizer `√−3`, reduction to `𝔽₃`, representatives `0, 1, 2`. -/
def resData : Panayi.ResidueData OK (ZMod 3) where
  π := unif
  ρ := red
  rep c := (c.val : OK)
  ρ_rep c := by simp
  ker_ρ := ker_red
  π_ne_zero := unif_ne_zero

@[simp] theorem resData_π : resData.π = unif := rfl

@[simp] theorem resData_ρ : resData.ρ = red := rfl

@[simp] theorem resData_rep (c : ZMod 3) : resData.rep c = (c.val : OK) := rfl

@[simp] theorem resData_rep_zero : resData.rep 0 = 0 := by simp

/-! ### The local conditions -/

theorem C_unif_sq : (C unif : OK[X]) ^ 2 = -3 := by
  rw [← C_pow, unif_sq, map_neg, map_ofNat]

/-- The normalization identity at residue `0`: `H (0 + π Y) = π² (Y² − 2)`. -/
theorem comp_identity :
    (X ^ 2 + 6 : OK[X]).comp (C (0 : OK) + C unif * X) = C (unif ^ 2) * (X ^ 2 - 2) := by
  simp only [map_zero, zero_add, add_comp, pow_comp, X_comp, ofNat_comp, C_pow]
  linear_combination (2 : OK[X]) * C_unif_sq

/-- Reduction of the root polynomial: `X² + 6` evaluates to `c² + 6` in `𝔽₃`. -/
theorem eval_map_root (c : ZMod 3) : eval c ((X ^ 2 + 6 : OK[X]).map red) = c ^ 2 + 6 := by
  simp

/-- Reduction of the child polynomial: `Y² − 2` evaluates to `c² − 2` in `𝔽₃`. -/
theorem eval_map_child (c : ZMod 3) : eval c ((X ^ 2 - 2 : OK[X]).map red) = c ^ 2 - 2 := by
  simp

/-- The certificate of `example4.lean` is valid for `OK`: this is the Panayi run showing that
`X² + 6` has no root in the ring of integers of `ℚ₃(√−3)`. -/
theorem valid_certXSqAddSix : Panayi.Cert.Valid resData (Panayi.certXSqAddSix OK) := by
  intro c
  rcases eq_or_ne c 0 with rfl | hc
  · refine ⟨?_, fun c' => ?_⟩
    · simpa using comp_identity
    · simp only [resData_ρ, eval_map_child]
      revert c'
      decide
  · simp only [hc, ↓reduceIte, resData_ρ, eval_map_root]
    revert c
    decide

end PadicFields.Example5

end
