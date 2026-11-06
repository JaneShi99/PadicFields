import Cases.Q3Deg2.Ramified
import PadicFields.Panayi.Soundness

/-!
# The Panayi certificate: `X² + 6` has no root in `ℚ₃(√−3)`, so `K' ≇ L'`

The pair `K' = ℚ₃(√−3)`, `L' = ℚ₃(√−6)` has the same invariants `(e, f) = (2, 1)`, so Part 1
separates them with Panayi's algorithm, checked against a certificate.

* **The certificate** `certXSqAddSix` for `X² + 6` over a ring with residue field `𝔽₃`: residues
  `1` and `2` are rejected; at residue `0` the substitution `X = π Y` divided by `π²` leads to
  `Y² − 2`, all of whose residues are rejected. (A generator produces such trees; this one is
  written by hand.)
* **The residue data** of `OK = integers K'`: uniformizer `π = √−3` (`unif`, with `π² = −3`),
  reduction `red` to `𝔽₃` through `Ramified.residueEquiv_K'`, representatives `0, 1, 2`
  (`resData`).
* **Validity** (`valid_certXSqAddSix`): at the root, `H = X² + 6` reduces to `X²`, so residues `1`
  and `2` are rejected, and at residue `0` the exact identity `H (0 + π Y) = π² (Y² − 2)` holds
  because `π² = −3` (`comp_identity`); at the child, `Y² − 2` takes the values `1, 2, 2`.
* **Conclusion.** Soundness (`PadicFields.Panayi.Cert.Valid.eval_ne_zero`) gives
  `no_root_X_sq_add_six`: `X² + 6` has no root in `OK`. Any root in the field `K'` is integral, so
  there is none (`no_root_K'`); a `ℚ₃`-isomorphism `L' → K'` would carry `√−6` to such a root, so
  there is no isomorphism in either direction (`isEmpty_algEquiv_L'_K'`,
  `isEmpty_algEquiv_K'_L'`), nor between the quotient models (`isEmpty_algEquiv_L_K`,
  `isEmpty_algEquiv_K_L`), and `K' ≠ L'` as intermediate fields (`K'_ne_L'`).
-/

noncomputable section

open Polynomial ValuativeRel IntermediateField PadicFields

namespace Q3Deg2.Certificate

/-- The shape of the certificate for `X² + 6` over a ring with residue field `𝔽₃`: residues `1`
and `2` are rejected; at residue `0` the substitution `X = π Y` divided by `π ^ 2` leads to
`Y² − 2`, all of whose residues are rejected. -/
def certXSqAddSix (O : Type*) [CommRing O] : Panayi.Cert O (ZMod 3) :=
  .node (X ^ 2 + 6) (fun _ => 2) fun c =>
    if c = 0 then .node (X ^ 2 - 2) (fun _ => 0) (fun _ => .reject) else .reject

/-! ### The residue data of the ring of integers of `K'` -/

/-- The ring of integers of `K' = ℚ₃(√−3)`. -/
abbrev OK : Type := MassFormula.integers K'

/-- The uniformizer `√−3` of `OK`. -/
def unif : OK := MassFormula.integralGen (Eisenstein.isIntegral 3 aeval_root3)

theorem root3_sq : root3 ^ 2 = -3 := by
  simpa [map_ofNat, eq_neg_iff_add_eq_zero] using aeval_root3

/-- The defining relation `π² = −3`. The two `Subtype.ext`s cross the coercions
`OK → K' → SeparableClosure ℚ_[3]`, along which `π` is `root3` by definition. -/
theorem unif_sq : unif ^ 2 = -3 := Subtype.ext (Subtype.ext root3_sq)

theorem unif_ne_zero : unif ≠ 0 := fun h => absurd unif_sq (by simp [h])

/-- Reduction `OK → 𝔽₃`: the quotient by the maximal ideal, followed by the identification of the
residue field. -/
def red : OK →+* ZMod 3 :=
  (Ramified.residueEquiv_K' : _ ≃+* ZMod 3).toRingHom.comp
    (Ideal.Quotient.mk (MassFormula.maximalIdealAbove K'))

theorem red_apply (x : OK) : red x = Ramified.residueEquiv_K' (Ideal.Quotient.mk _ x) := rfl

/-- The kernel of reduction is the maximal ideal, which `Ramified.maximalIdealAbove_K'` identifies
with `(√−3)`. -/
theorem ker_red : RingHom.ker red = MassFormula.maximalIdealAbove K' := by
  ext x
  rw [RingHom.mem_ker, red_apply, EmbeddingLike.map_eq_zero_iff, Ideal.Quotient.eq_zero_iff_mem]

/-- The residue data of `OK`: uniformizer `√−3`, reduction to `𝔽₃`, representatives `0, 1, 2`. -/
@[simps]
def resData : Panayi.ResidueData OK (ZMod 3) where
  π := unif
  ρ := red
  rep c := (c.val : OK)
  ρ_rep c := by simp
  ker_ρ := ker_red.trans Ramified.maximalIdealAbove_K'
  π_ne_zero := unif_ne_zero

/-! ### The local conditions -/

theorem C_unif_sq : (C unif : OK[X]) ^ 2 = -3 := by
  rw [← C_pow, unif_sq, map_neg, map_ofNat]

/-- The normalization identity at residue `0`: `H (0 + π Y) = π² (Y² − 2)`. -/
theorem comp_identity :
    (X ^ 2 + 6 : OK[X]).comp (C (0 : OK) + C unif * X) = C (unif ^ 2) * (X ^ 2 - 2) := by
  simp only [map_zero, zero_add, add_comp, pow_comp, X_comp, ofNat_comp, C_pow]
  linear_combination (2 : OK[X]) * C_unif_sq

/-- The certificate is valid for `OK`: this is the Panayi run showing that `X² + 6` has no root in
the ring of integers of `ℚ₃(√−3)`. -/
theorem valid_certXSqAddSix : Panayi.Cert.Valid resData (certXSqAddSix OK) := by
  intro c
  rcases eq_or_ne c 0 with rfl | hc
  · -- residue `0` continues: the normalization identity, then `Y² − 2` has no root in `𝔽₃`
    refine ⟨by simpa using comp_identity, fun c' => ?_⟩
    suffices h : ∀ c : ZMod 3, c ^ 2 - 2 ≠ 0 by simpa using h c'
    decide
  · -- residues `1`, `2` are rejected: `X² + 6` reduces to `c² ≠ 0`
    suffices h : ∀ c : ZMod 3, c ≠ 0 → c ^ 2 + 6 ≠ 0 by simpa [hc] using h c hc
    decide

/-! ### No root, no isomorphism -/

/-- The Panayi conclusion: `X² + 6` has no root in the ring of integers of `ℚ₃(√−3)`. -/
theorem no_root_X_sq_add_six (x : OK) : x ^ 2 + 6 ≠ 0 := by
  simpa [certXSqAddSix] using valid_certXSqAddSix.eval_ne_zero x

/-- A root of `X² + 6` in `K'` is integral over `𝒪[ℚ₃]`, so it lies in the ring of integers,
where `no_root_X_sq_add_six` forbids it. -/
theorem no_root_K' (x : K') : x ^ 2 + 6 ≠ 0 := fun hx =>
  no_root_X_sq_add_six
    ⟨x, (mem_integralClosure_iff _ _).2
      ⟨X ^ 2 + C (6 : 𝒪[ℚ_[3]]), monic_X_pow_add_C _ two_ne_zero, by simpa [map_ofNat] using hx⟩⟩
    (Subtype.ext hx)

theorem root6_sq : root6 ^ 2 + 6 = 0 := by
  simpa [map_ofNat] using aeval_root6

/-- The generator `√−6` of `L'` satisfies `X² + 6`; the `Subtype.ext` crosses the coercion
`L' → SeparableClosure ℚ_[3]`, along which the generator is `root6` by definition. -/
theorem gen_root6_sq : (AdjoinSimple.gen ℚ_[3] root6) ^ 2 + 6 = 0 :=
  Subtype.ext root6_sq

/-- No `ℚ₃`-algebra isomorphism `ℚ₃(√−6) → ℚ₃(√−3)`: it would send `√−6` to a root of
`X² + 6` in `K'`. -/
theorem isEmpty_algEquiv_L'_K' : IsEmpty (L' ≃ₐ[ℚ_[3]] K') :=
  ⟨fun φ => no_root_K' (φ (AdjoinSimple.gen ℚ_[3] root6))
    (by simpa [map_ofNat] using congrArg φ gen_root6_sq)⟩

theorem isEmpty_algEquiv_K'_L' : IsEmpty (K' ≃ₐ[ℚ_[3]] L') :=
  ⟨fun φ => isEmpty_algEquiv_L'_K'.false φ.symm⟩

/-- The original quotient fields `ℚ₃[x]/(x² + 6)` and `ℚ₃[x]/(x² + 3)` are not isomorphic. -/
theorem isEmpty_algEquiv_L_K : IsEmpty (L ≃ₐ[ℚ_[3]] K) :=
  ⟨fun φ => isEmpty_algEquiv_L'_K'.false ((equiv_L.symm.trans φ).trans equiv_K)⟩

theorem isEmpty_algEquiv_K_L : IsEmpty (K ≃ₐ[ℚ_[3]] L) :=
  ⟨fun φ => isEmpty_algEquiv_L_K.false φ.symm⟩

/-- The two candidates are distinct intermediate fields: equality would give a `ℚ₃`-isomorphism. -/
theorem K'_ne_L' : K' ≠ L' :=
  fun h => isEmpty_algEquiv_K'_L'.false (IntermediateField.equivOfEq h)

end Q3Deg2.Certificate

end
