import Mathlib.RingTheory.Discriminant
import Mathlib.RingTheory.Norm.Transitivity
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.RingTheory.Trace.Quotient
import Mathlib.RingTheory.DiscreteValuationRing.Basic
import Mathlib.RingTheory.DedekindDomain.Ideal.Lemmas
import Mathlib.NumberTheory.RamificationInertia.Ramification

/-!
# Discriminants in a tower, modulo the maximal ideal, and in a discrete valuation ring

General algebra for step G3b of the general mass formula (no local fields here).

* `span_discr_eq_span_discr`: two bases of a free algebra have discriminants that differ by the
  square of a unit, so they generate the same ideal.
* `discr_smulTower`: **the tower formula for discriminants.** For `R → S → A` with `b` an
  `R`-basis of `S` and `c` an `S`-basis of `A`,
  `discr R (b.smulTower c) = N_{S/R}(discr S c) · (discr R b)^{rank_S A}`.
  The trace matrix of `b.smulTower c` factors as `(1 ⊗ traceMatrix R b) · B`, where `B` is the
  block matrix whose blocks are the regular representations (`Algebra.leftMulMatrix b`) of the
  entries of `traceMatrix S c` (`traceMatrix_smulTower'`); the determinant of `B` is the norm of
  `discr S c` by Silvester's theorem on block determinants (`Matrix.det_det`), and the
  determinant of the Kronecker factor is `(discr R b)^{rank}` (`Matrix.det_kronecker`).
* `mk_discr`, `isUnit_discr_of_isMaximal_map`: over a local ring `R` with finite residue field,
  the discriminant of an `R`-basis of `S` reduces to the discriminant of the induced basis of
  `S ⧸ 𝔪S`; when `𝔪S` is maximal the latter is a nonzero element of a finite separable field
  extension, so the discriminant is a unit.
* `multiplicity_maximalIdeal_span`: in a discrete valuation ring, the multiplicity of the
  maximal ideal in the ideal `(u ϖ^k)` is `k`; `map_eq_maximalIdeal_of_ramificationIdx'_eq_one`:
  an ideal with ramification index `1` in a discrete valuation ring extends to the maximal ideal.
-/

noncomputable section

open Module

namespace GeneralMassFormula

/-! ### Change of basis -/

section ChangeOfBasis

variable {R S ι : Type*} [CommRing R] [CommRing S] [Algebra R S] [Fintype ι] [DecidableEq ι]

/-- Two bases of a free algebra generate the same discriminant ideal. -/
theorem span_discr_eq_span_discr (b b' : Basis ι R S) :
    Ideal.span {Algebra.discr R b'} = Ideal.span {Algebra.discr R b} := by
  have h := Algebra.discr_of_matrix_vecMul (⇑b) (b.toMatrix b')
  rw [Basis.toMatrix_map_vecMul] at h
  rw [h, Ideal.span_singleton_mul_left_unit ((b.det_apply b' ▸ b.isUnit_det b').pow 2)]

end ChangeOfBasis

/-! ### The tower formula -/

section Tower

variable {R S A ι ι' : Type*} [CommRing R] [CommRing S] [CommRing A] [Algebra R S] [Algebra S A]
  [Algebra R A] [IsScalarTower R S A] [Fintype ι] [Fintype ι'] [DecidableEq ι] [DecidableEq ι']

open Matrix Kronecker in
/-- The trace matrix of the tower basis `b.smulTower' c` (indexed by `ι' × ι`, the `S`-index
first) is the product of the block-diagonal matrix with blocks `traceMatrix R b` and the block
matrix of regular representations of the entries of `traceMatrix S c`. -/
theorem traceMatrix_smulTower' (b : Basis ι R S) (c : Basis ι' S A) :
    Algebra.traceMatrix R (b.smulTower' c) =
      (1 ⊗ₖ Algebra.traceMatrix R b) *
        Matrix.comp ι' ι' ι ι R
          ((Algebra.traceMatrix S c).map (Algebra.leftMulMatrix b).toRingHom) := by
  ext ⟨j, i⟩ ⟨l, k⟩
  rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_comm]
  simp only [Matrix.kroneckerMap_apply, Matrix.one_apply, ite_mul, one_mul, zero_mul,
    Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  -- the right-hand side is `∑ m, traceMatrix R b i m * leftMulMatrix b (traceMatrix S c j l) m k`
  change _ = ∑ m, Algebra.traceMatrix R b i m *
    Algebra.leftMulMatrix b (Algebra.traceMatrix S c j l) m k
  rw [Algebra.traceMatrix_apply, Algebra.traceForm_apply, Basis.smulTower'_apply,
    Basis.smulTower'_apply]
  dsimp only
  rw [smul_mul_assoc, mul_smul_comm, smul_smul, ← Algebra.trace_trace_of_basis b c, map_smul,
    smul_eq_mul, ← Algebra.traceForm_apply S, ← Algebra.traceMatrix_apply S c]
  -- expand `b k * T` in the basis `b`
  have hexp : b k * Algebra.traceMatrix S c j l =
      ∑ m, Algebra.leftMulMatrix b (Algebra.traceMatrix S c j l) m k • b m := by
    rw [mul_comm]
    conv_lhs => rw [← b.sum_repr (Algebra.traceMatrix S c j l * b k)]
    exact Finset.sum_congr rfl fun m _ => by rw [Algebra.leftMulMatrix_eq_repr_mul]
  rw [mul_assoc, hexp, Finset.mul_sum, map_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [mul_smul_comm, map_smul, smul_eq_mul, ← Algebra.traceForm_apply R,
    ← Algebra.traceMatrix_apply R b, mul_comm]

/-- **The tower formula for discriminants**, for the basis `b.smulTower' c`. -/
theorem discr_smulTower' (b : Basis ι R S) (c : Basis ι' S A) :
    Algebra.discr R (b.smulTower' c) =
      Algebra.norm R (Algebra.discr S c) * Algebra.discr R b ^ Fintype.card ι' := by
  rw [Algebra.discr_def, traceMatrix_smulTower', Matrix.det_mul, Matrix.det_kronecker,
    Matrix.det_one, one_pow, one_mul, ← Matrix.det_det, ← Algebra.discr_def, ← Algebra.discr_def,
    AlgHom.toRingHom_eq_coe, RingHom.coe_coe, ← Algebra.norm_eq_matrix_det, mul_comm]

/-- **The tower formula for discriminants.** For `R → S → A` with `b` an `R`-basis of `S` and
`c` an `S`-basis of `A`, `discr R (b.smulTower c) = N_{S/R}(discr S c) · (discr R b)^{rank_S A}`. -/
theorem discr_smulTower (b : Basis ι R S) (c : Basis ι' S A) :
    Algebra.discr R (b.smulTower c) =
      Algebra.norm R (Algebra.discr S c) * Algebra.discr R b ^ Fintype.card ι' := by
  rw [← discr_smulTower' b c, Basis.smulTower', Basis.coe_reindex, Algebra.discr_reindex]

end Tower

/-! ### Reduction modulo the maximal ideal -/

section Quotient

variable {R S ι : Type*} [CommRing R] [CommRing S] [Algebra R S] [IsLocalRing R]
  [Module.Free R S] [Module.Finite R S] [Fintype ι] [DecidableEq ι]

attribute [local instance] Ideal.Quotient.field

/-- The discriminant of a basis reduces to the discriminant of the induced basis of
`S ⧸ 𝔪S` over the residue field. -/
theorem mk_discr (b : Basis ι R S) :
    Ideal.Quotient.mk (IsLocalRing.maximalIdeal R) (Algebra.discr R b) =
      Algebra.discr (R ⧸ IsLocalRing.maximalIdeal R) (IsLocalRing.basisQuotient b) := by
  rw [Algebra.discr_def, Algebra.discr_def, RingHom.map_det]
  congr 1
  ext i j
  change Ideal.Quotient.mk _ (Algebra.traceMatrix R b i j) = _
  rw [Algebra.traceMatrix_apply, Algebra.traceMatrix_apply, Algebra.traceForm_apply,
    Algebra.traceForm_apply, IsLocalRing.basisQuotient_apply, IsLocalRing.basisQuotient_apply,
    ← map_mul (Ideal.Quotient.mk (Ideal.map (algebraMap R S) (IsLocalRing.maximalIdeal R))),
    Algebra.trace_quotient_mk]

/-- If `𝔪S` is maximal and the residue field of `R` is finite, the discriminant of any basis of
`S` is a unit: it reduces to the discriminant of a basis of the finite separable extension
`S ⧸ 𝔪S` of the residue field, which is nonzero. -/
theorem isUnit_discr_of_isMaximal_map [Finite (R ⧸ IsLocalRing.maximalIdeal R)]
    [(Ideal.map (algebraMap R S) (IsLocalRing.maximalIdeal R)).IsMaximal] (b : Basis ι R S) :
    IsUnit (Algebra.discr R b) := by
  rw [← IsLocalRing.notMem_maximalIdeal, ← Ideal.Quotient.eq_zero_iff_mem, mk_discr]
  have : Module.Finite (R ⧸ IsLocalRing.maximalIdeal R)
      (S ⧸ Ideal.map (algebraMap R S) (IsLocalRing.maximalIdeal R)) :=
    Module.Finite.of_basis (IsLocalRing.basisQuotient b)
  exact Algebra.discr_not_zero_of_basis _ _

end Quotient

/-! ### Discrete valuation rings -/

section DVR

variable {R : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]

/-- In a discrete valuation ring with uniformizer `ϖ`, the multiplicity of the maximal ideal in
the ideal `(u ϖ^k)`, `u` a unit, is `k`. -/
theorem multiplicity_maximalIdeal_span {ϖ u : R} (hϖ : Irreducible ϖ) (hu : IsUnit u) (k : ℕ) :
    multiplicity (IsLocalRing.maximalIdeal R) (Ideal.span {u * ϖ ^ k}) = k := by
  have hmem : ∀ n : ℕ, IsLocalRing.maximalIdeal R ^ n ∣ Ideal.span {u * ϖ ^ k} ↔
      ϖ ^ n ∣ u * ϖ ^ k := by
    intro n
    rw [Ideal.dvd_iff_le, Ideal.span_le, Set.singleton_subset_iff, hϖ.maximalIdeal_eq,
      Ideal.span_singleton_pow, SetLike.mem_coe, Ideal.mem_span_singleton]
  refine multiplicity_eq_of_dvd_of_not_dvd ((hmem k).2 (dvd_mul_left _ _)) ?_
  rw [hmem, pow_succ, mul_comm u]
  intro hdvd
  exact hϖ.not_isUnit
    (isUnit_of_dvd_unit ((mul_dvd_mul_iff_left (pow_ne_zero k hϖ.ne_zero)).1 hdvd) hu)

variable {A : Type*} [CommRing A] [Algebra A R]

/-- An ideal of `A` whose extension to the discrete valuation ring `R` is nonzero and has
ramification index `1` extends to the maximal ideal of `R`. -/
theorem map_eq_maximalIdeal_of_ramificationIdx'_eq_one {p : Ideal A}
    (hp : Ideal.map (algebraMap A R) p ≠ ⊥)
    (h : Ideal.ramificationIdx' p (IsLocalRing.maximalIdeal R) = 1) :
    Ideal.map (algebraMap A R) p = IsLocalRing.maximalIdeal R := by
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible R
  obtain ⟨n, hn⟩ := IsDiscreteValuationRing.ideal_eq_span_pow_irreducible hp hϖ
  rw [← Ideal.span_singleton_pow, ← hϖ.maximalIdeal_eq] at hn
  have hn1 : n = 1 := by
    rw [← h]
    refine (Ideal.ramificationIdx'_spec hn.le ?_).symm
    rw [hn]
    exact (Ideal.pow_succ_lt_pow (IsDiscreteValuationRing.not_a_field R) n).not_ge
  rw [hn, hn1, pow_one]

end DVR

end GeneralMassFormula

end
