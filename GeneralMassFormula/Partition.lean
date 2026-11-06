import GeneralMassFormula.EmbeddingCount
import GeneralMassFormula.Transport

/-!
# The `(e, f)` partition mass over `K`-isomorphism classes, and the degree-`n` sum

Step G5 of the general mass formula. Let `K` be a nonarchimedean local field with residue field
of size `q`.

* **Invariance.** The `(e, f)` partition is closed under `K`-isomorphism
  (`mem_partition_of_algEquiv`): the degree is invariant, and the residue degree is
  (`PadicFields.Invariants.inertiaDeg_eq`), as is `w` (`w_eq_of_algEquiv`).
* **Representatives.** `IsPartitionRepresentativeSet K e f R` says that `R` consists of members of
  the partition and that every member of the partition is `K`-isomorphic to exactly one element
  of `R`; such sets exist (`exists_isPartitionRepresentativeSet`), and summing over one is
  summing over the `K`-isomorphism classes of the partition.
* **The partition mass.** For such an `R`,
  **`tsum_one_div_w_mul_q_pow_d : ∑' M : R, 1 / (w M q^{d M}) = 1 / (f q^{f (e − 1)})`**. The
  embedded sum of G4 (`tsum_partition'`) is regrouped along the fibers of the map sending a
  member of the partition to its representative; the fiber over `M` is the isomorphism class of
  `M`, finite of cardinality `e f / w M` (G1's `ncard_isoClass_mul_w`), on which `d` is constant
  (G3a's `d_eq_of_algEquiv`); so the fiber contributes `(e f / w M) (1 / q^{d M})`, and
  cancelling `e f` from `e / q^{f(e-1)}` gives the claim.
* **The degree-`n` sum.** For a set `R` of representatives of the classes of all extensions of
  degree `n` (`IsDegreeRepresentativeSet`),
  **`tsum_one_div_w_mul_q_pow_d_degree : ∑' M : R, 1 / (w M q^{d M}) = ∑ f ∈ n.divisors,
  1 / (f q^{n − f})`**: the residue degree of a representative divides `n` (G2b), the
  representatives of residue degree `f` form a set of representatives of the `(n / f, f)`
  partition (`isPartitionRepresentativeSet_sep`), and `f (n / f − 1) = n − f`.
-/

noncomputable section

open ValuativeRel MassFormula Module
open scoped ENNReal

namespace GeneralMassFormula

variable {K : Type*} [Field K] [ValuativeRel K] [UniformSpace K] [IsUniformAddGroup K]
  [IsNonarchimedeanLocalField K]

/-! ### The partition is closed under `K`-isomorphism -/

section Invariance

variable {E E' : IntermediateField K (SeparableClosure K)}

omit [ValuativeRel K] [UniformSpace K] [IsUniformAddGroup K] [IsNonarchimedeanLocalField K] in
theorem finrank_eq_of_algEquiv (ψ : E ≃ₐ[K] E') : finrank K E = finrank K E' :=
  ψ.toLinearEquiv.finrank_eq

omit [ValuativeRel K] [UniformSpace K] [IsUniformAddGroup K] [IsNonarchimedeanLocalField K] in
/-- `w` is a `K`-isomorphism invariant. -/
theorem w_eq_of_algEquiv (ψ : E ≃ₐ[K] E') : w E = w E' :=
  (natCard_algEquiv_of_algEquiv ψ).symm

omit [IsUniformAddGroup K] in
/-- The `(e, f)` partition is closed under `K`-isomorphism. -/
theorem mem_partition_of_algEquiv {e f : ℕ} (hE : E ∈ partition K e f) (ψ : E ≃ₐ[K] E') :
    E' ∈ partition K e f :=
  ⟨(finrank_eq_of_algEquiv ψ).symm.trans hE.1,
    (PadicFields.Invariants.inertiaDeg_eq ψ).symm.trans hE.2⟩

omit [IsUniformAddGroup K] in
/-- The isomorphism class of a member of the partition lies in the partition. -/
theorem isoClass_subset_partition {e f : ℕ} (hE : E ∈ partition K e f) :
    isoClass E ⊆ partition K e f :=
  fun _ ⟨ψ⟩ => mem_partition_of_algEquiv hE ψ

end Invariance

/-! ### Sets of representatives -/

section Representatives

variable (K)

/-- `R` is a set of representatives of the `K`-isomorphism classes of the `(e, f)` partition:
it consists of members of the partition, and every member of the partition is `K`-isomorphic to
exactly one element of `R` (cf. `MassFormula.IsRepresentativeSet`). -/
def IsPartitionRepresentativeSet (e f : ℕ) (R : Set (IntermediateField K (SeparableClosure K))) :
    Prop :=
  R ⊆ partition K e f ∧ ∀ E ∈ partition K e f, ∃! M, M ∈ R ∧ Nonempty (E ≃ₐ[K] M)

/-- `R` is a set of representatives of the `K`-isomorphism classes of the extensions of degree
`n`. -/
def IsDegreeRepresentativeSet (n : ℕ) (R : Set (IntermediateField K (SeparableClosure K))) :
    Prop :=
  (∀ M ∈ R, finrank K M = n) ∧
    ∀ E : IntermediateField K (SeparableClosure K), finrank K E = n →
      ∃! M, M ∈ R ∧ Nonempty (E ≃ₐ[K] M)

omit [IsUniformAddGroup K] in
/-- Sets of representatives of the `(e, f)` partition exist: one representative per class, chosen
through the quotient by `K`-isomorphism. -/
theorem exists_isPartitionRepresentativeSet (e f : ℕ) :
    ∃ R, IsPartitionRepresentativeSet K e f R := by
  classical
  let r : Setoid (IntermediateField K (SeparableClosure K)) :=
    ⟨fun E E' => Nonempty (E ≃ₐ[K] E'),
      ⟨fun _ => ⟨AlgEquiv.refl⟩, fun ⟨ψ⟩ => ⟨ψ.symm⟩, fun ⟨ψ⟩ ⟨ψ'⟩ => ⟨ψ.trans ψ'⟩⟩⟩
  refine ⟨Set.range (fun c : Quotient r => c.out) ∩ partition K e f,
    Set.inter_subset_right, fun E hE => ?_⟩
  have hout : ∀ E' : IntermediateField K (SeparableClosure K),
      Nonempty (E' ≃ₐ[K] (⟦E'⟧ : Quotient r).out) :=
    fun E' => (Quotient.exact (Quotient.out_eq (⟦E'⟧ : Quotient r))).map AlgEquiv.symm
  refine ⟨(⟦E⟧ : Quotient r).out,
    ⟨⟨⟨_, rfl⟩, mem_partition_of_algEquiv hE (Classical.choice (hout E))⟩, hout E⟩, ?_⟩
  rintro M ⟨⟨⟨c, rfl⟩, -⟩, hiso⟩
  have hc : c = ⟦E⟧ := by
    rw [← Quotient.out_eq c]
    exact Quotient.sound (hiso.map AlgEquiv.symm)
  rw [hc]

end Representatives

/-! ### The partition mass over `K`-isomorphism classes -/

/-- **The `(e, f)` partition mass.** For any set `R` of representatives of the `K`-isomorphism
classes of the `(e, f)` partition, `∑' M : R, 1 / (w M q^{d M}) = 1 / (f q^{f (e − 1)})`. -/
theorem tsum_one_div_w_mul_q_pow_d (e f : ℕ) (he : 0 < e) [NeZero f]
    (R : Set (IntermediateField K (SeparableClosure K)))
    (hR : IsPartitionRepresentativeSet K e f R) :
    ∑' M : R, 1 / ((w M.1 : ℝ≥0∞) * (q K : ℝ≥0∞) ^ d M.1) =
      1 / ((f : ℝ≥0∞) * (q K : ℝ≥0∞) ^ (f * (e - 1))) := by
  classical
  -- the representative map: each member of the partition goes to the member of `R` it is
  -- isomorphic to
  set rep : ↥(partition K e f) → ↥R := fun E =>
    ⟨(hR.2 E.1 E.2).choose, ((hR.2 E.1 E.2).choose_spec.1).1⟩ with hrep
  have hrep_iso : ∀ E : ↥(partition K e f), Nonempty (E.1 ≃ₐ[K] (rep E).1) := fun E =>
    ((hR.2 E.1 E.2).choose_spec.1).2
  have hrep_eq : ∀ (E : ↥(partition K e f)) (M : ↥R), Nonempty (E.1 ≃ₐ[K] M.1) → rep E = M :=
    fun E M hiso => Subtype.ext ((hR.2 E.1 E.2).choose_spec.2 M.1 ⟨M.2, hiso⟩).symm
  -- the fiber of the representative map over `M` is the isomorphism class of `M`
  have hmem_class : ∀ (M : ↥R) (E : ↥(partition K e f)), rep E = M → E.1 ∈ isoClass M.1 := by
    intro M E hEM
    have h := hrep_iso E
    rw [hEM] at h
    exact h.map AlgEquiv.symm
  have hequiv : ∀ M : ↥R, ↑(rep ⁻¹' {M}) ≃ ↥(isoClass M.1) := fun M =>
    { toFun := fun E => ⟨E.1.1, hmem_class M E.1 E.2⟩
      invFun := fun M' => ⟨⟨M'.1, isoClass_subset_partition (hR.1 M.2) M'.2⟩,
        hrep_eq ⟨M'.1, isoClass_subset_partition (hR.1 M.2) M'.2⟩ M (M'.2.map AlgEquiv.symm)⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have hcard : ∀ M : ↥R, Nat.card ↑(rep ⁻¹' {M}) = (isoClass M.1).ncard := fun M => by
    rw [Nat.card_congr (hequiv M), Nat.card_coe_set_eq]
  have hfd : ∀ M : ↥R, FiniteDimensional K M.1 := fun M =>
    finiteDimensional_of_mem_partition he (hR.1 M.2)
  -- the embedding count makes each class, hence each fiber, finite
  have hfin : ∀ M : ↥R, Finite ↑(rep ⁻¹' {M}) := fun M =>
    haveI := hfd M
    haveI := (isoClass_finite M.1).to_subtype
    Finite.of_equiv _ (hequiv M).symm
  -- the inner sum over a fiber: `d` is constant on the class, which is finite
  have hinner : ∀ M : ↥R,
      ∑' E : ↑(rep ⁻¹' {M}), (1 : ℝ≥0∞) / (q K : ℝ≥0∞) ^ d E.1.1 =
        ((isoClass M.1).ncard : ℝ≥0∞) * (1 / (q K : ℝ≥0∞) ^ d M.1) := by
    intro M
    have := hfin M
    have : Fintype ↑(rep ⁻¹' {M}) := Fintype.ofFinite _
    have hd : ∀ E : ↑(rep ⁻¹' {M}), d E.1.1 = d M.1 := fun E =>
      d_eq_of_algEquiv (Classical.choice ((hmem_class M E.1 E.2).map AlgEquiv.symm))
    calc ∑' E : ↑(rep ⁻¹' {M}), (1 : ℝ≥0∞) / (q K : ℝ≥0∞) ^ d E.1.1
        = ∑' _E : ↑(rep ⁻¹' {M}), (1 : ℝ≥0∞) / (q K : ℝ≥0∞) ^ d M.1 :=
          tsum_congr fun E => by rw [hd E]
      _ = ∑ _E : ↑(rep ⁻¹' {M}), (1 : ℝ≥0∞) / (q K : ℝ≥0∞) ^ d M.1 := tsum_fintype _
      _ = Fintype.card ↑(rep ⁻¹' {M}) • ((1 : ℝ≥0∞) / (q K : ℝ≥0∞) ^ d M.1) := by
          rw [Finset.sum_const, Finset.card_univ]
      _ = (Nat.card ↑(rep ⁻¹' {M}) : ℝ≥0∞) * (1 / (q K : ℝ≥0∞) ^ d M.1) := by
          rw [nsmul_eq_mul, Nat.card_eq_fintype_card]
      _ = ((isoClass M.1).ncard : ℝ≥0∞) * (1 / (q K : ℝ≥0∞) ^ d M.1) := by rw [hcard M]
  -- the embedded sum of G4, regrouped along the fibers of the representative map
  have hgroup : ∑' M : ↥R, ((isoClass M.1).ncard : ℝ≥0∞) * (1 / (q K : ℝ≥0∞) ^ d M.1) =
      e / (q K : ℝ≥0∞) ^ (f * (e - 1)) :=
    calc ∑' M : ↥R, ((isoClass M.1).ncard : ℝ≥0∞) * (1 / (q K : ℝ≥0∞) ^ d M.1)
        = ∑' M : ↥R, ∑' E : ↑(rep ⁻¹' {M}), (1 : ℝ≥0∞) / (q K : ℝ≥0∞) ^ d E.1.1 :=
          tsum_congr fun M => (hinner M).symm
      _ = ∑' E : ↥(partition K e f), 1 / (q K : ℝ≥0∞) ^ d E.1 :=
          ENNReal.tsum_fiberwise (fun E : ↥(partition K e f) => 1 / (q K : ℝ≥0∞) ^ d E.1) rep
      _ = e / (q K : ℝ≥0∞) ^ (f * (e - 1)) := tsum_partition' f he
  -- cancel `e f`: each summand of the regrouped identity is `e f` times the corresponding mass
  have hef0 : ((e * f : ℕ) : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.mul_pos he (NeZero.pos f)).ne'
  have heftop : ((e * f : ℕ) : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
  have hf0 : (f : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne f)
  have hftop : (f : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
  refine (ENNReal.mul_right_inj hef0 heftop).mp ?_
  rw [← ENNReal.tsum_mul_left]
  refine Eq.trans (tsum_congr fun M => ?_) (hgroup.trans ?_)
  · have := hfd M
    have hcls : (isoClass M.1).ncard * w M.1 = e * f :=
      (ncard_isoClass_mul_w M.1).trans (hR.1 M.2).1
    have hw0 : (w M.1 : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr (natCard_algEquiv_pos M.1).ne'
    have hwtop : (w M.1 : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
    rw [one_div, one_div, ENNReal.mul_inv (Or.inl hw0) (Or.inl hwtop), ← hcls, Nat.cast_mul]
    calc ((isoClass M.1).ncard : ℝ≥0∞) * (w M.1 : ℝ≥0∞) *
          ((w M.1 : ℝ≥0∞)⁻¹ * ((q K : ℝ≥0∞) ^ d M.1)⁻¹)
        = ((isoClass M.1).ncard : ℝ≥0∞) * ((w M.1 : ℝ≥0∞) * (w M.1 : ℝ≥0∞)⁻¹) *
            ((q K : ℝ≥0∞) ^ d M.1)⁻¹ := by ring
      _ = ((isoClass M.1).ncard : ℝ≥0∞) * ((q K : ℝ≥0∞) ^ d M.1)⁻¹ := by
          rw [ENNReal.mul_inv_cancel hw0 hwtop, mul_one]
  · rw [one_div, ENNReal.mul_inv (Or.inl hf0) (Or.inl hftop), Nat.cast_mul, div_eq_mul_inv]
    calc (e : ℝ≥0∞) * ((q K : ℝ≥0∞) ^ (f * (e - 1)))⁻¹
        = (e : ℝ≥0∞) * ((f : ℝ≥0∞) * (f : ℝ≥0∞)⁻¹) * ((q K : ℝ≥0∞) ^ (f * (e - 1)))⁻¹ := by
          rw [ENNReal.mul_inv_cancel hf0 hftop, mul_one]
      _ = (e : ℝ≥0∞) * (f : ℝ≥0∞) * ((f : ℝ≥0∞)⁻¹ * ((q K : ℝ≥0∞) ^ (f * (e - 1)))⁻¹) := by
          ring

/-! ### The degree-`n` sum -/

omit [IsUniformAddGroup K] in
/-- The representatives of residue degree `f` among representatives of the degree-`n` classes
form a set of representatives of the `(n / f, f)` partition. -/
theorem isPartitionRepresentativeSet_sep (n : ℕ)
    (R : Set (IntermediateField K (SeparableClosure K))) (hR : IsDegreeRepresentativeSet K n R)
    {f : ℕ} (hf : f ∣ n) :
    IsPartitionRepresentativeSet K (n / f) f
      {M ∈ R | (maximalIdealAbove M).inertiaDeg 𝒪[K] = f} := by
  constructor
  · rintro M ⟨hMR, hMf⟩
    exact ⟨by rw [hR.1 M hMR, Nat.div_mul_cancel hf], hMf⟩
  · intro E hE
    have hEn : finrank K E = n := by rw [hE.1, Nat.div_mul_cancel hf]
    obtain ⟨M, ⟨hMR, hiso⟩, huniq⟩ := hR.2 E hEn
    refine ⟨M, ⟨⟨hMR, ?_⟩, hiso⟩, fun M' ⟨⟨hM'R, _⟩, hiso'⟩ => huniq M' ⟨hM'R, hiso'⟩⟩
    obtain ⟨ψ⟩ := hiso
    exact (PadicFields.Invariants.inertiaDeg_eq ψ).symm.trans hE.2

/-- **The degree-`n` mass.** For any set `R` of representatives of the `K`-isomorphism classes of
the extensions of degree `n > 0`,
`∑' M : R, 1 / (w M q^{d M}) = ∑ f ∈ n.divisors, 1 / (f q^{n − f})`. -/
theorem tsum_one_div_w_mul_q_pow_d_degree (n : ℕ) (hn : 0 < n)
    (R : Set (IntermediateField K (SeparableClosure K))) (hR : IsDegreeRepresentativeSet K n R) :
    ∑' M : R, 1 / ((w M.1 : ℝ≥0∞) * (q K : ℝ≥0∞) ^ d M.1) =
      ∑ f ∈ n.divisors, 1 / ((f : ℝ≥0∞) * (q K : ℝ≥0∞) ^ (n - f)) := by
  classical
  -- the residue degree of a representative; it divides `n` by the degree formula
  set g : ↥R → ℕ := fun M => (maximalIdealAbove M.1).inertiaDeg 𝒪[K] with hg
  have hdvd : ∀ M : ↥R, g M ∣ n := fun M =>
    haveI : FiniteDimensional K M.1 :=
      Module.finite_of_finrank_pos (by rw [hR.1 M.1 M.2]; exact hn)
    ⟨ramificationIdx M.1, by rw [← hR.1 M.1 M.2, ← ramificationIdx_mul_inertiaDeg M.1, mul_comm]⟩
  -- the fiber of `g` over `f` is the set of representatives of residue degree `f`
  let hfiber : ∀ f : ℕ,
      ↑(g ⁻¹' {f}) ≃ ↥{M ∈ R | (maximalIdealAbove M).inertiaDeg 𝒪[K] = f} := fun f =>
    { toFun := fun M => ⟨M.1.1, M.1.2, M.2⟩
      invFun := fun M => ⟨⟨M.1, M.2.1⟩, M.2.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  refine (ENNReal.tsum_fiberwise _ g).symm.trans
    ((tsum_eq_sum (s := n.divisors) fun f hf => ?_).trans (Finset.sum_congr rfl fun f hf => ?_))
  · -- no representative has a residue degree that does not divide `n`
    have : IsEmpty ↑(g ⁻¹' {f}) :=
      ⟨fun M => hf (Nat.mem_divisors.2 ⟨Set.mem_singleton_iff.1 M.2 ▸ hdvd M.1, hn.ne'⟩)⟩
    exact tsum_empty
  · -- the fiber over a divisor `f` carries the `(n / f, f)` partition mass
    have hf0 : 0 < f := Nat.pos_of_mem_divisors hf
    have hfn : f ∣ n := Nat.dvd_of_mem_divisors hf
    have : NeZero f := ⟨hf0.ne'⟩
    have he : 0 < n / f := Nat.div_pos (Nat.le_of_dvd hn hfn) hf0
    have h := tsum_one_div_w_mul_q_pow_d (n / f) f he _
      (isPartitionRepresentativeSet_sep n R hR hfn)
    rw [Nat.mul_sub_one, Nat.mul_div_cancel' hfn] at h
    exact (Equiv.tsum_eq (hfiber f).symm _).symm.trans h

end GeneralMassFormula

end
