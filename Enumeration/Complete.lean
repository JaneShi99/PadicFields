import Enumeration.Discriminant
import GeneralMassFormula.Completeness

/-!
# Completeness of a totally ramified class

* `weightSum_eq_of_massOK`: the checker's `massOK` is the identity
  `∑ₜ 1 / (wₜ p ^ Dₜ) = 1 / p ^ (e - 1)` in `ℝ≥0∞`.
* `existsUnique_of_le_sum_partition`: completeness from the partition mass with `≤` in place of
  `=` — upper bounds for the automorphism counts and the discriminant exponents suffice, because
  the weights of pairwise non-isomorphic members never exceed the mass.
* `complete`: if a list of Eisenstein polynomials of degree `e` over `ℚ_[p]` passes `classOK` and
  `checkTargets`, with a trie accepted by `trieOK`, every totally ramified extension of `ℚ_[p]`
  of degree `e` (every member of `partition ℚ_[p] e 1`) is isomorphic to the field of exactly one
  listed polynomial.
-/

noncomputable section

open Polynomial ValuativeRel IntermediateField MassFormula GeneralMassFormula
open scoped ENNReal

namespace Enumeration

/-! ### The arithmetic of the mass check -/

section Mass

variable {p : ℕ}

/-- `∑ₜ 1 / (wₜ p ^ Dₜ)` for lists of automorphism counts and discriminant exponents. -/
def weightSum (p : ℕ) : List ℕ → List ℕ → ℝ≥0∞
  | w :: ws, d :: ds => 1 / ((w : ℝ≥0∞) * (p : ℝ≥0∞) ^ d) + weightSum p ws ds
  | _, _ => 0

theorem weightSum_eq_massNum (hp : p ≠ 0) {W D : ℕ} (hW : W ≠ 0) : ∀ ws Ds : List ℕ,
    (∀ w ∈ ws, w ≠ 0 ∧ w ∣ W) → (∀ d ∈ Ds, d ≤ D) →
    weightSum p ws Ds = (massNum p W D ws Ds : ℝ≥0∞) / ((W : ℝ≥0∞) * (p : ℝ≥0∞) ^ D)
  | [], _, _, _ => by simp [weightSum, massNum]
  | _ :: _, [], _, _ => by simp [weightSum, massNum]
  | w :: ws, d :: ds, hws, hds => by
    have hw := hws w (List.mem_cons_self ..)
    have hd := hds d (List.mem_cons_self ..)
    rw [weightSum, massNum, weightSum_eq_massNum hp hW ws ds
      (fun w' hw' => hws w' (List.mem_cons_of_mem _ hw'))
      (fun d' hd' => hds d' (List.mem_cons_of_mem _ hd')), Nat.cast_add, ENNReal.add_div]
    congr 1
    have hp' : (p : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.2 hp
    have hw' : (w : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.2 hw.1
    have hW' : (W : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.2 hW
    have htop : ∀ a b : ℕ, (a : ℝ≥0∞) * (p : ℝ≥0∞) ^ b ≠ ⊤ := fun a b =>
      ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) (ENNReal.pow_ne_top (ENNReal.natCast_ne_top _))
    rw [ENNReal.div_eq_div_iff (mul_ne_zero hW' (pow_ne_zero _ hp')) (htop _ _)
      (mul_ne_zero hw' (pow_ne_zero _ hp')) (htop _ _)]
    have hnat : W * p ^ D * 1 = w * p ^ d * (W / w * p ^ (D - d)) := by
      have h1 : w * (W / w) = W := Nat.mul_div_cancel' hw.2
      have h2 : p ^ d * p ^ (D - d) = p ^ D := by rw [← pow_add, Nat.add_sub_cancel' hd]
      calc W * p ^ D * 1 = w * (W / w) * (p ^ d * p ^ (D - d)) := by rw [h1, h2, mul_one]
        _ = w * p ^ d * (W / w * p ^ (D - d)) := by ring
    exact_mod_cast hnat

/-- The checker's `massOK` is the identity `∑ₜ 1 / (wₜ q ^ Dₜ) = 1 / (f q ^ (e - 1))`. -/
theorem weightSum_eq_of_massOK (hp : p ≠ 0) {f e : ℕ} (hf : f ≠ 0) {ws Ds : List ℕ}
    (h : massOK p f e ws Ds = true) :
    weightSum p ws Ds = 1 / ((f : ℝ≥0∞) * (p : ℝ≥0∞) ^ (e - 1)) := by
  simp only [massOK, Bool.and_eq_true, bne_iff_ne, ne_eq, List.all_eq_true, beq_iff_eq,
    decide_eq_true_eq] at h
  obtain ⟨⟨⟨hW, hws⟩, hds⟩, hid⟩ := h
  have hp' : (p : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.2 hp
  have hf' : (f : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.2 hf
  have hW' : ((ws.foldl Nat.lcm 1 : ℕ) : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.2 hW
  rw [weightSum_eq_massNum hp hW ws Ds
    (fun w hw => ⟨(hws w hw).1, Nat.dvd_of_mod_eq_zero (hws w hw).2⟩) hds,
    ENNReal.div_eq_div_iff (mul_ne_zero hf' (pow_ne_zero _ hp'))
      (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _)
        (ENNReal.pow_ne_top (ENNReal.natCast_ne_top _)))
      (mul_ne_zero hW' (pow_ne_zero _ hp'))
      (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _)
        (ENNReal.pow_ne_top (ENNReal.natCast_ne_top _)))]
  rw [mul_one]
  exact_mod_cast hid

/-- `weightSum` as a sum over the indices. -/
theorem weightSum_eq_sum (p : ℕ) : ∀ ws Ds : List ℕ, ws.length = Ds.length →
    weightSum p ws Ds = ∑ t ∈ Finset.range ws.length,
      1 / ((ws.getD t 0 : ℝ≥0∞) * (p : ℝ≥0∞) ^ Ds.getD t 0)
  | [], _, _ => by simp [weightSum]
  | _ :: _, [], h => by simp at h
  | w :: ws, d :: ds, h => by
    rw [weightSum, weightSum_eq_sum p ws ds (by simpa using h), List.length_cons,
      Finset.sum_range_succ', add_comm]
    rfl

end Mass

/-! ### Completeness from a lower bound for the weights -/

section Criterion

variable {K : Type*} [Field K] [ValuativeRel K] [UniformSpace K] [IsUniformAddGroup K]
  [IsNonarchimedeanLocalField K]

/-- **Completeness in the `(e, f)` partition from a lower bound.** Pairwise non-isomorphic members
of the partition whose weights sum to at least the mass `1 / (f q^{f (e − 1)})` represent all the
classes of the partition. -/
theorem existsUnique_of_le_sum_partition (e f : ℕ) (he : 0 < e) [NeZero f]
    (C : Finset (IntermediateField K (SeparableClosure K))) (hCm : ∀ E ∈ C, E ∈ partition K e f)
    (hC : ∀ E ∈ C, ∀ E' ∈ C, Nonempty (E ≃ₐ[K] E') → E = E')
    (hsum : 1 / ((f : ℝ≥0∞) * (q K : ℝ≥0∞) ^ (f * (e - 1))) ≤
      ∑ E ∈ C, 1 / ((w E : ℝ≥0∞) * (q K : ℝ≥0∞) ^ d E)) :
    ∀ E ∈ partition K e f, ∃! F, F ∈ C ∧ Nonempty (E ≃ₐ[K] F) := by
  classical
  obtain ⟨R, hR⟩ := exists_isPartitionRepresentativeSet K e f
  have hmass := tsum_one_div_w_mul_q_pow_d e f he R hR
  refine existsUnique_of_sum_eq_partition e f he C hCm hC (le_antisymm ?_ hsum)
  -- the candidates inject into the representatives, preserving the weights
  let rep : {E // E ∈ C} → ↥R := fun E =>
    ⟨(hR.2 E.1 (hCm E.1 E.2)).choose, ((hR.2 E.1 (hCm E.1 E.2)).choose_spec.1).1⟩
  have hrep_iso : ∀ E : {E // E ∈ C}, Nonempty (E.1 ≃ₐ[K] (rep E).1) := fun E =>
    ((hR.2 E.1 (hCm E.1 E.2)).choose_spec.1).2
  have hrep_inj : ∀ E ∈ C.attach, ∀ E' ∈ C.attach, rep E = rep E' → E = E' := by
    intro E _ E' _ h
    obtain ⟨ψ⟩ := hrep_iso E
    obtain ⟨ψ'⟩ := hrep_iso E'
    rw [h] at ψ
    exact Subtype.ext (hC E.1 E.2 E'.1 E'.2 ⟨ψ.trans ψ'.symm⟩)
  have himage : ∑ E ∈ C, 1 / ((w E : ℝ≥0∞) * (q K : ℝ≥0∞) ^ d E) =
      ∑ M ∈ C.attach.image rep, 1 / ((w M.1 : ℝ≥0∞) * (q K : ℝ≥0∞) ^ d M.1) := by
    rw [Finset.sum_image hrep_inj, ← Finset.sum_attach C]
    exact Finset.sum_congr rfl fun E _ => weight_eq_of_algEquiv (Classical.choice (hrep_iso E))
  rw [himage, ← hmass]
  exact ENNReal.sum_le_tsum _

end Criterion

/-! ### The fields of a checked list -/

section Complete

variable {p : ℕ} [Fact p.Prime] {c e fuel : ℕ} {listed : List (List ℕ)} {ws : List ℕ}
  {trie : Trie ℕ}

/-- A chosen root in the separable closure of the listed polynomial `t` (junk when the polynomial
is not accepted by `polyOK`). -/
def root (p c e : ℕ) [Fact p.Prime] (listed : List (List ℕ)) (t : ℕ) : SeparableClosure ℚ_[p] :=
  if h : polyOK (natBase p c) c e (listed.getD t []) = true then (exists_root h).choose else 0

theorem aeval_root {t : ℕ} (h : polyOK (natBase p c) c e (listed.getD t []) = true) :
    aeval (root p c e listed t) (monicPoly (natι p) (listed.getD t [])) = 0 := by
  unfold root
  split
  · rename_i h'
    exact (exists_root h').choose_spec
  · contradiction

/-- **Completeness of a totally ramified class.** If the list `listed` of Eisenstein polynomials
of degree `e` over `ℚ_[p]`, with claimed automorphism counts `ws`, passes the checker, then every
totally ramified extension of `ℚ_[p]` of degree `e` inside the separable closure is isomorphic to
the field `ℚ_[p]⟮root t⟯` of exactly one listed polynomial `t`. -/
theorem complete (hclass : classOK (natBase p c) p 1 c e listed ws = true)
    (htrie : trieOK (natBase p c) c e listed trie = true)
    (hcheck : checkTargets (natBase p c) c e fuel [id] trie listed 0 ws = true)
    (E : IntermediateField ℚ_[p] (SeparableClosure ℚ_[p])) (hE : E ∈ partition ℚ_[p] e 1) :
    ∃! t, t < listed.length ∧ Nonempty (E ≃ₐ[ℚ_[p]] ℚ_[p]⟮root p c e listed t⟯) := by
  classical
  have hp := (Fact.out : p.Prime)
  have hlisted : ∀ j < listed.length, polyOK (natBase p c) c e (listed.getD j []) = true :=
    fun j hj => polyOK_of_classOK hclass hj
  have hlen := length_of_classOK hclass
  have hroot : ∀ t < listed.length,
      aeval (root p c e listed t) (monicPoly (natι p) (listed.getD t [])) = 0 :=
    fun t ht => aeval_root (hlisted t ht)
  have hsound := fun t (ht : t < listed.length) => class_sound hclass htrie hcheck ht (hroot t ht)
  have hepos : 0 < e := by
    simp only [classOK, Bool.and_eq_true, decide_eq_true_eq] at hclass
    exact lt_of_lt_of_le two_pos hclass.1.1.1
  -- isomorphic fields of listed polynomials come from the same polynomial
  have hinj : ∀ t < listed.length, ∀ s < listed.length,
      Nonempty (↥ℚ_[p]⟮root p c e listed t⟯ ≃ₐ[ℚ_[p]] ↥ℚ_[p]⟮root p c e listed s⟯) → t = s := by
    intro t ht s hs ⟨σ⟩
    by_contra hts
    exact ((hsound s hs).2.2.2 t ht hts _ (hroot t ht)).false σ
  set F : ℕ → IntermediateField ℚ_[p] (SeparableClosure ℚ_[p]) :=
    fun t => ℚ_[p]⟮root p c e listed t⟯ with hF
  set C := (Finset.range listed.length).image F with hCdef
  have hCm : ∀ M ∈ C, M ∈ partition ℚ_[p] e 1 := by
    intro M hM
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.1 hM
    rw [Finset.mem_range] at ht
    have hfr := (hsound t ht).1
    have : FiniteDimensional ℚ_[p] ↥(F t) :=
      Module.finite_of_finrank_pos (by rw [hfr]; exact hepos)
    exact ⟨by rw [mul_one]; exact hfr,
      (isTotallyRamified_iff_inertiaDeg_eq_one (F t)).1 (hsound t ht).2.1⟩
  have hC : ∀ M ∈ C, ∀ M' ∈ C, Nonempty (M ≃ₐ[ℚ_[p]] M') → M = M' := by
    intro M hM M' hM' hiso
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.1 hM
    obtain ⟨s, hs, rfl⟩ := Finset.mem_image.1 hM'
    rw [Finset.mem_range] at ht hs
    rw [hinj t ht s hs hiso]
  have hFinj : ∀ t ∈ Finset.range listed.length, ∀ s ∈ Finset.range listed.length,
      F t = F s → t = s := by
    intro t ht s hs hts
    rw [Finset.mem_range] at ht hs
    exact hinj t ht s hs ⟨IntermediateField.equivOfEq hts⟩
  -- the weights of the listed fields are at least the checker's weights
  have hmassOK : massOK p 1 e ws (listed.map (discExp (natBase p c) c e)) = true := by
    simp only [classOK, Bool.and_eq_true] at hclass
    exact hclass.2
  have hsum : 1 / (((1 : ℕ) : ℝ≥0∞) * (q ℚ_[p] : ℝ≥0∞) ^ (1 * (e - 1))) ≤
      ∑ M ∈ C, 1 / ((w M : ℝ≥0∞) * (q ℚ_[p] : ℝ≥0∞) ^ d M) := by
    rw [Finset.sum_image hFinj, PadicFields.Qp.q_eq, one_mul,
      ← weightSum_eq_of_massOK hp.ne_zero one_ne_zero hmassOK,
      weightSum_eq_sum p ws _ (by rw [hlen, List.length_map]), hlen]
    refine Finset.sum_le_sum fun t ht => ?_
    rw [Finset.mem_range] at ht
    have hw := (hsound t ht).2.2.1
    have hd := d_le_discExp (hlisted t ht) (hroot t ht)
    have hDt : (listed.map (discExp (natBase p c) c e)).getD t 0 =
        discExp (natBase p c) c e (listed.getD t []) := by
      rw [getD_of_lt _ _ (by simpa using ht), List.getElem_map, ← getD_of_lt _ [] ht]
    rw [hDt]
    refine ENNReal.div_le_div_left (mul_le_mul' (Nat.cast_le.2 hw) ?_) _
    exact pow_le_pow_right₀ (by exact_mod_cast hp.one_lt.le) hd
  have key := existsUnique_of_le_sum_partition e 1 hepos C hCm hC hsum E hE
  obtain ⟨M, ⟨hM, hiso⟩, -⟩ := key
  obtain ⟨t, ht, rfl⟩ := Finset.mem_image.1 hM
  rw [Finset.mem_range] at ht
  refine ⟨t, ⟨ht, hiso⟩, fun s ⟨hs, ⟨τ⟩⟩ => ?_⟩
  obtain ⟨σ⟩ := hiso
  exact hinj s hs t ht ⟨τ.symm.trans σ⟩

/-- **Completeness of a totally ramified class**, for `MassFormula.sigma`: every totally ramified
extension of `ℚ_[p]` of degree `e` is isomorphic to the field of exactly one listed polynomial. -/
theorem complete_sigma (hclass : classOK (natBase p c) p 1 c e listed ws = true)
    (htrie : trieOK (natBase p c) c e listed trie = true)
    (hcheck : checkTargets (natBase p c) c e fuel [id] trie listed 0 ws = true)
    (E : IntermediateField ℚ_[p] (SeparableClosure ℚ_[p])) (hE : E ∈ sigma ℚ_[p] e) :
    ∃! t, t < listed.length ∧ Nonempty (E ≃ₐ[ℚ_[p]] ℚ_[p]⟮root p c e listed t⟯) := by
  have hepos : 0 < e := by
    simp only [classOK, Bool.and_eq_true, decide_eq_true_eq] at hclass
    exact lt_of_lt_of_le two_pos hclass.1.1.1
  have : FiniteDimensional ℚ_[p] ↥E :=
    Module.finite_of_finrank_pos (by rw [hE.1]; exact hepos)
  exact complete hclass htrie hcheck E
    ⟨by rw [mul_one]; exact hE.1, (isTotallyRamified_iff_inertiaDeg_eq_one E).1 hE.2⟩

end Complete

end Enumeration

end
