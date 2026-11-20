import Enumeration.Sound
import Mathlib.RingTheory.Ideal.Norm.AbsNorm

/-!
# The setting of the checker, from cardinalities

Let `A → B` be discrete valuation rings, `p` a uniformizer of `A` (through a `Base.Model`), and
`x ∈ B` a root of a listed polynomial of degree `e`. If `A / p` has `p ^ f` elements and `B / p`
has `p ^ n` elements with `n ≤ e f`, then `n = e f`, `B` is ramified of index `e` over `A`, `x`
is a uniformizer of `B`, and `A / p → B / 𝔪_B` is bijective, so that the residue field of `B` has
`p ^ f` elements (`setting_of_card`).

The proof counts: `p = u π ^ e_B` in `B`, so `p ^ n = |B / p| = |B / π| ^ e_B ≥ p ^ (f e_B)`,
while the Eisenstein equation gives `e_B = e · v_B(x) ≥ e`.
-/

open Polynomial IsDiscreteValuationRing

namespace Enumeration

variable {σ : Type} {Bs : Base σ} {p c e f n : ℕ} {A B : Type*} [CommRing A] [IsDomain A]
  [IsDiscreteValuationRing A] [CommRing B] [IsDomain B] [IsDiscreteValuationRing B]
  [Algebra A B] {ι : σ → A}

/-- The valuation of `B` on `A`, if `p = u π ^ k` in `B` for a uniformizer `p` of `A`. -/
theorem addVal_algebraMap_of_irreducible (hpA : Irreducible (p : A)) {k : ℕ}
    (hk : addVal B (p : B) = k) (hk0 : k ≠ 0) (a : A) :
    addVal B (algebraMap A B a) = k * addVal A a := by
  rcases eq_or_ne a 0 with rfl | ha
  · rw [map_zero, addVal_zero, addVal_zero, ENat.mul_top (by exact_mod_cast hk0)]
  · obtain ⟨m, u, rfl⟩ := eq_unit_mul_pow_irreducible ha hpA
    rw [map_mul, map_pow, map_natCast, addVal_mul, addVal_pow, hk, addVal_def' u hpA m,
      addVal_eq_zero_iff.2 (u.isUnit.map _), zero_add, nsmul_eq_mul, mul_comm]

/-- **The setting, from cardinalities.** -/
theorem setting_of_card (hm : Bs.Model p c A ι) (he : 0 < e) (hf : 0 < f)
    (hcardA : Nat.card (A ⧸ Ideal.span {(p : A)}) = p ^ f)
    (hcardB : Nat.card (B ⧸ Ideal.span {(p : B)}) = p ^ n) (hn : n ≤ e * f)
    (hpB : ¬ IsUnit (p : B)) (hpB0 : (p : B) ≠ 0) {phi : List σ}
    (hok : polyOK Bs c e phi = true) {x : B} (hx : aeval x (monicPoly ι phi) = 0) :
    Setting Bs p c e A B ι ∧ n = e * f ∧
      Nat.card (B ⧸ IsLocalRing.maximalIdeal B) = p ^ f := by
  have hprime := hm.prime
  have hlen := polyOK_length hok
  obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible B
  -- `p = u π ^ k` with `k ≥ 1`
  obtain ⟨k, u, hku⟩ := eq_unit_mul_pow_irreducible hpB0 hπ
  have hk : addVal B (p : B) = k := by rw [hku]; exact addVal_def' u hπ k
  have hk0 : k ≠ 0 := by
    rintro rfl
    exact hpB (by rw [hku, pow_zero, mul_one]; exact u.isUnit)
  have hram := addVal_algebraMap_of_irreducible (B := B) hm.irreducible hk hk0
  -- the coefficients of the polynomial
  have hcoef : ∀ i < e, (k : ℕ∞) ≤ addVal B (algebraMap A B ((monicPoly ι phi).coeff i)) := by
    intro i hi
    rw [hram]
    have hmem : phi.getD i Bs.ops.zero ∈ phi := by
      rw [getD_of_lt _ _ (hlen ▸ hi)]
      exact List.getElem_mem _
    have h1 : (1 : ℕ∞) ≤ addVal A ((monicPoly ι phi).coeff i) := by
      rw [coeff_monicPoly ι hm.map_zero hm.map_one, List.getD_append _ _ _ _ (hlen ▸ hi)]
      exact le_trans (by exact_mod_cast polyOK_vp hok hmem) (hm.vp_le ((polyOK_ok hok).2 _ hmem))
    calc (k : ℕ∞) = k * 1 := (mul_one _).symm
      _ ≤ k * addVal A ((monicPoly ι phi).coeff i) := by gcongr
  have hcoef0 : addVal B (algebraMap A B ((monicPoly ι phi).coeff 0)) = k := by
    have h0 : phi.getD 0 Bs.ops.zero = phi.headD Bs.ops.zero := by cases phi <;> rfl
    have hmem : phi.getD 0 Bs.ops.zero ∈ phi := by
      rw [getD_of_lt _ _ (hlen ▸ he)]
      exact List.getElem_mem _
    rw [hram, coeff_monicPoly ι hm.map_zero hm.map_one, List.getD_append _ _ _ _ (hlen ▸ he),
      hm.vp_eq ((polyOK_ok hok).2 _ hmem) (by rw [h0, polyOK_head hok]; exact polyOK_prec hok),
      h0, polyOK_head hok]
    simp
  -- the Eisenstein equation
  have hsum : x ^ e = -∑ i ∈ Finset.range e, (monicPoly ι phi).coeff i • x ^ i := by
    have h1 : aeval x (monicPoly ι phi) =
        x ^ e + ∑ i ∈ Finset.range e, (monicPoly ι phi).coeff i • x ^ i := by
      have hd : (monicPoly ι phi).natDegree = e := (natDegree_monicPoly ι phi).trans hlen
      rw [aeval_eq_sum_range, hd, Finset.sum_range_succ, ← hd,
        (monicPoly_monic ι phi).coeff_natDegree, one_smul, add_comm]
    rw [hx] at h1
    exact eq_neg_of_add_eq_zero_left h1.symm
  have hterm : ∀ i, addVal B ((monicPoly ι phi).coeff i • x ^ i) =
      addVal B (algebraMap A B ((monicPoly ι phi).coeff i)) + i * addVal B x := fun i => by
    rw [Algebra.smul_def, addVal_mul, addVal_pow, nsmul_eq_mul]
  -- `x` is not a unit
  have hx1 : (1 : ℕ∞) ≤ addVal B x := by
    by_contra hlt
    have hx0 : addVal B x = 0 := by
      by_contra hne
      exact hlt (Order.one_le_iff_ne_zero.2 hne)
    have h1 : (k : ℕ∞) ≤ addVal B (x ^ e) := by
      rw [hsum, (addVal B).map_neg]
      refine (addVal B).map_le_sum fun i hi => ?_
      rw [hterm, hx0, mul_zero, add_zero]
      exact hcoef i (Finset.mem_range.1 hi)
    rw [addVal_pow, hx0, smul_zero] at h1
    exact hk0 (by exact_mod_cast (nonpos_iff_eq_zero.1 h1))
  -- `e v(x) = k`
  have hek : (e : ℕ∞) * addVal B x = k := by
    have hrest : (k : ℕ∞) < addVal B
        (∑ i ∈ Finset.Ico 1 e, (monicPoly ι phi).coeff i • x ^ i) := by
      refine lt_of_lt_of_le ?_ ((addVal B).map_le_sum (g := (k : ℕ∞) + 1) fun i hi => ?_)
      · exact_mod_cast Nat.lt_succ_self k
      · rw [hterm]
        obtain ⟨hi1, hi2⟩ := Finset.mem_Ico.1 hi
        refine add_le_add (hcoef i hi2) ?_
        calc (1 : ℕ∞) = 1 * 1 := (mul_one _).symm
          _ ≤ i * addVal B x := mul_le_mul' (by exact_mod_cast hi1) hx1
    have hsplit : ∑ i ∈ Finset.range e, (monicPoly ι phi).coeff i • x ^ i =
        (monicPoly ι phi).coeff 0 • x ^ 0 +
          ∑ i ∈ Finset.Ico 1 e, (monicPoly ι phi).coeff i • x ^ i := by
      rw [Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot he]
    have h1 : addVal B (x ^ e) = k := by
      rw [hsum, (addVal B).map_neg, hsplit, (addVal B).map_add_eq_of_lt_left, hterm, hcoef0]
      · simp
      · rw [hterm, hcoef0]
        simpa using hrest
    rw [addVal_pow, nsmul_eq_mul] at h1
    exact h1
  -- the valuation of `x` as a natural number
  have hxtop : addVal B x ≠ ⊤ := fun htop => by
    rw [htop, ENat.mul_top (by exact_mod_cast he.ne')] at hek
    exact ENat.top_ne_coe k hek
  obtain ⟨t, ht⟩ := ENat.ne_top_iff_exists.1 hxtop
  have ht1 : 1 ≤ t := by
    rw [← ht] at hx1
    exact_mod_cast hx1
  have hket : e * t = k := by
    rw [← ht] at hek
    exact_mod_cast hek
  -- the residue fields
  have hmaxB : IsLocalRing.maximalIdeal B = Ideal.span {π} := hπ.maximalIdeal_eq
  have hspan : Ideal.span {(p : B)} = IsLocalRing.maximalIdeal B ^ k := by
    rw [hmaxB, Ideal.span_singleton_pow, hku]
    exact Ideal.span_singleton_eq_span_singleton.2
      ⟨u⁻¹, by rw [mul_comm (u : B), mul_assoc, Units.mul_inv, mul_one]⟩
  have hfinB : Finite (B ⧸ Ideal.span {(p : B)}) :=
    Nat.finite_of_card_ne_zero (by rw [hcardB]; exact (pow_pos hprime.pos _).ne')
  have hle : Ideal.span {(p : B)} ≤ IsLocalRing.maximalIdeal B := by
    rw [Ideal.span_singleton_le_iff_mem]
    exact (IsLocalRing.mem_maximalIdeal _).2 hpB
  have hfinQ : Finite (B ⧸ IsLocalRing.maximalIdeal B) :=
    Finite.of_surjective (Ideal.Quotient.factor hle) (Ideal.Quotient.factor_surjective hle)
  have hmaxne : IsLocalRing.maximalIdeal B ≠ ⊥ := IsDiscreteValuationRing.not_a_field B
  have hcardpow : Nat.card (B ⧸ Ideal.span {(p : B)}) =
      Nat.card (B ⧸ IsLocalRing.maximalIdeal B) ^ k := by
    have := cardQuot_pow_of_prime (P := IsLocalRing.maximalIdeal B) hmaxne (i := k)
    rwa [Submodule.cardQuot_apply, Submodule.cardQuot_apply, ← hspan] at this
  -- `A / p → B / 𝔪_B` is injective
  have hleA : Ideal.span {(p : A)} ≤ (IsLocalRing.maximalIdeal B).comap (algebraMap A B) := by
    rw [Ideal.span_singleton_le_iff_mem, Ideal.mem_comap, map_natCast]
    exact (IsLocalRing.mem_maximalIdeal _).2 hpB
  have hmaxA : (Ideal.span {(p : A)}).IsMaximal := by
    rw [← hm.irreducible.maximalIdeal_eq]
    infer_instance
  let _ : Field (A ⧸ Ideal.span {(p : A)}) := Ideal.Quotient.field _
  set g := Ideal.quotientMap (IsLocalRing.maximalIdeal B) (algebraMap A B) hleA with hg
  have hginj : Function.Injective g := g.injective
  have hcardle : p ^ f ≤ Nat.card (B ⧸ IsLocalRing.maximalIdeal B) := by
    rw [← hcardA]
    exact Nat.card_le_card_of_injective g hginj
  -- counting
  have h1 : p ^ (f * k) ≤ p ^ n := by
    rw [← hcardB, hcardpow, pow_mul]
    exact Nat.pow_le_pow_left hcardle k
  have h2 : f * k ≤ n := (Nat.pow_le_pow_iff_right hprime.one_lt).1 h1
  have h3 : f * (e * t) ≤ e * f := by rw [hket]; exact h2.trans hn
  have ht' : t = 1 := by
    have : e * f * t ≤ e * f * 1 := by
      calc e * f * t = f * (e * t) := by ring
        _ ≤ e * f := h3
        _ = e * f * 1 := (mul_one _).symm
    exact le_antisymm (Nat.le_of_mul_le_mul_left this (Nat.mul_pos he hf)) ht1
  have hke : k = e := by rw [← hket, ht', mul_one]
  have hnef : n = e * f := le_antisymm hn (by rw [← hke, mul_comm]; exact h2)
  have hcardQ : Nat.card (B ⧸ IsLocalRing.maximalIdeal B) = p ^ f := by
    have h4 : Nat.card (B ⧸ IsLocalRing.maximalIdeal B) ^ e = (p ^ f) ^ e := by
      rw [← hke, ← hcardpow, hcardB, hnef, hke, ← pow_mul, mul_comm]
    exact Nat.pow_left_injective he.ne' h4
  have hgbij : Function.Bijective g :=
    (Nat.bijective_iff_injective_and_card g).2 ⟨hginj, by rw [hcardA, hcardQ]⟩
  refine ⟨⟨hm, fun a => by rw [hram a, hke], he, fun b => ?_⟩, hnef, hcardQ⟩
  -- the residue classes of `B`
  obtain ⟨a', ha'⟩ := hgbij.2 (Ideal.Quotient.mk _ b)
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective a'
  obtain ⟨γ, hγ, hres⟩ := hm.residue a
  refine ⟨γ, hγ, ?_⟩
  have h5 : b - algebraMap A B a ∈ IsLocalRing.maximalIdeal B := by
    rw [hg, Ideal.quotientMap_mk] at ha'
    exact Ideal.Quotient.eq.1 ha'.symm
  have h6 : (1 : ℕ∞) ≤ addVal B (b - algebraMap A B a) := by
    by_contra hlt
    have h0 : addVal B (b - algebraMap A B a) = 0 := by
      by_contra hne
      exact hlt (Order.one_le_iff_ne_zero.2 hne)
    exact (IsLocalRing.mem_maximalIdeal _).1 h5 (addVal_eq_zero_iff.1 h0)
  have h7 : (1 : ℕ∞) ≤ addVal B (algebraMap A B (a - ι γ)) := by
    rw [hram, hke]
    calc (1 : ℕ∞) = 1 * 1 := (mul_one _).symm
      _ ≤ e * addVal A (a - ι γ) := mul_le_mul' (by exact_mod_cast he) hres
  have hsum' : b - algebraMap A B (ι γ) = (b - algebraMap A B a) + algebraMap A B (a - ι γ) := by
    rw [map_sub]
    ring
  rw [hsum']
  exact (le_min h6 h7).trans ((addVal B).map_add _ _)

end Enumeration
