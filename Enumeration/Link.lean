import Enumeration.CompositeDegree
import Enumeration.LinkChecker

/-!
# A checker for the defining polynomial over `ℚ_p`: proofs

The LMFDB gives a field twice: by an unramified polynomial `ν` and an Eisenstein polynomial `φ`
over `ℤ_p[t] / (ν)`, and by one polynomial `g` over `ℤ` (column `coeffs`). This file proves that
the two describe the same fields (`Enumeration.IsDefiningPoly`).

* For `e = 1`, `g = ν` (`isDefiningPoly_unram`); for `f = 1`, `g = φ` (`isDefiningPoly_tot`).
* For `e, f > 1` the test `linkOK` of `Enumeration/LinkChecker.lean` is given an approximate
  root `θ₀` of `g` in the ring of integers `B` of `E = ℚ_p(ζ, x)`, `ν(ζ) = 0`, `φ(x) = 0`.
  - `valExt_le`, `valExt_eq`: the valuations computed on codes are valuations in `B`.
  - `exists_root_of_linkOK`: Newton's method (`MassFormula.exists_isRoot`; `B` is complete for
    its maximal ideal, `isAdicComplete_maximalIdeal`) gives a root `θ` of `g` in `B` with
    `ν(θ)` a uniformizer and `ν'(θ)` a unit.
  - `exists_root_adjoin_eq`: `ℚ_p(θ) = E`. Newton's method among the integers of `K = ℚ_p(θ)`
    gives a root of `ν` in `K`, so `ζ ∈ K`; and the uniformizer `ν(θ) ∈ K` has degree at least
    `e` over `ℚ_p(ζ)` (`le_finrank_relField_of_addVal_eq_one`).
  - `isDefiningPoly_rel`: so `g` is the minimal polynomial of `θ`, it is irreducible, any root of
    `g` is conjugate to `θ`, and an automorphism of the separable closure carries a field of the
    entry to a field of the entry (`IsGenerated.map`).
* `forall₂_isDefiningPoly_class`, `isLinkedPair_of_classes`: whole classes and whole pairs.
-/

noncomputable section

open Polynomial ValuativeRel IntermediateField MassFormula GeneralMassFormula
  IsDiscreteValuationRing

namespace Enumeration

variable {σ : Type}

/-! ### Polynomials with natural coefficients -/

section NatPoly

variable {S : Type*} [CommRing S]

theorem evalNatPoly_spec {R : Ops σ} {ok : σ → Prop} {ψ : σ → S} (hR : R.Sem ok ψ) {a : σ}
    (ha : ok a) : ∀ g : List ℕ, ok (evalNatPoly R g a) ∧
      ψ (evalNatPoly R g a) = (lowPoly (fun n : ℕ => (n : S)) g).eval (ψ a)
  | [] => ⟨hR.ok_zero, by simp [evalNatPoly, lowPoly, hR.map_zero]⟩
  | n :: g => by
    obtain ⟨h1, h2⟩ := evalNatPoly_spec hR ha g
    have h3 := hR.ok_nsmul n hR.ok_one
    have h4 := hR.ok_mul ha h1
    refine ⟨hR.ok_add h3 h4, ?_⟩
    change ψ (R.add (R.nsmul n R.one) (R.mul a (evalNatPoly R g a))) = _
    rw [hR.map_add h3 h4, hR.map_nsmul n hR.ok_one, hR.map_one, hR.map_mul ha h1, h2]
    simp [lowPoly]

theorem lowPoly_derivAux (k : ℕ) : ∀ l : List ℕ,
    lowPoly (fun n : ℕ => (n : S)) (derivAux k l) =
      C (k : S) * lowPoly (fun n : ℕ => (n : S)) l +
        X * derivative (lowPoly (fun n : ℕ => (n : S)) l)
  | [] => by simp [derivAux, lowPoly]
  | n :: l => by
    rw [derivAux, lowPoly, lowPoly, lowPoly_derivAux (k + 1) l]
    simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_one, map_mul, map_add, map_one,
      derivative_C, derivative_mul, derivative_X]
    ring

/-- `derivNat` lists the coefficients of the derivative. -/
theorem derivative_lowPoly_nat (g : List ℕ) :
    derivative (lowPoly (fun n : ℕ => (n : S)) g) =
      lowPoly (fun n : ℕ => (n : S)) (derivNat g) := by
  cases g with
  | nil => simp [derivNat, derivAux, lowPoly]
  | cons n l =>
    rw [derivNat, List.tail_cons, lowPoly_derivAux, lowPoly]
    simp

theorem lowPoly_append_singleton (ι : σ → S) (a : σ) :
    ∀ l : List σ, lowPoly ι (l ++ [a]) = lowPoly ι l + C (ι a) * X ^ l.length
  | [] => by simp [lowPoly]
  | b :: l => by
    rw [List.cons_append, lowPoly, lowPoly_append_singleton ι a l, lowPoly, List.length_cons]
    ring

/-- A list of coefficients ending with the leading coefficient `1`. -/
theorem lowPoly_append_one (l : List ℕ) :
    lowPoly (fun n : ℕ => (n : S)) (l ++ [1]) = monicPoly (fun n : ℕ => (n : S)) l := by
  rw [lowPoly_append_singleton, monicPoly]
  simp [add_comm]

end NatPoly

/-! ### The valuation of an element given by codes -/

section ValExt

theorem valExtAux_le_acc (Bs : Base σ) (e : ℕ) :
    ∀ (l : List σ) (i acc : ℕ), valExtAux Bs e i l acc ≤ acc
  | [], _, _ => le_rfl
  | _ :: l, i, _ => (valExtAux_le_acc Bs e l (i + 1) _).trans (min_le_left _ _)

theorem valExtAux_le_term (Bs : Base σ) (e : ℕ) :
    ∀ (l : List σ) (i acc j : ℕ) (hj : j < l.length),
      valExtAux Bs e i l acc ≤ e * Bs.vp l[j] + (i + j)
  | _ :: l, i, _, 0, _ => (valExtAux_le_acc Bs e l (i + 1) _).trans (min_le_right _ _)
  | a :: l, i, acc, j + 1, hj => by
    have h := valExtAux_le_term Bs e l (i + 1) (min acc (e * Bs.vp a + i)) j (by simpa using hj)
    rw [valExtAux, List.getElem_cons_succ]
    omega

theorem valExtAux_eq (Bs : Base σ) (e : ℕ) :
    ∀ (l : List σ) (i acc : ℕ), valExtAux Bs e i l acc = acc ∨
      ∃ (j : ℕ) (hj : j < l.length), valExtAux Bs e i l acc = e * Bs.vp l[j] + (i + j)
  | [], _, _ => Or.inl rfl
  | a :: l, i, acc => by
    rcases valExtAux_eq Bs e l (i + 1) (min acc (e * Bs.vp a + i)) with h | ⟨j, hj, h⟩
    · rcases min_choice acc (e * Bs.vp a + i) with h' | h'
      · exact Or.inl (by rw [valExtAux, h, h'])
      · exact Or.inr ⟨0, by simp, by rw [valExtAux, h, h']; simp⟩
    · refine Or.inr ⟨j + 1, by simpa using hj, ?_⟩
      rw [valExtAux, h, List.getElem_cons_succ]
      omega

theorem valExt_le_cap (Bs : Base σ) (c e : ℕ) (a : List σ) : valExt Bs c e a ≤ e * c :=
  valExtAux_le_acc Bs e _ 0 _

variable {Bs : Base σ} {p c e : ℕ} {A B : Type*} [CommRing A] [IsDomain A]
  [IsDiscreteValuationRing A] [CommRing B] [IsDomain B] [IsDiscreteValuationRing B]
  [Algebra A B] {ι : σ → A}

omit [IsDomain A] [IsDiscreteValuationRing A] [IsDomain B] [IsDiscreteValuationRing B] in
/-- The element `∑ ι(wᵢ) βⁱ` as the value of a polynomial over `A`. -/
theorem aeval_lowPoly_reverse (β : B) (w : List σ) :
    aeval β (lowPoly ι w.reverse) = evalR (fun a => algebraMap A B (ι a)) β w := by
  rw [aeval_lowPoly, ← evalR_reverse, List.reverse_reverse]

variable (hs : Setting Bs p c e A B ι) {β : B} (hβ : addVal B β = 1) {w : List σ}
  (hw : okL (fun a => Bs.ok a = true) e w)

include hs hβ hw

theorem valExt_le_addVal_evalR :
    (valExt Bs c e w : ℕ∞) ≤ addVal B (evalR (fun a => algebraMap A B (ι a)) β w) := by
  rw [← aeval_lowPoly_reverse]
  refine le_addVal_aeval hs.ram _ fun i => ?_
  rw [hβ, mul_one, coeff_lowPoly]
  have he0 : (e : ℕ∞) ≠ 0 := by exact_mod_cast hs.pos.ne'
  by_cases hi : i < w.reverse.length
  · rw [getD_of_lt _ _ (by simpa using hi), List.getElem_map]
    have h1 := valExtAux_le_term Bs e w.reverse 0 (e * c) i hi
    have h2 : (Bs.vp w.reverse[i] : ℕ∞) ≤ addVal A (ι w.reverse[i]) :=
      hs.model.vp_le (hw.2 _ (List.mem_reverse.1 (List.getElem_mem _)))
    calc (valExt Bs c e w : ℕ∞) ≤ ((e * Bs.vp w.reverse[i] + (0 + i) : ℕ) : ℕ∞) := by
          exact_mod_cast h1
      _ = (e : ℕ∞) * Bs.vp w.reverse[i] + i := by push_cast; ring
      _ ≤ (e : ℕ∞) * addVal A (ι w.reverse[i]) + i := by gcongr
  · rw [getD_of_le _ _ (by simpa using hi), addVal_zero, ENat.mul_top he0, top_add]
    exact le_top

/-- `valExt` bounds the valuation of everything congruent to the element modulo `p ^ c`. -/
theorem valExt_le {y : B}
    (hy : (p : B) ^ c ∣ evalR (fun a => algebraMap A B (ι a)) β w - y) :
    (valExt Bs c e w : ℕ∞) ≤ addVal B y := by
  have h1 := valExt_le_addVal_evalR hs hβ hw
  have h2 : (valExt Bs c e w : ℕ∞) ≤ addVal B (evalR (fun a => algebraMap A B (ι a)) β w - y) :=
    le_trans (by exact_mod_cast valExt_le_cap Bs c e w) ((hs.le_addVal_iff_dvd c _).2 hy)
  have hyy : y = evalR (fun a => algebraMap A B (ι a)) β w -
      (evalR (fun a => algebraMap A B (ι a)) β w - y) := by ring
  rw [hyy]
  exact (le_min h1 h2).trans ((addVal B).map_sub _ _)

/-- Below the cap, `valExt` is the valuation of everything congruent to the element modulo
`p ^ c`. -/
theorem valExt_eq {y : B}
    (hy : (p : B) ^ c ∣ evalR (fun a => algebraMap A B (ι a)) β w - y)
    (hlt : valExt Bs c e w < e * c) : addVal B y = valExt Bs c e w := by
  have h1 := valExt_le_addVal_evalR hs hβ hw
  have hr : addVal B (evalR (fun a => algebraMap A B (ι a)) β w) = valExt Bs c e w := by
    refine le_antisymm ?_ h1
    rcases valExtAux_eq Bs e w.reverse 0 (e * c) with h | ⟨j, hj, h⟩
    · exact absurd h hlt.ne
    have hje : j < e := by simpa [hw.1] using hj
    have hvp : Bs.vp w.reverse[j] < c := by
      by_contra hge
      have : e * c ≤ e * Bs.vp w.reverse[j] := Nat.mul_le_mul_left e (not_lt.1 hge)
      rw [valExt] at hlt
      omega
    have hP : (lowPoly ι w.reverse).natDegree < e := by
      rcases eq_or_ne (lowPoly ι w.reverse) 0 with h0 | h0
      · rw [h0, natDegree_zero]
        exact hs.pos
      · have := degree_lowPoly_lt ι w.reverse
        rw [List.length_reverse, hw.1] at this
        exact (natDegree_lt_iff_degree_lt h0).2 this
    rw [← aeval_lowPoly_reverse, addVal_aeval_eq hs.ram hs.pos.ne' hβ hP]
    refine (Finset.inf_le (Finset.mem_range.2 hje)).trans ?_
    rw [coeff_lowPoly, getD_of_lt _ _ (by simpa using hj), List.getElem_map,
      hs.model.vp_eq (hw.2 _ (List.mem_reverse.1 (List.getElem_mem _))) hvp]
    rw [valExt, h]
    push_cast
    simp
  have hyy : y = evalR (fun a => algebraMap A B (ι a)) β w +
      -(evalR (fun a => algebraMap A B (ι a)) β w - y) := by ring
  rw [hyy, (addVal B).map_add_eq_of_lt_left, hr]
  rw [(addVal B).map_neg, hr]
  exact lt_of_lt_of_le (by exact_mod_cast hlt) ((hs.le_addVal_iff_dvd c _).2 hy)

end ValExt

/-! ### Newton's method from the test -/

section Newton

variable {Bs : Base σ} {p c e : ℕ} {A B : Type*} [CommRing A] [IsDomain A]
  [IsDiscreteValuationRing A] [CommRing B] [IsDomain B] [IsDiscreteValuationRing B]
  [Algebra A B] {ι : σ → A}

/-- **A root of the defining polynomial, from the test.** In the setting of the checker, if `B`
is complete and the test `linkOK` passes, then `g` has a root `θ` in `B` such that `ν(θ)` is a
uniformizer of `B` and `ν'(θ)` is a unit. -/
theorem exists_root_of_linkOK (hs : Setting Bs p c e A B ι)
    (hcomp : IsAdicComplete (IsLocalRing.maximalIdeal B) B) {nuR g : List ℕ}
    {phi th : List σ} (hok : polyOK Bs c e phi = true) {x : B}
    (hx : aeval x (monicPoly ι phi) = 0) (hlink : linkOK Bs c e nuR g phi th = true) :
    ∃ θ : B, (lowPoly (fun n : ℕ => (n : B)) g).eval θ = 0 ∧
      addVal B ((monicPoly (fun n : ℕ => (n : B)) nuR.reverse).eval θ) = 1 ∧
      IsUnit ((derivative (monicPoly (fun n : ℕ => (n : B)) nuR.reverse)).eval θ) := by
  simp only [linkOK, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, decide_eq_true_eq] at hlink
  obtain ⟨⟨⟨⟨⟨⟨⟨hlen, hall⟩, -⟩, -⟩, h2k⟩, hk2⟩, hnu1⟩, hnu0⟩ := hlink
  have hβ : addVal B x = 1 := addVal_root_eq_one hs hok hx
  have hthok : okL (fun a => Bs.ok a = true) e th := ⟨hlen, hall⟩
  -- the ring of codes `(A / p ^ c)[X] / (φ)`, interpreted in `B / p ^ c B`
  have hchi : okL (fun a => Bs.ok a = true) e phi.reverse := okL_reverse (polyOK_ok hok)
  have hroot : (Ideal.Quotient.mk (Ideal.span {(p : B) ^ c}) x) ^ e +
      evalR (fun a => Ideal.Quotient.mk (Ideal.span {(p : B) ^ c}) (algebraMap A B (ι a)))
        (Ideal.Quotient.mk (Ideal.span {(p : B) ^ c}) x) phi.reverse = 0 := by
    have h := congrArg (Ideal.Quotient.mk (Ideal.span {(p : B) ^ c})) hx
    rw [aeval_monicPoly, polyOK_length hok, map_add, map_pow, map_evalL, map_zero] at h
    rw [evalR_reverse]
    exact h
  have hext := Ops.Sem.ext hs.semB hchi hroot hs.pos (by simp [polyOK_length hok])
  -- the value at `θ₀` of a polynomial with natural coefficients, modulo `p ^ c`
  have key : ∀ g : List ℕ,
      okL (fun a => Bs.ok a = true) e (evalNatPoly (Bs.ops.ext phi.reverse) g th) ∧
      (p : B) ^ c ∣ evalR (fun a => algebraMap A B (ι a)) x
          (evalNatPoly (Bs.ops.ext phi.reverse) g th) -
        (lowPoly (fun n : ℕ => (n : B)) g).eval
          (evalR (fun a => algebraMap A B (ι a)) x th) := by
    intro g
    obtain ⟨h1, h2⟩ := evalNatPoly_spec hext hthok g
    refine ⟨h1, ?_⟩
    rw [← map_evalR (fun a => algebraMap A B (ι a)) (Ideal.Quotient.mk _) x,
      ← map_evalR (fun a => algebraMap A B (ι a)) (Ideal.Quotient.mk _) x] at h2
    rw [← Ideal.mem_span_singleton, ← Ideal.Quotient.eq, h2, ← eval₂_at_apply, ← eval_map,
      map_lowPoly]
    simp only [map_natCast]
  set θ₀ : B := evalR (fun a => algebraMap A B (ι a)) x th with hθ₀
  obtain ⟨hgok, hgdvd⟩ := key g
  obtain ⟨hdok, hddvd⟩ := key (derivNat g)
  obtain ⟨hnok, hndvd⟩ := key (nuR.reverse ++ [1])
  obtain ⟨hmok, hmdvd⟩ := key (derivNat (nuR.reverse ++ [1]))
  rw [← derivative_lowPoly_nat] at hddvd hmdvd
  have hcap := valExt_le_cap Bs c e (evalNatPoly (Bs.ops.ext phi.reverse) g th)
  -- Newton's method
  have hk := valExt_eq hs hβ hdok hddvd (by omega)
  have hm := valExt_le hs hβ hgok hgdvd
  obtain ⟨θ, hθroot, hθdist⟩ := MassFormula.exists_isRoot hcomp
    (lowPoly (fun n : ℕ => (n : B)) g) θ₀ (by
      rw [hk]
      refine lt_of_lt_of_le ?_ hm
      rw [← Nat.cast_add, Nat.cast_lt]
      omega)
  have hclose : (2 : ℕ∞) ≤ addVal B (θ - θ₀) := by
    rw [hk] at hθdist
    have h := hm.trans hθdist
    cases hv : addVal B (θ - θ₀) with
    | top => exact le_top
    | coe n =>
      rw [hv, ← Nat.cast_add, Nat.cast_le] at h
      exact_mod_cast (by omega : 2 ≤ n)
  -- the values of `ν` and `ν'` at `θ` and at `θ₀` have the same valuation
  have htr : ∀ (P : B[X]) (n : ℕ), n < 2 → addVal B (P.eval θ₀) = n → addVal B (P.eval θ) = n := by
    intro P n hn hP
    have h2 : (2 : ℕ∞) ≤ addVal B (P.eval θ - P.eval θ₀) :=
      hclose.trans (addVal_le_iff_dvd.2 (sub_dvd_eval_sub θ θ₀ P))
    have hsum : P.eval θ = P.eval θ₀ + (P.eval θ - P.eval θ₀) := by ring
    rw [hsum, (addVal B).map_add_eq_of_lt_left, hP]
    rw [hP]
    exact lt_of_lt_of_le (by exact_mod_cast hn) h2
  have h1 := htr _ 1 (by norm_num) (by
    rw [valExt_eq hs hβ hnok hndvd (by omega), hnu1])
  have h0 := htr _ 0 (by norm_num) (by
    rw [valExt_eq hs hβ hmok hmdvd (by omega), hnu0])
  rw [lowPoly_append_one] at h1 h0
  exact ⟨θ, hθroot, by simpa using h1, addVal_eq_zero_iff.1 (by simpa using h0)⟩

end Newton

/-! ### Completeness of the ring of integers for its maximal ideal -/

section Complete

/-- Precompleteness passes from an ideal `I` to an ideal `J` with `J ^ n ≤ I ≤ J`. -/
theorem isPrecomplete_of_pow_le {R : Type*} [CommRing R] {I J : Ideal R}
    (hI : IsPrecomplete I R) {n : ℕ} (hn : 0 < n) (hJI : J ^ n ≤ I) (hIJ : I ≤ J) :
    IsPrecomplete J R := by
  refine ⟨fun f hf => ?_⟩
  obtain ⟨L, hL⟩ := hI.prec' (fun k => f (n * k)) (by
    intro a b hab
    refine SModEq.mono (Submodule.smul_mono_left ?_) (hf (Nat.mul_le_mul_left n hab))
    rw [pow_mul]
    exact Ideal.pow_right_mono hJI a)
  refine ⟨L, fun k => ?_⟩
  exact (hf (Nat.le_mul_of_pos_left k hn)).trans
    (SModEq.mono (Submodule.smul_mono_left (Ideal.pow_right_mono hIJ k)) (hL k))

variable {p : ℕ} [Fact p.Prime] (E : IntermediateField ℚ_[p] (SeparableClosure ℚ_[p]))
  [FiniteDimensional ℚ_[p] E]

set_option synthInstance.maxHeartbeats 400000 in
-- Instance search in the `integralClosure` subtype is expensive.
/-- The ring of integers of a finite extension of `ℚ_[p]` is complete for its maximal ideal. -/
theorem isAdicComplete_maximalIdeal [IsDiscreteValuationRing (B E)] :
    IsAdicComplete (IsLocalRing.maximalIdeal (B E)) (B E) := by
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible (B E)
  obtain ⟨n, hn⟩ := IsDiscreteValuationRing.ideal_eq_span_pow_irreducible (I_ne_bot E) hϖ
  have hn0 : 0 < n := by
    rcases Nat.eq_zero_or_pos n with rfl | h
    · rw [pow_zero, Ideal.span_singleton_one] at hn
      exact absurd hn (I_ne_top E)
    · exact h
  have hpow : IsLocalRing.maximalIdeal (B E) ^ n = I E := by
    rw [hϖ.maximalIdeal_eq, Ideal.span_singleton_pow, hn]
  have hle : I E ≤ IsLocalRing.maximalIdeal (B E) := by
    rw [← maximalIdealAbove_eq]
    exact I_le_maximalIdealAbove E
  exact
    { toIsHausdorff := IsHausdorff.of_isDomain _ (IsLocalRing.maximalIdeal.isMaximal _).ne_top
      toIsPrecomplete := isPrecomplete_of_pow_le (isAdicComplete_I E).toIsPrecomplete hn0
        hpow.le hle }

end Complete

/-! ### The root generates the field -/

section Degree

variable {e : ℕ} {A B : Type*} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  [CommRing B] [IsDomain B] [IsDiscreteValuationRing B] [Algebra A B]

/-- A uniformizer of `B` has degree at least `e` over `A`. -/
theorem le_natDegree_of_aeval_eq_zero (hram : IsRamified A B e) (he : e ≠ 0) {β : B}
    (hβ : addVal B β = 1) {P : A[X]} (hP : P.Monic) (h0 : aeval β P = 0) : e ≤ P.natDegree := by
  by_contra hlt
  rw [not_le] at hlt
  have h := addVal_aeval_eq hram he hβ hlt
  rw [h0, addVal_zero] at h
  have h1 := Finset.inf_le (f := fun i => (e : ℕ∞) * addVal A (P.coeff i) + i)
    (Finset.mem_range.2 hlt)
  rw [← h, hP.coeff_natDegree, addVal_one, mul_zero, zero_add, top_le_iff] at h1
  exact ENat.natCast_ne_top _ h1

end Degree

section Field

variable {p : ℕ} [Fact p.Prime] {c e : ℕ} {nuR g : List ℕ} {ζ x : SeparableClosure ℚ_[p]}
  {phi th : List (List ℕ)}

set_option synthInstance.maxHeartbeats 400000 in
-- Instance search in the `integralClosure` subtype is expensive.
/-- An integer of a subfield that is a unit among the integers of a larger field is a unit. -/
theorem isUnit_of_isUnit_mapIntegers {K E : IntermediateField ℚ_[p] (SeparableClosure ℚ_[p])}
    (h : K ≤ E) {a : ↥(MassFormula.integers K)}
    (ha : IsUnit (mapIntegers (IntermediateField.inclusion h) a)) : IsUnit a := by
  obtain ⟨w, hw⟩ := isUnit_iff_exists_inv.1 ha
  have hval : intVal K a * intVal E w = 1 := by
    have h1 := congrArg (intVal E) hw
    rw [map_mul, map_one] at h1
    exact h1
  have ha0 : (a : ↥K) ≠ 0 := by
    intro h0
    have h1 : intVal K a = 0 := by rw [intVal_apply, h0]; rfl
    rw [h1, zero_mul] at hval
    exact zero_ne_one hval
  have hinv : (((a : ↥K)⁻¹ : ↥K) : SeparableClosure ℚ_[p]) = intVal E w := by
    rw [IntermediateField.coe_inv]
    exact inv_eq_of_mul_eq_one_right hval
  have hint : IsIntegral 𝒪[ℚ_[p]] ((a : ↥K)⁻¹ : ↥K) := by
    refine (isIntegral_algebraMap_iff (B := SeparableClosure ℚ_[p])
      (x := ((a : ↥K)⁻¹ : ↥K))).1 ?_
    change IsIntegral 𝒪[ℚ_[p]] (((a : ↥K)⁻¹ : ↥K) : SeparableClosure ℚ_[p])
    rw [hinv]
    exact (isIntegral_algebraMap_iff (B := SeparableClosure ℚ_[p]) (x := (w : ↥E))).2 w.2
  exact isUnit_iff_exists_inv.2 ⟨⟨_, hint⟩, Subtype.ext (mul_inv_cancel₀ ha0)⟩

set_option synthInstance.maxHeartbeats 400000 in
-- Same reason.
/-- An integer of a field whose value lies in a subfield is an integer of the subfield. -/
theorem exists_mapIntegers_eq {K E : IntermediateField ℚ_[p] (SeparableClosure ℚ_[p])}
    (h : K ≤ E) (b : ↥(MassFormula.integers E)) (hb : intVal E b ∈ K) :
    ∃ a : ↥(MassFormula.integers K), mapIntegers (IntermediateField.inclusion h) a = b := by
  have hint : IsIntegral 𝒪[ℚ_[p]] (⟨intVal E b, hb⟩ : ↥K) := by
    refine (isIntegral_algebraMap_iff (B := SeparableClosure ℚ_[p])
      (x := (⟨intVal E b, hb⟩ : ↥K))).1 ?_
    exact (isIntegral_algebraMap_iff (B := SeparableClosure ℚ_[p]) (x := (b : ↥E))).2 b.2
  exact ⟨⟨⟨intVal E b, hb⟩, hint⟩, intVal_injective rfl⟩

/-- The image under a ring homomorphism of the value of `ν`. -/
theorem map_eval_nuA {R T : Type*} [CommRing R] [CommRing T] (g : R →+* T) (nuR : List ℕ)
    (a : R) : g ((nuA R nuR).eval a) = (nuA T nuR).eval (g a) := by
  rw [← eval₂_at_apply, ← eval_map, nuA, map_monicPoly]
  simp only [map_natCast]

/-- The image under a ring homomorphism of the value of `ν'`. -/
theorem map_eval_derivative_nuA {R T : Type*} [CommRing R] [CommRing T] (g : R →+* T)
    (nuR : List ℕ) (a : R) :
    g ((derivative (nuA R nuR)).eval a) = (derivative (nuA T nuR)).eval (g a) := by
  rw [← eval₂_at_apply, ← eval_map, ← derivative_map, nuA, map_monicPoly]
  simp only [map_natCast]

/-- The value in the separable closure of a root of `ν` among the integers of a subfield. -/
theorem aeval_nuPoly_intVal {E : IntermediateField ℚ_[p] (SeparableClosure ℚ_[p])}
    {z : ↥(MassFormula.integers E)} (hz : (nuA ↥(MassFormula.integers E) nuR).eval z = 0) :
    aeval (intVal E z) (nuPoly p nuR) = 0 := by
  have h := congrArg (intVal E) hz
  rw [map_zero, map_eval_nuA] at h
  rw [aeval_nuPoly]
  exact h

set_option synthInstance.maxHeartbeats 400000 in
-- Same reason.
/-- **A root of `ν` in a subfield.** Let `K ≤ E` be finite extensions of `ℚ_[p]` and `a` an
integer of `K`. If, among the integers of `E`, `ν(a)` is not a unit and `ν'(a)` is a unit, then
`ν` has a root in `K`: Newton's method among the integers of `K`. -/
theorem exists_root_nuA_of_le {K E : IntermediateField ℚ_[p] (SeparableClosure ℚ_[p])}
    [FiniteDimensional ℚ_[p] K] [IsDiscreteValuationRing ↥(MassFormula.integers K)] (h : K ≤ E)
    (a : ↥(MassFormula.integers K))
    (hnon : ¬ IsUnit ((nuA ↥(MassFormula.integers E) nuR).eval
      (mapIntegers (IntermediateField.inclusion h) a)))
    (hunit : IsUnit ((derivative (nuA ↥(MassFormula.integers E) nuR)).eval
      (mapIntegers (IntermediateField.inclusion h) a))) :
    ∃ z : ↥(MassFormula.integers K), (nuA ↥(MassFormula.integers K) nuR).eval z = 0 := by
  have hnonK : ¬ IsUnit ((nuA ↥(MassFormula.integers K) nuR).eval a) := fun hu =>
    hnon (by
      have h1 := hu.map (mapIntegers (IntermediateField.inclusion h))
      rwa [map_eval_nuA] at h1)
  have hunitK : IsUnit ((derivative (nuA ↥(MassFormula.integers K) nuR)).eval a) :=
    isUnit_of_isUnit_mapIntegers h (by rw [map_eval_derivative_nuA]; exact hunit)
  obtain ⟨z, hz, -⟩ := MassFormula.exists_isRoot (isAdicComplete_maximalIdeal K)
    (nuA ↥(MassFormula.integers K) nuR) a (by
      rw [addVal_eq_zero_iff.2 hunitK, zero_add]
      exact pos_iff_ne_zero.2 fun h0 => hnonK (addVal_eq_zero_iff.1 h0))
  exact ⟨z, hz⟩

theorem relField_eq_adjoin_pair (ζ y : SeparableClosure ℚ_[p]) :
    relField ζ y = IntermediateField.adjoin ℚ_[p] {ζ, y} :=
  (IntermediateField.adjoin_adjoin_left ℚ_[p] {ζ} {y}).trans (by rw [Set.singleton_union])

set_option synthInstance.maxHeartbeats 400000 in
-- Same reason.
/-- The value in the separable closure of a polynomial expression in an integer of
`ℚ_[p]⟮ζ, x⟯`. -/
theorem intVal_eval₂_toIntegers (b : ↥(MassFormula.integers (relField ζ x)))
    (Q : (↥(MassFormula.integers ℚ_[p]⟮ζ⟯))[X]) :
    intVal (relField ζ x) (eval₂ (toIntegers ζ x) b Q) = aeval (intVal (relField ζ x) b) Q := by
  rw [hom_eval₂, aeval_def]
  rfl

set_option synthInstance.maxHeartbeats 400000 in
-- Same reason.
set_option maxHeartbeats 2000000 in
-- Same reason.
/-- **The degree of a uniformizer.** A uniformizer `y` of the ring of integers of the field of a
listed polynomial generates, with `ζ`, a field of degree at least `e f`. -/
theorem le_finrank_relField_of_addVal_eq_one (he : 0 < e) (hnu : ∀ a ∈ nuR, a < p ^ c)
    (hirr : Irreducible (nuBar p nuR)) (hζ : aeval ζ (nuPoly p nuR) = 0)
    (hok : polyOK (grBase p c nuR) c e phi = true)
    (hx : aeval x (monicPoly (grι hζ) phi) = 0)
    [IsDiscreteValuationRing ↥(MassFormula.integers (relField ζ x))]
    {b : ↥(MassFormula.integers (relField ζ x))}
    (hb : addVal ↥(MassFormula.integers (relField ζ x)) b = 1) :
    e * nuR.length ≤ Module.finrank ℚ_[p] ↥(relField ζ (intVal (relField ζ x) b)) := by
  obtain ⟨hA, _, hs, -, -⟩ := exists_relSetting he hnu hirr hζ hok hx
  let _ := (toIntegers ζ x).toAlgebra
  obtain ⟨y, hy⟩ : ∃ y, y = intVal (relField ζ x) b := ⟨_, rfl⟩
  have hyint : IsIntegral 𝒪[ℚ_[p]] y := by
    rw [hy]
    exact (isIntegral_algebraMap_iff (B := SeparableClosure ℚ_[p])
      (x := (b : ↥(relField ζ x)))).2 b.2
  have hyintA : IsIntegral ↥(MassFormula.integers ℚ_[p]⟮ζ⟯) y := hyint.tower_top
  have hdegA : e ≤ (minpoly ↥(MassFormula.integers ℚ_[p]⟮ζ⟯) y).natDegree := by
    refine le_natDegree_of_aeval_eq_zero hs.ram he.ne' hb (minpoly.monic hyintA) ?_
    apply intVal_injective
    rw [map_zero, aeval_def]
    exact (intVal_eval₂_toIntegers b _).trans (by rw [← hy]; exact minpoly.aeval _ _)
  have hfinU : FiniteDimensional ℚ_[p] ↥ℚ_[p]⟮ζ⟯ :=
    IntermediateField.adjoin.finiteDimensional (isIntegral_zeta hζ).tower_top
  have hyintU : IsIntegral ↥ℚ_[p]⟮ζ⟯ y := hyint.tower_top
  have hfrac : IsFractionRing ↥(MassFormula.integers ℚ_[p]⟮ζ⟯) ↥ℚ_[p]⟮ζ⟯ :=
    integralClosure.isFractionRing_of_finite_extension ℚ_[p] ↥ℚ_[p]⟮ζ⟯
  have hdegU : e ≤ (minpoly ↥ℚ_[p]⟮ζ⟯ y).natDegree := by
    rw [minpoly.isIntegrallyClosed_eq_field_fractions' ↥ℚ_[p]⟮ζ⟯ hyintA,
      (minpoly.monic hyintA).natDegree_map]
    exact hdegA
  have hfinF : FiniteDimensional ↥ℚ_[p]⟮ζ⟯ ↥(IntermediateField.adjoin ↥ℚ_[p]⟮ζ⟯ {y}) :=
    IntermediateField.adjoin.finiteDimensional hyintU
  have hmul := Module.finrank_mul_finrank ℚ_[p] ↥ℚ_[p]⟮ζ⟯
    ↥(IntermediateField.adjoin ↥ℚ_[p]⟮ζ⟯ {y})
  rw [finrank_adjoin_zeta hirr hζ, IntermediateField.adjoin.finrank hyintU] at hmul
  rw [← hy]
  change e * nuR.length ≤ Module.finrank ℚ_[p] ↥(IntermediateField.adjoin ↥ℚ_[p]⟮ζ⟯ {y})
  rw [← hmul, mul_comm]
  exact Nat.mul_le_mul_left _ hdegU

set_option synthInstance.maxHeartbeats 400000 in
-- Instance search in the `integralClosure` subtype is expensive.
set_option maxHeartbeats 2000000 in
-- Same reason.
/-- **A root of the defining polynomial generates the field of the entry.** If the test `linkOK`
passes, then the field `ℚ_[p]⟮ζ, x⟯` of a listed polynomial is `ℚ_[p]⟮θ⟯` for a root `θ` of `g`. -/
theorem exists_root_adjoin_eq (he : 0 < e) (hnu : ∀ a ∈ nuR, a < p ^ c)
    (hirr : Irreducible (nuBar p nuR)) (hζ : aeval ζ (nuPoly p nuR) = 0)
    (hok : polyOK (grBase p c nuR) c e phi = true)
    (hx : aeval x (monicPoly (grι hζ) phi) = 0)
    (hlink : linkOK (grBase p c nuR) c e nuR g phi th = true) :
    ∃ θ : SeparableClosure ℚ_[p],
      (lowPoly (fun n : ℕ => (n : SeparableClosure ℚ_[p])) g).eval θ = 0 ∧
        ℚ_[p]⟮θ⟯ = relField ζ x := by
  obtain ⟨hA, hB, hs, hfr, -⟩ := exists_relSetting he hnu hirr hζ hok hx
  let _ := (toIntegers ζ x).toAlgebra
  have hf := length_pos_of_irreducible hirr
  have hfinE : FiniteDimensional ℚ_[p] ↥(relField ζ x) :=
    Module.finite_of_finrank_pos (by rw [hfr]; exact Nat.mul_pos he hf)
  have hxB : aeval (rootInt hx) (monicPoly (grι hζ) phi) = 0 := by
    rw [aeval_def]
    exact eval₂_rootInt hx
  obtain ⟨θB, hθ, hy1, hunit⟩ := exists_root_of_linkOK hs
    (isAdicComplete_maximalIdeal (relField ζ x)) hok hxB hlink
  -- the root, in the separable closure
  obtain ⟨θ, hθdef⟩ : ∃ θ, θ = intVal (relField ζ x) θB := ⟨_, rfl⟩
  have hθE : θ ∈ relField ζ x := hθdef ▸ (θB : ↥(relField ζ x)).2
  have hθint : IsIntegral 𝒪[ℚ_[p]] θ := by
    rw [hθdef]
    exact (isIntegral_algebraMap_iff (B := SeparableClosure ℚ_[p])
      (x := (θB : ↥(relField ζ x)))).2 θB.2
  have hgθ : (lowPoly (fun n : ℕ => (n : SeparableClosure ℚ_[p])) g).eval θ = 0 := by
    have h := congrArg (intVal (relField ζ x)) hθ
    rw [map_zero, ← eval₂_at_apply, ← eval_map, map_lowPoly, ← hθdef] at h
    simpa only [map_natCast] using h
  refine ⟨θ, hgθ, ?_⟩
  -- the subfield `K` generated by the root
  have hKE : ℚ_[p]⟮θ⟯ ≤ relField ζ x := adjoin_simple_le_iff.2 hθE
  have hfinK : FiniteDimensional ℚ_[p] ↥ℚ_[p]⟮θ⟯ :=
    IntermediateField.adjoin.finiteDimensional hθint.tower_top
  have hBK := isDiscreteValuationRing_integers ℚ_[p]⟮θ⟯
  obtain ⟨θK, hjθ⟩ := exists_mapIntegers_eq hKE θB (hθdef ▸ mem_adjoin_simple_self ℚ_[p] θ)
  -- a root of `ν` in `K`, so that `ζ ∈ K`
  obtain ⟨ζK, hζK⟩ := exists_root_nuA_of_le (nuR := nuR) hKE θK
    (by
      rw [hjθ]
      intro hu
      have h2 := addVal_eq_zero_iff.2 hu
      rw [show nuA ↥(MassFormula.integers (relField ζ x)) nuR =
        monicPoly (fun n : ℕ => (n : ↥(MassFormula.integers (relField ζ x)))) nuR.reverse
        from rfl, hy1] at h2
      exact one_ne_zero h2)
    (by rw [hjθ]; exact hunit)
  have hζmem : ζ ∈ ℚ_[p]⟮θ⟯ :=
    (adjoin_simple_le_iff.2 (ζK : ↥ℚ_[p]⟮θ⟯).2)
      (mem_adjoin_zeta_of_aeval_eq_zero hirr (aeval_nuPoly_intVal hζK) hζ)
  -- the uniformizer `ν(θ)` lies in `K`
  have hymem : intVal (relField ζ x)
      ((monicPoly (fun n : ℕ => (n : ↥(MassFormula.integers (relField ζ x)))) nuR.reverse).eval
        θB) ∈ ℚ_[p]⟮θ⟯ := by
    have h := map_eval_nuA (mapIntegers (IntermediateField.inclusion hKE)) nuR θK
    rw [hjθ] at h
    rw [show monicPoly (fun n : ℕ => (n : ↥(MassFormula.integers (relField ζ x)))) nuR.reverse =
      nuA ↥(MassFormula.integers (relField ζ x)) nuR from rfl, ← h]
    exact (((nuA ↥(MassFormula.integers ℚ_[p]⟮θ⟯) nuR).eval θK :
      ↥(MassFormula.integers ℚ_[p]⟮θ⟯)) : ↥ℚ_[p]⟮θ⟯).2
  -- the degrees
  have hdeg := le_finrank_relField_of_addVal_eq_one he hnu hirr hζ hok hx hy1
  have hle1 : relField ζ (intVal (relField ζ x)
      ((monicPoly (fun n : ℕ => (n : ↥(MassFormula.integers (relField ζ x)))) nuR.reverse).eval
        θB)) ≤ ℚ_[p]⟮θ⟯ := by
    rw [relField_eq_adjoin_pair]
    refine IntermediateField.adjoin_le_iff.2 ?_
    rintro v (rfl | rfl)
    · exact hζmem
    · exact hymem
  refine IntermediateField.eq_of_le_of_finrank_le hKE ?_
  rw [hfr]
  exact hdeg.trans (IntermediateField.finrank_le_of_le_right hle1)

end Field

/-! ### Defining polynomials of the three kinds of classes -/

section Defining

variable {p : ℕ} [Fact p.Prime]

/-- A field given by an entry is carried by an automorphism of the separable closure to a field
given by the same entry. -/
theorem IsGenerated.map {entry : Entry} {E : IntermediateField ℚ_[p] (SeparableClosure ℚ_[p])}
    (h : IsGenerated p entry E)
    (σ : SeparableClosure ℚ_[p] →ₐ[ℚ_[p]] SeparableClosure ℚ_[p]) :
    IsGenerated p entry (E.map σ) := by
  obtain ⟨ζ, x, hζ, hx, rfl⟩ := h
  have hcoef : ∀ a : List ℤ, σ (evalR (fun n : ℤ => (n : SeparableClosure ℚ_[p])) ζ a) =
      evalR (fun n : ℤ => (n : SeparableClosure ℚ_[p])) (σ ζ) a := fun a => by
    have h1 := map_evalR (fun n : ℤ => (n : SeparableClosure ℚ_[p])) σ.toRingHom ζ a
    simpa only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_intCast] using h1
  refine ⟨σ ζ, σ x, ?_, ?_, ?_⟩
  · have h1 := congrArg σ.toRingHom hζ
    rw [eval_monicPoly, map_add, map_pow, map_evalL, map_zero] at h1
    rw [eval_monicPoly]
    simpa only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_intCast] using h1
  · have h1 := congrArg σ.toRingHom hx
    rw [eval_monicPoly, map_add, map_pow, map_evalL, map_zero] at h1
    rw [eval_monicPoly]
    simpa only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, hcoef] using h1
  · rw [IntermediateField.adjoin_map, Set.image_pair]

/-- A list of natural coefficients read as integers, as a polynomial over the separable
closure. -/
theorem eval_lowPoly_intCast (l : List ℕ) (θ : SeparableClosure ℚ_[p]) :
    (lowPoly (fun n : ℤ => (n : SeparableClosure ℚ_[p])) (l.map Nat.cast)).eval θ =
      (lowPoly (fun n : ℕ => (n : SeparableClosure ℚ_[p])) l).eval θ := by
  rw [lowPoly_map_list, intCast_natCast_fun]

/-- **The defining polynomial of a totally ramified field** is its Eisenstein polynomial. -/
theorem isDefiningPoly_tot (a : ℕ) (phi : List ℕ) :
    IsDefiningPoly p ((phi ++ [1]).map Nat.cast)
      (Entry.ofNat [a] (phi.map fun b => [b])) := by
  intro E
  rw [isGenerated_tot_iff]
  have h : ∀ θ : SeparableClosure ℚ_[p], aeval θ (monicPoly (natι p) phi) =
      (lowPoly (fun n : ℤ => (n : SeparableClosure ℚ_[p])) ((phi ++ [1]).map Nat.cast)).eval
        θ := fun θ => by
    rw [eval_lowPoly_intCast, lowPoly_append_one, aeval_def, ← eval_map, map_monicPoly]
    simp only [map_natCast]
  simp only [h]

/-- **The defining polynomial of an unramified field** is its unramified polynomial. -/
theorem isDefiningPoly_unram (nuR : List ℕ) (c₀ : List ℤ) :
    IsDefiningPoly p ((nuR.reverse ++ [1]).map Nat.cast) (nuR.map Nat.cast, [c₀]) := by
  intro E
  rw [isGenerated_unram_iff]
  have h : ∀ θ : SeparableClosure ℚ_[p], aeval θ (nuPoly p nuR) =
      (lowPoly (fun n : ℤ => (n : SeparableClosure ℚ_[p]))
        ((nuR.reverse ++ [1]).map Nat.cast)).eval θ := fun θ => by
    rw [eval_lowPoly_intCast, lowPoly_append_one, aeval_nuPoly]
  simp only [h]

variable {c e : ℕ} {nuR g : List ℕ} {phi th : List (List ℕ)}

/-- **The defining polynomial of a field with residue degree `f > 1`**, from the test
`linkOK`. -/
theorem isDefiningPoly_rel (hirr : Irreducible (nuBar p nuR)) (he : 0 < e)
    (hnu : ∀ a ∈ nuR, a < p ^ c) (hok : polyOK (grBase p c nuR) c e phi = true)
    (hlink : linkOK (grBase p c nuR) c e nuR g phi th = true) :
    IsDefiningPoly p (g.map Nat.cast) (Entry.ofNat nuR phi) := by
  -- `g = gl ++ [1]` with `gl` of length `e f`
  obtain ⟨gl, rfl, hgl⟩ : ∃ gl : List ℕ, g = gl ++ [1] ∧ gl.length = e * nuR.length := by
    have h := hlink
    simp only [linkOK, Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨⟨⟨⟨⟨⟨-, hglen⟩, hlast⟩, -⟩, -⟩, -⟩, -⟩ := h
    refine ⟨g.dropLast, ?_, by rw [List.length_dropLast, hglen]; rfl⟩
    have hne : g ≠ [] := by
      rintro rfl
      simp at hglen
    rw [List.getLast?_eq_some_getLast hne, Option.some.injEq] at hlast
    rw [← hlast, List.dropLast_append_getLast]
  have hconv : ∀ (ζ x : SeparableClosure ℚ_[p]) (hζ : aeval ζ (nuPoly p nuR) = 0),
      aeval x (monicPoly (grι hζ) phi) = 0 → ∃ θ : SeparableClosure ℚ_[p],
        (monicPoly (fun n : ℕ => (n : SeparableClosure ℚ_[p])) gl).eval θ = 0 ∧
          ℚ_[p]⟮θ⟯ = relField ζ x := fun ζ x hζ hx => by
    obtain ⟨θ, hθ, hE⟩ := exists_root_adjoin_eq he hnu hirr hζ hok hx hlink
    exact ⟨θ, by rwa [lowPoly_append_one] at hθ, hE⟩
  have hpoly : ∀ θ : SeparableClosure ℚ_[p],
      (lowPoly (fun n : ℤ => (n : SeparableClosure ℚ_[p])) ((gl ++ [1]).map Nat.cast)).eval θ =
        (monicPoly (fun n : ℕ => (n : SeparableClosure ℚ_[p])) gl).eval θ := fun θ => by
    rw [eval_lowPoly_intCast, lowPoly_append_one]
  intro E
  simp only [hpoly]
  constructor
  · intro hgen
    obtain ⟨ζ, x, hζ, hx, rfl⟩ := isGenerated_rel_iff.1 hgen
    obtain ⟨θ, hθ, hE⟩ := hconv ζ x hζ hx
    exact ⟨θ, hθ, hE.symm⟩
  · rintro ⟨θ, hθ, rfl⟩
    -- one field of the entry, generated by a root `θ₁` of `g`
    obtain ⟨ζ₁, hζ₁⟩ := exists_root_nuPoly hirr
    obtain ⟨x₁, hx₁⟩ := exists_relRoot (grι hζ₁) phi (by rw [polyOK_length hok]; exact he)
    obtain ⟨θ₁, hθ₁, hE₁⟩ := hconv ζ₁ x₁ hζ₁ hx₁
    have hfr : Module.finrank ℚ_[p] ↥ℚ_[p]⟮θ₁⟯ = gl.length := by
      rw [hE₁, hgl]
      exact (mem_partition_relField he hnu hirr hζ₁ hok hx₁).1
    -- `g` is the minimal polynomial of `θ₁`, so it is irreducible, and `θ` is conjugate to `θ₁`
    have hGm : (monicPoly (fun n : ℕ => (n : ℚ_[p])) gl).Monic := monicPoly_monic _ _
    have haeval : ∀ t : SeparableClosure ℚ_[p],
        aeval t (monicPoly (fun n : ℕ => (n : ℚ_[p])) gl) =
          (monicPoly (fun n : ℕ => (n : SeparableClosure ℚ_[p])) gl).eval t := fun t => by
      rw [aeval_def, ← eval_map, map_monicPoly]
      simp only [map_natCast]
    have hint₁ : IsIntegral ℚ_[p] θ₁ := ⟨_, hGm, by rw [← aeval_def, haeval]; exact hθ₁⟩
    have hmin₁ : minpoly ℚ_[p] θ₁ = monicPoly (fun n : ℕ => (n : ℚ_[p])) gl :=
      (eq_of_monic_of_dvd_of_natDegree_le (minpoly.monic hint₁) hGm
        (minpoly.dvd _ _ (by rw [haeval]; exact hθ₁))
        (by rw [natDegree_monicPoly, ← hfr, IntermediateField.adjoin.finrank hint₁])).symm
    have hirrG : Irreducible (monicPoly (fun n : ℕ => (n : ℚ_[p])) gl) :=
      hmin₁ ▸ minpoly.irreducible hint₁
    have hmin : minpoly ℚ_[p] θ = monicPoly (fun n : ℕ => (n : ℚ_[p])) gl :=
      (minpoly.eq_of_irreducible_of_monic hirrG (by rw [haeval]; exact hθ) hGm).symm
    obtain ⟨σ, hσ⟩ := IsConjRoot.exists_algEquiv
      (show IsConjRoot ℚ_[p] θ θ₁ from hmin.trans hmin₁.symm)
    have hgen₁ : IsGenerated p (Entry.ofNat nuR phi) ℚ_[p]⟮θ₁⟯ :=
      isGenerated_rel_iff.2 ⟨ζ₁, x₁, hζ₁, hx₁, hE₁⟩
    have h := hgen₁.map (σ : SeparableClosure ℚ_[p] →ₐ[ℚ_[p]] SeparableClosure ℚ_[p])
    rw [IntermediateField.adjoin_map, Set.image_singleton] at h
    have hσ' : (σ : SeparableClosure ℚ_[p] →ₐ[ℚ_[p]] SeparableClosure ℚ_[p]) θ₁ = θ := hσ
    rwa [hσ'] at h

/-! ### Whole classes and whole pairs -/

/-- **The defining polynomials of a class with residue degree `f > 1`**, from the test
`linksOK`. -/
theorem forall₂_isDefiningPoly_rel (hirr : Irreducible (nuBar p nuR)) (he : 0 < e)
    (hnu : ∀ a ∈ nuR, a < p ^ c) :
    ∀ {gs : List (List ℕ)} {phis ths : List (List (List ℕ))},
      (∀ phi ∈ phis, polyOK (grBase p c nuR) c e phi = true) →
      linksOK (grBase p c nuR) c e nuR gs phis ths = true →
      List.Forall₂ (IsDefiningPoly p) (gs.map (List.map Nat.cast))
        (phis.map fun phi => Entry.ofNat nuR phi)
  | [], [], [], _, _ => List.Forall₂.nil
  | g :: gs, phi :: phis, th :: ths, hok, h => by
    rw [linksOK, Bool.and_eq_true] at h
    exact List.Forall₂.cons
      (isDefiningPoly_rel hirr he hnu (hok phi List.mem_cons_self) h.1)
      (forall₂_isDefiningPoly_rel hirr he hnu
        (fun phi' hphi' => hok phi' (List.mem_cons_of_mem _ hphi')) h.2)
  | [], [], _ :: _, _, h => by simp [linksOK] at h
  | [], _ :: _, _, _, h => by simp [linksOK] at h
  | _ :: _, [], _, _, h => by simp [linksOK] at h
  | _ :: _, _ :: _, [], _, h => by simp [linksOK] at h

/-- **The defining polynomials of a class accepted by the checker**, from the test `linksOK`. -/
theorem forall₂_isDefiningPoly_class {conjs : List (List ℕ)} {listed : List (List (List ℕ))}
    {ws : List ℕ} {gs : List (List ℕ)} {ths : List (List (List ℕ))}
    (hirr : Irreducible (nuBar p nuR)) (hconj : conjOK p c nuR conjs = true)
    (hclass : classOK (grBase p c nuR) (p ^ nuR.length) nuR.length c e listed ws = true)
    (hlinks : linksOK (grBase p c nuR) c e nuR gs listed ths = true) :
    List.Forall₂ (IsDefiningPoly p) (gs.map (List.map Nat.cast))
      (listed.map fun phi => Entry.ofNat nuR phi) := by
  refine forall₂_isDefiningPoly_rel hirr (lt_of_lt_of_le two_pos (classOK_two_le hclass))
    (nu_lt_of_conjOK hconj) (fun phi hphi => ?_) hlinks
  obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.1 hphi
  have h := classOK_polyOK hclass hj
  rwa [getD_of_lt _ _ hj] at h

/-- The defining polynomials of a class with residue degree `1`. -/
theorem forall₂_isDefiningPoly_tot (a : ℕ) : ∀ listed : List (List ℕ),
    List.Forall₂ (IsDefiningPoly p) (listed.map fun phi => (phi ++ [1]).map Nat.cast)
      (listed.map fun phi => Entry.ofNat [a] (phi.map fun b => [b]))
  | [] => List.Forall₂.nil
  | phi :: listed =>
    List.Forall₂.cons (isDefiningPoly_tot a phi) (forall₂_isDefiningPoly_tot a listed)

/-- A list of lists of length `1` is the list of the singletons of its entries. -/
theorem map_singleton_flatten {α : Type*} : ∀ phi : List (List α), (∀ b ∈ phi, b.length = 1) →
    phi.flatten.map (fun b => [b]) = phi
  | [], _ => rfl
  | b :: phi, h => by
    obtain ⟨x, rfl⟩ := List.length_eq_one_iff.1 (h b List.mem_cons_self)
    rw [List.flatten_cons, List.singleton_append, List.map_cons,
      map_singleton_flatten phi fun b' hb' => h b' (List.mem_cons_of_mem _ hb')]

/-- The defining polynomials of a class with residue degree `1` whose coefficients are written
as codes of length `1` (the form of the classes over `ℤ_p[t] / (t + a)`). -/
theorem forall₂_isDefiningPoly_codes {ws : List ℕ} (a : ℕ) {listed : List (List (List ℕ))}
    (hclass : classOK (grBase p c [a]) (p ^ [a].length) [a].length c e listed ws = true) :
    List.Forall₂ (IsDefiningPoly p) (listed.map fun phi => (phi.flatten ++ [1]).map Nat.cast)
      (listed.map fun phi => Entry.ofNat [a] phi) := by
  have hone : ∀ phi ∈ listed, ∀ b ∈ phi, b.length = 1 := by
    intro phi hphi b hb
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.1 hphi
    have h := classOK_polyOK hclass hj
    rw [getD_of_lt _ _ hj] at h
    have hok := (polyOK_ok h).2 b hb
    change (b.length == [a].length && b.all (· < p ^ c)) = true at hok
    rw [Bool.and_eq_true, beq_iff_eq] at hok
    exact hok.1
  clear hclass
  induction listed with
  | nil => exact List.Forall₂.nil
  | cons phi listed ih =>
    refine List.Forall₂.cons ?_ (ih fun phi' hphi' => hone phi' (List.mem_cons_of_mem _ hphi'))
    have h := isDefiningPoly_tot (p := p) a phi.flatten
    rwa [map_singleton_flatten phi (hone phi List.mem_cons_self)] at h

/-- **Defining polynomials for a whole pair**, class by class. -/
theorem isLinkedPair_of_classes {polys : List (List (List ℤ))} {classes : List (List Entry)}
    (h : List.Forall₂ (List.Forall₂ (IsDefiningPoly p)) polys classes) :
    IsLinkedPair p polys classes := by
  intro k t ht
  obtain ⟨hlen, hR⟩ := List.forall₂_iff_get.1 h
  have hk : k < classes.length := by
    by_contra hk
    rw [getD_of_le _ _ (by simpa using hk)] at ht
    simp at ht
  have hkp : k < polys.length := by rw [hlen]; exact hk
  have hRk := hR k hkp hk
  simp only [List.get_eq_getElem] at hRk
  obtain ⟨hlen', hR'⟩ := List.forall₂_iff_get.1 hRk
  simp only [List.get_eq_getElem] at hR'
  rw [getD_of_lt _ _ hk] at ht ⊢
  have htp : t < polys[k].length := by rw [hlen']; exact ht
  rw [getD_of_lt _ _ hkp, getD_of_lt _ _ ht, getD_of_lt _ _ htp]
  exact hR' t htp ht

end Defining

end Enumeration

end
