import Enumeration.RelIso
import Enumeration.TameChecker
import Enumeration.Packed
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.RingTheory.Polynomial.Basic

/-!
# The power test for the tame classes: proofs

A tame class (ramification index `e` prime to `p`) consists of binomials `x ^ e + p a` over
`ℤ_p[t] / (ν)`. This file proves that the test `tameOK` of `Enumeration/TameChecker.lean` gives
root bounds (`Enumeration.ClassBound`), so that such a class is treated by the same assembly as
the classes checked by trees.

* `units_eq_of_pow_eq_of_residue_eq`, `card_le_gcd_of_pow_eq`: in a discrete valuation ring `B`
  with `q` residue classes in which `e` is a unit, at most `gcd(e, q - 1)` uniformizers have a
  given `e`-th power.
* `residue_pow_eq_of_pow_eq`: if `x ^ e = π₀ a` and `η ^ e = π₀ b` for uniformizers `x`, `η`,
  then `a` and `b` have the same image under `χ : u ↦ u ^ ((q - 1) / gcd(e, q - 1))` in the
  residue field.
* `eqMod_chi_of_roots`: the same statement on codes, in a setting of the checker: the list of
  `χ(a_t)`, twisted by the conjugate, is congruent modulo `p` to the list of `χ(a_j)`.
* `twistBound_tame`, `classBound_of_tameOK`: the root bounds of a list accepted by `tameOK`;
  `classBound_of_tameOK_packed`: the same with the residue field on packed numbers.
-/

noncomputable section

open Polynomial ValuativeRel IntermediateField MassFormula GeneralMassFormula
  IsDiscreteValuationRing IsLocalRing

namespace Enumeration

/-! ### Roots of `η ^ e = v` in a discrete valuation ring with finite residue field -/

section Roots

variable {B : Type*} [CommRing B] [IsDomain B] [IsDiscreteValuationRing B]

/-- Units with the same `e`-th power and the same residue class are equal, if `e` is a unit. -/
theorem units_eq_of_pow_eq_of_residue_eq {e : ℕ} (he : IsUnit ((e : ℕ) : B)) {u v : Bˣ}
    (huv : (u : B) ^ e = (v : B) ^ e) (hres : residue B u = residue B v) : u = v := by
  have hτe : ((u * v⁻¹ : Bˣ) : B) ^ e = 1 := by
    rw [← Units.val_pow_eq_pow_val, mul_pow, Units.val_mul, Units.val_pow_eq_pow_val, huv,
      ← Units.val_pow_eq_pow_val, ← Units.val_mul, ← mul_pow, mul_inv_cancel, one_pow,
      Units.val_one]
  have hτres : residue B ((u * v⁻¹ : Bˣ) : B) = 1 := by
    rw [Units.val_mul, map_mul, hres, ← map_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one,
      map_one]
  have hsum : IsUnit (∑ i ∈ Finset.range e, ((u * v⁻¹ : Bˣ) : B) ^ i) := by
    rw [← notMem_maximalIdeal, ← residue_eq_zero_iff, map_sum]
    simp only [map_pow, hτres, one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
      mul_one]
    rw [← map_natCast (residue B), residue_eq_zero_iff, notMem_maximalIdeal]
    exact he
  have hmul := mul_geom_sum ((u * v⁻¹ : Bˣ) : B) e
  rw [hτe, sub_self] at hmul
  have h1 : ((u * v⁻¹ : Bˣ) : B) = 1 := by
    rcases mul_eq_zero.1 hmul with h | h
    · exact sub_eq_zero.1 h
    · exact absurd h hsum.ne_zero
  have h2 : u * v⁻¹ = 1 := Units.ext h1
  exact mul_inv_eq_one.1 h2

variable {q e : ℕ} (hq : Nat.card (ResidueField B) = q) (hq0 : 0 < q)

include hq hq0

/-- The nonzero residue classes are `(q - 1)`-th roots of unity. -/
theorem residue_pow_card_sub_one (u : Bˣ) : residue B (u : B) ^ (q - 1) = 1 := by
  have : Finite (ResidueField B) := Nat.finite_of_card_ne_zero (by rw [hq]; exact hq0.ne')
  let _ := Fintype.ofFinite (ResidueField B)
  have h := FiniteField.pow_card_sub_one_eq_one (residue B (u : B))
    (fun h0 => (residue_eq_zero_iff _).1 h0 |> fun hm => (notMem_maximalIdeal.2 u.isUnit) hm)
  rwa [← Nat.card_eq_fintype_card, hq] at h

/-- **At most `gcd(e, q - 1)` uniformizers have a given `e`-th power**, if `e` is a unit. -/
theorem card_le_gcd_of_pow_eq (he : IsUnit ((e : ℕ) : B)) {v : B} (hv : v ≠ 0) (T : Finset B)
    (hT : ∀ η ∈ T, η ^ e = v ∧ addVal B η = 1) : T.card ≤ Nat.gcd e (q - 1) := by
  classical
  rcases T.eq_empty_or_nonempty with rfl | ⟨η₀, hη₀⟩
  · simp
  have he0 : 0 < e := by
    rcases Nat.eq_zero_or_pos e with rfl | h
    · rw [Nat.cast_zero] at he
      exact absurd he not_isUnit_zero
    · exact h
  have hg : 0 < Nat.gcd e (q - 1) := Nat.gcd_pos_of_pos_left _ he0
  have hass : ∀ η ∈ T, Associated η₀ η := fun η hη =>
    (addVal_eq_iff_associated _ _).1 ((hT η₀ hη₀).2.trans (hT η hη).2.symm)
  have hpow : ∀ (η : B) (u : Bˣ), η ∈ T → η₀ * u = η → (u : B) ^ e = 1 := by
    intro η u hη hu
    have h1 : η₀ ^ e * (u : B) ^ e = η ^ e := by rw [← mul_pow, hu]
    rw [(hT η₀ hη₀).1, (hT η hη).1] at h1
    exact mul_left_cancel₀ hv (h1.trans (mul_one v).symm)
  set F : B → ResidueField B := fun η =>
    if h : Associated η₀ η then residue B ((Classical.choose h : Bˣ) : B) else 0 with hF
  have hFval : ∀ η (h : Associated η₀ η), F η = residue B ((Classical.choose h : Bˣ) : B) :=
    fun η h => by simp only [hF, h, ↓reduceDIte]
  refine le_trans (Finset.card_le_card_of_injOn F (t := nthRootsFinset (Nat.gcd e (q - 1)) 1)
    ?_ ?_) ((Multiset.toFinset_card_le _).trans (card_nthRoots _ _))
  · intro η hη
    have h := hass η hη
    have hu := hpow η _ hη (Classical.choose_spec h)
    rw [Finset.mem_coe, mem_nthRootsFinset hg, hFval η h]
    exact pow_gcd_eq_one.2 ⟨by rw [← map_pow, hu, map_one],
      residue_pow_card_sub_one hq hq0 _⟩
  · intro η hη η' hη' hFF
    have h := hass η hη
    have h' := hass η' hη'
    rw [hFval η h, hFval η' h'] at hFF
    have huu := units_eq_of_pow_eq_of_residue_eq he
      ((hpow η _ hη (Classical.choose_spec h)).trans
        (hpow η' _ hη' (Classical.choose_spec h')).symm) hFF
    rw [← Classical.choose_spec h, ← Classical.choose_spec h', huu]

/-- **The character of the constant coefficients.** If `x ^ e = π₀ a` and `η ^ e = π₀ b` for
uniformizers `x`, `η`, then `a` and `b` have the same image under `u ↦ u ^ ((q - 1) / g)` in the
residue field, `g = gcd(e, q - 1)`. -/
theorem residue_pow_eq_of_pow_eq {π₀ a b x η : B} (hπ : π₀ ≠ 0) (hx : addVal B x = 1)
    (hη : addVal B η = 1) (hxe : x ^ e = π₀ * a) (hηe : η ^ e = π₀ * b) :
    residue B b ^ ((q - 1) / Nat.gcd e (q - 1)) =
      residue B a ^ ((q - 1) / Nat.gcd e (q - 1)) := by
  obtain ⟨u, hu⟩ := (addVal_eq_iff_associated _ _).1 (hx.trans hη.symm)
  have hb : b = a * (u : B) ^ e := by
    apply mul_left_cancel₀ hπ
    rw [← hηe, ← hu, mul_pow, hxe, mul_assoc]
  have hexp : e * ((q - 1) / Nat.gcd e (q - 1)) = (e / Nat.gcd e (q - 1)) * (q - 1) := by
    rw [← Nat.mul_div_assoc e (Nat.gcd_dvd_right e (q - 1)), mul_comm e (q - 1),
      Nat.mul_div_assoc (q - 1) (Nat.gcd_dvd_left e (q - 1)), mul_comm]
  rw [hb, map_mul, mul_pow, map_pow, ← pow_mul, hexp, pow_mul',
    residue_pow_card_sub_one hq hq0 u, one_pow, mul_one]

end Roots

/-! ### Lists of multiples of `p` -/

section Impl

variable {τ : Type}

/-- A list of multiples of `p`, divided by `p`. -/
theorem evalR_eq_mul_of_dvd {S : Type*} [CommRing S] (p : ℕ) (z : S) :
    ∀ a : List ℕ, (∀ n ∈ a, p ∣ n) → evalR (fun n : ℕ => (n : S)) z a =
      (p : S) * evalR (fun n : ℕ => (n : S)) z (a.map (· / p))
  | [], _ => by simp
  | n :: a, h => by
    obtain ⟨k, rfl⟩ := h n List.mem_cons_self
    rw [List.map_cons, evalR_cons, evalR_cons,
      evalR_eq_mul_of_dvd p z a (fun m hm => h m (List.mem_cons_of_mem _ hm)), List.length_map]
    rcases Nat.eq_zero_or_pos p with rfl | hp
    · simp
    · rw [Nat.mul_div_cancel_left _ hp]
      push_cast
      ring

end Impl

/-! ### The characters of two fields with a common root -/

section Chi

variable {τ : Type} {p c e : ℕ} [Fact p.Prime] {nuR : List ℕ} {A B : Type} [CommRing A]
  [IsDomain A] [IsDiscreteValuationRing A] [CommRing B] [IsDomain B]
  [IsDiscreteValuationRing B] [Algebra A B]

/-- **The power test, in a setting.** Let `ζ` be a root of `ν` in `A` and `z` an element of `A`
whose image in `B` is a root of `ν`, congruent to the code `s`, and let `x`, `η` be uniformizers
of `B` with `x ^ e + a₁(z) = 0` and
`η ^ e + a₂(ζ) = 0`, for lists `a₁`, `a₂` of multiples of `p`. Then the list of `χ(a₁ / p)`,
twisted by `s`, is congruent modulo `p` to the list of `χ(a₂ / p)`. -/
theorem eqMod_chi_of_roots {I : ResImpl τ} (hI : I.Sound p nuR) (hc : 0 < c) {ζA zA : A}
    (hs : Setting (grBase p c nuR) p c e A B (evalR (fun n : ℕ => (n : A)) ζA))
    (hq : Nat.card (ResidueField B) = p ^ nuR.length)
    (hζA : ζA ^ nuR.length + evalR (fun n : ℕ => (n : A)) ζA nuR = 0)
    (hzB : algebraMap A B zA ^ nuR.length +
      evalR (fun n : ℕ => (n : B)) (algebraMap A B zA) nuR = 0) {s : List ℕ}
    (hsok : (grBase p c nuR).ok s = true)
    (hsz : (p : A) ^ c ∣ evalR (fun n : ℕ => (n : A)) ζA s - zA) {a₁ a₂ : List ℕ}
    (h₁ : ∀ n ∈ a₁, p ∣ n) (h₂ : ∀ n ∈ a₂, p ∣ n) (hl₁ : a₁.length = nuR.length)
    (hl₂ : a₂.length = nuR.length) {x η : B} (hx1 : addVal B x = 1) (hη1 : addVal B η = 1)
    (hxe : x ^ e + algebraMap A B (evalR (fun n : ℕ => (n : A)) zA a₁) = 0)
    (hηe : η ^ e + algebraMap A B (evalR (fun n : ℕ => (n : A)) ζA a₂) = 0) (N : ℕ)
    (hN : N = (p ^ nuR.length - 1) / Nat.gcd e (p ^ nuR.length - 1)) :
    (grBase p c nuR).eqMod 1
      (twist (grBase p c nuR).ops s (I.toList (npow I.ops (I.ofList (a₁.map (· / p))) N)))
      (I.toList (npow I.ops (I.ofList (a₂.map (· / p))) N)) = true := by
  obtain ⟨ok, hof, hshape, hsem⟩ := hI
  have hp := (Fact.out : p.Prime)
  have hpB : ((p : ℕ) : B) ≠ 0 := by
    intro h0
    have h := hs.addVal_p
    rw [h0, addVal_zero] at h
    exact ENat.natCast_ne_top _ h.symm
  have hpk : ((p : ℕ) : ResidueField B) = 0 := by
    rw [← map_natCast (residue B), residue_eq_zero_iff, ← not_not (a := _ ∈ _),
      notMem_maximalIdeal, ← addVal_eq_zero_iff, hs.addVal_p]
    exact_mod_cast hs.pos.ne'
  -- the equations, divided by `p`
  have hxe' : x ^ e = -((p : ℕ) : B) *
      algebraMap A B (evalR (fun n : ℕ => (n : A)) zA (a₁.map (· / p))) := by
    rw [evalR_eq_mul_of_dvd p zA a₁ h₁, map_mul, map_natCast] at hxe
    linear_combination hxe
  have hηe' : η ^ e = -((p : ℕ) : B) *
      algebraMap A B (evalR (fun n : ℕ => (n : A)) ζA (a₂.map (· / p))) := by
    rw [evalR_eq_mul_of_dvd p ζA a₂ h₂, map_mul, map_natCast] at hηe
    linear_combination hηe
  have hres := residue_pow_eq_of_pow_eq hq (pow_pos hp.pos _) (neg_ne_zero.2 hpB) hx1 hη1
    hxe' hηe'
  rw [← hN] at hres
  -- the implementation, at the residue classes of the two roots
  have hmapR : ∀ (w : A) (l : List ℕ),
      residue B (algebraMap A B (evalR (fun n : ℕ => (n : A)) w l)) =
        evalR (fun n : ℕ => (n : ResidueField B)) (residue B (algebraMap A B w)) l := by
    intro w l
    have h := map_evalR (fun n : ℕ => (n : A)) ((residue B).comp (algebraMap A B)) w l
    simpa only [RingHom.comp_apply, map_natCast] using h
  have hroot : ∀ w : B, w ^ nuR.length + evalR (fun n : ℕ => (n : B)) w nuR = 0 →
      residue B w ^ nuR.length +
        evalR (fun n : ℕ => (n : ResidueField B)) (residue B w) nuR = 0 := by
    intro w hw
    have h := congrArg (residue B) hw
    rw [map_add, map_pow, map_zero, map_evalR] at h
    simpa only [map_natCast] using h
  have hζB : algebraMap A B ζA ^ nuR.length +
      evalR (fun n : ℕ => (n : B)) (algebraMap A B ζA) nuR = 0 := by
    have h := congrArg (algebraMap A B) hζA
    rw [map_add, map_pow, map_zero, map_evalR] at h
    simpa only [map_natCast] using h
  obtain ⟨hS₁, hv₁⟩ := hsem (ResidueField B) _ hpk (hroot _ hzB)
  obtain ⟨hS₂, hv₂⟩ := hsem (ResidueField B) _ hpk (hroot _ hζB)
  obtain ⟨hk₁, hp₁⟩ := npow_spec hS₁ (hof (a₁.map (· / p)) (by rw [List.length_map, hl₁])) N
  obtain ⟨hk₂, hp₂⟩ := npow_spec hS₂ (hof (a₂.map (· / p)) (by rw [List.length_map, hl₂])) N
  rw [hv₁ _ (by rw [List.length_map, hl₁])] at hp₁
  rw [hv₂ _ (by rw [List.length_map, hl₂])] at hp₂
  rw [hmapR, hmapR] at hres
  have hEq := hp₁.trans (hres.symm.trans hp₂.symm)
  -- the two lists have values congruent modulo `p`
  set X₁ := I.toList (npow I.ops (I.ofList (a₁.map (· / p))) N) with hX₁
  set X₂ := I.toList (npow I.ops (I.ofList (a₂.map (· / p))) N) with hX₂
  have hD : (1 : ℕ∞) ≤ addVal A (evalR (fun n : ℕ => (n : A)) zA X₁ -
      evalR (fun n : ℕ => (n : A)) ζA X₂) := by
    rw [Order.one_le_iff_ne_zero]
    intro h0
    have h1 : addVal B (algebraMap A B (evalR (fun n : ℕ => (n : A)) zA X₁ -
        evalR (fun n : ℕ => (n : A)) ζA X₂)) = 0 := by rw [hs.ram, h0, mul_zero]
    have h2 := addVal_eq_zero_iff.1 h1
    have h3 : residue B (algebraMap A B (evalR (fun n : ℕ => (n : A)) zA X₁ -
        evalR (fun n : ℕ => (n : A)) ζA X₂)) = 0 := by
      rw [map_sub, map_sub, hmapR, hmapR, hEq, sub_self]
    exact (notMem_maximalIdeal.2 h2) ((residue_eq_zero_iff _).1 h3)
  obtain ⟨htwok, htw⟩ := twist_dvd hs.model hsok hsz X₁
  have hX₂ok : (grBase p c nuR).ok X₂ = true := by
    obtain ⟨hlen, hlt⟩ := hshape _ hk₂
    change (X₂.length == nuR.length && X₂.all (· < p ^ c)) = true
    rw [Bool.and_eq_true, beq_iff_eq, List.all_eq_true]
    exact ⟨hlen, fun a ha => decide_eq_true
      (lt_of_lt_of_le (hlt a ha) (Nat.le_self_pow hc.ne' p))⟩
  refine hs.model.eqMod_of_le htwok hX₂ok hc ?_
  have hsum : evalR (fun n : ℕ => (n : A)) ζA
        (twist (grBase p c nuR).ops s X₁) - evalR (fun n : ℕ => (n : A)) ζA X₂ =
      (evalR (fun n : ℕ => (n : A)) ζA (twist (grBase p c nuR).ops s X₁) -
        evalR (fun n : ℕ => (n : A)) zA X₁) +
      (evalR (fun n : ℕ => (n : A)) zA X₁ - evalR (fun n : ℕ => (n : A)) ζA X₂) := by ring
  rw [Nat.cast_one, hsum]
  refine le_trans (le_min ?_ hD) ((addVal A).map_add _ _)
  exact le_trans (by exact_mod_cast hc) (hs.model.le_addVal_of_dvd htw)

end Chi

/-! ### The root bounds of a tame class -/

section Lists

theorem evalR_eq_zero_of_all_zero {S : Type*} [CommRing S] (z : S) :
    ∀ b : List ℕ, b.all (· == 0) = true → evalR (fun n : ℕ => (n : S)) z b = 0
  | [], _ => rfl
  | n :: b, h => by
    rw [List.all_cons, Bool.and_eq_true, beq_iff_eq] at h
    rw [evalR_cons, h.1, evalR_eq_zero_of_all_zero z b h.2]
    simp

/-- The value of a binomial: only the constant coefficient counts. -/
theorem evalL_binomial {σ : Type} {S : Type*} [CommRing S] (F : σ → S) (s : S) :
    ∀ {phi : List σ}, phi ≠ [] → (∀ b ∈ phi.tail, F b = 0) → ∀ d : σ,
      evalL F s phi = F (phi.headD d)
  | [], h, _, _ => absurd rfl h
  | a :: tl, _, h, _ => by
    have h0 : ∀ l : List σ, (∀ b ∈ l, F b = 0) → evalL F s l = 0 := by
      intro l
      induction l with
      | nil => intro _; rfl
      | cons b l ih =>
        intro hl
        rw [evalL_cons, hl b List.mem_cons_self,
          ih fun b' hb' => hl b' (List.mem_cons_of_mem _ hb')]
        simp
    rw [evalL_cons, h0 tl h]
    simp

theorem sum_map_ite {α : Type*} (P : α → Bool) (g : ℕ) :
    ∀ l : List α, (l.map fun a => if P a = true then g else 0).sum = (l.filter P).length * g
  | [] => by simp
  | a :: l => by
    rw [List.map_cons, List.sum_cons, sum_map_ite P g l, List.filter_cons]
    by_cases h : P a = true
    · simp [h, Nat.succ_mul, Nat.add_comm]
    · simp [h]

theorem grBase_ok_length {p c : ℕ} {nuR a : List ℕ} (h : (grBase p c nuR).ok a = true) :
    a.length = nuR.length := by
  change (a.length == nuR.length && a.all (· < p ^ c)) = true at h
  rw [Bool.and_eq_true, beq_iff_eq] at h
  exact h.1

end Lists

section TameBound

variable {τ : Type} {p : ℕ} [Fact p.Prime] {c e : ℕ} {nuR : List ℕ}
  {listed : List (List (List ℕ))}

set_option synthInstance.maxHeartbeats 400000 in
-- Instance search in the `integralClosure` subtype is expensive.
set_option maxHeartbeats 4000000 in
-- Same reason.
/-- **The root bound of the power test.** For binomials `x ^ e + p a` with `e` prime to `p`: a
listed polynomial `j` has a root in the field of the listed polynomial `t`, for the twist `s`,
only if the twist of `χ(a_t)` is `χ(a_j)`, and then it has at most `gcd(e, q - 1)` roots. -/
theorem twistBound_tame {I : ResImpl τ} (hI : I.Sound p nuR) (he : 0 < e) (hep : ¬ p ∣ e)
    (hnu : ∀ a ∈ nuR, a < p ^ c) (hirr : Irreducible (nuBar p nuR))
    (hlisted : ∀ j < listed.length, polyOK (grBase p c nuR) c e (listed.getD j []) = true)
    (hbin : ∀ j < listed.length, binomialOK p (listed.getD j []) = true) {t : ℕ}
    (ht : t < listed.length) (s : List ℕ) (N : ℕ)
    (hN : N = (p ^ nuR.length - 1) / Nat.gcd e (p ^ nuR.length - 1)) :
    TwistBound p c nuR listed t s (fun j =>
      if j < listed.length ∧ (grBase p c nuR).eqMod 1
          (twist (grBase p c nuR).ops s (chiCode I p N (listed.getD t [])))
          (chiCode I p N (listed.getD j [])) = true
      then Nat.gcd e (p ^ nuR.length - 1) else 0) := by
  intro hsok ζ x hζ hx ζ' hζ' ψ z' hgz hsz j hj T hT
  classical
  rcases T.eq_empty_or_nonempty with rfl | ⟨η₀, hη₀⟩
  · simp
  have hp := (Fact.out : p.Prime)
  have hokt := hlisted t ht
  have hokj := hlisted j hj
  have hc : 0 < c := Nat.zero_lt_of_lt (polyOK_prec hokt)
  obtain ⟨hA', hB, hs', hπ1, hcard, hval⟩ :=
    exists_twistSetting he hnu hirr hζ hokt hx hζ' ψ hgz hokj (hT η₀ hη₀)
  let _ : Algebra ↥(MassFormula.integers ℚ_[p]⟮ζ'⟯) ↥(MassFormula.integers (relField ζ x)) :=
    (mapIntegers ψ).toAlgebra
  -- the shape of the two polynomials
  have hshape : ∀ k < listed.length, listed.getD k [] ≠ [] ∧
      (∀ n ∈ (listed.getD k []).headD [], p ∣ n) ∧
      ((listed.getD k []).headD []).length = nuR.length ∧
      ∀ b ∈ (listed.getD k []).tail, b.all (· == 0) = true := by
    intro k hk
    have hok := hlisted k hk
    have hb := hbin k hk
    rw [binomialOK, Bool.and_eq_true, List.all_eq_true, List.all_eq_true] at hb
    have hne : listed.getD k [] ≠ [] := by
      intro h0
      have := polyOK_length hok
      rw [h0] at this
      exact he.ne this
    refine ⟨hne, fun n hn => Nat.dvd_of_mod_eq_zero (by simpa using hb.1 n hn), ?_, hb.2⟩
    obtain ⟨a, tl, hcons⟩ := List.exists_cons_of_ne_nil hne
    rw [hcons, List.headD_cons]
    exact grBase_ok_length ((polyOK_ok hok).2 a (by rw [hcons]; exact List.mem_cons_self))
  obtain ⟨hnet, h₁, hl₁, htl₁⟩ := hshape t ht
  obtain ⟨hnej, h₂, hl₂, htl₂⟩ := hshape j hj
  -- the equations of the roots
  have hrootj : ∀ η ∈ T, η ^ e + mapIntegers ψ (grι hζ' ((listed.getD j []).headD [])) = 0 := by
    intro η hη
    have h := hT η hη
    rw [eval₂_monicPoly, polyOK_length hokj, evalL_binomial _ _ hnej
      (fun b hb => by rw [grι, evalR_eq_zero_of_all_zero _ b (htl₂ b hb), map_zero]) []] at h
    exact h
  have hroott : (rootInt hx) ^ e + mapIntegers ψ
      (evalR (fun n : ℕ => ((n : ℕ) : ↥(MassFormula.integers ℚ_[p]⟮ζ'⟯))) z'
        ((listed.getD t []).headD [])) = 0 := by
    have h := eval₂_rootInt hx
    rw [eval₂_monicPoly, polyOK_length hokt, evalL_binomial _ _ hnet
      (fun b hb => by rw [grι, evalR_eq_zero_of_all_zero _ b (htl₁ b hb), map_zero]) []] at h
    rw [hval]
    exact h
  have hη1 : ∀ η ∈ T, addVal ↥(MassFormula.integers (relField ζ x)) η = 1 := fun η hη =>
    addVal_root_eq_one hs' hokj (by rw [aeval_def]; exact hT η hη)
  -- the image of `z'` is a root of `ν`
  have hzB : mapIntegers ψ z' ^ nuR.length +
      evalR (fun n : ℕ => ((n : ℕ) : ↥(MassFormula.integers (relField ζ x)))) (mapIntegers ψ z')
        nuR = 0 := by
    have hz : mapIntegers ψ z' = toIntegers ζ x (zetaInt hζ) := intVal_injective hgz
    have h := congrArg (toIntegers ζ x) (zetaInt_root hζ)
    rw [map_add, map_pow, map_zero, map_evalR] at h
    rw [hz]
    simpa only [map_natCast] using h
  -- the characters agree
  have hcond := eqMod_chi_of_roots hI hc hs' hcard (zetaInt_root hζ') hzB hsok hsz h₁ h₂ hl₁ hl₂
    hπ1 (hη1 η₀ hη₀) hroott (hrootj η₀ hη₀) N hN
  refine le_trans ?_ (le_of_eq (ite_eq_left (And.intro hj hcond)).symm)
  -- at most `gcd(e, q - 1)` roots
  have heu : IsUnit ((e : ℕ) : ↥(MassFormula.integers (relField ζ x))) := by
    by_contra hnu'
    have hcop : IsCoprime ((e : ℤ)) (p : ℤ) :=
      Nat.isCoprime_iff_coprime.2 ((Nat.Prime.coprime_iff_not_dvd hp).2 hep).symm
    obtain ⟨a, b, hab⟩ := hcop.map (Int.castRingHom ↥(MassFormula.integers (relField ζ x)))
    have hpm : ((p : ℕ) : ↥(MassFormula.integers (relField ζ x))) ∈
        IsLocalRing.maximalIdeal ↥(MassFormula.integers (relField ζ x)) := by
      rw [← not_not (a := _ ∈ _), notMem_maximalIdeal, ← addVal_eq_zero_iff, hs'.addVal_p]
      exact_mod_cast he.ne'
    have h1 : (1 : ↥(MassFormula.integers (relField ζ x))) ∈
        IsLocalRing.maximalIdeal ↥(MassFormula.integers (relField ζ x)) := by
      rw [← hab]
      refine Ideal.add_mem _ (Ideal.mul_mem_left _ _ ?_) (Ideal.mul_mem_left _ _ ?_)
      · simpa using hnu'
      · simpa using hpm
    exact (Ideal.ne_top_iff_one _).1 (IsLocalRing.maximalIdeal.isMaximal _).ne_top h1
  have hv : -mapIntegers ψ (grι hζ' ((listed.getD j []).headD [])) ≠ 0 := by
    intro h0
    have h := eq_neg_of_add_eq_zero_left (hrootj η₀ hη₀)
    rw [h0, pow_eq_zero_iff he.ne'] at h
    have h1 := hη1 η₀ hη₀
    rw [h, addVal_zero] at h1
    exact ENat.top_ne_one h1
  exact card_le_gcd_of_pow_eq hcard (pow_pos hp.pos _) heu hv T fun η hη =>
    ⟨eq_neg_of_add_eq_zero_left (hrootj η hη), hη1 η hη⟩

/-- **The root bounds of the power test.** A list of binomials that passes `tameOK` has root
bounds. -/
theorem classBound_of_tameOK {I : ResImpl τ} {conjs : List (List ℕ)} {ws : List ℕ}
    (hI : I.Sound p nuR) (hirr : Irreducible (nuBar p nuR))
    (hconj : conjOK p c nuR conjs = true)
    (hclass : classOK (grBase p c nuR) (p ^ nuR.length) nuR.length c e listed ws = true)
    (htame : tameOK I p c e nuR conjs listed ws = true) : ClassBound p c nuR conjs listed ws := by
  intro t ht
  have hp := (Fact.out : p.Prime)
  have he : 0 < e := lt_of_lt_of_le two_pos (classOK_two_le hclass)
  have hnu := nu_lt_of_conjOK hconj
  have hlisted : ∀ j < listed.length,
      polyOK (grBase p c nuR) c e (listed.getD j []) = true := fun j hj => classOK_polyOK hclass hj
  simp only [tameOK, Bool.and_eq_true, List.all_eq_true, bne_iff_ne, ne_eq,
    List.mem_range] at htame
  obtain ⟨⟨hep, hbin⟩, htar⟩ := htame
  have hep' : ¬ p ∣ e := fun h => hep (Nat.mod_eq_zero_of_dvd h)
  have hbin' : ∀ j < listed.length, binomialOK p (listed.getD j []) = true := fun j hj => by
    rw [getD_of_lt _ _ hj]
    exact hbin _ (List.getElem_mem _)
  have hchis : ∀ j < listed.length, (listed.map (chiCode I p
      ((p ^ nuR.length - 1) / Nat.gcd e (p ^ nuR.length - 1)))).getD j [] =
      chiCode I p ((p ^ nuR.length - 1) / Nat.gcd e (p ^ nuR.length - 1))
        (listed.getD j []) := fun j hj => by
    rw [getD_of_lt _ _ (by simpa using hj), List.getElem_map, getD_of_lt _ _ hj]
  have h := htar t ht
  simp only [tameTarget, Bool.and_eq_true, List.all_eq_true, List.mem_range, List.length_map,
    Bool.or_eq_true, beq_iff_eq, List.mem_map, forall_exists_index, and_imp,
    forall_apply_eq_imp_iff₂, Bool.not_eq_eq_eq_not, Bool.not_true, Nat.ble_eq, hchis t ht] at h
  obtain ⟨hw, hne⟩ := h
  refine ⟨conjs.map fun s j =>
      if j < listed.length ∧ (grBase p c nuR).eqMod 1
          (twist (grBase p c nuR).ops s (chiCode I p
            ((p ^ nuR.length - 1) / Nat.gcd e (p ^ nuR.length - 1)) (listed.getD t [])))
          (chiCode I p ((p ^ nuR.length - 1) / Nat.gcd e (p ^ nuR.length - 1))
            (listed.getD j [])) = true
      then Nat.gcd e (p ^ nuR.length - 1) else 0,
    List.forall₂_map_right_iff.2 (List.forall₂_same.2 fun s _ =>
      twistBound_tame hI he hep' hnu hirr hlisted hbin' ht s _ rfl), ?_, ?_⟩
  · intro N hN j hjt
    obtain ⟨s, hs, rfl⟩ := List.mem_map.1 hN
    refine ite_eq_right ?_
    rintro ⟨hj, heq⟩
    rcases hne j hj with h1 | h1
    · exact hjt h1
    · have := h1 s hs
      rw [hchis j hj, heq] at this
      exact absurd this (by simp)
  · rw [List.map_map]
    have hfun : ((fun N : ℕ → ℕ => N t) ∘ fun s j =>
        if j < listed.length ∧ (grBase p c nuR).eqMod 1
            (twist (grBase p c nuR).ops s (chiCode I p
              ((p ^ nuR.length - 1) / Nat.gcd e (p ^ nuR.length - 1)) (listed.getD t [])))
            (chiCode I p ((p ^ nuR.length - 1) / Nat.gcd e (p ^ nuR.length - 1))
              (listed.getD j [])) = true
        then Nat.gcd e (p ^ nuR.length - 1) else 0) =
        fun s => if (grBase p c nuR).eqMod 1
            (twist (grBase p c nuR).ops s (chiCode I p
              ((p ^ nuR.length - 1) / Nat.gcd e (p ^ nuR.length - 1)) (listed.getD t [])))
            (chiCode I p ((p ^ nuR.length - 1) / Nat.gcd e (p ^ nuR.length - 1))
              (listed.getD t [])) = true
          then Nat.gcd e (p ^ nuR.length - 1) else 0 := by
      funext s
      simp [ht]
    rw [hfun, sum_map_ite]
    refine le_trans (le_of_eq ?_) hw
    rw [List.filter_map, List.length_map]
    rfl

/-- The root bounds of the power test, with the residue field on packed numbers. -/
theorem classBound_of_tameOK_packed {conjs : List (List ℕ)} {ws : List ℕ}
    (hirr : Irreducible (nuBar p nuR)) (hconj : conjOK p c nuR conjs = true)
    (hclass : classOK (grBase p c nuR) (p ^ nuR.length) nuR.length c e listed ws = true)
    (htame : tameOK (packedRes p nuR) p c e nuR conjs listed ws = true) :
    ClassBound p c nuR conjs listed ws :=
  classBound_of_tameOK (packedRes_sound (Fact.out : p.Prime).one_lt
    (length_pos_of_irreducible hirr)) hirr hconj hclass htame

end TameBound

end Enumeration

end
