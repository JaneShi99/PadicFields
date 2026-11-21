import Enumeration.Model
import Mathlib.FieldTheory.Finite.Extension
import Mathlib.RingTheory.AdjoinRoot

/-!
# The irreducibility certificate of the unramified base

The base is `ℤ_p[t] / (ν)`, and the checker tests with `irredOK` that `ν` is irreducible modulo
`p` (Rabin's test): in `𝔽_p[t] / (ν)`, `t ^ (p ^ f) = t`, and every proper divisor of `f`
divides some `d < f` for which `t ^ (p ^ d) - t` is invertible, the inverse being given.

* `npow_spec`: the checker's fast power computes the power.
* `ResImpl.Sound`: the specification of an implementation of `𝔽_p[t] / (ν)`; `listRes_sound`:
  the lists of coefficients meet it.
* `irreducible_of_irredOK`: if `irredOK` succeeds on a sound implementation then the monic
  polynomial of degree `f` over `ZMod p` with the coefficients `nuR` is irreducible.

In the proof the implementation's arithmetic is interpreted in the field `𝔽_p[X] / (g)` for an
irreducible factor `g` of `ν`: there `x ^ (p ^ f) = x`, so `deg g ∣ f`; and if `deg g < f` then
`x ^ (p ^ d) - x`, for a `d` of the test that `deg g` divides, would be both zero and
invertible.
-/

open Polynomial

namespace Enumeration

/-! ### Fast powers -/

section Npow

variable {σ : Type} {S : Type*} [CommRing S] {R : Ops σ} {ok : σ → Prop} {ι : σ → S}
  (hR : R.Sem ok ι)

include hR

theorem npowAux_spec : ∀ (fuel : ℕ) {b acc : σ} (n : ℕ), ok b → ok acc → n ≤ fuel →
    ok (npowAux R fuel b n acc) ∧ ι (npowAux R fuel b n acc) = ι acc * ι b ^ n
  | 0, b, acc, n, _, hacc, hn => by
    obtain rfl : n = 0 := Nat.le_zero.1 hn
    exact ⟨hacc, by simp [npowAux]⟩
  | fuel + 1, b, acc, n, hb, hacc, hn => by
    by_cases h0 : n = 0
    · subst h0
      exact ⟨by simpa [npowAux] using hacc, by simp [npowAux]⟩
    · have hacc' : ok (if n % 2 = 1 then R.mul acc b else acc) := by
        split_ifs
        · exact hR.ok_mul hacc hb
        · exact hacc
      obtain ⟨h1, h2⟩ := npowAux_spec fuel (n / 2) (hR.ok_mul hb hb) hacc' (by omega)
      have hstep : npowAux R (fuel + 1) b n acc =
          npowAux R fuel (R.mul b b) (n / 2) (if n % 2 = 1 then R.mul acc b else acc) := by
        rw [npowAux, ite_eq_right h0]
      rw [hstep]
      refine ⟨h1, ?_⟩
      rw [h2, hR.map_mul hb hb]
      have hn2 : n = n % 2 + 2 * (n / 2) := (Nat.mod_add_div n 2).symm
      conv_rhs => rw [hn2, pow_add, pow_mul]
      by_cases hodd : n % 2 = 1
      · rw [ite_eq_left hodd, hR.map_mul hacc hb, hodd, pow_one]
        ring
      · have h2' : n % 2 = 0 := by omega
        rw [ite_eq_right hodd, h2', pow_zero]
        ring

/-- The checker's power is the power. -/
theorem npow_spec {a : σ} (ha : ok a) (n : ℕ) :
    ok (npow R a n) ∧ ι (npow R a n) = ι a ^ n := by
  obtain ⟨h1, h2⟩ := npowAux_spec hR n n ha hR.ok_one le_rfl
  exact ⟨h1, by rw [npow, h2, hR.map_one, one_mul]⟩

end Npow

/-- The list of the iterated `p`-th powers. -/
theorem frobList_spec {σ : Type} {S : Type*} [CommRing S] {G : Ops σ} {ok : σ → Prop}
    {ι : σ → S} (hG : G.Sem ok ι) (p : ℕ) : ∀ (n : ℕ) {x : σ}, ok x → ∀ k ≤ n,
      ok ((frobList G p n x).getD k G.zero) ∧ ι ((frobList G p n x).getD k G.zero) = ι x ^ p ^ k
  | 0, x, hx, k, hk => by
    obtain rfl : k = 0 := Nat.le_zero.1 hk
    exact ⟨by simpa [frobList] using hx, by simp [frobList]⟩
  | n + 1, x, hx, 0, _ => ⟨by simpa [frobList] using hx, by simp [frobList]⟩
  | n + 1, x, hx, k + 1, hk => by
    obtain ⟨h1, h2⟩ := npow_spec hG hx p
    obtain ⟨h3, h4⟩ := frobList_spec hG p n h1 k (Nat.le_of_succ_le_succ hk)
    refine ⟨by simpa [frobList] using h3, ?_⟩
    have : (frobList G p (n + 1) x).getD (k + 1) G.zero =
        (frobList G p n (npow G x p)).getD k G.zero := by
      simp [frobList]
    rw [this, h4, h2, ← pow_mul, pow_succ']

/-! ### Implementations of the residue field -/

section Impl

variable {τ : Type}

/-- Reducing the coefficients modulo `M` does not change the value where `M = 0`. -/
theorem evalR_map_mod {S : Type*} [CommRing S] {M : ℕ} (hM : (M : S) = 0) (r : S) :
    ∀ l : List ℕ, evalR (fun n : ℕ => (n : S)) r (l.map (· % M)) =
      evalR (fun n : ℕ => (n : S)) r l
  | [] => rfl
  | a :: l => by simp [evalR_map_mod hM r l, cast_mod hM]

/-- **The specification of an implementation of `𝔽_p[t] / (ν)`.** There is a set of valid codes,
containing the codes of all lists of `f` numbers, such that the list of a valid code has `f`
entries below `p`, and, in every ring `S` with `p = 0` and with a root `s` of `ν`, the
operations are those of `S` on the values `∑ aⱼ s ^ j` of the lists. -/
def ResImpl.Sound (I : ResImpl τ) (p : ℕ) (nuR : List ℕ) : Prop :=
  ∃ ok : τ → Prop,
    (∀ l : List ℕ, l.length = nuR.length → ok (I.ofList l)) ∧
    (∀ x, ok x → (I.toList x).length = nuR.length ∧ ∀ a ∈ I.toList x, a < p) ∧
    ∀ (S : Type) [CommRing S] (s : S), (p : S) = 0 →
      s ^ nuR.length + evalR (fun n : ℕ => (n : S)) s nuR = 0 →
      I.ops.Sem ok (fun x => evalR (fun n : ℕ => (n : S)) s (I.toList x)) ∧
      ∀ l : List ℕ, l.length = nuR.length →
        evalR (fun n : ℕ => (n : S)) s (I.toList (I.ofList l)) =
          evalR (fun n : ℕ => (n : S)) s l

/-- The implementation by lists of coefficients meets the specification. -/
theorem listRes_sound {p : ℕ} {nuR : List ℕ} (hp : 1 < p) (hf : 0 < nuR.length) :
    (listRes p nuR).Sound p nuR := by
  refine ⟨okL (fun a => a < p) nuR.length, fun l hl => ?_, fun x hx => hx, ?_⟩
  · exact ⟨by simp [listRes, hl], fun a ha => by
      obtain ⟨b, -, rfl⟩ := List.mem_map.1 ha
      exact Nat.mod_lt _ (Nat.zero_lt_of_lt hp)⟩
  · intro S _ s hpS hroot
    have hchi : okL (fun a => a < p) nuR.length (nuR.map (· % p)) :=
      ⟨by simp, fun a ha => by
        obtain ⟨b, -, rfl⟩ := List.mem_map.1 ha
        exact Nat.mod_lt _ (Nat.zero_lt_of_lt hp)⟩
    have hroot' : s ^ nuR.length + evalR (fun n : ℕ => (n : S)) s (nuR.map (· % p)) = 0 := by
      rw [evalR_map_mod hpS]
      exact hroot
    exact ⟨Ops.Sem.ext (natOps_sem hpS hp) hchi hroot' hf (by simp),
      fun l _ => evalR_map_mod hpS s l⟩

end Impl

/-! ### Rabin's test -/

section Rabin

variable {p : ℕ} [Fact p.Prime] {τ : Type}

/-- The polynomial over `ZMod p` with the coefficients `nuR` (highest first, without the leading
`1`). -/
noncomputable abbrev nuBar (p : ℕ) (nuR : List ℕ) : (ZMod p)[X] :=
  monicPoly (fun n : ℕ => (n : ZMod p)) nuR.reverse

/-- **Rabin's test.** If the checker's `irredOK` succeeds, on a sound implementation of the
residue field, then `ν` is irreducible modulo `p`. -/
theorem irreducible_of_irredOK {I : ResImpl τ} {nuR : List ℕ} {invs : List (ℕ × List ℕ)}
    (hI : I.Sound p nuR) (h : irredOK I p nuR invs = true) : Irreducible (nuBar p nuR) := by
  have hp := (Fact.out : p.Prime)
  simp only [irredOK, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range,
    Bool.or_eq_true, beq_iff_eq, bne_iff_ne, ne_eq, List.any_eq_true] at h
  obtain ⟨⟨⟨hf1, hfrob⟩, hinvs⟩, hcover⟩ := h
  have hmonic : (nuBar p nuR).Monic := monicPoly_monic _ _
  have hdeg : (nuBar p nuR).natDegree = nuR.length := by
    rw [nuBar, natDegree_monicPoly, List.length_reverse]
  -- an irreducible factor `g`, and the field `𝔽_p[X] / (g)`
  obtain ⟨g, hg, hgdvd⟩ := WfDvdMonoid.exists_irreducible_factor
    (fun hu => by
      have := natDegree_eq_zero_of_isUnit hu
      omega) hmonic.ne_zero
  have : Fact (Irreducible g) := ⟨hg⟩
  set r : AdjoinRoot g := AdjoinRoot.root g with hr
  have hroot_nu : aeval r (nuBar p nuR) = 0 := by
    obtain ⟨q, hq⟩ := hgdvd
    rw [hq, map_mul, AdjoinRoot.aeval_eq, AdjoinRoot.mk_self, zero_mul]
  have hpS : ((p : ℕ) : AdjoinRoot g) = 0 := by
    rw [← map_natCast (algebraMap (ZMod p) (AdjoinRoot g)), ZMod.natCast_self, map_zero]
  have hroot : r ^ nuR.length + evalR (fun n : ℕ => (n : AdjoinRoot g)) r nuR = 0 := by
    have h1 : evalR (fun n : ℕ => (n : AdjoinRoot g)) r nuR =
        evalL (fun n : ℕ => (n : AdjoinRoot g)) r nuR.reverse := by
      rw [← evalR_reverse, List.reverse_reverse]
    rw [h1]
    have := hroot_nu
    rw [nuBar, aeval_monicPoly, List.length_reverse] at this
    simpa using this
  -- the implementation's arithmetic, in `𝔽_p[X] / (g)`
  obtain ⟨ok, hof, -, hsem⟩ := hI
  obtain ⟨hG, hofl⟩ := hsem (AdjoinRoot g) r hpS hroot
  -- the code of `t`
  have hR := natOps_sem hpS hp.one_lt
  have hnuok : okL (fun a => a < p) nuR.length (nuR.map (· % p)) :=
    ⟨by simp, fun a ha => by
      obtain ⟨b, -, rfl⟩ := List.mem_map.1 ha
      exact Nat.mod_lt _ hp.pos⟩
  have hroot' : r ^ nuR.length +
      evalR (fun n : ℕ => (n : AdjoinRoot g)) r (nuR.map (· % p)) = 0 := by
    rw [evalR_map_mod hpS]
    exact hroot
  obtain ⟨htl, htv⟩ := mulX_spec hR hnuok hroot' (okL_oneVec hR hf1)
  rw [evalR_oneVec hR, mul_one] at htv
  have htc : tCode (natOps p) (nuR.map (· % p)) =
      mulX (natOps p) (nuR.map (· % p)) (oneVec (natOps p) nuR.length) := by
    rw [tCode, List.length_map]
  rw [htc] at hfrob hinvs
  set t := I.ofList (mulX (natOps p) (nuR.map (· % p)) (oneVec (natOps p) nuR.length)) with htdef
  have ht1 : ok t := hof _ htl.1
  have ht2 : evalR (fun n : ℕ => (n : AdjoinRoot g)) r (I.toList t) = r := by
    rw [htdef, hofl _ htl.1, htv]
  have hfr := fun k (hk : k ≤ nuR.length) => frobList_spec hG p nuR.length ht1 k hk
  -- `x ^ (p ^ f) = x`, hence `deg g ∣ f`
  have hpow : r ^ p ^ nuR.length = r := by
    obtain ⟨h1, h2⟩ := hfr nuR.length le_rfl
    have h3 := hG.eq_zero (hG.ok_sub h1 ht1) hfrob
    rw [hG.map_sub h1 ht1, h2, ht2, sub_eq_zero] at h3
    exact h3
  have hdf : g.natDegree ∣ nuR.length := by
    rw [hg.natDegree_dvd_iff_dvd_X_pow_card_pow_sub_X, Nat.card_zmod, ← AdjoinRoot.mk_eq_zero,
      map_sub, map_pow, AdjoinRoot.mk_X, hpow, sub_self]
  have hgpos : 0 < g.natDegree := hg.natDegree_pos
  -- `deg g = f`: otherwise some `x ^ (p ^ d) - x` with `deg g ∣ d` is zero and invertible
  have hgf : g.natDegree = nuR.length := by
    by_contra hne
    have hlt : g.natDegree < nuR.length := lt_of_le_of_ne (Nat.le_of_dvd hf1 hdf) hne
    rcases hcover g.natDegree hlt with (h0 | h0) | ⟨⟨d, v⟩, hmem, hd⟩
    · omega
    · exact h0 (Nat.mod_eq_zero_of_dvd hdf)
    · have hinv := hinvs _ hmem
      simp only [invOK, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hinv
      obtain ⟨⟨hdlt, hvlen⟩, hzero⟩ := hinv
      have hself : r ^ p ^ d = r := by
        have h1 : g ∣ X ^ (Nat.card (ZMod p)) ^ d - X :=
          hg.natDegree_dvd_iff_dvd_X_pow_card_pow_sub_X.1 (Nat.dvd_of_mod_eq_zero hd)
        rw [Nat.card_zmod, ← AdjoinRoot.mk_eq_zero, map_sub, map_pow, AdjoinRoot.mk_X,
          sub_eq_zero] at h1
        exact h1
      obtain ⟨h1, h2⟩ := hfr d hdlt.le
      have hu1 := hG.ok_sub h1 ht1
      have hv1 : ok (I.ofList v) := hof _ hvlen
      have h5 := hG.eq_zero (hG.ok_sub (hG.ok_mul hu1 hv1) hG.ok_one) hzero
      rw [hG.map_sub (hG.ok_mul hu1 hv1) hG.ok_one, hG.map_mul hu1 hv1, hG.map_sub h1 ht1, h2,
        ht2, hself, sub_self, zero_mul, hG.map_one, zero_sub, neg_eq_zero] at h5
      exact one_ne_zero h5
  -- so `ν = g`, up to a unit
  obtain ⟨q, hq⟩ := hgdvd
  have hq0 : q ≠ 0 := fun h0 => hmonic.ne_zero (by rw [hq, h0, mul_zero])
  have hqdeg : q.natDegree = 0 := by
    have := congrArg natDegree hq
    rw [natDegree_mul hg.ne_zero hq0, hdeg, hgf] at this
    omega
  have hqu : IsUnit q := by
    rw [eq_C_of_natDegree_eq_zero hqdeg]
    exact isUnit_C.2 (isUnit_iff_ne_zero.2 fun h0 => hq0 (by
      rw [eq_C_of_natDegree_eq_zero hqdeg, h0, C_0]))
  rw [hq]
  exact (irreducible_mul_isUnit hqu).2 hg

end Rabin

end Enumeration
