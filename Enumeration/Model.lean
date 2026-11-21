import Enumeration.Primes
import Enumeration.Semantics
import Enumeration.Spec
import Enumeration.Valuation
import Mathlib.Data.List.GetD
import Mathlib.RingTheory.Ideal.Quotient.Operations

/-!
# The base ring behind the codes, and the setting of the checker

* `monicPoly ι l`: the monic polynomial `X ^ n + ∑_{i < n} ι(lᵢ) Xⁱ` of a list `l` of `n` codes.
* `Base.Model Bs p c A ι`: the codes of `Bs` are codes of the elements of `A / p ^ c`, for a
  discrete valuation ring `A` with uniformizer `p`: the ring operations, the valuation, the
  congruences, the digits and the representatives of the residue classes are what they claim.
* `Setting Bs p c e A B ι`: in addition `B` is a discrete valuation ring, ramified of index `e`
  over `A`, with the same residue classes.

In a setting: `child_inv`, `scale_inv` (the invariant `χ(π') ≡ 0 mod p ^ c` of a node is passed
on), `addVal_root_eq_one` (roots of listed polynomials are uniformizers),
`addVal_derivative_le` (the different exponent), `levelBound_sound` and `agrees_of_root`.
-/

open Polynomial IsDiscreteValuationRing

namespace Enumeration

variable {σ : Type}

/-! ### Polynomials of lists of codes -/

section Poly

variable {R : Type*} [CommRing R] (ι : σ → R)

/-- `∑ ι(lᵢ) Xⁱ` for a list of codes, lowest coefficient first. -/
noncomputable def lowPoly : List σ → R[X]
  | [] => 0
  | a :: l => C (ι a) + X * lowPoly l

/-- The monic polynomial `X ^ n + ∑_{i < n} ι(lᵢ) Xⁱ` of a list of `n` codes. -/
noncomputable def monicPoly (l : List σ) : R[X] := X ^ l.length + lowPoly ι l

theorem coeff_lowPoly : ∀ (l : List σ) (i : ℕ), (lowPoly ι l).coeff i = (l.map ι).getD i 0
  | [], i => by simp [lowPoly]
  | a :: l, 0 => by simp [lowPoly]
  | a :: l, i + 1 => by simp [lowPoly, coeff_lowPoly l i]

theorem degree_lowPoly_lt (l : List σ) : (lowPoly ι l).degree < l.length := by
  rw [degree_lt_iff_coeff_zero]
  intro m hm
  rw [coeff_lowPoly, getD_of_le _ _ (by simpa using hm)]

theorem monicPoly_monic (l : List σ) : (monicPoly ι l).Monic :=
  monic_X_pow_add (degree_lowPoly_lt ι l)

theorem natDegree_monicPoly [Nontrivial R] (l : List σ) :
    (monicPoly ι l).natDegree = l.length := by
  rw [monicPoly, natDegree_add_eq_left_of_degree_lt, natDegree_X_pow]
  rw [degree_X_pow]
  exact degree_lowPoly_lt ι l

/-- The coefficients of `monicPoly`, through codes `z` of zero and `o` of one. -/
theorem coeff_monicPoly {z o : σ} (hz : ι z = 0) (ho : ι o = 1) (l : List σ) (i : ℕ) :
    (monicPoly ι l).coeff i = ι ((l ++ [o]).getD i z) := by
  rw [monicPoly, coeff_add, coeff_X_pow, coeff_lowPoly]
  rcases lt_trichotomy i l.length with h | h | h
  · simp only [h.ne, ↓reduceIte, zero_add]
    rw [List.getD_append _ _ _ _ h, getD_of_lt _ _ h, getD_of_lt _ _ (by simpa using h)]
    simp
  · subst h
    simp only [↓reduceIte]
    rw [getD_of_le _ _ (by simp), List.getD_append_right _ _ _ _ le_rfl]
    simp [ho]
  · simp only [h.ne', ↓reduceIte, zero_add]
    rw [getD_of_le _ _ (by simpa using h.le), getD_of_le _ _ (by simp; omega), hz]

theorem map_evalL {T : Type*} [CommRing T] (g : R →+* T) (s : R) :
    ∀ l : List σ, g (evalL ι s l) = evalL (fun a => g (ι a)) (g s) l
  | [] => by simp
  | a :: l => by simp [map_evalL g s l]

theorem map_lowPoly {T : Type*} [CommRing T] (g : R →+* T) :
    ∀ l : List σ, (lowPoly ι l).map g = lowPoly (fun a => g (ι a)) l
  | [] => by simp [lowPoly]
  | a :: l => by simp [lowPoly, map_lowPoly g l]

theorem map_monicPoly {T : Type*} [CommRing T] (g : R →+* T) (l : List σ) :
    (monicPoly ι l).map g = monicPoly (fun a => g (ι a)) l := by
  simp [monicPoly, map_lowPoly]

end Poly

section Aeval

variable {A B : Type*} [CommRing A] [CommRing B] [Algebra A B] (ι : σ → A)

theorem aeval_lowPoly (b : B) :
    ∀ l : List σ, aeval b (lowPoly ι l) = evalL (fun a => algebraMap A B (ι a)) b l
  | [] => by simp [lowPoly]
  | a :: l => by simp [lowPoly, aeval_lowPoly b l]

theorem aeval_monicPoly (b : B) (l : List σ) :
    aeval b (monicPoly ι l) = b ^ l.length + evalL (fun a => algebraMap A B (ι a)) b l := by
  simp [monicPoly, aeval_lowPoly]

end Aeval

/-! ### Models of a base -/

/-- The codes of `Bs` are codes of the elements of `A / p ^ c`, where `A` is a discrete valuation
ring with uniformizer `p`, and `ι` gives an element of `A` for each code. -/
structure Base.Model (Bs : Base σ) (p c : ℕ) (A : Type*) [CommRing A] [IsDomain A]
    [IsDiscreteValuationRing A] (ι : σ → A) : Prop where
  prime : p.Prime
  irreducible : Irreducible (p : A)
  /-- the ring operations, modulo `p ^ c` -/
  sem : Bs.ops.Sem (fun a => Bs.ok a = true)
    (fun a => Ideal.Quotient.mk (Ideal.span {(p : A) ^ c}) (ι a))
  map_zero : ι Bs.ops.zero = 0
  map_one : ι Bs.ops.one = 1
  vp_le_c : ∀ a, Bs.vp a ≤ c
  vp_le : ∀ {a}, Bs.ok a = true → (Bs.vp a : ℕ∞) ≤ addVal A (ι a)
  vp_eq : ∀ {a}, Bs.ok a = true → Bs.vp a < c → addVal A (ι a) = Bs.vp a
  eqMod_of_le : ∀ {a b} {k : ℕ}, Bs.ok a = true → Bs.ok b = true → k ≤ c →
    (k : ℕ∞) ≤ addVal A (ι a - ι b) → Bs.eqMod k a b = true
  digit_eq : ∀ {a b} {N k : ℕ}, Bs.eqMod N a b = true → k < N → Bs.digit a k = Bs.digit b k
  reps_ok : ∀ γ ∈ Bs.reps, Bs.ok γ = true
  reps_cons : ∃ tl, Bs.reps = Bs.ops.zero :: tl
  reps_unit : ∀ γ ∈ Bs.reps.tail, addVal A (ι γ) = 0
  residue : ∀ x : A, ∃ γ ∈ Bs.reps, 1 ≤ addVal A (x - ι γ)

namespace Base.Model

variable {Bs : Base σ} {p c : ℕ} {A : Type*} [CommRing A] [IsDomain A]
  [IsDiscreteValuationRing A] {ι : σ → A} (hm : Bs.Model p c A ι)

include hm

theorem ok_zero : Bs.ok Bs.ops.zero = true := hm.sem.ok_zero

theorem ok_one : Bs.ok Bs.ops.one = true := hm.sem.ok_one

theorem addVal_pow_p (k : ℕ) : addVal A ((p : A) ^ k) = k := by
  rw [addVal_pow, addVal_uniformizer hm.irreducible, nsmul_eq_mul, mul_one]

theorem le_addVal_of_dvd {x : A} (h : (p : A) ^ c ∣ x) : (c : ℕ∞) ≤ addVal A x := by
  rw [← hm.addVal_pow_p c]
  exact addVal_le_iff_dvd.2 h

/-- The multiple by a natural number, modulo `p ^ c`. -/
theorem nsmul_dvd (n : ℕ) {a : σ} (ha : Bs.ok a = true) :
    (p : A) ^ c ∣ ι (Bs.ops.nsmul n a) - n * ι a := by
  have h := hm.sem.map_nsmul n ha
  rw [← map_natCast (Ideal.Quotient.mk (Ideal.span {(p : A) ^ c})), ← map_mul] at h
  exact Ideal.mem_span_singleton.1 (Ideal.Quotient.eq.1 h)

/-- `vp` bounds the valuation of everything congruent to the code modulo `p ^ c`. -/
theorem vp_le_of_dvd {a : σ} (ha : Bs.ok a = true) {x : A} (h : (p : A) ^ c ∣ ι a - x) :
    (Bs.vp a : ℕ∞) ≤ addVal A x := by
  have hc := hm.le_addVal_of_dvd h
  have h1 : (Bs.vp a : ℕ∞) ≤ addVal A (ι a) := hm.vp_le ha
  have h2 : (Bs.vp a : ℕ∞) ≤ c := by exact_mod_cast hm.vp_le_c a
  have hx : x = ι a - (ι a - x) := by ring
  rw [hx]
  exact (le_min h1 (h2.trans hc)).trans ((addVal A).map_sub _ _)

/-- Below the cap, `vp` is the valuation of everything congruent to the code modulo `p ^ c`. -/
theorem vp_eq_of_dvd {a : σ} (ha : Bs.ok a = true) {x : A} (h : (p : A) ^ c ∣ ι a - x)
    (hlt : Bs.vp a < c) : addVal A x = Bs.vp a := by
  have hc := hm.le_addVal_of_dvd h
  have h1 := hm.vp_eq ha hlt
  have hx : x = ι a + -(ι a - x) := by ring
  rw [hx, (addVal A).map_add_eq_of_lt_left, h1]
  rw [(addVal A).map_neg, h1]
  exact lt_of_lt_of_le (by exact_mod_cast hlt) hc

end Base.Model

/-! ### The setting -/

/-- The situation of the checker: the codes of `Bs` are codes of `A / p ^ c`, `B` is ramified of
index `e` over `A`, and the residue classes of `B` are represented by the representatives of the
base. -/
structure Setting (Bs : Base σ) (p c e : ℕ) (A B : Type*) [CommRing A] [IsDomain A]
    [IsDiscreteValuationRing A] [CommRing B] [IsDomain B] [IsDiscreteValuationRing B]
    [Algebra A B] (ι : σ → A) : Prop where
  model : Bs.Model p c A ι
  ram : IsRamified A B e
  pos : 0 < e
  residue : ∀ b : B, ∃ γ ∈ Bs.reps, 1 ≤ addVal B (b - algebraMap A B (ι γ))

variable {Bs : Base σ} {p c e : ℕ} {A B : Type*} [CommRing A] [IsDomain A]
  [IsDiscreteValuationRing A] [CommRing B] [IsDomain B] [IsDiscreteValuationRing B]
  [Algebra A B] {ι : σ → A}

namespace Setting

variable (hs : Setting Bs p c e A B ι)

include hs

theorem addVal_p : addVal B (p : B) = e := by
  rw [← map_natCast (algebraMap A B), hs.ram, addVal_uniformizer hs.model.irreducible, mul_one]

/-- Membership in `p ^ k B` as a valuation inequality. -/
theorem le_addVal_iff_dvd (k : ℕ) (x : B) :
    ((e * k : ℕ) : ℕ∞) ≤ addVal B x ↔ (p : B) ^ k ∣ x := by
  rw [← addVal_le_iff_dvd, addVal_pow, hs.addVal_p, nsmul_eq_mul, Nat.cast_mul, mul_comm]

/-- The nonzero representatives are units of `B`. -/
theorem addVal_rep {γ : σ} (hγ : γ ∈ Bs.reps.tail) : addVal B (algebraMap A B (ι γ)) = 0 := by
  rw [hs.ram, hs.model.reps_unit γ hγ, mul_zero]

/-- The ring operations of the base, in `B / p ^ c B`. -/
theorem semB : Bs.ops.Sem (fun a => Bs.ok a = true)
    (fun a => Ideal.Quotient.mk (Ideal.span {(p : B) ^ c}) (algebraMap A B (ι a))) := by
  have hle : Ideal.span {(p : A) ^ c} ≤ (Ideal.span {(p : B) ^ c}).comap (algebraMap A B) := by
    rw [Ideal.span_singleton_le_iff_mem, Ideal.mem_comap, map_pow, map_natCast]
    exact Ideal.mem_span_singleton_self _
  have h := hs.model.sem.map (Ideal.quotientMap (Ideal.span {(p : B) ^ c}) (algebraMap A B) hle)
  simpa [Ideal.quotientMap_mk] using h

end Setting

/-! ### The invariant of a node, through the quotient `B / p ^ c B` -/

section Invariant

variable (hs : Setting Bs p c e A B ι)

include hs

/-- The polynomial of a child satisfies the invariant at the child's uniformizer. -/
theorem child_inv {chi chi' : List σ} (hchi : okL (fun a => Bs.ok a = true) e chi) {π' : B}
    (hinv : (p : B) ^ c ∣ π' ^ e + evalL (fun a => algebraMap A B (ι a)) π' chi) {m : ℕ}
    {gamma : σ} (hg : Bs.ok gamma = true) (h : child Bs c e chi m gamma = some chi') :
    okL (fun a => Bs.ok a = true) e chi' ∧ (p : B) ^ c ∣
      (π' + algebraMap A B (ι gamma) * π' ^ (m + 1)) ^ e +
        evalL (fun a => algebraMap A B (ι a)) (π' + algebraMap A B (ι gamma) * π' ^ (m + 1))
          chi' := by
  set I : Ideal B := Ideal.span {(p : B) ^ c} with hI
  have hroot : (Ideal.Quotient.mk I π') ^ e +
      evalL (fun a => Ideal.Quotient.mk I (algebraMap A B (ι a))) (Ideal.Quotient.mk I π') chi =
        0 := by
    rw [← map_evalL, ← map_pow, ← map_add]
    exact Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton.2 hinv)
  obtain ⟨hok', hroot'⟩ := child_spec hs.semB hs.pos hchi hroot hg h
  refine ⟨hok', Ideal.mem_span_singleton.1 (Ideal.Quotient.eq_zero_iff_mem.1 ?_)⟩
  rw [map_add, map_pow, map_evalL, map_add, map_mul, map_pow]
  exact hroot'

/-- The polynomial `δ ^ e φ(X / δ)` satisfies the invariant at `δ π₀` for a root `π₀` of `φ`
modulo `p ^ c`. -/
theorem scale_inv {phi : List σ} (hphi : okL (fun a => Bs.ok a = true) e phi) {π₀ : B}
    (hroot : (p : B) ^ c ∣ π₀ ^ e + evalL (fun a => algebraMap A B (ι a)) π₀ phi) {delta : σ}
    (hd : Bs.ok delta = true) :
    okL (fun a => Bs.ok a = true) e (scalePoly Bs.ops e delta 0 phi) ∧ (p : B) ^ c ∣
      (algebraMap A B (ι delta) * π₀) ^ e +
        evalL (fun a => algebraMap A B (ι a)) (algebraMap A B (ι delta) * π₀)
          (scalePoly Bs.ops e delta 0 phi) := by
  set I : Ideal B := Ideal.span {(p : B) ^ c} with hI
  have hroot' : (Ideal.Quotient.mk I π₀) ^ e +
      evalL (fun a => Ideal.Quotient.mk I (algebraMap A B (ι a))) (Ideal.Quotient.mk I π₀) phi =
        0 := by
    rw [← map_evalL, ← map_pow, ← map_add]
    exact Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton.2 hroot)
  obtain ⟨h1, h2⟩ := scalePoly_root hs.semB hphi hroot' hd
  refine ⟨h1, Ideal.mem_span_singleton.1 (Ideal.Quotient.eq_zero_iff_mem.1 ?_)⟩
  rw [map_add, map_pow, map_evalL, map_mul]
  exact h2

end Invariant

/-! ### What `polyOK` gives -/

theorem polyOK_prec {phi : List σ} (h : polyOK Bs c e phi = true) : 1 < c := by
  simp only [polyOK, Bool.and_eq_true, decide_eq_true_eq] at h
  exact h.1.1.1.1

theorem polyOK_length {phi : List σ} (h : polyOK Bs c e phi = true) : phi.length = e := by
  simp only [polyOK, Bool.and_eq_true, beq_iff_eq] at h
  exact h.1.1.1.2

theorem polyOK_ok {phi : List σ} (h : polyOK Bs c e phi = true) :
    okL (fun a => Bs.ok a = true) e phi := by
  refine ⟨polyOK_length h, fun a ha => ?_⟩
  simp only [polyOK, Bool.and_eq_true, List.all_eq_true] at h
  exact (h.1.1.2 a ha).1

theorem polyOK_vp {phi : List σ} (h : polyOK Bs c e phi = true) {a : σ} (ha : a ∈ phi) :
    1 ≤ Bs.vp a := by
  simp only [polyOK, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
  exact (h.1.1.2 a ha).2

theorem polyOK_head {phi : List σ} (h : polyOK Bs c e phi = true) :
    Bs.vp (phi.headD Bs.ops.zero) = 1 := by
  simp only [polyOK, Bool.and_eq_true, beq_iff_eq] at h
  exact h.1.2

theorem polyOK_discExp {phi : List σ} (h : polyOK Bs c e phi = true) :
    discExp Bs c e phi < e * c := by
  simp only [polyOK, Bool.and_eq_true, decide_eq_true_eq] at h
  exact h.2

end Enumeration
