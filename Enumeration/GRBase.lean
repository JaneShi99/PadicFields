import Enumeration.Irreducible
import Enumeration.NatBase
import Mathlib.Algebra.CharP.Quotient
import Mathlib.Algebra.Polynomial.Degree.Lemmas

/-!
# The unramified base: lists as codes

Let `A` be a discrete valuation ring, `p` a prime number that is not a unit of `A`, and `ζ ∈ A` a
root of a monic polynomial `ν` of degree `f` with natural coefficients that is irreducible
modulo `p`.

* `dvd_of_pow_dvd_evalR`: the powers `1, ζ, …, ζ ^ (f - 1)` are linearly independent modulo every
  power of `p`: if `p ^ k ∣ ∑ xⱼ ζ ^ j` with integers `xⱼ`, then `p ^ k ∣ xⱼ` for all `j`.

If moreover `A / p` has `p ^ f` elements, then `p` is a uniformizer of `A` and the classes of the
`ζ ^ j` are a basis of `A / p`; this is used in `Enumeration.GRModel`.
-/

open Polynomial IsDiscreteValuationRing

namespace Enumeration

variable {σ : Type}

/-- The value of a polynomial of a list of codes under a ring homomorphism. -/
theorem eval₂_lowPoly {R T : Type*} [CommRing R] [CommRing T] (ι : σ → R) (g : R →+* T) (s : T) :
    ∀ l : List σ, eval₂ g s (lowPoly ι l) = evalL (fun a => g (ι a)) s l
  | [] => by simp [lowPoly]
  | a :: l => by simp [lowPoly, eval₂_lowPoly ι g s l]

theorem eval₂_monicPoly {R T : Type*} [CommRing R] [CommRing T] (ι : σ → R) (g : R →+* T)
    (s : T) (l : List σ) :
    eval₂ g s (monicPoly ι l) = s ^ l.length + evalL (fun a => g (ι a)) s l := by
  simp [monicPoly, eval₂_lowPoly]

/-- Evaluation of lists commutes with ring homomorphisms. -/
theorem map_evalR {R T : Type*} [CommRing R] [CommRing T] (ι : σ → R) (g : R →+* T) (s : R) :
    ∀ l : List σ, g (evalR ι s l) = evalR (fun a => g (ι a)) (g s) l
  | [] => by simp
  | a :: l => by simp [map_evalR ι g s l]

section Independent

variable {A : Type*} [CommRing A] [IsDomain A] {p : ℕ} [Fact p.Prime] {nuR : List ℕ}
  (hirr : Irreducible (nuBar p nuR)) {ζ : A}
  (hζ : ζ ^ nuR.length + evalR (fun n : ℕ => (n : A)) ζ nuR = 0) (hp : ¬ IsUnit (p : A))

include hirr hζ hp

/-- **Linear independence modulo `p`.** -/
theorem dvd_of_dvd_evalR {l : List ℤ} (hl : l.length = nuR.length)
    (h : (p : A) ∣ evalR (fun x : ℤ => (x : A)) ζ l) : ∀ x ∈ l, (p : ℤ) ∣ x := by
  have hprime := (Fact.out : p.Prime)
  set I : Ideal A := Ideal.span {(p : A)} with hI
  have hne : I ≠ ⊤ := by
    rw [hI, Ne, Ideal.span_singleton_eq_top]
    exact hp
  have : Nontrivial (A ⧸ I) := Ideal.Quotient.nontrivial_iff.2 hne
  have hp0 : ((p : ℕ) : A ⧸ I) = 0 := by
    rw [← map_natCast (Ideal.Quotient.mk I)]
    exact Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton_self _)
  have : CharP (A ⧸ I) p := (CharP.charP_iff_prime_eq_zero hprime).2 hp0
  set g : ZMod p →+* A ⧸ I := ZMod.castHom (dvd_refl p) (A ⧸ I) with hg
  set z : A ⧸ I := Ideal.Quotient.mk I ζ with hz
  -- `ν(z) = 0`
  have hnu : eval₂ g z (nuBar p nuR) = 0 := by
    have h1 := congrArg (Ideal.Quotient.mk I) hζ
    rw [map_add, map_pow, map_evalR, map_zero] at h1
    rw [show nuBar p nuR = monicPoly (fun n : ℕ => (n : ZMod p)) nuR.reverse from rfl,
      eval₂_monicPoly, List.length_reverse, ← evalR_reverse, List.reverse_reverse]
    simpa using h1
  -- the polynomial of `l` vanishes at `z`
  set P : (ZMod p)[X] := lowPoly (fun x : ℤ => (x : ZMod p)) l.reverse with hP
  have hPz : eval₂ g z P = 0 := by
    have h1 : Ideal.Quotient.mk I (evalR (fun x : ℤ => (x : A)) ζ l) = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton.2 h)
    rw [map_evalR] at h1
    rw [hP, eval₂_lowPoly, ← evalR_reverse, List.reverse_reverse]
    simpa using h1
  have hPdeg : P.degree < (nuBar p nuR).degree := by
    have h1 := degree_lowPoly_lt (fun x : ℤ => (x : ZMod p)) l.reverse
    rw [List.length_reverse, hl] at h1
    have h2 : (nuBar p nuR).degree = (nuR.length : ℕ) := by
      rw [show nuBar p nuR = monicPoly (fun n : ℕ => (n : ZMod p)) nuR.reverse from rfl,
        degree_eq_natDegree (monicPoly_monic _ _).ne_zero, natDegree_monicPoly,
        List.length_reverse]
    rw [h2]
    exact h1
  -- so it is zero
  have hP0 : P = 0 := by
    by_contra hne0
    have hnd : ¬ nuBar p nuR ∣ P := fun hd =>
      absurd (degree_le_of_dvd hd hne0) (not_le.2 hPdeg)
    obtain ⟨a, b, hab⟩ := (hirr.coprime_iff_not_dvd).2 hnd
    have h1 := congrArg (eval₂ g z) hab
    rw [eval₂_add, eval₂_mul, eval₂_mul, hnu, hPz, mul_zero, mul_zero, add_zero, eval₂_one] at h1
    exact zero_ne_one h1
  intro x hx
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 (List.mem_reverse.2 hx)
  have hc := congrArg (fun q => q.coeff i) hP0
  simp only [hP, coeff_lowPoly, coeff_zero] at hc
  rw [getD_of_lt _ _ (by simpa using hi), List.getElem_map] at hc
  exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).1 hc

/-- **Linear independence modulo `p ^ k`.** -/
theorem dvd_of_pow_dvd_evalR (hpA : (p : A) ≠ 0) : ∀ (k : ℕ) {l : List ℤ},
    l.length = nuR.length → (p : A) ^ k ∣ evalR (fun x : ℤ => (x : A)) ζ l →
    ∀ x ∈ l, (p : ℤ) ^ k ∣ x
  | 0, _, _, _, _, _ => by simp
  | k + 1, l, hl, h, x, hx => by
    have h1 := dvd_of_dvd_evalR hirr hζ hp hl ((dvd_pow_self _ (Nat.succ_ne_zero k)).trans h)
    -- divide the list by `p`
    have hmap : l = (l.map (· / (p : ℤ))).map ((p : ℤ) * ·) := by
      rw [List.map_map]
      conv_lhs => rw [← List.map_id l]
      exact List.map_congr_left fun y hy => (Int.mul_ediv_cancel' (h1 y hy)).symm
    have hev : ∀ l' : List ℤ, evalR (fun x : ℤ => (x : A)) ζ (l'.map ((p : ℤ) * ·)) =
        (p : A) * evalR (fun x : ℤ => (x : A)) ζ l' := fun l' => by
      induction l' with
      | nil => simp
      | cons a l' ih => simp [ih]; ring
    rw [hmap, hev, pow_succ', mul_dvd_mul_iff_left hpA] at h
    have h2 := dvd_of_pow_dvd_evalR hpA k (by simpa using hl) h (x / (p : ℤ))
      (List.mem_map.2 ⟨x, hx, rfl⟩)
    rw [← Int.mul_ediv_cancel' (h1 x hx), pow_succ']
    exact mul_dvd_mul_left _ h2

end Independent

end Enumeration
