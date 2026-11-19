import Enumeration.GRBase

/-!
# The unramified base is a model of its ring of integers

Let `A` be a discrete valuation ring of characteristic zero, `p` a prime number that is not a
unit of `A`, `ζ ∈ A` a root of a monic polynomial `ν` of degree `f` with natural coefficients
that is irreducible modulo `p`, and assume that `A / p` has `p ^ f` elements. Then

* `irreducible_p_of_card`: `p` is a uniformizer of `A`;
* `grBase_model`: `grBase p c nuR` is a `Base.Model` of `A / p ^ c`, the code `[a_{f-1}, …, a₀]`
  standing for `∑ aⱼ ζ ^ j`.
-/

open Polynomial IsDiscreteValuationRing

namespace Enumeration

/-! ### The codes -/

section Codes

theorem foldl_min_le (g : ℕ → ℕ) : ∀ (l : List ℕ) (acc : ℕ),
    l.foldl (fun acc x => min acc (g x)) acc ≤ acc
  | [], _ => le_rfl
  | _ :: l, acc => (foldl_min_le g l _).trans (min_le_left _ _)

theorem foldl_min_le_mem (g : ℕ → ℕ) : ∀ (l : List ℕ) (acc : ℕ) {x : ℕ}, x ∈ l →
    l.foldl (fun acc x => min acc (g x)) acc ≤ g x
  | y :: l, acc, x, hx => by
    rcases List.mem_cons.1 hx with rfl | hx
    · exact (foldl_min_le g l _).trans (min_le_right _ _)
    · exact foldl_min_le_mem g l _ hx

theorem foldl_min_eq (g : ℕ → ℕ) : ∀ (l : List ℕ) (acc : ℕ),
    l.foldl (fun acc x => min acc (g x)) acc = acc ∨
      ∃ x ∈ l, l.foldl (fun acc x => min acc (g x)) acc = g x
  | [], _ => Or.inl rfl
  | y :: l, acc => by
    rcases foldl_min_eq g l (min acc (g y)) with h | ⟨x, hx, h⟩
    · rcases min_choice acc (g y) with h' | h'
      · exact Or.inl (by rw [List.foldl_cons, h, h'])
      · exact Or.inr ⟨y, List.mem_cons_self, by rw [List.foldl_cons, h, h']⟩
    · exact Or.inr ⟨x, List.mem_cons_of_mem _ hx, h⟩

variable {p c : ℕ} {nuR : List ℕ}

theorem grBase_ok_iff {a : List ℕ} :
    (grBase p c nuR).ok a = true ↔ okL (fun x => x < p ^ c) nuR.length a := by
  simp [grBase, okL, List.all_eq_true]

theorem grBase_zero : (grBase p c nuR).ops.zero = List.replicate nuR.length 0 := rfl

/-- Lists that are congruent modulo `p ^ N` have the same digits below `N`. -/
theorem grDigit_eq {a b : List ℕ} {N k : ℕ} (h : (grBase p c nuR).eqMod N a b = true)
    (hk : k < N) : (grBase p c nuR).digit a k = (grBase p c nuR).digit b k := by
  have key : ∀ (a b : List ℕ) (acc : ℕ), a.length = b.length →
      (List.zipWith (fun x y => x % p ^ N == y % p ^ N) a b).all id = true →
      a.foldl (fun acc x => acc * p + x / p ^ k % p) acc =
        b.foldl (fun acc x => acc * p + x / p ^ k % p) acc := by
    intro a
    induction a with
    | nil =>
      intro b acc hl _
      obtain rfl : b = [] := List.eq_nil_of_length_eq_zero (by simpa using hl.symm)
      rfl
    | cons x a ih =>
      intro b acc hl hall
      cases b with
      | nil => simp at hl
      | cons y b =>
        simp only [List.zipWith_cons_cons, List.all_cons, id, Bool.and_eq_true, beq_iff_eq] at hall
        rw [List.foldl_cons, List.foldl_cons, natDigit_eq hall.1 hk]
        exact ih b _ (by simpa using hl) hall.2
  simp only [grBase, Bool.and_eq_true, beq_iff_eq] at h
  exact key a b 0 h.1 h.2

theorem mem_digitLists : ∀ {f : ℕ} {l : List ℕ}, l.length = f → (∀ x ∈ l, x < p) →
    l ∈ digitLists p f
  | 0, l, hl, _ => by
    obtain rfl : l = [] := List.eq_nil_of_length_eq_zero hl
    simp [digitLists]
  | f + 1, [], hl, _ => by simp at hl
  | f + 1, d :: l, hl, h => by
    rw [digitLists, List.mem_flatMap]
    exact ⟨d, List.mem_range.2 (h d List.mem_cons_self), List.mem_map.2
      ⟨l, mem_digitLists (by simpa using hl) fun x hx => h x (List.mem_cons_of_mem _ hx), rfl⟩⟩

theorem of_mem_digitLists : ∀ {f : ℕ} {l : List ℕ}, l ∈ digitLists p f →
    l.length = f ∧ ∀ x ∈ l, x < p
  | 0, l, h => by
    obtain rfl : l = [] := by simpa [digitLists] using h
    simp
  | f + 1, l, h => by
    rw [digitLists, List.mem_flatMap] at h
    obtain ⟨d, hd, hl⟩ := h
    obtain ⟨l', hl', rfl⟩ := List.mem_map.1 hl
    obtain ⟨h1, h2⟩ := of_mem_digitLists hl'
    refine ⟨by simp [h1], fun x hx => ?_⟩
    rcases List.mem_cons.1 hx with rfl | hx
    · exact List.mem_range.1 hd
    · exact h2 x hx

end Codes

/-! ### Values of lists of natural numbers -/

section Values

variable {A : Type*} [CommRing A] (ζ : A)

theorem evalR_natCast_replicate_zero (n : ℕ) :
    evalR (fun n : ℕ => (n : A)) ζ (List.replicate n 0) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [List.replicate_succ, ih]

theorem evalR_intCast_map (l : List ℕ) :
    evalR (fun x : ℤ => (x : A)) ζ (l.map (fun n : ℕ => (n : ℤ))) =
      evalR (fun n : ℕ => (n : A)) ζ l := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [ih]

theorem evalR_zipWith_sub : ∀ (a b : List ℕ), a.length = b.length →
    evalR (fun x : ℤ => (x : A)) ζ (List.zipWith (fun x y : ℕ => (x : ℤ) - y) a b) =
      evalR (fun n : ℕ => (n : A)) ζ a - evalR (fun n : ℕ => (n : A)) ζ b
  | [], [], _ => by simp
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h
  | x :: a, y :: b, h => by
    have h' : a.length = b.length := by simpa using h
    simp only [List.zipWith_cons_cons, evalR_cons, evalR_zipWith_sub a b h', List.length_zipWith,
      h', min_self, Int.cast_sub, Int.cast_natCast]
    ring

theorem dvd_evalR_of_forall_dvd {d : ℕ} : ∀ l : List ℕ, (∀ x ∈ l, d ∣ x) →
    (d : A) ∣ evalR (fun n : ℕ => (n : A)) ζ l
  | [], _ => by simp
  | a :: l, h => by
    rw [evalR_cons]
    exact dvd_add (Dvd.dvd.mul_right (Nat.cast_dvd_cast (h a List.mem_cons_self)) _)
      (dvd_evalR_of_forall_dvd l fun x hx => h x (List.mem_cons_of_mem _ hx))

end Values

/-! ### Lists of digits -/

/-- Lists of digits below `p` whose differences are divisible by `p` are equal. -/
theorem eq_of_zipWith_sub_dvd {p : ℕ} : ∀ (a b : List ℕ), a.length = b.length →
    (∀ x ∈ a, x < p) → (∀ y ∈ b, y < p) →
    (∀ d ∈ List.zipWith (fun x y : ℕ => (x : ℤ) - y) a b, (p : ℤ) ∣ d) → a = b
  | [], [], _, _, _, _ => rfl
  | [], _ :: _, h, _, _, _ => by simp at h
  | _ :: _, [], h, _, _, _ => by simp at h
  | x :: a, y :: b, h, ha, hb, hd => by
    have hx := ha x List.mem_cons_self
    have hy := hb y List.mem_cons_self
    have h1 : ((x : ℤ) - y) = 0 :=
      Int.eq_zero_of_abs_lt_dvd (hd _ (by simp)) (abs_lt.2 ⟨by omega, by omega⟩)
    obtain rfl : x = y := by omega
    rw [eq_of_zipWith_sub_dvd a b (by simpa using h)
      (fun x hx => ha x (List.mem_cons_of_mem _ hx)) (fun y hy => hb y (List.mem_cons_of_mem _ hy))
      fun d hd' => hd d (by simp [hd'])]

/-- Lists whose differences are divisible by `p ^ k` are congruent modulo `p ^ k`. -/
theorem all_zipWith_of_dvd {p k : ℕ} : ∀ (a b : List ℕ), a.length = b.length →
    (∀ d ∈ List.zipWith (fun x y : ℕ => (x : ℤ) - y) a b, (p : ℤ) ^ k ∣ d) →
    (List.zipWith (fun x y => x % p ^ k == y % p ^ k) a b).all id = true
  | [], [], _, _ => rfl
  | [], _ :: _, h, _ => by simp at h
  | _ :: _, [], h, _ => by simp at h
  | x :: a, y :: b, h, hd => by
    have h1 : ((p ^ k : ℕ) : ℤ) ∣ (x : ℤ) - y := by
      push_cast
      exact hd _ (by simp)
    have h2 : x % p ^ k = y % p ^ k := ((Nat.modEq_iff_dvd.2 h1 : y ≡ x [MOD p ^ k])).symm
    simp only [List.zipWith_cons_cons, List.all_cons, id, Bool.and_eq_true, beq_iff_eq]
    exact ⟨h2, all_zipWith_of_dvd a b (by simpa using h) fun d hd' => hd d (by simp [hd'])⟩

/-! ### The model -/

section Model

variable {A : Type*} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A] {p c : ℕ}
  [Fact p.Prime] {nuR : List ℕ} (hirr : Irreducible (nuBar p nuR)) {ζ : A}
  (hζ : ζ ^ nuR.length + evalR (fun n : ℕ => (n : A)) ζ nuR = 0) (hp : ¬ IsUnit (p : A))

include hirr hζ hp

/-- Lists of digits with the same value modulo `p` are equal. -/
theorem digits_eq_of_dvd {a b : List ℕ} (ha : a.length = nuR.length) (hb : b.length = nuR.length)
    (ha' : ∀ x ∈ a, x < p) (hb' : ∀ y ∈ b, y < p)
    (h : (p : A) ∣ evalR (fun n : ℕ => (n : A)) ζ a - evalR (fun n : ℕ => (n : A)) ζ b) :
    a = b := by
  rw [← evalR_zipWith_sub ζ a b (ha.trans hb.symm)] at h
  exact eq_of_zipWith_sub_dvd a b (ha.trans hb.symm) ha' hb'
    (dvd_of_dvd_evalR hirr hζ hp (by simp [ha, hb]) h)

/-- Every element of `A` is congruent modulo `p` to the value of a list of digits. -/
theorem exists_digits (hcard : Nat.card (A ⧸ Ideal.span {(p : A)}) = p ^ nuR.length) (x : A) :
    ∃ γ : List ℕ, γ.length = nuR.length ∧ (∀ d ∈ γ, d < p) ∧
      (p : A) ∣ x - evalR (fun n : ℕ => (n : A)) ζ γ := by
  have hprime := (Fact.out : p.Prime)
  set I : Ideal A := Ideal.span {(p : A)} with hI
  have : Finite (A ⧸ I) := Nat.finite_of_card_ne_zero (by rw [hcard]; exact (pow_pos hprime.pos _).ne')
  let Φ : (Fin nuR.length → Fin p) → A ⧸ I := fun v =>
    Ideal.Quotient.mk I (evalR (fun n : ℕ => (n : A)) ζ (List.ofFn fun j => (v j : ℕ)))
  have hinj : Function.Injective Φ := by
    intro v v' hvv
    have hd : (p : A) ∣ evalR (fun n : ℕ => (n : A)) ζ (List.ofFn fun j => (v j : ℕ)) -
        evalR (fun n : ℕ => (n : A)) ζ (List.ofFn fun j => (v' j : ℕ)) :=
      Ideal.mem_span_singleton.1 (Ideal.Quotient.eq.1 hvv)
    have := digits_eq_of_dvd hirr hζ hp (by simp) (by simp)
      (fun x hx => by
        obtain ⟨j, rfl⟩ := (List.mem_ofFn' _ _).1 hx
        exact (v j).2)
      (fun x hx => by
        obtain ⟨j, rfl⟩ := (List.mem_ofFn' _ _).1 hx
        exact (v' j).2) hd
    funext j
    exact Fin.ext (congrFun (List.ofFn_injective this) j)
  have hbij : Function.Bijective Φ := (Nat.bijective_iff_injective_and_card Φ).2
    ⟨hinj, by rw [hcard, Nat.card_fun, Nat.card_fin, Nat.card_fin]⟩
  obtain ⟨v, hv⟩ := hbij.2 (Ideal.Quotient.mk I x)
  refine ⟨List.ofFn fun j => (v j : ℕ), by simp, fun d hd => ?_, ?_⟩
  · obtain ⟨j, rfl⟩ := (List.mem_ofFn' _ _).1 hd
    exact (v j).2
  · exact Ideal.mem_span_singleton.1 (Ideal.Quotient.eq.1 hv.symm)

/-- An integer combination of the powers of `ζ` that is not divisible by `p` is invertible
modulo `p`. -/
theorem exists_mul_sub_one {l : List ℤ} (hl : l.length = nuR.length)
    (h : ¬ (p : A) ∣ evalR (fun x : ℤ => (x : A)) ζ l) :
    ∃ y : A, (p : A) ∣ y * evalR (fun x : ℤ => (x : A)) ζ l - 1 := by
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
  have hnu : eval₂ g z (nuBar p nuR) = 0 := by
    have h1 := congrArg (Ideal.Quotient.mk I) hζ
    rw [map_add, map_pow, map_evalR, map_zero] at h1
    rw [show nuBar p nuR = monicPoly (fun n : ℕ => (n : ZMod p)) nuR.reverse from rfl,
      eval₂_monicPoly, List.length_reverse, ← evalR_reverse, List.reverse_reverse]
    simpa using h1
  set P : (ZMod p)[X] := lowPoly (fun x : ℤ => (x : ZMod p)) l.reverse with hP
  have hPz : eval₂ g z P = Ideal.Quotient.mk I (evalR (fun x : ℤ => (x : A)) ζ l) := by
    rw [map_evalR, hP, eval₂_lowPoly, ← evalR_reverse, List.reverse_reverse]
    simp [hz]
  have hP0 : P ≠ 0 := fun h0 => h (by
    rw [h0, eval₂_zero] at hPz
    exact Ideal.mem_span_singleton.1 (Ideal.Quotient.eq_zero_iff_mem.1 hPz.symm))
  have hPdeg : P.degree < (nuBar p nuR).degree := by
    have h1 := degree_lowPoly_lt (fun x : ℤ => (x : ZMod p)) l.reverse
    rw [List.length_reverse, hl] at h1
    have h2 : (nuBar p nuR).degree = (nuR.length : ℕ) := by
      rw [show nuBar p nuR = monicPoly (fun n : ℕ => (n : ZMod p)) nuR.reverse from rfl,
        degree_eq_natDegree (monicPoly_monic _ _).ne_zero, natDegree_monicPoly,
        List.length_reverse]
    rw [h2]
    exact h1
  have hnd : ¬ nuBar p nuR ∣ P := fun hd =>
    absurd (degree_le_of_dvd hd hP0) (not_le.2 hPdeg)
  obtain ⟨a, b, hab⟩ := (hirr.coprime_iff_not_dvd).2 hnd
  have h1 := congrArg (eval₂ g z) hab
  rw [eval₂_add, eval₂_mul, eval₂_mul, hnu, mul_zero, zero_add, eval₂_one, hPz] at h1
  obtain ⟨y, hy⟩ := Ideal.Quotient.mk_surjective (eval₂ g z b)
  refine ⟨y, Ideal.mem_span_singleton.1 (Ideal.Quotient.eq_zero_iff_mem.1 ?_)⟩
  rw [map_sub, map_mul, hy, h1, map_one, sub_self]

/-- **`p` is a uniformizer** of `A`, if `A / p` has `p ^ f` elements. -/
theorem irreducible_p_of_card (hcard : Nat.card (A ⧸ Ideal.span {(p : A)}) = p ^ nuR.length) :
    Irreducible (p : A) := by
  set I : Ideal A := Ideal.span {(p : A)} with hI
  have hne : I ≠ ⊤ := by
    rw [hI, Ne, Ideal.span_singleton_eq_top]
    exact hp
  have : Nontrivial (A ⧸ I) := Ideal.Quotient.nontrivial_iff.2 hne
  have hfield : IsField (A ⧸ I) := by
    refine ⟨exists_pair_ne _, mul_comm, fun {y} hy => ?_⟩
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective y
    obtain ⟨γ, hγ, -, hdvd⟩ := exists_digits hirr hζ hp hcard a
    have hmk : Ideal.Quotient.mk I a =
        Ideal.Quotient.mk I (evalR (fun x : ℤ => (x : A)) ζ (γ.map fun n : ℕ => (n : ℤ))) := by
      rw [evalR_intCast_map]
      exact Ideal.Quotient.eq.2 (Ideal.mem_span_singleton.2 hdvd)
    have hnd : ¬ (p : A) ∣ evalR (fun x : ℤ => (x : A)) ζ (γ.map fun n : ℕ => (n : ℤ)) :=
      fun hd => hy (by
        rw [hmk]
        exact Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton.2 hd))
    obtain ⟨y, hy'⟩ := exists_mul_sub_one hirr hζ hp (by simpa using hγ) hnd
    refine ⟨Ideal.Quotient.mk I y, ?_⟩
    rw [hmk, mul_comm, ← map_mul, ← map_one (Ideal.Quotient.mk I)]
    exact Ideal.Quotient.eq.2 (Ideal.mem_span_singleton.2 hy')
  have hmax : I.IsMaximal := Ideal.Quotient.maximal_of_isField I hfield
  exact (irreducible_iff_uniformizer (p : A)).2 (IsLocalRing.eq_maximalIdeal hmax).symm

end Model

/-! ### The assembled model -/

section Assemble

variable {A : Type*} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A] {p c : ℕ}
  [Fact p.Prime] {nuR : List ℕ}

theorem le_addVal_iff_pow_dvd {π : A} (hπ : Irreducible π) (k : ℕ) (x : A) :
    (k : ℕ∞) ≤ addVal A x ↔ π ^ k ∣ x := by
  rw [← addVal_le_iff_dvd, addVal_pow, addVal_uniformizer hπ, nsmul_eq_mul, mul_one]

omit [Fact p.Prime] in
theorem vp_eq_zero_of_not_dvd {x : ℕ} (hp : 1 < p) (hc : 0 < c) (h : ¬ p ∣ x) : vp p c x = 0 := by
  by_contra hne
  exact h (by simpa using (le_vp_iff hp c x 1 hc).1 (Nat.one_le_iff_ne_zero.2 hne))

/-- **The unramified base.** The lists of `f` natural numbers below `p ^ c` are codes of
`A / p ^ c`, the list `[a_{f-1}, …, a₀]` standing for `∑ aⱼ ζ ^ j`. -/
theorem grBase_model (hc : 0 < c) (hnu : ∀ a ∈ nuR, a < p ^ c) (hirr : Irreducible (nuBar p nuR))
    {ζ : A} (hζ : ζ ^ nuR.length + evalR (fun n : ℕ => (n : A)) ζ nuR = 0)
    (hp : ¬ IsUnit (p : A)) (hp0 : (p : A) ≠ 0)
    (hcard : Nat.card (A ⧸ Ideal.span {(p : A)}) = p ^ nuR.length) :
    (grBase p c nuR).Model p c A (evalR (fun n : ℕ => (n : A)) ζ) := by
  have hprime := (Fact.out : p.Prime)
  have hπ := irreducible_p_of_card hirr hζ hp hcard
  have hf : 0 < nuR.length := by
    have := hirr.natDegree_pos
    rwa [show nuBar p nuR = monicPoly (fun n : ℕ => (n : ZMod p)) nuR.reverse from rfl,
      natDegree_monicPoly, List.length_reverse] at this
  have hvdef : ∀ a : List ℕ,
      (grBase p c nuR).vp a = a.foldl (fun acc x => min acc (vp p c x)) c := fun _ => rfl
  have hple : p ≤ p ^ c := Nat.le_self_pow hc.ne' p
  -- valuations of codes
  have hvp_le : ∀ a : List ℕ, ((grBase p c nuR).vp a : ℕ∞) ≤
      addVal A (evalR (fun n : ℕ => (n : A)) ζ a) := fun a => by
    rw [le_addVal_iff_pow_dvd hπ, ← Nat.cast_pow]
    refine dvd_evalR_of_forall_dvd ζ a fun x hx => ?_
    rw [hvdef]
    exact (le_vp_iff hprime.one_lt c x _ (foldl_min_le _ a c)).1 (foldl_min_le_mem _ a c hx)
  have hvp_eq : ∀ {a : List ℕ}, (grBase p c nuR).ok a = true → (grBase p c nuR).vp a < c →
      addVal A (evalR (fun n : ℕ => (n : A)) ζ a) = (grBase p c nuR).vp a := fun {a} ha hlt => by
    refine le_antisymm ?_ (hvp_le a)
    by_contra hgt
    rw [not_le] at hgt
    have h1 : (((grBase p c nuR).vp a + 1 : ℕ) : ℕ∞) ≤
        addVal A (evalR (fun n : ℕ => (n : A)) ζ a) := by
      push_cast
      exact Order.add_one_le_of_lt hgt
    rw [le_addVal_iff_pow_dvd hπ, ← evalR_intCast_map] at h1
    have h2 := dvd_of_pow_dvd_evalR hirr hζ hp hp0 _ (by simpa using (grBase_ok_iff.1 ha).1) h1
    rcases foldl_min_eq (vp p c) a c with h3 | ⟨x, hx, h3⟩
    · rw [hvdef] at hlt
      exact absurd h3 (ne_of_lt hlt)
    · have h4 := h2 (x : ℤ) (List.mem_map.2 ⟨x, hx, rfl⟩)
      have h5 : p ^ ((grBase p c nuR).vp a + 1) ∣ x := by exact_mod_cast h4
      have h6 := (le_vp_iff hprime.one_lt c x _ hlt).2 h5
      rw [hvdef] at h6
      omega
  refine
    { prime := hprime
      irreducible := hπ
      sem := ?_
      map_zero := evalR_natCast_replicate_zero ζ _
      map_one := ?_
      vp_le_c := fun a => foldl_min_le _ a c
      vp_le := fun _ => hvp_le _
      vp_eq := fun ha h => hvp_eq ha h
      eqMod_of_le := ?_
      digit_eq := fun h hk => grDigit_eq h hk
      reps_ok := ?_
      reps_cons := ⟨_, rfl⟩
      reps_unit := ?_
      residue := ?_ }
  · -- the ring operations
    have hM : ((p ^ c : ℕ) : A ⧸ Ideal.span {(p : A) ^ c}) = 0 := by
      rw [← map_natCast (Ideal.Quotient.mk (Ideal.span {(p : A) ^ c})), Nat.cast_pow]
      exact Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton_self _)
    have hR := natOps_sem hM (Nat.one_lt_pow hc.ne' hprime.one_lt)
    have hroot : (Ideal.Quotient.mk (Ideal.span {(p : A) ^ c}) ζ) ^ nuR.length +
        evalR (fun n : ℕ => ((n : ℕ) : A ⧸ Ideal.span {(p : A) ^ c}))
          (Ideal.Quotient.mk (Ideal.span {(p : A) ^ c}) ζ) nuR = 0 := by
      have h1 := congrArg (Ideal.Quotient.mk (Ideal.span {(p : A) ^ c})) hζ
      rw [map_add, map_pow, map_evalR, map_zero] at h1
      simpa using h1
    have h := (hR.ext ⟨rfl, hnu⟩ hroot hf rfl).of_iff
      (ok' := fun a => (grBase p c nuR).ok a = true) (fun a => grBase_ok_iff)
    have hfun : (fun a => Ideal.Quotient.mk (Ideal.span {(p : A) ^ c})
        (evalR (fun n : ℕ => (n : A)) ζ a)) =
        evalR (fun n : ℕ => ((n : ℕ) : A ⧸ Ideal.span {(p : A) ^ c}))
          (Ideal.Quotient.mk (Ideal.span {(p : A) ^ c}) ζ) := by
      funext a
      rw [map_evalR]
      simp
    rw [hfun]
    exact h
  · -- the code of one
    change evalR (fun n : ℕ => (n : A)) ζ (List.replicate (nuR.length - 1) 0 ++ [1]) = 1
    simp [evalR_append, evalR_natCast_replicate_zero]
  · -- congruences
    intro a b k ha hb _ h
    have hlen : a.length = b.length := (grBase_ok_iff.1 ha).1.trans (grBase_ok_iff.1 hb).1.symm
    rw [le_addVal_iff_pow_dvd hπ, ← evalR_zipWith_sub ζ a b hlen] at h
    have h2 := dvd_of_pow_dvd_evalR hirr hζ hp hp0 k
      (by simp [hlen, (grBase_ok_iff.1 hb).1]) h
    change (a.length == b.length &&
      (List.zipWith (fun x y => x % p ^ k == y % p ^ k) a b).all id) = true
    rw [Bool.and_eq_true, beq_iff_eq]
    exact ⟨hlen, all_zipWith_of_dvd a b hlen h2⟩
  · -- the representatives are valid codes
    intro γ hγ
    rw [grBase_ok_iff]
    change γ ∈ List.replicate nuR.length 0 ::
      (digitLists p nuR.length).filter fun l => l.any (· != 0) at hγ
    rcases List.mem_cons.1 hγ with rfl | hγ
    · exact ⟨by simp, fun x hx => by
        rw [List.eq_of_mem_replicate hx]
        exact pow_pos hprime.pos c⟩
    · obtain ⟨h1, h2⟩ := of_mem_digitLists (List.mem_filter.1 hγ).1
      exact ⟨h1, fun x hx => lt_of_lt_of_le (h2 x hx) hple⟩
  · -- the nonzero representatives are units
    intro γ hγ
    change γ ∈ (digitLists p nuR.length).filter fun l => l.any (· != 0) at hγ
    obtain ⟨hmem, hany⟩ := List.mem_filter.1 hγ
    obtain ⟨h1, h2⟩ := of_mem_digitLists hmem
    obtain ⟨x, hx, hx0⟩ : ∃ x ∈ γ, x ≠ 0 := by simpa [List.any_eq_true] using hany
    have hv : (grBase p c nuR).vp γ = 0 := by
      rw [hvdef]
      exact Nat.le_zero.1 ((foldl_min_le_mem (vp p c) γ c hx).trans (le_of_eq
        (vp_eq_zero_of_not_dvd hprime.one_lt hc
          (Nat.not_dvd_of_pos_of_lt (Nat.pos_of_ne_zero hx0) (h2 x hx)))))
    have hok : (grBase p c nuR).ok γ = true :=
      grBase_ok_iff.2 ⟨h1, fun x hx => lt_of_lt_of_le (h2 x hx) hple⟩
    rw [hvp_eq hok (by rw [hv]; exact hc), hv]
    rfl
  · -- the residue classes
    intro x
    obtain ⟨γ, hγ, hγ', hdvd⟩ := exists_digits hirr hζ hp hcard x
    refine ⟨γ, ?_, by
      rw [← Nat.cast_one, le_addVal_iff_pow_dvd hπ, pow_one]
      exact hdvd⟩
    change γ ∈ List.replicate nuR.length 0 ::
      (digitLists p nuR.length).filter fun l => l.any (· != 0)
    by_cases h0 : ∀ d ∈ γ, d = 0
    · exact List.mem_cons.2 (Or.inl (List.eq_replicate_iff.2 ⟨hγ, h0⟩))
    · push_neg at h0
      obtain ⟨d, hd, hd0⟩ := h0
      exact List.mem_cons_of_mem _ (List.mem_filter.2 ⟨mem_digitLists hγ hγ', by
        simpa [List.any_eq_true] using ⟨d, hd, hd0⟩⟩)

end Assemble

end Enumeration
