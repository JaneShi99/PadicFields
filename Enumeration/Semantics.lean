import Enumeration.Checker
import Mathlib.RingTheory.DiscreteValuationRing.Basic

/-!
# The meaning of the checker's arithmetic

The checker computes with codes. An *interpretation* of a ring of codes `R : Ops σ` in a
commutative ring `S` is a map `ι : σ → S`, compatible with the operations on the valid codes
(`Ops.Sem R ok ι`). For the natural numbers modulo `M` this is the cast into a ring in which
`M = 0` (`natOps_sem`).

Lists of codes are evaluated at an element `s` of `S` (`evalR`, `evalL`). If `χ(s) = 0`, the
arithmetic of `Enumeration.Checker` on lists of length `e` computes in `S`:

* `Ops.Sem.ext`: the ring of codes `R.ext chiR` (that is `R[X] / (χ)`) is interpreted in `S` by
  evaluation at `s`. This is used twice: for the unramified base `(ℤ / p ^ c)[t] / (ν)`, and for
  the ring of a node;
* `theta_spec`: `θ = s + γ s ^ (m + 1)`;
* `evalIsZero_powers`: a successful `evalIsZero` means `θ ^ e + ∑ χ'_i θ ^ i = 0`;
* `child_spec`: the polynomial returned by `child` vanishes at `s + γ s ^ (m + 1)`;
* `scalePoly_root`: `scalePoly` is `δ ^ e φ(X / δ)`.

In the application `S = B / p ^ c B` for the ring of integers `B`, and `s` is the class of a
uniformizer. No injectivity is used: only the evaluation maps.
-/

namespace Enumeration

variable {σ : Type} {S : Type*} [CommRing S]

/-! ### Interpretations -/

/-- `ι` interprets the valid codes of `R` in the ring `S`, compatibly with the operations. -/
structure Ops.Sem (R : Ops σ) (ok : σ → Prop) (ι : σ → S) : Prop where
  ok_zero : ok R.zero
  ok_one : ok R.one
  ok_add : ∀ {a b}, ok a → ok b → ok (R.add a b)
  ok_sub : ∀ {a b}, ok a → ok b → ok (R.sub a b)
  ok_mul : ∀ {a b}, ok a → ok b → ok (R.mul a b)
  ok_nsmul : ∀ (n : ℕ) {a}, ok a → ok (R.nsmul n a)
  map_zero : ι R.zero = 0
  map_one : ι R.one = 1
  map_add : ∀ {a b}, ok a → ok b → ι (R.add a b) = ι a + ι b
  map_sub : ∀ {a b}, ok a → ok b → ι (R.sub a b) = ι a - ι b
  map_mul : ∀ {a b}, ok a → ok b → ι (R.mul a b) = ι a * ι b
  map_nsmul : ∀ (n : ℕ) {a}, ok a → ι (R.nsmul n a) = n * ι a
  eq_zero : ∀ {a}, ok a → R.isZero a = true → ι a = 0

/-- An interpretation followed by a ring homomorphism is an interpretation. -/
theorem Ops.Sem.map {R : Ops σ} {ok : σ → Prop} {ι : σ → S} (h : R.Sem ok ι) {T : Type*}
    [CommRing T] (g : S →+* T) : R.Sem ok (fun a => g (ι a)) where
  ok_zero := h.ok_zero
  ok_one := h.ok_one
  ok_add := h.ok_add
  ok_sub := h.ok_sub
  ok_mul := h.ok_mul
  ok_nsmul := h.ok_nsmul
  map_zero := by rw [h.map_zero, _root_.map_zero]
  map_one := by rw [h.map_one, _root_.map_one]
  map_add := fun ha hb => by rw [h.map_add ha hb, _root_.map_add]
  map_sub := fun ha hb => by rw [h.map_sub ha hb, _root_.map_sub]
  map_mul := fun ha hb => by rw [h.map_mul ha hb, _root_.map_mul]
  map_nsmul := fun n _ ha => by rw [h.map_nsmul n ha, _root_.map_mul, map_natCast]
  eq_zero := fun ha hz => by rw [h.eq_zero ha hz, _root_.map_zero]

/-- The valid codes may be described by an equivalent predicate. -/
theorem Ops.Sem.of_iff {R : Ops σ} {ok ok' : σ → Prop} {ι : σ → S} (h : R.Sem ok ι)
    (hiff : ∀ a, ok' a ↔ ok a) : R.Sem ok' ι where
  ok_zero := (hiff _).2 h.ok_zero
  ok_one := (hiff _).2 h.ok_one
  ok_add := fun ha hb => (hiff _).2 (h.ok_add ((hiff _).1 ha) ((hiff _).1 hb))
  ok_sub := fun ha hb => (hiff _).2 (h.ok_sub ((hiff _).1 ha) ((hiff _).1 hb))
  ok_mul := fun ha hb => (hiff _).2 (h.ok_mul ((hiff _).1 ha) ((hiff _).1 hb))
  ok_nsmul := fun n _ ha => (hiff _).2 (h.ok_nsmul n ((hiff _).1 ha))
  map_zero := h.map_zero
  map_one := h.map_one
  map_add := fun ha hb => h.map_add ((hiff _).1 ha) ((hiff _).1 hb)
  map_sub := fun ha hb => h.map_sub ((hiff _).1 ha) ((hiff _).1 hb)
  map_mul := fun ha hb => h.map_mul ((hiff _).1 ha) ((hiff _).1 hb)
  map_nsmul := fun n _ ha => h.map_nsmul n ((hiff _).1 ha)
  eq_zero := fun ha hz => h.eq_zero ((hiff _).1 ha) hz

section Nat

variable {M : ℕ} (hM : (M : S) = 0)

include hM

theorem cast_mod (x : ℕ) : ((x % M : ℕ) : S) = x := by
  conv_rhs => rw [← Nat.mod_add_div x M]
  simp [hM]

theorem cast_sub_mod (hM0 : 0 < M) (y : ℕ) : ((M - y % M : ℕ) : S) = -y := by
  rw [Nat.cast_sub (Nat.mod_lt _ hM0).le, hM, cast_mod hM, zero_sub]

/-- The natural numbers below `M` are codes of the elements of a ring in which `M = 0`. -/
theorem natOps_sem (hM1 : 1 < M) : (natOps M).Sem (fun a => a < M) (fun n => ((n : ℕ) : S)) where
  ok_zero := Nat.zero_lt_of_lt hM1
  ok_one := hM1
  ok_add := fun _ _ => Nat.mod_lt _ (Nat.zero_lt_of_lt hM1)
  ok_sub := fun _ _ => Nat.mod_lt _ (Nat.zero_lt_of_lt hM1)
  ok_mul := fun _ _ => Nat.mod_lt _ (Nat.zero_lt_of_lt hM1)
  ok_nsmul := fun _ _ _ => Nat.mod_lt _ (Nat.zero_lt_of_lt hM1)
  map_zero := Nat.cast_zero
  map_one := Nat.cast_one
  map_add := fun _ _ => by simp [natOps, cast_mod hM]
  map_sub := fun {a b} _ _ => by
    simp only [natOps, cast_mod hM, Nat.cast_add, cast_sub_mod hM (Nat.zero_lt_of_lt hM1)]
    ring
  map_mul := fun _ _ => by simp [natOps, cast_mod hM]
  map_nsmul := fun _ _ _ => by simp [natOps, cast_mod hM]
  eq_zero := fun {a} _ h => by
    have : a = 0 := by simpa [natOps] using h
    simp [this]

end Nat

/-! ### Lists of valid codes -/

/-- A list of `e` valid codes. -/
def okL (ok : σ → Prop) (e : ℕ) (l : List σ) : Prop := l.length = e ∧ ∀ a ∈ l, ok a

section OkL

variable {ok : σ → Prop}

theorem okL_nil : okL ok 0 ([] : List σ) := ⟨rfl, by simp⟩

theorem okL_cons {e : ℕ} {a : σ} {l : List σ} : okL ok (e + 1) (a :: l) ↔ ok a ∧ okL ok e l := by
  simp only [okL, List.length_cons, Nat.add_right_cancel_iff, List.mem_cons, forall_eq_or_imp]
  tauto

theorem okL_zero {l : List σ} (h : okL ok 0 l) : l = [] := List.eq_nil_of_length_eq_zero h.1

theorem okL_replicate {a : σ} (h : ok a) (n : ℕ) : okL ok n (List.replicate n a) :=
  ⟨by simp, fun x hx => (List.eq_of_mem_replicate hx) ▸ h⟩

theorem okL_append {l₁ l₂ : List σ} {e₁ e₂ : ℕ} (h₁ : okL ok e₁ l₁) (h₂ : okL ok e₂ l₂) :
    okL ok (e₁ + e₂) (l₁ ++ l₂) :=
  ⟨by simp [h₁.1, h₂.1], fun a ha => (List.mem_append.1 ha).elim (h₁.2 a) (h₂.2 a)⟩

theorem okL_reverse {l : List σ} {e : ℕ} (h : okL ok e l) : okL ok e l.reverse :=
  ⟨by simp [h.1], fun a ha => h.2 a (List.mem_reverse.1 ha)⟩

theorem okL_of_reverse {l : List σ} {e : ℕ} (h : okL ok e l.reverse) : okL ok e l := by
  simpa using okL_reverse h

end OkL

/-! ### Evaluation -/

/-- The value at `s` of a list of codes, highest coefficient first. -/
def evalR (ι : σ → S) (s : S) : List σ → S
  | [] => 0
  | a :: l => ι a * s ^ l.length + evalR ι s l

/-- The value at `s` of a list of codes, lowest coefficient first. -/
def evalL (ι : σ → S) (s : S) : List σ → S
  | [] => 0
  | a :: l => ι a + s * evalL ι s l

section Eval

variable (ι : σ → S) (s : S)

@[simp] theorem evalR_nil : evalR ι s [] = 0 := rfl
@[simp] theorem evalR_cons (a : σ) (l : List σ) :
    evalR ι s (a :: l) = ι a * s ^ l.length + evalR ι s l := rfl
@[simp] theorem evalL_nil : evalL ι s [] = 0 := rfl
@[simp] theorem evalL_cons (a : σ) (l : List σ) :
    evalL ι s (a :: l) = ι a + s * evalL ι s l := rfl

theorem evalR_append (l₁ l₂ : List σ) :
    evalR ι s (l₁ ++ l₂) = evalR ι s l₁ * s ^ l₂.length + evalR ι s l₂ := by
  induction l₁ with
  | nil => simp
  | cons a l ih => simp [ih, pow_add]; ring

theorem evalL_append (l₁ l₂ : List σ) :
    evalL ι s (l₁ ++ l₂) = evalL ι s l₁ + s ^ l₁.length * evalL ι s l₂ := by
  induction l₁ with
  | nil => simp
  | cons a l ih => simp [ih, pow_succ]; ring

theorem evalR_reverse (l : List σ) : evalR ι s l.reverse = evalL ι s l := by
  induction l with
  | nil => simp
  | cons a l ih => simp [evalR_append, ih]; ring

end Eval

/-! ### The linear operations -/

section Linear

variable {R : Ops σ} {ok : σ → Prop} {ι : σ → S} (hR : R.Sem ok ι) (s : S)

include hR

theorem evalR_replicate_zero (n : ℕ) : evalR ι s (List.replicate n R.zero) = 0 := by
  induction n with
  | zero => simp
  | succ n ih => simp [List.replicate_succ, ih, hR.map_zero]

theorem evalR_oneVec (e : ℕ) : evalR ι s (oneVec R e) = 1 := by
  simp [oneVec, evalR_append, evalR_replicate_zero hR, hR.map_one]

theorem okL_oneVec {e : ℕ} (he : 0 < e) : okL ok e (oneVec R e) := by
  have h := okL_append (okL_replicate hR.ok_zero (e - 1))
    (okL_cons.2 ⟨hR.ok_one, okL_nil⟩ : okL ok 1 [R.one])
  rwa [Nat.sub_add_cancel he] at h

theorem evalR_eq_zero_of_all : ∀ {l : List σ} {e : ℕ}, okL ok e l → l.all R.isZero = true →
    evalR ι s l = 0
  | [], _, _, _ => rfl
  | a :: l, e, h, hz => by
    obtain ⟨e, rfl⟩ : ∃ e', e = e' + 1 := ⟨l.length, by simpa using h.1.symm⟩
    rw [okL_cons] at h
    simp only [List.all_cons, Bool.and_eq_true] at hz
    simp [hR.eq_zero h.1 hz.1, evalR_eq_zero_of_all h.2 hz.2]

/-- `subScaled` computes `a - t f`. -/
theorem subScaled_spec {t : σ} (ht : ok t) : ∀ {a f : List σ} {e : ℕ}, okL ok e a → okL ok e f →
    okL ok e (subScaled R t a f) ∧
      evalR ι s (subScaled R t a f) = evalR ι s a - ι t * evalR ι s f
  | [], [], _, ha, _ => ⟨by simpa [subScaled] using ha, by simp [subScaled]⟩
  | [], _ :: _, _, ha, hf => by
    have := ha.1.trans hf.1.symm
    simp at this
  | _ :: _, [], _, ha, hf => by
    have := ha.1.trans hf.1.symm
    simp at this
  | a :: as, f :: fs, e, ha, hf => by
    obtain ⟨e, rfl⟩ : ∃ e', e = e' + 1 := ⟨as.length, by simpa using ha.1.symm⟩
    rw [okL_cons] at ha hf
    obtain ⟨h1, h2⟩ := subScaled_spec ht ha.2 hf.2
    refine ⟨okL_cons.2 ⟨hR.ok_sub ha.1 (hR.ok_mul ht hf.1), h1⟩, ?_⟩
    simp only [subScaled, evalR_cons, h2, hR.map_sub ha.1 (hR.ok_mul ht hf.1), hR.map_mul ht hf.1,
      h1.1, ha.2.1, hf.2.1]
    ring

/-- `addScaled` computes `a + t b`. -/
theorem addScaled_spec {t : σ} (ht : ok t) : ∀ {a b : List σ} {e : ℕ}, okL ok e a → okL ok e b →
    okL ok e (addScaled R t a b) ∧
      evalR ι s (addScaled R t a b) = evalR ι s a + ι t * evalR ι s b
  | [], [], _, ha, _ => ⟨by simpa [addScaled] using ha, by simp [addScaled]⟩
  | [], _ :: _, _, ha, hb => by
    have := ha.1.trans hb.1.symm
    simp at this
  | _ :: _, [], _, ha, hb => by
    have := ha.1.trans hb.1.symm
    simp at this
  | a :: as, b :: bs, e, ha, hb => by
    obtain ⟨e, rfl⟩ : ∃ e', e = e' + 1 := ⟨as.length, by simpa using ha.1.symm⟩
    rw [okL_cons] at ha hb
    obtain ⟨h1, h2⟩ := addScaled_spec ht ha.2 hb.2
    refine ⟨okL_cons.2 ⟨hR.ok_add ha.1 (hR.ok_mul ht hb.1), h1⟩, ?_⟩
    simp only [addScaled, evalR_cons, h2, hR.map_add ha.1 (hR.ok_mul ht hb.1), hR.map_mul ht hb.1,
      h1.1, ha.2.1, hb.2.1]
    ring

/-- A coefficientwise operation that is interpreted by `x, y ↦ α x + β y`. -/
theorem zipWith_spec {g : σ → σ → σ} {α β : S} (hok : ∀ {a b}, ok a → ok b → ok (g a b))
    (hg : ∀ {a b}, ok a → ok b → ι (g a b) = α * ι a + β * ι b) :
    ∀ {a b : List σ} {e : ℕ}, okL ok e a → okL ok e b →
      okL ok e (List.zipWith g a b) ∧
        evalR ι s (List.zipWith g a b) = α * evalR ι s a + β * evalR ι s b
  | [], [], _, ha, _ => ⟨by simpa using ha, by simp⟩
  | [], _ :: _, _, ha, hb => by
    have := ha.1.trans hb.1.symm
    simp at this
  | _ :: _, [], _, ha, hb => by
    have := ha.1.trans hb.1.symm
    simp at this
  | a :: as, b :: bs, e, ha, hb => by
    obtain ⟨e, rfl⟩ : ∃ e', e = e' + 1 := ⟨as.length, by simpa using ha.1.symm⟩
    rw [okL_cons] at ha hb
    obtain ⟨h1, h2⟩ := zipWith_spec hok hg ha.2 hb.2
    refine ⟨okL_cons.2 ⟨hok ha.1 hb.1, h1⟩, ?_⟩
    simp only [List.zipWith_cons_cons, evalR_cons, h2, hg ha.1 hb.1, h1.1, ha.2.1, hb.2.1]
    ring

/-- The multiple by a natural number, coefficientwise. -/
theorem map_nsmul_spec (n : ℕ) : ∀ {a : List σ} {e : ℕ}, okL ok e a →
    okL ok e (a.map (R.nsmul n)) ∧ evalR ι s (a.map (R.nsmul n)) = n * evalR ι s a
  | [], _, ha => ⟨by simpa using ha, by simp⟩
  | x :: l, e, ha => by
    obtain ⟨e, rfl⟩ : ∃ e', e = e' + 1 := ⟨l.length, by simpa using ha.1.symm⟩
    rw [okL_cons] at ha
    obtain ⟨h1, h2⟩ := map_nsmul_spec n ha.2
    refine ⟨okL_cons.2 ⟨hR.ok_nsmul n ha.1, h1⟩, ?_⟩
    simp only [List.map_cons, evalR_cons, List.length_map, hR.map_nsmul n ha.1, h2]
    ring

end Linear

/-! ### Multiplication modulo `χ` -/

section Ring

variable {R : Ops σ} {ok : σ → Prop} {ι : σ → S} (hR : R.Sem ok ι) {e : ℕ} {chiR : List σ}
  (hchi : okL ok e chiR) {s : S} (hroot : s ^ e + evalR ι s chiR = 0)

include hR hchi hroot

theorem mulX_spec {a : List σ} (ha : okL ok e a) :
    okL ok e (mulX R chiR a) ∧ evalR ι s (mulX R chiR a) = s * evalR ι s a := by
  cases a with
  | nil => exact ⟨by simpa [mulX] using ha, by simp [mulX]⟩
  | cons t rest =>
    obtain ⟨e, rfl⟩ : ∃ e', e = e' + 1 := ⟨rest.length, by simpa using ha.1.symm⟩
    rw [okL_cons] at ha
    have h : okL ok (e + 1) (rest ++ [R.zero]) :=
      okL_append ha.2 (okL_cons.2 ⟨hR.ok_zero, okL_nil⟩)
    obtain ⟨h1, h2⟩ := subScaled_spec hR s ha.1 h hchi
    refine ⟨h1, ?_⟩
    have hs : s ^ rest.length * s = -evalR ι s chiR := by
      rw [← pow_succ, ha.2.1]
      exact eq_neg_of_add_eq_zero_left hroot
    rw [mulX, h2, evalR_append]
    simp only [evalR_cons, List.length_cons, List.length_nil, evalR_nil, hR.map_zero, zero_mul,
      add_zero, zero_add, pow_one]
    linear_combination (-(ι t)) * hs

theorem foldl_mul_spec {b : List σ} (hb : okL ok e b) : ∀ (a acc : List σ), (∀ x ∈ a, ok x) →
    okL ok e acc →
    okL ok e (a.foldl (fun acc ai => addScaled R ai (mulX R chiR acc) b) acc) ∧
      evalR ι s (a.foldl (fun acc ai => addScaled R ai (mulX R chiR acc) b) acc) =
        evalR ι s acc * s ^ a.length + evalR ι s a * evalR ι s b
  | [], acc, _, hacc => ⟨hacc, by simp⟩
  | ai :: as, acc, ha, hacc => by
    obtain ⟨h1, h2⟩ := mulX_spec hR hchi hroot hacc
    obtain ⟨h3, h4⟩ := addScaled_spec hR s (ha ai List.mem_cons_self) h1 hb
    obtain ⟨h5, h6⟩ := foldl_mul_spec hb as _ (fun x hx => ha x (List.mem_cons_of_mem _ hx)) h3
    refine ⟨h5, ?_⟩
    rw [List.foldl_cons, h6, h4, h2, evalR_cons, List.length_cons, pow_succ]
    ring

/-- `mul` computes the product modulo `χ`. -/
theorem mul_spec {a b : List σ} (ha : ∀ x ∈ a, ok x) (hb : okL ok e b) :
    okL ok e (mul R chiR a b) ∧ evalR ι s (mul R chiR a b) = evalR ι s a * evalR ι s b := by
  have h0 : okL ok e (List.replicate b.length R.zero) := by
    rw [hb.1]
    exact okL_replicate hR.ok_zero e
  obtain ⟨h1, h2⟩ := foldl_mul_spec hR hchi hroot hb a _ ha h0
  exact ⟨h1, by rw [mul, h2, evalR_replicate_zero hR, zero_mul, zero_add]⟩

theorem mulXPow_spec : ∀ (n : ℕ) {a : List σ}, okL ok e a →
    okL ok e (mulXPow R chiR n a) ∧ evalR ι s (mulXPow R chiR n a) = s ^ n * evalR ι s a
  | 0, _, ha => ⟨ha, by simp [mulXPow]⟩
  | n + 1, a, ha => by
    obtain ⟨h1, h2⟩ := mulX_spec hR hchi hroot ha
    obtain ⟨h3, h4⟩ := mulXPow_spec n h1
    exact ⟨h3, by rw [mulXPow, h4, h2, pow_succ]; ring⟩

/-- **The quotient ring `R[X] / (χ)`**, interpreted by evaluation at a root `s` of `χ`. -/
theorem Ops.Sem.ext (he : 0 < e) (hlen : chiR.length = e) :
    (R.ext chiR).Sem (okL ok e) (evalR ι s) where
  ok_zero := by
    change okL ok e (List.replicate chiR.length R.zero)
    rw [hlen]
    exact okL_replicate hR.ok_zero e
  ok_one := by
    change okL ok e (oneVec R chiR.length)
    rw [hlen]
    exact okL_oneVec hR he
  ok_add := fun ha hb =>
    (zipWith_spec (α := 1) (β := 1) hR s hR.ok_add
      (fun ha hb => by rw [hR.map_add ha hb]; ring) ha hb).1
  ok_sub := fun ha hb =>
    (zipWith_spec (α := 1) (β := -1) hR s hR.ok_sub
      (fun ha hb => by rw [hR.map_sub ha hb]; ring) ha hb).1
  ok_mul := fun ha hb => (mul_spec hR hchi hroot ha.2 hb).1
  ok_nsmul := fun n _ ha => (map_nsmul_spec hR s n ha).1
  map_zero := evalR_replicate_zero hR s _
  map_one := evalR_oneVec hR s _
  map_add := fun ha hb => by
    have := (zipWith_spec (α := 1) (β := 1) hR s hR.ok_add
      (fun ha hb => by rw [hR.map_add ha hb]; ring) ha hb).2
    simpa [Ops.ext] using this
  map_sub := fun ha hb => by
    have := (zipWith_spec (α := 1) (β := -1) hR s hR.ok_sub
      (fun ha hb => by rw [hR.map_sub ha hb]; ring) ha hb).2
    simpa [Ops.ext, sub_eq_add_neg] using this
  map_mul := fun ha hb => (mul_spec hR hchi hroot ha.2 hb).2
  map_nsmul := fun n _ ha => (map_nsmul_spec hR s n ha).2
  eq_zero := fun ha hz => evalR_eq_zero_of_all hR s ha hz

end Ring

/-! ### The polynomial of a child, and of `δ π` -/

section Child

variable {R : Ops σ} {ok : σ → Prop} {ι : σ → S} (hR : R.Sem ok ι) {e : ℕ} {chiR : List σ}
  (hchi : okL ok e chiR) {s : S} (hroot : s ^ e + evalR ι s chiR = 0)

include hR hchi hroot

theorem theta_spec (he : 0 < e) (m : ℕ) {gamma : σ} (hg : ok gamma) :
    okL ok e (theta R e chiR m gamma) ∧
      evalR ι s (theta R e chiR m gamma) = s + ι gamma * s ^ (m + 1) := by
  obtain ⟨h1, h2⟩ := mulX_spec hR hchi hroot (okL_oneVec hR he)
  obtain ⟨h3, h4⟩ := mulXPow_spec hR hchi hroot (m + 1) (okL_oneVec hR he)
  obtain ⟨h5, h6⟩ := addScaled_spec hR s hg h1 h3
  exact ⟨h5, by rw [theta, h6, h2, h4, evalR_oneVec hR]; ring⟩

/-- The linear combination `∑ sᵢ θ ^ i` of the powers computed by `powers`. -/
theorem linComb_powers_spec {th : List σ} (hth : okL ok e th) :
    ∀ (n : ℕ) (ss cur acc : List σ), okL ok (n + 1) ss → okL ok e cur → okL ok e acc →
      okL ok e (linComb R ss (powers R chiR th n cur) acc) ∧
        evalR ι s (linComb R ss (powers R chiR th n cur) acc) =
          evalR ι s acc + evalR ι s cur * evalL ι (evalR ι s th) ss
  | _, [], _, _, hss, _, _ => by simp [okL] at hss
  | 0, [s₀], cur, acc, hss, hcur, hacc => by
    obtain ⟨h1, h2⟩ := addScaled_spec hR s (hss.2 s₀ List.mem_cons_self) hacc hcur
    refine ⟨by simpa [powers, linComb] using h1, ?_⟩
    simp only [powers, linComb, evalL_cons, evalL_nil, mul_zero, add_zero, h2]
    ring
  | 0, _ :: _ :: _, _, _, hss, _, _ => by simp [okL] at hss
  | n + 1, s₀ :: ss, cur, acc, hss, hcur, hacc => by
    rw [okL_cons] at hss
    obtain ⟨h1, h2⟩ := addScaled_spec hR s hss.1 hacc hcur
    obtain ⟨h3, h4⟩ := mul_spec hR hchi hroot hcur.2 hth
    obtain ⟨h5, h6⟩ := linComb_powers_spec hth n ss _ _ hss.2 h3 h1
    refine ⟨by simpa [powers, linComb] using h5, ?_⟩
    simp only [powers, linComb, evalL_cons, h6, h2, h4]
    ring

/-- A successful `evalIsZero` on the powers of `θ` means that `χ'(θ) = 0`. -/
theorem evalIsZero_powers (he : 0 < e) {th chi' : List σ} (hth : okL ok e th)
    (hchi' : okL ok e chi')
    (h : evalIsZero R chi' (powers R chiR th e (oneVec R e)) = true) :
    evalR ι s th ^ e + evalL ι (evalR ι s th) chi' = 0 := by
  have hss : okL ok (e + 1) (chi' ++ [R.one]) :=
    okL_append hchi' (okL_cons.2 ⟨hR.ok_one, okL_nil⟩)
  have hacc : okL ok e (List.replicate chi'.length R.zero) := by
    rw [hchi'.1]
    exact okL_replicate hR.ok_zero e
  obtain ⟨h1, h2⟩ := linComb_powers_spec hR hchi hroot hth e _ _ _ hss (okL_oneVec hR he) hacc
  have h0 := evalR_eq_zero_of_all hR s h1 h
  rw [h2, evalR_replicate_zero hR, evalR_oneVec hR, evalL_append, hchi'.1] at h0
  simpa [add_comm, hR.map_one] using h0

end Child

section Scale

variable {R : Ops σ} {ok : σ → Prop} {ι : σ → S} (hR : R.Sem ok ι)

include hR

theorem pw_spec {delta : σ} (hd : ok delta) : ∀ n : ℕ,
    ok (pw R delta n) ∧ ι (pw R delta n) = ι delta ^ n
  | 0 => ⟨hR.ok_one, by simp [pw, hR.map_one]⟩
  | n + 1 => by
    obtain ⟨h1, h2⟩ := pw_spec hd n
    exact ⟨hR.ok_mul h1 hd, by rw [pw, hR.map_mul h1 hd, h2, pow_succ]⟩

/-- `scalePoly` multiplies the value at `δ s` by the right power of `δ`. -/
theorem scalePoly_spec (s : S) (e : ℕ) {delta : σ} (hd : ok delta) :
    ∀ (i : ℕ) (phi : List σ) (n : ℕ), okL ok n phi → i + n = e →
      okL ok n (scalePoly R e delta i phi) ∧
        evalL ι (ι delta * s) (scalePoly R e delta i phi) = ι delta ^ (e - i) * evalL ι s phi
  | _, [], _, h, _ => ⟨by simpa [scalePoly] using h, by simp [scalePoly]⟩
  | i, a :: as, n, h, hn => by
    obtain ⟨n, rfl⟩ : ∃ n', n = n' + 1 := ⟨as.length, by simpa using h.1.symm⟩
    rw [okL_cons] at h
    obtain ⟨h1, h2⟩ := scalePoly_spec s e hd (i + 1) as n h.2 (by omega)
    obtain ⟨h3, h4⟩ := pw_spec hR hd (e - i)
    refine ⟨okL_cons.2 ⟨hR.ok_mul h.1 h3, h1⟩, ?_⟩
    have hpow : e - i = (e - (i + 1)) + 1 := by omega
    simp only [scalePoly, evalL_cons, hR.map_mul h.1 h3, h4, h2]
    rw [hpow, pow_succ]
    ring

/-- The polynomial `δ ^ e φ(X / δ)` vanishes at `δ s` if `φ` vanishes at `s`. -/
theorem scalePoly_root {e : ℕ} {phi : List σ} (hphi : okL ok e phi) {s : S}
    (hroot : s ^ e + evalL ι s phi = 0) {delta : σ} (hd : ok delta) :
    okL ok e (scalePoly R e delta 0 phi) ∧
      (ι delta * s) ^ e + evalL ι (ι delta * s) (scalePoly R e delta 0 phi) = 0 := by
  obtain ⟨h1, h2⟩ := scalePoly_spec hR s e hd 0 phi e hphi (Nat.zero_add e)
  exact ⟨h1, by rw [h2, Nat.sub_zero, mul_pow, ← mul_add, hroot, mul_zero]⟩

end Scale

/-- The polynomial returned by `child` consists of `e` valid codes and vanishes at
`s + γ s ^ (m + 1)`. -/
theorem child_spec {Bs : Base σ} {ι : σ → S} (hR : Bs.ops.Sem (fun a => Bs.ok a = true) ι)
    {e : ℕ} (he : 0 < e) {chi chi' : List σ} (hchi : okL (fun a => Bs.ok a = true) e chi) {s : S}
    (hroot : s ^ e + evalL ι s chi = 0) {c m : ℕ} {gamma : σ} (hg : Bs.ok gamma = true)
    (h : child Bs c e chi m gamma = some chi') :
    okL (fun a => Bs.ok a = true) e chi' ∧
      (s + ι gamma * s ^ (m + 1)) ^ e + evalL ι (s + ι gamma * s ^ (m + 1)) chi' = 0 := by
  unfold child at h
  by_cases hz : Bs.ops.isZero gamma = true
  · obtain rfl : chi = chi' := by simpa [hz] using h
    exact ⟨hchi, by simpa [hR.eq_zero hg hz] using hroot⟩
  · simp only [hz, Bool.false_eq_true, ↓reduceIte, Option.ite_none_right_eq_some,
      Option.some.injEq] at h
    obtain ⟨⟨hlen, hall, hev⟩, rfl⟩ := h
    have hchiR : okL (fun a => Bs.ok a = true) e chi.reverse := okL_reverse hchi
    have hroot' : s ^ e + evalR ι s chi.reverse = 0 := by rwa [evalR_reverse]
    have hok' : okL (fun a => Bs.ok a = true) e
        (findMinpoly Bs.ops Bs.inv c e (powers Bs.ops chi.reverse
          (theta Bs.ops e chi.reverse m gamma) e (oneVec Bs.ops e))) :=
      ⟨hlen, fun a ha => List.all_eq_true.1 hall a ha⟩
    obtain ⟨h1, h2⟩ := theta_spec hR hchiR hroot' he m hg
    have := evalIsZero_powers hR hchiR hroot' he h1 hok' hev
    rw [h2] at this
    exact ⟨hok', this⟩

end Enumeration
