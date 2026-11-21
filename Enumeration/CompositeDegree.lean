import Enumeration.RelComplete
import Enumeration.PrimeDegree
import Enumeration.Tame

/-!
# All the extensions of a given degree, class by class

The extensions of degree `n` of `ℚ_[p]` fall into the classes of ramification index `e` and
residue degree `f`, for the factorizations `n = e f`. The three kinds of classes are put in the
form of `Enumeration.IsCompleteClass`, each field being given by an `Entry` (an unramified
polynomial `ν` and an Eisenstein polynomial over it, with integer coefficients):

* `isCompleteClass_unram`: `e = 1`, the one field of `ν`, with any polynomial of degree `1` in
  the second place (the LMFDB has `x - p`);
* `isCompleteClass_tot`: `f = 1`, a list accepted by the checker for the base `ℤ_p`, with
  `ν = t + a` and the coefficients read as constants;
* `isCompleteClass_rel`: a list accepted by the checker for the base `ℤ_p[t] / (ν)`, with root
  bounds from any method; `isCompleteClass_tame`: the same for a list of binomials accepted by
  the power test.

The checker works with natural numbers. The lists it accepts are read as integers by
`Entry.ofNat`, and `isGenerated_ofNat_iff` says that this changes nothing.

Then

* `isCompletePair_of_classes`: complete classes for all the factorizations `n = e f` together
  are a complete list of the extensions of degree `n` (`Enumeration.IsCompletePair`).
-/

noncomputable section

open Polynomial ValuativeRel IntermediateField MassFormula GeneralMassFormula

namespace Enumeration

/-! ### Polynomials of lists -/

section Poly

variable {σ τ : Type} {R : Type*} [CommRing R]

theorem eval_monicPoly (ι : σ → R) (s : R) (l : List σ) :
    (monicPoly ι l).eval s = s ^ l.length + evalL ι s l := by
  rw [← eval₂_id, eval₂_monicPoly]
  rfl

theorem lowPoly_map_list (ι : σ → R) (g : τ → σ) :
    ∀ l : List τ, lowPoly ι (l.map g) = lowPoly (fun a => ι (g a)) l
  | [] => rfl
  | a :: l => by simp [lowPoly, lowPoly_map_list ι g l]

theorem monicPoly_map_list (ι : σ → R) (g : τ → σ) (l : List τ) :
    monicPoly ι (l.map g) = monicPoly (fun a => ι (g a)) l := by
  simp [monicPoly, lowPoly_map_list]

theorem evalR_map_list (ι : σ → R) (g : τ → σ) (s : R) :
    ∀ l : List τ, evalR ι s (l.map g) = evalR (fun a => ι (g a)) s l
  | [] => rfl
  | a :: l => by simp [evalR_map_list ι g s l]

end Poly

variable {p : ℕ} [Fact p.Prime]

theorem evalR_natCast_mem (S : IntermediateField ℚ_[p] (SeparableClosure ℚ_[p]))
    {ζ : SeparableClosure ℚ_[p]} (hζ : ζ ∈ S) :
    ∀ a : List ℕ, evalR (fun n : ℕ => (n : SeparableClosure ℚ_[p])) ζ a ∈ S
  | [] => by simp
  | b :: a => by
    rw [evalR_cons]
    exact add_mem (mul_mem (_root_.natCast_mem S b) (pow_mem hζ _)) (evalR_natCast_mem S hζ a)

theorem evalR_intCast_mem (S : IntermediateField ℚ_[p] (SeparableClosure ℚ_[p]))
    {ζ : SeparableClosure ℚ_[p]} (hζ : ζ ∈ S) :
    ∀ a : List ℤ, evalR (fun n : ℤ => (n : SeparableClosure ℚ_[p])) ζ a ∈ S
  | [] => by simp
  | b :: a => by
    rw [evalR_cons]
    exact add_mem (mul_mem (_root_.intCast_mem S b) (pow_mem hζ _)) (evalR_intCast_mem S hζ a)

/-- The value at `ζ` of `ν`, given by natural coefficients. -/
theorem aeval_nuPoly (nuR : List ℕ) (ζ : SeparableClosure ℚ_[p]) :
    aeval ζ (nuPoly p nuR) =
      (monicPoly (fun n : ℕ => (n : SeparableClosure ℚ_[p])) nuR.reverse).eval ζ := by
  rw [aeval_def, ← eval_map, map_monicPoly]
  simp only [map_natCast]

/-! ### Natural coefficients read as integers -/

theorem intCast_natCast_fun :
    (fun n : ℕ => (((n : ℤ) : ℤ) : SeparableClosure ℚ_[p])) =
      fun n : ℕ => (n : SeparableClosure ℚ_[p]) := by
  funext n
  simp

/-- The unramified polynomial of an entry with natural coefficients. -/
theorem monicPoly_intCast_reverse (nu : List ℕ) :
    monicPoly (fun n : ℤ => (n : SeparableClosure ℚ_[p])) (nu.map Nat.cast).reverse =
      monicPoly (fun n : ℕ => (n : SeparableClosure ℚ_[p])) nu.reverse := by
  rw [← List.map_reverse, monicPoly_map_list, intCast_natCast_fun]

/-- **An entry with natural coefficients**: reading them as integers changes nothing. -/
theorem isGenerated_ofNat_iff {nu : List ℕ} {phi : List (List ℕ)}
    {E : IntermediateField ℚ_[p] (SeparableClosure ℚ_[p])} :
    IsGenerated p (Entry.ofNat nu phi) E ↔ ∃ ζ x : SeparableClosure ℚ_[p],
      (monicPoly (fun n : ℕ => (n : SeparableClosure ℚ_[p])) nu.reverse).eval ζ = 0 ∧
      (monicPoly (fun a : List ℕ => evalR (fun n : ℕ => (n : SeparableClosure ℚ_[p])) ζ a)
        phi).eval x = 0 ∧
      E = IntermediateField.adjoin ℚ_[p] {ζ, x} := by
  have hφ : ∀ ζ : SeparableClosure ℚ_[p],
      monicPoly (fun a : List ℤ => evalR (fun n : ℤ => (n : SeparableClosure ℚ_[p])) ζ a)
          (phi.map (List.map Nat.cast)) =
        monicPoly (fun a : List ℕ => evalR (fun n : ℕ => (n : SeparableClosure ℚ_[p])) ζ a)
          phi := fun ζ => by
    rw [monicPoly_map_list]
    congr 1
    funext a
    rw [evalR_map_list, intCast_natCast_fun]
  simp only [IsGenerated, Entry.ofNat, monicPoly_intCast_reverse, hφ]

/-! ### The three kinds of classes -/

section Rel

variable {c e : ℕ} {nuR : List ℕ} {listed : List (List (List ℕ))} {ws : List ℕ}
  {conjs : List (List ℕ)}

/-- What `IsGenerated` says for an Eisenstein polynomial over `ℤ_p[ζ]`. -/
theorem isGenerated_rel_iff {phi : List (List ℕ)}
    {E : IntermediateField ℚ_[p] (SeparableClosure ℚ_[p])} :
    IsGenerated p (Entry.ofNat nuR phi) E ↔ ∃ (ζ x : SeparableClosure ℚ_[p])
      (hζ : aeval ζ (nuPoly p nuR) = 0),
      aeval x (monicPoly (grι hζ) phi) = 0 ∧ E = relField ζ x := by
  rw [isGenerated_ofNat_iff]
  have hφ : ∀ (ζ x : SeparableClosure ℚ_[p]) (hζ : aeval ζ (nuPoly p nuR) = 0),
      aeval x (monicPoly (grι hζ) phi) =
        (monicPoly (fun a : List ℕ => evalR (fun n : ℕ => (n : SeparableClosure ℚ_[p])) ζ a)
          phi).eval x := fun ζ x hζ => by
    rw [aeval_monicPoly_grι, eval_monicPoly]
  have hfield : ∀ ζ x : SeparableClosure ℚ_[p],
      relField ζ x = IntermediateField.adjoin ℚ_[p] {ζ, x} := fun ζ x =>
    (IntermediateField.adjoin_adjoin_left ℚ_[p] {ζ} {x}).trans (by rw [Set.singleton_union])
  constructor
  · rintro ⟨ζ, x, hζ, hx, rfl⟩
    exact ⟨ζ, x, (aeval_nuPoly nuR ζ).trans hζ, (hφ ζ x _).trans hx, (hfield ζ x).symm⟩
  · rintro ⟨ζ, x, hζ, hx, rfl⟩
    exact ⟨ζ, x, (aeval_nuPoly nuR ζ).symm.trans hζ, (hφ ζ x hζ).symm.trans hx, hfield ζ x⟩

/-- **A class with residue degree `f`**, from a list over the base `ℤ_p[t] / (ν)` that passes
`classOK` and has root bounds: from the trees (`classBound_trees`) or from the power test of
the tame classes. -/
theorem isCompleteClass_rel (hirr : Irreducible (nuBar p nuR)) (hconj : conjOK p c nuR conjs = true)
    (hclass : classOK (grBase p c nuR) (p ^ nuR.length) nuR.length c e listed ws = true)
    (hb : ClassBound p c nuR conjs listed ws) :
    IsCompleteClass p e nuR.length (listed.map fun phi => Entry.ofNat nuR phi) := by
  have hget : ∀ t, t < listed.length →
      (listed.map fun phi => Entry.ofNat nuR phi).getD t ([], []) =
        Entry.ofNat nuR (listed.getD t []) := fun t ht => by
    rw [getD_of_lt _ _ (by simpa using ht), List.getElem_map, getD_of_lt _ _ ht]
  constructor
  · intro t ht E hE
    rw [List.length_map] at ht
    rw [hget t ht, isGenerated_rel_iff] at hE
    obtain ⟨ζ, x, hζ, hx, rfl⟩ := hE
    exact (relClass_sound hirr hconj hclass hb ht hζ hx).1
  · intro E hE
    obtain ⟨t, ⟨ht, h⟩, huniq⟩ := relComplete hirr hconj hclass hb E hE
    refine ⟨t, ⟨by simpa using ht, by rw [hget t ht, isGenerated_rel_iff]; exact h⟩, ?_⟩
    rintro s ⟨hs, hgen⟩
    rw [List.length_map] at hs
    rw [hget s hs, isGenerated_rel_iff] at hgen
    exact huniq s ⟨hs, hgen⟩

/-- The root bounds of the trees, from the checker's verdicts. -/
theorem classBound_trees {fuel : ℕ} {trie : Trie (List ℕ)} (hirr : Irreducible (nuBar p nuR))
    (hconj : conjOK p c nuR conjs = true)
    (hclass : classOK (grBase p c nuR) (p ^ nuR.length) nuR.length c e listed ws = true)
    (htrie : trieOK (grBase p c nuR) c e listed trie = true)
    (hcheck : checkTargets (grBase p c nuR) c e fuel (conjs.map (twist (grBase p c nuR).ops))
      trie listed 0 ws = true) : ClassBound p c nuR conjs listed ws :=
  classBound_of_checkTargets hirr hconj hclass htrie hcheck

/-- **A tame class**, from a list of binomials over the base `ℤ_p[t] / (ν)` that passes
`classOK` and the power test `tameOK`, with the residue field on packed numbers. -/
theorem isCompleteClass_tame (hirr : Irreducible (nuBar p nuR))
    (hconj : conjOK p c nuR conjs = true)
    (hclass : classOK (grBase p c nuR) (p ^ nuR.length) nuR.length c e listed ws = true)
    (htame : tameOK (packedRes p nuR) p c e nuR conjs listed ws = true) :
    IsCompleteClass p e nuR.length (listed.map fun phi => Entry.ofNat nuR phi) :=
  isCompleteClass_rel hirr hconj hclass (classBound_of_tameOK_packed hirr hconj hclass htame)

end Rel

section Tot

variable {c n fuel : ℕ} {listed : List (List ℕ)} {ws : List ℕ} {trie : Trie ℕ}

/-- What `IsGenerated` says for `ν = t + a` and a polynomial with constant coefficients. -/
theorem isGenerated_tot_iff (a : ℕ) {phi : List ℕ}
    {E : IntermediateField ℚ_[p] (SeparableClosure ℚ_[p])} :
    IsGenerated p (Entry.ofNat [a] (phi.map fun b => [b])) E ↔ ∃ x : SeparableClosure ℚ_[p],
      aeval x (monicPoly (natι p) phi) = 0 ∧ E = ℚ_[p]⟮x⟯ := by
  rw [isGenerated_ofNat_iff]
  have hφ : ∀ ζ x : SeparableClosure ℚ_[p],
      (monicPoly (fun a : List ℕ => evalR (fun n : ℕ => (n : SeparableClosure ℚ_[p])) ζ a)
        (phi.map fun b => [b])).eval x = aeval x (monicPoly (natι p) phi) := fun ζ x => by
    have h1 : (fun b : ℕ => evalR (fun n : ℕ => (n : SeparableClosure ℚ_[p])) ζ [b]) =
        fun b : ℕ => (b : SeparableClosure ℚ_[p]) := by
      funext b
      simp
    rw [monicPoly_map_list, h1, aeval_def, ← eval_map, map_monicPoly]
    simp only [map_natCast]
  have hfield : ∀ x : SeparableClosure ℚ_[p],
      IntermediateField.adjoin ℚ_[p] {-(a : SeparableClosure ℚ_[p]), x} = ℚ_[p]⟮x⟯ := fun x => by
    refine le_antisymm (IntermediateField.adjoin_le_iff.2 ?_)
      (IntermediateField.adjoin.mono ℚ_[p] _ _ (by simp))
    rintro v (rfl | rfl)
    · exact neg_mem (_root_.natCast_mem _ a)
    · exact mem_adjoin_simple_self ℚ_[p] _
  constructor
  · rintro ⟨ζ, x, hζ, hx, rfl⟩
    have hζa : ζ = -(a : SeparableClosure ℚ_[p]) := by
      rw [eval_monicPoly] at hζ
      simp only [List.reverse_cons, List.reverse_nil, List.nil_append, List.length_cons,
        List.length_nil, zero_add, pow_one, evalL_cons, evalL_nil, mul_zero, add_zero] at hζ
      exact eq_neg_of_add_eq_zero_left hζ
    subst hζa
    exact ⟨x, (hφ _ x).symm.trans hx, hfield x⟩
  · rintro ⟨x, hx, rfl⟩
    refine ⟨-(a : SeparableClosure ℚ_[p]), x, ?_, (hφ _ x).trans hx, (hfield x).symm⟩
    rw [eval_monicPoly]
    simp

/-- **A class with residue degree `1`**, from a list accepted by the checker for the base
`ℤ_p`; the unramified polynomial is `t + a`. -/
theorem isCompleteClass_tot (a : ℕ)
    (hclass : classOK (natBase p c) p 1 c n listed ws = true)
    (htrie : trieOK (natBase p c) c n listed trie = true)
    (hcheck : checkTargets (natBase p c) c n fuel [id] trie listed 0 ws = true) :
    IsCompleteClass p n 1 (listed.map fun phi => Entry.ofNat [a] (phi.map fun b => [b])) := by
  have hget : ∀ t, t < listed.length →
      (listed.map fun phi => Entry.ofNat [a] (phi.map fun b => [b])).getD t ([], []) =
        Entry.ofNat [a] ((listed.getD t []).map fun b => [b]) := fun t ht => by
    rw [getD_of_lt _ _ (by simpa using ht), List.getElem_map, getD_of_lt _ _ ht]
  have hn : 0 < n := lt_of_lt_of_le two_pos (classOK_two_le hclass)
  constructor
  · intro t ht E hE
    rw [List.length_map] at ht
    rw [hget t ht, isGenerated_tot_iff] at hE
    obtain ⟨x, hx, rfl⟩ := hE
    have h := class_sound hclass htrie hcheck ht hx
    have : FiniteDimensional ℚ_[p] ↥ℚ_[p]⟮x⟯ :=
      Module.finite_of_finrank_pos (by rw [h.1]; exact hn)
    exact ⟨by rw [mul_one]; exact h.1, (isTotallyRamified_iff_inertiaDeg_eq_one _).1 h.2.1⟩
  · intro E hE
    obtain ⟨t, ⟨ht, h⟩, huniq⟩ := complete_tot hclass htrie hcheck E hE
    refine ⟨t, ⟨by simpa using ht, by rw [hget t ht, isGenerated_tot_iff]; exact h⟩, ?_⟩
    rintro s ⟨hs, hgen⟩
    rw [List.length_map] at hs
    rw [hget s hs, isGenerated_tot_iff] at hgen
    exact huniq s ⟨hs, hgen⟩

end Tot

section Unram

variable {nuR : List ℕ}

/-- What `IsGenerated` says when the second polynomial has degree `1`: its root lies in
`ℚ_[p]⟮ζ⟯`. -/
theorem isGenerated_unram_iff (c₀ : List ℤ)
    {E : IntermediateField ℚ_[p] (SeparableClosure ℚ_[p])} :
    IsGenerated p (nuR.map Nat.cast, [c₀]) E ↔ ∃ ζ : SeparableClosure ℚ_[p],
      aeval ζ (nuPoly p nuR) = 0 ∧ E = ℚ_[p]⟮ζ⟯ := by
  simp only [IsGenerated, monicPoly_intCast_reverse]
  have hfield : ∀ ζ : SeparableClosure ℚ_[p], IntermediateField.adjoin ℚ_[p]
      {ζ, -evalR (fun n : ℤ => (n : SeparableClosure ℚ_[p])) ζ c₀} = ℚ_[p]⟮ζ⟯ := fun ζ => by
    refine le_antisymm (IntermediateField.adjoin_le_iff.2 ?_)
      (IntermediateField.adjoin.mono ℚ_[p] _ _ (by simp))
    rintro v (rfl | rfl)
    · exact mem_adjoin_simple_self ℚ_[p] _
    · exact neg_mem (evalR_intCast_mem _ (mem_adjoin_simple_self ℚ_[p] _) c₀)
  constructor
  · rintro ⟨ζ, x, hζ, hx, rfl⟩
    have hxc : x = -evalR (fun n : ℤ => (n : SeparableClosure ℚ_[p])) ζ c₀ := by
      rw [eval_monicPoly] at hx
      simp only [List.length_cons, List.length_nil, zero_add, pow_one, evalL_cons, evalL_nil,
        mul_zero, add_zero] at hx
      exact eq_neg_of_add_eq_zero_left hx
    subst hxc
    exact ⟨ζ, (aeval_nuPoly nuR ζ).trans hζ, hfield ζ⟩
  · rintro ⟨ζ, hζ, rfl⟩
    refine ⟨ζ, -evalR (fun n : ℤ => (n : SeparableClosure ℚ_[p])) ζ c₀,
      (aeval_nuPoly nuR ζ).symm.trans hζ, ?_, (hfield ζ).symm⟩
    rw [eval_monicPoly]
    simp

/-- **The unramified class**: the one field of `ν`. The second polynomial is `x + c₀` for any
`c₀` with integer coefficients (the LMFDB has `x - p`); its root lies in `ℚ_[p]⟮ζ⟯`. -/
theorem isCompleteClass_unram (hirr : Irreducible (nuBar p nuR)) (c₀ : List ℤ) :
    IsCompleteClass p 1 nuR.length [(nuR.map Nat.cast, [c₀])] := by
  constructor
  · intro t ht E hE
    obtain rfl : t = 0 := by simpa using ht
    rw [List.getD_cons_zero, isGenerated_unram_iff] at hE
    obtain ⟨ζ, hζ, rfl⟩ := hE
    exact ⟨by rw [one_mul]; exact finrank_adjoin_zeta hirr hζ, inertiaDeg_adjoin_zeta hirr hζ⟩
  · intro E hE
    obtain ⟨ζ, hζ⟩ := exists_root_nuPoly hirr
    refine ⟨0, ⟨by simp, ?_⟩, ?_⟩
    · rw [List.getD_cons_zero, isGenerated_unram_iff]
      exact ⟨ζ, hζ, eq_adjoin_zeta_of_mem_partition hirr hζ hE⟩
    · rintro s ⟨hs, -⟩
      simpa using hs

end Unram

/-! ### A whole degree -/

/-- **All the extensions of degree `n`.** Complete classes for the factorizations `n = e f`,
one for each divisor `f` of `n`, together are a complete list, without repetition, of the
extensions of degree `n` of `ℚ_[p]`. -/
theorem isCompletePair_of_classes {n : ℕ} (hn : 0 < n) {efs : List (ℕ × ℕ)}
    {classes : List (List Entry)}
    (hcls : List.Forall₂ (fun ef entries => IsCompleteClass p ef.1 ef.2 entries) efs classes)
    (hef : ∀ ef ∈ efs, ef.1 * ef.2 = n) (hnodup : (efs.map Prod.snd).Nodup)
    (hall : ∀ f ∈ List.range (n + 1), f ∣ n → f ∈ efs.map Prod.snd) :
    IsCompletePair p n classes := by
  obtain ⟨hlen, hR⟩ := List.forall₂_iff_get.1 hcls
  simp only [List.get_eq_getElem] at hR
  have hlt : ∀ k t : ℕ, t < (classes.getD k []).length → k < classes.length := by
    intro k t ht
    by_contra hk
    rw [getD_of_le _ _ (by simpa using hk)] at ht
    simp at ht
  constructor
  · intro k t ht E hE
    have hk := hlt k t ht
    rw [getD_of_lt _ _ hk] at ht hE
    rw [((hR k (hlen ▸ hk) hk).mem t ht E hE).1, hef _ (List.getElem_mem (hlen ▸ hk))]
  · intro E hE
    have hfin : FiniteDimensional ℚ_[p] ↥E :=
      Module.finite_of_finrank_pos (by rw [hE]; exact hn)
    have hmul := ramificationIdx_mul_inertiaDeg E
    rw [hE] at hmul
    have hfdvd : (maximalIdealAbove E).inertiaDeg 𝒪[ℚ_[p]] ∣ n := Dvd.intro_left _ hmul
    obtain ⟨ef, hmem, hcf⟩ := List.mem_map.1 (hall _
      (List.mem_range.2 (Nat.lt_succ_of_le (Nat.le_of_dvd hn hfdvd))) hfdvd)
    obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.1 hmem
    have hkc : k < classes.length := hlen ▸ hk
    obtain ⟨t, ⟨ht, hgen⟩, huniq⟩ := (hR k hk hkc).existsUnique E
      ⟨by rw [hE, hef _ hmem], hcf.symm⟩
    have hget : classes.getD k [] = classes[k] := getD_of_lt _ _ hkc
    refine ⟨(k, t), ⟨by rw [hget]; exact ht, by rw [hget]; exact hgen⟩, ?_⟩
    rintro ⟨k', t'⟩ ⟨ht', hgen'⟩
    have hkc' := hlt k' t' ht'
    have hk' : k' < efs.length := hlen ▸ hkc'
    simp only [getD_of_lt _ _ hkc'] at ht' hgen'
    have hpart' := (hR k' hk' hkc').mem t' ht' E hgen'
    have hkk : k' = k := by
      refine (List.Nodup.getElem_inj_iff hnodup (hi := by simpa using hk')
        (hj := by simpa using hk)).1 ?_
      rw [List.getElem_map, List.getElem_map, ← hpart'.2, hcf]
    subst hkk
    rw [huniq t' ⟨ht', hgen'⟩]

end Enumeration

end
