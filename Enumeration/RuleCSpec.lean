import Enumeration.RuleC
import Enumeration.Semantics
import Enumeration.Spec

/-!
# The code of rule C: what `selTerms` and `predCodeT` compute

Statements about codes and lists, for any interpretation of the ring of codes
(`Ops.Sem`, `Enumeration/Semantics.lean`); no fields.

* `termCode`, `termWeight`: the code of `C(r, j) χ_r` and the weight of the Taylor term `(r, j)`,
  as `levelBound` and `selTerms` compute them; `levelBound_le_termWeight`.
* `predCodeT_selTerms`: the value of `predCodeT` on the terms of `selTerms` is
  `χ_i - ∑ C(r, j) χ_r (-χ_0) ^ (V / e - v_rj) γ ^ j`, the sum over the terms `(r, j)`,
  `1 ≤ j ≤ r ≤ e`, of weight `V`.

Helper lemmas:

* `sum_map_selRow`, `sum_map_selAux`: a sum over the terms of `selRow`, `selAux` is the sum over
  the accumulator plus the sum over the selected Taylor terms, indexed as in `levelBound_le_term`.
* `ok_selRow`, `ok_selAux`: the terms have valid codes.
* `predCodeT_spec`: `predCodeT` is `χ_i - ∑ t γ ^ j` over the terms `(j, t)`.
-/

namespace Enumeration

variable {σ : Type}

/-- The code of `C(r, j) χ_r`, where `χ_e = 1`. -/
def termCode (Bs : Base σ) (chi : List σ) (r j : ℕ) : σ :=
  Bs.ops.nsmul (r.choose j) ((chi ++ [Bs.ops.one]).getD r Bs.ops.zero)

/-- The weight of the Taylor term `(r, j)` of `χ` at depth `m`, as `levelBound` computes it:
`e v + (r - j) + (m + 1) j` for the valuation `v` of the code of `C(r, j) χ_r`. -/
def termWeight (Bs : Base σ) (e m : ℕ) (chi : List σ) (r j : ℕ) : ℕ :=
  e * Bs.vp (termCode Bs chi r j) + (r - j) + (m + 1) * j

/-- The level bound is at most the weight of every Taylor term. -/
theorem levelBound_le_termWeight (Bs : Base σ) {c e m : ℕ} {chi : List σ}
    (hchi : chi.length = e) {r j : ℕ} (hj : 1 ≤ j) (hjr : j ≤ r) (hr : r ≤ e) :
    levelBound Bs c e m (pascalRows e [1]) chi ≤ termWeight Bs e m chi r j :=
  levelBound_le_term Bs (isPascal_pascalRows e) hchi hj hjr hr

section Sums

variable {M : Type*} [AddCommMonoid M] {Bs : Base σ}

/-- A sum over the terms of `selRow`: the sum over `acc` and over the selected terms of the row. -/
theorem sum_map_selRow (e m V r : ℕ) (a negc0 : σ) (g : ℕ × σ → M) :
    ∀ (bs : List ℕ) (j : ℕ) (acc : List (ℕ × σ)),
      ((selRow Bs e m V r a negc0 j bs acc).map g).sum = (acc.map g).sum +
        ∑ k ∈ Finset.range bs.length,
          if e * Bs.vp (Bs.ops.nsmul (bs.getD k 0) a) + (r - (j + k)) + (m + 1) * (j + k) = V
          then g (j + k, Bs.ops.mul (Bs.ops.nsmul (bs.getD k 0) a)
            (pw Bs.ops negc0 (V / e - Bs.vp (Bs.ops.nsmul (bs.getD k 0) a))))
          else 0
  | [], _, _ => by simp [selRow]
  | b :: bs, j, acc => by
    rw [selRow, sum_map_selRow e m V r a negc0 g bs (j + 1), List.length_cons,
      Finset.sum_range_succ', add_comm (Finset.sum _ _) (ite _ _ _),
      ← add_assoc (acc.map g).sum]
    congr 1
    · simp only [beq_iff_eq, List.getD_cons_zero, add_zero]
      split_ifs <;> simp [add_comm]
    · refine Finset.sum_congr rfl fun k _ => ?_
      rw [show j + 1 + k = j + (k + 1) by omega, List.getD_cons_succ]

/-- A sum over the terms of `selAux`: the sum over `acc` and over the selected terms of the rows
`r₀ + k`, for `k` below the lengths of `as` and `rs`. -/
theorem sum_map_selAux (e m V : ℕ) (negc0 d : σ) (g : ℕ × σ → M) :
    ∀ (as : List σ) (rs : List (List ℕ)) (r₀ : ℕ) (acc : List (ℕ × σ)),
      ((selAux Bs e m V negc0 r₀ as rs acc).map g).sum = (acc.map g).sum +
        ∑ k ∈ Finset.range (min as.length rs.length),
          ∑ l ∈ Finset.range (rs.getD k []).tail.length,
            if e * Bs.vp (Bs.ops.nsmul ((rs.getD k []).tail.getD l 0) (as.getD k d)) +
                (r₀ + k - (1 + l)) + (m + 1) * (1 + l) = V
            then g (1 + l, Bs.ops.mul (Bs.ops.nsmul ((rs.getD k []).tail.getD l 0) (as.getD k d))
              (pw Bs.ops negc0
                (V / e - Bs.vp (Bs.ops.nsmul ((rs.getD k []).tail.getD l 0) (as.getD k d)))))
            else 0
  | [], _, _, _ => by simp [selAux]
  | _ :: _, [], _, _ => by simp [selAux]
  | a :: as, row :: rs, r₀, acc => by
    rw [selAux, sum_map_selAux e m V negc0 d g as rs (r₀ + 1), sum_map_selRow,
      List.length_cons, List.length_cons, Nat.add_min_add_right, Finset.sum_range_succ',
      add_assoc]
    rw [add_comm (Finset.sum _ _) (Finset.sum (Finset.range (min _ _)) _)]
    congr 2
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [show r₀ + 1 + k = r₀ + (k + 1) by omega, List.getD_cons_succ, List.getD_cons_succ]

end Sums

section Sem

variable {S : Type*} [CommRing S] {Bs : Base σ} {ι : σ → S}

/-- The terms of `selRow` have valid codes. -/
theorem ok_selRow (hR : Bs.ops.Sem (fun a => Bs.ok a = true) ι) (e m V r : ℕ) {a negc0 : σ}
    (ha : Bs.ok a = true) (hn : Bs.ok negc0 = true) :
    ∀ (bs : List ℕ) (j : ℕ) (acc : List (ℕ × σ)), (∀ t ∈ acc, Bs.ok t.2 = true) →
      ∀ t ∈ selRow Bs e m V r a negc0 j bs acc, Bs.ok t.2 = true
  | [], _, _, hacc => hacc
  | b :: bs, j, acc, hacc => by
    refine ok_selRow hR e m V r ha hn bs (j + 1) _ ?_
    split_ifs
    · exact List.forall_mem_cons.2
        ⟨hR.ok_mul (hR.ok_nsmul b ha) (pw_spec hR hn _).1, hacc⟩
    · exact hacc

/-- The terms of `selAux` have valid codes. -/
theorem ok_selAux (hR : Bs.ops.Sem (fun a => Bs.ok a = true) ι) (e m V : ℕ) {negc0 : σ}
    (hn : Bs.ok negc0 = true) :
    ∀ (as : List σ) (rs : List (List ℕ)) (r₀ : ℕ) (acc : List (ℕ × σ)),
      (∀ a ∈ as, Bs.ok a = true) → (∀ t ∈ acc, Bs.ok t.2 = true) →
      ∀ t ∈ selAux Bs e m V negc0 r₀ as rs acc, Bs.ok t.2 = true
  | [], _, _, _, _, hacc => hacc
  | _ :: _, [], _, _, _, hacc => hacc
  | a :: as, row :: rs, r₀, acc, has, hacc => by
    rw [List.forall_mem_cons] at has
    exact ok_selAux hR e m V hn as rs (r₀ + 1) _ has.2
      (ok_selRow hR e m V r₀ has.1 hn _ 1 acc hacc)

/-- `predCodeT` is `χ_i - ∑ t γ ^ j` over the terms `(j, t)`, when the codes are valid. -/
theorem predCodeT_spec (hR : Bs.ops.Sem (fun a => Bs.ok a = true) ι) {gamma : σ}
    (hg : Bs.ok gamma = true) : ∀ (terms : List (ℕ × σ)) (chiI : σ),
      (∀ t ∈ terms, Bs.ok t.2 = true) → Bs.ok chiI = true →
      Bs.ok (predCodeT Bs terms chiI gamma) = true ∧
        ι (predCodeT Bs terms chiI gamma) =
          ι chiI - (terms.map fun t => ι t.2 * ι gamma ^ t.1).sum
  | [], _, _, hc => ⟨hc, by simp [predCodeT]⟩
  | t :: ts, chiI, ht, hc => by
    rw [List.forall_mem_cons] at ht
    obtain ⟨hp1, hp2⟩ := pw_spec hR hg t.1
    have hm := hR.ok_mul ht.1 hp1
    obtain ⟨h1, h2⟩ := predCodeT_spec hR hg ts _ ht.2 (hR.ok_sub hc hm)
    refine ⟨h1, ?_⟩
    change ι (predCodeT Bs ts _ gamma) = _
    rw [h2, hR.map_sub hc hm, hR.map_mul ht.1 hp1, hp2, List.map_cons, List.sum_cons]
    ring

/-- **The value of `predCodeT` on the terms of `selTerms`**: `χ_i` minus the sum, over the
Taylor terms `(r, j)` of weight `V` with `1 ≤ j ≤ r ≤ e`, of
`C(r, j) χ_r (-χ_0) ^ (V / e - v_rj) γ ^ j`. -/
theorem predCodeT_selTerms (hR : Bs.ops.Sem (fun a => Bs.ok a = true) ι) {e m V : ℕ}
    {rows : List (List ℕ)} (hrows : IsPascal rows e) {chi : List σ}
    (hchi : okL (fun a => Bs.ok a = true) e chi) {chiI gamma : σ} (hchiI : Bs.ok chiI = true)
    (hg : Bs.ok gamma = true) :
    Bs.ok (predCodeT Bs (selTerms Bs e m V rows chi) chiI gamma) = true ∧
      ι (predCodeT Bs (selTerms Bs e m V rows chi) chiI gamma) =
        ι chiI - ∑ r ∈ Finset.range (e + 1), ∑ l ∈ Finset.range r,
          if termWeight Bs e m chi r (l + 1) = V then
            (r.choose (l + 1) : S) * ι ((chi ++ [Bs.ops.one]).getD r Bs.ops.zero) *
              (-ι (chi.headD Bs.ops.zero)) ^ (V / e - Bs.vp (termCode Bs chi r (l + 1))) *
              ι gamma ^ (l + 1)
          else 0 := by
  obtain ⟨hlen, hrow⟩ := hrows
  have hA : ∀ a ∈ chi ++ [Bs.ops.one], Bs.ok a = true := fun a ha => by
    rcases List.mem_append.1 ha with ha | ha
    · exact hchi.2 a ha
    · rw [List.mem_singleton.1 ha]; exact hR.ok_one
  have hAk : ∀ k, Bs.ok ((chi ++ [Bs.ops.one]).getD k Bs.ops.zero) = true := fun k => by
    rcases lt_or_ge k (chi ++ [Bs.ops.one]).length with hk | hk
    · rw [getD_of_lt _ _ hk]; exact hA _ (List.getElem_mem hk)
    · rw [getD_of_le _ _ hk]; exact hR.ok_zero
  have hc0 : Bs.ok (chi.headD Bs.ops.zero) = true := by
    cases chi with
    | nil => exact hR.ok_zero
    | cons a l => exact hchi.2 a List.mem_cons_self
  have hn := hR.ok_sub hR.ok_zero hc0
  obtain ⟨h1, h2⟩ := predCodeT_spec hR hg _ chiI
    (ok_selAux hR e m V hn _ rows 0 [] hA (by simp)) hchiI
  refine ⟨h1, ?_⟩
  rw [selTerms, h2, sum_map_selAux e m V _ Bs.ops.zero, List.length_append, hchi.1, hlen]
  simp only [List.map_nil, List.sum_nil, zero_add, List.length_singleton, min_self]
  congr 1
  refine Finset.sum_congr rfl fun r hr => ?_
  obtain ⟨hrl, hrc⟩ := hrow r (Nat.lt_succ_iff.1 (Finset.mem_range.1 hr))
  have htl : (rows.getD r []).tail.length = r := by rw [List.length_tail, hrl]; rfl
  have hget : ∀ l, (rows.getD r []).tail.getD l 0 = r.choose (l + 1) := fun l => by
    rw [← hrc (l + 1)]
    generalize rows.getD r [] = row at hrl
    cases row with
    | nil => simp at hrl
    | cons b bs => rfl
  rw [htl]
  refine Finset.sum_congr rfl fun l _ => ?_
  have hok : Bs.ok (termCode Bs chi r (l + 1)) = true := hR.ok_nsmul _ (hAk r)
  obtain ⟨hp1, hp2⟩ := pw_spec hR hn (V / e - Bs.vp (termCode Bs chi r (l + 1)))
  rw [hget, Nat.add_comm 1 l]
  change (if termWeight Bs e m chi r (l + 1) = V then
    ι (Bs.ops.mul (termCode Bs chi r (l + 1))
      (pw Bs.ops _ (V / e - Bs.vp (termCode Bs chi r (l + 1))))) * ι gamma ^ (l + 1)
    else 0) = _
  split_ifs
  · rw [hR.map_mul hok hp1, hp2, termCode, hR.map_nsmul _ (hAk r), hR.map_sub hR.ok_zero hc0,
      hR.map_zero, zero_sub]
  · rfl

end Sem

end Enumeration
