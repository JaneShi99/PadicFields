import Enumeration.Model

/-!
# Soundness of the level bound and of the agreement test

In a setting `Setting Bs p c e A B ι`, for listed polynomials (lists of codes accepted by
`polyOK`):

* `addVal_root_eq_one`: a root in `B` is a uniformizer;
* `addVal_derivative_le`: the valuation of the derivative at a root is at most `discExp`;
* `levelBound_sound`: `levelBound` bounds `v_B(χ(β))` on the region of a node;
* `agrees_of_root`: a polynomial with a root `β` passes `agrees` against any `χ` with
  `v_B(χ(β)) ≥ V`.
-/

open Polynomial IsDiscreteValuationRing

namespace Enumeration

variable {σ : Type} {Bs : Base σ} {p c e : ℕ} {A B : Type*} [CommRing A] [IsDomain A]
  [IsDiscreteValuationRing A] [CommRing B] [IsDomain B] [IsDiscreteValuationRing B]
  [Algebra A B] {ι : σ → A}

/-- The codes of the coefficients of a monic polynomial are valid. -/
theorem Base.Model.ok_getD (hm : Bs.Model p c A ι) {l : List σ} {n : ℕ}
    (hl : okL (fun a => Bs.ok a = true) n l) (i : ℕ) :
    Bs.ok ((l ++ [Bs.ops.one]).getD i Bs.ops.zero) = true := by
  by_cases h : i < (l ++ [Bs.ops.one]).length
  · rw [getD_of_lt _ _ h]
    rcases List.mem_append.1 (List.getElem_mem h) with h1 | h1
    · exact hl.2 _ h1
    · rw [List.mem_singleton.1 h1]
      exact hm.ok_one
  · rw [getD_of_le _ _ (not_lt.1 h)]
    exact hm.ok_zero

theorem okL_getD {ok : σ → Prop} {l : List σ} {n : ℕ} (hl : okL ok n l) {i : ℕ} (hi : i < n)
    (d : σ) : ok (l.getD i d) := by
  rw [getD_of_lt _ _ (hl.1 ▸ hi)]
  exact hl.2 _ (List.getElem_mem _)

section Sound

variable (hs : Setting Bs p c e A B ι)

include hs

/-- The lower coefficients of a listed polynomial are divisible by `p`. -/
theorem one_le_addVal_coeff {phi : List σ} (hok : polyOK Bs c e phi = true) {i : ℕ} (hi : i < e) :
    1 ≤ addVal A ((monicPoly ι phi).coeff i) := by
  have hlen := polyOK_length hok
  have hmem : phi.getD i Bs.ops.zero ∈ phi := by
    rw [getD_of_lt _ _ (hlen ▸ hi)]
    exact List.getElem_mem _
  rw [coeff_monicPoly ι hs.model.map_zero hs.model.map_one,
    List.getD_append _ _ _ _ (hlen ▸ hi)]
  refine le_trans ?_ (hs.model.vp_le ((polyOK_ok hok).2 _ hmem))
  exact_mod_cast polyOK_vp hok hmem

/-- The constant coefficient of a listed polynomial is a uniformizer of `A`. -/
theorem addVal_coeff_zero {phi : List σ} (hok : polyOK Bs c e phi = true) :
    addVal A ((monicPoly ι phi).coeff 0) = 1 := by
  have hlen := polyOK_length hok
  have h0 : phi.getD 0 Bs.ops.zero = phi.headD Bs.ops.zero := by cases phi <;> rfl
  have hmem : phi.getD 0 Bs.ops.zero ∈ phi := by
    rw [getD_of_lt _ _ (hlen ▸ hs.pos)]
    exact List.getElem_mem _
  rw [coeff_monicPoly ι hs.model.map_zero hs.model.map_one,
    List.getD_append _ _ _ _ (hlen ▸ hs.pos),
    hs.model.vp_eq ((polyOK_ok hok).2 _ hmem) (by rw [h0, polyOK_head hok]; exact polyOK_prec hok),
    h0, polyOK_head hok]
  rfl

/-- A root in `B` of a listed polynomial is a uniformizer. -/
theorem addVal_root_eq_one {phi : List σ} (hok : polyOK Bs c e phi = true) {β : B}
    (hβ : aeval β (monicPoly ι phi) = 0) : addVal B β = 1 :=
  addVal_eq_one_of_eisenstein hs.ram hs.pos.ne' (monicPoly_monic ι phi)
    ((natDegree_monicPoly ι phi).trans (polyOK_length hok))
    (fun _ hi => one_le_addVal_coeff hs hok hi) (addVal_coeff_zero hs hok) hβ

/-- The valuation of the derivative at a root of a listed polynomial is at most `discExp`. -/
theorem addVal_derivative_le {phi : List σ} (hok : polyOK Bs c e phi = true) {β : B}
    (hβ : aeval β (monicPoly ι phi) = 0) :
    addVal B (aeval β (derivative (monicPoly ι phi))) ≤ (discExp Bs c e phi : ℕ) := by
  have hlen := polyOK_length hok
  obtain ⟨i, hi, hD⟩ := discExp_eq_term Bs hlen (polyOK_discExp hok)
  rw [addVal_aeval_derivative hs.ram hs.pos.ne' (addVal_root_eq_one hs hok hβ)
    ((natDegree_monicPoly ι phi).trans hlen)]
  refine (Finset.inf_le (Finset.mem_range.2 hi)).trans ?_
  have haok := hs.model.ok_getD (polyOK_ok hok) (i + 1)
  have hlt : Bs.vp (Bs.ops.nsmul (i + 1) ((phi ++ [Bs.ops.one]).getD (i + 1) Bs.ops.zero)) < c := by
    by_contra hge
    rw [not_lt] at hge
    have := polyOK_discExp hok
    rw [hD] at this
    exact absurd (lt_of_le_of_lt (Nat.le_add_right _ _) this)
      (not_lt.2 (Nat.mul_le_mul_left e hge))
  have hdvd : (p : A) ^ c ∣
      ι (Bs.ops.nsmul (i + 1) ((phi ++ [Bs.ops.one]).getD (i + 1) Bs.ops.zero)) -
        (monicPoly ι phi).coeff (i + 1) * ((i : A) + 1) := by
    have h := hs.model.nsmul_dvd (i + 1) haok
    rw [coeff_monicPoly ι hs.model.map_zero hs.model.map_one]
    convert h using 2
    push_cast
    ring
  rw [hD, hs.model.vp_eq_of_dvd (hs.model.sem.ok_nsmul (i + 1) haok) hdvd hlt]
  push_cast
  exact le_rfl

/-- **Soundness of the level bound.** -/
theorem levelBound_sound {π' β : B} (hπ : addVal B π' = 1) {m : ℕ}
    (hβ : ((m + 1 : ℕ) : ℕ∞) ≤ addVal B (β - π')) {chi : List σ}
    (hchi : okL (fun a => Bs.ok a = true) e chi)
    (hinv : (p : B) ^ c ∣ π' ^ e + evalL (fun a => algebraMap A B (ι a)) π' chi) :
    ((levelBound Bs c e m (pascalRows e [1]) chi : ℕ) : ℕ∞) ≤
      addVal B (aeval β (monicPoly ι chi)) := by
  refine le_addVal_aeval_of_close hs.ram hπ hβ _ ?_ fun i j hj hji => ?_
  · rw [aeval_monicPoly, hchi.1]
    exact (Nat.cast_le.2 (levelBound_le ..)).trans ((hs.le_addVal_iff_dvd c _).2 hinv)
  · rw [coeff_monicPoly ι hs.model.map_zero hs.model.map_one]
    by_cases hi : i ≤ e
    · have h1 := levelBound_le_term Bs (c := c) (m := m) (isPascal_pascalRows e) hchi.1 hj hji hi
      have haok := hs.model.ok_getD hchi i
      have h2 :
          (Bs.vp (Bs.ops.nsmul (i.choose j) ((chi ++ [Bs.ops.one]).getD i Bs.ops.zero)) : ℕ∞) ≤
          addVal A ((i.choose j : A) * ι ((chi ++ [Bs.ops.one]).getD i Bs.ops.zero)) :=
        hs.model.vp_le_of_dvd (hs.model.sem.ok_nsmul _ haok) (hs.model.nsmul_dvd _ haok)
      calc ((levelBound Bs c e m (pascalRows e [1]) chi : ℕ) : ℕ∞)
          ≤ ((e * Bs.vp (Bs.ops.nsmul (i.choose j) ((chi ++ [Bs.ops.one]).getD i Bs.ops.zero)) +
              (i - j) + (m + 1) * j : ℕ) : ℕ∞) := Nat.cast_le.2 h1
        _ = (e : ℕ∞) *
              (Bs.vp (Bs.ops.nsmul (i.choose j) ((chi ++ [Bs.ops.one]).getD i Bs.ops.zero)) : ℕ) +
              ((i - j : ℕ) : ℕ∞) + (((m + 1) * j : ℕ) : ℕ∞) := by push_cast; rfl
        _ ≤ _ := by gcongr
    · rw [getD_of_le _ _ (by simp [hchi.1]; omega), hs.model.map_zero, mul_zero, addVal_zero,
        ENat.mul_top (by exact_mod_cast hs.pos.ne'), top_add, top_add]
      exact le_top

/-- **Soundness of the agreement test.** A listed polynomial with a root `β` passes `agrees`
against any `χ` with `v_B(χ(β)) ≥ V`. -/
theorem agrees_of_root {β : B} (hβ1 : addVal B β = 1) {chi psi : List σ}
    (hchi : okL (fun a => Bs.ok a = true) e chi) (hpsi : okL (fun a => Bs.ok a = true) e psi)
    (hroot : aeval β (monicPoly ι psi) = 0) {V : ℕ}
    (hV : (V : ℕ∞) ≤ addVal B (aeval β (monicPoly ι chi))) :
    agrees Bs c e V 0 chi psi = true := by
  refine agrees_of_forall Bs c e V Bs.ops.zero 0 chi psi (hchi.1.trans hpsi.1.symm) fun k hk => ?_
  rw [hchi.1] at hk
  have h := le_coeff_sub_of_root hs.ram hs.pos.ne' hβ1 (monicPoly_monic ι chi)
    (monicPoly_monic ι psi) ((natDegree_monicPoly ι chi).trans hchi.1)
    ((natDegree_monicPoly ι psi).trans hpsi.1) hroot hV hk
  rw [coeff_monicPoly ι hs.model.map_zero hs.model.map_one,
    coeff_monicPoly ι hs.model.map_zero hs.model.map_one,
    List.getD_append _ _ _ _ (hchi.1 ▸ hk), List.getD_append _ _ _ _ (hpsi.1 ▸ hk)] at h
  rw [Nat.zero_add]
  refine hs.model.eqMod_of_le (okL_getD hchi hk _) (okL_getD hpsi hk _) (min_le_left _ _)
    ((Nat.cast_le.2 (min_le_right _ _)).trans ?_)
  generalize addVal A (ι (chi.getD k Bs.ops.zero) - ι (psi.getD k Bs.ops.zero)) = v at h
  rcases eq_or_ne v ⊤ with rfl | hv
  · exact le_top
  · lift v to ℕ using hv
    have h' : V ≤ e * v + k := by exact_mod_cast h
    rw [Nat.cast_le]
    refine Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul hs.pos).2 ?_)
    have h3 : (v + 1) * e = e * v + e := by ring
    change V - k + (e - 1) < (v + 1) * e
    rw [h3]
    have := hs.pos
    omega

end Sound

end Enumeration
