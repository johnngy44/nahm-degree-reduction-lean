import NahmDR.Ctr14
import NahmDR.Cen14JR1
import NahmDR.Cen14JR2
import NahmDR.Cen14JR3
import NahmDR.Cen14JR4
import NahmDR.Cen14JR5
import NahmDR.Cen14JR6
import NahmDR.DU14All
import NahmDR.Thm221

/-!
# Regular residues, integral shifts, integral scalar (Section 14)

"A complete classification of modular Nahm sums of rank two" (arXiv:2611.12868), Section 14,
Proposition 14.7 and Proposition 14.13. For a regular matrix residue, integral shifts `B, C`
and an integral scalar `r = λ₁`, no embedding has a small determinant: at such an embedding
`h = a + X` lies in the disc of a centre of the census (`Loc14.locate`), the disc gives
`‖t‖³ ≤ 1/7` at the exact centre (`Ctr14.tau_cases`), and Proposition 14.7 (`Val14.integral`)
contradicts the jet census (`Ent14.cfg_generic`). So every embedding has a unit determinant,
and the determinant-unit census (`DU14.du_card`) gives `[K : ℚ] ≤ 4`.

* `mats_ok`: the jet census at all hundred regular residues.
* `small_int_false`: the contradiction at a small determinant, in the residue ring of a centre.
* `small_int_ent`: the same at a centre of the census (dispatch on the degree of the factor).
* `finrank_le_four_int`: the row bound for an integral scalar.
-/

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 1000000

open Polynomial NahmDR.Strassmann NahmDR.FlatExtra NahmDR.Mod14 NahmDR.Res14 NahmDR.Cen14J
  NahmDR.Cfg14 NahmDR.Ent14

namespace NahmDR.Int14

/-! ## The jet census over all regular residues -/

theorem all_of_chunks {α : Type*} (L : List α) (p : α → Bool) (n : ℕ)
    (h1 : (L.take n).all p = true) (h2 : (L.drop n).all p = true) : L.all p = true := by
  rw [← List.take_append_drop n L, List.all_append, h1, h2, Bool.and_self]

theorem mats_length : mats.length = 100 := by native_decide

theorem mats_all : mats.all matOK = true := by
  have c1 := cen14j_1
  have c2 := cen14j_2
  have c3 := cen14j_3
  have c4 := cen14j_4
  have c5 := cen14j_5
  have c6 := cen14j_6
  rw [List.drop_zero] at c1
  refine all_of_chunks mats matOK 24 c1 ?_
  refine all_of_chunks _ matOK 15 c2 ?_
  rw [List.drop_drop]
  refine all_of_chunks _ matOK 16 c3 ?_
  rw [List.drop_drop]
  refine all_of_chunks _ matOK 14 c4 ?_
  rw [List.drop_drop]
  refine all_of_chunks _ matOK 16 c5 ?_
  rw [List.drop_drop]
  have hl : (mats.drop 85).length ≤ 15 := le_of_eq (by rw [List.length_drop, mats_length])
  rw [List.take_of_length_le hl] at c6
  exact c6

theorem mats_ok {M : CMat} (hM : M ∈ mats) : matOK M = true :=
  List.all_eq_true.mp mats_all M hM

theorem mats_digits : mats.all (fun M => decide (M.a < 7 ∧ M.b < 7 ∧ M.d < 7)) = true := by
  native_decide

/-- The census matrix at a regular residue. -/
theorem mat_of_regular {a0 b0 d0 : ℕ} (ha : a0 < 7) (hb : b0 < 7) (hd : d0 < 7)
    (hreg : Cen22.regular (a0 : ZMod 7) (b0 : ZMod 7) (d0 : ZMod 7) = true) :
    ∃ M ∈ mats, M.a = a0 ∧ M.b = b0 ∧ M.d = d0 := by
  have hmem := DU14.mem_regs ha hb hd hreg
  have hcov := List.all_eq_true.mp Loc14.regsCovered_ok _ hmem
  obtain ⟨M, hM, hMe⟩ := List.any_eq_true.mp hcov
  have hdig := of_decide_eq_true (List.all_eq_true.mp mats_digits M hM)
  have e := of_decide_eq_true hMe
  obtain ⟨h1, h2, h3⟩ := hdig
  exact ⟨M, hM, by omega, by omega, by omega⟩

/-- What the census says at one centre of a matrix. -/
theorem ent_ok {M : CMat} (hM : M ∈ mats) {E : CEnt} (hE : E ∈ M.ents) :
    (entCheck (M.a : F7) (M.b : F7) (M.d : F7) (rtAt (pt3 (M.a : F7) (M.b : F7) (M.d : F7)))
      E).1 = true := by
  have h := mats_ok hM
  simp only [matOK, matRes, Bool.and_eq_true, List.all_eq_true] at h
  exact h.1 _ (List.mem_map.mpr ⟨E, hE, rfl⟩)

/-! ## Values of the divided forms -/

theorem int_vals {a b d B C X Y : C7} (ia : ‖a‖ ≤ 1) (ib : ‖b‖ ≤ 1) (id : ‖d‖ ≤ 1)
    (iB : ‖B‖ ≤ 1) (iC : ‖C‖ ≤ 1) (iX : ‖X‖ ≤ 1) (iY : ‖Y‖ ≤ 1) :
    ‖QPoly.eval (Div14.pt a b d B C X Y) Div14.R1‖ ≤ 1 ∧
      ‖QPoly.eval (Div14.pt a b d B C X Y) Div14.AG‖ ≤ 1 ∧
      ‖QPoly.eval (Div14.pt a b d B C X Y) Div14.J2‖ ≤ 1 := by
  have hv : ∀ i, ‖Div14.pt a b d B C X Y i‖ ≤ 1 := by
    intro i
    unfold Div14.pt
    split_ifs <;> first | assumption | simp
  have hint := List.all_eq_true.mp Div14.intChk_ok
  have hc : ∀ t ∈ Div14.R1 ++ Div14.AG ++ Div14.J2 ++ Div14.Dq, ¬ 7 ∣ t.2.den := fun t ht =>
    (Nat.Prime.coprime_iff_not_dvd (by norm_num : Nat.Prime 7)).mp (of_decide_eq_true (hint t ht))
  refine ⟨UFlat.norm_eval_le_one' hv _ fun t ht => hc t (by simp [ht]),
    UFlat.norm_eval_le_one' hv _ fun t ht => hc t (by simp [ht]),
    UFlat.norm_eval_le_one' hv _ fun t ht => hc t (by simp [ht])⟩

/-! ## A small determinant at a centre, for an integral scalar -/

theorem cube_le {u w c : ℝ} (hu : 0 ≤ u) (hw0 : 0 ≤ w) (hc0 : 0 ≤ c) (hc : c ≤ 7⁻¹)
    (hw : w ≤ max u c) (hw1 : w ≤ 1) (h : u ^ 3 = 7⁻¹ ∨ u ^ 2 ≤ 7⁻¹) : w ^ 3 ≤ 7⁻¹ := by
  rcases le_total u c with huc | hcu
  · rw [max_eq_right huc] at hw
    calc w ^ 3 ≤ w := pow_le_of_le_one hw0 hw1 (by norm_num)
      _ ≤ 7⁻¹ := hw.trans hc
  · rw [max_eq_left hcu] at hw
    rcases h with h3 | h2
    · calc w ^ 3 ≤ u ^ 3 := pow_le_pow_left₀ hw0 hw 3
        _ = 7⁻¹ := h3
    · calc w ^ 3 ≤ w ^ 2 := pow_le_pow_of_le_one hw0 hw1 (by norm_num)
        _ ≤ u ^ 2 := pow_le_pow_left₀ hw0 hw 2
        _ ≤ 7⁻¹ := h2

/-- **Proposition 14.7 at a centre.** In the residue ring `S` of a centre `θO` (with the
census facts at it), an integral scalar admits no point with a small determinant in the disc. -/
theorem small_int_false {S : Type*} [CommRing S] [DecidableEq S] {ψ : S →+* Rk 1}
    (κ : F7 →+* S) (hκ : ∀ x, ψ (κ x) = ιk 1 x) {θ : S} {θO : C7} (h1 : ‖θO‖ ≤ 1)
    (hθ : ψ θ = ηO h1) {inv : S → S} (hfield : ∀ x : S, x = 0 ∨ x * inv x = 1)
    (hdisc : Ctr14.Disc θO) {a0 b0 d0 : ℕ}
    (hcen : centreOK κ inv θ (a0 : F7) (b0 : F7) (d0 : F7) = true)
    (hres : (entRes κ inv θ (rtAt (pt3 (a0 : F7) (b0 : F7) (d0 : F7)))).1 = true)
    {m : ℕ} {α β δ : ℤ} (hm : Nat.Coprime 7 m) (hβ : ‖(β : C7)‖ = 1)
    {aq bq dq Bq Cq rq : ℚ} (ha : (aq : C7) * m = α) (hb : (bq : C7) * m = β)
    (hd : (dq : C7) * m = δ) (ca : ‖(aq : C7) - (a0 : C7)‖ < 1)
    (cb : ‖(bq : C7) - (b0 : C7)‖ < 1) (cd : ‖(dq : C7) - (d0 : C7)‖ < 1) {B0 C0 : ℕ}
    (hB0 : B0 < 7) (hC0 : C0 < 7) (cB : ‖(Bq : C7) - (B0 : C7)‖ < 1)
    (cC : ‖(Cq : C7) - (C0 : C7)‖ < 1) (hr : ‖(rq : C7)‖ ≤ 1) {x y X Y : C7}
    (P : Asm22.PtFacts (aq : C7) (bq : C7) (dq : C7) (Bq : C7) (Cq : C7) (rq : C7) m α β δ x y
      X Y)
    (hh : ‖(aq : C7) + X‖ = 1) (hD : ‖hessDet (aq : C7) bq dq X Y‖ < 1)
    (hc : ‖(aq : C7) + X - θO‖ < 1) : False := by
  -- residues
  have ra : Rg (ιk 1) (a0 : F7) (aq : C7) := rat_res_of_close ca
  have rb : Rg (ιk 1) (b0 : F7) (bq : C7) := rat_res_of_close cb
  have rd : Rg (ιk 1) (d0 : F7) (dq : C7) := rat_res_of_close cd
  have hn49 : 7 * B0 + C0 < 49 := by omega
  have e1 : (7 * B0 + C0) / 7 = B0 := by omega
  have e2 : (7 * B0 + C0) % 7 = C0 := by omega
  have rB : Rg (ιk 1) (((7 * B0 + C0) / 7 : ℕ) : F7) (Bq : C7) := by
    rw [e1]
    exact rat_res_of_close cB
  have rC : Rg (ιk 1) (((7 * B0 + C0) % 7 : ℕ) : F7) (Cq : C7) := by
    rw [e2]
    exact rat_res_of_close cC
  have na : ‖(aq : C7)‖ ≤ 1 := ra.norm_le
  have nb : ‖(bq : C7)‖ ≤ 1 := rb.norm_le
  have nd : ‖(dq : C7)‖ ≤ 1 := rd.norm_le
  have nB : ‖(Bq : C7)‖ ≤ 1 := rB.norm_le
  have nC : ‖(Cq : C7)‖ ≤ 1 := rC.norm_le
  -- the centre and its exact root
  obtain ⟨hq0, hdq0⟩ := centreOK_spec hcen
  have rθ : Rg ψ θ θO := Rg_centre h1 hθ (by rw [sub_self, norm_zero]; norm_num)
  have ra' : Rg ψ (κ (a0 : F7)) (aq : C7) := Rg.map κ hκ ra
  have rb' : Rg ψ (κ (b0 : F7)) (bq : C7) := Rg.map κ hκ rb
  have rd' : Rg ψ (κ (d0 : F7)) (dq : C7) := Rg.map κ hκ rd
  have nq : ‖Cubic22.qcub (aq : C7) bq dq θO‖ ≤ 7⁻¹ :=
    (Rg_qcub ra' rb' rd' rθ).norm_le_seventh hq0
  have ndq : ‖Cubic22.dqcub (aq : C7) bq dq θO‖ = 1 :=
    (Rg_dqcub ra' rb' rd' rθ).norm_eq_one hdq0
  obtain ⟨H, hqH, hHθ⟩ := Root14.root_near na nb nd h1 (nq.trans_lt (by norm_num)) ndq
  have hH : ‖H - θO‖ ≤ 7⁻¹ := hHθ.trans nq
  have nθ : ‖θO‖ = 1 := Ctr14.unit_of_close hh hc
  have nH : ‖H‖ ≤ 1 := by
    have e : H = (H - θO) + θO := by ring
    rw [e]
    exact nle_add (hH.trans (by norm_num)) h1
  have hθH : ‖θO - H‖ ≤ 7⁻¹ := by rw [norm_sub_rev]; exact hH
  have ht : ‖(aq : C7) + X - H‖ ≤ max ‖(aq : C7) + X - θO‖ 7⁻¹ := by
    have e : (aq : C7) + X - H = ((aq : C7) + X - θO) + (θO - H) := by ring
    rw [e]
    exact nle_add (le_max_left _ _) (hθH.trans (le_max_right _ _))
  have ht1 : ‖(aq : C7) + X - H‖ < 1 :=
    lt_of_le_of_lt ht (max_lt hc (by norm_num))
  -- the jet census at the exact centre
  have hD0 : hessDet (aq : C7) bq dq X Y ≠ 0 := P.hD0
  obtain ⟨F, hP, hH2, -⟩ := cfg_generic κ hκ h1 hθ hfield ra rb rd hres hqH hH hn49 rB rC
    (D := hessDet (aq : C7) bq dq X Y) (t := (aq : C7) + X - H) (h := (aq : C7) + X) hD.le
    ht1.le hh.le
  -- the chart at the exact centre
  obtain ⟨e1', e2', e3', eA', eV', P0⟩ := Chart14.chart_pt0 na nb nd nB nC nH hh hD0 hD ht1 hqH
    ((Asm22.Psi_one P.h1).trans (mul_comm _ _)) (Asm22.Psi_zero (P.hl 2 (by decide)))
    (Asm22.Psi_zero (P.hl 3 (by decide)))
  have Pt := Chart14.Pt0.toPt F P0
  -- the disc: `‖t‖³ ≤ 1/7`
  have h1x : (1 : C7) - x ≠ 0 := fun h => by
    have := P.u1x
    rw [h, norm_zero] at this
    exact zero_ne_one this
  have h1y : (1 : C7) - y ≠ 0 := fun h => by
    have := P.u1y
    rw [h, norm_zero] at this
    exact zero_ne_one this
  have hXd : x / (1 - x) = X := (eq_div_of_mul_eq h1x P.hXx).symm
  have hYd : y / (1 - y) = Y := (eq_div_of_mul_eq h1y P.hYy).symm
  have hS : ∀ p ∈ ({(x, y)} : Finset (C7 × C7)),
      (1 - p.1) ^ m = p.1 ^ α * p.2 ^ β ∧ (1 - p.2) ^ m = p.1 ^ β * p.2 ^ δ ∧
      ‖p.1‖ = 1 ∧ ‖1 - p.1‖ = 1 ∧ ‖p.2‖ = 1 ∧ ‖1 - p.2‖ = 1 ∧
      ‖hessDet (aq : C7) bq dq (p.1 / (1 - p.1)) (p.2 / (1 - p.2))‖ < 1 ∧
      ‖(aq : C7) + p.1 / (1 - p.1) - θO‖ < 1 := by
    intro p hp
    rw [Finset.mem_singleton] at hp
    subst hp
    simp only
    rw [hXd, hYd]
    exact ⟨P.E1, P.E2, P.ux, P.u1x, P.uy, P.u1y, hD, hc⟩
  have nβ : ‖(β : C7)‖ = 1 := hβ
  obtain ⟨hdich, hE, hN⟩ := Ctr14.tau_cases hm nβ ha hb hd hdisc nθ nq ndq _ hS
    (Finset.singleton_nonempty _)
  have hmem : (x, y) ∈ ({(x, y)} : Finset (C7 × C7)) := Finset.mem_singleton_self _
  have hu : ‖(aq : C7) + X - θO‖ ^ 3 = 7⁻¹ ∨ ‖(aq : C7) + X - θO‖ ^ 2 ≤ 7⁻¹ := by
    rcases hdich with h7 | h49
    · left
      have := (hE h7).2 _ hmem
      simp only at this
      rwa [hXd] at this
    · right
      have := hN h49 _ hmem
      simp only at this
      rwa [hXd] at this
  have ht3 : ‖(aq : C7) + X - H‖ ^ 3 ≤ 7⁻¹ :=
    cube_le (norm_nonneg _) (norm_nonneg _) (by norm_num) le_rfl ht ht1.le hu
  -- Proposition 14.7 against the census
  exact hP (Val14.integral F Pt hr ht3 hH2).2

/-- The same at a centre of the census. -/
theorem small_int_ent {M : CMat} (hM : M ∈ mats) {E : CEnt} (hE : E ∈ M.ents) {θO : C7}
    (hroot : mev E.m θO = 0) {m : ℕ} {α β δ : ℤ} (hm : Nat.Coprime 7 m) (hβ : ‖(β : C7)‖ = 1)
    {aq bq dq Bq Cq rq : ℚ} (ha : (aq : C7) * m = α) (hb : (bq : C7) * m = β)
    (hd : (dq : C7) * m = δ) (ca : ‖(aq : C7) - (M.a : C7)‖ < 1)
    (cb : ‖(bq : C7) - (M.b : C7)‖ < 1) (cd : ‖(dq : C7) - (M.d : C7)‖ < 1) {B0 C0 : ℕ}
    (hB0 : B0 < 7) (hC0 : C0 < 7) (cB : ‖(Bq : C7) - (B0 : C7)‖ < 1)
    (cC : ‖(Cq : C7) - (C0 : C7)‖ < 1) (hr : ‖(rq : C7)‖ ≤ 1) {x y X Y : C7}
    (P : Asm22.PtFacts (aq : C7) (bq : C7) (dq : C7) (Bq : C7) (Cq : C7) (rq : C7) m α β δ x y
      X Y)
    (hh : ‖(aq : C7) + X‖ = 1) (hD : ‖hessDet (aq : C7) bq dq X Y‖ < 1)
    (hc : ‖(aq : C7) + X - θO‖ < 1) : False := by
  have hent := ent_ok hM hE
  have h1 : ‖θO‖ ≤ 1 := root_le_one hroot
  rcases hmE : E.m with _ | ⟨m0, _ | ⟨m1, _ | ⟨m2, _ | ⟨m3, rest⟩⟩⟩⟩
  · simp [entCheck, hmE] at hent
  · -- a rational centre
    rw [hmE] at hroot
    simp only [entCheck, hmE, Bool.and_eq_true] at hent
    obtain ⟨hcen, hres⟩ := hent
    have hθ := η_rat h1 hroot
    have hdisc : Ctr14.Disc θO := fun z hz =>
      disc_adjoin (ψ := ιk 1) (RingHom.id F7) (fun x => rfl) h1 hθ field_F7 (Loc14.mPol [m0])
        (Loc14.mPol_monic _) (by rw [Ctr14.natDegree_mPol]; norm_num)
        (by rw [Ctr14.aeval_mPol]; exact hroot) (Ctr14.ind_F7 m0) hz
    exact small_int_false (ψ := ιk 1) (RingHom.id F7) (fun x => rfl) h1 hθ field_F7 hdisc hcen
      hres hm hβ ha hb hd ca cb cd hB0 hC0 cB cC hr P hh hD hc
  · -- a quadratic centre
    rw [hmE] at hroot
    simp only [entCheck, hmE, Bool.and_eq_true] at hent
    obtain ⟨⟨hcen, hfld⟩, hres⟩ := hent
    have hη := η_quad h1 hroot
    have hdisc : Ctr14.Disc θO := fun z hz =>
      disc_adjoin qκ (qhom1_κ (ιk 1) (ηO h1) hη) h1 (qhom1_θ (ιk 1) (ηO h1) hη) (field_QA hfld)
        (Loc14.mPol [m0, m1]) (Loc14.mPol_monic _) (by rw [Ctr14.natDegree_mPol]; norm_num)
        (by rw [Ctr14.aeval_mPol]; exact hroot) (Ctr14.ind_QA m0 m1) hz
    exact small_int_false qκ (qhom1_κ (ιk 1) (ηO h1) hη) h1 (qhom1_θ (ιk 1) (ηO h1) hη)
      (field_QA hfld) hdisc hcen hres hm hβ ha hb hd ca cb cd hB0 hC0 cB cC hr P hh hD hc
  · -- a cubic centre
    rw [hmE] at hroot
    simp only [entCheck, hmE, Bool.and_eq_true] at hent
    obtain ⟨⟨hcen, hfld⟩, hres⟩ := hent
    have hη := η_cub h1 hroot
    have hdisc : Ctr14.Disc θO := fun z hz =>
      disc_adjoin cκ (chom_κ (ιk 1) (ηO h1) hη) h1 (chom_θ (ιk 1) (ηO h1) hη) (field_Cub hfld)
        (Loc14.mPol [m0, m1, m2]) (Loc14.mPol_monic _) (by rw [Ctr14.natDegree_mPol]; norm_num)
        (by rw [Ctr14.aeval_mPol]; exact hroot) (Ctr14.ind_Cub m0 m1 m2) hz
    exact small_int_false cκ (chom_κ (ιk 1) (ηO h1) hη) h1 (chom_θ (ιk 1) (ηO h1) hη)
      (field_Cub hfld) hdisc hcen hres hm hβ ha hb hd ca cb cd hB0 hC0 cB cC hr P hh hD hc
  · simp [entCheck, hmE] at hent

/-- **No small determinant** at a place, for a regular residue and an integral scalar. -/
theorem no_small_int {m : ℕ} {α β δ : ℤ} (hm : Nat.Coprime 7 m)
    {aq bq dq Bq Cq rq : ℚ} (ha : (aq : C7) * m = α) (hb : (bq : C7) * m = β)
    (hd : (dq : C7) * m = δ) {a0 b0 d0 : ℕ} (ha0 : a0 < 7) (hb0 : b0 < 7) (hd0 : d0 < 7)
    (ca : ‖(aq : C7) - (a0 : C7)‖ < 1) (cb : ‖(bq : C7) - (b0 : C7)‖ < 1)
    (cd : ‖(dq : C7) - (d0 : C7)‖ < 1)
    (hreg : Cen22.regular (a0 : ZMod 7) (b0 : ZMod 7) (d0 : ZMod 7) = true) {B0 C0 : ℕ}
    (hB0 : B0 < 7) (hC0 : C0 < 7) (cB : ‖(Bq : C7) - (B0 : C7)‖ < 1)
    (cC : ‖(Cq : C7) - (C0 : C7)‖ < 1) (hr : ‖(rq : C7)‖ ≤ 1) {x y X Y : C7}
    (P : Asm22.PtFacts (aq : C7) (bq : C7) (dq : C7) (Bq : C7) (Cq : C7) (rq : C7) m α β δ x y
      X Y) : ‖hessDet (aq : C7) bq dq X Y‖ = 1 := by
  -- `b` is a unit
  have hb0z : (b0 : ZMod 7) ≠ 0 := Ctr14.regular_b hreg
  have hb0' : b0 ≠ 0 := fun h => hb0z (by rw [h, Nat.cast_zero])
  have nb0 : ‖(b0 : C7)‖ = 1 := NahmDR.Branch7.C7.norm_natCast_eq_one (coprime_seven hb0 hb0')
  have nb : ‖(bq : C7)‖ = 1 := by
    refine Ctr14.unit_of_close nb0 ?_
    rw [norm_sub_rev]
    exact cb
  have nm : ‖(m : C7)‖ = 1 := NahmDR.Branch7.C7.norm_natCast_eq_one hm
  have hβ : ‖(β : C7)‖ = 1 := by
    rw [← hb, norm_mul, nb, nm, mul_one]
  -- integrality
  have ia : ‖(aq : C7)‖ ≤ 1 := (rat_res_of_close ca).norm_le
  have ib : ‖(bq : C7)‖ ≤ 1 := nb.le
  have id : ‖(dq : C7)‖ ≤ 1 := (rat_res_of_close cd).norm_le
  have iB : ‖(Bq : C7)‖ ≤ 1 := (rat_res_of_close cB).norm_le
  have iC : ‖(Cq : C7)‖ ≤ 1 := (rat_res_of_close cC).norm_le
  have iX : ‖X‖ ≤ 1 := P.uX.le
  have iY : ‖Y‖ ≤ 1 := P.uY.le
  have hle : ‖hessDet (aq : C7) bq dq X Y‖ ≤ 1 := by
    unfold hessDet
    refine Val14.nle_sub ?_ ?_
    · rw [norm_mul]
      exact mul_le_one₀ (nle_add ia iX) (norm_nonneg _) (nle_add id iY)
    · rw [norm_pow]
      exact pow_le_one₀ (norm_nonneg _) ib
  by_contra hne
  have hD : ‖hessDet (aq : C7) bq dq X Y‖ < 1 := lt_of_le_of_ne hle hne
  -- the disc of a centre
  obtain ⟨iR, iA, iJ⟩ := int_vals ia ib id iB iC iX iY
  have hR := Loc14.R_small ia ib id iB iC iX iY P.hD0 hD (Asm22.Psi_zero (P.hl 2 (by decide)))
    iR iA iJ
  have hq := Loc14.q_small ia ib id iB iC (nle_add ia iX) hD hR
  obtain ⟨M, hM, hMa, hMb, hMd⟩ := mat_of_regular ha0 hb0 hd0 hreg
  have hloc : Loc14.locOK M = true := List.all_eq_true.mp Loc14.locOK_all M hM
  obtain ⟨hh, E, hE, θO, hroot, hc⟩ := Loc14.locate ca cb cd nb P.uX P.uX1 P.uY P.uY1 hD hq hloc
    hMa hMb hMd
  subst hMa hMb hMd
  exact small_int_ent hM hE hroot hm hβ ha hb hd ca cb cd hB0 hC0 cB cC hr P hh hD hc

/-! ## The row bound -/

variable {K : Type*} [Field K] [CharZero K] [FiniteDimensional ℚ K]

set_option maxHeartbeats 2000000 in
/-- **Row `U0.int` for an integral scalar.** Let `K = ℚ(x, y)` with the Nahm equations of
`(a b; b d) = (α/m, β/m; β/m, δ/m)`, `m` prime to `7`, a regular residue matrix, integral shifts
`B, C`, `X, 1 + X, Y, 1 + Y` global units, `D ≠ 0`, `λ₁ = r ∈ ℚ` integral at `7` and
`λ₂ = λ₃ = λ₄ = λ₅ = 0`. Then `[K : ℚ] ≤ 4`. -/
theorem finrank_le_four_int {m : ℕ} {α β δ : ℤ} (hm : Nat.Coprime 7 m)
    (aq bq dq Bq Cq rq : ℚ) (haq : aq * m = α) (hbq : bq * m = β) (hdq : dq * m = δ)
    {a0 b0 d0 : ℕ} (ha0 : a0 < 7) (hb0 : b0 < 7) (hd0 : d0 < 7)
    (ca : ‖(aq : C7) - (a0 : C7)‖ < 1) (cb : ‖(bq : C7) - (b0 : C7)‖ < 1)
    (cd : ‖(dq : C7) - (d0 : C7)‖ < 1)
    (hreg : Cen22.regular (a0 : ZMod 7) (b0 : ZMod 7) (d0 : ZMod 7) = true)
    (hB : ‖(Bq : C7)‖ ≤ 1) (hC : ‖(Cq : C7)‖ ≤ 1) (hr : ‖(rq : C7)‖ ≤ 1) {x y : K}
    (hgen : Algebra.adjoin ℚ {x, y} = ⊤) (hx1 : x ≠ 1) (hy1 : y ≠ 1)
    (E1 : (1 - x) ^ m = x ^ α * y ^ β) (E2 : (1 - y) ^ m = x ^ β * y ^ δ)
    (hDK : hessDet (aq : K) (bq : K) (dq : K) (x / (1 - x)) (y / (1 - y)) ≠ 0)
    (hl1 : lam (aq : K) (bq : K) (dq : K) (Bq : K) (Cq : K) (x / (1 - x)) (y / (1 - y)) 1 =
      (rq : K))
    (hl : ∀ j ∈ [2, 3, 4, 5],
      lam (aq : K) (bq : K) (dq : K) (Bq : K) (Cq : K) (x / (1 - x)) (y / (1 - y)) j = 0)
    (gX : Thm221.IsGlobalUnit (x / (1 - x))) (gX1 : Thm221.IsGlobalUnit (1 + x / (1 - x)))
    (gY : Thm221.IsGlobalUnit (y / (1 - y))) (gY1 : Thm221.IsGlobalUnit (1 + y / (1 - y))) :
    Module.finrank ℚ K ≤ 4 := by
  classical
  have h1x : (1 : K) - x ≠ 0 := sub_ne_zero.mpr hx1.symm
  have h1y : (1 : K) - y ≠ 0 := sub_ne_zero.mpr hy1.symm
  have hXx : x / (1 - x) * (1 - x) = x := div_mul_cancel₀ x h1x
  have hYy : y / (1 - y) * (1 - y) = y := div_mul_cancel₀ y h1y
  have h1X1 : (1 + x / (1 - x)) * (1 - x) = 1 := by linear_combination hXx
  have h1Y1 : (1 + y / (1 - y)) * (1 - y) = 1 := by linear_combination hYy
  have hU : ∀ σ : K →ₐ[ℚ] PadicAlgCl 7, ‖Ncap.emb σ x‖ = 1 ∧ ‖Ncap.emb σ (1 - x)‖ = 1 ∧
      ‖Ncap.emb σ y‖ = 1 ∧ ‖Ncap.emb σ (1 - y)‖ = 1 := by
    intro σ
    have aX : ‖Ncap.emb σ (x / (1 - x))‖ = 1 := Thm221.unit_norm_emb gX σ
    have aX1 : ‖Ncap.emb σ (1 + x / (1 - x))‖ = 1 := Thm221.unit_norm_emb gX1 σ
    have aY : ‖Ncap.emb σ (y / (1 - y))‖ = 1 := Thm221.unit_norm_emb gY σ
    have aY1 : ‖Ncap.emb σ (1 + y / (1 - y))‖ = 1 := Thm221.unit_norm_emb gY1 σ
    have n1x : ‖Ncap.emb σ (1 - x)‖ = 1 := by
      have e : Ncap.emb σ (1 + x / (1 - x)) * Ncap.emb σ (1 - x) = 1 := by
        rw [← RingHom.map_mul (Ncap.emb σ), h1X1, RingHom.map_one (Ncap.emb σ)]
      have e2 := congrArg norm e
      rw [norm_mul, aX1, one_mul, norm_one] at e2
      exact e2
    have nx : ‖Ncap.emb σ x‖ = 1 := by
      have e : Ncap.emb σ (x / (1 - x)) * Ncap.emb σ (1 - x) = Ncap.emb σ x := by
        rw [← RingHom.map_mul (Ncap.emb σ), hXx]
      have e2 := congrArg norm e
      rw [norm_mul, aX, n1x, mul_one] at e2
      exact e2.symm
    have n1y : ‖Ncap.emb σ (1 - y)‖ = 1 := by
      have e : Ncap.emb σ (1 + y / (1 - y)) * Ncap.emb σ (1 - y) = 1 := by
        rw [← RingHom.map_mul (Ncap.emb σ), h1Y1, RingHom.map_one (Ncap.emb σ)]
      have e2 := congrArg norm e
      rw [norm_mul, aY1, one_mul, norm_one] at e2
      exact e2
    have ny : ‖Ncap.emb σ y‖ = 1 := by
      have e : Ncap.emb σ (y / (1 - y)) * Ncap.emb σ (1 - y) = Ncap.emb σ y := by
        rw [← RingHom.map_mul (Ncap.emb σ), hYy]
      have e2 := congrArg norm e
      rw [norm_mul, aY, n1y, mul_one] at e2
      exact e2.symm
    exact ⟨nx, n1x, ny, n1y⟩
  have hpt : ∀ σ : K →ₐ[ℚ] PadicAlgCl 7,
      Asm22.PtFacts (aq : C7) (bq : C7) (dq : C7) (Bq : C7) (Cq : C7) (rq : C7) m α β δ
        (Ncap.emb σ x) (Ncap.emb σ y) (Ncap.emb σ (x / (1 - x))) (Ncap.emb σ (y / (1 - y))) :=
    fun σ => Thm221.pt_of aq bq dq Bq Cq rq hx1 hy1 E1 E2 hDK hl1 hl σ (hU σ)
  -- the parameters in `ℂ₇`
  have haC : (aq : C7) * m = α := by
    have h := congrArg (fun q : ℚ => (q : C7)) haq
    simp only [Rat.cast_mul, Rat.cast_natCast, Rat.cast_intCast] at h
    exact h
  have hbC : (bq : C7) * m = β := by
    have h := congrArg (fun q : ℚ => (q : C7)) hbq
    simp only [Rat.cast_mul, Rat.cast_natCast, Rat.cast_intCast] at h
    exact h
  have hdC : (dq : C7) * m = δ := by
    have h := congrArg (fun q : ℚ => (q : C7)) hdq
    simp only [Rat.cast_mul, Rat.cast_natCast, Rat.cast_intCast] at h
    exact h
  -- the residues of the shifts and of the scalar
  obtain ⟨B0, hB0, cB⟩ := UCap.exists_res hB
  obtain ⟨C0, hC0, cC⟩ := UCap.exists_res hC
  obtain ⟨r0, hr0, cr⟩ := UCap.exists_res hr
  -- every place has a unit determinant
  have hDu : ∀ σ : K →ₐ[ℚ] PadicAlgCl 7,
      ‖hessDet (aq : C7) (bq : C7) (dq : C7) (Ncap.emb σ (x / (1 - x)))
        (Ncap.emb σ (y / (1 - y)))‖ = 1 :=
    fun σ => no_small_int hm haC hbC hdC ha0 hb0 hd0 ca cb cd hreg hB0 hC0 cB cC hr (hpt σ)
  have hc := Branch7.card_embeddings (K := K)
  rw [← hc]
  exact DU14.du_card hm haC hbC hdC hB0 hC0 hr0 ca cb cd cB cC cr
    (DU14.matOK_regular ha0 hb0 hd0 hreg)
    (fun σ : K →ₐ[ℚ] PadicAlgCl 7 => Ncap.emb σ x) (fun σ : K →ₐ[ℚ] PadicAlgCl 7 => Ncap.emb σ y)
    (fun σ : K →ₐ[ℚ] PadicAlgCl 7 => Ncap.emb σ (x / (1 - x)))
    (fun σ : K →ₐ[ℚ] PadicAlgCl 7 => Ncap.emb σ (y / (1 - y))) hpt
    (fun σ τ hx hy => Branch7.embedding_ext hgen hx hy) hDu

end NahmDR.Int14
