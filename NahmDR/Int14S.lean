import NahmDR.Int14

/-!
# Proposition 14.7 at any census matrix (Section 14)

"A complete classification of modular Nahm sums of rank two" (arXiv:2611.12868), Section 14,
Proposition 14.7. `Int14.no_small_int` for an arbitrary census matrix `M` (not only a regular
residue): if the jet census holds at every centre of `M` (`hcen`) and the location census
`Loc14.locOK M` holds, then for an integral scalar no embedding has a small determinant. The
proofs are those of `Int14.small_int_ent` and `Int14.no_small_int`.
-/

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 1000000

open Polynomial NahmDR.Strassmann NahmDR.FlatExtra NahmDR.Mod14 NahmDR.Res14 NahmDR.Cen14J
  NahmDR.Cfg14 NahmDR.Ent14

namespace NahmDR.Int14

/-- `small_int_ent` with the census fact at the centre as a hypothesis (any matrix residue). -/
theorem small_int_ent' {M : CMat} {E : CEnt}
    (hent : (entCheck (M.a : F7) (M.b : F7) (M.d : F7) (rtAt (pt3 (M.a : F7) (M.b : F7) (M.d : F7)))
      E).1 = true) {θO : C7}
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


/-- **No small determinant** at a place, at a census matrix and for an integral scalar. -/
theorem no_small_int' {m : ℕ} {α β δ : ℤ} (hm : Nat.Coprime 7 m)
    {aq bq dq Bq Cq rq : ℚ} (ha : (aq : C7) * m = α) (hb : (bq : C7) * m = β)
    (hd : (dq : C7) * m = δ) {a0 b0 d0 : ℕ} (ha0 : a0 < 7) (hb0 : b0 < 7) (hd0 : d0 < 7)
    (ca : ‖(aq : C7) - (a0 : C7)‖ < 1) (cb : ‖(bq : C7) - (b0 : C7)‖ < 1)
    (cd : ‖(dq : C7) - (d0 : C7)‖ < 1)
    (hb0z : (b0 : ZMod 7) ≠ 0) {M : CMat} (hMa : M.a = a0) (hMb : M.b = b0) (hMd : M.d = d0)
    (hcen : ∀ E ∈ M.ents,
      (entCheck (M.a : F7) (M.b : F7) (M.d : F7) (rtAt (pt3 (M.a : F7) (M.b : F7) (M.d : F7)))
        E).1 = true)
    (hloc : Loc14.locOK M = true) {B0 C0 : ℕ}
    (hB0 : B0 < 7) (hC0 : C0 < 7) (cB : ‖(Bq : C7) - (B0 : C7)‖ < 1)
    (cC : ‖(Cq : C7) - (C0 : C7)‖ < 1) (hr : ‖(rq : C7)‖ ≤ 1) {x y X Y : C7}
    (P : Asm22.PtFacts (aq : C7) (bq : C7) (dq : C7) (Bq : C7) (Cq : C7) (rq : C7) m α β δ x y
      X Y) : ‖hessDet (aq : C7) bq dq X Y‖ = 1 := by
  -- `b` is a unit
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
  obtain ⟨hh, E, hE, θO, hroot, hc⟩ := Loc14.locate ca cb cd nb P.uX P.uX1 P.uY P.uY1 hD hq hloc
    hMa hMb hMd
  subst hMa hMb hMd
  exact small_int_ent' (hcen E hE) hroot hm hβ ha hb hd ca cb cd hB0 hC0 cB cC hr P hh hD hc

end NahmDR.Int14
