import NahmDR.Pole14

/-!
# Proposition 14.8 at any census matrix (Section 14)

"A complete classification of modular Nahm sums of rank two" (arXiv:2611.12868), Section 14,
Proposition 14.8. `Pole14.pole_ent` and `Pole14.pole_place` for an arbitrary census matrix `M`
(not only a regular residue): the jet census at the centres of `M` (`hcen`), the location census
(`hloc`), no non-Eisenstein flag and no killed shift residue (`hnon`, `hkl`), and `b` a unit
(`hb0z`). The proofs are those of `Pole14`, without the two branches that the flags and kills
need.
-/

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 1000000

open Polynomial NahmDR.Strassmann NahmDR.FlatExtra NahmDR.Mod14 NahmDR.Res14 NahmDR.Cen14J
  NahmDR.Cfg14 NahmDR.Ent14

namespace NahmDR.Pole14

/-- `pole_ent` with the census fact at the centre as a hypothesis (any matrix residue). -/
theorem pole_ent' {M : CMat} {E : CEnt}
    (hent : (entCheck (M.a : F7) (M.b : F7) (M.d : F7) (rtAt (pt3 (M.a : F7) (M.b : F7) (M.d : F7)))
      E).1 = true) {θO : C7}
    (hroot : mev E.m θO = 0) {m : ℕ} {α β δ : ℤ} (hm : Nat.Coprime 7 m) (hβ : ‖(β : C7)‖ = 1)
    {aq bq dq Bq Cq rq : ℚ} (ha : (aq : C7) * m = α) (hb : (bq : C7) * m = β)
    (hd : (dq : C7) * m = δ) (ca : ‖(aq : C7) - (M.a : C7)‖ < 1)
    (cb : ‖(bq : C7) - (M.b : C7)‖ < 1) (cd : ‖(dq : C7) - (M.d : C7)‖ < 1) {B0 C0 : ℕ}
    (hB0 : B0 < 7) (hC0 : C0 < 7) (cB : ‖(Bq : C7) - (B0 : C7)‖ < 1)
    (cC : ‖(Cq : C7) - (C0 : C7)‖ < 1) {mr : ℕ} (hmr : 1 ≤ mr) (hr : ‖(rq : C7)‖ = 7 ^ mr)
    {x y X Y : C7}
    (P : Asm22.PtFacts (aq : C7) (bq : C7) (dq : C7) (Bq : C7) (Cq : C7) (rq : C7) m α β δ x y
      X Y)
    (hh : ‖(aq : C7) + X‖ = 1) (hD : ‖hessDet (aq : C7) bq dq X Y‖ < 1)
    (hc : ‖(aq : C7) + X - θO‖ < 1) :
    Ctr14.Disc θO ∧ ‖Cubic22.qcub (aq : C7) bq dq θO‖ ≤ 7⁻¹ ∧
      ‖Cubic22.dqcub (aq : C7) bq dq θO‖ = 1 ∧
      (‖(aq : C7) + X - θO‖ ^ 2 ≤ 7⁻¹ → False) ∧ mr = 1 ∧
      ∀ {k : ℕ}, k < 6 → Rg (ιk 1) ((k + 1 : ℕ) : F7) (7 * (rq : C7)) →
        ((entCheck (M.a : F7) (M.b : F7) (M.d : F7)
          (rtAt (pt3 (M.a : F7) (M.b : F7) (M.d : F7))) E).2.getD (7 * B0 + C0) []).getD k
            true = false := by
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
    simp only [entCheck, hmE]
    exact ⟨hdisc, pole_core (ψ := ιk 1) (RingHom.id F7) (fun x => rfl) h1 hθ field_F7 hdisc hcen
      hres hm hβ ha hb hd ca cb cd hB0 hC0 cB cC hmr hr P hh hD hc⟩
  · -- a quadratic centre
    rw [hmE] at hroot
    simp only [entCheck, hmE, Bool.and_eq_true] at hent
    obtain ⟨⟨hcen, hfld⟩, hres⟩ := hent
    have hη := η_quad h1 hroot
    have hdisc : Ctr14.Disc θO := fun z hz =>
      disc_adjoin qκ (qhom1_κ (ιk 1) (ηO h1) hη) h1 (qhom1_θ (ιk 1) (ηO h1) hη) (field_QA hfld)
        (Loc14.mPol [m0, m1]) (Loc14.mPol_monic _) (by rw [Ctr14.natDegree_mPol]; norm_num)
        (by rw [Ctr14.aeval_mPol]; exact hroot) (Ctr14.ind_QA m0 m1) hz
    simp only [entCheck, hmE]
    exact ⟨hdisc, pole_core qκ (qhom1_κ (ιk 1) (ηO h1) hη) h1 (qhom1_θ (ιk 1) (ηO h1) hη)
      (field_QA hfld) hdisc hcen hres hm hβ ha hb hd ca cb cd hB0 hC0 cB cC hmr hr P hh hD hc⟩
  · -- a cubic centre
    rw [hmE] at hroot
    simp only [entCheck, hmE, Bool.and_eq_true] at hent
    obtain ⟨⟨hcen, hfld⟩, hres⟩ := hent
    have hη := η_cub h1 hroot
    have hdisc : Ctr14.Disc θO := fun z hz =>
      disc_adjoin cκ (chom_κ (ιk 1) (ηO h1) hη) h1 (chom_θ (ιk 1) (ηO h1) hη) (field_Cub hfld)
        (Loc14.mPol [m0, m1, m2]) (Loc14.mPol_monic _) (by rw [Ctr14.natDegree_mPol]; norm_num)
        (by rw [Ctr14.aeval_mPol]; exact hroot) (Ctr14.ind_Cub m0 m1 m2) hz
    simp only [entCheck, hmE]
    exact ⟨hdisc, pole_core cκ (chom_κ (ιk 1) (ηO h1) hη) h1 (chom_θ (ιk 1) (ηO h1) hη)
      (field_Cub hfld) hdisc hcen hres hm hβ ha hb hd ca cb cd hB0 hC0 cB cC hmr hr P hh hD hc⟩
  · simp [entCheck, hmE] at hent

/-- `pole_place` for a census matrix with no flagged centre and no killed shift residue (any
matrix residue with `b` a unit). -/
theorem pole_place' {m : ℕ} {α β δ : ℤ} (hm : Nat.Coprime 7 m)
    {aq bq dq Bq Cq rq : ℚ} (ha : (aq : C7) * m = α) (hb : (bq : C7) * m = β)
    (hd : (dq : C7) * m = δ) {M : CMat}
    (hcen : ∀ E ∈ M.ents, (entCheck (M.a : F7) (M.b : F7) (M.d : F7)
      (rtAt (pt3 (M.a : F7) (M.b : F7) (M.d : F7))) E).1 = true)
    (hloc : Loc14.locOK M = true) (hnon : ∀ E ∈ M.ents, E.nonE = false)
    (hkl : ∀ E ∈ M.ents, E.kill = []) (ha0 : M.a < 7) (hb0 : M.b < 7)
    (hd0 : M.d < 7) (ca : ‖(aq : C7) - (M.a : C7)‖ < 1) (cb : ‖(bq : C7) - (M.b : C7)‖ < 1)
    (cd : ‖(dq : C7) - (M.d : C7)‖ < 1)
    (hb0z : (M.b : ZMod 7) ≠ 0) {B0 C0 : ℕ}
    (hB0 : B0 < 7) (hC0 : C0 < 7) (cB : ‖(Bq : C7) - (B0 : C7)‖ < 1)
    (cC : ‖(Cq : C7) - (C0 : C7)‖ < 1) {mr : ℕ} (hmr : 1 ≤ mr) (hr : ‖(rq : C7)‖ = 7 ^ mr)
    {x y X Y : C7}
    (P : Asm22.PtFacts (aq : C7) (bq : C7) (dq : C7) (Bq : C7) (Cq : C7) (rq : C7) m α β δ x y
      X Y) :
    ∃ E ∈ M.ents, ∃ θO : C7, mev E.m θO = 0 ∧ ‖(aq : C7) + X - θO‖ < 1 ∧
      ‖(aq : C7) + X‖ = 1 ∧ ‖hessDet (aq : C7) bq dq X Y‖ < 1 ∧ Ctr14.Disc θO ∧
      ‖Cubic22.qcub (aq : C7) bq dq θO‖ ≤ 7⁻¹ ∧ ‖Cubic22.dqcub (aq : C7) bq dq θO‖ = 1 ∧
      (‖(aq : C7) + X - θO‖ ^ 2 ≤ 7⁻¹ → False) ∧ mr = 1 ∧
      ∀ {k : ℕ}, k < 6 → Rg (ιk 1) ((k + 1 : ℕ) : F7) (7 * (rq : C7)) →
        openAt (E, entCheck (M.a : F7) (M.b : F7) (M.d : F7)
          (rtAt (pt3 (M.a : F7) (M.b : F7) (M.d : F7))) E) (7 * B0 + C0) k = true := by
  -- `b` is a unit
  have hb0' : M.b ≠ 0 := fun h => hb0z (by rw [h, Nat.cast_zero])
  have nb0 : ‖(M.b : C7)‖ = 1 := NahmDR.Branch7.C7.norm_natCast_eq_one (coprime_seven hb0 hb0')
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
  -- a small determinant
  have hr1 : 1 < ‖(rq : C7)‖ := by
    rw [hr]
    exact one_lt_pow₀ (by norm_num) (by omega)
  have hD : ‖hessDet (aq : C7) bq dq X Y‖ < 1 := pole_small P ia ib id iB iC hr1
  -- the disc of a centre
  obtain ⟨iR, iA, iJ⟩ := Int14.int_vals ia ib id iB iC iX iY
  have hR := Loc14.R_small ia ib id iB iC iX iY P.hD0 hD (Asm22.Psi_zero (P.hl 2 (by decide)))
    iR iA iJ
  have hq := Loc14.q_small ia ib id iB iC (nle_add ia iX) hD hR
  obtain ⟨hh, E, hE, θO, hroot, hc⟩ := Loc14.locate ca cb cd nb P.uX P.uX1 P.uY P.uY1 hD hq hloc
    rfl rfl rfl
  obtain ⟨hdisc, hq0, hdq0, hsq, hm1, hmask⟩ :=
    pole_ent' (hcen E hE) hroot hm hβ ha hb hd ca cb cd hB0 hC0 cB cC hmr hr P hh hD hc
  refine ⟨E, hE, θO, hroot, hc, hh, hD, hdisc, hq0, hdq0, hsq, hm1, fun {k} hk hr' => ?_⟩
  -- the point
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
  have nθ : ‖θO‖ = 1 := Ctr14.unit_of_close hh hc
  -- the digits
  have ja : Nat.Coprime 7 aq.den := SemTr14.coprime_den_of_norm_le ia
  have jb : Nat.Coprime 7 bq.den := SemTr14.coprime_den_of_norm_le ib
  have jd : Nat.Coprime 7 dq.den := SemTr14.coprime_den_of_norm_le id
  have jB : Nat.Coprime 7 Bq.den := SemTr14.coprime_den_of_norm_le iB
  have jC : Nat.Coprime 7 Cq.den := SemTr14.coprime_den_of_norm_le iC
  have da : (qmod 2 aq).val % 7 = M.a := Eis14N.digit2 ja ha0 ca
  have db : (qmod 2 bq).val % 7 = M.b := Eis14N.digit2 jb hb0 cb
  have dd : (qmod 2 dq).val % 7 = M.d := Eis14N.digit2 jd hd0 cd
  have dB : (qmod 2 Bq).val % 7 = B0 := Eis14N.digit2 jB hB0 cB
  have dC : (qmod 2 Cq).val % 7 = C0 := Eis14N.digit2 jC hC0 cC
  have hpsi2 : Psi (aq : C7) bq dq Bq Cq (x / (1 - x)) (y / (1 - y)) 2 = 0 := by
    rw [hXd, hYd]
    exact Asm22.Psi_zero (P.hl 2 (by decide))
  -- not a flagged centre
  have hnE : E.nonE = false := hnon E hE
  -- not a killed shift residue
  have e1 : (7 * B0 + C0) / 7 = B0 := by omega
  have e2 : (7 * B0 + C0) % 7 = C0 := by omega
  have hkill : E.kill.contains ((7 * B0 + C0) / 7, (7 * B0 + C0) % 7) = false := by
    rw [hkl E hE]
    rfl
  exact openAt_true hnE hkill (hmask hk hr')

end NahmDR.Pole14
