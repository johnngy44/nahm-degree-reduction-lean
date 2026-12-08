import NahmDR.Eis14
import NahmDR.Ctr14
import NahmDR.Cen14N
import NahmDR.Cen14All
import NahmDR.Cen14QAll

/-!
# Non-Eisenstein centres and killed shifts at a point (Section 14)

"A complete classification of modular Nahm sums of rank two" (arXiv:2611.12868), Section 14.

* `digit2`: the first `7`-adic digit of a `7`-integral rational close to `a₀ < 7` is `a₀`.
* `noneis_eps`: at an entry of `Cen14N.nonEnts`, with one solution in the residue disc, the
  Eisenstein quantity `ε = bη₁ - Hη₂` of `Ctr14` at the lift `H` has `‖ε‖ ≤ 1/49` (the proof of
  `Eis14.eis_ent`, with `jdv 2` in place of `val1`).
* `kill_rat`, `kill_q`: at an entry of `Cen14.ratEnts` / `Cen14Q.qEnts` no solution in the
  residue disc has `Ψ₂ = 0` (`Eis14.t2_full`, `Eis14.tq_full`).
-/

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 1600000

open PowerSeries NahmDR.Strassmann NahmDR.Branch7 NahmDR.Gauss7 NahmDR.FlatExtra NahmDR.Mod14
  NahmDR.Img14 NahmDR.Curve14 NahmDR.Jet14 NahmDR.Cen14 NahmDR.Cen14Q NahmDR.Cen14E
  NahmDR.Cen14C NahmDR.Cubic22 NahmDR.Soft22 NahmDR.Disc14 NahmDR.Brg14 NahmDR.Brg14Q
  NahmDR.Eis14

namespace NahmDR.Eis14N

/-! ## Digits -/

theorem digit_eq {s a0 : ℕ} (hs : s < 7) (ha : a0 < 7) (h : ‖(s : C7) - (a0 : C7)‖ < 1) :
    s = a0 := by
  by_contra hne
  rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
  · have e : (a0 : C7) - (s : C7) = ((a0 - s : ℕ) : C7) := by
      rw [Nat.cast_sub hlt.le]
    have hc : Nat.Coprime 7 (a0 - s) := Ent14.coprime_seven (by omega) (by omega)
    have n1 := C7.norm_natCast_eq_one hc
    rw [← e, norm_sub_rev] at n1
    linarith
  · have e : (s : C7) - (a0 : C7) = ((s - a0 : ℕ) : C7) := by
      rw [Nat.cast_sub hlt.le]
    have hc : Nat.Coprime 7 (s - a0) := Ent14.coprime_seven (by omega) (by omega)
    have n1 := C7.norm_natCast_eq_one hc
    rw [← e] at n1
    linarith

/-- **The first digit** of a `7`-integral rational close to `a₀ < 7`. -/
theorem digit2 {q : ℚ} (hq : Nat.Coprime 7 q.den) {a0 : ℕ} (ha0 : a0 < 7)
    (hc : ‖(q : C7) - (a0 : C7)‖ < 1) : (qmod 2 q).val % 7 = a0 := by
  have h : πk 2 (qO q hq) = πk 2 ((((qmod 2 q).val : ℕ) : O7)) := by
    rw [πk_qO, ← ιk_natCast, ZMod.natCast_zmod_val]
  rw [πk_eq, coe_qO] at h
  generalize (qmod 2 q).val = v at h ⊢
  have e : (((v : ℕ) : O7) : C7) = ((v : ℕ) : C7) := rfl
  rw [e] at h
  have hv : ((v : ℕ) : C7) = 7 * ((v / 7 : ℕ) : C7) + ((v % 7 : ℕ) : C7) := by
    have e2 := congrArg (fun n : ℕ => (n : C7)) (Nat.div_add_mod v 7)
    simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] at e2
    exact e2.symm
  have h7 : ‖(7 : C7) * ((v / 7 : ℕ) : C7)‖ ≤ 7⁻¹ := by
    have h' := norm_nat_dvd7 (m := 7 * (v / 7)) (dvd_mul_right 7 _)
    rw [Nat.cast_mul, Nat.cast_ofNat] at h'
    exact h'
  have hlt : ‖((v % 7 : ℕ) : C7) - (a0 : C7)‖ < 1 := by
    have ee : ((v % 7 : ℕ) : C7) - (a0 : C7) =
        ((q : C7) - (a0 : C7)) - ((q : C7) - ((v : ℕ) : C7)) - 7 * ((v / 7 : ℕ) : C7) := by
      rw [hv]
      ring
    rw [ee]
    exact Val14.nlt_sub (Val14.nlt_sub hc (lt_of_le_of_lt h (by norm_num)))
      (lt_of_le_of_lt h7 (by norm_num))
  exact digit_eq (Nat.mod_lt _ (by norm_num)) ha0 hlt

/-! ## The base point at a lift -/

theorem bx_eq (aq : ℚ) (H : ℕ) : Ctr14.bx aq (H : C7) = xc H (aq : C7) := by
  simp only [Ctr14.bx, Ctr14.bX, xc, Xc, div_eq_mul_inv]

theorem byy_eq (bq dq : ℚ) (H : ℕ) : Ctr14.byy bq dq (H : C7) = yc H (bq : C7) (dq : C7) := by
  simp only [Ctr14.byy, Ctr14.bY, yc, Yc, div_eq_mul_inv, sq]

theorem bxq_eq (aq : ℚ) (θ : O7) : Ctr14.bx aq (θ : C7) = xq θ (aq : C7) := by
  simp only [Ctr14.bx, Ctr14.bX, xq, Xq, div_eq_mul_inv]

theorem byq_eq (bq dq : ℚ) (θ : O7) : Ctr14.byy bq dq (θ : C7) = yq θ (bq : C7) (dq : C7) := by
  simp only [Ctr14.byy, Ctr14.bY, yq, Yq, div_eq_mul_inv, sq]

/-! ## A non-Eisenstein entry -/

/-- **The Eisenstein quantity at a non-Eisenstein entry** is divisible by `49`. -/
theorem noneis_eps (E : Ent) (hN : Cen14N.nChk E = true)
    {aQ bQ dQ : ℚ} (ia : Nat.Coprime 7 aQ.den) (ib : Nat.Coprime 7 bQ.den)
    (idd : Nat.Coprime 7 dQ.den)
    (da : (qmod 2 aQ).val % 7 = E.a) (db : (qmod 2 bQ).val % 7 = E.b)
    (dd : (qmod 2 dQ).val % 7 = E.d)
    {m : ℕ} {α β δ : ℤ} (hm : Nat.Coprime 7 m) (ha : (aQ : C7) * m = α)
    (hb : (bQ : C7) * m = β) (hd : (dQ : C7) * m = δ)
    {p1 p2 : C7} (Ep1 : (1 - p1) ^ m = p1 ^ α * p2 ^ β) (Ep2 : (1 - p2) ^ m = p1 ^ β * p2 ^ δ)
    (cx : ‖p1 - xc E.H aQ‖ < 1) (cy : ‖p2 - yc E.H bQ dQ‖ < 1) :
    ‖Ctr14.epsC m α β δ aQ bQ dQ (E.H : C7)‖ ≤ 7⁻¹ ^ 2 := by
  obtain ⟨cH, iX, iY, jξx, jξy, jξ1x, jξ1y, jE, -⟩ := Cen14N.nChk_spec hN
  -- the digit vector
  obtain ⟨u, hu⟩ : ∃ u : U5, u = digs aQ bQ dQ 0 0 := ⟨_, rfl⟩
  have u0e : u.u0 = ((dig2 aQ : ℕ) : B3) := by rw [hu]; rfl
  have u1e : u.u1 = ((dig2 bQ : ℕ) : B3) := by rw [hu]; rfl
  have u2e : u.u2 = ((dig2 dQ : ℕ) : B3) := by rw [hu]; rfl
  have Ra : R2 (ψ2 u) (pa E) (aQ : C7) := R2_par ia da u (by rw [ev_pa, u0e])
  have Rb : R2 (ψ2 u) (pb E) (bQ : C7) := R2_par ib db u (by rw [ev_pb, u1e])
  have Rd : R2 (ψ2 u) (pd E) (dQ : C7) := R2_par idd dd u (by rw [ev_pd, u2e])
  have hH : (E.H : B3) * (E.H : B3)⁻¹ = 1 := beq_iff_eq.mp cH
  have RH : R2 (ψ2 u) (J5.const (E.H : B3)) (E.H : C7) := R2_constNat u E.H
  have hHH : J5.const (E.H : B3) * J5.const ((E.H : B3)⁻¹) = 1 := by
    rw [const_mul, hH, const_one]
  have RHi : R2 (ψ2 u) (J5.const ((E.H : B3)⁻¹)) ((E.H : C7))⁻¹ := RH.inv hHH
  -- the centre
  have RX : R2 (ψ2 u) (X0 E) (Xc E.H aQ) := RH.sub Ra
  have RY : R2 (ψ2 u) (Y0 E) (Yc E.H bQ dQ) := ((Rb.mul Rb).mul RHi).sub Rd
  have hiX := invOK_spec iX
  have hiY := invOK_spec iY
  have R1X : R2 (ψ2 u) (1 + X0 E) (1 + Xc E.H aQ) := R2.one.add RX
  have R1Y : R2 (ψ2 u) (1 + Y0 E) (1 + Yc E.H bQ dQ) := R2.one.add RY
  have Rx0 : R2 (ψ2 u) (x0 E) (xc E.H aQ) := RX.mul (R1X.inv hiX)
  have Ry0 : R2 (ψ2 u) (y0 E) (yc E.H bQ dQ) := RY.mul (R1Y.inv hiY)
  -- the principal units
  obtain ⟨ξxO, hξxO, πξx⟩ := (Rx0.pow 6).sub (R2.one (ψ := ψ2 u))
  obtain ⟨ξyO, hξyO, πξy⟩ := (Ry0.pow 6).sub (R2.one (ψ := ψ2 u))
  obtain ⟨ξ1xO, hξ1xO, πξ1x⟩ := (((R2.one (ψ := ψ2 u)).sub Rx0).pow 6).sub (R2.one (ψ := ψ2 u))
  obtain ⟨ξ1yO, hξ1yO, πξ1y⟩ := (((R2.one (ψ := ψ2 u)).sub Ry0).pow 6).sub (R2.one (ψ := ψ2 u))
  have nξx : ‖(ξxO : C7)‖ ≤ 7⁻¹ := by
    have h := norm_ψ2 (by norm_num : 1 ≤ 2) πξx (jdv_M7 jξx u)
    rwa [pow_one] at h
  have nξy : ‖(ξyO : C7)‖ ≤ 7⁻¹ := by
    have h := norm_ψ2 (by norm_num : 1 ≤ 2) πξy (jdv_M7 jξy u)
    rwa [pow_one] at h
  have nξ1x : ‖(ξ1xO : C7)‖ ≤ 7⁻¹ := by
    have h := norm_ψ2 (by norm_num : 1 ≤ 2) πξ1x (jdv_M7 jξ1x u)
    rwa [pow_one] at h
  have nξ1y : ‖(ξ1yO : C7)‖ ≤ 7⁻¹ := by
    have h := norm_ψ2 (by norm_num : 1 ≤ 2) πξ1y (jdv_M7 jξ1y u)
    rwa [pow_one] at h
  have hx : ‖(ξxO : C7)‖ < 1 := lt_of_le_of_lt nξx (by norm_num)
  have hy : ‖(ξyO : C7)‖ < 1 := lt_of_le_of_lt nξy (by norm_num)
  have h1x : ‖(ξ1xO : C7)‖ < 1 := lt_of_le_of_lt nξ1x (by norm_num)
  have h1y : ‖(ξ1yO : C7)‖ < 1 := lt_of_le_of_lt nξ1y (by norm_num)
  have ex : 1 + (ξxO : C7) = xc E.H aQ ^ 6 := by rw [hξxO]; ring
  have ey : 1 + (ξyO : C7) = yc E.H bQ dQ ^ 6 := by rw [hξyO]; ring
  have e1x : 1 + (ξ1xO : C7) = (1 - xc E.H aQ) ^ 6 := by rw [hξ1xO]; ring
  have e1y : 1 + (ξ1yO : C7) = (1 - yc E.H bQ dQ) ^ 6 := by rw [hξ1yO]; ring
  have nx0 : ‖xc E.H aQ‖ = 1 := norm_one_of_pow6 ex.symm hx
  have ny0 : ‖yc E.H bQ dQ‖ = 1 := norm_one_of_pow6 ey.symm hy
  have n1x0 : ‖1 - xc E.H aQ‖ = 1 := norm_one_of_pow6 e1x.symm h1x
  have n1y0 : ‖1 - yc E.H bQ dQ‖ = 1 := norm_one_of_pow6 e1y.symm h1y
  have h1x00 := ne_zero_of_norm_one n1x0
  have h1y00 := ne_zero_of_norm_one n1y0
  -- the defects
  obtain ⟨η1, hη1⟩ : ∃ η : C7,
      η = xc E.H aQ ^ α * yc E.H bQ dQ ^ β / (1 - xc E.H aQ) ^ m - 1 := ⟨_, rfl⟩
  obtain ⟨η2, hη2⟩ : ∃ η : C7,
      η = xc E.H aQ ^ β * yc E.H bQ dQ ^ δ / (1 - yc E.H bQ dQ) ^ m - 1 := ⟨_, rfl⟩
  have E10 : xc E.H aQ ^ α * yc E.H bQ dQ ^ β = (1 + η1) * (1 - xc E.H aQ) ^ m := by
    rw [hη1, show (1 : C7) + (xc E.H aQ ^ α * yc E.H bQ dQ ^ β / (1 - xc E.H aQ) ^ m - 1) =
      xc E.H aQ ^ α * yc E.H bQ dQ ^ β / (1 - xc E.H aQ) ^ m by ring,
      div_mul_cancel₀ _ (pow_ne_zero m h1x00)]
  have E20 : xc E.H aQ ^ β * yc E.H bQ dQ ^ δ = (1 + η2) * (1 - yc E.H bQ dQ) ^ m := by
    rw [hη2, show (1 : C7) + (xc E.H aQ ^ β * yc E.H bQ dQ ^ δ / (1 - yc E.H bQ dQ) ^ m - 1) =
      xc E.H aQ ^ β * yc E.H bQ dQ ^ δ / (1 - yc E.H bQ dQ) ^ m by ring,
      div_mul_cancel₀ _ (pow_ne_zero m h1y00)]
  have c1x : ‖(1 - p1) - (1 - xc E.H aQ)‖ < 1 := by
    rw [show (1 - p1) - (1 - xc E.H aQ) = -(p1 - xc E.H aQ) by ring, norm_neg]
    exact cx
  have c1y : ‖(1 - p2) - (1 - yc E.H bQ dQ)‖ < 1 := by
    rw [show (1 - p2) - (1 - yc E.H bQ dQ) = -(p2 - yc E.H bQ dQ) by ring, norm_neg]
    exact cy
  have lt1 := eta_lt_one nx0 ny0 n1x0 E10 Ep1 cx cy c1x
  have lt2 := eta_lt_one nx0 ny0 n1y0 E20 Ep2 cx cy c1y
  have hQ6 : Nat.Coprime 7 6 := by norm_num
  obtain ⟨n1, l1⟩ := eta_lin hQ6 h1x00 lt1 E10 nξx nξy nξ1x ex ey e1x
  obtain ⟨n2, l2⟩ := eta_lin hQ6 h1y00 lt2 E20 nξx nξy nξ1y ex ey e1y
  -- the Eisenstein quantity of the census: divisible by `49`
  have Rξx : R2 (ψ2 u) (ξx E) (ξxO : C7) := ⟨ξxO, rfl, πξx⟩
  have Rξy : R2 (ψ2 u) (ξy E) (ξyO : C7) := ⟨ξyO, rfl, πξy⟩
  have Rξ1x : R2 (ψ2 u) (ξ1x E) (ξ1xO : C7) := ⟨ξ1xO, rfl, πξ1x⟩
  have Rξ1y : R2 (ψ2 u) (ξ1y E) (ξ1yO : C7) := ⟨ξ1yO, rfl, πξ1y⟩
  obtain ⟨cE, hcE⟩ : ∃ c : C7, c = (bQ : C7) * ((aQ : C7) * ξxO + (bQ : C7) * ξyO - ξ1xO) -
      (E.H : C7) * ((bQ : C7) * ξxO + (dQ : C7) * ξyO - ξ1yO) := ⟨_, rfl⟩
  have RE : R2 (ψ2 u) (ejR E) cE := by
    rw [hcE]
    exact (Rb.mul (((Ra.mul Rξx).add (Rb.mul Rξy)).sub Rξ1x)).sub
      (RH.mul (((Rb.mul Rξx).add (Rd.mul Rξy)).sub Rξ1y))
  obtain ⟨zE, hzE, πzE⟩ := RE
  have nE : ‖(zE : C7)‖ ≤ 7⁻¹ ^ 2 := norm_ψ2 (le_refl 2) πzE (jdv_M7 jE u)
  rw [hzE] at nE
  -- `ε` is `bη₁ - Hη₂`
  have he1 : Ctr14.eta1 m α β aQ bQ dQ (E.H : C7) = η1 := by
    rw [hη1]
    unfold Ctr14.eta1
    rw [bx_eq, byy_eq]
  have he2 : Ctr14.eta2 m β δ aQ bQ dQ (E.H : C7) = η2 := by
    rw [hη2]
    unfold Ctr14.eta2
    rw [bx_eq, byy_eq]
  have hε : Ctr14.epsC m α β δ aQ bQ dQ (E.H : C7) = (bQ : C7) * η1 - (E.H : C7) * η2 := by
    unfold Ctr14.epsC
    rw [he1, he2]
  rw [hε]
  -- `6(bη₁ - Hη₂) ≡ m·cE` modulo `49`
  have nb1 : ‖(bQ : C7)‖ ≤ 1 := norm_rat_le ib
  have nH1 : ‖(E.H : C7)‖ ≤ 1 := norm_nat_le E.H
  have hL : ((6 : ℕ) : C7) * ((bQ : C7) * η1 - (E.H : C7) * η2) - (m : C7) * cE =
      (bQ : C7) * (((6 : ℕ) : C7) * η1 - ((α : C7) * (ξxO : C7) + (β : C7) * (ξyO : C7) -
        (m : C7) * (ξ1xO : C7))) -
      (E.H : C7) * (((6 : ℕ) : C7) * η2 - ((β : C7) * (ξxO : C7) + (δ : C7) * (ξyO : C7) -
        (m : C7) * (ξ1yO : C7))) := by
    rw [hcE, ← ha, ← hb, ← hd]
    ring
  have herr : ‖((6 : ℕ) : C7) * ((bQ : C7) * η1 - (E.H : C7) * η2) - (m : C7) * cE‖ ≤
      7⁻¹ ^ 2 := by
    rw [hL]
    refine nle_sub' ?_ ?_
    · rw [norm_mul]
      exact (mul_le_of_le_one_left (norm_nonneg _) nb1).trans l1
    · rw [norm_mul]
      exact (mul_le_of_le_one_left (norm_nonneg _) nH1).trans l2
  have nmE : ‖(m : C7) * cE‖ ≤ 7⁻¹ ^ 2 := by
    rw [norm_mul, C7.norm_natCast_eq_one hm, one_mul]
    exact nE
  have n6 : ‖((6 : ℕ) : C7) * ((bQ : C7) * η1 - (E.H : C7) * η2)‖ ≤ 7⁻¹ ^ 2 := by
    have e : ((6 : ℕ) : C7) * ((bQ : C7) * η1 - (E.H : C7) * η2) = (m : C7) * cE +
        (((6 : ℕ) : C7) * ((bQ : C7) * η1 - (E.H : C7) * η2) - (m : C7) * cE) := by ring
    rw [e]
    exact nle_add nmE herr
  rwa [norm_mul, C7.norm_natCast_eq_one hQ6, one_mul] at n6

/-! ## Killed shift residues -/

/-- **A killed rational entry**: no solution in its residue disc has `Ψ₂ = 0`. -/
theorem kill_rat {E : Ent} (hE : E ∈ ratEnts)
    {aQ bQ dQ BQ CQ : ℚ} (ia : Nat.Coprime 7 aQ.den) (ib : Nat.Coprime 7 bQ.den)
    (idd : Nat.Coprime 7 dQ.den) (iB : Nat.Coprime 7 BQ.den) (iC : Nat.Coprime 7 CQ.den)
    (da : (qmod 2 aQ).val % 7 = E.a) (db : (qmod 2 bQ).val % 7 = E.b)
    (dd : (qmod 2 dQ).val % 7 = E.d) (dB : (qmod 2 BQ).val % 7 = E.B)
    (dC : (qmod 2 CQ).val % 7 = E.C)
    {m : ℕ} {α β δ : ℤ} (hm : Nat.Coprime 7 m) (ha : (aQ : C7) * m = α)
    (hb : (bQ : C7) * m = β) (hd : (dQ : C7) * m = δ)
    {p1 p2 : C7} (Ep1 : (1 - p1) ^ m = p1 ^ α * p2 ^ β) (Ep2 : (1 - p2) ^ m = p1 ^ β * p2 ^ δ)
    (cx : ‖p1 - xc E.H aQ‖ < 1) (cy : ‖p2 - yc E.H bQ dQ‖ < 1)
    (h2 : Psi (aQ : C7) bQ dQ BQ CQ (p1 / (1 - p1)) (p2 / (1 - p2)) 2 = 0) : False := by
  have hck := ratEnts_ok E hE
  have hEe : eChk E = true := List.all_eq_true.mp rat_e E hE
  have hC : cChk E = true := List.all_eq_true.mp rat_c E hE
  have hS : ∀ p ∈ ({(p1, p2)} : Finset (C7 × C7)),
      (1 - p.1) ^ m = p.1 ^ α * p.2 ^ β ∧ (1 - p.2) ^ m = p.1 ^ β * p.2 ^ δ ∧
        ‖p.1 - xc E.H aQ‖ < 1 ∧ ‖p.2 - yc E.H bQ dQ‖ < 1 := by
    intro p hp
    rw [Finset.mem_singleton] at hp
    subst hp
    exact ⟨Ep1, Ep2, cx, cy⟩
  exact t2_full E hck hEe hC ia ib idd iB iC da db dd dB dC hm ha hb hd _ hS (p1, p2)
    (Finset.mem_singleton_self _) h2

/-- **A killed quadratic entry**: no solution in its residue disc has `Ψ₂ = 0`. -/
theorem kill_q {E : EntQ} (hE : E ∈ qEnts) {θO : O7}
    (hθ : θO * θO = -(E.h0 : O7) - (E.h1 : O7) * θO)
    {aQ bQ dQ BQ CQ : ℚ} (ia : Nat.Coprime 7 aQ.den) (ib : Nat.Coprime 7 bQ.den)
    (idd : Nat.Coprime 7 dQ.den) (iB : Nat.Coprime 7 BQ.den) (iC : Nat.Coprime 7 CQ.den)
    (da : (qmod 2 aQ).val % 7 = E.a) (db : (qmod 2 bQ).val % 7 = E.b)
    (dd : (qmod 2 dQ).val % 7 = E.d) (dB : (qmod 2 BQ).val % 7 = E.B)
    (dC : (qmod 2 CQ).val % 7 = E.C)
    {m : ℕ} {α β δ : ℤ} (hm : Nat.Coprime 7 m) (ha : (aQ : C7) * m = α)
    (hb : (bQ : C7) * m = β) (hd : (dQ : C7) * m = δ)
    {p1 p2 : C7} (Ep1 : (1 - p1) ^ m = p1 ^ α * p2 ^ β) (Ep2 : (1 - p2) ^ m = p1 ^ β * p2 ^ δ)
    (cx : ‖p1 - xq θO aQ‖ < 1) (cy : ‖p2 - yq θO bQ dQ‖ < 1) (r : ℚ)
    (h1 : Psi (aQ : C7) bQ dQ BQ CQ (p1 / (1 - p1)) (p2 / (1 - p2)) 1 =
      (r : C7) * hessDet (aQ : C7) bQ dQ (p1 / (1 - p1)) (p2 / (1 - p2)) ^ 3)
    (h2 : Psi (aQ : C7) bQ dQ BQ CQ (p1 / (1 - p1)) (p2 / (1 - p2)) 2 = 0) : False := by
  have hck := qEnts_ok E hE
  have hEe : eChkQ E = true := List.all_eq_true.mp q_e E hE
  have hC : cChkQ E = true := List.all_eq_true.mp q_c E hE
  have hS : ∀ p ∈ ({(p1, p2)} : Finset (C7 × C7)),
      (1 - p.1) ^ m = p.1 ^ α * p.2 ^ β ∧ (1 - p.2) ^ m = p.1 ^ β * p.2 ^ δ ∧
        ‖p.1 - xq θO aQ‖ < 1 ∧ ‖p.2 - yq θO bQ dQ‖ < 1 := by
    intro p hp
    rw [Finset.mem_singleton] at hp
    subst hp
    exact ⟨Ep1, Ep2, cx, cy⟩
  exact tq_full E hck hEe hC hθ ia ib idd iB iC da db dd dB dC hm ha hb hd _ hS (p1, p2)
    (Finset.mem_singleton_self _) r h1 h2

end NahmDR.Eis14N
