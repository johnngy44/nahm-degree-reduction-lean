import NahmDR.Mix14Defs
import NahmDR.Brg14b
import NahmDR.Eis14
import NahmDR.Cmp14

/-!
# The mixed repeated-centre fibres: the centre (Proposition 14.15)

"A complete classification of modular Nahm sums of rank two" (arXiv:2611.12868), Section 14.9,
Proposition 14.15: four places at the rational centre of local Nahm length five force the
comparison `c = j` of the constant terms.

**Statement (`cen_cmp`).** Let `E` be a centre entry with `cenOK E` (`Mix14Defs`), and let the
parameters have the entry's residues. If four distinct solutions `p₀, …, p₃` of the Nahm equations
lie in the residue disc of the centre `(x₀, y₀)` (`x₀ = X₀/(1 + X₀)`, `X₀ = H − a`,
`Y₀ = b²/H − d`), with `D ≠ 0`, `Ψ₁ = rD³` (`r` integral) and `Ψ₂ = 0` at each, then the
comparison jet `G₁J₄ − G₅J₀` vanishes modulo `49` at the digit vector of the parameters.

**Proof.** As in `Brg14.t2_ent`: the defects `η₁, η₂` of the base point (`Eis14.eta_lt_one`,
`Eis14.eta_lin`, from the first solution), the constants `C₁, C₂`, the Nahm series `G` of
`Disc14` and the blocks `J₂, A_G, D` along the curve, represented modulo `49` by the census lists.
Each solution gives a zero `s` of `G` (`Sem14.t2key`) and of `E₂ = J₂ + rD²A_G + 36/5 r²D⁴`
(`Div14.psi2_div`: `Ψ₂ = D²E₂` when `Ψ₁ = rD³`). The census gives `7 ∣ G₄`, `7 ∣ J₀, …, J₃`,
`J₄` a unit, and `49 ∣ (D²A_G)ₙ, (D⁴)ₙ` for `n ≤ 4`; so `Cmp14.cmp_four` applies to `G` and
`E₂` and gives `‖G₁J₄ − G₅J₀‖ ≤ 1/49`.
-/

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 3200000

open PowerSeries NahmDR.Strassmann NahmDR.Branch7 NahmDR.Gauss7 NahmDR.FlatExtra NahmDR.Mod14
  NahmDR.Img14 NahmDR.Curve14 NahmDR.Jet14 NahmDR.Cen14 NahmDR.Cubic22 NahmDR.Soft22
  NahmDR.Disc14 NahmDR.Brg14

namespace NahmDR.Mix14

/-! ## The census facts -/

/-- **The checks of `cenOK`.** -/
theorem cenOK_spec (E : Ent) (h : cenOK E = true) :
    ((E.H : B3) * (E.H : B3)⁻¹ == 1) = true ∧ ((6 : B3) * (6 : B3)⁻¹ == 1) = true ∧
    ((List.range 5).all fun j => ((j + 1 : ℕ) : T) * invT (j + 1) == 1) = true ∧
    invOK (1 + X0 E) = true ∧ invOK (1 + Y0 E) = true ∧ invOK (J5.const 6 * pb E) = true ∧
    invOK (pb E) = true ∧ invOK (1 - x0 E) = true ∧ invOK (1 - y0 E * C1 E) = true ∧
    jdv 1 (ξx E) = true ∧ jdv 1 (ξy E) = true ∧ jdv 1 (ξ1x E) = true ∧ jdv 1 (ξ1y E) = true ∧
    jdv 1 (lget (GLc E) 4) = true ∧
    jdv 1 (lget (JLc E) 0) = true ∧ jdv 1 (lget (JLc E) 1) = true ∧
    jdv 1 (lget (JLc E) 2) = true ∧ jdv 1 (lget (JLc E) 3) = true ∧
    unit7 (lget (JLc E) 4) = true ∧
    ((List.range 5).all fun n => jdv 2 (lget (DDA E) n) && jdv 2 (lget (D4L E) n)) = true := by
  unfold cenOK at h
  simp only [Bool.and_eq_true, and_assoc] at h
  exact h

theorem GLc_eq (E : Ent) : GLc E = GsL E := rfl
theorem JLc_eq (E : Ent) : JLc E = JL E := rfl
theorem ALc_eq (E : Ent) : ALc E = AL E := rfl
theorem DLc_eq (E : Ent) : DLc E = DLE E := rfl

/-- A natural number below `49` of norm at most `1/49` is zero. -/
theorem nat_lt49_zero {n : ℕ} (hn : n < 49) (h : ‖(n : C7)‖ ≤ 7⁻¹ * 7⁻¹) : n = 0 := by
  by_contra h0
  by_cases h7 : 7 ∣ n
  · obtain ⟨k, rfl⟩ := h7
    have hk7 : ¬ 7 ∣ k := by
      intro hk
      obtain ⟨j, rfl⟩ := hk
      have hj0 : j ≠ 0 := by
        rintro rfl
        exact h0 (by norm_num)
      omega
    have nk : ‖(k : C7)‖ = 1 :=
      C7.norm_natCast_eq_one ((Nat.Prime.coprime_iff_not_dvd (by norm_num)).mpr hk7)
    have n7 : ‖((7 : ℕ) : C7)‖ = 7⁻¹ := by
      rw [Nat.cast_ofNat]
      exact C7.norm_seven
    rw [Nat.cast_mul, norm_mul, nk, mul_one, n7] at h
    norm_num at h
  · have nn : ‖(n : C7)‖ = 1 :=
      C7.norm_natCast_eq_one ((Nat.Prime.coprime_iff_not_dvd (by norm_num)).mpr h7)
    rw [nn] at h
    norm_num at h

/-- **A value of norm at most `1/49` makes the jet vanish modulo `49`.** -/
theorem dv2_of_R2 {u : U5} {j : T} {c : C7} (h : R2 (ψ2 u) j c) (hc : ‖c‖ ≤ 7⁻¹ * 7⁻¹) :
    dv 2 (u.ev j) = true := by
  obtain ⟨z, hz, hπ⟩ := h
  rw [ψ2_apply, ιk_val] at hπ
  have hd : ‖(z : C7) - ((((c49 (u.ev j)).val : ℕ) : O7) : C7)‖ ≤ 7⁻¹ ^ 2 := πk_eq.mp hπ
  have hw : ‖((((c49 (u.ev j)).val : ℕ) : O7) : C7)‖ ≤ 7⁻¹ * 7⁻¹ := by
    have e : ((((c49 (u.ev j)).val : ℕ) : O7) : C7) =
        (z : C7) - ((z : C7) - ((((c49 (u.ev j)).val : ℕ) : O7) : C7)) := by ring
    rw [e]
    refine nle_sub (by rw [hz]; exact hc) ?_
    rw [← pow_two]
    exact hd
  rw [Subring.coe_natCast] at hw
  have hlt : (c49 (u.ev j)).val < 49 := by simpa using ZMod.val_lt (c49 (u.ev j))
  have hv : (c49 (u.ev j)).val = 0 := nat_lt49_zero hlt hw
  have hc0 : c49 (u.ev j) = 0 := (ZMod.val_eq_zero _).mp hv
  rw [c49_val] at hc0
  have hdvd : 7 ^ 2 ∣ (u.ev j).val := (ZMod.natCast_eq_zero_iff _ _).mp hc0
  unfold dv
  exact beq_iff_eq.mpr (Nat.mod_eq_zero_of_dvd hdvd)

/-- **A unit residue gives a coefficient of norm one.** -/
theorem norm_one_of_unit7 {u : U5} {j : T} (hj : unit7 j = true) {z : O7}
    (hz : πk 2 z = ψ2 u j) : ‖(z : C7)‖ = 1 := by
  rw [ψ2_apply, ιk_val] at hz
  have hd : ‖(z : C7) - ((((c49 (u.ev j)).val : ℕ) : O7) : C7)‖ ≤ 7⁻¹ ^ 2 := πk_eq.mp hz
  have hv : (c49 (u.ev j)).val % 7 ≠ 0 := by
    have h := unit7_spec hj u
    rw [c49_val, ZMod.val_natCast, Nat.mod_mod_of_dvd _ (by norm_num : 7 ∣ 7 ^ 2)]
    exact h
  have nw : ‖((((c49 (u.ev j)).val : ℕ) : O7) : C7)‖ = 1 := by
    rw [Subring.coe_natCast]
    exact C7.norm_natCast_eq_one ((Nat.Prime.coprime_iff_not_dvd (by norm_num)).mpr (by omega))
  have hlt : ‖(z : C7) - ((((c49 (u.ev j)).val : ℕ) : O7) : C7)‖ <
      ‖((((c49 (u.ev j)).val : ℕ) : O7) : C7)‖ := by
    rw [nw]
    exact lt_of_le_of_lt hd (by norm_num)
  have e : (z : C7) = ((((c49 (u.ev j)).val : ℕ) : O7) : C7) +
      ((z : C7) - ((((c49 (u.ev j)).val : ℕ) : O7) : C7)) := by ring
  rw [e, nadd_of_lt hlt, nw]

/-! ## The centre -/

/-- **Four places at the centre force the comparison modulo `49`.** -/
theorem cen_cmp (E : Ent) (hE : cenOK E = true)
    {aQ bQ dQ BQ CQ rQ : ℚ} (ia : Nat.Coprime 7 aQ.den) (ib : Nat.Coprime 7 bQ.den)
    (idd : Nat.Coprime 7 dQ.den) (iB : Nat.Coprime 7 BQ.den) (iC : Nat.Coprime 7 CQ.den)
    (ir : Nat.Coprime 7 rQ.den)
    (da : (qmod 2 aQ).val % 7 = E.a) (db : (qmod 2 bQ).val % 7 = E.b)
    (dd : (qmod 2 dQ).val % 7 = E.d) (dB : (qmod 2 BQ).val % 7 = E.B)
    (dC : (qmod 2 CQ).val % 7 = E.C)
    {m : ℕ} {α β δ : ℤ} (hm : Nat.Coprime 7 m) (ha : (aQ : C7) * m = α)
    (hb : (bQ : C7) * m = β) (hd : (dQ : C7) * m = δ)
    (p : Fin 4 → C7 × C7) (hp : Function.Injective p)
    (hS : ∀ i, (1 - (p i).1) ^ m = (p i).1 ^ α * (p i).2 ^ β ∧
      (1 - (p i).2) ^ m = (p i).1 ^ β * (p i).2 ^ δ ∧
      ‖(p i).1 - xc E.H aQ‖ < 1 ∧ ‖(p i).2 - yc E.H bQ dQ‖ < 1)
    (hDne : ∀ i, hessDet (aQ : C7) bQ dQ ((p i).1 / (1 - (p i).1)) ((p i).2 / (1 - (p i).2)) ≠ 0)
    (hψ1 : ∀ i, Psi (aQ : C7) bQ dQ BQ CQ ((p i).1 / (1 - (p i).1)) ((p i).2 / (1 - (p i).2)) 1 =
      (rQ : C7) * hessDet (aQ : C7) bQ dQ ((p i).1 / (1 - (p i).1)) ((p i).2 / (1 - (p i).2)) ^ 3)
    (hψ2 : ∀ i, Psi (aQ : C7) bQ dQ BQ CQ ((p i).1 / (1 - (p i).1)) ((p i).2 / (1 - (p i).2)) 2 =
      0) :
    dv 2 ((digs aQ bQ dQ BQ CQ).ev (cmpJ E)) = true := by
  classical
  -- the checks
  obtain ⟨cH, c6, cinv, iX, iY, i6b, ib', i1x, i1yC, jξx, jξy, jξ1x, jξ1y, jG4, jJ0, jJ1, jJ2,
    jJ3, uJ4, jDD⟩ := cenOK_spec E hE
  rw [GLc_eq] at jG4
  rw [JLc_eq] at jJ0 jJ1 jJ2 jJ3 uJ4
  -- the digit vector
  obtain ⟨u, hu⟩ : ∃ u : U5, u = digs aQ bQ dQ BQ CQ := ⟨_, rfl⟩
  have u0e : u.u0 = ((dig2 aQ : ℕ) : B3) := by rw [hu]; rfl
  have u1e : u.u1 = ((dig2 bQ : ℕ) : B3) := by rw [hu]; rfl
  have u2e : u.u2 = ((dig2 dQ : ℕ) : B3) := by rw [hu]; rfl
  have u3e : u.u3 = ((dig2 BQ : ℕ) : B3) := by rw [hu]; rfl
  have u4e : u.u4 = ((dig2 CQ : ℕ) : B3) := by rw [hu]; rfl
  -- the parameters modulo 49
  have Ra : R2 (ψ2 u) (pa E) (aQ : C7) := R2_par ia da u (by rw [ev_pa, u0e])
  have Rb : R2 (ψ2 u) (pb E) (bQ : C7) := R2_par ib db u (by rw [ev_pb, u1e])
  have Rd : R2 (ψ2 u) (pd E) (dQ : C7) := R2_par idd dd u (by rw [ev_pd, u2e])
  have RB : R2 (ψ2 u) (pB E) (BQ : C7) := R2_par iB dB u (by rw [ev_pB, u3e])
  have RCc : R2 (ψ2 u) (pC E) (CQ : C7) := R2_par iC dC u (by rw [ev_pC, u4e])
  have πa : πk 2 (qO aQ ia) = ψ2 u (pa E) := Ra.πk_of (coe_qO aQ ia)
  have πb : πk 2 (qO bQ ib) = ψ2 u (pb E) := Rb.πk_of (coe_qO bQ ib)
  have πd : πk 2 (qO dQ idd) = ψ2 u (pd E) := Rd.πk_of (coe_qO dQ idd)
  have πB : πk 2 (qO BQ iB) = ψ2 u (pB E) := RB.πk_of (coe_qO BQ iB)
  have πC : πk 2 (qO CQ iC) = ψ2 u (pC E) := RCc.πk_of (coe_qO CQ iC)
  -- constants
  have hH : (E.H : B3) * (E.H : B3)⁻¹ = 1 := beq_iff_eq.mp cH
  have h66 : (6 : B3) * (6 : B3)⁻¹ = 1 := beq_iff_eq.mp c6
  have RH : R2 (ψ2 u) (J5.const (E.H : B3)) (E.H : C7) := R2_constNat u E.H
  have hHH : J5.const (E.H : B3) * J5.const ((E.H : B3)⁻¹) = 1 := by
    rw [const_mul, hH, const_one]
  have RHi : R2 (ψ2 u) (J5.const ((E.H : B3)⁻¹)) ((E.H : C7))⁻¹ := RH.inv hHH
  have nH : ‖(E.H : C7)‖ = 1 := RH.norm_eq_one hHH
  have R6 : R2 (ψ2 u) (J5.const (6 : B3)) (6 : C7) := by
    have h := R2_constNat u 6
    simp only [Nat.cast_ofNat] at h
    exact h
  have h666 : J5.const (6 : B3) * J5.const ((6 : B3)⁻¹) = 1 := by
    rw [const_mul, h66, const_one]
  have Ri6 : R2 (ψ2 u) inv6 (6 : C7)⁻¹ := R6.inv h666
  have hinvT : ∀ j, j < 5 → ((j + 1 : ℕ) : T) * invT (j + 1) = 1 := fun j hj =>
    beq_iff_eq.mp (List.all_eq_true.mp cinv j (List.mem_range.mpr hj))
  -- the centre
  have RX : R2 (ψ2 u) (X0 E) (Xc E.H aQ) := RH.sub Ra
  have RY : R2 (ψ2 u) (Y0 E) (Yc E.H bQ dQ) := ((Rb.mul Rb).mul RHi).sub Rd
  have hiX := invOK_spec iX
  have hiY := invOK_spec iY
  have R1X : R2 (ψ2 u) (1 + X0 E) (1 + Xc E.H aQ) := R2.one.add RX
  have R1Y : R2 (ψ2 u) (1 + Y0 E) (1 + Yc E.H bQ dQ) := R2.one.add RY
  have n1X : ‖1 + Xc E.H aQ‖ = 1 := R1X.norm_eq_one hiX
  have n1Y : ‖1 + Yc E.H bQ dQ‖ = 1 := R1Y.norm_eq_one hiY
  have Rx0 : R2 (ψ2 u) (x0 E) (xc E.H aQ) := RX.mul (R1X.inv hiX)
  have Ry0 : R2 (ψ2 u) (y0 E) (yc E.H bQ dQ) := RY.mul (R1Y.inv hiY)
  have hb' := invOK_spec ib'
  have nb : ‖(bQ : C7)‖ = 1 := Rb.norm_eq_one hb'
  have hb0 : (bQ : C7) ≠ 0 := ne_zero_of_norm_one nb
  have Rbi : R2 (ψ2 u) (bi E) (bQ : C7)⁻¹ := Rb.inv hb'
  have h6b := invOK_spec i6b
  have R6b : R2 (ψ2 u) (J5.const 6 * pb E) (6 * (bQ : C7)) := R6.mul Rb
  have RQbi : R2 (ψ2 u) (Qbi E) (6 * (bQ : C7))⁻¹ := R6b.inv h6b
  have n6b : ‖6 * (bQ : C7)‖ = 1 := R6b.norm_eq_one h6b
  have h6b0 : 6 * (bQ : C7) ≠ 0 := ne_zero_of_norm_one n6b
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
  have hx00 := ne_zero_of_norm_one nx0
  have hy00 := ne_zero_of_norm_one ny0
  have h1x00 := ne_zero_of_norm_one n1x0
  have h1y00 := ne_zero_of_norm_one n1y0
  have h1X0 := ne_zero_of_norm_one n1X
  have h1Y0 := ne_zero_of_norm_one n1Y
  have hH0 := ne_zero_of_norm_one nH
  have e1mx : 1 - xc E.H aQ = (1 + Xc E.H aQ)⁻¹ := by
    unfold xc
    calc 1 - Xc E.H aQ * (1 + Xc E.H aQ)⁻¹
        = ((1 + Xc E.H aQ) - Xc E.H aQ) * (1 + Xc E.H aQ)⁻¹ := by
          rw [sub_mul, mul_inv_cancel₀ h1X0]
      _ = (1 + Xc E.H aQ)⁻¹ := by ring
  have e1my : 1 - yc E.H bQ dQ = (1 + Yc E.H bQ dQ)⁻¹ := by
    unfold yc
    calc 1 - Yc E.H bQ dQ * (1 + Yc E.H bQ dQ)⁻¹
        = ((1 + Yc E.H bQ dQ) - Yc E.H bQ dQ) * (1 + Yc E.H bQ dQ)⁻¹ := by
          rw [sub_mul, mul_inv_cancel₀ h1Y0]
      _ = (1 + Yc E.H bQ dQ)⁻¹ := by ring
  have hXx : Xc E.H aQ * (1 - xc E.H aQ) = xc E.H aQ := by rw [e1mx]; rfl
  have hYy : Yc E.H bQ dQ * (1 - yc E.H bQ dQ) = yc E.H bQ dQ := by rw [e1my]; rfl
  have hDc : hessDet (aQ : C7) bQ dQ (Xc E.H aQ) (Yc E.H bQ dQ) = 0 := by
    unfold hessDet Xc Yc
    have e : (E.H : C7) * (E.H : C7)⁻¹ = 1 := mul_inv_cancel₀ hH0
    linear_combination (bQ : C7) * bQ * e
  -- the defects of the base point, from the first solution
  obtain ⟨Ep01, Ep02, cx0, cy0⟩ := hS 0
  obtain ⟨η1, dη1⟩ : ∃ η : C7,
      η = xc E.H aQ ^ α * yc E.H bQ dQ ^ β / (1 - xc E.H aQ) ^ m - 1 := ⟨_, rfl⟩
  obtain ⟨η2, dη2⟩ : ∃ η : C7,
      η = xc E.H aQ ^ β * yc E.H bQ dQ ^ δ / (1 - yc E.H bQ dQ) ^ m - 1 := ⟨_, rfl⟩
  have E10 : xc E.H aQ ^ α * yc E.H bQ dQ ^ β = (1 + η1) * (1 - xc E.H aQ) ^ m := by
    rw [dη1, show (1 : C7) + (xc E.H aQ ^ α * yc E.H bQ dQ ^ β / (1 - xc E.H aQ) ^ m - 1) =
      xc E.H aQ ^ α * yc E.H bQ dQ ^ β / (1 - xc E.H aQ) ^ m by ring,
      div_mul_cancel₀ _ (pow_ne_zero m h1x00)]
  have E20 : xc E.H aQ ^ β * yc E.H bQ dQ ^ δ = (1 + η2) * (1 - yc E.H bQ dQ) ^ m := by
    rw [dη2, show (1 : C7) + (xc E.H aQ ^ β * yc E.H bQ dQ ^ δ / (1 - yc E.H bQ dQ) ^ m - 1) =
      xc E.H aQ ^ β * yc E.H bQ dQ ^ δ / (1 - yc E.H bQ dQ) ^ m by ring,
      div_mul_cancel₀ _ (pow_ne_zero m h1y00)]
  have c01x : ‖(1 - (p 0).1) - (1 - xc E.H aQ)‖ < 1 := by
    rw [show (1 - (p 0).1) - (1 - xc E.H aQ) = -((p 0).1 - xc E.H aQ) by ring, norm_neg]
    exact cx0
  have c01y : ‖(1 - (p 0).2) - (1 - yc E.H bQ dQ)‖ < 1 := by
    rw [show (1 - (p 0).2) - (1 - yc E.H bQ dQ) = -((p 0).2 - yc E.H bQ dQ) by ring, norm_neg]
    exact cy0
  have lt1 := Eis14.eta_lt_one nx0 ny0 n1x0 E10 Ep01 cx0 cy0 c01x
  have lt2 := Eis14.eta_lt_one nx0 ny0 n1y0 E20 Ep02 cx0 cy0 c01y
  have hQ6' : Nat.Coprime 7 6 := by norm_num
  obtain ⟨hη1, -⟩ := Eis14.eta_lin hQ6' h1x00 lt1 E10 nξx nξy nξ1x ex ey e1x
  obtain ⟨hη2, -⟩ := Eis14.eta_lin hQ6' h1y00 lt2 E20 nξx nξy nξ1y ex ey e1y
  -- norms of the exponents
  have nm : ‖(m : C7)‖ = 1 := C7.norm_natCast_eq_one hm
  have hm0 : (m : C7) ≠ 0 := ne_zero_of_norm_one nm
  have hβ : ‖(β : C7)‖ = 1 := by rw [← hb, norm_mul, nb, nm, mul_one]
  have hβ0 : (β : C7) ≠ 0 := ne_zero_of_norm_one hβ
  -- the exponents
  have hmZ : ‖(m : ℤ_[7])‖ = 1 := by
    rw [← norm_ιC, map_natCast]
    exact nm
  have hβZ : ‖(β : ℤ_[7])‖ = 1 := by
    rw [← norm_ιC, map_intCast]
    exact hβ
  obtain ⟨mi, hmi⟩ := (PadicInt.isUnit_iff.mpr hmZ).exists_right_inv
  obtain ⟨βi, hβi⟩ := (PadicInt.isUnit_iff.mpr hβZ).exists_right_inv
  obtain ⟨k0, hk0⟩ : ∃ e : ℤ_[7], e = -βi := ⟨_, rfl⟩
  obtain ⟨k1, hk1⟩ : ∃ e : ℤ_[7], e = (m : ℤ_[7]) * βi := ⟨_, rfl⟩
  obtain ⟨k2, hk2⟩ : ∃ e : ℤ_[7], e = -(α : ℤ_[7]) * βi := ⟨_, rfl⟩
  obtain ⟨k3, hk3⟩ : ∃ e : ℤ_[7], e = (δ : ℤ_[7]) * βi := ⟨_, rfl⟩
  obtain ⟨k4, hk4⟩ : ∃ e : ℤ_[7], e = ((β : ℤ_[7]) * β - α * δ) * βi * mi := ⟨_, rfl⟩
  obtain ⟨g0, hg0⟩ : ∃ e : ℤ_[7], e = mi := ⟨_, rfl⟩
  obtain ⟨k5, hk5⟩ : ∃ e : ℤ_[7], e = (δ : ℤ_[7]) * -βi * mi := ⟨_, rfl⟩
  have r0 : (β : ℤ_[7]) * k0 = ((-1 : ℤ) : ℤ_[7]) := by
    rw [hk0]
    push_cast
    linear_combination (-1 : ℤ_[7]) * hβi
  have r1 : (β : ℤ_[7]) * k1 = (m : ℤ_[7]) := by
    rw [hk1]
    linear_combination (m : ℤ_[7]) * hβi
  have r2 : (β : ℤ_[7]) * k2 = -(α : ℤ_[7]) := by
    rw [hk2]
    linear_combination (-(α : ℤ_[7])) * hβi
  have r3 : (m : ℤ_[7]) * k3 = (δ : ℤ_[7]) * k1 := by
    rw [hk3, hk1]
    ring
  have r4 : (m : ℤ_[7]) * k4 = (β : ℤ_[7]) + (δ : ℤ_[7]) * k2 := by
    rw [hk4, hk2]
    linear_combination (((β : ℤ_[7]) * β - α * δ) * βi) * hmi + (β : ℤ_[7]) * hβi
  have r5 : (m : ℤ_[7]) * g0 = 1 := by
    rw [hg0]
    exact hmi
  have r6 : (m : ℤ_[7]) * k5 = (δ : ℤ_[7]) * k0 := by
    rw [hk5, hk0]
    linear_combination ((δ : ℤ_[7]) * -βi) * hmi
  have s1 : (β : ℤ_[7]) * k1 = (((m : ℕ) : ℤ) : ℤ_[7]) := by
    rw [r1, Int.cast_natCast]
  have s2 : (β : ℤ_[7]) * k2 = ((-α : ℤ) : ℤ_[7]) := by
    rw [r2, Int.cast_neg]
  have s3 : (β : ℤ_[7]) * k3 = (δ : ℤ_[7]) := by
    rw [hk3]
    linear_combination (δ : ℤ_[7]) * hβi
  have s4 : ((β * m : ℤ) : ℤ_[7]) * k4 = ((β * β - α * δ : ℤ) : ℤ_[7]) := by
    rw [hk4]
    push_cast
    linear_combination ((β : ℤ_[7]) * β - α * δ) * (m : ℤ_[7]) * mi * hβi +
      ((β : ℤ_[7]) * β - α * δ) * hmi
  -- the exponent values in ℂ₇
  have hα : (α : C7) = (aQ : C7) * m := ha.symm
  have hβ' : (β : C7) = (bQ : C7) * m := hb.symm
  have hδ : (δ : C7) = (dQ : C7) * m := hd.symm
  have hm20 : (m : C7) * m ≠ 0 := mul_ne_zero hm0 hm0
  have ve1 : ιC k1 = 1 * (bQ : C7)⁻¹ :=
    val_quot s1 hm0 hβ' (by rw [Int.cast_natCast, one_mul]) hb0
  have ve2 : ιC k2 = -(aQ : C7) * (bQ : C7)⁻¹ :=
    val_quot s2 hm0 hβ' (by rw [Int.cast_neg, hα]; ring) hb0
  have ve3 : ιC k3 = (dQ : C7) * (bQ : C7)⁻¹ := val_quot s3 hm0 hβ' hδ hb0
  have ve4 : ιC k4 = ((bQ : C7) * bQ - aQ * dQ) * (bQ : C7)⁻¹ :=
    val_quot s4 hm20 (by push_cast; rw [hβ']; ring) (by push_cast; rw [hα, hβ', hδ]; ring) hb0
  have Re1 : R2 (ψ2 u) (e1 E) (ιC k1) := Rbi.congr_val (by rw [ve1, one_mul])
  have Re2 : R2 (ψ2 u) (e2 E) (ιC k2) := (Ra.mul Rbi).neg.congr_val (by rw [ve2]; ring)
  have Re3 : R2 (ψ2 u) (e3 E) (ιC k3) := (Rd.mul Rbi).congr_val (by rw [ve3])
  have Re4 : R2 (ψ2 u) (e4 E) (ιC k4) :=
    (((Rb.mul Rb).sub (Ra.mul Rd)).mul Rbi).congr_val (by rw [ve4])
  have hcs : ∀ (c : ℤ_[7]) (j : T), R2 (ψ2 u) j (ιC c) →
      ∀ n < 6, πk 2 (ιZ (Ring.choose c n)) = ψ2 u (chooseR invT j n) := by
    intro c j hj n hn
    exact πk_choose (ψ := ψ2 u) invT n (fun i hi => hinvT i (by omega)) c j hj.ιZ_of
  -- the constants C₁, C₂
  obtain ⟨η1O, hη1O⟩ : ∃ z : O7, (z : C7) = η1 :=
    ⟨⟨η1, mem_O7.mpr (hη1.trans (by norm_num))⟩, rfl⟩
  obtain ⟨η2O, hη2O⟩ : ∃ z : O7, (z : C7) = η2 :=
    ⟨⟨η2, mem_O7.mpr (hη2.trans (by norm_num))⟩, rfl⟩
  subst hη1O hη2O
  have h1 : ‖(η1O : C7)‖ < 1 := lt_of_le_of_lt hη1 (by norm_num)
  have h2 : ‖(η2O : C7)‖ < 1 := lt_of_le_of_lt hη2 (by norm_num)
  have hQ6 : Nat.Coprime 7 6 := by norm_num
  obtain ⟨d1x, rx⟩ := Const14.exists_quot (Const14.norm_Qb hQ6 hβ) (-α)
  obtain ⟨d1y, ry⟩ := Const14.exists_quot (Const14.norm_Qb hQ6 hβ) (-β)
  obtain ⟨d11x, r1x⟩ := Const14.exists_quot (Const14.norm_Qb hQ6 hβ) (m : ℤ)
  obtain ⟨d2x, sx⟩ := Const14.exists_quot (Const14.norm_Qbm hm hQ6 hβ) (β * β - α * δ)
  obtain ⟨d21y, s1y⟩ := Const14.exists_quot (Const14.norm_Qbm hm hQ6 hβ) (-(β * m))
  obtain ⟨d21x, s1x⟩ := Const14.exists_quot (Const14.norm_Qbm hm hQ6 hβ) (δ * m)
  have hC1 := Const14.C1_eq hQ6 hβ hx00 hy00 h1x00 h1 E10 r0 hx hy h1x ex ey e1x rx ry r1x
  have hC2 := Const14.C2_eq hm hQ6 hβ hx00 hy00 h1x00 h1y00 h1 h2 E10 E20 r0 r5 r6 hx h1x h1y
    ex e1x e1y sx s1y s1x
  have h6β : ((((6 : ℕ) : ℤ) * β : ℤ) : C7) = (6 * (bQ : C7)) * m := by
    push_cast
    rw [hβ']
    ring
  have h6βm : ((((6 : ℕ) : ℤ) * β * m : ℤ) : C7) = (6 * (bQ : C7)) * ((m : C7) * m) := by
    push_cast
    rw [hβ']
    ring
  have hβm0 : (β : C7) * m ≠ 0 := mul_ne_zero hβ0 hm0
  have vc1x : ιC d1x = -(aQ : C7) * (6 * (bQ : C7))⁻¹ :=
    val_quot rx hm0 h6β (by rw [Int.cast_neg, hα]; ring) h6b0
  have vc1y : ιC d1y = -1 * (6 : C7)⁻¹ :=
    val_quot ry hβ0 (by push_cast <;> ring) (by rw [Int.cast_neg]; ring) (by norm_num)
  have vc11x : ιC d11x = 1 * (6 * (bQ : C7))⁻¹ :=
    val_quot r1x hm0 h6β (by rw [Int.cast_natCast, one_mul]) h6b0
  have vc2x : ιC d2x = ((bQ : C7) * bQ - aQ * dQ) * (6 * (bQ : C7))⁻¹ :=
    val_quot sx hm20 h6βm (by push_cast; rw [hα, hβ', hδ]; ring) h6b0
  have vc21y : ιC d21y = -1 * (6 : C7)⁻¹ :=
    val_quot s1y hβm0 (by push_cast <;> ring) (by push_cast <;> ring) (by norm_num)
  have vc21x : ιC d21x = (dQ : C7) * (6 * (bQ : C7))⁻¹ :=
    val_quot s1x hm20 h6βm (by push_cast; rw [hδ]; ring) h6b0
  have Rc1x : R2 (ψ2 u) (c1x E) (ιC d1x) := (Ra.mul RQbi).neg.congr_val (by rw [vc1x]; ring)
  have Rc1y : R2 (ψ2 u) (-inv6) (ιC d1y) := Ri6.neg.congr_val (by rw [vc1y]; ring)
  have Rc11x : R2 (ψ2 u) (c11x E) (ιC d11x) := RQbi.congr_val (by rw [vc11x, one_mul])
  have Rc2x : R2 (ψ2 u) (c2x E) (ιC d2x) :=
    (((Rb.mul Rb).sub (Ra.mul Rd)).mul RQbi).congr_val (by rw [vc2x])
  have Rc21y : R2 (ψ2 u) (-inv6) (ιC d21y) := Ri6.neg.congr_val (by rw [vc21y]; ring)
  have Rc21x : R2 (ψ2 u) (c21x E) (ιC d21x) := (Rd.mul RQbi).congr_val (by rw [vc21x])
  have Rξx' : R2 (ψ2 u) (ξx E) (ξxO : C7) := ⟨ξxO, rfl, πξx⟩
  have Rξy' : R2 (ψ2 u) (ξy E) (ξyO : C7) := ⟨ξyO, rfl, πξy⟩
  have Rξ1x' : R2 (ψ2 u) (ξ1x E) (ξ1xO : C7) := ⟨ξ1xO, rfl, πξ1x⟩
  have Rξ1y' : R2 (ψ2 u) (ξ1y E) (ξ1yO : C7) := ⟨ξ1yO, rfl, πξ1y⟩
  have RC1' : R2 (ψ2 u) (C1 E) ((1 + ιC d1x * (ξxO : C7)) *
      ((1 + ιC d1y * (ξyO : C7)) * (1 + ιC d11x * (ξ1xO : C7)))) :=
    (R2.one.add (Rc1x.mul Rξx')).mul ((R2.one.add (Rc1y.mul Rξy')).mul
      (R2.one.add (Rc11x.mul Rξ1x')))
  have RC2' : R2 (ψ2 u) (C2 E) ((1 + ιC d2x * (ξxO : C7)) *
      ((1 + ιC d21y * (ξ1yO : C7)) * (1 + ιC d21x * (ξ1xO : C7)))) :=
    (R2.one.add (Rc2x.mul Rξx')).mul ((R2.one.add (Rc21y.mul Rξ1y')).mul
      (R2.one.add (Rc21x.mul Rξ1x')))
  have πC1 : πk 2 (br k0 h1) = ψ2 u (C1 E) := by
    rw [Const14.πk_prod3 hx hy h1x nξx nξy nξ1x (w := br k0 h1) hC1]
    exact RC1'.πk_of (by push_cast <;> rfl)
  have πC2 : πk 2 (br g0 h2 * br k5 h1) = ψ2 u (C2 E) := by
    rw [Const14.πk_prod3 hx h1y h1x nξx nξ1y nξ1x (w := br g0 h2 * br k5 h1)
      ((Const14.coe_br_mul g0 k5 h2 h1).trans hC2)]
    exact RC2'.πk_of (by push_cast <;> rfl)
  have RC1 : R2 (ψ2 u) (C1 E) (cbr k0 h1) := ⟨br k0 h1, rfl, πC1⟩
  -- the curve series
  have Rκ : R2 (ψ2 u) (κ E) (-Xc E.H aQ) := RX.neg
  have hκ : ‖-Xc E.H aQ‖ ≤ 1 := Rκ.norm_le
  obtain ⟨κO, hκO, πκ⟩ := Rκ
  obtain ⟨x0O, hx0O, πx0⟩ := Rx0
  obtain ⟨y0O, hy0O, πy0⟩ := Ry0
  obtain ⟨YO, hYO, πY⟩ := RY
  have hi1x := invOK_spec i1x
  have R1x0 : R2 (ψ2 u) (1 - x0 E) (1 - (x0O : C7)) := R2.one.sub ⟨x0O, rfl, πx0⟩
  have nux : ‖((1 - x0O : O7) : C7)‖ = 1 := by
    rw [AddSubgroupClass.coe_sub, OneMemClass.coe_one]
    exact R1x0.norm_eq_one hi1x
  obtain ⟨ux, hux⟩ : ∃ v : O7ˣ, v = unitOfNorm (1 - x0O) nux := ⟨_, rfl⟩
  have huix : πk 2 (↑ux⁻¹ : O7) = ψ2 u (jinv (1 - x0 E)) := by
    refine (R1x0.inv hi1x).πk_of ?_
    rw [hux]
    show ((1 - x0O : O7) : C7)⁻¹ = _
    rw [AddSubgroupClass.coe_sub, OneMemClass.coe_one]
  have hXs : Rep 2 6 (ψ2 u) (XsL E) (frac (xs x0O) ux) :=
    Rep_frac (Rep_xs x0O πx0) ux (by rw [constantCoeff_xs, hux, coe_unitOfNorm]) huix
  have hcs1 := hcs k1 (e1 E) Re1
  have hcs2 := hcs k2 (e2 E) Re2
  have hcs3 := hcs k3 (e3 E) Re3
  have hcs4 := hcs k4 (e4 E) Re4
  have hys := Rep_ys k1 k2 hκ κO hκO y0O (br k0 h1) πy0 πC1 πκ hcs1 hcs2
  have hi1y := invOK_spec i1yC
  have R1yC : R2 (ψ2 u) (1 - y0 E * C1 E) (1 - (y0O : C7) * cbr k0 h1) := by
    have hy0R : R2 (ψ2 u) (y0 E) (y0O : C7) := ⟨y0O, rfl, πy0⟩
    exact R2.one.sub (hy0R.mul RC1)
  have nuy : ‖((1 - y0O * br k0 h1 : O7) : C7)‖ = 1 := by
    rw [AddSubgroupClass.coe_sub, OneMemClass.coe_one, MulMemClass.coe_mul]
    exact R1yC.norm_eq_one hi1y
  obtain ⟨uy, huy⟩ : ∃ v : O7ˣ, v = unitOfNorm (1 - y0O * br k0 h1) nuy := ⟨_, rfl⟩
  have huiy : πk 2 (↑uy⁻¹ : O7) = ψ2 u (jinv (1 - y0 E * C1 E)) := by
    refine (R1yC.inv hi1y).πk_of ?_
    rw [huy]
    show ((1 - y0O * br k0 h1 : O7) : C7)⁻¹ = _
    rw [AddSubgroupClass.coe_sub, OneMemClass.coe_one, MulMemClass.coe_mul]
    rfl
  have hYs : Rep 2 6 (ψ2 u) (YsL E) (frac (ys k1 k2 hκ y0O (br k0 h1)) uy) :=
    Rep_frac hys uy (by rw [constantCoeff_ys, huy, coe_unitOfNorm]) huiy
  have hGs : Rep 2 6 (ψ2 u) (GsL E) (Gc k1 k2 k3 k4 hκ YO (br k0 h1) (br g0 h2 * br k5 h1)) :=
    Rep_Gc k1 k2 k3 k4 hκ κO hκO YO (br k0 h1) (br g0 h2 * br k5 h1) πY πC1 πC2 πκ hcs1 hcs2
      hcs3 hcs4
  -- the parameters as a valuation
  obtain ⟨wO, hwO⟩ : ∃ w : ℕ → O7, w = fun k => if k = 30 then qO aQ ia else if k = 31 then
      qO bQ ib else if k = 32 then qO dQ idd else if k = 33 then qO BQ iB else if k = 34 then
      qO CQ iC else 0 := ⟨_, rfl⟩
  have hvw : ∀ k, πk 2 (wO k) = ψ2 u (parV E k) := by
    intro k
    rw [hwO]
    simp only [parV]
    split_ifs
    · exact πa
    · exact πb
    · exact πd
    · exact πB
    · exact πC
    · rw [map_zero, map_zero]
  have hwpt : ∀ k, k ≠ 35 → k ≠ 36 →
      (wO k : C7) = Div14.pt (aQ : C7) bQ dQ BQ CQ 0 0 k := by
    intro k h35 h36
    rw [hwO]
    simp only [Div14.pt, if_neg h35, if_neg h36]
    split_ifs <;> simp [coe_qO]
  have hpc : ∀ P : QPoly, Integral P → ∀ i j, i < 5 → j < 5 →
      Integral (((pieces P).getD i []).getD j []) := by
    intro P hP i j hi hj
    rw [pieces_get P hi hj]
    exact int_piece hP i j
  -- the series of the blocks
  have hAs : Rep 2 6 (ψ2 u) (AL E) (blockS AGp wO (frac (xs x0O) ux)
      (frac (ys k1 k2 hκ y0O (br k0 h1)) uy)) :=
    Rep_blockL AGp (hpc _ int_AG) (parV E) wO hvw (ψ2_qmod u) hXs hYs
  have hJs : Rep 2 6 (ψ2 u) (JL E) (blockS J2p wO (frac (xs x0O) ux)
      (frac (ys k1 k2 hκ y0O (br k0 h1)) uy)) :=
    Rep_blockL J2p (hpc _ int_J2) (parV E) wO hvw (ψ2_qmod u) hXs hYs
  have hDs : Rep 2 6 (ψ2 u) (DLE E) ((C (qO aQ ia) + frac (xs x0O) ux) *
      (C (qO dQ idd) + frac (ys k1 k2 hκ y0O (br k0 h1)) uy) - C (qO bQ ib * qO bQ ib)) :=
    Rep_sub (Rep_mul (Rep_add (Rep_C _ _ πa) hXs) (Rep_add (Rep_C _ _ πd) hYs))
      (Rep_C _ _ (by rw [map_mul, map_mul, πb]))
  -- abbreviations for the series
  obtain ⟨XS, hXS⟩ : ∃ F : PowerSeries O7, F = frac (xs x0O) ux := ⟨_, rfl⟩
  obtain ⟨YS, hYS⟩ : ∃ F : PowerSeries O7, F = frac (ys k1 k2 hκ y0O (br k0 h1)) uy := ⟨_, rfl⟩
  obtain ⟨GS, hGS⟩ : ∃ F : PowerSeries O7,
      F = Gc k1 k2 k3 k4 hκ YO (br k0 h1) (br g0 h2 * br k5 h1) := ⟨_, rfl⟩
  rw [← hXS, ← hYS] at hAs hJs hDs
  rw [← hGS] at hGs
  obtain ⟨AS, hAS⟩ : ∃ F : PowerSeries O7, F = blockS AGp wO XS YS := ⟨_, rfl⟩
  obtain ⟨JS, hJS⟩ : ∃ F : PowerSeries O7, F = blockS J2p wO XS YS := ⟨_, rfl⟩
  obtain ⟨DS, hDS⟩ : ∃ F : PowerSeries O7,
      F = (C (qO aQ ia) + XS) * (C (qO dQ idd) + YS) - C (qO bQ ib * qO bQ ib) := ⟨_, rfl⟩
  rw [← hAS] at hAs
  rw [← hJS] at hJs
  rw [← hDS] at hDs
  -- the series `E₂ = J₂ + rD²A_G + 36/5 r²D⁴`
  have i365 : Nat.Coprime 7 (36 / 5 : ℚ).den := by native_decide
  have h365 : ((36 / 5 : ℚ) : C7) = 36 / 5 := by push_cast; ring
  obtain ⟨rO, hrO⟩ : ∃ z : O7, z = qO rQ ir := ⟨_, rfl⟩
  obtain ⟨cO, hcO⟩ : ∃ z : O7, z = qO (36 / 5) i365 * rO * rO := ⟨_, rfl⟩
  have vrO : (rO : C7) = (rQ : C7) := by rw [hrO, coe_qO]
  have vcO : (cO : C7) = 36 / 5 * (rQ : C7) * (rQ : C7) := by
    rw [hcO, MulMemClass.coe_mul, MulMemClass.coe_mul, coe_qO, h365, vrO]
  obtain ⟨E2S, hE2S⟩ : ∃ F : PowerSeries O7,
      F = JS + C rO * (DS * DS * AS) + C cO * (DS * DS * (DS * DS)) := ⟨_, rfl⟩
  -- each solution gives a common zero of `G` and `E₂`
  have pt : ∀ q : C7 × C7, (1 - q.1) ^ m = q.1 ^ α * q.2 ^ β →
      (1 - q.2) ^ m = q.1 ^ β * q.2 ^ δ →
      ‖q.1 - xc E.H aQ‖ < 1 → ‖q.2 - yc E.H bQ dQ‖ < 1 →
      hessDet (aQ : C7) bQ dQ (q.1 / (1 - q.1)) (q.2 / (1 - q.2)) ≠ 0 →
      Psi (aQ : C7) bQ dQ BQ CQ (q.1 / (1 - q.1)) (q.2 / (1 - q.2)) 1 =
        (rQ : C7) * hessDet (aQ : C7) bQ dQ (q.1 / (1 - q.1)) (q.2 / (1 - q.2)) ^ 3 →
      Psi (aQ : C7) bQ dQ BQ CQ (q.1 / (1 - q.1)) (q.2 / (1 - q.2)) 2 = 0 →
      ∃ sO : O7, ∃ hs : ‖(sO : C7)‖ < 1,
        (sO : C7) = (q.1 - xc E.H aQ) / xc E.H aQ ∧ evO sO hs GS = 0 ∧ evO sO hs E2S = 0 ∧
        ((evO sO hs (ys k1 k2 hκ y0O (br k0 h1)) : O7) : C7) = q.2 := by
    intro q Ep1 Ep2 cx cy hDq hq1 hq2
    have hlt : ‖(q.1 - xc E.H aQ) / xc E.H aQ‖ < 1 := by
      rw [norm_div, nx0, div_one]
      exact cx
    obtain ⟨sO, hsO⟩ : ∃ z : O7, (z : C7) = (q.1 - xc E.H aQ) / xc E.H aQ :=
      ⟨⟨_, mem_O7.mpr hlt.le⟩, rfl⟩
    have hs : ‖(sO : C7)‖ < 1 := by rw [hsO]; exact hlt
    have hXle : ‖Xc E.H aQ‖ ≤ 1 := by rw [← norm_neg]; exact hκ
    have hξlt : ‖-(Xc E.H aQ * (sO : C7))‖ < 1 := by
      rw [norm_neg, norm_mul]
      exact lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg _) hXle) hs
    obtain ⟨ξO, hξO⟩ : ∃ z : O7, (z : C7) = -(Xc E.H aQ * (sO : C7)) :=
      ⟨⟨_, mem_O7.mpr hξlt.le⟩, rfl⟩
    have hξ : ‖(ξO : C7)‖ < 1 := by rw [hξO]; exact hξlt
    have hYy' : (YO : C7) * (1 - yc E.H bQ dQ) = yc E.H bQ dQ := by rw [hYO]; exact hYy
    obtain ⟨kG, kY⟩ := Sem14.t2key hm hβ r0 r1 r2 r3 r4 r5 r6 hx00 hy00 h1x00 h1y00 ny0 hXx YO
      hYy' (mem_O7.mp YO.2) h1 h2 E10 E20 hκ (br k0 h1) (br g0 h2 * br k5 h1) rfl
      (Const14.coe_br_mul g0 k5 h2 h1) Ep1 Ep2 cy sO ξO hs hξ hξO hsO
    have hG0 : evO sO hs GS = 0 := by
      rw [hGS]
      exact Subtype.ext kG
    -- the coordinates
    have vx : ((evO sO hs (xs x0O) : O7) : C7) = q.1 := by
      rw [eval_xs, hx0O, hsO]
      have e := div_mul_cancel₀ (q.1 - xc E.H aQ) hx00
      linear_combination e
    have vy : ((evO sO hs (ys k1 k2 hκ y0O (br k0 h1)) : O7) : C7) = q.2 := by
      rw [eval_ys k1 k2 hκ y0O (br k0 h1) hs hξ (by rw [hξO]; ring), hy0O, kY]
      rfl
    have p1ne : (1 : C7) - q.1 ≠ 0 := one_sub_ne_zero_of_close cx n1x0
    have p2ne : (1 : C7) - q.2 ≠ 0 := one_sub_ne_zero_of_close cy n1y0
    have vX : ((evO sO hs XS : O7) : C7) = q.1 / (1 - q.1) := by
      rw [hXS, frac_eval' (xs x0O) ux (by rw [constantCoeff_xs, hux, coe_unitOfNorm]) hs
        (by rw [vx]; exact p1ne), vx]
    have vY : ((evO sO hs YS : O7) : C7) = q.2 / (1 - q.2) := by
      rw [hYS, frac_eval' (ys k1 k2 hκ y0O (br k0 h1)) uy
        (by rw [constantCoeff_ys, huy, coe_unitOfNorm]) hs (by rw [vy]; exact p2ne), vy]
    -- the values of the blocks
    have vA : ((evO sO hs AS : O7) : C7) =
        QPoly.eval (Div14.pt (aQ : C7) bQ dQ BQ CQ (q.1 / (1 - q.1)) (q.2 / (1 - q.2)))
          Div14.AG := by
      rw [← vX, ← vY, hAS]
      exact coe_ev_block Div14.AG int_AG deg_AG wO (aQ : C7) bQ dQ BQ CQ hwpt _ _ hs
    have vJ : ((evO sO hs JS : O7) : C7) =
        QPoly.eval (Div14.pt (aQ : C7) bQ dQ BQ CQ (q.1 / (1 - q.1)) (q.2 / (1 - q.2)))
          Div14.J2 := by
      rw [← vX, ← vY, hJS]
      exact coe_ev_block Div14.J2 int_J2 deg_J2 wO (aQ : C7) bQ dQ BQ CQ hwpt _ _ hs
    have vD : ((evO sO hs DS : O7) : C7) =
        hessDet (aQ : C7) bQ dQ (q.1 / (1 - q.1)) (q.2 / (1 - q.2)) := by
      rw [hDS]
      simp only [map_sub, map_mul, map_add, NahmDR.TCount.evO_C, AddSubgroupClass.coe_sub,
        MulMemClass.coe_mul, AddMemClass.coe_add, coe_qO]
      rw [vX, vY]
      unfold hessDet
      ring
    -- `E₂` vanishes: `Ψ₂ = D²E₂` once `Ψ₁ = rD³`
    have vE : ((evO sO hs E2S : O7) : C7) = ((evO sO hs JS : O7) : C7) +
        (rO : C7) * (((evO sO hs DS : O7) : C7) * ((evO sO hs DS : O7) : C7) *
          ((evO sO hs AS : O7) : C7)) +
        (cO : C7) * (((evO sO hs DS : O7) : C7) * ((evO sO hs DS : O7) : C7) *
          (((evO sO hs DS : O7) : C7) * ((evO sO hs DS : O7) : C7))) := by
      rw [hE2S]
      simp only [map_add, map_mul, NahmDR.TCount.evO_C, AddMemClass.coe_add, MulMemClass.coe_mul]
    have hE0 : evO sO hs E2S = 0 := by
      apply Subtype.ext
      rw [vE, vJ, vA, vD, vrO, vcO, ZeroMemClass.coe_zero]
      have hdiv := Div14.psi2_div (aQ : C7) bQ dQ BQ CQ (q.1 / (1 - q.1)) (q.2 / (1 - q.2)) hDq
      rw [hq2, hq1] at hdiv
      have hD2 : hessDet (aQ : C7) bQ dQ (q.1 / (1 - q.1)) (q.2 / (1 - q.2)) ^ 2 ≠ 0 :=
        pow_ne_zero 2 hDq
      refine (mul_eq_zero.mp ?_).resolve_left hD2
      linear_combination (-1 : C7) * hdiv
    exact ⟨sO, hs, hsO, hG0, hE0, vy⟩
  choose sO hs hsO hGz hEz hYv using fun i => pt (p i) (hS i).1 (hS i).2.1 (hS i).2.2.1
    (hS i).2.2.2 (hDne i) (hψ1 i) (hψ2 i)
  -- the four zeros are distinct
  have evO_congr : ∀ (t t' : O7) (ht : ‖(t : C7)‖ < 1) (ht' : ‖(t' : C7)‖ < 1)
      (F : PowerSeries O7), t = t' → evO t ht F = evO t' ht' F := by
    intro t t' ht ht' F e
    subst e
    rfl
  have hinj : Function.Injective fun i => ((sO i : O7) : C7) := by
    intro i j hij
    have hij' : ((sO i : O7) : C7) = ((sO j : O7) : C7) := hij
    have hO : sO i = sO j := Subtype.ext hij'
    apply hp
    have e1 : (p i).1 = (p j).1 := by
      have k := (hsO i).symm.trans (hij'.trans (hsO j))
      have k2 : ((p i).1 - xc E.H aQ) / xc E.H aQ * xc E.H aQ =
          ((p j).1 - xc E.H aQ) / xc E.H aQ * xc E.H aQ := by rw [k]
      rw [div_mul_cancel₀ _ hx00, div_mul_cancel₀ _ hx00] at k2
      linear_combination k2
    have e2 : (p i).2 = (p j).2 := by
      rw [← hYv i, ← hYv j, evO_congr (sO i) (sO j) (hs i) (hs j) _ hO]
    exact Prod.ext e1 e2
  -- the coefficients
  have Rco : ∀ {L : List T} {F : PowerSeries O7} {n : ℕ}, Rep 2 6 (ψ2 u) L F → n < 6 →
      R2 (ψ2 u) (lget L n) ((coeff n F : O7) : C7) := fun hL hn => ⟨_, rfl, hL _ hn⟩
  have sm : ∀ {L : List T} {F : PowerSeries O7} {n i : ℕ}, i ≤ 2 → Rep 2 6 (ψ2 u) L F →
      n < 6 → jdv i (lget L n) = true → ‖((coeff n F : O7) : C7)‖ ≤ 7⁻¹ ^ i :=
    fun {L} {F} {n} {i} hi hL hn hj => norm_ψ2 hi (hL n hn) (jdv_M7 hj u)
  have hDDs := Rep_mul (Rep_mul hDs hDs) hAs
  have hD4s := Rep_mul (Rep_mul hDs hDs) (Rep_mul hDs hDs)
  have eDDA : DDA E = lmul 6 (lmul 6 (DLE E) (DLE E)) (AL E) := rfl
  have eD4 : D4L E = lmul 6 (lmul 6 (DLE E) (DLE E)) (lmul 6 (DLE E) (DLE E)) := rfl
  have cor : ∀ n, n < 5 → ‖((coeff n (DS * DS * AS) : O7) : C7)‖ ≤ 7⁻¹ ^ 2 ∧
      ‖((coeff n (DS * DS * (DS * DS)) : O7) : C7)‖ ≤ 7⁻¹ ^ 2 := by
    intro n hn
    have h := List.all_eq_true.mp jDD n (List.mem_range.mpr hn)
    simp only [Bool.and_eq_true] at h
    rw [eDDA, eD4] at h
    exact ⟨sm le_rfl hDDs (by omega) h.1, sm le_rfl hD4s (by omega) h.2⟩
  have gco : ∀ n, ((coeff n E2S : O7) : C7) = ((coeff n JS : O7) : C7) +
      (rO : C7) * ((coeff n (DS * DS * AS) : O7) : C7) +
      (cO : C7) * ((coeff n (DS * DS * (DS * DS)) : O7) : C7) := by
    intro n
    rw [hE2S, map_add, map_add, coeff_C_mul, coeff_C_mul]
    simp only [AddMemClass.coe_add, MulMemClass.coe_mul]
  have nrO : ‖(rO : C7)‖ ≤ 1 := mem_O7.mp rO.2
  have ncO : ‖(cO : C7)‖ ≤ 1 := mem_O7.mp cO.2
  have gJ : ∀ n, n < 5 →
      ‖((coeff n E2S : O7) : C7) - ((coeff n JS : O7) : C7)‖ ≤ 7⁻¹ * 7⁻¹ := by
    intro n hn
    obtain ⟨c1, c2⟩ := cor n hn
    rw [gco n]
    have e : ((coeff n JS : O7) : C7) + (rO : C7) * ((coeff n (DS * DS * AS) : O7) : C7) +
        (cO : C7) * ((coeff n (DS * DS * (DS * DS)) : O7) : C7) - ((coeff n JS : O7) : C7) =
        (rO : C7) * ((coeff n (DS * DS * AS) : O7) : C7) +
          (cO : C7) * ((coeff n (DS * DS * (DS * DS)) : O7) : C7) := by ring
    rw [e]
    refine nle_add ?_ ?_
    · rw [norm_mul]
      exact ((mul_le_of_le_one_left (norm_nonneg _) nrO).trans c1).trans (le_of_eq (sq _))
    · rw [norm_mul]
      exact ((mul_le_of_le_one_left (norm_nonneg _) ncO).trans c2).trans (le_of_eq (sq _))
  have gsmall : ∀ n, n < 4 → jdv 1 (lget (JL E) n) = true →
      ‖((coeff n E2S : O7) : C7)‖ ≤ 7⁻¹ := by
    intro n hn hj
    have hJn : ‖((coeff n JS : O7) : C7)‖ ≤ 7⁻¹ := by
      have h := sm (by norm_num : 1 ≤ 2) hJs (by omega) hj
      rwa [pow_one] at h
    have e : ((coeff n E2S : O7) : C7) = ((coeff n JS : O7) : C7) +
        (((coeff n E2S : O7) : C7) - ((coeff n JS : O7) : C7)) := by ring
    rw [e]
    exact nle_add hJn ((gJ n (by omega)).trans (by norm_num))
  have hJ4 : ‖((coeff 4 JS : O7) : C7)‖ = 1 := norm_one_of_unit7 uJ4 (hJs 4 (by norm_num))
  have hg4 : ‖((coeff 4 E2S : O7) : C7)‖ = 1 := by
    have e : ((coeff 4 E2S : O7) : C7) = ((coeff 4 JS : O7) : C7) +
        (((coeff 4 E2S : O7) : C7) - ((coeff 4 JS : O7) : C7)) := by ring
    have hlt : ‖((coeff 4 E2S : O7) : C7) - ((coeff 4 JS : O7) : C7)‖ <
        ‖((coeff 4 JS : O7) : C7)‖ := by
      rw [hJ4]
      exact lt_of_le_of_lt (gJ 4 (by norm_num)) (by norm_num)
    rw [e, nadd_of_lt hlt, hJ4]
  have hf4 : ‖((coeff 4 GS : O7) : C7)‖ ≤ 7⁻¹ := by
    have h := sm (by norm_num : 1 ≤ 2) hGs (by norm_num) jG4
    rwa [pow_one] at h
  -- the comparison
  have cmp := Cmp14.cmp_four (u := fun i => ((sO i : O7) : C7)) hinj (fun i => hs i)
    (f := fun n => ((coeff n GS : O7) : C7)) (g := fun n => ((coeff n E2S : O7) : C7))
    (fun n => mem_O7.mp (coeff n GS).2) (fun n => mem_O7.mp (coeff n E2S).2)
    (gsmall 0 (by norm_num) jJ0) (gsmall 1 (by norm_num) jJ1) (gsmall 2 (by norm_num) jJ2)
    (gsmall 3 (by norm_num) jJ3) hg4 hf4
    (fun i => by
      show StrassmannC.ev (fun n => ((coeff n GS : O7) : C7)) ((sO i : O7) : C7) = 0
      rw [← coe_evO_eq_ev GS (hs i), hGz i, ZeroMemClass.coe_zero])
    (fun i => by
      show StrassmannC.ev (fun n => ((coeff n E2S : O7) : C7)) ((sO i : O7) : C7) = 0
      rw [← coe_evO_eq_ev E2S (hs i), hEz i, ZeroMemClass.coe_zero])
  have cmpJ' : ‖((coeff 1 GS : O7) : C7) * ((coeff 4 JS : O7) : C7) -
      ((coeff 5 GS : O7) : C7) * ((coeff 0 JS : O7) : C7)‖ ≤ 7⁻¹ * 7⁻¹ := by
    have e : ((coeff 1 GS : O7) : C7) * ((coeff 4 JS : O7) : C7) -
        ((coeff 5 GS : O7) : C7) * ((coeff 0 JS : O7) : C7) =
        (((coeff 1 GS : O7) : C7) * ((coeff 4 E2S : O7) : C7) -
          ((coeff 5 GS : O7) : C7) * ((coeff 0 E2S : O7) : C7)) -
        ((coeff 1 GS : O7) : C7) * (((coeff 4 E2S : O7) : C7) - ((coeff 4 JS : O7) : C7)) +
        ((coeff 5 GS : O7) : C7) * (((coeff 0 E2S : O7) : C7) - ((coeff 0 JS : O7) : C7)) := by
      ring
    rw [e]
    refine nle_add (nle_sub cmp ?_) ?_
    · rw [norm_mul]
      exact (mul_le_of_le_one_left (norm_nonneg _) (mem_O7.mp (coeff 1 GS).2)).trans
        (gJ 4 (by norm_num))
    · rw [norm_mul]
      exact (mul_le_of_le_one_left (norm_nonneg _) (mem_O7.mp (coeff 5 GS).2)).trans
        (gJ 0 (by norm_num))
  have ecmp : cmpJ E = lget (GsL E) 1 * lget (JL E) 4 - lget (GsL E) 5 * lget (JL E) 0 := rfl
  have Rc : R2 (ψ2 u) (cmpJ E) (((coeff 1 GS : O7) : C7) * ((coeff 4 JS : O7) : C7) -
      ((coeff 5 GS : O7) : C7) * ((coeff 0 JS : O7) : C7)) := by
    rw [ecmp]
    exact ((Rco (n := 1) hGs (by norm_num)).mul (Rco (n := 4) hJs (by norm_num))).sub
      ((Rco (n := 5) hGs (by norm_num)).mul (Rco (n := 0) hJs (by norm_num)))
  rw [← hu]
  exact dv2_of_R2 Rc cmpJ'

end NahmDR.Mix14
