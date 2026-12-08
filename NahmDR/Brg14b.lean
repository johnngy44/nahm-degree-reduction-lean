import NahmDR.Brg14a
import NahmDR.Sem14

/-!
# The single-point test at a rational census entry (Section 14)

"A complete classification of modular Nahm sums of rank two" (arXiv:2611.12868), Section 14.
`t2_ent`: if `Cen14.checkEnt E` holds, then at an Eisenstein centre of the entry (rational
parameters with the entry's first digits, centre `a + X₀ = H`, `Y₀ = b²/H − d`) no solution in the
residue disc has `Ψ₂ = 0`. The proof assembles `Disc14.disc_core` (`‖s‖³ = 1/7`), `Sem14.t2key`
(`G(s) = 0`), the census data through `Brg14a`, and `Sem14.t2_core`.
-/

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 1600000

open PowerSeries NahmDR.Strassmann NahmDR.Branch7 NahmDR.Gauss7 NahmDR.FlatExtra NahmDR.Mod14
  NahmDR.Img14 NahmDR.Curve14 NahmDR.Jet14 NahmDR.Cen14 NahmDR.Cubic22 NahmDR.Soft22
  NahmDR.Disc14

namespace NahmDR.Brg14

/-! ## The centre of an entry -/

/-- `X₀ = H − a`. -/
def Xc (H : ℕ) (a : C7) : C7 := (H : C7) - a

/-- `Y₀ = b²/H − d`. -/
def Yc (H : ℕ) (b d : C7) : C7 := b * b * (H : C7)⁻¹ - d

/-- `x₀ = X₀/(1 + X₀)`. -/
def xc (H : ℕ) (a : C7) : C7 := Xc H a * (1 + Xc H a)⁻¹

/-- `y₀ = Y₀/(1 + Y₀)`. -/
def yc (H : ℕ) (b d : C7) : C7 := Yc H b d * (1 + Yc H b d)⁻¹

/-! ## Small facts -/

theorem norm_one_of_pow6 {x ξ : C7} (h : x ^ 6 = 1 + ξ) (hξ : ‖ξ‖ < 1) : ‖x‖ = 1 := by
  have h1 : ‖(1 : C7) + ξ‖ = 1 := by
    have hlt : ‖ξ‖ < ‖(1 : C7)‖ := by rwa [norm_one]
    rw [nadd_of_lt hlt, norm_one]
  have h2 : ‖x‖ ^ 6 = 1 := by rw [← norm_pow, h, h1]
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) (by norm_num)).mp h2

theorem one_sub_ne_zero_of_close {x x0 : C7} (h : ‖x - x0‖ < 1) (h1 : ‖1 - x0‖ = 1) :
    (1 : C7) - x ≠ 0 := by
  have e : (1 : C7) - x = (1 - x0) + (x0 - x) := by ring
  have hlt : ‖x0 - x‖ < ‖1 - x0‖ := by
    rw [h1, norm_sub_rev]
    exact h
  intro h0
  have h2 := nadd_of_lt hlt
  rw [← e, h0, norm_zero, h1] at h2
  exact zero_ne_one h2

theorem ne_zero_of_norm_one {x : C7} (h : ‖x‖ = 1) : x ≠ 0 := by
  intro h0
  rw [h0, norm_zero] at h
  exact zero_ne_one h

theorem val_of_rel {n p : ℤ} {c : ℤ_[7]} (h : (n : ℤ_[7]) * c = (p : ℤ_[7])) :
    (n : C7) * ιC c = p := by
  have k := congrArg ιC h
  simpa only [map_mul, map_intCast] using k

/-- `ιC c = p'/n'` from `n c = p` with `n = n' M`, `p = p' M`. -/
theorem val_quot {n p : ℤ} {c : ℤ_[7]} (h : (n : ℤ_[7]) * c = (p : ℤ_[7])) {n' p' M : C7}
    (hM : M ≠ 0) (hn : (n : C7) = n' * M) (hp : (p : C7) = p' * M) (hn' : n' ≠ 0) :
    ιC c = p' * n'⁻¹ := by
  have k := val_of_rel h
  rw [hn, hp] at k
  have k' : M * (n' * ιC c - p') = 0 := by linear_combination k
  have k'' := (mul_eq_zero.mp k').resolve_left hM
  calc ιC c = n'⁻¹ * (n' * ιC c) := by rw [← mul_assoc, inv_mul_cancel₀ hn', one_mul]
    _ = p' * n'⁻¹ := by rw [show n' * ιC c = p' by linear_combination k'']; ring

/-- A hat coefficient at level `343`. -/
theorem πk3_hat (u : U5) (L : List T) {n0 n : ℕ} (hn : n < n0) :
    πk 3 (coeff n (hat u L n0)) = ψ3 u (lget L n) := by
  rw [coeff_hat, if_pos hn, ψ3_apply, ιk_val]

/-- A full list is the hat of its first nine entries. -/
theorem Rep_hat9 (u : U5) (L : List T) : Rep 3 9 (ψ3 u) L (hat u L 9) := by
  intro n hn
  exact πk3_hat u L hn

theorem Rep_mono {R : Type*} [CommRing R] {k N M : ℕ} {ψ : R →+* Rk k} {L : List R}
    {f : PowerSeries O7} (h : Rep k N ψ L f) (hMN : M ≤ N) : Rep k M ψ L f :=
  fun n hn => h n (by omega)

/-- The second digits are digits. -/
theorem val_dig (q : ℚ) : ((dig2 q : ℕ) : B3).val = dig2 q := by
  rw [ZMod.val_natCast]
  exact Nat.mod_eq_of_lt (lt_trans (dig2_lt q) (by norm_num))

/-! ## The single-point test at an entry -/

/-- **The single-point test at a rational entry.** -/
theorem t2_ent (E : Ent) (hE : checkEnt E = true)
    {aQ bQ dQ BQ CQ : ℚ} (ia : Nat.Coprime 7 aQ.den) (ib : Nat.Coprime 7 bQ.den)
    (idd : Nat.Coprime 7 dQ.den) (iB : Nat.Coprime 7 BQ.den) (iC : Nat.Coprime 7 CQ.den)
    (da : (qmod 2 aQ).val % 7 = E.a) (db : (qmod 2 bQ).val % 7 = E.b)
    (dd : (qmod 2 dQ).val % 7 = E.d) (dB : (qmod 2 BQ).val % 7 = E.B)
    (dC : (qmod 2 CQ).val % 7 = E.C)
    {m : ℕ} {α β δ : ℤ} (hm : Nat.Coprime 7 m) (ha : (aQ : C7) * m = α)
    (hb : (bQ : C7) * m = β) (hd : (dQ : C7) * m = δ)
    {η1 η2 : C7} (hη1 : ‖η1‖ ≤ 7⁻¹) (hη2 : ‖η2‖ ≤ 7⁻¹)
    (E10 : xc E.H aQ ^ α * yc E.H bQ dQ ^ β = (1 + η1) * (1 - xc E.H aQ) ^ m)
    (E20 : xc E.H aQ ^ β * yc E.H bQ dQ ^ δ = (1 + η2) * (1 - yc E.H bQ dQ) ^ m)
    (hEis : ‖(bQ : C7) * η1 - ((aQ : C7) + Xc E.H aQ) * η2‖ = 7⁻¹)
    (hq : ‖qcub (aQ : C7) bQ dQ ((aQ : C7) + Xc E.H aQ)‖ ≤ 7⁻¹)
    (hdq : ‖dqcub (aQ : C7) bQ dQ ((aQ : C7) + Xc E.H aQ)‖ = 1)
    (S : Finset (C7 × C7))
    (hS : ∀ p ∈ S, (1 - p.1) ^ m = p.1 ^ α * p.2 ^ β ∧ (1 - p.2) ^ m = p.1 ^ β * p.2 ^ δ ∧
      ‖p.1 - xc E.H aQ‖ < 1 ∧ ‖p.2 - yc E.H bQ dQ‖ < 1) :
    ∀ p ∈ S, Psi (aQ : C7) bQ dQ BQ CQ (p.1 / (1 - p.1)) (p.2 / (1 - p.2)) 2 ≠ 0 := by
  classical
  -- the checks
  obtain ⟨cH, c6, cinv, iX, iY, i6b, ib', i1x, i1yC, iG3, jξx, jξy, jξ1x, jξ1y, jR0, jR1, jR2,
    jD0, jD1, uD2, jA0, jJ0, jJ1, jG0, jG1, jG2, uG3, jE, jQ0, jQ1, jQ2, jc0, jc1, jc2, zc,
    hkill⟩ := checkEnt_spec E hE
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
  -- norms of the exponents
  have nm : ‖(m : C7)‖ = 1 := C7.norm_natCast_eq_one hm
  have hm0 : (m : C7) ≠ 0 := ne_zero_of_norm_one nm
  have hβ : ‖(β : C7)‖ = 1 := by rw [← hb, norm_mul, nb, nm, mul_one]
  have hβ0 : (β : C7) ≠ 0 := ne_zero_of_norm_one hβ
  -- the residue disc of the centre
  obtain ⟨-, hs3all⟩ := (disc_core hm hβ ha hb hd nx0 n1x0 ny0 n1y0 hXx hYy hη1 hη2 E10 E20 hDc
    hq hdq S hS).1 hEis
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
  have hRs : Rep 2 6 (ψ2 u) (RL E) (blockS R1p wO (frac (xs x0O) ux)
      (frac (ys k1 k2 hκ y0O (br k0 h1)) uy)) :=
    Rep_blockL R1p (hpc _ int_R1) (parV E) wO hvw (ψ2_qmod u) hXs hYs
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
  -- the hats
  have cl : ∀ {L : List T} {f : PowerSeries O7} {N : ℕ}, Rep 2 N (ψ2 u) L f →
      ∀ n < N, ‖((coeff n f : O7) : C7) - ((coeff n (hat u L N) : O7) : C7)‖ ≤ 7⁻¹ ^ 2 := by
    intro L f N hL n hn
    rw [← πk_eq, hL n hn, πk2_hat u L hn]
  have sm : ∀ {L : List T} {N n : ℕ}, n < N → jdv 1 (lget L n) = true →
      ‖((coeff n (hat u L N) : O7) : C7)‖ ≤ 7⁻¹ := by
    intro L N n hn hj
    have h := norm_ψ3 (by norm_num : 1 ≤ 3) (πk3_hat u L hn) (jdv_M7 hj u)
    rwa [pow_one] at h
  -- the identity at level 343
  have i365 : Nat.Coprime 7 (36 / 5 : ℚ).den := by native_decide
  have hRep3 : Rep 3 9 (ψ3 u) (E9 E) (C (qO (36 / 5) i365) * (hat u (RL E) 6 * hat u (RL E) 6) +
      hat u (DLE E) 5 * hat u (RL E) 6 * hat u (AL E) 4 + hat u (DLE E) 5 * hat u (DLE E) 5 *
      hat u (JL E) 5 - hat u (QC E).1 9 * hat u (GsL E) 6 - hat u (QC E).2 3) := by
    have hR := Rep_hat u (RL E) 6 (by norm_num)
    have hD := Rep_hat u (DLE E) 5 (by norm_num)
    have hA := Rep_hat u (AL E) 4 (by norm_num)
    have hJ := Rep_hat u (JL E) 5 (by norm_num)
    have hG := Rep_hat u (GsL E) 6 (by norm_num)
    have hQ := Rep_hat9 u (QC E).1
    have hzc : ∀ n < 6, lget (QC E).2 (n + 3) = 0 := fun n hn =>
      beq_iff_eq.mp (List.all_eq_true.mp zc n (List.mem_range.mpr hn))
    have hc := Rep_hat3 u (QC E).2 hzc
    exact Rep_sub (Rep_sub (Rep_add (Rep_add (Rep_scale _ (ψ3_qmod u _ i365) (Rep_mul hR hR))
      (Rep_mul (Rep_mul hD hR) hA)) (Rep_mul (Rep_mul hD hD) hJ)) (Rep_mul hQ hG)) hc
  have sE : ∀ n < 9, ‖((coeff n (C (qO (36 / 5) i365) * (hat u (RL E) 6 * hat u (RL E) 6) +
      hat u (DLE E) 5 * hat u (RL E) 6 * hat u (AL E) 4 + hat u (DLE E) 5 * hat u (DLE E) 5 *
      hat u (JL E) 5 - hat u (QC E).1 9 * hat u (GsL E) 6 - hat u (QC E).2 3) : O7) : C7)‖ ≤
      7⁻¹ ^ min 3 ((11 - n) / 3) := by
    intro n hn
    exact norm_ψ3 (min_le_left _ _) (hRep3 n hn)
      (jdv_M7 (List.all_eq_true.mp jE n (List.mem_range.mpr hn)) u)
  have hc : ∀ n < 3, coeff n (hat u (QC E).2 3) = 0 ∨
      ‖((coeff n (hat u (QC E).2 3) : O7) : C7)‖ = 7⁻¹ ^ 2 := by
    intro n hn
    have hj : jdv 2 (lget (QC E).2 n) = true := by
      interval_cases n
      · exact jc0
      · exact jc1
      · exact jc2
    rw [coeff_hat, if_pos hn]
    rcases norm_val_M7two (jdv_M7 hj u) with h | h
    · left
      apply Subtype.ext
      rw [Subring.coe_natCast, ZeroMemClass.coe_zero]
      exact h
    · right
      rw [Subring.coe_natCast]
      exact h
  have hc' : ∃ n < 3, coeff n (hat u (QC E).2 3) ≠ 0 := by
    have hu0 : u.u0.val < 7 := by rw [u0e, val_dig]; exact dig2_lt aQ
    have hu1 : u.u1.val < 7 := by rw [u1e, val_dig]; exact dig2_lt bQ
    have hu2 : u.u2.val < 7 := by rw [u2e, val_dig]; exact dig2_lt dQ
    have nz : ∀ n < 3, u.ev (lget (QC E).2 n) ≠ 0 → coeff n (hat u (QC E).2 3) ≠ 0 := by
      intro n hn hne h0
      rw [coeff_hat, if_pos hn] at h0
      apply hne
      have h1' : (((u.ev (lget (QC E).2 n)).val : ℕ) : C7) = 0 := by
        have h2' := congrArg Subtype.val h0
        rw [Subring.coe_natCast, ZeroMemClass.coe_zero] at h2'
        exact h2'
      exact (ZMod.val_eq_zero _).mp (Nat.cast_eq_zero.mp h1')
    rcases kill_spec hkill u hu0 hu1 hu2 with h | h | h
    · exact ⟨0, by norm_num, nz 0 (by norm_num) h⟩
    · exact ⟨1, by norm_num, nz 1 (by norm_num) h⟩
    · exact ⟨2, by norm_num, nz 2 (by norm_num) h⟩
  -- at a solution
  intro p hp
  obtain ⟨Ep1, Ep2, cx, cy⟩ := hS p hp
  have hs3 := hs3all p hp
  have hlt : ‖(p.1 - xc E.H aQ) / xc E.H aQ‖ < 1 := by
    rw [norm_div, nx0, div_one]
    exact cx
  obtain ⟨sO, hsO⟩ : ∃ z : O7, (z : C7) = (p.1 - xc E.H aQ) / xc E.H aQ :=
    ⟨⟨_, mem_O7.mpr hlt.le⟩, rfl⟩
  have hs : ‖(sO : C7)‖ < 1 := by rw [hsO]; exact hlt
  have hs3' : ‖(sO : C7)‖ ^ 3 = 7⁻¹ := by rw [hsO]; exact hs3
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
  have hG0 : evO sO hs (Gc k1 k2 k3 k4 hκ YO (br k0 h1) (br g0 h2 * br k5 h1)) = 0 :=
    Subtype.ext kG
  -- the coordinates
  have vx : ((evO sO hs (xs x0O) : O7) : C7) = p.1 := by
    rw [eval_xs, hx0O, hsO]
    have e := div_mul_cancel₀ (p.1 - xc E.H aQ) hx00
    linear_combination e
  have vy : ((evO sO hs (ys k1 k2 hκ y0O (br k0 h1)) : O7) : C7) = p.2 := by
    rw [eval_ys k1 k2 hκ y0O (br k0 h1) hs hξ (by rw [hξO]; ring), hy0O, kY]
    rfl
  have p1ne : (1 : C7) - p.1 ≠ 0 := one_sub_ne_zero_of_close cx n1x0
  have p2ne : (1 : C7) - p.2 ≠ 0 := one_sub_ne_zero_of_close cy n1y0
  have vX : ((evO sO hs (frac (xs x0O) ux) : O7) : C7) = p.1 / (1 - p.1) := by
    rw [frac_eval' (xs x0O) ux (by rw [constantCoeff_xs, hux, coe_unitOfNorm]) hs
      (by rw [vx]; exact p1ne), vx]
  have vY : ((evO sO hs (frac (ys k1 k2 hκ y0O (br k0 h1)) uy) : O7) : C7) =
      p.2 / (1 - p.2) := by
    rw [frac_eval' (ys k1 k2 hκ y0O (br k0 h1)) uy (by rw [constantCoeff_ys, huy, coe_unitOfNorm])
      hs (by rw [vy]; exact p2ne), vy]
  -- the values of the blocks
  have vR : ((evO sO hs (blockS R1p wO (frac (xs x0O) ux)
      (frac (ys k1 k2 hκ y0O (br k0 h1)) uy)) : O7) : C7) =
      QPoly.eval (Div14.pt (aQ : C7) bQ dQ BQ CQ (p.1 / (1 - p.1)) (p.2 / (1 - p.2))) Div14.R1 := by
    rw [← vX, ← vY]
    exact coe_ev_block Div14.R1 int_R1 deg_R1 wO (aQ : C7) bQ dQ BQ CQ hwpt _ _ hs
  have vA : ((evO sO hs (blockS AGp wO (frac (xs x0O) ux)
      (frac (ys k1 k2 hκ y0O (br k0 h1)) uy)) : O7) : C7) =
      QPoly.eval (Div14.pt (aQ : C7) bQ dQ BQ CQ (p.1 / (1 - p.1)) (p.2 / (1 - p.2))) Div14.AG := by
    rw [← vX, ← vY]
    exact coe_ev_block Div14.AG int_AG deg_AG wO (aQ : C7) bQ dQ BQ CQ hwpt _ _ hs
  have vJ : ((evO sO hs (blockS J2p wO (frac (xs x0O) ux)
      (frac (ys k1 k2 hκ y0O (br k0 h1)) uy)) : O7) : C7) =
      QPoly.eval (Div14.pt (aQ : C7) bQ dQ BQ CQ (p.1 / (1 - p.1)) (p.2 / (1 - p.2))) Div14.J2 := by
    rw [← vX, ← vY]
    exact coe_ev_block Div14.J2 int_J2 deg_J2 wO (aQ : C7) bQ dQ BQ CQ hwpt _ _ hs
  have vD : ((evO sO hs ((C (qO aQ ia) + frac (xs x0O) ux) *
      (C (qO dQ idd) + frac (ys k1 k2 hκ y0O (br k0 h1)) uy) - C (qO bQ ib * qO bQ ib)) : O7) :
      C7) = hessDet (aQ : C7) bQ dQ (p.1 / (1 - p.1)) (p.2 / (1 - p.2)) := by
    simp only [map_sub, map_mul, map_add, NahmDR.TCount.evO_C, AddSubgroupClass.coe_sub,
      MulMemClass.coe_mul, AddMemClass.coe_add, coe_qO]
    rw [vX, vY]
    unfold hessDet
    ring
  -- `D(P) ≠ 0`
  have hDP := Sem14.dP_ne_zero hs hs3' _ (hat u (DLE E) 5)
    (Sem14.close_ev hs hs3' _ _ (N := 5) (K := 5) le_rfl (by norm_num)
      (fun n hn => hat_zero u (DLE E) hn) (cl (Rep_mono hDs (by norm_num))))
    (sm (by norm_num) jD0) (sm (by norm_num) jD1)
    (by
      rw [coeff_hat, if_pos (by norm_num : 2 < 5), Subring.coe_natCast]
      exact norm_val_unit (unit7_spec uD2 u))
  rw [vD] at hDP
  -- the divided form at `P`
  rw [Div14.psi2_div _ _ _ _ _ _ _ hDP, Div14.psi_one _ _ _ _ _ _ _ hDP]
  intro hΨ
  rw [← vR, ← vA, ← vJ, ← vD] at hΨ
  have h365 : ((qO (36 / 5) i365 : O7) : C7) = 36 / 5 := by
    rw [coe_qO]
    norm_num
  exact Sem14.t2_core hs hs3'
    (blockS R1p wO (frac (xs x0O) ux) (frac (ys k1 k2 hκ y0O (br k0 h1)) uy))
    ((C (qO aQ ia) + frac (xs x0O) ux) * (C (qO dQ idd) + frac (ys k1 k2 hκ y0O (br k0 h1)) uy) -
      C (qO bQ ib * qO bQ ib))
    (blockS AGp wO (frac (xs x0O) ux) (frac (ys k1 k2 hκ y0O (br k0 h1)) uy))
    (blockS J2p wO (frac (xs x0O) ux) (frac (ys k1 k2 hκ y0O (br k0 h1)) uy))
    (Gc k1 k2 k3 k4 hκ YO (br k0 h1) (br g0 h2 * br k5 h1))
    (hat u (RL E) 6) (hat u (DLE E) 5) (hat u (AL E) 4) (hat u (JL E) 5) (hat u (GsL E) 6)
    (hat u (QC E).1 9) (hat u (QC E).2 3) (qO (36 / 5) i365) h365
    (fun n hn => hat_zero u _ hn) (fun n hn => hat_zero u _ hn) (fun n hn => hat_zero u _ hn)
    (fun n hn => hat_zero u _ hn) (fun n hn => hat_zero u _ hn) (fun n hn => hat_zero u _ hn)
    (cl hRs) (cl (Rep_mono hDs (by norm_num))) (cl (Rep_mono hAs (by norm_num)))
    (cl (Rep_mono hJs (by norm_num))) (cl hGs)
    (by
      intro n hn
      interval_cases n
      · exact sm (by norm_num) jR0
      · exact sm (by norm_num) jR1
      · exact sm (by norm_num) jR2)
    (by
      intro n hn
      interval_cases n
      · exact sm (by norm_num) jD0
      · exact sm (by norm_num) jD1)
    (by
      intro n hn
      interval_cases n
      exact sm (by norm_num) jA0)
    (by
      intro n hn
      interval_cases n
      · exact sm (by norm_num) jJ0
      · exact sm (by norm_num) jJ1)
    (by
      intro n hn
      interval_cases n
      · exact sm (by norm_num) jQ0
      · exact sm (by norm_num) jQ1
      · exact sm (by norm_num) jQ2)
    sE hc hc' hG0 hΨ

end NahmDR.Brg14
