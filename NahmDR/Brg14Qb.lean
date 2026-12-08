import NahmDR.Brg14Qa
import NahmDR.Brg14b
import NahmDR.SemTr14

/-!
# The single-point tests at a quadratic census entry (Section 14)

"A complete classification of modular Nahm sums of rank two" (arXiv:2611.12868), Section 14.
`tq_ent`: if `Cen14Q.checkQ E` holds, then at an Eisenstein centre of the entry built from a root
`θO` of `h` (either root: the census is the same), no solution in the residue disc has `Ψ₂ = 0`
and `λ₁ = Ψ₁/D³` rational. At the digit vector of the parameters the census verdict is the `Ψ₂`
test (`Sem14.t2_core`) or the rationality test (`SemTr14.tr_core`). The proof follows
`Brg14b.t2_ent` with `T[θ]` (`Brg14Qa`) and the principal units `z⁴⁸`.
-/

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 3200000

open PowerSeries NahmDR.Strassmann NahmDR.Branch7 NahmDR.Gauss7 NahmDR.FlatExtra NahmDR.Mod14
  NahmDR.Img14 NahmDR.Curve14 NahmDR.Jet14 NahmDR.Cen14 NahmDR.Cen14Q NahmDR.Cubic22
  NahmDR.Soft22 NahmDR.Disc14 NahmDR.Brg14

namespace NahmDR.Brg14Q

/-! ## The centre of a quadratic entry -/

/-- `X₀ = θ − a`. -/
def Xq (θ : O7) (a : C7) : C7 := (θ : C7) - a

/-- `Y₀ = b²/θ − d`. -/
def Yq (θ : O7) (b d : C7) : C7 := b * b * (θ : C7)⁻¹ - d

/-- `x₀ = X₀/(1 + X₀)`. -/
def xq (θ : O7) (a : C7) : C7 := Xq θ a * (1 + Xq θ a)⁻¹

/-- `y₀ = Y₀/(1 + Y₀)`. -/
def yq (θ : O7) (b d : C7) : C7 := Yq θ b d * (1 + Yq θ b d)⁻¹

theorem norm_one_of_pow48 {x ξ : C7} (h : x ^ 48 = 1 + ξ) (hξ : ‖ξ‖ < 1) : ‖x‖ = 1 := by
  have h1 : ‖(1 : C7) + ξ‖ = 1 := by
    have hlt : ‖ξ‖ < ‖(1 : C7)‖ := by rwa [norm_one]
    rw [nadd_of_lt hlt, norm_one]
  have h2 : ‖x‖ ^ 48 = 1 := by rw [← norm_pow, h, h1]
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) (by norm_num)).mp h2

/-! ## The tests at a quadratic entry -/

/-- **The single-point tests at a quadratic entry.** -/
theorem tq_ent (E : EntQ) (hE : checkQ E = true) {θO : O7}
    (hθ : θO * θO = -(E.h0 : O7) - (E.h1 : O7) * θO)
    {aQ bQ dQ BQ CQ : ℚ} (ia : Nat.Coprime 7 aQ.den) (ib : Nat.Coprime 7 bQ.den)
    (idd : Nat.Coprime 7 dQ.den) (iB : Nat.Coprime 7 BQ.den) (iC : Nat.Coprime 7 CQ.den)
    (da : (qmod 2 aQ).val % 7 = E.a) (db : (qmod 2 bQ).val % 7 = E.b)
    (dd : (qmod 2 dQ).val % 7 = E.d) (dB : (qmod 2 BQ).val % 7 = E.B)
    (dC : (qmod 2 CQ).val % 7 = E.C)
    {m : ℕ} {α β δ : ℤ} (hm : Nat.Coprime 7 m) (ha : (aQ : C7) * m = α)
    (hb : (bQ : C7) * m = β) (hd : (dQ : C7) * m = δ)
    {η1 η2 : C7} (hη1 : ‖η1‖ ≤ 7⁻¹) (hη2 : ‖η2‖ ≤ 7⁻¹)
    (E10 : xq θO aQ ^ α * yq θO bQ dQ ^ β = (1 + η1) * (1 - xq θO aQ) ^ m)
    (E20 : xq θO aQ ^ β * yq θO bQ dQ ^ δ = (1 + η2) * (1 - yq θO bQ dQ) ^ m)
    (hEis : ‖(bQ : C7) * η1 - ((aQ : C7) + Xq θO aQ) * η2‖ = 7⁻¹)
    (hq : ‖qcub (aQ : C7) bQ dQ ((aQ : C7) + Xq θO aQ)‖ ≤ 7⁻¹)
    (hdq : ‖dqcub (aQ : C7) bQ dQ ((aQ : C7) + Xq θO aQ)‖ = 1)
    (S : Finset (C7 × C7))
    (hS : ∀ p ∈ S, (1 - p.1) ^ m = p.1 ^ α * p.2 ^ β ∧ (1 - p.2) ^ m = p.1 ^ β * p.2 ^ δ ∧
      ‖p.1 - xq θO aQ‖ < 1 ∧ ‖p.2 - yq θO bQ dQ‖ < 1) :
    ∀ p ∈ S, ∀ r : ℚ,
      Psi (aQ : C7) bQ dQ BQ CQ (p.1 / (1 - p.1)) (p.2 / (1 - p.2)) 1 =
        (r : C7) * hessDet (aQ : C7) bQ dQ (p.1 / (1 - p.1)) (p.2 / (1 - p.2)) ^ 3 →
      Psi (aQ : C7) bQ dQ BQ CQ (p.1 / (1 - p.1)) (p.2 / (1 - p.2)) 2 ≠ 0 := by
  classical
  -- the checks
  obtain ⟨cnf, c48, cinv, iθ, iX, iY, i48b, ib', i1x, i1yC, iG3, jξx, jξy, jξ1x, jξ1y, jR0, jR1,
    jR2, jD0, jD1, uD2, jA0, jJ0, jJ1, jG0, jG1, jG2, uG3, jE, jQ0, jQ1, jQ2, jc0, jc1, jc2, zc,
    jER, jED, jQR0, jQR1, jQR2, jQD0, jQD1, jQD2, jcR0, jcR1, jcR2, jcD0, jcD1, jcD2, zcR, zcD,
    hkill⟩ := checkQ_spec E hE
  -- the digit vector
  obtain ⟨u, hu⟩ : ∃ u : U5, u = digs aQ bQ dQ BQ CQ := ⟨_, rfl⟩
  have u0e : u.u0 = ((dig2 aQ : ℕ) : B3) := by rw [hu]; rfl
  have u1e : u.u1 = ((dig2 bQ : ℕ) : B3) := by rw [hu]; rfl
  have u2e : u.u2 = ((dig2 dQ : ℕ) : B3) := by rw [hu]; rfl
  have u3e : u.u3 = ((dig2 BQ : ℕ) : B3) := by rw [hu]; rfl
  have u4e : u.u4 = ((dig2 CQ : ℕ) : B3) := by rw [hu]; rfl
  -- the parameters modulo 49 (in `T`)
  have Ra : R2 (ψ2 u) (pa (ratE E)) (aQ : C7) := R2_par ia da u (by simp only [ev_pa, u0e, ratE])
  have Rb : R2 (ψ2 u) (pb (ratE E)) (bQ : C7) := R2_par ib db u (by simp only [ev_pb, u1e, ratE])
  have Rd : R2 (ψ2 u) (pd (ratE E)) (dQ : C7) := R2_par idd dd u (by simp only [ev_pd, u2e, ratE])
  have RB : R2 (ψ2 u) (pB (ratE E)) (BQ : C7) := R2_par iB dB u (by simp only [ev_pB, u3e, ratE])
  have RCc : R2 (ψ2 u) (pC (ratE E)) (CQ : C7) := R2_par iC dC u (by simp only [ev_pC, u4e, ratE])
  have πa : πk 2 (qO aQ ia) = ψ2 u (pa (ratE E)) := Ra.πk_of (coe_qO aQ ia)
  have πb : πk 2 (qO bQ ib) = ψ2 u (pb (ratE E)) := Rb.πk_of (coe_qO bQ ib)
  have πd : πk 2 (qO dQ idd) = ψ2 u (pd (ratE E)) := Rd.πk_of (coe_qO dQ idd)
  have πB : πk 2 (qO BQ iB) = ψ2 u (pB (ratE E)) := RB.πk_of (coe_qO BQ iB)
  have πC : πk 2 (qO CQ iC) = ψ2 u (pC (ratE E)) := RCc.πk_of (coe_qO CQ iC)
  -- the same in `T[θ]`
  have Qa : R2g (ψ2Q E θO hθ u) (cq E (pa (ratE E))) (aQ : C7) := R2toG E θO hθ Ra
  have Qb : R2g (ψ2Q E θO hθ u) (cq E (pb (ratE E))) (bQ : C7) := R2toG E θO hθ Rb
  have Qd : R2g (ψ2Q E θO hθ u) (cq E (pd (ratE E))) (dQ : C7) := R2toG E θO hθ Rd
  -- constants
  have h4848 : (48 : B3) * (48 : B3)⁻¹ = 1 := beq_iff_eq.mp c48
  have R48 : R2 (ψ2 u) (J5.const (48 : B3)) (48 : C7) := by
    have h := R2_constNat u 48
    simp only [Nat.cast_ofNat] at h
    exact h
  have h484 : J5.const (48 : B3) * J5.const ((48 : B3)⁻¹) = 1 := by
    rw [const_mul, h4848, const_one]
  have Ri48 : R2 (ψ2 u) inv48 (48 : C7)⁻¹ := R48.inv h484
  have hinvT : ∀ j, j < 5 → ((j + 1 : ℕ) : T) * invT (j + 1) = 1 := fun j hj =>
    beq_iff_eq.mp (List.all_eq_true.mp cinv j (List.mem_range.mpr hj))
  -- the centre `θ`
  have Rθ : R2g (ψ2Q E θO hθ u) (thE E) (θO : C7) := by
    refine ⟨θO, rfl, ?_⟩
    have e1 : (thE E).re = 0 := rfl
    have e2 : (thE E).im = 1 := rfl
    rw [ψ2Q_apply, e1, e2, map_zero, map_one, zero_add, one_mul]
  have hiθ := invOKQ_spec iθ
  have nθ : ‖(θO : C7)‖ = 1 := Rθ.norm_eq_one hiθ
  have hθ0 : (θO : C7) ≠ 0 := ne_zero_of_norm_one nθ
  have RX : R2g (ψ2Q E θO hθ u) (X0Q E) (Xq θO aQ) := Rθ.sub Qa
  have RY : R2g (ψ2Q E θO hθ u) (Y0Q E) (Yq θO bQ dQ) :=
    ((R2toG E θO hθ (Rb.mul Rb)).mul (Rθ.inv hiθ)).sub Qd
  have hiX := invOKQ_spec iX
  have hiY := invOKQ_spec iY
  have R1X : R2g (ψ2Q E θO hθ u) (1 + X0Q E) (1 + Xq θO aQ) := R2g.one.add RX
  have R1Y : R2g (ψ2Q E θO hθ u) (1 + Y0Q E) (1 + Yq θO bQ dQ) := R2g.one.add RY
  have n1X : ‖1 + Xq θO aQ‖ = 1 := R1X.norm_eq_one hiX
  have n1Y : ‖1 + Yq θO bQ dQ‖ = 1 := R1Y.norm_eq_one hiY
  have Rx0 : R2g (ψ2Q E θO hθ u) (x0Q E) (xq θO aQ) := RX.mul (R1X.inv hiX)
  have Ry0 : R2g (ψ2Q E θO hθ u) (y0Q E) (yq θO bQ dQ) := RY.mul (R1Y.inv hiY)
  have hb' := invOK_spec ib'
  have nb : ‖(bQ : C7)‖ = 1 := Rb.norm_eq_one hb'
  have hb0 : (bQ : C7) ≠ 0 := ne_zero_of_norm_one nb
  have Rbi : R2 (ψ2 u) (bi (ratE E)) (bQ : C7)⁻¹ := Rb.inv hb'
  have h48b := invOK_spec i48b
  have R48b : R2 (ψ2 u) (J5.const 48 * pb (ratE E)) (48 * (bQ : C7)) := R48.mul Rb
  have RQbi : R2 (ψ2 u) (Qbi48 E) (48 * (bQ : C7))⁻¹ := R48b.inv h48b
  have n48b : ‖48 * (bQ : C7)‖ = 1 := R48b.norm_eq_one h48b
  have h48b0 : 48 * (bQ : C7) ≠ 0 := ne_zero_of_norm_one n48b
  -- the principal units
  obtain ⟨ξxO, hξxO, πξx⟩ := (R2g_p48 Rx0).sub (R2g.one (ψ := ψ2Q E θO hθ u))
  obtain ⟨ξyO, hξyO, πξy⟩ := (R2g_p48 Ry0).sub (R2g.one (ψ := ψ2Q E θO hθ u))
  obtain ⟨ξ1xO, hξ1xO, πξ1x⟩ :=
    (R2g_p48 ((R2g.one (ψ := ψ2Q E θO hθ u)).sub Rx0)).sub (R2g.one (ψ := ψ2Q E θO hθ u))
  obtain ⟨ξ1yO, hξ1yO, πξ1y⟩ :=
    (R2g_p48 ((R2g.one (ψ := ψ2Q E θO hθ u)).sub Ry0)).sub (R2g.one (ψ := ψ2Q E θO hθ u))
  have nξx : ‖(ξxO : C7)‖ ≤ 7⁻¹ := by
    have h := norm_ψ2Q E θO hθ (by norm_num : 1 ≤ 2) πξx (jdvQ_M7 E jξx u)
    rwa [pow_one] at h
  have nξy : ‖(ξyO : C7)‖ ≤ 7⁻¹ := by
    have h := norm_ψ2Q E θO hθ (by norm_num : 1 ≤ 2) πξy (jdvQ_M7 E jξy u)
    rwa [pow_one] at h
  have nξ1x : ‖(ξ1xO : C7)‖ ≤ 7⁻¹ := by
    have h := norm_ψ2Q E θO hθ (by norm_num : 1 ≤ 2) πξ1x (jdvQ_M7 E jξ1x u)
    rwa [pow_one] at h
  have nξ1y : ‖(ξ1yO : C7)‖ ≤ 7⁻¹ := by
    have h := norm_ψ2Q E θO hθ (by norm_num : 1 ≤ 2) πξ1y (jdvQ_M7 E jξ1y u)
    rwa [pow_one] at h
  have hx : ‖(ξxO : C7)‖ < 1 := lt_of_le_of_lt nξx (by norm_num)
  have hy : ‖(ξyO : C7)‖ < 1 := lt_of_le_of_lt nξy (by norm_num)
  have h1x : ‖(ξ1xO : C7)‖ < 1 := lt_of_le_of_lt nξ1x (by norm_num)
  have h1y : ‖(ξ1yO : C7)‖ < 1 := lt_of_le_of_lt nξ1y (by norm_num)
  have ex : 1 + (ξxO : C7) = xq θO aQ ^ 48 := by rw [hξxO]; ring
  have ey : 1 + (ξyO : C7) = yq θO bQ dQ ^ 48 := by rw [hξyO]; ring
  have e1x : 1 + (ξ1xO : C7) = (1 - xq θO aQ) ^ 48 := by rw [hξ1xO]; ring
  have e1y : 1 + (ξ1yO : C7) = (1 - yq θO bQ dQ) ^ 48 := by rw [hξ1yO]; ring
  have nx0 : ‖xq θO aQ‖ = 1 := norm_one_of_pow48 ex.symm hx
  have ny0 : ‖yq θO bQ dQ‖ = 1 := norm_one_of_pow48 ey.symm hy
  have n1x0 : ‖1 - xq θO aQ‖ = 1 := norm_one_of_pow48 e1x.symm h1x
  have n1y0 : ‖1 - yq θO bQ dQ‖ = 1 := norm_one_of_pow48 e1y.symm h1y
  have hx00 := ne_zero_of_norm_one nx0
  have hy00 := ne_zero_of_norm_one ny0
  have h1x00 := ne_zero_of_norm_one n1x0
  have h1y00 := ne_zero_of_norm_one n1y0
  have h1X0 := ne_zero_of_norm_one n1X
  have h1Y0 := ne_zero_of_norm_one n1Y
  have e1mx : 1 - xq θO aQ = (1 + Xq θO aQ)⁻¹ := by
    unfold xq
    calc 1 - Xq θO aQ * (1 + Xq θO aQ)⁻¹
        = ((1 + Xq θO aQ) - Xq θO aQ) * (1 + Xq θO aQ)⁻¹ := by
          rw [sub_mul, mul_inv_cancel₀ h1X0]
      _ = (1 + Xq θO aQ)⁻¹ := by ring
  have e1my : 1 - yq θO bQ dQ = (1 + Yq θO bQ dQ)⁻¹ := by
    unfold yq
    calc 1 - Yq θO bQ dQ * (1 + Yq θO bQ dQ)⁻¹
        = ((1 + Yq θO bQ dQ) - Yq θO bQ dQ) * (1 + Yq θO bQ dQ)⁻¹ := by
          rw [sub_mul, mul_inv_cancel₀ h1Y0]
      _ = (1 + Yq θO bQ dQ)⁻¹ := by ring
  have hXx : Xq θO aQ * (1 - xq θO aQ) = xq θO aQ := by rw [e1mx]; rfl
  have hYy : Yq θO bQ dQ * (1 - yq θO bQ dQ) = yq θO bQ dQ := by rw [e1my]; rfl
  have hDc : hessDet (aQ : C7) bQ dQ (Xq θO aQ) (Yq θO bQ dQ) = 0 := by
    unfold hessDet Xq Yq
    have e : (θO : C7) * (θO : C7)⁻¹ = 1 := mul_inv_cancel₀ hθ0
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
  have Re1 : R2 (ψ2 u) (e1 (ratE E)) (ιC k1) := Rbi.congr_val (by rw [ve1, one_mul])
  have Re2 : R2 (ψ2 u) (e2 (ratE E)) (ιC k2) := (Ra.mul Rbi).neg.congr_val (by rw [ve2]; ring)
  have Re3 : R2 (ψ2 u) (e3 (ratE E)) (ιC k3) := (Rd.mul Rbi).congr_val (by rw [ve3])
  have Re4 : R2 (ψ2 u) (e4 (ratE E)) (ιC k4) :=
    (((Rb.mul Rb).sub (Ra.mul Rd)).mul Rbi).congr_val (by rw [ve4])
  have hcs : ∀ (c : ℤ_[7]) (j : T), R2 (ψ2 u) j (ιC c) →
      ∀ n < 6, πk 2 (ιZ (Ring.choose c n)) = ψ2Q E θO hθ u (cq E (chooseR invT j n)) := by
    intro c j hj n hn
    rw [ψ2Q_cq]
    exact πk_choose (ψ := ψ2 u) invT n (fun i hi => hinvT i (by omega)) c j hj.ιZ_of
  -- the constants C₁, C₂ (`Q = 48`)
  obtain ⟨η1O, hη1O⟩ : ∃ z : O7, (z : C7) = η1 :=
    ⟨⟨η1, mem_O7.mpr (hη1.trans (by norm_num))⟩, rfl⟩
  obtain ⟨η2O, hη2O⟩ : ∃ z : O7, (z : C7) = η2 :=
    ⟨⟨η2, mem_O7.mpr (hη2.trans (by norm_num))⟩, rfl⟩
  subst hη1O hη2O
  have h1 : ‖(η1O : C7)‖ < 1 := lt_of_le_of_lt hη1 (by norm_num)
  have h2 : ‖(η2O : C7)‖ < 1 := lt_of_le_of_lt hη2 (by norm_num)
  have hQ48 : Nat.Coprime 7 48 := by norm_num
  obtain ⟨d1x, rx⟩ := Const14.exists_quot (Const14.norm_Qb hQ48 hβ) (-α)
  obtain ⟨d1y, ry⟩ := Const14.exists_quot (Const14.norm_Qb hQ48 hβ) (-β)
  obtain ⟨d11x, r1x⟩ := Const14.exists_quot (Const14.norm_Qb hQ48 hβ) (m : ℤ)
  obtain ⟨d2x, sx⟩ := Const14.exists_quot (Const14.norm_Qbm hm hQ48 hβ) (β * β - α * δ)
  obtain ⟨d21y, s1y⟩ := Const14.exists_quot (Const14.norm_Qbm hm hQ48 hβ) (-(β * m))
  obtain ⟨d21x, s1x⟩ := Const14.exists_quot (Const14.norm_Qbm hm hQ48 hβ) (δ * m)
  have hC1 := Const14.C1_eq hQ48 hβ hx00 hy00 h1x00 h1 E10 r0 hx hy h1x ex ey e1x rx ry r1x
  have hC2 := Const14.C2_eq hm hQ48 hβ hx00 hy00 h1x00 h1y00 h1 h2 E10 E20 r0 r5 r6 hx h1x h1y
    ex e1x e1y sx s1y s1x
  have h48β : ((((48 : ℕ) : ℤ) * β : ℤ) : C7) = (48 * (bQ : C7)) * m := by
    push_cast
    rw [hβ']
    ring
  have h48βm : ((((48 : ℕ) : ℤ) * β * m : ℤ) : C7) = (48 * (bQ : C7)) * ((m : C7) * m) := by
    push_cast
    rw [hβ']
    ring
  have hβm0 : (β : C7) * m ≠ 0 := mul_ne_zero hβ0 hm0
  have vc1x : ιC d1x = -(aQ : C7) * (48 * (bQ : C7))⁻¹ :=
    val_quot rx hm0 h48β (by rw [Int.cast_neg, hα]; ring) h48b0
  have vc1y : ιC d1y = -1 * (48 : C7)⁻¹ :=
    val_quot ry hβ0 (by push_cast <;> ring) (by rw [Int.cast_neg]; ring) (by norm_num)
  have vc11x : ιC d11x = 1 * (48 * (bQ : C7))⁻¹ :=
    val_quot r1x hm0 h48β (by rw [Int.cast_natCast, one_mul]) h48b0
  have vc2x : ιC d2x = ((bQ : C7) * bQ - aQ * dQ) * (48 * (bQ : C7))⁻¹ :=
    val_quot sx hm20 h48βm (by push_cast; rw [hα, hβ', hδ]; ring) h48b0
  have vc21y : ιC d21y = -1 * (48 : C7)⁻¹ :=
    val_quot s1y hβm0 (by push_cast <;> ring) (by push_cast <;> ring) (by norm_num)
  have vc21x : ιC d21x = (dQ : C7) * (48 * (bQ : C7))⁻¹ :=
    val_quot s1x hm20 h48βm (by push_cast; rw [hδ]; ring) h48b0
  have Rc1x : R2 (ψ2 u) (c1xQ E) (ιC d1x) := (Ra.mul RQbi).neg.congr_val (by rw [vc1x]; ring)
  have Rc1y : R2 (ψ2 u) (-inv48) (ιC d1y) := Ri48.neg.congr_val (by rw [vc1y]; ring)
  have Rc11x : R2 (ψ2 u) (c11xQ E) (ιC d11x) := RQbi.congr_val (by rw [vc11x, one_mul])
  have Rc2x : R2 (ψ2 u) (c2xQ E) (ιC d2x) :=
    (((Rb.mul Rb).sub (Ra.mul Rd)).mul RQbi).congr_val (by rw [vc2x])
  have Rc21y : R2 (ψ2 u) (-inv48) (ιC d21y) := Ri48.neg.congr_val (by rw [vc21y]; ring)
  have Rc21x : R2 (ψ2 u) (c21xQ E) (ιC d21x) := (Rd.mul RQbi).congr_val (by rw [vc21x])
  have Rξx' : R2g (ψ2Q E θO hθ u) (ξxQ E) (ξxO : C7) := ⟨ξxO, rfl, πξx⟩
  have Rξy' : R2g (ψ2Q E θO hθ u) (ξyQ E) (ξyO : C7) := ⟨ξyO, rfl, πξy⟩
  have Rξ1x' : R2g (ψ2Q E θO hθ u) (ξ1xQ E) (ξ1xO : C7) := ⟨ξ1xO, rfl, πξ1x⟩
  have Rξ1y' : R2g (ψ2Q E θO hθ u) (ξ1yQ E) (ξ1yO : C7) := ⟨ξ1yO, rfl, πξ1y⟩
  have RC1' : R2g (ψ2Q E θO hθ u) (C1Q E) ((1 + ιC d1x * (ξxO : C7)) *
      ((1 + ιC d1y * (ξyO : C7)) * (1 + ιC d11x * (ξ1xO : C7)))) :=
    (R2g.one.add ((R2toG E θO hθ Rc1x).mul Rξx')).mul ((R2g.one.add
      ((R2toG E θO hθ Rc1y).mul Rξy')).mul (R2g.one.add ((R2toG E θO hθ Rc11x).mul Rξ1x')))
  have RC2' : R2g (ψ2Q E θO hθ u) (C2Q E) ((1 + ιC d2x * (ξxO : C7)) *
      ((1 + ιC d21y * (ξ1yO : C7)) * (1 + ιC d21x * (ξ1xO : C7)))) :=
    (R2g.one.add ((R2toG E θO hθ Rc2x).mul Rξx')).mul ((R2g.one.add
      ((R2toG E θO hθ Rc21y).mul Rξ1y')).mul (R2g.one.add ((R2toG E θO hθ Rc21x).mul Rξ1x')))
  have πC1 : πk 2 (br k0 h1) = ψ2Q E θO hθ u (C1Q E) := by
    rw [Const14.πk_prod3 hx hy h1x nξx nξy nξ1x (w := br k0 h1) hC1]
    exact RC1'.πk_of (by push_cast <;> rfl)
  have πC2 : πk 2 (br g0 h2 * br k5 h1) = ψ2Q E θO hθ u (C2Q E) := by
    rw [Const14.πk_prod3 hx h1y h1x nξx nξ1y nξ1x (w := br g0 h2 * br k5 h1)
      ((Const14.coe_br_mul g0 k5 h2 h1).trans hC2)]
    exact RC2'.πk_of (by push_cast <;> rfl)
  have RC1 : R2g (ψ2Q E θO hθ u) (C1Q E) (cbr k0 h1) := ⟨br k0 h1, rfl, πC1⟩
  -- the curve series
  have Rκ : R2g (ψ2Q E θO hθ u) (κQ E) (-Xq θO aQ) := RX.neg
  have hκ : ‖-Xq θO aQ‖ ≤ 1 := Rκ.norm_le
  obtain ⟨κO, hκO, πκ⟩ := Rκ
  obtain ⟨x0O, hx0O, πx0⟩ := Rx0
  obtain ⟨y0O, hy0O, πy0⟩ := Ry0
  obtain ⟨YO, hYO, πY⟩ := RY
  have hi1x := invOKQ_spec i1x
  have R1x0 : R2g (ψ2Q E θO hθ u) (1 - x0Q E) (1 - (x0O : C7)) := R2g.one.sub ⟨x0O, rfl, πx0⟩
  have nux : ‖((1 - x0O : O7) : C7)‖ = 1 := by
    rw [AddSubgroupClass.coe_sub, OneMemClass.coe_one]
    exact R1x0.norm_eq_one hi1x
  obtain ⟨ux, hux⟩ : ∃ v : O7ˣ, v = unitOfNorm (1 - x0O) nux := ⟨_, rfl⟩
  have huix : πk 2 (↑ux⁻¹ : O7) = ψ2Q E θO hθ u (qinv (1 - x0Q E)) := by
    refine (R1x0.inv hi1x).πk_of ?_
    rw [hux]
    show ((1 - x0O : O7) : C7)⁻¹ = _
    rw [AddSubgroupClass.coe_sub, OneMemClass.coe_one]
  have hXs : Rep 2 6 (ψ2Q E θO hθ u) (XsQ E) (frac (xs x0O) ux) :=
    Rep_frac (Rep_xs x0O πx0) ux (by rw [constantCoeff_xs, hux, coe_unitOfNorm]) huix
  have hcs1 := hcs k1 (e1 (ratE E)) Re1
  have hcs2 := hcs k2 (e2 (ratE E)) Re2
  have hcs3 := hcs k3 (e3 (ratE E)) Re3
  have hcs4 := hcs k4 (e4 (ratE E)) Re4
  have hys := Rep_ys k1 k2 hκ κO hκO y0O (br k0 h1) πy0 πC1 πκ hcs1 hcs2
  have hi1y := invOKQ_spec i1yC
  have R1yC : R2g (ψ2Q E θO hθ u) (1 - y0Q E * C1Q E) (1 - (y0O : C7) * cbr k0 h1) := by
    have hy0R : R2g (ψ2Q E θO hθ u) (y0Q E) (y0O : C7) := ⟨y0O, rfl, πy0⟩
    exact R2g.one.sub (hy0R.mul RC1)
  have nuy : ‖((1 - y0O * br k0 h1 : O7) : C7)‖ = 1 := by
    rw [AddSubgroupClass.coe_sub, OneMemClass.coe_one, MulMemClass.coe_mul]
    exact R1yC.norm_eq_one hi1y
  obtain ⟨uy, huy⟩ : ∃ v : O7ˣ, v = unitOfNorm (1 - y0O * br k0 h1) nuy := ⟨_, rfl⟩
  have huiy : πk 2 (↑uy⁻¹ : O7) = ψ2Q E θO hθ u (qinv (1 - y0Q E * C1Q E)) := by
    refine (R1yC.inv hi1y).πk_of ?_
    rw [huy]
    show ((1 - y0O * br k0 h1 : O7) : C7)⁻¹ = _
    rw [AddSubgroupClass.coe_sub, OneMemClass.coe_one, MulMemClass.coe_mul]
    rfl
  have hYs : Rep 2 6 (ψ2Q E θO hθ u) (YsQ E) (frac (ys k1 k2 hκ y0O (br k0 h1)) uy) :=
    Rep_frac hys uy (by rw [constantCoeff_ys, huy, coe_unitOfNorm]) huiy
  have hGs : Rep 2 6 (ψ2Q E θO hθ u) (GsQ E)
      (Gc k1 k2 k3 k4 hκ YO (br k0 h1) (br g0 h2 * br k5 h1)) :=
    Rep_Gc k1 k2 k3 k4 hκ κO hκO YO (br k0 h1) (br g0 h2 * br k5 h1) πY πC1 πC2 πκ hcs1 hcs2
      hcs3 hcs4
  -- the parameters as a valuation
  obtain ⟨wO, hwO⟩ : ∃ w : ℕ → O7, w = fun k => if k = 30 then qO aQ ia else if k = 31 then
      qO bQ ib else if k = 32 then qO dQ idd else if k = 33 then qO BQ iB else if k = 34 then
      qO CQ iC else 0 := ⟨_, rfl⟩
  have hvw : ∀ k, πk 2 (wO k) = ψ2 u (parV (ratE E) k) := by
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
  have hev : evE E = evalR (parV (ratE E)) := funext (evalP_eq (ratE E))
  -- the series of the blocks
  have hRs : Rep 2 6 (ψ2Q E θO hθ u) (RLQ E) (blockS R1p wO (frac (xs x0O) ux)
      (frac (ys k1 k2 hκ y0O (br k0 h1)) uy)) := by
    rw [RLQ, hev]
    exact Rep_blockQ E θO hθ u R1p (hpc _ int_R1) (parV (ratE E)) wO hvw hXs hYs
  have hAs : Rep 2 6 (ψ2Q E θO hθ u) (ALQ E) (blockS AGp wO (frac (xs x0O) ux)
      (frac (ys k1 k2 hκ y0O (br k0 h1)) uy)) := by
    rw [ALQ, hev]
    exact Rep_blockQ E θO hθ u AGp (hpc _ int_AG) (parV (ratE E)) wO hvw hXs hYs
  have hJs : Rep 2 6 (ψ2Q E θO hθ u) (JLQ E) (blockS J2p wO (frac (xs x0O) ux)
      (frac (ys k1 k2 hκ y0O (br k0 h1)) uy)) := by
    rw [JLQ, hev]
    exact Rep_blockQ E θO hθ u J2p (hpc _ int_J2) (parV (ratE E)) wO hvw hXs hYs
  have πaQ : πk 2 (qO aQ ia) = ψ2Q E θO hθ u (cq E (pa (ratE E))) := by rw [ψ2Q_cq]; exact πa
  have πdQ : πk 2 (qO dQ idd) = ψ2Q E θO hθ u (cq E (pd (ratE E))) := by rw [ψ2Q_cq]; exact πd
  have πbbQ : πk 2 (qO bQ ib * qO bQ ib) =
      ψ2Q E θO hθ u (cq E (pb (ratE E) * pb (ratE E))) := by
    rw [ψ2Q_cq, map_mul, map_mul, πb]
  have hDs : Rep 2 6 (ψ2Q E θO hθ u) (DLQ E) ((C (qO aQ ia) + frac (xs x0O) ux) *
      (C (qO dQ idd) + frac (ys k1 k2 hκ y0O (br k0 h1)) uy) - C (qO bQ ib * qO bQ ib)) :=
    Rep_sub (Rep_mul (Rep_add (Rep_C _ _ πaQ) hXs) (Rep_add (Rep_C _ _ πdQ) hYs))
      (Rep_C _ _ πbbQ)
  -- the hats
  have cl : ∀ {L : List (QE E)} {f : PowerSeries O7} {N : ℕ}, Rep 2 N (ψ2Q E θO hθ u) L f →
      ∀ n < N, ‖((coeff n f : O7) : C7) - ((coeff n (hatQ E θO u L N) : O7) : C7)‖ ≤
        7⁻¹ ^ 2 := by
    intro L f N hL n hn
    rw [← πk_eq, hL n hn, πk2_hatQ E θO hθ u L hn]
  have sm : ∀ {L : List (QE E)} {N n : ℕ}, n < N → jdvQ E 1 (lget L n) = true →
      ‖((coeff n (hatQ E θO u L N) : O7) : C7)‖ ≤ 7⁻¹ := by
    intro L N n hn hj
    have h := norm_ψ3Q E θO hθ (by norm_num : 1 ≤ 3) (πk3_hatQ E θO hθ u L hn) (jdvQ_M7 E hj u)
    rwa [pow_one] at h
  have wt : ∀ {L : List (QE E)} {f : PowerSeries O7}, Rep 3 9 (ψ3Q E θO hθ u) L f →
      wtOK E L = true → ∀ n < 9, ‖((coeff n f : O7) : C7)‖ ≤ 7⁻¹ ^ min 3 ((11 - n) / 3) := by
    intro L f hL hw n hn
    exact norm_ψ3Q E θO hθ (min_le_left _ _) (hL n hn)
      (jdvQ_M7 E (List.all_eq_true.mp hw n (List.mem_range.mpr hn)) u)
  have hzc : ∀ {L : List (QE E)}, ((List.range 6).all fun n => lget L (n + 3) == 0) = true →
      ∀ n < 6, lget L (n + 3) = 0 := fun hz n hn =>
    beq_iff_eq.mp (List.all_eq_true.mp hz n (List.mem_range.mpr hn))
  have hR := Rep_hatQ E θO hθ u (RLQ E) 6 (by norm_num)
  have hD := Rep_hatQ E θO hθ u (DLQ E) 5 (by norm_num)
  have hA := Rep_hatQ E θO hθ u (ALQ E) 4 (by norm_num)
  have hJ := Rep_hatQ E θO hθ u (JLQ E) 5 (by norm_num)
  have hG := Rep_hatQ E θO hθ u (GsQ E) 6 (by norm_num)
  -- the identity of the `Ψ₂`-division at level 343
  have i365 : Nat.Coprime 7 (36 / 5 : ℚ).den := by native_decide
  have π365 : πk 3 (qO (36 / 5) i365) = ψ3Q E θO hθ u (cq E (J5.const (qmod 3 (36 / 5)))) := by
    rw [ψ3Q_cq]
    exact ψ3_qmod u _ i365
  have hRep3 : Rep 3 9 (ψ3Q E θO hθ u) (E9Q E)
      (C (qO (36 / 5) i365) * (hatQ E θO u (RLQ E) 6 * hatQ E θO u (RLQ E) 6) +
      hatQ E θO u (DLQ E) 5 * hatQ E θO u (RLQ E) 6 * hatQ E θO u (ALQ E) 4 +
      hatQ E θO u (DLQ E) 5 * hatQ E θO u (DLQ E) 5 * hatQ E θO u (JLQ E) 5 -
      hatQ E θO u (QCQ E).1 9 * hatQ E θO u (GsQ E) 6 - hatQ E θO u (QCQ E).2 3) := by
    have hQ := Rep_hat9Q E θO hθ u (QCQ E).1
    have hc := Rep_hat3Q E θO hθ u (QCQ E).2 (hzc zc)
    exact Rep_sub (Rep_sub (Rep_add (Rep_add (Rep_scale _ π365 (Rep_mul hR hR))
      (Rep_mul (Rep_mul hD hR) hA)) (Rep_mul (Rep_mul hD hD) hJ)) (Rep_mul hQ hG)) hc
  -- the identities of the `7R`- and `D³`-divisions at level 343
  obtain ⟨c7, hc7⟩ : ∃ z : O7, z = ((7 : ℕ) : O7) := ⟨_, rfl⟩
  have h7c : (c7 : C7) = 7 := by rw [hc7, Subring.coe_natCast, Nat.cast_ofNat]
  have π7 : πk 3 c7 = ψ3Q E θO hθ u (cq E (J5.const 7)) := by
    rw [ψ3Q_cq, ψ3_const, hc7, show (7 : B3) = ((7 : ℕ) : B3) by norm_num, ιk_natCast]
  have hRepR : Rep 3 9 (ψ3Q E θO hθ u) (ERQ E) (C c7 * hatQ E θO u (RLQ E) 6 -
      hatQ E θO u (QRQ E).1 9 * hatQ E θO u (GsQ E) 6 - hatQ E θO u (QRQ E).2 3) := by
    have hQ := Rep_hat9Q E θO hθ u (QRQ E).1
    have hc := Rep_hat3Q E θO hθ u (QRQ E).2 (hzc zcR)
    exact Rep_sub (Rep_sub (Rep_scale _ π7 hR) (Rep_mul hQ hG)) hc
  have hRepD : Rep 3 9 (ψ3Q E θO hθ u) (EDQ E) (hatQ E θO u (DLQ E) 5 * hatQ E θO u (DLQ E) 5 *
      hatQ E θO u (DLQ E) 5 - hatQ E θO u (QDQ E).1 9 * hatQ E θO u (GsQ E) 6 -
      hatQ E θO u (QDQ E).2 3) := by
    have hQ := Rep_hat9Q E θO hθ u (QDQ E).1
    have hc := Rep_hat3Q E θO hθ u (QDQ E).2 (hzc zcD)
    exact Rep_sub (Rep_sub (Rep_mul (Rep_mul hD hD) hD) (Rep_mul hQ hG)) hc
  have sE := wt hRep3 jE
  have sER := wt hRepR jER
  have sED := wt hRepD jED
  -- the digits are digits
  have hu0 : u.u0.val < 7 := by rw [u0e, val_dig]; exact dig2_lt aQ
  have hu1 : u.u1.val < 7 := by rw [u1e, val_dig]; exact dig2_lt bQ
  have hu2 : u.u2.val < 7 := by rw [u2e, val_dig]; exact dig2_lt dQ
  have hu3 : u.u3.val < 7 := by rw [u3e, val_dig]; exact dig2_lt BQ
  have hu4 : u.u4.val < 7 := by rw [u4e, val_dig]; exact dig2_lt CQ
  -- at a solution
  intro p hp r hr1
  obtain ⟨Ep1, Ep2, cx, cy⟩ := hS p hp
  have hs3 := hs3all p hp
  have hlt : ‖(p.1 - xq θO aQ) / xq θO aQ‖ < 1 := by
    rw [norm_div, nx0, div_one]
    exact cx
  obtain ⟨sO, hsO⟩ : ∃ z : O7, (z : C7) = (p.1 - xq θO aQ) / xq θO aQ :=
    ⟨⟨_, mem_O7.mpr hlt.le⟩, rfl⟩
  have hs : ‖(sO : C7)‖ < 1 := by rw [hsO]; exact hlt
  have hs3' : ‖(sO : C7)‖ ^ 3 = 7⁻¹ := by rw [hsO]; exact hs3
  have hXle : ‖Xq θO aQ‖ ≤ 1 := by rw [← norm_neg]; exact hκ
  have hξlt : ‖-(Xq θO aQ * (sO : C7))‖ < 1 := by
    rw [norm_neg, norm_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg _) hXle) hs
  obtain ⟨ξO, hξO⟩ : ∃ z : O7, (z : C7) = -(Xq θO aQ * (sO : C7)) :=
    ⟨⟨_, mem_O7.mpr hξlt.le⟩, rfl⟩
  have hξ : ‖(ξO : C7)‖ < 1 := by rw [hξO]; exact hξlt
  have hYy' : (YO : C7) * (1 - yq θO bQ dQ) = yq θO bQ dQ := by rw [hYO]; exact hYy
  obtain ⟨kG, kY⟩ := Sem14.t2key hm hβ r0 r1 r2 r3 r4 r5 r6 hx00 hy00 h1x00 h1y00 ny0 hXx YO
    hYy' (mem_O7.mp YO.2) h1 h2 E10 E20 hκ (br k0 h1) (br g0 h2 * br k5 h1) rfl
    (Const14.coe_br_mul g0 k5 h2 h1) Ep1 Ep2 cy sO ξO hs hξ hξO hsO
  have hG0 : evO sO hs (Gc k1 k2 k3 k4 hκ YO (br k0 h1) (br g0 h2 * br k5 h1)) = 0 :=
    Subtype.ext kG
  -- the coordinates
  have vx : ((evO sO hs (xs x0O) : O7) : C7) = p.1 := by
    rw [eval_xs, hx0O, hsO]
    have e := div_mul_cancel₀ (p.1 - xq θO aQ) hx00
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
  have uD : ‖((coeff 2 (hatQ E θO u (DLQ E) 5) : O7) : C7)‖ = 1 := by
    rw [coeff_hatQ, if_pos (by norm_num : 2 < 5)]
    exact unitQ_spec E θO hθ uD2 u
  have hDP := Sem14.dP_ne_zero hs hs3' _ (hatQ E θO u (DLQ E) 5)
    (Sem14.close_ev hs hs3' _ _ (N := 5) (K := 5) le_rfl (by norm_num)
      (fun n hn => hatQ_zero E θO u (DLQ E) hn) (cl (Rep_mono hDs (by norm_num))))
    (sm (by norm_num) jD0) (sm (by norm_num) jD1) uD
  rw [vD] at hDP
  -- the verdict at the digit vector
  rcases killQ_spec E hkill u hu0 hu1 hu2 hu3 hu4 with hT2 | hTr
  · -- the `Ψ₂` test
    rw [Div14.psi2_div _ _ _ _ _ _ _ hDP, Div14.psi_one _ _ _ _ _ _ _ hDP]
    intro hΨ
    rw [← vR, ← vA, ← vJ, ← vD] at hΨ
    have h365 : ((qO (36 / 5) i365 : O7) : C7) = 36 / 5 := by
      rw [coe_qO]
      norm_num
    have hjc : ∀ n < 3, jdvQ E 2 (lget (QCQ E).2 n) = true := by
      intro n hn
      interval_cases n
      · exact jc0
      · exact jc1
      · exact jc2
    have hc : ∀ n < 3, coeff n (hatQ E θO u (QCQ E).2 3) = 0 ∨
        ‖((coeff n (hatQ E θO u (QCQ E).2 3) : O7) : C7)‖ = 7⁻¹ ^ 2 := by
      intro n hn
      rw [coeff_hatQ, if_pos hn]
      exact (hc_T2 E θO hθ cnf (hjc n hn) u).1
    have hc' : ∃ n < 3, coeff n (hatQ E θO u (QCQ E).2 3) ≠ 0 := by
      have nz : ∀ n < 3, evU E u (lget (QCQ E).2 n) ≠ (0, 0) →
          coeff n (hatQ E θO u (QCQ E).2 3) ≠ 0 := by
        intro n hn hne h0
        have h2 := (hc_T2 E θO hθ cnf (hjc n hn) u).2 hne
        rw [coeff_hatQ, if_pos hn] at h0
        rw [h0, ZeroMemClass.coe_zero, norm_zero] at h2
        norm_num at h2
      rcases hT2 with h | h | h
      · exact ⟨0, by norm_num, nz 0 (by norm_num) h⟩
      · exact ⟨1, by norm_num, nz 1 (by norm_num) h⟩
      · exact ⟨2, by norm_num, nz 2 (by norm_num) h⟩
    exact Sem14.t2_core hs hs3'
      (blockS R1p wO (frac (xs x0O) ux) (frac (ys k1 k2 hκ y0O (br k0 h1)) uy))
      ((C (qO aQ ia) + frac (xs x0O) ux) * (C (qO dQ idd) + frac (ys k1 k2 hκ y0O (br k0 h1)) uy) -
        C (qO bQ ib * qO bQ ib))
      (blockS AGp wO (frac (xs x0O) ux) (frac (ys k1 k2 hκ y0O (br k0 h1)) uy))
      (blockS J2p wO (frac (xs x0O) ux) (frac (ys k1 k2 hκ y0O (br k0 h1)) uy))
      (Gc k1 k2 k3 k4 hκ YO (br k0 h1) (br g0 h2 * br k5 h1))
      (hatQ E θO u (RLQ E) 6) (hatQ E θO u (DLQ E) 5) (hatQ E θO u (ALQ E) 4)
      (hatQ E θO u (JLQ E) 5) (hatQ E θO u (GsQ E) 6)
      (hatQ E θO u (QCQ E).1 9) (hatQ E θO u (QCQ E).2 3) (qO (36 / 5) i365) h365
      (fun n hn => hatQ_zero E θO u _ hn) (fun n hn => hatQ_zero E θO u _ hn)
      (fun n hn => hatQ_zero E θO u _ hn) (fun n hn => hatQ_zero E θO u _ hn)
      (fun n hn => hatQ_zero E θO u _ hn) (fun n hn => hatQ_zero E θO u _ hn)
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
  · -- the rationality test
    exfalso
    rw [Div14.psi_one _ _ _ _ _ _ _ hDP, ← vR, ← vD] at hr1
    have hjcR : ∀ n < 3, jdvQ E 2 (lget (QRQ E).2 n) = true := by
      intro n hn
      interval_cases n
      · exact jcR0
      · exact jcR1
      · exact jcR2
    have hjcD : ∀ n < 3, jdvQ E 2 (lget (QDQ E).2 n) = true := by
      intro n hn
      interval_cases n
      · exact jcD0
      · exact jcD1
      · exact jcD2
    have ecf : ∀ (ρ : ℕ) n, n < 3 →
        coeff n (hatQ E θO u (QRQ E).2 3 - C (ρ : O7) * hatQ E θO u (QDQ E).2 3) =
          liftQ θO (evU E u (lget (QRQ E).2 n)) - (ρ : O7) * liftQ θO (evU E u (lget (QDQ E).2 n)) := by
      intro ρ n hn
      rw [map_sub, coeff_C_mul, coeff_hatQ, coeff_hatQ, if_pos hn, if_pos hn]
    have hcTr : ∀ ρ : ℕ, ρ < 7 → ∀ n < 3,
        ‖((coeff n (hatQ E θO u (QRQ E).2 3 - C (ρ : O7) * hatQ E θO u (QDQ E).2 3) : O7) : C7)‖ ≤
          7⁻¹ ^ 3 ∨
        ‖((coeff n (hatQ E θO u (QRQ E).2 3 - C (ρ : O7) * hatQ E θO u (QDQ E).2 3) : O7) : C7)‖ =
          7⁻¹ ^ 2 := by
      intro ρ hρ n hn
      rw [ecf ρ n hn]
      exact (hc_Tr E θO hθ cnf (hjcR n hn) (hjcD n hn) u ρ).1
    have hcTr' : ∀ ρ : ℕ, ρ < 7 → ∃ n < 3,
        ‖((coeff n (hatQ E θO u (QRQ E).2 3 - C (ρ : O7) * hatQ E θO u (QDQ E).2 3) : O7) : C7)‖ =
          7⁻¹ ^ 2 := by
      intro ρ hρ
      rcases hTr ρ hρ with h | h | h
      · exact ⟨0, by norm_num, by
          rw [ecf ρ 0 (by norm_num)]
          exact (hc_Tr E θO hθ cnf (hjcR 0 (by norm_num)) (hjcD 0 (by norm_num)) u ρ).2 h⟩
      · exact ⟨1, by norm_num, by
          rw [ecf ρ 1 (by norm_num)]
          exact (hc_Tr E θO hθ cnf (hjcR 1 (by norm_num)) (hjcD 1 (by norm_num)) u ρ).2 h⟩
      · exact ⟨2, by norm_num, by
          rw [ecf ρ 2 (by norm_num)]
          exact (hc_Tr E θO hθ cnf (hjcR 2 (by norm_num)) (hjcD 2 (by norm_num)) u ρ).2 h⟩
    exact SemTr14.tr_core hs hs3'
      (blockS R1p wO (frac (xs x0O) ux) (frac (ys k1 k2 hκ y0O (br k0 h1)) uy))
      ((C (qO aQ ia) + frac (xs x0O) ux) * (C (qO dQ idd) + frac (ys k1 k2 hκ y0O (br k0 h1)) uy) -
        C (qO bQ ib * qO bQ ib))
      (Gc k1 k2 k3 k4 hκ YO (br k0 h1) (br g0 h2 * br k5 h1))
      (hatQ E θO u (RLQ E) 6) (hatQ E θO u (DLQ E) 5) (hatQ E θO u (GsQ E) 6)
      (hatQ E θO u (QRQ E).1 9) (hatQ E θO u (QRQ E).2 3)
      (hatQ E θO u (QDQ E).1 9) (hatQ E θO u (QDQ E).2 3) c7 h7c
      (fun n hn => hatQ_zero E θO u _ hn) (fun n hn => hatQ_zero E θO u _ hn)
      (fun n hn => hatQ_zero E θO u _ hn) (fun n hn => hatQ_zero E θO u _ hn)
      (fun n hn => hatQ_zero E θO u _ hn)
      (cl hRs) (cl (Rep_mono hDs (by norm_num))) (cl hGs)
      (by
        intro n hn
        interval_cases n
        · exact sm (by norm_num) jR0
        · exact sm (by norm_num) jR1
        · exact sm (by norm_num) jR2)
      (sm (by norm_num) jD0) (sm (by norm_num) jD1) uD
      (by
        intro n hn
        interval_cases n
        · exact sm (by norm_num) jQR0
        · exact sm (by norm_num) jQR1
        · exact sm (by norm_num) jQR2)
      (by
        intro n hn
        interval_cases n
        · exact sm (by norm_num) jQD0
        · exact sm (by norm_num) jQD1
        · exact sm (by norm_num) jQD2)
      sER sED hcTr hcTr' hG0 hr1

end NahmDR.Brg14Q
