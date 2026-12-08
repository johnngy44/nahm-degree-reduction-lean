import NahmDR.Brg14b
import NahmDR.Brg14Qb
import NahmDR.Cen14E
import NahmDR.Cen14C

/-!
# Eisenstein and centre data at the census entries (Section 14)

"A complete classification of modular Nahm sums of rank two" (arXiv:2611.12868), Section 14.
`Brg14.t2_ent` and `Brg14Q.tq_ent` take as hypotheses the defects `η₁, η₂` of the Nahm equations at
the centre, their smallness, the Eisenstein condition `‖bη₁ - Hη₂‖ = 1/7` (`H = a + X₀`) and the
centre conditions `‖q(H)‖ ≤ 1/7`, `‖q'(H)‖ = 1`. This file derives them from the census
(`Cen14E`, `Cen14C`) and one solution in the residue disc of the centre.

* `eta_lin`: if `A^p B^q = (1 + η) Z^m` with `‖η‖ < 1`, and `A^Q, B^Q, Z^Q` are principal units
  `1 + ξ` with `‖ξ‖ ≤ 1/7` (`Q` prime to `7`), then `1 + η` is the principal `Q`-th root of
  `(1 + ξ_A)^p (1 + ξ_B)^q (1 + ξ_Z)^{-m}` (`Soft22.zroot_unique`), so `‖η‖ ≤ 1/7` and
  `Qη ≡ pξ_A + qξ_B - mξ_Z` modulo `49`.
* `eta_lt_one`: a solution `(p₁, p₂)` in the residue disc gives `‖η‖ < 1`.
* `val1_spec`, `val1Q_spec`: the census check `val1` gives a value of norm exactly `1/7`
  (quadratic: the norm form, `Brg14Q.norm_one_of_nf`).
* `eis_ent`, `eis_ent_q`: the defects, their bounds and the Eisenstein condition;
  `centre_ent`, `centre_ent_q`: the centre conditions; `t2_full`, `tq_full`: the single-point
  tests at an entry from the census alone.
-/

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 1600000

open PowerSeries NahmDR.Strassmann NahmDR.Branch7 NahmDR.Gauss7 NahmDR.FlatExtra NahmDR.Mod14
  NahmDR.Img14 NahmDR.Curve14 NahmDR.Jet14 NahmDR.Cen14 NahmDR.Cen14Q NahmDR.Cen14E
  NahmDR.Cen14C NahmDR.Cubic22 NahmDR.Soft22 NahmDR.Disc14 NahmDR.Brg14 NahmDR.Brg14Q

namespace NahmDR.Eis14

/-! ## Principal roots of the defects -/

theorem nle_sub' {x y : C7} {r : ℝ} (hx : ‖x‖ ≤ r) (hy : ‖y‖ ≤ r) : ‖x - y‖ ≤ r := by
  rw [sub_eq_add_neg]
  exact nle_add hx (by rwa [norm_neg])

/-- `A^p B^q = K Z^m` gives `K^{-Q} = (A^Q)^{-p} (B^Q)^{-q} (Z^Q)^m` (`Const14.key1`). -/
theorem keyG {m Q : ℕ} {p q : ℤ} {A B Z K : C7} (hZ : Z ≠ 0) (E : A ^ p * B ^ q = K * Z ^ m) :
    K ^ (-(Q : ℤ)) = (A ^ Q) ^ (-p) * ((B ^ Q) ^ (-q) * (Z ^ Q) ^ (m : ℤ)) := by
  have eK : K = Const14.m4 A B Z 1 p q (-(m : ℤ)) 0 := by
    unfold Const14.m4
    rw [zpow_neg, zpow_natCast, zpow_zero, mul_one, E, mul_inv_cancel_right₀ (pow_ne_zero m hZ)]
  rw [eK, Const14.m4_zpow, Const14.natpow_zpow, Const14.natpow_zpow, Const14.natpow_zpow,
    Const14.m4_three A B Z 1]
  apply Const14.m4_congr <;> ring

/-- **The defect is the principal root**, modulo `49` linear in the principal units. -/
theorem eta_lin {m Q : ℕ} {p q : ℤ} (hQ : Nat.Coprime 7 Q) {A B Z : C7} (hZ : Z ≠ 0)
    {η : C7} (hη : ‖η‖ < 1) (E : A ^ p * B ^ q = (1 + η) * Z ^ m)
    {ξA ξB ξZ : O7} (nA : ‖(ξA : C7)‖ ≤ 7⁻¹) (nB : ‖(ξB : C7)‖ ≤ 7⁻¹) (nZ : ‖(ξZ : C7)‖ ≤ 7⁻¹)
    (eA : 1 + (ξA : C7) = A ^ Q) (eB : 1 + (ξB : C7) = B ^ Q) (eZ : 1 + (ξZ : C7) = Z ^ Q) :
    ‖η‖ ≤ 7⁻¹ ∧
      ‖(Q : C7) * η - ((p : C7) * (ξA : C7) + (q : C7) * (ξB : C7) - (m : C7) * (ξZ : C7))‖ ≤
        7⁻¹ ^ 2 := by
  have hA1 : ‖(ξA : C7)‖ < 1 := lt_of_le_of_lt nA (by norm_num)
  have hB1 : ‖(ξB : C7)‖ < 1 := lt_of_le_of_lt nB (by norm_num)
  have hZ1 : ‖(ξZ : C7)‖ < 1 := lt_of_le_of_lt nZ (by norm_num)
  have hQn : ‖((Q : ℤ) : C7)‖ = 1 := by
    rw [Int.cast_natCast]
    exact C7.norm_natCast_eq_one hQ
  obtain ⟨cA, rA⟩ := Const14.exists_quot hQn p
  obtain ⟨cB, rB⟩ := Const14.exists_quot hQn q
  obtain ⟨cZ, rZ⟩ := Const14.exists_quot hQn (-(m : ℤ))
  -- `1 + η` is the principal branch
  have hw : 1 + η = cbr cA hA1 * (cbr cB hB1 * cbr cZ hZ1) := by
    have hQn' : ‖((-(Q : ℤ) : ℤ) : C7)‖ = 1 := by
      rw [Int.cast_neg, norm_neg]
      exact hQn
    refine zroot_unique hQn' (by rw [add_sub_cancel_left]; exact hη)
      (pu_mul (cbr_pu cA hA1) (pu_mul (cbr_pu cB hB1) (cbr_pu cZ hZ1))) ?_
    have kA : ((-(Q : ℤ) : ℤ) : ℤ_[7]) * cA = ((-p : ℤ) : ℤ_[7]) := by
      push_cast at rA ⊢
      linear_combination (-1 : ℤ_[7]) * rA
    have kB : ((-(Q : ℤ) : ℤ) : ℤ_[7]) * cB = ((-q : ℤ) : ℤ_[7]) := by
      push_cast at rB ⊢
      linear_combination (-1 : ℤ_[7]) * rB
    have kZ : ((-(Q : ℤ) : ℤ) : ℤ_[7]) * cZ = ((m : ℤ) : ℤ_[7]) := by
      push_cast at rZ ⊢
      linear_combination (-1 : ℤ_[7]) * rZ
    rw [mul_zpow, mul_zpow, cbr_zpow, cbr_zpow, cbr_zpow, kA, kB, kZ, cbr_int, cbr_int, cbr_int,
      eA, eB, eZ]
    exact keyG hZ E
  -- the linear parts
  have hιA : ‖ιC cA‖ ≤ 1 := by rw [norm_ιC]; exact PadicInt.norm_le_one cA
  have hιB : ‖ιC cB‖ ≤ 1 := by rw [norm_ιC]; exact PadicInt.norm_le_one cB
  have hιZ : ‖ιC cZ‖ ≤ 1 := by rw [norm_ιC]; exact PadicInt.norm_le_one cZ
  have mA : ‖ιC cA * (ξA : C7)‖ ≤ 7⁻¹ := by
    rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) hιA).trans nA
  have mB : ‖ιC cB * (ξB : C7)‖ ≤ 7⁻¹ := by
    rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) hιB).trans nB
  have mZ : ‖ιC cZ * (ξZ : C7)‖ ≤ 7⁻¹ := by
    rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) hιZ).trans nZ
  obtain ⟨dA, hdA⟩ : ∃ d : C7, d = cbr cA hA1 - 1 := ⟨_, rfl⟩
  obtain ⟨dB, hdB⟩ : ∃ d : C7, d = cbr cB hB1 - 1 := ⟨_, rfl⟩
  obtain ⟨dZ, hdZ⟩ : ∃ d : C7, d = cbr cZ hZ1 - 1 := ⟨_, rfl⟩
  have lA : ‖dA - ιC cA * (ξA : C7)‖ ≤ 7⁻¹ ^ 2 := by
    rw [hdA]
    exact (Disc14.cbr_sub_lin_le cA hA1).trans (pow_le_pow_left₀ (norm_nonneg _) nA 2)
  have lB : ‖dB - ιC cB * (ξB : C7)‖ ≤ 7⁻¹ ^ 2 := by
    rw [hdB]
    exact (Disc14.cbr_sub_lin_le cB hB1).trans (pow_le_pow_left₀ (norm_nonneg _) nB 2)
  have lZ : ‖dZ - ιC cZ * (ξZ : C7)‖ ≤ 7⁻¹ ^ 2 := by
    rw [hdZ]
    exact (Disc14.cbr_sub_lin_le cZ hZ1).trans (pow_le_pow_left₀ (norm_nonneg _) nZ 2)
  have nd : ∀ {d L : C7}, ‖d - L‖ ≤ 7⁻¹ ^ 2 → ‖L‖ ≤ 7⁻¹ → ‖d‖ ≤ 7⁻¹ := by
    intro d L h1 h2
    have e : d = L + (d - L) := by ring
    rw [e]
    exact nle_add h2 (h1.trans (by norm_num))
  have ndA := nd lA mA
  have ndB := nd lB mB
  have ndZ := nd lZ mZ
  have hw' : 1 + η = (1 + dA) * ((1 + dB) * (1 + dZ)) := by
    rw [hw, hdA, hdB, hdZ]
    ring
  -- `η` modulo `49`
  have p2 : ∀ {u v : C7}, ‖u‖ ≤ 7⁻¹ → ‖v‖ ≤ 7⁻¹ → ‖u * v‖ ≤ 7⁻¹ ^ 2 := by
    intro u v hu hv
    rw [norm_mul, pow_two]
    exact mul_le_mul hu hv (norm_nonneg _) (by norm_num)
  have p3 : ‖dA * dB * dZ‖ ≤ 7⁻¹ ^ 2 := by
    rw [norm_mul]
    calc ‖dA * dB‖ * ‖dZ‖ ≤ 7⁻¹ ^ 2 * 1 :=
          mul_le_mul (p2 ndA ndB) (ndZ.trans (by norm_num)) (norm_nonneg _) (by positivity)
      _ = 7⁻¹ ^ 2 := mul_one _
  have key : ‖η - (ιC cA * (ξA : C7) + ιC cB * (ξB : C7) + ιC cZ * (ξZ : C7))‖ ≤ 7⁻¹ ^ 2 := by
    have e : η - (ιC cA * (ξA : C7) + ιC cB * (ξB : C7) + ιC cZ * (ξZ : C7)) =
        (dA - ιC cA * (ξA : C7)) + (dB - ιC cB * (ξB : C7)) + (dZ - ιC cZ * (ξZ : C7)) +
          (dA * dB + dA * dZ + dB * dZ + dA * dB * dZ) := by
      linear_combination hw'
    rw [e]
    exact nle_add (nle_add (nle_add lA lB) lZ)
      (nle_add (nle_add (nle_add (p2 ndA ndB) (p2 ndA ndZ)) (p2 ndB ndZ)) p3)
  have nL : ‖ιC cA * (ξA : C7) + ιC cB * (ξB : C7) + ιC cZ * (ξZ : C7)‖ ≤ 7⁻¹ :=
    nle_add (nle_add mA mB) mZ
  refine ⟨nd key nL, ?_⟩
  -- multiply by `Q`
  have vA : (Q : C7) * ιC cA = (p : C7) := by
    have k := val_of_rel rA
    rwa [Int.cast_natCast] at k
  have vB : (Q : C7) * ιC cB = (q : C7) := by
    have k := val_of_rel rB
    rwa [Int.cast_natCast] at k
  have vZ : (m : C7) = -((Q : C7) * ιC cZ) := by
    have k := val_of_rel rZ
    rw [Int.cast_natCast] at k
    rw [k, Int.cast_neg, Int.cast_natCast, neg_neg]
  have e : (Q : C7) * η - ((p : C7) * (ξA : C7) + (q : C7) * (ξB : C7) - (m : C7) * (ξZ : C7)) =
      (Q : C7) * (η - (ιC cA * (ξA : C7) + ιC cB * (ξB : C7) + ιC cZ * (ξZ : C7))) := by
    rw [← vA, ← vB, vZ]
    ring
  rw [e, norm_mul, C7.norm_natCast_eq_one hQ, one_mul]
  exact key

/-! ## Small defects from a solution -/

theorem pu_zpow {u : C7} (hu : ‖u - 1‖ < 1) (k : ℤ) : ‖u ^ k - 1‖ < 1 := by
  have nu : ‖u‖ = 1 := norm_eq_one_of_norm_sub_one_lt hu
  obtain ⟨n, rfl | rfl⟩ := Int.eq_nat_or_neg k
  · rw [zpow_natCast]
    exact (norm_pow_sub_one_le hu n).trans_lt hu
  · rw [zpow_neg, zpow_natCast, norm_inv_sub_one (by rw [norm_pow, nu, one_pow])]
    exact (norm_pow_sub_one_le hu n).trans_lt hu

/-- **A solution in the residue disc makes the defect a principal unit.** -/
theorem eta_lt_one {A B Z : C7} (nA : ‖A‖ = 1) (nB : ‖B‖ = 1) (nZ : ‖Z‖ = 1) {p q : ℤ} {m : ℕ}
    {η : C7} (E : A ^ p * B ^ q = (1 + η) * Z ^ m) {A' B' Z' : C7}
    (hp : Z' ^ m = A' ^ p * B' ^ q) (cA : ‖A' - A‖ < 1) (cB : ‖B' - B‖ < 1)
    (cZ : ‖Z' - Z‖ < 1) : ‖η‖ < 1 := by
  have hA0 : A ≠ 0 := ne_zero_of_norm_one nA
  have hB0 : B ≠ 0 := ne_zero_of_norm_one nB
  have hZ0 : Z ≠ 0 := ne_zero_of_norm_one nZ
  have ua : ‖A' / A - 1‖ < 1 := by
    rw [div_sub_one hA0, norm_div, nA, div_one]
    exact cA
  have ub : ‖B' / B - 1‖ < 1 := by
    rw [div_sub_one hB0, norm_div, nB, div_one]
    exact cB
  have uc : ‖Z' / Z - 1‖ < 1 := by
    rw [div_sub_one hZ0, norm_div, nZ, div_one]
    exact cZ
  have ha0 : A' / A ≠ 0 := ne_zero_of_norm_one (norm_eq_one_of_norm_sub_one_lt ua)
  have hb0 : B' / B ≠ 0 := ne_zero_of_norm_one (norm_eq_one_of_norm_sub_one_lt ub)
  have eA : A' = A' / A * A := (div_mul_cancel₀ A' hA0).symm
  have eB : B' = B' / B * B := (div_mul_cancel₀ B' hB0).symm
  have eZ : Z' = Z' / Z * Z := (div_mul_cancel₀ Z' hZ0).symm
  rw [eA, eB, eZ, mul_pow, mul_zpow, mul_zpow] at hp
  have h3 : (Z' / Z) ^ m * Z ^ m = (A' / A) ^ p * (B' / B) ^ q * (1 + η) * Z ^ m := by
    rw [hp, mul_assoc ((A' / A) ^ p * (B' / B) ^ q) (1 + η), ← E]
    ring
  have h4 : (Z' / Z) ^ m = (A' / A) ^ p * (B' / B) ^ q * (1 + η) :=
    mul_right_cancel₀ (pow_ne_zero m hZ0) h3
  have hab : (A' / A) ^ p * (B' / B) ^ q ≠ 0 := mul_ne_zero (zpow_ne_zero p ha0) (zpow_ne_zero q hb0)
  have key : 1 + η = (Z' / Z) ^ m * ((A' / A) ^ p * (B' / B) ^ q)⁻¹ := by
    rw [h4, mul_comm ((A' / A) ^ p * (B' / B) ^ q) (1 + η), mul_inv_cancel_right₀ hab]
  have hm' : ‖(A' / A) ^ p * (B' / B) ^ q - 1‖ < 1 := pu_mul (pu_zpow ua p) (pu_zpow ub q)
  have hpu : ‖(Z' / Z) ^ m * ((A' / A) ^ p * (B' / B) ^ q)⁻¹ - 1‖ < 1 := by
    refine pu_mul ((norm_pow_sub_one_le uc m).trans_lt uc) ?_
    rw [norm_inv_sub_one (norm_eq_one_of_norm_sub_one_lt hm')]
    exact hm'
  rw [← key, add_sub_cancel_left] at hpu
  exact hpu

/-! ## Valuation exactly one -/

/-- `7k` with `7 ∤ k` has norm `7⁻¹`. -/
theorem norm_seven_mul {N : ℕ} (h0 : 7 ∣ N) (h1 : ¬ N / 7 % 7 = 0) : ‖((N : ℕ) : C7)‖ = 7⁻¹ := by
  obtain ⟨k, rfl⟩ := h0
  have hk : 7 * k / 7 = k := by omega
  rw [hk] at h1
  rw [Nat.cast_mul, norm_mul, Nat.cast_ofNat, C7.norm_seven,
    C7.norm_natCast_eq_one ((Nat.Prime.coprime_iff_not_dvd (by norm_num)).mpr (by omega)),
    mul_one]

/-- Linear terms divisible by `7` drop out modulo `49`. -/
theorem ψ2_of_lin {x : T} (h0 : dv 1 x.l0 = true) (h1 : dv 1 x.l1 = true) (h2 : dv 1 x.l2 = true)
    (h3 : dv 1 x.l3 = true) (h4 : dv 1 x.l4 = true) (u : U5) :
    ψ2 u x = πk 2 ((x.c.val : ℕ) : O7) := by
  obtain ⟨w0, hw0⟩ := dv_M7 h0
  obtain ⟨w1, hw1⟩ := dv_M7 h1
  obtain ⟨w2, hw2⟩ := dv_M7 h2
  obtain ⟨w3, hw3⟩ := dv_M7 h3
  obtain ⟨w4, hw4⟩ := dv_M7 h4
  obtain ⟨W, hW⟩ : ∃ W : B3, u.ev x = x.c + 49 * W :=
    ⟨w0 * u.u0 + w1 * u.u1 + w2 * u.u2 + w3 * u.u3 + w4 * u.u4 +
      (x.q00 * u.u0 * u.u0 + x.q01 * u.u0 * u.u1 + x.q02 * u.u0 * u.u2 +
      x.q03 * u.u0 * u.u3 + x.q04 * u.u0 * u.u4 + x.q11 * u.u1 * u.u1 + x.q12 * u.u1 * u.u2 +
      x.q13 * u.u1 * u.u3 + x.q14 * u.u1 * u.u4 + x.q22 * u.u2 * u.u2 + x.q23 * u.u2 * u.u3 +
      x.q24 * u.u2 * u.u4 + x.q33 * u.u3 * u.u3 + x.q34 * u.u3 * u.u4 + x.q44 * u.u4 * u.u4),
      by unfold U5.ev J5.evF; rw [hw0, hw1, hw2, hw3, hw4]; ring⟩
  have h49 : (49 : ZMod (7 ^ 2)) = 0 := by
    rw [show (49 : ZMod (7 ^ 2)) = ((7 ^ 2 : ℕ) : ZMod (7 ^ 2)) by norm_num]
    exact ZMod.natCast_self (7 ^ 2)
  have h490 : c49 (49 : B3) = 0 := by rw [map_ofNat, h49]
  rw [ψ2_apply, hW, map_add, map_mul, h490, zero_mul, add_zero, c49_val, ιk_natCast]

/-- **Valuation exactly one** (`Cen14E.val1`) at every digit vector. -/
theorem val1_spec {x : T} (h : val1 x = true) (u : U5) {z : O7} (hz : πk 2 z = ψ2 u x) :
    ‖(z : C7)‖ = 7⁻¹ := by
  unfold val1 at h
  simp only [Bool.and_eq_true, List.all_cons, List.all_nil, Bool.and_true, bne_iff_ne,
    ne_eq] at h
  obtain ⟨⟨hc, hc2⟩, h0, h1, h2, h3, h4⟩ := h
  have hd7 : 7 ∣ x.c.val := by
    have k : x.c.val % 7 ^ 1 = 0 := beq_iff_eq.mp hc
    simpa using Nat.dvd_of_mod_eq_zero k
  rw [ψ2_of_lin h0 h1 h2 h3 h4 u, πk_eq, Subring.coe_natCast] at hz
  have nc : ‖((x.c.val : ℕ) : C7)‖ = 7⁻¹ := norm_seven_mul hd7 hc2
  have hlt : ‖(z : C7) - ((x.c.val : ℕ) : C7)‖ < ‖((x.c.val : ℕ) : C7)‖ := by
    rw [nc]
    exact lt_of_le_of_lt hz (by norm_num)
  have e : (z : C7) = ((x.c.val : ℕ) : C7) + ((z : C7) - ((x.c.val : ℕ) : C7)) := by ring
  rw [e, nadd_of_lt hlt, nc]

section Root

variable (E : EntQ) (θO : O7) (hθ : θO * θO = -(E.h0 : O7) - (E.h1 : O7) * θO)

/-- **Valuation exactly one** (`Cen14E.val1Q`) at every digit vector: the lift is `7(x + yθO)`
with `(x, y) ≢ (0, 0)` modulo `7`. -/
theorem val1Q_spec (hnf : nfOK E = true) {z : QE E} (h : val1Q E z = true) (u : U5) {x : O7}
    (hx : πk 2 x = ψ2Q E θO hθ u z) : ‖(x : C7)‖ = 7⁻¹ := by
  unfold val1Q at h
  simp only [Bool.and_eq_true, List.all_cons, List.all_nil, Bool.and_true, Bool.or_eq_true,
    bne_iff_ne, ne_eq] at h
  obtain ⟨⟨⟨hc1, hc2⟩, hc3⟩, r0, r1, r2, r3, r4, i0, i1, i2, i3, i4⟩ := h
  have d1 : 7 ∣ z.re.c.val := by
    have k : z.re.c.val % 7 ^ 1 = 0 := beq_iff_eq.mp hc1
    simpa using Nat.dvd_of_mod_eq_zero k
  have d2 : 7 ∣ z.im.c.val := by
    have k : z.im.c.val % 7 ^ 1 = 0 := beq_iff_eq.mp hc2
    simpa using Nat.dvd_of_mod_eq_zero k
  rw [ψ2Q_apply, ψ2_of_lin r0 r1 r2 r3 r4 u, ψ2_of_lin i0 i1 i2 i3 i4 u, ← map_mul, ← map_add,
    πk_eq, AddMemClass.coe_add, MulMemClass.coe_mul, Subring.coe_natCast,
    Subring.coe_natCast] at hx
  obtain ⟨X', hX'⟩ := d1
  obtain ⟨Y', hY'⟩ := d2
  have hnd : ¬ ((7 : ℤ) ∣ (X' : ℤ) ∧ (7 : ℤ) ∣ (Y' : ℤ)) := by
    rintro ⟨e1, e2⟩
    rw [hX', hY'] at hc3
    rcases hc3 with h | h
    · exact h (by omega)
    · exact h (by omega)
  have hN := norm_one_of_nf E θO hθ (nf_of_nfOK E hnf hnd)
  rw [Int.cast_natCast, Int.cast_natCast] at hN
  have nL : ‖((z.re.c.val : ℕ) : C7) + ((z.im.c.val : ℕ) : C7) * (θO : C7)‖ = 7⁻¹ := by
    have e : ((z.re.c.val : ℕ) : C7) + ((z.im.c.val : ℕ) : C7) * (θO : C7) =
        7 * ((X' : C7) + (Y' : C7) * (θO : C7)) := by
      rw [hX', hY', Nat.cast_mul, Nat.cast_mul, Nat.cast_ofNat]
      ring
    rw [e, norm_mul, C7.norm_seven, hN, mul_one]
  have hlt : ‖(x : C7) - (((z.re.c.val : ℕ) : C7) + ((z.im.c.val : ℕ) : C7) * (θO : C7))‖ <
      ‖((z.re.c.val : ℕ) : C7) + ((z.im.c.val : ℕ) : C7) * (θO : C7)‖ := by
    rw [nL]
    exact lt_of_le_of_lt hx (by norm_num)
  have e : (x : C7) = (((z.re.c.val : ℕ) : C7) + ((z.im.c.val : ℕ) : C7) * (θO : C7)) +
      ((x : C7) - (((z.re.c.val : ℕ) : C7) + ((z.im.c.val : ℕ) : C7) * (θO : C7))) := by ring
  rw [e, nadd_of_lt hlt, nL]

end Root

/-! ## The cubic modulo `49` -/

theorem R2_qcub {u : U5} {a b d h : T} {a' b' d' h' : C7} (ha : R2 (ψ2 u) a a')
    (hb : R2 (ψ2 u) b b') (hd : R2 (ψ2 u) d d') (hh : R2 (ψ2 u) h h') :
    R2 (ψ2 u) (qcub a b d h) (qcub a' b' d' h') := by
  obtain ⟨za, rfl, πa⟩ := ha
  obtain ⟨zb, rfl, πb⟩ := hb
  obtain ⟨zd, rfl, πd⟩ := hd
  obtain ⟨zh, rfl, πh⟩ := hh
  exact ⟨qcub za zb zd zh, Cubic22.map_qcub O7.subtype za zb zd zh,
    by rw [Cubic22.map_qcub, Cubic22.map_qcub, πa, πb, πd, πh]⟩

theorem R2_dqcub {u : U5} {a b d h : T} {a' b' d' h' : C7} (ha : R2 (ψ2 u) a a')
    (hb : R2 (ψ2 u) b b') (hd : R2 (ψ2 u) d d') (hh : R2 (ψ2 u) h h') :
    R2 (ψ2 u) (dqcub a b d h) (dqcub a' b' d' h') := by
  obtain ⟨za, rfl, πa⟩ := ha
  obtain ⟨zb, rfl, πb⟩ := hb
  obtain ⟨zd, rfl, πd⟩ := hd
  obtain ⟨zh, rfl, πh⟩ := hh
  exact ⟨dqcub za zb zd zh, Cubic22.map_dqcub O7.subtype za zb zd zh,
    by rw [Cubic22.map_dqcub, Cubic22.map_dqcub, πa, πb, πd, πh]⟩

theorem R2g_qcub {A : Type*} [CommRing A] {ψ : A →+* Rk 2} {a b d h : A} {a' b' d' h' : C7}
    (ha : R2g ψ a a') (hb : R2g ψ b b') (hd : R2g ψ d d') (hh : R2g ψ h h') :
    R2g ψ (qcub a b d h) (qcub a' b' d' h') := by
  obtain ⟨za, rfl, πa⟩ := ha
  obtain ⟨zb, rfl, πb⟩ := hb
  obtain ⟨zd, rfl, πd⟩ := hd
  obtain ⟨zh, rfl, πh⟩ := hh
  exact ⟨qcub za zb zd zh, Cubic22.map_qcub O7.subtype za zb zd zh,
    by rw [Cubic22.map_qcub, Cubic22.map_qcub, πa, πb, πd, πh]⟩

theorem R2g_dqcub {A : Type*} [CommRing A] {ψ : A →+* Rk 2} {a b d h : A} {a' b' d' h' : C7}
    (ha : R2g ψ a a') (hb : R2g ψ b b') (hd : R2g ψ d d') (hh : R2g ψ h h') :
    R2g ψ (dqcub a b d h) (dqcub a' b' d' h') := by
  obtain ⟨za, rfl, πa⟩ := ha
  obtain ⟨zb, rfl, πb⟩ := hb
  obtain ⟨zd, rfl, πd⟩ := hd
  obtain ⟨zh, rfl, πh⟩ := hh
  exact ⟨dqcub za zb zd zh, Cubic22.map_dqcub O7.subtype za zb zd zh,
    by rw [Cubic22.map_dqcub, Cubic22.map_dqcub, πa, πb, πd, πh]⟩

/-! ## Rational entries -/

/-- **The centre conditions at a rational entry.** -/
theorem centre_ent (E : Ent) (hC : cChk E = true)
    {aQ bQ dQ : ℚ} (ia : Nat.Coprime 7 aQ.den) (ib : Nat.Coprime 7 bQ.den)
    (idd : Nat.Coprime 7 dQ.den)
    (da : (qmod 2 aQ).val % 7 = E.a) (db : (qmod 2 bQ).val % 7 = E.b)
    (dd : (qmod 2 dQ).val % 7 = E.d) :
    ‖qcub (aQ : C7) bQ dQ ((aQ : C7) + Xc E.H aQ)‖ ≤ 7⁻¹ ∧
      ‖dqcub (aQ : C7) bQ dQ ((aQ : C7) + Xc E.H aQ)‖ = 1 := by
  unfold cChk at hC
  rw [Bool.and_eq_true] at hC
  obtain ⟨hq1, hdq1⟩ := hC
  obtain ⟨u, hu⟩ : ∃ u : U5, u = digs aQ bQ dQ 0 0 := ⟨_, rfl⟩
  have u0e : u.u0 = ((dig2 aQ : ℕ) : B3) := by rw [hu]; rfl
  have u1e : u.u1 = ((dig2 bQ : ℕ) : B3) := by rw [hu]; rfl
  have u2e : u.u2 = ((dig2 dQ : ℕ) : B3) := by rw [hu]; rfl
  have Ra : R2 (ψ2 u) (pa E) (aQ : C7) := R2_par ia da u (by rw [ev_pa, u0e])
  have Rb : R2 (ψ2 u) (pb E) (bQ : C7) := R2_par ib db u (by rw [ev_pb, u1e])
  have Rd : R2 (ψ2 u) (pd E) (dQ : C7) := R2_par idd dd u (by rw [ev_pd, u2e])
  have RH : R2 (ψ2 u) (J5.const (E.H : B3)) (E.H : C7) := R2_constNat u E.H
  have hXc : (aQ : C7) + Xc E.H aQ = (E.H : C7) := by
    unfold Xc
    ring
  rw [hXc]
  have RQ : R2 (ψ2 u) (qC E) (qcub (aQ : C7) bQ dQ (E.H : C7)) := R2_qcub Ra Rb Rd RH
  have RdQ : R2 (ψ2 u) (dqC E) (dqcub (aQ : C7) bQ dQ (E.H : C7)) := R2_dqcub Ra Rb Rd RH
  refine ⟨?_, RdQ.norm_eq_one (invOK_spec hdq1)⟩
  obtain ⟨z, hz, πz⟩ := RQ
  have h := norm_ψ2 (by norm_num : 1 ≤ 2) πz (jdv_M7 hq1 u)
  rw [pow_one, hz] at h
  exact h

/-- **The Eisenstein data at a rational entry**, from one solution in the residue disc. -/
theorem eis_ent (E : Ent) (hE : checkEnt E = true) (hEe : eChk E = true)
    {aQ bQ dQ : ℚ} (ia : Nat.Coprime 7 aQ.den) (ib : Nat.Coprime 7 bQ.den)
    (idd : Nat.Coprime 7 dQ.den)
    (da : (qmod 2 aQ).val % 7 = E.a) (db : (qmod 2 bQ).val % 7 = E.b)
    (dd : (qmod 2 dQ).val % 7 = E.d)
    {m : ℕ} {α β δ : ℤ} (hm : Nat.Coprime 7 m) (ha : (aQ : C7) * m = α)
    (hb : (bQ : C7) * m = β) (hd : (dQ : C7) * m = δ)
    {p1 p2 : C7} (Ep1 : (1 - p1) ^ m = p1 ^ α * p2 ^ β) (Ep2 : (1 - p2) ^ m = p1 ^ β * p2 ^ δ)
    (cx : ‖p1 - xc E.H aQ‖ < 1) (cy : ‖p2 - yc E.H bQ dQ‖ < 1) :
    ∃ η1 η2 : C7, ‖η1‖ ≤ 7⁻¹ ∧ ‖η2‖ ≤ 7⁻¹ ∧
      xc E.H aQ ^ α * yc E.H bQ dQ ^ β = (1 + η1) * (1 - xc E.H aQ) ^ m ∧
      xc E.H aQ ^ β * yc E.H bQ dQ ^ δ = (1 + η2) * (1 - yc E.H bQ dQ) ^ m ∧
      ‖(bQ : C7) * η1 - ((aQ : C7) + Xc E.H aQ) * η2‖ = 7⁻¹ := by
  obtain ⟨cH, c6, cinv, iX, iY, i6b, ib', i1x, i1yC, iG3, jξx, jξy, jξ1x, jξ1y, -⟩ :=
    checkEnt_spec E hE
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
  -- the Eisenstein quantity of the census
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
  have hv : val1 (ejR E) = true := hEe
  have nE := val1_spec hv u πzE
  rw [hzE] at nE
  refine ⟨η1, η2, n1, n2, E10, E20, ?_⟩
  -- `6(bη₁ - Hη₂) ≡ m·cE` modulo `49`
  have hXc : (aQ : C7) + Xc E.H aQ = (E.H : C7) := by
    unfold Xc
    ring
  rw [hXc]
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
  have nmE : ‖(m : C7) * cE‖ = 7⁻¹ := by
    rw [norm_mul, C7.norm_natCast_eq_one hm, one_mul]
    exact nE
  have hlt : ‖((6 : ℕ) : C7) * ((bQ : C7) * η1 - (E.H : C7) * η2) - (m : C7) * cE‖ <
      ‖(m : C7) * cE‖ := by
    rw [nmE]
    exact lt_of_le_of_lt herr (by norm_num)
  have n6 : ‖((6 : ℕ) : C7) * ((bQ : C7) * η1 - (E.H : C7) * η2)‖ = 7⁻¹ := by
    have e : ((6 : ℕ) : C7) * ((bQ : C7) * η1 - (E.H : C7) * η2) = (m : C7) * cE +
        (((6 : ℕ) : C7) * ((bQ : C7) * η1 - (E.H : C7) * η2) - (m : C7) * cE) := by ring
    rw [e, nadd_of_lt hlt, nmE]
  rwa [norm_mul, C7.norm_natCast_eq_one hQ6, one_mul] at n6

/-- **The single-point test at a rational entry, from the census alone.** -/
theorem t2_full (E : Ent) (hE : checkEnt E = true) (hEe : eChk E = true) (hC : cChk E = true)
    {aQ bQ dQ BQ CQ : ℚ} (ia : Nat.Coprime 7 aQ.den) (ib : Nat.Coprime 7 bQ.den)
    (idd : Nat.Coprime 7 dQ.den) (iB : Nat.Coprime 7 BQ.den) (iC : Nat.Coprime 7 CQ.den)
    (da : (qmod 2 aQ).val % 7 = E.a) (db : (qmod 2 bQ).val % 7 = E.b)
    (dd : (qmod 2 dQ).val % 7 = E.d) (dB : (qmod 2 BQ).val % 7 = E.B)
    (dC : (qmod 2 CQ).val % 7 = E.C)
    {m : ℕ} {α β δ : ℤ} (hm : Nat.Coprime 7 m) (ha : (aQ : C7) * m = α)
    (hb : (bQ : C7) * m = β) (hd : (dQ : C7) * m = δ)
    (S : Finset (C7 × C7))
    (hS : ∀ p ∈ S, (1 - p.1) ^ m = p.1 ^ α * p.2 ^ β ∧ (1 - p.2) ^ m = p.1 ^ β * p.2 ^ δ ∧
      ‖p.1 - xc E.H aQ‖ < 1 ∧ ‖p.2 - yc E.H bQ dQ‖ < 1) :
    ∀ p ∈ S, Psi (aQ : C7) bQ dQ BQ CQ (p.1 / (1 - p.1)) (p.2 / (1 - p.2)) 2 ≠ 0 := by
  intro p hp
  obtain ⟨Ep1, Ep2, cx, cy⟩ := hS p hp
  obtain ⟨η1, η2, n1, n2, E10, E20, hEis⟩ :=
    eis_ent E hE hEe ia ib idd da db dd hm ha hb hd Ep1 Ep2 cx cy
  obtain ⟨hq, hdq⟩ := centre_ent E hC ia ib idd da db dd
  exact t2_ent E hE ia ib idd iB iC da db dd dB dC hm ha hb hd n1 n2 E10 E20 hEis hq hdq S hS p hp

/-! ## Quadratic entries -/

/-- **The centre conditions at a quadratic entry.** -/
theorem centre_ent_q (E : EntQ) (hC : cChkQ E = true) {θO : O7}
    (hθ : θO * θO = -(E.h0 : O7) - (E.h1 : O7) * θO)
    {aQ bQ dQ : ℚ} (ia : Nat.Coprime 7 aQ.den) (ib : Nat.Coprime 7 bQ.den)
    (idd : Nat.Coprime 7 dQ.den)
    (da : (qmod 2 aQ).val % 7 = E.a) (db : (qmod 2 bQ).val % 7 = E.b)
    (dd : (qmod 2 dQ).val % 7 = E.d) :
    ‖qcub (aQ : C7) bQ dQ ((aQ : C7) + Xq θO aQ)‖ ≤ 7⁻¹ ∧
      ‖dqcub (aQ : C7) bQ dQ ((aQ : C7) + Xq θO aQ)‖ = 1 := by
  unfold cChkQ at hC
  rw [Bool.and_eq_true] at hC
  obtain ⟨hq1, hdq1⟩ := hC
  obtain ⟨u, hu⟩ : ∃ u : U5, u = digs aQ bQ dQ 0 0 := ⟨_, rfl⟩
  have u0e : u.u0 = ((dig2 aQ : ℕ) : B3) := by rw [hu]; rfl
  have u1e : u.u1 = ((dig2 bQ : ℕ) : B3) := by rw [hu]; rfl
  have u2e : u.u2 = ((dig2 dQ : ℕ) : B3) := by rw [hu]; rfl
  have Ra : R2 (ψ2 u) (pa (ratE E)) (aQ : C7) := R2_par ia da u (by simp only [ev_pa, u0e, ratE])
  have Rb : R2 (ψ2 u) (pb (ratE E)) (bQ : C7) := R2_par ib db u (by simp only [ev_pb, u1e, ratE])
  have Rd : R2 (ψ2 u) (pd (ratE E)) (dQ : C7) := R2_par idd dd u (by simp only [ev_pd, u2e, ratE])
  have Qa : R2g (ψ2Q E θO hθ u) (cq E (pa (ratE E))) (aQ : C7) := R2toG E θO hθ Ra
  have Qb : R2g (ψ2Q E θO hθ u) (cq E (pb (ratE E))) (bQ : C7) := R2toG E θO hθ Rb
  have Qd : R2g (ψ2Q E θO hθ u) (cq E (pd (ratE E))) (dQ : C7) := R2toG E θO hθ Rd
  have Rθ : R2g (ψ2Q E θO hθ u) (thE E) (θO : C7) := by
    refine ⟨θO, rfl, ?_⟩
    have e1 : (thE E).re = 0 := rfl
    have e2 : (thE E).im = 1 := rfl
    rw [ψ2Q_apply, e1, e2, map_zero, map_one, zero_add, one_mul]
  have hXq : (aQ : C7) + Xq θO aQ = (θO : C7) := by
    unfold Xq
    ring
  rw [hXq]
  have RQ : R2g (ψ2Q E θO hθ u) (qCQ E) (qcub (aQ : C7) bQ dQ (θO : C7)) := by
    rw [qCQ_eq]
    exact R2g_qcub Qa Qb Qd Rθ
  have RdQ : R2g (ψ2Q E θO hθ u) (dqCQ E) (dqcub (aQ : C7) bQ dQ (θO : C7)) := by
    rw [dqCQ_eq]
    exact R2g_dqcub Qa Qb Qd Rθ
  refine ⟨?_, RdQ.norm_eq_one (invOKQ_spec hdq1)⟩
  obtain ⟨z, hz, πz⟩ := RQ
  have h := norm_ψ2Q E θO hθ (by norm_num : 1 ≤ 2) πz (jdvQ_M7 E hq1 u)
  rw [pow_one, hz] at h
  exact h

/-- **The Eisenstein data at a quadratic entry**, from one solution in the residue disc. -/
theorem eis_ent_q (E : EntQ) (hE : checkQ E = true) (hEe : eChkQ E = true) {θO : O7}
    (hθ : θO * θO = -(E.h0 : O7) - (E.h1 : O7) * θO)
    {aQ bQ dQ : ℚ} (ia : Nat.Coprime 7 aQ.den) (ib : Nat.Coprime 7 bQ.den)
    (idd : Nat.Coprime 7 dQ.den)
    (da : (qmod 2 aQ).val % 7 = E.a) (db : (qmod 2 bQ).val % 7 = E.b)
    (dd : (qmod 2 dQ).val % 7 = E.d)
    {m : ℕ} {α β δ : ℤ} (hm : Nat.Coprime 7 m) (ha : (aQ : C7) * m = α)
    (hb : (bQ : C7) * m = β) (hd : (dQ : C7) * m = δ)
    {p1 p2 : C7} (Ep1 : (1 - p1) ^ m = p1 ^ α * p2 ^ β) (Ep2 : (1 - p2) ^ m = p1 ^ β * p2 ^ δ)
    (cx : ‖p1 - xq θO aQ‖ < 1) (cy : ‖p2 - yq θO bQ dQ‖ < 1) :
    ∃ η1 η2 : C7, ‖η1‖ ≤ 7⁻¹ ∧ ‖η2‖ ≤ 7⁻¹ ∧
      xq θO aQ ^ α * yq θO bQ dQ ^ β = (1 + η1) * (1 - xq θO aQ) ^ m ∧
      xq θO aQ ^ β * yq θO bQ dQ ^ δ = (1 + η2) * (1 - yq θO bQ dQ) ^ m ∧
      ‖(bQ : C7) * η1 - ((aQ : C7) + Xq θO aQ) * η2‖ = 7⁻¹ := by
  obtain ⟨cnf, c48, cinv, iθ, iX, iY, i48b, ib', i1x, i1yC, iG3, jξx, jξy, jξ1x, jξ1y, -⟩ :=
    checkQ_spec E hE
  -- the digit vector
  obtain ⟨u, hu⟩ : ∃ u : U5, u = digs aQ bQ dQ 0 0 := ⟨_, rfl⟩
  have u0e : u.u0 = ((dig2 aQ : ℕ) : B3) := by rw [hu]; rfl
  have u1e : u.u1 = ((dig2 bQ : ℕ) : B3) := by rw [hu]; rfl
  have u2e : u.u2 = ((dig2 dQ : ℕ) : B3) := by rw [hu]; rfl
  have Ra : R2 (ψ2 u) (pa (ratE E)) (aQ : C7) := R2_par ia da u (by simp only [ev_pa, u0e, ratE])
  have Rb : R2 (ψ2 u) (pb (ratE E)) (bQ : C7) := R2_par ib db u (by simp only [ev_pb, u1e, ratE])
  have Rd : R2 (ψ2 u) (pd (ratE E)) (dQ : C7) := R2_par idd dd u (by simp only [ev_pd, u2e, ratE])
  have Qa : R2g (ψ2Q E θO hθ u) (cq E (pa (ratE E))) (aQ : C7) := R2toG E θO hθ Ra
  have Qb : R2g (ψ2Q E θO hθ u) (cq E (pb (ratE E))) (bQ : C7) := R2toG E θO hθ Rb
  have Qd : R2g (ψ2Q E θO hθ u) (cq E (pd (ratE E))) (dQ : C7) := R2toG E θO hθ Rd
  -- the centre `θ`
  have Rθ : R2g (ψ2Q E θO hθ u) (thE E) (θO : C7) := by
    refine ⟨θO, rfl, ?_⟩
    have e1 : (thE E).re = 0 := rfl
    have e2 : (thE E).im = 1 := rfl
    rw [ψ2Q_apply, e1, e2, map_zero, map_one, zero_add, one_mul]
  have hiθ := invOKQ_spec iθ
  have RX : R2g (ψ2Q E θO hθ u) (X0Q E) (Xq θO aQ) := Rθ.sub Qa
  have RY : R2g (ψ2Q E θO hθ u) (Y0Q E) (Yq θO bQ dQ) :=
    ((R2toG E θO hθ (Rb.mul Rb)).mul (Rθ.inv hiθ)).sub Qd
  have hiX := invOKQ_spec iX
  have hiY := invOKQ_spec iY
  have R1X : R2g (ψ2Q E θO hθ u) (1 + X0Q E) (1 + Xq θO aQ) := R2g.one.add RX
  have R1Y : R2g (ψ2Q E θO hθ u) (1 + Y0Q E) (1 + Yq θO bQ dQ) := R2g.one.add RY
  have Rx0 : R2g (ψ2Q E θO hθ u) (x0Q E) (xq θO aQ) := RX.mul (R1X.inv hiX)
  have Ry0 : R2g (ψ2Q E θO hθ u) (y0Q E) (yq θO bQ dQ) := RY.mul (R1Y.inv hiY)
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
  have h1x00 := ne_zero_of_norm_one n1x0
  have h1y00 := ne_zero_of_norm_one n1y0
  -- the defects
  obtain ⟨η1, hη1⟩ : ∃ η : C7,
      η = xq θO aQ ^ α * yq θO bQ dQ ^ β / (1 - xq θO aQ) ^ m - 1 := ⟨_, rfl⟩
  obtain ⟨η2, hη2⟩ : ∃ η : C7,
      η = xq θO aQ ^ β * yq θO bQ dQ ^ δ / (1 - yq θO bQ dQ) ^ m - 1 := ⟨_, rfl⟩
  have E10 : xq θO aQ ^ α * yq θO bQ dQ ^ β = (1 + η1) * (1 - xq θO aQ) ^ m := by
    rw [hη1, show (1 : C7) + (xq θO aQ ^ α * yq θO bQ dQ ^ β / (1 - xq θO aQ) ^ m - 1) =
      xq θO aQ ^ α * yq θO bQ dQ ^ β / (1 - xq θO aQ) ^ m by ring,
      div_mul_cancel₀ _ (pow_ne_zero m h1x00)]
  have E20 : xq θO aQ ^ β * yq θO bQ dQ ^ δ = (1 + η2) * (1 - yq θO bQ dQ) ^ m := by
    rw [hη2, show (1 : C7) + (xq θO aQ ^ β * yq θO bQ dQ ^ δ / (1 - yq θO bQ dQ) ^ m - 1) =
      xq θO aQ ^ β * yq θO bQ dQ ^ δ / (1 - yq θO bQ dQ) ^ m by ring,
      div_mul_cancel₀ _ (pow_ne_zero m h1y00)]
  have c1x : ‖(1 - p1) - (1 - xq θO aQ)‖ < 1 := by
    rw [show (1 - p1) - (1 - xq θO aQ) = -(p1 - xq θO aQ) by ring, norm_neg]
    exact cx
  have c1y : ‖(1 - p2) - (1 - yq θO bQ dQ)‖ < 1 := by
    rw [show (1 - p2) - (1 - yq θO bQ dQ) = -(p2 - yq θO bQ dQ) by ring, norm_neg]
    exact cy
  have lt1 := eta_lt_one nx0 ny0 n1x0 E10 Ep1 cx cy c1x
  have lt2 := eta_lt_one nx0 ny0 n1y0 E20 Ep2 cx cy c1y
  have hQ48 : Nat.Coprime 7 48 := by norm_num
  obtain ⟨n1, l1⟩ := eta_lin hQ48 h1x00 lt1 E10 nξx nξy nξ1x ex ey e1x
  obtain ⟨n2, l2⟩ := eta_lin hQ48 h1y00 lt2 E20 nξx nξy nξ1y ex ey e1y
  -- the Eisenstein quantity of the census
  have Rξx' : R2g (ψ2Q E θO hθ u) (ξxQ E) (ξxO : C7) := ⟨ξxO, rfl, πξx⟩
  have Rξy' : R2g (ψ2Q E θO hθ u) (ξyQ E) (ξyO : C7) := ⟨ξyO, rfl, πξy⟩
  have Rξ1x' : R2g (ψ2Q E θO hθ u) (ξ1xQ E) (ξ1xO : C7) := ⟨ξ1xO, rfl, πξ1x⟩
  have Rξ1y' : R2g (ψ2Q E θO hθ u) (ξ1yQ E) (ξ1yO : C7) := ⟨ξ1yO, rfl, πξ1y⟩
  obtain ⟨cE, hcE⟩ : ∃ c : C7, c = (bQ : C7) * ((aQ : C7) * ξxO + (bQ : C7) * ξyO - ξ1xO) -
      (θO : C7) * ((bQ : C7) * ξxO + (dQ : C7) * ξyO - ξ1yO) := ⟨_, rfl⟩
  have RE : R2g (ψ2Q E θO hθ u) (ejQ E) cE := by
    rw [hcE]
    exact (Qb.mul (((Qa.mul Rξx').add (Qb.mul Rξy')).sub Rξ1x')).sub
      (Rθ.mul (((Qb.mul Rξx').add (Qd.mul Rξy')).sub Rξ1y'))
  obtain ⟨zE, hzE, πzE⟩ := RE
  have hv : val1Q E (ejQ E) = true := hEe
  have nE := val1Q_spec E θO hθ cnf hv u πzE
  rw [hzE] at nE
  refine ⟨η1, η2, n1, n2, E10, E20, ?_⟩
  -- `48(bη₁ - θη₂) ≡ m·cE` modulo `49`
  have hXq : (aQ : C7) + Xq θO aQ = (θO : C7) := by
    unfold Xq
    ring
  rw [hXq]
  have nb1 : ‖(bQ : C7)‖ ≤ 1 := norm_rat_le ib
  have nθ1 : ‖(θO : C7)‖ ≤ 1 := mem_O7.mp θO.2
  have hL : ((48 : ℕ) : C7) * ((bQ : C7) * η1 - (θO : C7) * η2) - (m : C7) * cE =
      (bQ : C7) * (((48 : ℕ) : C7) * η1 - ((α : C7) * (ξxO : C7) + (β : C7) * (ξyO : C7) -
        (m : C7) * (ξ1xO : C7))) -
      (θO : C7) * (((48 : ℕ) : C7) * η2 - ((β : C7) * (ξxO : C7) + (δ : C7) * (ξyO : C7) -
        (m : C7) * (ξ1yO : C7))) := by
    rw [hcE, ← ha, ← hb, ← hd]
    ring
  have herr : ‖((48 : ℕ) : C7) * ((bQ : C7) * η1 - (θO : C7) * η2) - (m : C7) * cE‖ ≤
      7⁻¹ ^ 2 := by
    rw [hL]
    refine nle_sub' ?_ ?_
    · rw [norm_mul]
      exact (mul_le_of_le_one_left (norm_nonneg _) nb1).trans l1
    · rw [norm_mul]
      exact (mul_le_of_le_one_left (norm_nonneg _) nθ1).trans l2
  have nmE : ‖(m : C7) * cE‖ = 7⁻¹ := by
    rw [norm_mul, C7.norm_natCast_eq_one hm, one_mul]
    exact nE
  have hlt : ‖((48 : ℕ) : C7) * ((bQ : C7) * η1 - (θO : C7) * η2) - (m : C7) * cE‖ <
      ‖(m : C7) * cE‖ := by
    rw [nmE]
    exact lt_of_le_of_lt herr (by norm_num)
  have n48 : ‖((48 : ℕ) : C7) * ((bQ : C7) * η1 - (θO : C7) * η2)‖ = 7⁻¹ := by
    have e : ((48 : ℕ) : C7) * ((bQ : C7) * η1 - (θO : C7) * η2) = (m : C7) * cE +
        (((48 : ℕ) : C7) * ((bQ : C7) * η1 - (θO : C7) * η2) - (m : C7) * cE) := by ring
    rw [e, nadd_of_lt hlt, nmE]
  rwa [norm_mul, C7.norm_natCast_eq_one hQ48, one_mul] at n48

/-- **The single-point tests at a quadratic entry, from the census alone.** -/
theorem tq_full (E : EntQ) (hE : checkQ E = true) (hEe : eChkQ E = true) (hC : cChkQ E = true)
    {θO : O7} (hθ : θO * θO = -(E.h0 : O7) - (E.h1 : O7) * θO)
    {aQ bQ dQ BQ CQ : ℚ} (ia : Nat.Coprime 7 aQ.den) (ib : Nat.Coprime 7 bQ.den)
    (idd : Nat.Coprime 7 dQ.den) (iB : Nat.Coprime 7 BQ.den) (iC : Nat.Coprime 7 CQ.den)
    (da : (qmod 2 aQ).val % 7 = E.a) (db : (qmod 2 bQ).val % 7 = E.b)
    (dd : (qmod 2 dQ).val % 7 = E.d) (dB : (qmod 2 BQ).val % 7 = E.B)
    (dC : (qmod 2 CQ).val % 7 = E.C)
    {m : ℕ} {α β δ : ℤ} (hm : Nat.Coprime 7 m) (ha : (aQ : C7) * m = α)
    (hb : (bQ : C7) * m = β) (hd : (dQ : C7) * m = δ)
    (S : Finset (C7 × C7))
    (hS : ∀ p ∈ S, (1 - p.1) ^ m = p.1 ^ α * p.2 ^ β ∧ (1 - p.2) ^ m = p.1 ^ β * p.2 ^ δ ∧
      ‖p.1 - xq θO aQ‖ < 1 ∧ ‖p.2 - yq θO bQ dQ‖ < 1) :
    ∀ p ∈ S, ∀ r : ℚ,
      Psi (aQ : C7) bQ dQ BQ CQ (p.1 / (1 - p.1)) (p.2 / (1 - p.2)) 1 =
        (r : C7) * hessDet (aQ : C7) bQ dQ (p.1 / (1 - p.1)) (p.2 / (1 - p.2)) ^ 3 →
      Psi (aQ : C7) bQ dQ BQ CQ (p.1 / (1 - p.1)) (p.2 / (1 - p.2)) 2 ≠ 0 := by
  intro p hp
  obtain ⟨Ep1, Ep2, cx, cy⟩ := hS p hp
  obtain ⟨η1, η2, n1, n2, E10, E20, hEis⟩ :=
    eis_ent_q E hE hEe hθ ia ib idd da db dd hm ha hb hd Ep1 Ep2 cx cy
  obtain ⟨hq, hdq⟩ := centre_ent_q E hC hθ ia ib idd da db dd
  exact tq_ent E hE hθ ia ib idd iB iC da db dd dB dC hm ha hb hd n1 n2 E10 E20 hEis hq hdq S hS
    p hp

end NahmDR.Eis14
