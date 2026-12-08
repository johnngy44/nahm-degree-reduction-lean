import NahmDR.Mod14

/-!
# The constants of the Nahm series without Teichmüller lifts (Section 14, the single-point test)

"A complete classification of modular Nahm sums of rank two" (arXiv:2611.12868), Section 14.
At an approximate centre `(x₀, y₀)` the Nahm series carries the constants
`C₁ = (1 + η₁)^{-1/β}` and `C₂ = (1 + η₂)^{1/m} (1 + η₁)^{-δ/(mβ)}` (`Disc14.disc_eq`), where

  `x₀^α y₀^β = (1 + η₁)(1 - x₀)^m`,   `x₀^β y₀^δ = (1 + η₂)(1 - y₀)^m`.

The census needs their residues modulo `49` from the residues of `x₀, y₀` alone. Let `Q` be prime
to `7` with `u_z = z^Q` a principal unit for each of `z = x₀, y₀, 1 - x₀, 1 - y₀` (`Q = 6` for a
rational centre, `Q = 48` for a quadratic one).

**Statement.** With principal branches (`a = α/m`, `b = β/m`, `d = δ/m`),

  `C₁ = u_x^{-a/(Qb)} u_y^{-1/Q} u_{1-x}^{1/(Qb)}`  (`C1_eq`),
  `C₂ = u_x^{(b² - ad)/(Qb)} u_{1-y}^{-1/Q} u_{1-x}^{d/(Qb)}`  (`C2_eq`; `y₀` drops out),

and if `‖u_z - 1‖ ≤ 1/7`, then modulo `49` each factor `u_z^e` is `1 + e(u_z - 1)`
(`πk_br`, `πk_prod3`); the exponents are `7`-integral rationals (`exists_quot`, `ιZ_eq_qO`).

**Proof.** Both sides of each identity are principal units, and their `Qβ`-th (resp. `Qβm`-th)
powers agree: raise the two equations at the base point to the `Q`-th power (`key1`, `key2`).
Roots of principal units of an order prime to `7` are unique (`Soft22.zroot_unique`). Modulo
`49`, `(1 + ξ)^e = 1 + eξ + O(ξ²)` (`Disc14.cbr_sub_lin_le`).
-/

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option synthInstance.maxHeartbeats 200000

open NahmDR.Strassmann NahmDR.Branch7 NahmDR.Soft22

namespace NahmDR.Const14

/-! ## Monomials in four elements -/

/-- `A^p B^q C^r D^s`. -/
def m4 (A B C D : C7) (p q r s : ℤ) : C7 := A ^ p * B ^ q * C ^ r * D ^ s

theorem m4_mul {A B C D : C7} (hA : A ≠ 0) (hB : B ≠ 0) (hC : C ≠ 0) (hD : D ≠ 0)
    (p q r s p' q' r' s' : ℤ) :
    m4 A B C D p q r s * m4 A B C D p' q' r' s' =
      m4 A B C D (p + p') (q + q') (r + r') (s + s') := by
  unfold m4
  rw [zpow_add₀ hA, zpow_add₀ hB, zpow_add₀ hC, zpow_add₀ hD]
  ring

theorem m4_zpow (A B C D : C7) (p q r s k : ℤ) :
    m4 A B C D p q r s ^ k = m4 A B C D (p * k) (q * k) (r * k) (s * k) := by
  unfold m4
  rw [mul_zpow, mul_zpow, mul_zpow, ← zpow_mul, ← zpow_mul, ← zpow_mul, ← zpow_mul]

theorem m4_congr {A B C D : C7} {p q r s p' q' r' s' : ℤ} (h1 : p = p') (h2 : q = q')
    (h3 : r = r') (h4 : s = s') : m4 A B C D p q r s = m4 A B C D p' q' r' s' := by
  rw [h1, h2, h3, h4]

theorem m4_three (A B C D : C7) (p q r : ℤ) :
    A ^ p * (B ^ q * C ^ r) = m4 A B C D p q r 0 := by
  unfold m4
  rw [zpow_zero, mul_one]
  ring

theorem m4_three' (A B C D : C7) (p r s : ℤ) :
    A ^ p * (D ^ s * C ^ r) = m4 A B C D p 0 r s := by
  unfold m4
  rw [zpow_zero, mul_one]
  ring

theorem natpow_zpow (x : C7) (Q : ℕ) (p : ℤ) : (x ^ Q) ^ p = x ^ ((Q : ℤ) * p) := by
  rw [zpow_mul, zpow_natCast]

/-! ## The `Q`-th powers of the equations at the base point -/

/-- From `x₀^α y₀^β = K (1 - x₀)^m`: `K^{-Q} = u_x^{-α} u_y^{-β} u_{1-x}^m`. -/
theorem key1 {m Q : ℕ} {α β : ℤ} {x0 y0 K : C7} (hx0 : x0 ≠ 0) (hy0 : y0 ≠ 0)
    (h1x0 : 1 - x0 ≠ 0) (E : x0 ^ α * y0 ^ β = K * (1 - x0) ^ m) :
    K ^ (-(Q : ℤ)) = (x0 ^ Q) ^ (-α) * ((y0 ^ Q) ^ (-β) * ((1 - x0) ^ Q) ^ (m : ℤ)) := by
  have eK : K = m4 x0 y0 (1 - x0) 1 α β (-(m : ℤ)) 0 := by
    unfold m4
    rw [zpow_neg, zpow_natCast, zpow_zero, mul_one, E,
      mul_inv_cancel_right₀ (pow_ne_zero m h1x0)]
  rw [eK, m4_zpow, natpow_zpow, natpow_zpow, natpow_zpow, m4_three x0 y0 (1 - x0) 1]
  apply m4_congr <;> ring

/-- From both equations: `K₂^{Qβ} K₁^{-Qδ} = u_x^{β² - αδ} u_{1-y}^{-βm} u_{1-x}^{δm}`. -/
theorem key2 {m Q : ℕ} {α β δ : ℤ} {x0 y0 K1 K2 : C7} (hx0 : x0 ≠ 0) (hy0 : y0 ≠ 0)
    (h1x0 : 1 - x0 ≠ 0) (h1y0 : 1 - y0 ≠ 0) (E1 : x0 ^ α * y0 ^ β = K1 * (1 - x0) ^ m)
    (E2 : x0 ^ β * y0 ^ δ = K2 * (1 - y0) ^ m) :
    K2 ^ ((Q : ℤ) * β) * K1 ^ (-((Q : ℤ) * δ)) =
      (x0 ^ Q) ^ (β * β - α * δ) * (((1 - y0) ^ Q) ^ (-(β * m)) * ((1 - x0) ^ Q) ^ (δ * m)) := by
  have eK1 : K1 = m4 x0 y0 (1 - x0) (1 - y0) α β (-(m : ℤ)) 0 := by
    unfold m4
    rw [zpow_neg, zpow_natCast, zpow_zero, mul_one, E1,
      mul_inv_cancel_right₀ (pow_ne_zero m h1x0)]
  have eK2 : K2 = m4 x0 y0 (1 - x0) (1 - y0) β δ 0 (-(m : ℤ)) := by
    unfold m4
    rw [zpow_neg, zpow_natCast, zpow_zero, mul_one, E2,
      mul_inv_cancel_right₀ (pow_ne_zero m h1y0)]
  rw [eK1, eK2, m4_zpow, m4_zpow, m4_mul hx0 hy0 h1x0 h1y0, natpow_zpow, natpow_zpow,
    natpow_zpow, m4_three' x0 y0 (1 - x0) (1 - y0)]
  apply m4_congr <;> ring

/-! ## The constants as products of principal branches -/

theorem norm_Qb {Q : ℕ} {β : ℤ} (hQ : Nat.Coprime 7 Q) (hβ : ‖(β : C7)‖ = 1) :
    ‖(((Q : ℤ) * β : ℤ) : C7)‖ = 1 := by
  simp only [Int.cast_mul, Int.cast_natCast, norm_mul, C7.norm_natCast_eq_one hQ, hβ, mul_one]

theorem norm_Qbm {m Q : ℕ} {β : ℤ} (hm : Nat.Coprime 7 m) (hQ : Nat.Coprime 7 Q)
    (hβ : ‖(β : C7)‖ = 1) : ‖(((Q : ℤ) * β * m : ℤ) : C7)‖ = 1 := by
  simp only [Int.cast_mul, Int.cast_natCast, norm_mul, C7.norm_natCast_eq_one hQ,
    C7.norm_natCast_eq_one hm, hβ, mul_one]

/-- **`C₁` without Teichmüller lifts.** `(1 + η₁)^{e₀} = u_x^{c₁ₓ} u_y^{c₁ᵧ} u_{1-x}^{c₁₁ₓ}` with
`βe₀ = -1`, `Qβc₁ₓ = -α`, `Qβc₁ᵧ = -β`, `Qβc₁₁ₓ = m` (`u_z = 1 + ξ_z`). -/
theorem C1_eq {m Q : ℕ} {α β : ℤ} (hQ : Nat.Coprime 7 Q) (hβ : ‖(β : C7)‖ = 1)
    {x0 y0 : C7} (hx0 : x0 ≠ 0) (hy0 : y0 ≠ 0) (h1x0 : 1 - x0 ≠ 0)
    {η1 : O7} (h1 : ‖(η1 : C7)‖ < 1)
    (E10 : x0 ^ α * y0 ^ β = (1 + (η1 : C7)) * (1 - x0) ^ m)
    {e0 : ℤ_[7]} (r0 : (β : ℤ_[7]) * e0 = ((-1 : ℤ) : ℤ_[7]))
    {ξx ξy ξ1x : O7} (hx : ‖(ξx : C7)‖ < 1) (hy : ‖(ξy : C7)‖ < 1) (h1x : ‖(ξ1x : C7)‖ < 1)
    (ex : 1 + (ξx : C7) = x0 ^ Q) (ey : 1 + (ξy : C7) = y0 ^ Q)
    (e1x : 1 + (ξ1x : C7) = (1 - x0) ^ Q)
    {c1x c1y c11x : ℤ_[7]}
    (rx : (((Q : ℤ) * β : ℤ) : ℤ_[7]) * c1x = ((-α : ℤ) : ℤ_[7]))
    (ry : (((Q : ℤ) * β : ℤ) : ℤ_[7]) * c1y = ((-β : ℤ) : ℤ_[7]))
    (r1x : (((Q : ℤ) * β : ℤ) : ℤ_[7]) * c11x = ((m : ℤ) : ℤ_[7])) :
    cbr e0 h1 = cbr c1x hx * (cbr c1y hy * cbr c11x h1x) := by
  refine zroot_unique (norm_Qb hQ hβ) (cbr_pu e0 h1)
    (pu_mul (cbr_pu c1x hx) (pu_mul (cbr_pu c1y hy) (cbr_pu c11x h1x))) ?_
  have k0 : (((Q : ℤ) * β : ℤ) : ℤ_[7]) * e0 = ((-(Q : ℤ) : ℤ) : ℤ_[7]) := by
    push_cast at r0 ⊢
    linear_combination (Q : ℤ_[7]) * r0
  rw [mul_zpow, mul_zpow, cbr_zpow, cbr_zpow, cbr_zpow, cbr_zpow, k0, rx, ry, r1x,
    cbr_int, cbr_int, cbr_int, cbr_int, ex, ey, e1x]
  exact key1 hx0 hy0 h1x0 E10

/-- **`C₂` without Teichmüller lifts.** `(1 + η₂)^{f₀}(1 + η₁)^{e₅} =
u_x^{c₂ₓ} u_{1-y}^{c₂₁ᵧ} u_{1-x}^{c₂₁ₓ}` with `mf₀ = 1`, `me₅ = δe₀`, `Qβm c₂ₓ = β² - αδ`,
`Qβm c₂₁ᵧ = -βm`, `Qβm c₂₁ₓ = δm`. -/
theorem C2_eq {m Q : ℕ} {α β δ : ℤ} (hm : Nat.Coprime 7 m) (hQ : Nat.Coprime 7 Q)
    (hβ : ‖(β : C7)‖ = 1)
    {x0 y0 : C7} (hx0 : x0 ≠ 0) (hy0 : y0 ≠ 0) (h1x0 : 1 - x0 ≠ 0) (h1y0 : 1 - y0 ≠ 0)
    {η1 η2 : O7} (h1 : ‖(η1 : C7)‖ < 1) (h2 : ‖(η2 : C7)‖ < 1)
    (E10 : x0 ^ α * y0 ^ β = (1 + (η1 : C7)) * (1 - x0) ^ m)
    (E20 : x0 ^ β * y0 ^ δ = (1 + (η2 : C7)) * (1 - y0) ^ m)
    {e0 f0 e5 : ℤ_[7]} (r0 : (β : ℤ_[7]) * e0 = ((-1 : ℤ) : ℤ_[7]))
    (r5 : (m : ℤ_[7]) * f0 = 1) (r6 : (m : ℤ_[7]) * e5 = (δ : ℤ_[7]) * e0)
    {ξx ξ1x ξ1y : O7} (hx : ‖(ξx : C7)‖ < 1) (h1x : ‖(ξ1x : C7)‖ < 1)
    (h1y : ‖(ξ1y : C7)‖ < 1)
    (ex : 1 + (ξx : C7) = x0 ^ Q) (e1x : 1 + (ξ1x : C7) = (1 - x0) ^ Q)
    (e1y : 1 + (ξ1y : C7) = (1 - y0) ^ Q)
    {c2x c21y c21x : ℤ_[7]}
    (sx : (((Q : ℤ) * β * m : ℤ) : ℤ_[7]) * c2x = ((β * β - α * δ : ℤ) : ℤ_[7]))
    (s1y : (((Q : ℤ) * β * m : ℤ) : ℤ_[7]) * c21y = ((-(β * m) : ℤ) : ℤ_[7]))
    (s1x : (((Q : ℤ) * β * m : ℤ) : ℤ_[7]) * c21x = ((δ * m : ℤ) : ℤ_[7])) :
    cbr f0 h2 * cbr e5 h1 = cbr c2x hx * (cbr c21y h1y * cbr c21x h1x) := by
  refine zroot_unique (norm_Qbm hm hQ hβ) (pu_mul (cbr_pu f0 h2) (cbr_pu e5 h1))
    (pu_mul (cbr_pu c2x hx) (pu_mul (cbr_pu c21y h1y) (cbr_pu c21x h1x))) ?_
  have kf : (((Q : ℤ) * β * m : ℤ) : ℤ_[7]) * f0 = (((Q : ℤ) * β : ℤ) : ℤ_[7]) := by
    push_cast
    linear_combination ((Q : ℤ_[7]) * (β : ℤ_[7])) * r5
  have ke : (((Q : ℤ) * β * m : ℤ) : ℤ_[7]) * e5 = ((-((Q : ℤ) * δ) : ℤ) : ℤ_[7]) := by
    push_cast at r0 ⊢
    linear_combination ((Q : ℤ_[7]) * (β : ℤ_[7])) * r6 + ((Q : ℤ_[7]) * (δ : ℤ_[7])) * r0
  rw [mul_zpow, mul_zpow, mul_zpow, cbr_zpow, cbr_zpow, cbr_zpow, cbr_zpow, cbr_zpow, kf, ke,
    sx, s1y, s1x, cbr_int, cbr_int, cbr_int, cbr_int, cbr_int, ex, e1x, e1y]
  exact key2 hx0 hy0 h1x0 h1y0 E10 E20

/-! ## Exponents -/

/-- A quotient by an integer of norm one, in `ℤ₇`. -/
theorem exists_quot {n : ℤ} (hn : ‖(n : C7)‖ = 1) (p : ℤ) :
    ∃ c : ℤ_[7], (n : ℤ_[7]) * c = (p : ℤ_[7]) := by
  have hnZ : ‖(n : ℤ_[7])‖ = 1 := by
    rw [← norm_ιC, map_intCast]
    exact hn
  obtain ⟨ni, hni⟩ := (PadicInt.isUnit_iff.mpr hnZ).exists_right_inv
  exact ⟨ni * p, by rw [← mul_assoc, hni, one_mul]⟩

/-- The exponent as a `7`-integral rational. -/
theorem ιZ_eq_qO {n p : ℤ} (hn : (n : C7) ≠ 0) {c : ℤ_[7]}
    (hc : (n : ℤ_[7]) * c = (p : ℤ_[7])) {q : ℚ} (hq : Nat.Coprime 7 q.den)
    (hnq : (n : ℚ) * q = p) : ιZ c = Mod14.qO q hq := by
  apply Subtype.ext
  rw [Mod14.coe_qO]
  have hιc : ((ιZ c : O7) : C7) = ιC c := rfl
  have h1 := congrArg ιC hc
  rw [map_mul, map_intCast, map_intCast] at h1
  have h2 := congrArg (algebraMap ℚ C7) hnq
  rw [map_mul, map_intCast, map_intCast, eq_ratCast] at h2
  rw [hιc]
  exact mul_left_cancel₀ hn (h1.trans h2.symm)

/-! ## Residues modulo `49` -/

/-- **The branch modulo `49`.** If `‖ξ‖ ≤ 1/7`, then `(1 + ξ)^c ≡ 1 + cξ`. -/
theorem πk_br (c : ℤ_[7]) {ξ : O7} (hξ : ‖(ξ : C7)‖ < 1) (h7 : ‖(ξ : C7)‖ ≤ 7⁻¹) :
    Mod14.πk 2 (br c hξ) = Mod14.πk 2 (1 + ιZ c * ξ) := by
  rw [Mod14.πk_eq]
  have hιc : ((ιZ c : O7) : C7) = ιC c := rfl
  have e : ((br c hξ : O7) : C7) - ((1 + ιZ c * ξ : O7) : C7) =
      cbr c hξ - 1 - ιC c * (ξ : C7) := by
    rw [AddMemClass.coe_add, OneMemClass.coe_one, MulMemClass.coe_mul, hιc, cbr]
    ring
  rw [e]
  calc ‖cbr c hξ - 1 - ιC c * (ξ : C7)‖ ≤ ‖(ξ : C7)‖ ^ 2 := Disc14.cbr_sub_lin_le c hξ
    _ ≤ 7⁻¹ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h7 2

/-- **A product of three branches modulo `49`.** -/
theorem πk_prod3 {c c' c'' : ℤ_[7]} {ξ ξ' ξ'' : O7} (hξ : ‖(ξ : C7)‖ < 1)
    (hξ' : ‖(ξ' : C7)‖ < 1) (hξ'' : ‖(ξ'' : C7)‖ < 1) (h7 : ‖(ξ : C7)‖ ≤ 7⁻¹)
    (h7' : ‖(ξ' : C7)‖ ≤ 7⁻¹) (h7'' : ‖(ξ'' : C7)‖ ≤ 7⁻¹) {w : O7}
    (hw : (w : C7) = cbr c hξ * (cbr c' hξ' * cbr c'' hξ'')) :
    Mod14.πk 2 w = Mod14.πk 2 ((1 + ιZ c * ξ) * ((1 + ιZ c' * ξ') * (1 + ιZ c'' * ξ''))) := by
  have hO : w = br c hξ * (br c' hξ' * br c'' hξ'') := by
    apply Subtype.ext
    rw [MulMemClass.coe_mul, MulMemClass.coe_mul]
    exact hw
  rw [hO, map_mul, map_mul, map_mul, map_mul, πk_br c hξ h7, πk_br c' hξ' h7',
    πk_br c'' hξ'' h7'']

/-- `C₂` as an element of `O7` has the coercion of `C2_eq`'s left side. -/
theorem coe_br_mul (c c' : ℤ_[7]) {ξ ξ' : O7} (hξ : ‖(ξ : C7)‖ < 1) (hξ' : ‖(ξ' : C7)‖ < 1) :
    ((br c hξ * br c' hξ' : O7) : C7) = cbr c hξ * cbr c' hξ' := by
  rw [MulMemClass.coe_mul]
  rfl

end NahmDR.Const14
