import NahmDR.Lag3
import NahmDR.Thm163Move

/-!
# Lemma 12.4: the mod-nine obstruction

"A complete classification of modular Nahm sums of rank two" (arXiv:2611.12868), Lemma 12.4. Let
`K` be a real field with a point `(x, y)` of the Nahm equations
`(1 - x)^m = x^α y^β`, `(1 - y)^m = x^β y^δ` (a symmetric rational matrix with denominator
`m`). For an integer relation vector `w ∈ S` (`Lag3.InS`) the monomial
`U(w) = x^{w₁} y^{w₂} (1 − x)^{w₃} (1 − y)^{w₄}` satisfies `U(w)^m = 1` (`umon_pow`), so
`U(w) = ±1` and `U(w)² = 1` (`sq_eq_one`, the real embedding).

At a place over `7` where the four letters are units, let `zᵢ` be their residues. If
`zᵢ³⁸ = ζ^{uᵢ}` with `ζ = 4` the primitive cube root of unity of `𝔽₇` (`ζ` has order three:
`dvd_of_zeta`), then `ζ^{Σ uᵢwᵢ} = (∏ zᵢ^{wᵢ})³⁸ = 1`, so `u` annihilates `S` modulo three
(`perp_place`). Two places whose rows `u, v` have `ω(u, v) ≠ 0` contradict `Lag3.lag3`
(`mod9_obstruction`). In the paper's terms `ρ = 3u` is the discrete-log row modulo nine at a
residue point of degree three (`342 = 2 · 9 · 19`, `38 = 342/9`).
-/

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

open NahmDR.Strassmann NahmDR.Branch7 NahmDR.Ncap NahmDR.Kap14 NahmDR.Lag3

namespace NahmDR.Mod9

/-! ## Residues of integer powers of units -/

theorem rk_zpow {z : κ7} {c : C7} (h : RK z c) (hc : ‖c‖ = 1) (n : ℤ) :
    RK (z ^ n) (c ^ n) := by
  obtain ⟨k, rfl | rfl⟩ := Int.eq_nat_or_neg n
  · rw [zpow_natCast, zpow_natCast]
    exact h.pow k
  · rw [zpow_neg, zpow_neg, zpow_natCast, zpow_natCast]
    exact Sec16.T163.rk_inv (h.pow k) (by rw [norm_pow, hc, one_pow])

/-! ## The monomial of a relation vector -/

section Field

variable {F : Type*} [Field F]

/-- `U(w) = x^{w₁} y^{w₂} (1 − x)^{w₃} (1 − y)^{w₄}`. -/
def Umon (x y : F) (w : Fin 4 → ℤ) : F := x ^ w 0 * y ^ w 1 * (1 - x) ^ w 2 * (1 - y) ^ w 3

theorem pow_zpow_comm (a : F) (k : ℕ) (n : ℤ) : (a ^ n) ^ k = a ^ ((k : ℤ) * n) := by
  rw [← zpow_natCast, ← zpow_mul, mul_comm n]

/-- **`U(w)^m = 1`** for `w ∈ S`. -/
theorem umon_pow {m : ℕ} {α β δ : ℤ} {x y : F} (hx0 : x ≠ 0) (hy0 : y ≠ 0)
    (E1 : (1 - x) ^ m = x ^ α * y ^ β) (E2 : (1 - y) ^ m = x ^ β * y ^ δ)
    {w : Fin 4 → ℤ} (hw : InS m α β δ w) : Umon x y w ^ m = 1 := by
  obtain ⟨h1, h2⟩ := hw
  have k2 : ((1 - x) ^ w 2) ^ m = x ^ (α * w 2) * y ^ (β * w 2) := by
    rw [pow_zpow_comm, zpow_mul, zpow_natCast, E1, mul_zpow, ← zpow_mul, ← zpow_mul]
  have k3 : ((1 - y) ^ w 3) ^ m = x ^ (β * w 3) * y ^ (δ * w 3) := by
    rw [pow_zpow_comm, zpow_mul, zpow_natCast, E2, mul_zpow, ← zpow_mul, ← zpow_mul]
  have ex : x ^ ((m : ℤ) * w 0) * x ^ (α * w 2) * x ^ (β * w 3) = 1 := by
    rw [← zpow_add₀ hx0, ← zpow_add₀ hx0]
    have e : (m : ℤ) * w 0 + α * w 2 + β * w 3 = 0 := by linarith
    rw [e, zpow_zero]
  have ey : y ^ ((m : ℤ) * w 1) * y ^ (β * w 2) * y ^ (δ * w 3) = 1 := by
    rw [← zpow_add₀ hy0, ← zpow_add₀ hy0]
    have e : (m : ℤ) * w 1 + β * w 2 + δ * w 3 = 0 := by linarith
    rw [e, zpow_zero]
  rw [Umon, mul_pow, mul_pow, mul_pow, k2, k3, pow_zpow_comm, pow_zpow_comm]
  calc _ = (x ^ ((m : ℤ) * w 0) * x ^ (α * w 2) * x ^ (β * w 3)) *
        (y ^ ((m : ℤ) * w 1) * y ^ (β * w 2) * y ^ (δ * w 3)) := by
          first
            | ring
            | ac_rfl
    _ = 1 := by rw [ex, ey, one_mul]

end Field

/-- **A real root of unity is `±1`**: `u^m = 1` gives `u² = 1`. -/
theorem sq_eq_one {K : Type*} [Field K] (ρ : K →+* ℝ) {u : K} {m : ℕ} (hm : m ≠ 0)
    (h : u ^ m = 1) : u ^ 2 = 1 := by
  have h1 : ρ u ^ m = 1 := by rw [← map_pow, h, map_one]
  have h2 : |ρ u| = 1 := by
    have e := congrArg abs h1
    rw [abs_pow, abs_one] at e
    exact (pow_eq_one_iff_of_nonneg (abs_nonneg _) hm).mp e
  exact ρ.injective (by rw [map_pow, map_one, ← sq_abs, h2, one_pow])

/-! ## The cube root of unity of `𝔽₇` -/

theorem zeta_ne_zero : (φκ 4 : κ7) ≠ 0 := Sec16.T163.φκ_ne_zero (by decide)

theorem zeta_ne_one : (φκ 4 : κ7) ≠ 1 := by
  intro h
  have h' : φκ (4 : ZMod 7) = φκ 1 := by rw [h, map_one]
  exact absurd (ZMod.castHom_injective κ7 h') (by decide)

theorem zeta_sq_ne_one : (φκ 4 : κ7) * φκ 4 ≠ 1 := by
  intro h
  have h' : φκ (4 * 4 : ZMod 7) = φκ 1 := by rw [map_mul, h, map_one]
  exact absurd (ZMod.castHom_injective κ7 h') (by decide)

theorem zeta_cube : (φκ 4 : κ7) ^ (3 : ℤ) = 1 := by
  have h4 : (4 : ZMod 7) ^ 3 = 1 := by decide
  have e : (φκ 4 : κ7) ^ 3 = 1 := by rw [← map_pow, h4, map_one]
  show (φκ 4 : κ7) ^ ((3 : ℕ) : ℤ) = 1
  rw [zpow_natCast]
  exact e

/-- **`ζ` has order three.** -/
theorem dvd_of_zeta {k : ℤ} (h : (φκ 4 : κ7) ^ k = 1) : (3 : ℤ) ∣ k := by
  have hk : (φκ 4 : κ7) ^ (k % 3) = 1 := by
    have e : k = 3 * (k / 3) + k % 3 := (Int.ediv_add_emod k 3).symm
    rw [e, zpow_add₀ zeta_ne_zero, zpow_mul, zeta_cube, one_zpow, one_mul] at h
    exact h
  have h0 : 0 ≤ k % 3 := Int.emod_nonneg k (by norm_num)
  have h3 : k % 3 < 3 := Int.emod_lt_of_pos k (by norm_num)
  obtain ⟨r, hr⟩ : ∃ r, r = k % 3 := ⟨_, rfl⟩
  rw [← hr] at hk h0 h3
  interval_cases r
  · exact Int.dvd_of_emod_eq_zero hr.symm
  · rw [zpow_one] at hk
    exact absurd hk zeta_ne_one
  · rw [zpow_two] at hk
    exact absurd hk zeta_sq_ne_one

/-- `(z^n)³⁸ = ζ^{k n}` when `z³⁸ = ζ^k`. -/
theorem pow38_zpow {z : κ7} {k : ℕ} (hz : z ^ 38 = φκ 4 ^ k) (n : ℤ) :
    (z ^ n) ^ 38 = φκ 4 ^ ((k : ℤ) * n) := by
  rw [← zpow_natCast, ← zpow_mul, mul_comm n, zpow_mul, zpow_natCast, hz, ← zpow_natCast,
    ← zpow_mul]

/-- The row of a place, reduced modulo three. -/
def uvec (u0 u1 u2 u3 : ℕ) : Fin 4 → ZMod 3 := ![(u0 : ZMod 3), (u1 : ZMod 3), (u2 : ZMod 3),
  (u3 : ZMod 3)]

/-! ## One place -/

variable {K : Type*} [Field K] [CharZero K]

/-- **The row of a place annihilates `S` modulo three.** At an embedding `σ` where the letters
`x, y, 1 - x, 1 - y` are units with residues `z₀, …, z₃` and `zᵢ³⁸ = ζ^{uᵢ}`, every `w ∈ S`
has `Σ uᵢ wᵢ ≡ 0 (mod 3)`. -/
theorem perp_place (ρ : K →+* ℝ) {m : ℕ} {α β δ : ℤ} (hm : m ≠ 0) {x y : K} (hx0 : x ≠ 0)
    (hy0 : y ≠ 0) (E1 : (1 - x) ^ m = x ^ α * y ^ β) (E2 : (1 - y) ^ m = x ^ β * y ^ δ)
    (σ : K →ₐ[ℚ] PadicAlgCl 7) (hux : ‖emb σ x‖ = 1) (huy : ‖emb σ y‖ = 1)
    (hu1x : ‖emb σ (1 - x)‖ = 1) (hu1y : ‖emb σ (1 - y)‖ = 1) {z0 z1 z2 z3 : κ7}
    (r0 : RK z0 (emb σ x)) (r1 : RK z1 (emb σ y)) (r2 : RK z2 (emb σ (1 - x)))
    (r3 : RK z3 (emb σ (1 - y))) {u0 u1 u2 u3 : ℕ} (c0 : z0 ^ 38 = φκ 4 ^ u0)
    (c1 : z1 ^ 38 = φκ 4 ^ u1) (c2 : z2 ^ 38 = φκ 4 ^ u2) (c3 : z3 ^ 38 = φκ 4 ^ u3) :
    ∀ w : Fin 4 → ℤ, InS m α β δ w → dot (uvec u0 u1 u2 u3) (fun i => (w i : ZMod 3)) = 0 := by
  intro w hw
  have hU2 : Umon x y w ^ 2 = 1 := sq_eq_one ρ hm (umon_pow hx0 hy0 E1 E2 hw)
  have hσ : emb σ (Umon x y w) = emb σ x ^ w 0 * emb σ y ^ w 1 * emb σ (1 - x) ^ w 2 *
      emb σ (1 - y) ^ w 3 := by
    simp only [Umon, map_mul, map_zpow₀]
  have hR : RK (z0 ^ w 0 * z1 ^ w 1 * z2 ^ w 2 * z3 ^ w 3) (emb σ (Umon x y w)) := by
    rw [hσ]
    exact (((rk_zpow r0 hux _).mul (rk_zpow r1 huy _)).mul (rk_zpow r2 hu1x _)).mul
      (rk_zpow r3 hu1y _)
  have hR2 := hR.pow 2
  rw [← map_pow, hU2, map_one] at hR2
  have e2 : (z0 ^ w 0 * z1 ^ w 1 * z2 ^ w 2 * z3 ^ w 3) ^ 2 = 1 :=
    Sec16.T163.rk_unique hR2 RK.one
  have e38 : (z0 ^ w 0 * z1 ^ w 1 * z2 ^ w 2 * z3 ^ w 3) ^ 38 = 1 := by
    rw [show (38 : ℕ) = 2 * 19 from rfl, pow_mul, e2, one_pow]
  have e' : (φκ 4 : κ7) ^ ((u0 : ℤ) * w 0 + (u1 : ℤ) * w 1 + (u2 : ℤ) * w 2 +
      (u3 : ℤ) * w 3) = 1 := by
    rw [zpow_add₀ zeta_ne_zero, zpow_add₀ zeta_ne_zero, zpow_add₀ zeta_ne_zero,
      ← pow38_zpow c0, ← pow38_zpow c1, ← pow38_zpow c2, ← pow38_zpow c3, ← mul_pow,
      ← mul_pow, ← mul_pow, e38]
  have hd := dvd_of_zeta e'
  have hc : (((u0 : ℤ) * w 0 + (u1 : ℤ) * w 1 + (u2 : ℤ) * w 2 + (u3 : ℤ) * w 3 : ℤ) :
      ZMod 3) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).mpr (by exact_mod_cast hd)
  push_cast at hc
  exact hc

/-- **Lemma 12.4.** Two places with rows `u, v` and `ω(u, v) ≠ 0` cannot coexist. -/
theorem mod9_obstruction (ρ : K →+* ℝ) {m : ℕ} {α β δ : ℤ} (hm : m ≠ 0) {x y : K}
    (hx0 : x ≠ 0) (hy0 : y ≠ 0) (E1 : (1 - x) ^ m = x ^ α * y ^ β)
    (E2 : (1 - y) ^ m = x ^ β * y ^ δ)
    (σ τ : K →ₐ[ℚ] PadicAlgCl 7) (hux : ‖emb σ x‖ = 1) (huy : ‖emb σ y‖ = 1)
    (hu1x : ‖emb σ (1 - x)‖ = 1) (hu1y : ‖emb σ (1 - y)‖ = 1) (hvx : ‖emb τ x‖ = 1)
    (hvy : ‖emb τ y‖ = 1) (hv1x : ‖emb τ (1 - x)‖ = 1) (hv1y : ‖emb τ (1 - y)‖ = 1)
    {z0 z1 z2 z3 t0 t1 t2 t3 : κ7}
    (r0 : RK z0 (emb σ x)) (r1 : RK z1 (emb σ y)) (r2 : RK z2 (emb σ (1 - x)))
    (r3 : RK z3 (emb σ (1 - y))) (s0 : RK t0 (emb τ x)) (s1 : RK t1 (emb τ y))
    (s2 : RK t2 (emb τ (1 - x))) (s3 : RK t3 (emb τ (1 - y)))
    {u0 u1 u2 u3 v0 v1 v2 v3 : ℕ} (c0 : z0 ^ 38 = φκ 4 ^ u0) (c1 : z1 ^ 38 = φκ 4 ^ u1)
    (c2 : z2 ^ 38 = φκ 4 ^ u2) (c3 : z3 ^ 38 = φκ 4 ^ u3) (d0 : t0 ^ 38 = φκ 4 ^ v0)
    (d1 : t1 ^ 38 = φκ 4 ^ v1) (d2 : t2 ^ 38 = φκ 4 ^ v2) (d3 : t3 ^ 38 = φκ 4 ^ v3)
    (hom : om (uvec u0 u1 u2 u3) (uvec v0 v1 v2 v3) ≠ 0) : False := by
  have hm' : (m : ℤ) ≠ 0 := by exact_mod_cast hm
  exact hom (lag3 hm' _ _
    (perp_place ρ hm hx0 hy0 E1 E2 σ hux huy hu1x hu1y r0 r1 r2 r3 c0 c1 c2 c3)
    (perp_place ρ hm hx0 hy0 E1 E2 τ hvx hvy hv1x hv1y s0 s1 s2 s3 d0 d1 d2 d3))

end NahmDR.Mod9
