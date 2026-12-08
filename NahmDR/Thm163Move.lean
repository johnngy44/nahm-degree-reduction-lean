import NahmDR.Thm163Res
import NahmDR.T1
import NahmDR.Thm248

/-!
# Theorem 16.3: the moves `S`, `J`, `T₁` on a field datum

"A complete classification of modular Nahm sums of rank two" (arXiv:2611.12868), Section 16 and
Proposition 19.1. `KFacts a b d B C r x y va … vr` collects the hypotheses of Theorem 16.3 for
a point `(x, y)` of a field `K` and rational parameters `(a, b, d, B, C, r)` with residues
`(va, …, vr)` modulo `7`: the Nahm equations (with some denominator `m` prime to `7`),
`K = ℚ(x, y)`, `D ≠ 0`, `λ₁ = r`, `λ₂ = … = λ₅ = 0`, and the letters `x, 1 - x, y, 1 - y` and
the determinant units at every embedding of `K` into `ℚ̄₇`.

* `kfacts_swap` (`S`), `kfacts_refl` (`J`: `x ↦ 1/x`, `y ↦ 1/y`), `kfacts_t1` (`T₁`:
  `x ↦ 1/(1 - x)`, for `a ≢ 0`): the facts move with the residues as `mvS`, `mvJ`, `mvT`
  (`Thm163Res.lean`). The coefficients move by `lam_swap`, `lam_reflect`, `T1.lam_T1`; the
  exponents of `T₁` are those of `Ndc23.sol_T` (`nahm_T`).
* `kf_move`, `kf_word`: along a word of moves the facts hold at the image of the residues, in
  the same field `K`.
-/

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

open NahmDR.Strassmann NahmDR.Branch7 NahmDR.Ncap NahmDR.Kap14

namespace NahmDR.Sec16.T163

/-! ## Residues -/

theorem rk_unique {z z' : κ7} {c : C7} (h : RK z c) (h' : RK z' c) : z = z' := by
  have h2 := h.sub h'
  rw [sub_self] at h2
  exact sub_eq_zero.mp (h2.eq_zero_iff.mpr (by rw [norm_zero]; exact zero_lt_one))

theorem rk_norm_one {z : κ7} {c : C7} (h : RK z c) (hz : z ≠ 0) : ‖c‖ = 1 :=
  le_antisymm h.norm_le (not_lt.mp fun hl => hz (h.eq_zero_iff.mpr hl))

theorem rk_inv {z : κ7} {c : C7} (h : RK z c) (hc : ‖c‖ = 1) : RK z⁻¹ c⁻¹ := by
  have hc0 : c ≠ 0 := by
    intro h0
    rw [h0, norm_zero] at hc
    exact zero_ne_one hc
  have hi : ‖c⁻¹‖ ≤ 1 := by rw [norm_inv, hc, inv_one]
  have h1 := h.mul (Kap14.RK_res hi)
  rw [mul_inv_cancel₀ hc0] at h1
  have hz : z * Kap14.res c⁻¹ = 1 := rk_unique h1 RK.one
  have e : Kap14.res c⁻¹ = z⁻¹ := eq_inv_of_mul_eq_one_right hz
  rw [← e]
  exact Kap14.RK_res hi

theorem rk_recip {n : ℕ} (hn : Nat.Coprime 7 n) {k : ZMod 7} (hk : k * (n : ZMod 7) = 1) :
    RK (φκ k) (1 / (n : C7)) := by
  have h := rk_inv (RK.φnat n) (NahmDR.Branch7.C7.norm_natCast_eq_one hn)
  have e : (φκ (n : ZMod 7))⁻¹ = φκ k := by
    symm
    apply eq_inv_of_mul_eq_one_left
    rw [← map_mul, hk, map_one]
  rw [e, ← one_div] at h
  exact h

/-- `1/2 ≡ 4`. -/
theorem rk_half : RK (φκ 4) (1 / 2 : C7) := by
  have h := rk_recip (n := 2) (k := 4) (by decide) (by decide)
  rwa [Nat.cast_ofNat] at h

/-- `1/6 ≡ 6`. -/
theorem rk_sixth : RK (φκ 6) (1 / 6 : C7) := by
  have h := rk_recip (n := 6) (k := 6) (by decide) (by decide)
  rwa [Nat.cast_ofNat] at h

/-- `1/24 ≡ 5`. -/
theorem rk_24th : RK (φκ 5) (1 / 24 : C7) := by
  have h := rk_recip (n := 24) (k := 5) (by decide) (by decide)
  rwa [Nat.cast_ofNat] at h

/-- A value with residue `0` is small. -/
theorem rk_small {k : ZMod 7} {c : C7} (h : RK (φκ k) c) (hk : k = 0) : ‖c‖ < 1 := by
  rw [hk, map_zero] at h
  exact h.eq_zero_iff.mp rfl

/-- A value with the residue of a digit is close to it. -/
theorem rk_close {k : ZMod 7} {c : C7} (h : RK (φκ k) c) (n : ℕ) (hk : k = (n : ZMod 7)) :
    ‖c - (n : C7)‖ < 1 := by
  have h2 := h.sub (RK.φnat n)
  rw [← hk, sub_self] at h2
  exact h2.eq_zero_iff.mp rfl

theorem φκ_ne_zero {k : ZMod 7} (hk : k ≠ 0) : φκ k ≠ 0 := fun h =>
  hk ((ZMod.castHom_injective κ7) (h.trans (map_zero φκ).symm))

/-! ## Integers prime to `7` -/

theorem coprime_of_norm16 {n : ℕ} (h : ‖(n : C7)‖ = 1) : Nat.Coprime 7 n := by
  rw [Nat.Prime.coprime_iff_not_dvd (by norm_num : Nat.Prime 7)]
  intro hd
  have h1 := NahmDR.FlatExtra.norm_nat_dvd7 hd
  rw [h] at h1
  norm_num at h1

/-- The exponent `2α²m` of `T₁` (`Ndc23.cast_mT`). -/
theorem cast_mT16 (α : ℤ) (m : ℕ) : ((2 * (α * α).natAbs * m : ℕ) : ℤ) = α * (2 * α * m) := by
  rw [Nat.cast_mul, Nat.cast_mul, Int.natAbs_of_nonneg (mul_self_nonneg α)]
  first
    | (push_cast; ring)
    | push_cast

theorem cast_mT16C (α : ℤ) (m : ℕ) :
    ((2 * (α * α).natAbs * m : ℕ) : C7) = (α : C7) * (2 * α * m) := by
  have e : ((2 * (α * α).natAbs * m : ℕ) : C7) =
      (((2 * (α * α).natAbs * m : ℕ) : ℤ) : C7) := (Int.cast_natCast _).symm
  rw [e, cast_mT16]
  first
    | (push_cast; ring)
    | push_cast

theorem cast_mT16Q (α : ℤ) (m : ℕ) :
    ((2 * (α * α).natAbs * m : ℕ) : ℚ) = (α : ℚ) * (2 * α * m) := by
  have e : ((2 * (α * α).natAbs * m : ℕ) : ℚ) =
      (((2 * (α * α).natAbs * m : ℕ) : ℤ) : ℚ) := (Int.cast_natCast _).symm
  rw [e, cast_mT16]
  first
    | (push_cast; ring)
    | push_cast

/-! ## The facts of a datum -/

/-- **The hypotheses of Theorem 16.3** for rational parameters `(a, b, d, B, C, r)` with
residues `(va, vb, vd, vB, vC, vr)` modulo `7` and a point `(x, y)` of `K`. -/
structure KFacts {K : Type*} [Field K] [CharZero K] (a b d B C r : ℚ) (x y : K)
    (va vb vd vB vC vr : ZMod 7) : Prop where
  nahm : ∃ (m : ℕ) (α β δ : ℤ), Nat.Coprime 7 m ∧ a * m = α ∧ b * m = β ∧ d * m = δ ∧
    (1 - x) ^ m = x ^ α * y ^ β ∧ (1 - y) ^ m = x ^ β * y ^ δ
  hgen : Algebra.adjoin ℚ {x, y} = ⊤
  hx0 : x ≠ 0
  hy0 : y ≠ 0
  hx1 : x ≠ 1
  hy1 : y ≠ 1
  hD0 : hessDet (a : K) (b : K) (d : K) (x / (1 - x)) (y / (1 - y)) ≠ 0
  hl1 : lam (a : K) (b : K) (d : K) (B : K) (C : K) (x / (1 - x)) (y / (1 - y)) 1 = (r : K)
  hl : ∀ j ∈ [2, 3, 4, 5],
    lam (a : K) (b : K) (d : K) (B : K) (C : K) (x / (1 - x)) (y / (1 - y)) j = 0
  hU : ∀ σ : K →ₐ[ℚ] PadicAlgCl 7, ‖emb σ x‖ = 1 ∧ ‖emb σ (1 - x)‖ = 1 ∧ ‖emb σ y‖ = 1 ∧
    ‖emb σ (1 - y)‖ = 1
  hDu : ∀ σ : K →ₐ[ℚ] PadicAlgCl 7,
    ‖emb σ (hessDet (a : K) (b : K) (d : K) (x / (1 - x)) (y / (1 - y)))‖ = 1
  ra : RK (φκ va) (a : C7)
  rb : RK (φκ vb) (b : C7)
  rd : RK (φκ vd) (d : C7)
  rB : RK (φκ vB) (B : C7)
  rC : RK (φκ vC) (C : C7)
  rr : RK (φκ vr) (r : C7)

/-- The facts at the residues of a tuple. -/
abbrev KF {K : Type*} [Field K] [CharZero K] (a b d B C r : ℚ) (x y : K) (v : R6) : Prop :=
  KFacts a b d B C r x y v.1 v.2.1 v.2.2.1 v.2.2.2.1 v.2.2.2.2.1 v.2.2.2.2.2

variable {K : Type*} [Field K] [CharZero K]

/-! ## `S` -/

/-- **`S`**: the coordinates exchanged. -/
theorem kfacts_swap {a b d B C r : ℚ} {x y : K} {va vb vd vB vC vr : ZMod 7}
    (F : KFacts a b d B C r x y va vb vd vB vC vr) :
    KFacts d b a C B r y x vd vb va vC vB vr where
  nahm := by
    obtain ⟨m, α, β, δ, hm, ha, hb, hd, E1, E2⟩ := F.nahm
    exact ⟨m, δ, β, α, hm, hd, hb, ha, E2.trans (mul_comm _ _), E1.trans (mul_comm _ _)⟩
  hgen := by
    rw [Set.pair_comm]
    exact F.hgen
  hx0 := F.hy0
  hy0 := F.hx0
  hx1 := F.hy1
  hy1 := F.hx1
  hD0 := by
    rw [Asm24.hessDet_swap]
    exact F.hD0
  hl1 := by
    rw [lam_swap]
    exact F.hl1
  hl := fun j hj => by
    rw [lam_swap]
    exact F.hl j hj
  hU := fun σ => by
    obtain ⟨h1, h2, h3, h4⟩ := F.hU σ
    exact ⟨h3, h4, h1, h2⟩
  hDu := fun σ => by
    rw [Asm24.hessDet_swap]
    exact F.hDu σ
  ra := F.rd
  rb := F.rb
  rd := F.ra
  rB := F.rC
  rC := F.rB
  rr := F.rr

/-! ## `J` -/

/-- **`J`**: `x ↦ 1/x`, `y ↦ 1/y`; `(a, b, d) ↦ (1 - a, -b, 1 - d)`, `B ↦ 1/2 - B`,
`C ↦ 1/2 - C`, `r ↦ 1/6 - r` (Proposition 19.1), with the denominator `2m`. -/
theorem kfacts_refl [FiniteDimensional ℚ K] {a b d B C r : ℚ} {x y : K}
    {va vb vd vB vC vr : ZMod 7} (F : KFacts a b d B C r x y va vb vd vB vC vr) :
    KFacts (1 - a) (-b) (1 - d) (1 / 2 - B) (1 / 2 - C) (1 / 6 - r) x⁻¹ y⁻¹
      (1 - va) (-vb) (1 - vd) (4 - vB) (4 - vC) (6 - vr) := by
  have eX : x⁻¹ / (1 - x⁻¹) = -1 - x / (1 - x) := Asm24.refl_point F.hx0 F.hx1
  have eY : y⁻¹ / (1 - y⁻¹) = -1 - y / (1 - y) := Asm24.refl_point F.hy0 F.hy1
  have c1 : ((1 - a : ℚ) : K) = 1 - (a : K) := by rw [Rat.cast_sub, Rat.cast_one]
  have c2 : ((-b : ℚ) : K) = -(b : K) := Rat.cast_neg b
  have c3 : ((1 - d : ℚ) : K) = 1 - (d : K) := by rw [Rat.cast_sub, Rat.cast_one]
  have c4 : ((1 / 2 - B : ℚ) : K) = 1 / 2 - (B : K) := by
    rw [Rat.cast_sub, Rat.cast_div, Rat.cast_one, Rat.cast_ofNat]
  have c5 : ((1 / 2 - C : ℚ) : K) = 1 / 2 - (C : K) := by
    rw [Rat.cast_sub, Rat.cast_div, Rat.cast_one, Rat.cast_ofNat]
  have c6 : ((1 / 6 - r : ℚ) : K) = 1 / 6 - (r : K) := by
    rw [Rat.cast_sub, Rat.cast_div, Rat.cast_one, Rat.cast_ofNat]
  refine ⟨?_, Asm24.adjoin_inv F.hgen, inv_ne_zero F.hx0, inv_ne_zero F.hy0,
    fun h => F.hx1 (inv_eq_one.mp h), fun h => F.hy1 (inv_eq_one.mp h), ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- the Nahm equations of `J`
    obtain ⟨m, α, β, δ, hm, ha, hb, hd, E1, E2⟩ := F.nahm
    refine ⟨2 * m, 2 * ((m : ℤ) - α), -(2 * β), 2 * ((m : ℤ) - δ),
      Nat.Coprime.mul_right (by decide) hm, ?_, ?_, ?_, Asm24.nahm_reflect F.hx0 F.hy0 E1, ?_⟩
    · push_cast
      linear_combination (-2 : ℚ) * ha
    · push_cast
      linear_combination (-2 : ℚ) * hb
    · push_cast
      linear_combination (-2 : ℚ) * hd
    · have E2s : (1 - y) ^ m = y ^ δ * x ^ β := by
        rw [mul_comm]
        exact E2
      exact (Asm24.nahm_reflect F.hy0 F.hx0 E2s).trans (mul_comm _ _)
  · -- `D ≠ 0`
    rw [eX, eY, c1, c2, c3, Asm24.hessDet_reflect]
    exact F.hD0
  · -- `λ₁`
    rw [eX, eY, c1, c2, c3, c4, c5, c6, lam_reflect_one, F.hl1]
  · -- `λ₂, …, λ₅`
    intro j hj
    have hj1 : j ≠ 1 := by
      intro h
      rw [h] at hj
      exact absurd hj (by decide)
    rw [eX, eY, c1, c2, c3, c4, c5, lam_reflect_ne_one hj1, F.hl j hj, mul_zero]
  · -- the letters
    intro σ
    obtain ⟨h1, h2, h3, h4⟩ := F.hU σ
    have ex : (1 : K) - x⁻¹ = -((1 - x) * x⁻¹) := by
      rw [sub_mul, one_mul, mul_inv_cancel₀ F.hx0, neg_sub]
    have ey : (1 : K) - y⁻¹ = -((1 - y) * y⁻¹) := by
      rw [sub_mul, one_mul, mul_inv_cancel₀ F.hy0, neg_sub]
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [map_inv₀, norm_inv, h1, inv_one]
    · rw [ex, map_neg, norm_neg, map_mul, norm_mul, map_inv₀, norm_inv, h2, h1, inv_one,
        one_mul]
    · rw [map_inv₀, norm_inv, h3, inv_one]
    · rw [ey, map_neg, norm_neg, map_mul, norm_mul, map_inv₀, norm_inv, h4, h3, inv_one,
        one_mul]
  · -- the determinant
    intro σ
    rw [eX, eY, c1, c2, c3, Asm24.hessDet_reflect]
    exact F.hDu σ
  · rw [map_sub, map_one, Rat.cast_sub, Rat.cast_one]
    exact RK.one.sub F.ra
  · rw [map_neg, Rat.cast_neg]
    exact F.rb.neg
  · rw [map_sub, map_one, Rat.cast_sub, Rat.cast_one]
    exact RK.one.sub F.rd
  · rw [map_sub, Rat.cast_sub, Rat.cast_div, Rat.cast_one, Rat.cast_ofNat]
    exact rk_half.sub F.rB
  · rw [map_sub, Rat.cast_sub, Rat.cast_div, Rat.cast_one, Rat.cast_ofNat]
    exact rk_half.sub F.rC
  · rw [map_sub, Rat.cast_sub, Rat.cast_div, Rat.cast_one, Rat.cast_ofNat]
    exact rk_sixth.sub F.rr

/-! ## `T₁` -/

/-- **The Nahm equations under `T₁`** (`Ndc23.sol_T`, over any field). -/
theorem nahm_T {m : ℕ} {α β δ : ℤ} {x y : K} (hp : (1 : K) - x ≠ 0) (hr : y ≠ 0)
    (E1 : (1 - x) ^ m = x ^ α * y ^ β) (E2 : (1 - y) ^ m = x ^ β * y ^ δ) :
    (1 - (1 - x)⁻¹) ^ (2 * (α * α).natAbs * m) =
        (1 - x)⁻¹ ^ (2 * α * m * (α - m)) * y ^ (-(2 * α * m * β)) ∧
      (1 - y) ^ (2 * (α * α).natAbs * m) =
        (1 - x)⁻¹ ^ (-(2 * α * m * β)) * y ^ (2 * α * (α * δ - β ^ 2)) := by
  have hpJ : (1 - x) * (1 - x)⁻¹ = 1 := mul_inv_cancel₀ hp
  have e1x : 1 - (1 - x)⁻¹ = -(x * (1 - x)⁻¹) := by linear_combination -hpJ
  have key : x ^ α = (1 - x) ^ (m : ℤ) * y ^ (-β) := by
    rw [zpow_natCast, E1, zpow_neg, mul_assoc, mul_inv_cancel₀ (zpow_ne_zero β hr), mul_one]
  have hev : Even (2 * (α * α).natAbs * m) := ⟨(α * α).natAbs * m, by ring⟩
  refine ⟨?_, ?_⟩
  · rw [e1x, hev.neg_pow, ← zpow_natCast, cast_mT16, mul_zpow, zpow_mul, key, mul_zpow,
      ← zpow_mul, ← zpow_mul, inv_zpow', inv_zpow', mul_right_comm, ← zpow_add₀ hp]
    congr 2 <;> ring
  · have hm2 : ((2 * (α * α).natAbs * m : ℕ) : ℤ) = (m : ℤ) * (2 * α * α) := by
      rw [cast_mT16]
      ring
    rw [← zpow_natCast, hm2, zpow_mul, zpow_natCast, E2, mul_zpow, ← zpow_mul, ← zpow_mul,
      show β * (2 * α * α) = α * (2 * α * β) by ring, zpow_mul, key, mul_zpow, ← zpow_mul,
      ← zpow_mul, inv_zpow', mul_assoc, ← zpow_add₀ hr]
    congr 2 <;> ring

/-- `ℚ(1/(1 - x), y) = ℚ(x, y)`. -/
theorem adjoin_t1 [FiniteDimensional ℚ K] {x y : K} (hgen : Algebra.adjoin ℚ {x, y} = ⊤) :
    Algebra.adjoin ℚ {(1 - x)⁻¹, y} = ⊤ := by
  obtain ⟨A, hA⟩ : ∃ A : Subalgebra ℚ K, A = Algebra.adjoin ℚ {(1 - x)⁻¹, y} := ⟨_, rfl⟩
  rw [← hA]
  have hu : (1 - x)⁻¹ ∈ A := by
    rw [hA]
    exact Algebra.subset_adjoin (Set.mem_insert _ _)
  have hy : y ∈ A := by
    rw [hA]
    exact Algebra.subset_adjoin (Set.mem_insert_of_mem _ (Set.mem_singleton _))
  have h1 : (1 - x) ∈ A := by
    have h2 : ((1 - x)⁻¹)⁻¹ ∈ A :=
      A.inv_mem_of_algebraic (x := ⟨(1 - x)⁻¹, hu⟩) (IsAlgebraic.of_finite ℚ _)
    rw [inv_inv] at h2
    exact h2
  have hx : x ∈ A := by
    have e : x = 1 - (1 - x) := by ring
    rw [e]
    exact A.sub_mem A.one_mem h1
  rw [eq_top_iff, ← hgen]
  refine Algebra.adjoin_le ?_
  intro z hz
  rcases Set.mem_insert_iff.mp hz with h | h
  · rw [h]
    exact hx
  · rw [Set.mem_singleton_iff.mp h]
    exact hy

/-- **`T₁`** (for `a ≢ 0`): `x ↦ 1/(1 - x)`, `y ↦ y`; `a ↦ (a - 1)/a`, `b ↦ -b/a`,
`d ↦ (ad - b²)/a`, `B ↦ 1/2 - B/a`, `C ↦ C - bB/a`, `r ↦ r - B²/(2a) + 1/24`
(Proposition 19.1), with the denominator `2α²m`. -/
theorem kfacts_t1 [FiniteDimensional ℚ K] {a b d B C r : ℚ} {x y : K}
    {va vb vd vB vC vr : ZMod 7} (F : KFacts a b d B C r x y va vb vd vB vC vr) (hva : va ≠ 0) :
    KFacts ((a - 1) / a) (-b / a) ((a * d - b ^ 2) / a) (1 / 2 - B / a) (C - b * B / a)
      (r - B ^ 2 / (2 * a) + 1 / 24) (1 - x)⁻¹ y
      ((va - 1) * va⁻¹) (-vb * va⁻¹) ((va * vd - vb ^ 2) * va⁻¹) (4 - vB * va⁻¹)
      (vC - vb * vB * va⁻¹) (vr - 4 * vB ^ 2 * va⁻¹ + 5) := by
  -- `a` is a unit at `7`
  have haC : ‖(a : C7)‖ = 1 := rk_norm_one F.ra (φκ_ne_zero hva)
  have ha0 : a ≠ 0 := by
    rintro rfl
    rw [Rat.cast_zero, norm_zero] at haC
    exact zero_ne_one haC
  have haK : (a : K) ≠ 0 := Rat.cast_ne_zero.mpr ha0
  have rai : RK (φκ va)⁻¹ (a : C7)⁻¹ := rk_inv F.ra haC
  -- the moved point
  have h1x : (1 : K) - x ≠ 0 := sub_ne_zero.mpr F.hx1.symm
  have hX0 : x / (1 - x) ≠ 0 := div_ne_zero F.hx0 h1x
  have hpJ : (1 - x) * (1 - x)⁻¹ = 1 := mul_inv_cancel₀ h1x
  have hxx : x * x⁻¹ = 1 := mul_inv_cancel₀ F.hx0
  have e1x : 1 - (1 - x)⁻¹ = -(x * (1 - x)⁻¹) := by linear_combination -hpJ
  have hden : 1 - (1 - x)⁻¹ ≠ 0 := by
    rw [e1x]
    exact neg_ne_zero.mpr (mul_ne_zero F.hx0 (inv_ne_zero h1x))
  have eX : (1 - x)⁻¹ / (1 - (1 - x)⁻¹) = T1.tX (x / (1 - x)) := by
    have e2 : T1.tX (x / (1 - x)) = -x⁻¹ := by
      rw [T1.tX, inv_div, div_eq_mul_inv]
      linear_combination hxx
    rw [e2, div_eq_iff hden]
    linear_combination (-x⁻¹) * hpJ + (-(1 - x)⁻¹) * hxx
  -- the casts
  have c1 : (((a - 1) / a : ℚ) : K) = T1.ta (a : K) := by
    rw [T1.ta, Rat.cast_div, Rat.cast_sub, Rat.cast_one]
  have c2 : ((-b / a : ℚ) : K) = T1.tb (a : K) (b : K) := by
    rw [T1.tb, Rat.cast_div, Rat.cast_neg]
  have c3 : (((a * d - b ^ 2) / a : ℚ) : K) = T1.td (a : K) (b : K) (d : K) := by
    rw [T1.td, Rat.cast_div, Rat.cast_sub, Rat.cast_mul, Rat.cast_pow]
  have c4 : ((1 / 2 - B / a : ℚ) : K) = T1.tB (a : K) (B : K) := by
    rw [T1.tB, Rat.cast_sub, Rat.cast_div, Rat.cast_div, Rat.cast_one, Rat.cast_ofNat]
  have c5 : ((C - b * B / a : ℚ) : K) = T1.tC (a : K) (b : K) (B : K) (C : K) := by
    rw [T1.tC, Rat.cast_sub, Rat.cast_div, Rat.cast_mul]
  have c6 : ((r - B ^ 2 / (2 * a) + 1 / 24 : ℚ) : K) =
      (r : K) - (B : K) ^ 2 / (2 * (a : K)) + 1 / 24 := by
    first
      | (push_cast; ring)
      | push_cast
  refine ⟨?_, adjoin_t1 F.hgen, inv_ne_zero h1x, F.hy0,
    fun h => F.hx0 (sub_eq_self.mp (inv_eq_one.mp h)), F.hy1, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_⟩
  · -- the Nahm equations of `T₁`
    obtain ⟨m, α, β, δ, hm, ha, hb, hd, E1, E2⟩ := F.nahm
    have haC' : (a : C7) * m = α := by
      have h := congrArg (fun q : ℚ => (q : C7)) ha
      simp only [Rat.cast_mul, Rat.cast_natCast, Rat.cast_intCast] at h
      exact h
    have hα : ‖(α : C7)‖ = 1 := by
      rw [← haC', norm_mul, haC, NahmDR.Branch7.C7.norm_natCast_eq_one hm, one_mul]
    have n2 : ‖(2 : C7)‖ = 1 := by
      have h := NahmDR.Branch7.C7.norm_natCast_eq_one (N := 2) (by decide)
      rwa [Nat.cast_ofNat] at h
    have hm' : Nat.Coprime 7 (2 * (α * α).natAbs * m) := by
      apply coprime_of_norm16
      rw [cast_mT16C, norm_mul, norm_mul, norm_mul, hα, n2,
        NahmDR.Branch7.C7.norm_natCast_eq_one hm]
      norm_num
    have hai : a * a⁻¹ = 1 := mul_inv_cancel₀ ha0
    obtain ⟨N1, N2⟩ := nahm_T h1x F.hy0 E1 E2
    refine ⟨2 * (α * α).natAbs * m, 2 * α * m * (α - m), -(2 * α * m * β),
      2 * α * (α * δ - β ^ 2), hm', ?_, ?_, ?_, N1, N2⟩
    · rw [cast_mT16Q]
      push_cast
      rw [← ha]
      linear_combination (2 * (a - 1) * a * (m : ℚ) ^ 3) * hai
    · rw [cast_mT16Q]
      push_cast
      rw [← ha, ← hb]
      linear_combination (-2 * a * b * (m : ℚ) ^ 3) * hai
    · rw [cast_mT16Q]
      push_cast
      rw [← ha, ← hb, ← hd]
      linear_combination (2 * a * (m : ℚ) ^ 3 * (a * d - b ^ 2)) * hai
  · -- `D ≠ 0`
    rw [eX, c1, c2, c3]
    exact T1.hessDet_T1_ne haK hX0 F.hD0
  · -- `λ₁`
    rw [eX, c1, c2, c3, c4, c5, T1.lam_T1_one haK hX0 F.hD0, F.hl1, c6]
  · -- `λ₂, …, λ₅`
    intro j hj
    have hj' : 2 ≤ j ∧ j ≤ 5 := by
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hj
      omega
    rw [eX, c1, c2, c3, c4, c5, T1.lam_T1 haK hX0 F.hD0 hj'.1 hj'.2, F.hl j hj]
  · -- the letters
    intro σ
    obtain ⟨h1, h2, h3, h4⟩ := F.hU σ
    refine ⟨?_, ?_, h3, h4⟩
    · rw [map_inv₀, norm_inv, h2, inv_one]
    · rw [e1x, map_neg, norm_neg, map_mul, norm_mul, map_inv₀, norm_inv, h1, h2, inv_one,
        one_mul]
  · -- the determinant: `D' = -D/(aX)`
    intro σ
    obtain ⟨h1, h2, -, -⟩ := F.hU σ
    have nX : ‖emb σ (x / (1 - x))‖ = 1 := by rw [map_div₀, norm_div, h1, h2, div_one]
    have na : ‖emb σ (a : K)‖ = 1 := by
      rw [map_ratCast]
      exact haC
    rw [eX, c1, c2, c3, T1.hessDet_T1 haK hX0, map_mul, map_neg, map_mul, map_inv₀, map_inv₀,
      norm_mul, norm_neg, norm_mul, norm_inv, norm_inv, na, nX, inv_one, one_mul, one_mul]
    exact F.hDu σ
  · -- the residues
    have e : (((a - 1) / a : ℚ) : C7) = ((a : C7) - 1) * (a : C7)⁻¹ := by
      rw [Rat.cast_div, Rat.cast_sub, Rat.cast_one, div_eq_mul_inv]
    rw [e, map_mul, map_sub, map_one, map_inv₀]
    exact (F.ra.sub RK.one).mul rai
  · have e : ((-b / a : ℚ) : C7) = -(b : C7) * (a : C7)⁻¹ := by
      rw [Rat.cast_div, Rat.cast_neg, div_eq_mul_inv]
    rw [e, map_mul, map_neg, map_inv₀]
    exact F.rb.neg.mul rai
  · have e : (((a * d - b ^ 2) / a : ℚ) : C7) =
        ((a : C7) * (d : C7) - (b : C7) ^ 2) * (a : C7)⁻¹ := by
      rw [Rat.cast_div, Rat.cast_sub, Rat.cast_mul, Rat.cast_pow, div_eq_mul_inv]
    rw [e, map_mul, map_sub, map_mul, map_pow, map_inv₀]
    exact ((F.ra.mul F.rd).sub (F.rb.pow 2)).mul rai
  · have e : ((1 / 2 - B / a : ℚ) : C7) = 1 / 2 - (B : C7) * (a : C7)⁻¹ := by
      rw [Rat.cast_sub, Rat.cast_div, Rat.cast_div, Rat.cast_one, Rat.cast_ofNat,
        div_eq_mul_inv (B : C7)]
    rw [e, map_sub, map_mul, map_inv₀]
    exact rk_half.sub (F.rB.mul rai)
  · have e : ((C - b * B / a : ℚ) : C7) = (C : C7) - (b : C7) * (B : C7) * (a : C7)⁻¹ := by
      rw [Rat.cast_sub, Rat.cast_div, Rat.cast_mul, div_eq_mul_inv]
    rw [e, map_sub, map_mul, map_mul, map_inv₀]
    exact F.rC.sub ((F.rb.mul F.rB).mul rai)
  · have e : ((r - B ^ 2 / (2 * a) + 1 / 24 : ℚ) : C7) =
        (r : C7) - 1 / 2 * (B : C7) ^ 2 * (a : C7)⁻¹ + 1 / 24 := by
      push_cast
      ring
    rw [e, map_add, map_sub, map_mul, map_mul, map_pow, map_inv₀]
    exact (F.rr.sub ((rk_half.mul (F.rB.pow 2)).mul rai)).add rk_24th

/-! ## Words of moves -/

/-- **One move.** -/
theorem kf_move [FiniteDimensional ℚ K] {c : Char} {v v' : R6} (hv : mvOf c v = some v')
    {a b d B C r : ℚ} {x y : K} (F : KF a b d B C r x y v) :
    ∃ (a' b' d' B' C' r' : ℚ) (x' y' : K), KF a' b' d' B' C' r' x' y' v' := by
  by_cases hS : c = 'S'
  · rw [mvOf, if_pos hS, mvS, Option.some.injEq] at hv
    subst hv
    exact ⟨d, b, a, C, B, r, y, x, kfacts_swap F⟩
  by_cases hJ : c = 'J'
  · rw [mvOf, if_neg hS, if_pos hJ, mvJ, Option.some.injEq] at hv
    subst hv
    exact ⟨1 - a, -b, 1 - d, 1 / 2 - B, 1 / 2 - C, 1 / 6 - r, x⁻¹, y⁻¹, kfacts_refl F⟩
  by_cases hT : c = 'T'
  · rw [mvOf, if_neg hS, if_neg hJ, if_pos hT, mvT] at hv
    by_cases h0 : v.1 = 0
    · rw [if_pos h0] at hv
      cases hv
    · rw [if_neg h0, Option.some.injEq] at hv
      subst hv
      exact ⟨(a - 1) / a, -b / a, (a * d - b ^ 2) / a, 1 / 2 - B / a, C - b * B / a,
        r - B ^ 2 / (2 * a) + 1 / 24, (1 - x)⁻¹, y, kfacts_t1 F h0⟩
  · rw [mvOf, if_neg hS, if_neg hJ, if_neg hT] at hv
    cases hv

/-- **A word of moves.** -/
theorem kf_word [FiniteDimensional ℚ K] (w : List Char) :
    ∀ (v v' : R6), applyWordL w v = some v' →
      ∀ (a b d B C r : ℚ) (x y : K), KF a b d B C r x y v →
        ∃ (a' b' d' B' C' r' : ℚ) (x' y' : K), KF a' b' d' B' C' r' x' y' v' := by
  induction w with
  | nil =>
    intro v v' h a b d B C r x y F
    simp only [applyWordL, Option.some.injEq] at h
    subst h
    exact ⟨a, b, d, B, C, r, x, y, F⟩
  | cons c w ih =>
    intro v v' h a b d B C r x y F
    obtain ⟨u, hc, h2⟩ : ∃ u, mvOf c v = some u ∧ applyWordL w u = some v' := by
      cases hc : mvOf c v with
      | none => simp [applyWordL, hc] at h
      | some u => exact ⟨u, rfl, by simpa [applyWordL, hc] using h⟩
    obtain ⟨a1, b1, d1, B1, C1, r1, x1, y1, F1⟩ := kf_move hc F
    exact ih u v' h2 a1 b1 d1 B1 C1 r1 x1 y1 F1

end NahmDR.Sec16.T163
