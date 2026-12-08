import NahmDR.Lemma238
import NahmDR.Thm163Move
import NahmDR.BP24Fld

/-!
# Canonical shift poles: the determinant-unit bound (Proposition 11.4)

"A complete classification of modular Nahm sums of rank two" (arXiv:2611.12868), Proposition 11.4:
for the canonical matrix `(1, b; b, d)` (`b = -h`, `d = τ`) with `b ≢ 0`, `(b, d) ≢ (-1, 1)`, a
rational shift pole and `λ₁ = r`, `λ₂ = … = λ₅ = 0`, at most one embedding of `K = ℚ(x, y)` into
`ℚ̄₇` has `x, 1 - x, y, 1 - y` and `D` units. The paper proves this by a census of the canonical
unit chart. Here every residue is moved to a census that is already proved:

* 22 residues: the reflection `J` (`ucount_J`) or `T₁` (`ucount_T`, for `(b, d) ≡ (2, 4), (3, 2),
  (4, 2), (5, 4)`) gives a regular residue with `a = 0`, and Lemma 22.3
  (`Lemma223.det_unit_embeddings_le_one`) applies to the moved datum, at the same embeddings;
* the other 19 residues lie in the set `M` of Section 23.7, and the census of Lemma 23.8 applies
  (`ucount_M`). Its exact finite families are excluded at the real point (`exact_noneC`): the sum
  curve by `0 < x < 1`, `y < 1`; the dual-sum curve by `h ≠ 1` (on it `y = -X`, and the Nahm
  equations force `X = 1`, `y = -1`, then `h = 1`); the product curve by `b ≢ 0` and the global
  hypothesis `x + y = 1 → τ - h² ≠ -1`.

`route3` (by the check `route3OK`) shows that the three routes cover the 41 residues.
-/

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option synthInstance.maxHeartbeats 200000

open NahmDR.Strassmann NahmDR.Branch7 NahmDR.Ncap NahmDR.Lemma223

namespace NahmDR.CanU

/-! ## Congruences -/

theorem nlt_sub {a b : C7} (ha : ‖a‖ < 1) (hb : ‖b‖ < 1) : ‖a - b‖ < 1 := by
  rw [sub_eq_add_neg]
  exact FlatExtra.nlt_add ha (by rwa [norm_neg])

/-- `-q ≡ n'` from `q ≡ n` and `n + n' ≡ 0`. -/
theorem cg_negq {q : ℚ} {n n' : ℕ} (h : ‖(q : C7) - (n : C7)‖ < 1) (hn : (n + n') % 7 = 0 % 7) :
    ‖((-q : ℚ) : C7) - (n' : C7)‖ < 1 := by
  have h2 := cg_nat hn
  have e : ((-q : ℚ) : C7) - (n' : C7) =
      -((q : C7) - (n : C7)) - (((n + n' : ℕ) : C7) - ((0 : ℕ) : C7)) := by
    push_cast
    ring
  rw [e]
  exact nlt_sub (by rwa [norm_neg]) h2

/-- `1 - q ≡ n'` from `q ≡ n` and `n + n' ≡ 1`. -/
theorem cg_oneSub {q : ℚ} {n n' : ℕ} (h : ‖(q : C7) - (n : C7)‖ < 1)
    (hn : (n + n') % 7 = 1 % 7) : ‖((1 - q : ℚ) : C7) - (n' : C7)‖ < 1 := by
  have h2 := cg_nat hn
  have e : ((1 - q : ℚ) : C7) - (n' : C7) =
      -((q : C7) - (n : C7)) - (((n + n' : ℕ) : C7) - ((1 : ℕ) : C7)) := by
    push_cast
    ring
  rw [e]
  exact nlt_sub (by rwa [norm_neg]) h2

/-- `q - r² ≡ n'` from `q ≡ n`, `r ≡ k` and `n' + k² ≡ n`. -/
theorem cg_subsq {q r : ℚ} {n k n' : ℕ} (hq : ‖(q : C7) - (n : C7)‖ < 1)
    (hr : ‖(r : C7) - (k : C7)‖ < 1) (hn : (n' + k * k) % 7 = n % 7) :
    ‖((q - r ^ 2 : ℚ) : C7) - (n' : C7)‖ < 1 := by
  have h2 := cg_nat hn
  have ir : ‖(r : C7)‖ ≤ 1 := Cen22.int_of_cong hr
  have irk : ‖(r : C7) + (k : C7)‖ ≤ 1 := FlatExtra.nle_add ir (TPoint.norm_nat_le_one k)
  have hprod : ‖((r : C7) - (k : C7)) * ((r : C7) + (k : C7))‖ < 1 := by
    rw [norm_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_right (norm_nonneg _) irk) hr
  have e : ((q - r ^ 2 : ℚ) : C7) - (n' : C7) =
      (((q : C7) - (n : C7)) - ((r : C7) - (k : C7)) * ((r : C7) + (k : C7))) -
        (((n' + k * k : ℕ) : C7) - (n : C7)) := by
    push_cast
    ring
  rw [e]
  exact nlt_sub (nlt_sub hq hprod) h2

/-- A residue `≢ 0` is a unit, so the rational is not zero. -/
theorem ne_zero_of_cg {q : ℚ} {n : ℕ} (hn : n < 7) (hn0 : n ≠ 0)
    (h : ‖(q : C7) - (n : C7)‖ < 1) : q ≠ 0 := by
  intro hq
  have hc : Nat.Coprime 7 n :=
    (Nat.Prime.coprime_iff_not_dvd (by norm_num)).mpr fun hd =>
      hn0 (Nat.eq_zero_of_dvd_of_lt hd hn)
  rw [hq, Rat.cast_zero, zero_sub, norm_neg, C7.norm_natCast_eq_one hc] at h
  exact lt_irrefl _ h

/-! ## Counting embeddings -/

variable {K : Type*} [Field K] [CharZero K]

/-- A subset of a set of at most one embedding. -/
theorem card_le_one_of_imp {P Q : (K →ₐ[ℚ] PadicAlgCl 7) → Prop} [Fintype (K →ₐ[ℚ] PadicAlgCl 7)]
    [DecidablePred P] [DecidablePred Q] (h : ∀ σ, Q σ → P σ)
    (hP : (Finset.univ.filter P).card ≤ 1) : (Finset.univ.filter Q).card ≤ 1 := by
  rw [Finset.card_le_one] at hP ⊢
  intro σ hσ τ hτ
  exact hP σ (Finset.mem_filter.mpr ⟨Finset.mem_univ σ, h σ (Finset.mem_filter.mp hσ).2⟩) τ
    (Finset.mem_filter.mpr ⟨Finset.mem_univ τ, h τ (Finset.mem_filter.mp hτ).2⟩)

/-- The letters of `1/x`. -/
theorem inv_letters {x : K} (hx0 : x ≠ 0) (σ : K →ₐ[ℚ] PadicAlgCl 7) (h1 : ‖emb σ x‖ = 1)
    (h2 : ‖emb σ (1 - x)‖ = 1) : ‖emb σ x⁻¹‖ = 1 ∧ ‖emb σ (1 - x⁻¹)‖ = 1 := by
  have e : 1 - x⁻¹ = -((1 - x) * x⁻¹) := by
    rw [sub_mul, one_mul, mul_inv_cancel₀ hx0, neg_sub]
  refine ⟨?_, ?_⟩
  · rw [map_inv₀, norm_inv, h1, inv_one]
  · rw [e, map_neg, norm_neg, map_mul, norm_mul, map_inv₀, norm_inv, h1, h2, inv_one, mul_one]

/-- `x²` and `(xⁿ)²`. -/
theorem zpow_sq_comm (a : K) (n : ℤ) : (a ^ n) ^ 2 = (a ^ 2) ^ n := by
  rw [← zpow_natCast (a ^ n) 2, ← zpow_mul, ← zpow_natCast a 2, ← zpow_mul, mul_comm]

/-! ## The exact families at the real point -/

set_option maxHeartbeats 1000000 in
/-- **No place on an exact curve** for a canonical datum: the sum curve (`xy = 1`) is excluded by
`0 < x < 1`, `y < 1` at a real embedding; the dual-sum curve (`(1 - x)(1 - y) = 1`) by `b ≠ -1`;
the product curve (`x + y = 1`) by `b ≠ 0` and `x + y = 1 → d - b² ≠ -1`. -/
theorem exact_noneC {m : ℕ} {ea eb ed : ℤ} (hm0 : m ≠ 0) (bq dq : ℚ) (hea : (1 : ℚ) * m = ea)
    (heb : bq * m = eb) (hed : dq * m = ed) (hb0 : bq ≠ 0) {x y : K} (hx0 : x ≠ 0)
    (hy0 : y ≠ 0) (hx1 : x ≠ 1) (hy1 : y ≠ 1) (E1 : (1 - x) ^ m = x ^ ea * y ^ eb)
    (E2 : (1 - y) ^ m = x ^ eb * y ^ ed) (ρ : K →+* ℝ) (hρx : 0 < ρ x ∧ ρ x < 1)
    (hρy : ρ y < 1) (hbm1 : bq ≠ -1) (hprod : x + y = 1 → dq - bq ^ 2 ≠ -1)
    (σ : K →ₐ[ℚ] PadicAlgCl 7)
    (hex : Lemma238.ExactCurve ((1 : ℚ) : C7) (bq : C7) (dq : C7) (emb σ (x / (1 - x)))
      (emb σ (y / (1 - y)))) : False := by
  have h1x : (1 : K) - x ≠ 0 := sub_ne_zero.mpr hx1.symm
  have h1y : (1 : K) - y ≠ 0 := sub_ne_zero.mpr hy1.symm
  have hX : x / (1 - x) * (1 - x) = x := div_mul_cancel₀ x h1x
  have hY : y / (1 - y) * (1 - y) = y := div_mul_cancel₀ y h1y
  have hX0 : x / (1 - x) ≠ 0 := div_ne_zero hx0 h1x
  have hem : ea = (m : ℤ) := by
    have h : ((ea : ℤ) : ℚ) = ((m : ℤ) : ℚ) := by
      push_cast
      linarith
    exact_mod_cast h
  have hδ : (m : ℤ) + eb ≠ 0 := by
    intro h0
    have h0' : (m : ℚ) + (eb : ℚ) = 0 := by exact_mod_cast h0
    have hm0' : (m : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hm0
    apply hbm1
    have h3 : (bq + 1) * (m : ℚ) = 0 := by linear_combination heb + h0'
    exact eq_neg_of_add_eq_zero_left ((mul_eq_zero.mp h3).resolve_right hm0')
  unfold Lemma238.ExactCurve at hex
  rcases hex with h | h | ⟨h, h2⟩
  · -- the sum curve: `xy = 1`
    have e : emb σ (y / (1 - y) + 1 + x / (1 - x)) = 0 := by
      rw [map_add, map_add, map_one]
      exact h
    have e2 : y / (1 - y) + 1 + x / (1 - x) = 0 := (map_eq_zero (emb σ)).mp e
    have e3 : (y / (1 - y) + 1 + x / (1 - x)) * ((1 - x) * (1 - y)) = 1 - x * y := by
      linear_combination (1 - x) * hY + (1 - y) * hX
    rw [e2, zero_mul] at e3
    have hxy : x * y = 1 := by linear_combination e3
    have hr : ρ x * ρ y = 1 := by rw [← map_mul, hxy, map_one]
    nlinarith [mul_pos hρx.1 (sub_pos.mpr hρy), hρx.2]
  · -- the dual-sum curve: `(1 - x)(1 - y) = 1`, so `y = -X`
    have e : emb σ ((1 + x / (1 - x)) * (1 + y / (1 - y))) = emb σ 1 := by
      rw [map_mul, map_add, map_add, map_one]
      exact h
    have e2 : (1 + x / (1 - x)) * (1 + y / (1 - y)) = 1 := (emb σ).injective e
    have e3 : (1 + x / (1 - x)) * (1 + y / (1 - y)) * ((1 - x) * (1 - y)) = 1 := by
      linear_combination ((1 - y) + y / (1 - y) * (1 - y)) * hX + hY
    rw [e2, one_mul] at e3
    have hyX : y + x / (1 - x) = 0 := by
      have e4 : (y + x / (1 - x)) * (1 - x) = 0 := by linear_combination hX - e3
      rcases mul_eq_zero.mp e4 with h0 | h0
      · exact h0
      · exact absurd h0 h1x
    have hyv : y = -(x / (1 - x)) := by linear_combination hyX
    -- `Xᵐ yᵇ = 1`
    have key1 : (x / (1 - x)) ^ m * y ^ eb = 1 := by
      have hE := E1
      rw [hem, zpow_natCast] at hE
      have e6 : x ^ m = (x / (1 - x)) ^ m * (1 - x) ^ m := by rw [← mul_pow, hX]
      rw [e6] at hE
      apply mul_right_cancel₀ (pow_ne_zero m h1x)
      linear_combination (-1 : K) * hE
    -- `(X²)^(m + b) = 1`
    have key2 : ((x / (1 - x)) ^ 2) ^ ((m : ℤ) + eb) = 1 := by
      have h2' : ((x / (1 - x)) ^ m * y ^ eb) ^ 2 = 1 := by rw [key1, one_pow]
      have hyy : y ^ 2 = (x / (1 - x)) ^ 2 := by
        rw [hyv]
        ring
      have hx2 : ((x / (1 - x)) ^ 2) ^ m = ((x / (1 - x)) ^ m) ^ 2 := by
        rw [← pow_mul, ← pow_mul, mul_comm]
      rw [zpow_add₀ (pow_ne_zero 2 hX0), zpow_natCast, hx2, ← hyy, ← zpow_sq_comm, ← mul_pow]
      exact h2'
    rcases BP.pm_one_of_zpow ρ hδ key2 with hX2 | hX2
    · -- `X = 1`, so `x = 1/2`, `y = -1`
      have hX1v : x / (1 - x) = 1 := by
        have h7 : (x / (1 - x) - 1) * (x / (1 - x) + 1) = 0 := by linear_combination hX2
        rcases mul_eq_zero.mp h7 with h8 | h8
        · linear_combination h8
        · exfalso
          have h9 : x / (1 - x) = -1 := by linear_combination h8
          rw [h9] at hX
          have h10 : (-1 : K) = 0 := by linear_combination hX
          norm_num at h10
      have hxv : x = 2⁻¹ := by
        have h11 := hX
        rw [hX1v] at h11
        linear_combination (-1 / 2 : K) * h11
      have hyv' : y = -1 := by
        rw [hyv, hX1v]
      -- the second equation: `2^(m + b) = (-1)^d`
      have E2v : (2 : K) ^ m = (2⁻¹ : K) ^ eb * (-1 : K) ^ ed := by
        have h12 := E2
        rw [hxv, hyv'] at h12
        have e1 : (1 : K) - -1 = 2 := by norm_num
        rw [e1] at h12
        exact h12
      have h2eb : (2 : K) ^ eb ≠ 0 := zpow_ne_zero eb two_ne_zero
      have h5 : (2 : K) ^ ((m : ℤ) + eb) = (-1 : K) ^ ed := by
        rw [zpow_add₀ two_ne_zero, zpow_natCast, E2v, inv_zpow,
          mul_comm ((2 : K) ^ eb)⁻¹ ((-1 : K) ^ ed), mul_assoc, inv_mul_cancel₀ h2eb, mul_one]
      have h6 : ((2 : K) ^ 2) ^ ((m : ℤ) + eb) = 1 := by
        rw [← zpow_sq_comm, h5, zpow_sq_comm, neg_one_sq, one_zpow]
      rcases BP.pm_one_of_zpow ρ hδ h6 with h13 | h13
      · norm_num at h13
      · norm_num at h13
    · -- `X² = -1` is impossible at a real embedding
      have h14 : ρ ((x / (1 - x)) ^ 2) = ρ (-1) := by rw [hX2]
      rw [map_pow, map_neg, map_one] at h14
      nlinarith [sq_nonneg (ρ (x / (1 - x)))]
  · -- the product curve: `x + y = 1`
    have e : emb σ (x / (1 - x) * (y / (1 - y))) = emb σ 1 := by
      rw [map_mul, map_one]
      exact h
    have e2 : x / (1 - x) * (y / (1 - y)) = 1 := (emb σ).injective e
    have e3 : x / (1 - x) * (y / (1 - y)) * ((1 - x) * (1 - y)) = x * y := by
      linear_combination (y / (1 - y) * (1 - y)) * hX + x * hY
    rw [e2, one_mul] at e3
    have hs : x + y = 1 := by linear_combination -e3
    rcases h2 with hΔ' | ⟨hb, hd⟩
    · apply hprod hs
      have hc : ((dq - bq ^ 2 : ℚ) : C7) = ((-1 : ℚ) : C7) := by
        rw [Rat.cast_one, one_mul] at hΔ'
        push_cast
        exact hΔ'
      exact Rat.cast_injective hc
    · apply hb0
      have hc : (bq : C7) = ((0 : ℚ) : C7) := by
        rw [hb, Rat.cast_one, Rat.cast_zero, sub_self]
      exact Rat.cast_injective hc

variable [FiniteDimensional ℚ K]

/-! ## The three routes -/

set_option maxHeartbeats 1000000 in
/-- **The route `M`** (19 residues): Lemma 23.8 at the canonical datum, its exact families
excluded by `exact_noneC`. -/
theorem ucount_M {m : ℕ} {ea eb ed : ℤ} (hm : Nat.Coprime 7 m) (bq dq Bq Cq rq : ℚ)
    (hea : (1 : ℚ) * m = ea) (heb : bq * m = eb) (hed : dq * m = ed) {b0 d0 : ℕ}
    (hb0 : b0 < 7) (hd0 : d0 < 7) (cb : ‖(bq : C7) - (b0 : C7)‖ < 1)
    (cd : ‖(dq : C7) - (d0 : C7)‖ < 1) (hb0z : b0 ≠ 0) (hM : Cen23.inM 1 b0 d0 = true)
    (hpole : 7 ≤ max ‖(Bq : C7)‖ ‖(Cq : C7)‖) {x y : K}
    (hgen : Algebra.adjoin ℚ {x, y} = ⊤) (hx0 : x ≠ 0) (hy0 : y ≠ 0) (hx1 : x ≠ 1)
    (hy1 : y ≠ 1) (E1 : (1 - x) ^ m = x ^ ea * y ^ eb) (E2 : (1 - y) ^ m = x ^ eb * y ^ ed)
    (hl1 : lam ((1 : ℚ) : K) (bq : K) (dq : K) (Bq : K) (Cq : K) (x / (1 - x)) (y / (1 - y)) 1 =
      (rq : K))
    (hl : ∀ j ∈ [2, 3, 4, 5],
      lam ((1 : ℚ) : K) (bq : K) (dq : K) (Bq : K) (Cq : K) (x / (1 - x)) (y / (1 - y)) j = 0)
    (ρ : K →+* ℝ) (hρx : 0 < ρ x ∧ ρ x < 1) (hρy : ρ y < 1) (hbm1 : bq ≠ -1)
    (hprod : x + y = 1 → dq - bq ^ 2 ≠ -1) :
    (Finset.univ.filter fun σ : K →ₐ[ℚ] PadicAlgCl 7 => ‖emb σ x‖ = 1 ∧
      ‖emb σ (1 - x)‖ = 1 ∧ ‖emb σ y‖ = 1 ∧ ‖emb σ (1 - y)‖ = 1 ∧
      ‖emb σ (hessDet ((1 : ℚ) : K) (bq : K) (dq : K) (x / (1 - x)) (y / (1 - y)))‖ = 1).card ≤
      1 := by
  classical
  have hm0 : m ≠ 0 := by
    intro h0
    rw [h0] at hm
    exact absurd hm (by decide)
  have hbq0 : bq ≠ 0 := ne_zero_of_cg hb0 hb0z cb
  have ca : ‖((1 : ℚ) : C7) - ((1 : ℕ) : C7)‖ < 1 := by
    rw [Rat.cast_one, Nat.cast_one, sub_self, norm_zero]
    exact zero_lt_one
  refine Unit22.unit_embeddings_le_one hm 1 bq dq hea heb hed hgen hx1 hy1 E1 E2 ?_
  intro σ σ' hσ hσ'
  rcases Lemma238.place_pair23 (isRat_rat 1) (isRat_rat bq) (isRat_rat dq) (isRat_rat Bq)
      (isRat_rat Cq) (isRat_rat rq) (a0 := 1) (by norm_num) hb0 hd0 ca cb cd hM hpole
      (place_of 1 bq dq Bq Cq rq hx1 hy1 hl1 hl σ hσ)
      (place_of 1 bq dq Bq Cq rq hx1 hy1 hl1 hl σ' hσ') with hag | hex
  · exact hag
  · exact (exact_noneC hm0 bq dq hea heb hed hbq0 hx0 hy0 hx1 hy1 E1 E2 ρ hρx hρy hbm1 hprod σ
      hex).elim

set_option maxHeartbeats 2000000 in
/-- **The route `J`**: the reflection gives `(0, -b; -b, 1 - d)` at `(1/x, 1/y)`, with a regular
residue; Lemma 22.3 applies to it, at the same embeddings. -/
theorem ucount_J {m : ℕ} {ea eb ed : ℤ} (hm : Nat.Coprime 7 m) (bq dq Bq Cq rq : ℚ)
    (hea : (1 : ℚ) * m = ea) (heb : bq * m = eb) (hed : dq * m = ed) {b0 d0 : ℕ}
    (cb : ‖(bq : C7) - (b0 : C7)‖ < 1) (cd : ‖(dq : C7) - (d0 : C7)‖ < 1)
    (hJ : Cen22.regular ((0 : ℕ) : ZMod 7) (((7 - b0) % 7 : ℕ) : ZMod 7)
      (((8 - d0) % 7 : ℕ) : ZMod 7) = true)
    (hJb : (b0 + (7 - b0) % 7) % 7 = 0 % 7) (hJd : (d0 + (8 - d0) % 7) % 7 = 1 % 7)
    (hpole : 7 ≤ max ‖(Bq : C7)‖ ‖(Cq : C7)‖) {x y : K}
    (hgen : Algebra.adjoin ℚ {x, y} = ⊤) (hx0 : x ≠ 0) (hy0 : y ≠ 0) (hx1 : x ≠ 1)
    (hy1 : y ≠ 1) (E1 : (1 - x) ^ m = x ^ ea * y ^ eb) (E2 : (1 - y) ^ m = x ^ eb * y ^ ed)
    (hl1 : lam ((1 : ℚ) : K) (bq : K) (dq : K) (Bq : K) (Cq : K) (x / (1 - x)) (y / (1 - y)) 1 =
      (rq : K))
    (hl : ∀ j ∈ [2, 3, 4, 5],
      lam ((1 : ℚ) : K) (bq : K) (dq : K) (Bq : K) (Cq : K) (x / (1 - x)) (y / (1 - y)) j = 0) :
    (Finset.univ.filter fun σ : K →ₐ[ℚ] PadicAlgCl 7 => ‖emb σ x‖ = 1 ∧
      ‖emb σ (1 - x)‖ = 1 ∧ ‖emb σ y‖ = 1 ∧ ‖emb σ (1 - y)‖ = 1 ∧
      ‖emb σ (hessDet ((1 : ℚ) : K) (bq : K) (dq : K) (x / (1 - x)) (y / (1 - y)))‖ = 1).card ≤
      1 := by
  classical
  have hxi1 : x⁻¹ ≠ 1 := fun h => hx1 (inv_eq_one.mp h)
  have hyi1 : y⁻¹ ≠ 1 := fun h => hy1 (inv_eq_one.mp h)
  have eX : x⁻¹ / (1 - x⁻¹) = -1 - x / (1 - x) := Asm24.refl_point hx0 hx1
  have eY : y⁻¹ / (1 - y⁻¹) = -1 - y / (1 - y) := Asm24.refl_point hy0 hy1
  -- the reflected matrix and its Nahm equations, with the denominator `2m`
  have hm' : Nat.Coprime 7 (2 * m) := Nat.Coprime.mul_right (by decide) hm
  have hea' : (1 - 1 : ℚ) * ((2 * m : ℕ) : ℚ) = ((2 * ((m : ℤ) - ea) : ℤ) : ℚ) := by
    push_cast
    linear_combination (-2 : ℚ) * hea
  have heb' : (-bq) * ((2 * m : ℕ) : ℚ) = ((-(2 * eb) : ℤ) : ℚ) := by
    push_cast
    linear_combination (-2 : ℚ) * heb
  have hed' : (1 - dq) * ((2 * m : ℕ) : ℚ) = ((2 * ((m : ℤ) - ed) : ℤ) : ℚ) := by
    push_cast
    linear_combination (-2 : ℚ) * hed
  have E1' : (1 - x⁻¹) ^ (2 * m) = x⁻¹ ^ (2 * ((m : ℤ) - ea)) * y⁻¹ ^ (-(2 * eb)) :=
    Asm24.nahm_reflect hx0 hy0 E1
  have E2' : (1 - y⁻¹) ^ (2 * m) = x⁻¹ ^ (-(2 * eb)) * y⁻¹ ^ (2 * ((m : ℤ) - ed)) := by
    have E2s : (1 - y) ^ m = y ^ ed * x ^ eb := by
      rw [mul_comm]
      exact E2
    exact (Asm24.nahm_reflect hy0 hx0 E2s).trans (mul_comm _ _)
  -- the casts
  have c1 : ((1 - 1 : ℚ) : K) = 1 - ((1 : ℚ) : K) := by rw [Rat.cast_sub, Rat.cast_one]
  have c2 : ((-bq : ℚ) : K) = -(bq : K) := Rat.cast_neg bq
  have c3 : ((1 - dq : ℚ) : K) = 1 - (dq : K) := by rw [Rat.cast_sub, Rat.cast_one]
  have c4 : ((1 / 2 - Bq : ℚ) : K) = 1 / 2 - (Bq : K) := by
    rw [Rat.cast_sub, Rat.cast_div, Rat.cast_one, Rat.cast_ofNat]
  have c5 : ((1 / 2 - Cq : ℚ) : K) = 1 / 2 - (Cq : K) := by
    rw [Rat.cast_sub, Rat.cast_div, Rat.cast_one, Rat.cast_ofNat]
  have c6 : ((1 / 6 - rq : ℚ) : K) = 1 / 6 - (rq : K) := by
    rw [Rat.cast_sub, Rat.cast_div, Rat.cast_one, Rat.cast_ofNat]
  -- the coefficients
  have hl1' : lam ((1 - 1 : ℚ) : K) ((-bq : ℚ) : K) ((1 - dq : ℚ) : K) ((1 / 2 - Bq : ℚ) : K)
      ((1 / 2 - Cq : ℚ) : K) (x⁻¹ / (1 - x⁻¹)) (y⁻¹ / (1 - y⁻¹)) 1 = ((1 / 6 - rq : ℚ) : K) := by
    rw [eX, eY, c1, c2, c3, c4, c5, c6, lam_reflect_one, hl1]
  have hl' : ∀ j ∈ [2, 3, 4, 5], lam ((1 - 1 : ℚ) : K) ((-bq : ℚ) : K) ((1 - dq : ℚ) : K)
      ((1 / 2 - Bq : ℚ) : K) ((1 / 2 - Cq : ℚ) : K) (x⁻¹ / (1 - x⁻¹)) (y⁻¹ / (1 - y⁻¹)) j =
      0 := by
    intro j hj
    have hj1 : j ≠ 1 := by
      intro h
      rw [h] at hj
      exact absurd hj (by decide)
    rw [eX, eY, c1, c2, c3, c4, c5, lam_reflect_ne_one hj1, hl j hj, mul_zero]
  -- the residues
  have ca' : ‖((1 - 1 : ℚ) : C7) - ((0 : ℕ) : C7)‖ < 1 := by
    rw [sub_self, Rat.cast_zero, Nat.cast_zero, sub_zero, norm_zero]
    exact zero_lt_one
  have cb' : ‖((-bq : ℚ) : C7) - (((7 - b0) % 7 : ℕ) : C7)‖ < 1 := cg_negq cb hJb
  have cd' : ‖((1 - dq : ℚ) : C7) - (((8 - d0) % 7 : ℕ) : C7)‖ < 1 := cg_oneSub cd hJd
  have hpole' : 7 ≤ max ‖((1 / 2 - Bq : ℚ) : C7)‖ ‖((1 / 2 - Cq : ℚ) : C7)‖ := by
    rcases le_max_iff.mp hpole with h | h
    · exact le_max_of_le_left (Asm24.pole_half h)
    · exact le_max_of_le_right (Asm24.pole_half h)
  have hle := det_unit_embeddings_le_one hm' (1 - 1) (-bq) (1 - dq) (1 / 2 - Bq) (1 / 2 - Cq)
    (1 / 6 - rq) hea' heb' hed' (a0 := 0) (b0 := (7 - b0) % 7) (d0 := (8 - d0) % 7)
    (by norm_num) (Nat.mod_lt _ (by norm_num)) (Nat.mod_lt _ (by norm_num)) ca' cb' cd' hJ
    hpole' (Asm24.adjoin_inv hgen) hxi1 hyi1 E1' E2' hl1' hl'
  refine card_le_one_of_imp (fun σ hσ => ?_) hle
  obtain ⟨h1, h2, h3, h4, h5⟩ := hσ
  obtain ⟨i1, i2⟩ := inv_letters hx0 σ h1 h2
  obtain ⟨i3, i4⟩ := inv_letters hy0 σ h3 h4
  refine ⟨i1, i2, i3, i4, ?_⟩
  rw [eX, eY, c1, c2, c3, Asm24.hessDet_reflect]
  exact h5

set_option maxHeartbeats 2000000 in
/-- **The route `T₁`** (`a = 1`): `(0, -b; -b, d - b²)` at `(1/(1 - x), y)`, with a regular
residue; Lemma 22.3 applies to it, at the same embeddings. -/
theorem ucount_T {m : ℕ} {ea eb ed : ℤ} (hm : Nat.Coprime 7 m) (bq dq Bq Cq rq : ℚ)
    (hea : (1 : ℚ) * m = ea) (heb : bq * m = eb) (hed : dq * m = ed) {b0 d0 : ℕ}
    (cb : ‖(bq : C7) - (b0 : C7)‖ < 1) (cd : ‖(dq : C7) - (d0 : C7)‖ < 1)
    (hT : Cen22.regular ((0 : ℕ) : ZMod 7) (((7 - b0) % 7 : ℕ) : ZMod 7)
      (((d0 + 6 * (b0 * b0)) % 7 : ℕ) : ZMod 7) = true)
    (hTb : (b0 + (7 - b0) % 7) % 7 = 0 % 7)
    (hTd : ((d0 + 6 * (b0 * b0)) % 7 + b0 * b0) % 7 = d0 % 7)
    (hpole : 7 ≤ max ‖(Bq : C7)‖ ‖(Cq : C7)‖) {x y : K}
    (hgen : Algebra.adjoin ℚ {x, y} = ⊤) (hx0 : x ≠ 0) (hy0 : y ≠ 0) (hx1 : x ≠ 1)
    (hy1 : y ≠ 1) (E1 : (1 - x) ^ m = x ^ ea * y ^ eb) (E2 : (1 - y) ^ m = x ^ eb * y ^ ed)
    (hDK : hessDet ((1 : ℚ) : K) (bq : K) (dq : K) (x / (1 - x)) (y / (1 - y)) ≠ 0)
    (hl1 : lam ((1 : ℚ) : K) (bq : K) (dq : K) (Bq : K) (Cq : K) (x / (1 - x)) (y / (1 - y)) 1 =
      (rq : K))
    (hl : ∀ j ∈ [2, 3, 4, 5],
      lam ((1 : ℚ) : K) (bq : K) (dq : K) (Bq : K) (Cq : K) (x / (1 - x)) (y / (1 - y)) j = 0) :
    (Finset.univ.filter fun σ : K →ₐ[ℚ] PadicAlgCl 7 => ‖emb σ x‖ = 1 ∧
      ‖emb σ (1 - x)‖ = 1 ∧ ‖emb σ y‖ = 1 ∧ ‖emb σ (1 - y)‖ = 1 ∧
      ‖emb σ (hessDet ((1 : ℚ) : K) (bq : K) (dq : K) (x / (1 - x)) (y / (1 - y)))‖ = 1).card ≤
      1 := by
  classical
  rw [Rat.cast_one] at hDK hl1 hl
  -- the moved point
  have h1x : (1 : K) - x ≠ 0 := sub_ne_zero.mpr hx1.symm
  have hX0 : x / (1 - x) ≠ 0 := div_ne_zero hx0 h1x
  have hpJ : (1 - x) * (1 - x)⁻¹ = 1 := mul_inv_cancel₀ h1x
  have hxx : x * x⁻¹ = 1 := mul_inv_cancel₀ hx0
  have e1x : 1 - (1 - x)⁻¹ = -(x * (1 - x)⁻¹) := by linear_combination -hpJ
  have hden : 1 - (1 - x)⁻¹ ≠ 0 := by
    rw [e1x]
    exact neg_ne_zero.mpr (mul_ne_zero hx0 (inv_ne_zero h1x))
  have eX : (1 - x)⁻¹ / (1 - (1 - x)⁻¹) = T1.tX (x / (1 - x)) := by
    have e2 : T1.tX (x / (1 - x)) = -x⁻¹ := by
      rw [T1.tX, inv_div, div_eq_mul_inv]
      linear_combination hxx
    rw [e2, div_eq_iff hden]
    linear_combination (-x⁻¹) * hpJ + (-(1 - x)⁻¹) * hxx
  have hx1' : (1 - x)⁻¹ ≠ 1 := fun h => hx0 (sub_eq_self.mp (inv_eq_one.mp h))
  -- the casts
  have c1 : ((0 : ℚ) : K) = T1.ta (1 : K) := by
    rw [T1.ta, Rat.cast_zero, sub_self, zero_div]
  have c2 : ((-bq : ℚ) : K) = T1.tb (1 : K) (bq : K) := by
    rw [T1.tb, div_one, Rat.cast_neg]
  have c3 : ((dq - bq ^ 2 : ℚ) : K) = T1.td (1 : K) (bq : K) (dq : K) := by
    rw [T1.td, one_mul, div_one, Rat.cast_sub, Rat.cast_pow]
  have c4 : ((1 / 2 - Bq : ℚ) : K) = T1.tB (1 : K) (Bq : K) := by
    rw [T1.tB, div_one, Rat.cast_sub, Rat.cast_div, Rat.cast_one, Rat.cast_ofNat]
  have c5 : ((Cq - bq * Bq : ℚ) : K) = T1.tC (1 : K) (bq : K) (Bq : K) (Cq : K) := by
    rw [T1.tC, div_one, Rat.cast_sub, Rat.cast_mul]
  have c6 : ((rq - Bq ^ 2 / 2 + 1 / 24 : ℚ) : K) = (rq : K) - (Bq : K) ^ 2 / (2 * 1) + 1 / 24 := by
    first
      | (push_cast; ring)
      | push_cast
  -- the Nahm equations of `T₁`
  have hem : ea = (m : ℤ) := by
    have h : ((ea : ℤ) : ℚ) = ((m : ℤ) : ℚ) := by
      push_cast
      linarith
    exact_mod_cast h
  have hα : ‖(ea : C7)‖ = 1 := by
    rw [hem, Int.cast_natCast, C7.norm_natCast_eq_one hm]
  have n2 : ‖(2 : C7)‖ = 1 := by
    have h := C7.norm_natCast_eq_one (N := 2) (by decide)
    rwa [Nat.cast_ofNat] at h
  have hm' : Nat.Coprime 7 (2 * (ea * ea).natAbs * m) := by
    apply Sec16.T163.coprime_of_norm16
    rw [Sec16.T163.cast_mT16C, norm_mul, norm_mul, norm_mul, hα, n2, C7.norm_natCast_eq_one hm]
    norm_num
  obtain ⟨N1, N2⟩ := Sec16.T163.nahm_T h1x hy0 E1 E2
  have haq' : (0 : ℚ) * ((2 * (ea * ea).natAbs * m : ℕ) : ℚ) =
      ((2 * ea * m * (ea - m) : ℤ) : ℚ) := by
    rw [Sec16.T163.cast_mT16Q]
    push_cast
    linear_combination (2 * (ea : ℚ) * (m : ℚ)) * hea
  have hbq' : (-bq) * ((2 * (ea * ea).natAbs * m : ℕ) : ℚ) = ((-(2 * ea * m * eb) : ℤ) : ℚ) := by
    rw [Sec16.T163.cast_mT16Q]
    push_cast
    linear_combination (-2 * (ea : ℚ) * (m : ℚ)) * heb + (2 * bq * (ea : ℚ) * (m : ℚ)) * hea
  have hdq' : (dq - bq ^ 2) * ((2 * (ea * ea).natAbs * m : ℕ) : ℚ) =
      ((2 * ea * (ea * ed - eb ^ 2) : ℤ) : ℚ) := by
    rw [Sec16.T163.cast_mT16Q]
    push_cast
    linear_combination (2 * (ea : ℚ) ^ 2) * hed + (-2 * (ea : ℚ) * (bq * (m : ℚ) + (eb : ℚ))) * heb +
      (2 * (ea : ℚ) * bq ^ 2 * (m : ℚ)) * hea
  -- the coefficients
  have hl1' : lam ((0 : ℚ) : K) ((-bq : ℚ) : K) ((dq - bq ^ 2 : ℚ) : K) ((1 / 2 - Bq : ℚ) : K)
      ((Cq - bq * Bq : ℚ) : K) ((1 - x)⁻¹ / (1 - (1 - x)⁻¹)) (y / (1 - y)) 1 =
      ((rq - Bq ^ 2 / 2 + 1 / 24 : ℚ) : K) := by
    rw [eX, c1, c2, c3, c4, c5, T1.lam_T1_one one_ne_zero hX0 hDK, hl1, c6]
  have hl' : ∀ j ∈ [2, 3, 4, 5], lam ((0 : ℚ) : K) ((-bq : ℚ) : K) ((dq - bq ^ 2 : ℚ) : K)
      ((1 / 2 - Bq : ℚ) : K) ((Cq - bq * Bq : ℚ) : K) ((1 - x)⁻¹ / (1 - (1 - x)⁻¹))
      (y / (1 - y)) j = 0 := by
    intro j hj
    have hj' : 2 ≤ j ∧ j ≤ 5 := by
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hj
      omega
    rw [eX, c1, c2, c3, c4, c5, T1.lam_T1 one_ne_zero hX0 hDK hj'.1 hj'.2, hl j hj]
  -- the residues
  have ib : ‖(bq : C7)‖ ≤ 1 := Cen22.int_of_cong cb
  have ca' : ‖((0 : ℚ) : C7) - ((0 : ℕ) : C7)‖ < 1 := by
    rw [Rat.cast_zero, Nat.cast_zero, sub_zero, norm_zero]
    exact zero_lt_one
  have cb' : ‖((-bq : ℚ) : C7) - (((7 - b0) % 7 : ℕ) : C7)‖ < 1 := cg_negq cb hTb
  have cd' : ‖((dq - bq ^ 2 : ℚ) : C7) - (((d0 + 6 * (b0 * b0)) % 7 : ℕ) : C7)‖ < 1 :=
    cg_subsq cd cb hTd
  have hpole' : 7 ≤ max ‖((1 / 2 - Bq : ℚ) : C7)‖ ‖((Cq - bq * Bq : ℚ) : C7)‖ := by
    by_cases hBC : ‖(Cq : C7)‖ ≤ ‖(Bq : C7)‖
    · have hB : 7 ≤ ‖(Bq : C7)‖ := by
        rw [max_eq_left hBC] at hpole
        exact hpole
      exact le_max_of_le_left (Asm24.pole_half hB)
    · have hlt : ‖(Bq : C7)‖ < ‖(Cq : C7)‖ := not_le.mp hBC
      have hC : 7 ≤ ‖(Cq : C7)‖ := by
        rw [max_eq_right hlt.le] at hpole
        exact hpole
      have hlt' : ‖-((bq : C7) * (Bq : C7))‖ < ‖(Cq : C7)‖ := by
        rw [norm_neg, norm_mul]
        exact lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg _) ib) hlt
      have e : ((Cq - bq * Bq : ℚ) : C7) = (Cq : C7) + -((bq : C7) * (Bq : C7)) := by
        push_cast
        ring
      refine le_max_of_le_right ?_
      rw [e, FlatExtra.nadd_of_lt hlt']
      exact hC
  have hle := det_unit_embeddings_le_one hm' 0 (-bq) (dq - bq ^ 2) (1 / 2 - Bq) (Cq - bq * Bq)
    (rq - Bq ^ 2 / 2 + 1 / 24) haq' hbq' hdq' (a0 := 0) (b0 := (7 - b0) % 7)
    (d0 := (d0 + 6 * (b0 * b0)) % 7) (by norm_num) (Nat.mod_lt _ (by norm_num))
    (Nat.mod_lt _ (by norm_num)) ca' cb' cd' hT hpole' (Sec16.T163.adjoin_t1 hgen) hx1' hy1 N1 N2
    hl1' hl'
  refine card_le_one_of_imp (fun σ hσ => ?_) hle
  obtain ⟨h1, h2, h3, h4, h5⟩ := hσ
  rw [Rat.cast_one] at h5
  have nX : ‖emb σ (x / (1 - x))‖ = 1 := by rw [map_div₀, norm_div, h1, h2, div_one]
  refine ⟨?_, ?_, h3, h4, ?_⟩
  · rw [map_inv₀, norm_inv, h2, inv_one]
  · rw [e1x, map_neg, norm_neg, map_mul, norm_mul, map_inv₀, norm_inv, h1, h2, inv_one, one_mul]
  · rw [eX, c1, c2, c3, T1.hessDet_T1 one_ne_zero hX0, map_mul, map_neg, map_mul, map_inv₀,
      map_inv₀, norm_mul, norm_neg, norm_mul, norm_inv, norm_inv, map_one, norm_one, nX, inv_one,
      one_mul, one_mul]
    exact h5

/-- The check behind `route3`. -/
def route3OK : Bool :=
  (List.range 7).all fun b0 => (List.range 7).all fun d0 =>
    decide (b0 = 0) || (decide (b0 = 6) && decide (d0 = 1)) ||
      Cen22.regular ((0 : ℕ) : ZMod 7) (((7 - b0) % 7 : ℕ) : ZMod 7)
        (((8 - d0) % 7 : ℕ) : ZMod 7) ||
      Cen22.regular ((0 : ℕ) : ZMod 7) (((7 - b0) % 7 : ℕ) : ZMod 7)
        (((d0 + 6 * (b0 * b0)) % 7 : ℕ) : ZMod 7) ||
      Cen23.inM 1 b0 d0

theorem route3OK_ok : route3OK = true := by native_decide

/-- The three routes cover the canonical residues `b ≢ 0`, `(b, d) ≢ (-1, 1)`. -/
theorem route3 : ∀ b0 < 7, ∀ d0 < 7, b0 ≠ 0 → ¬(b0 = 6 ∧ d0 = 1) →
    Cen22.regular ((0 : ℕ) : ZMod 7) (((7 - b0) % 7 : ℕ) : ZMod 7)
        (((8 - d0) % 7 : ℕ) : ZMod 7) = true ∨
      Cen22.regular ((0 : ℕ) : ZMod 7) (((7 - b0) % 7 : ℕ) : ZMod 7)
        (((d0 + 6 * (b0 * b0)) % 7 : ℕ) : ZMod 7) = true ∨
      Cen23.inM 1 b0 d0 = true := by
  intro b0 hb d0 hd hb0 hR3
  have h := List.all_eq_true.mp (List.all_eq_true.mp route3OK_ok b0 (List.mem_range.mpr hb)) d0
    (List.mem_range.mpr hd)
  simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
  rcases h with (((h | ⟨h1, h2⟩) | h) | h) | h
  · exact absurd h hb0
  · exact absurd ⟨h1, h2⟩ hR3
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr h)

set_option maxHeartbeats 1000000 in
/-- **Proposition 11.4** (the determinant-unit bound for canonical shift poles). -/
theorem ucountC {m : ℕ} {ea eb ed : ℤ} (hm : Nat.Coprime 7 m) (bq dq Bq Cq rq : ℚ)
    (hea : (1 : ℚ) * m = ea) (heb : bq * m = eb) (hed : dq * m = ed) {b0 d0 : ℕ}
    (hb0 : b0 < 7) (hd0 : d0 < 7) (cb : ‖(bq : C7) - (b0 : C7)‖ < 1)
    (cd : ‖(dq : C7) - (d0 : C7)‖ < 1) (hb0z : b0 ≠ 0) (hR3 : ¬(b0 = 6 ∧ d0 = 1))
    (hpole : 7 ≤ max ‖(Bq : C7)‖ ‖(Cq : C7)‖) {x y : K}
    (hgen : Algebra.adjoin ℚ {x, y} = ⊤) (hx0 : x ≠ 0) (hy0 : y ≠ 0) (hx1 : x ≠ 1)
    (hy1 : y ≠ 1) (E1 : (1 - x) ^ m = x ^ ea * y ^ eb) (E2 : (1 - y) ^ m = x ^ eb * y ^ ed)
    (hDK : hessDet ((1 : ℚ) : K) (bq : K) (dq : K) (x / (1 - x)) (y / (1 - y)) ≠ 0)
    (hl1 : lam ((1 : ℚ) : K) (bq : K) (dq : K) (Bq : K) (Cq : K) (x / (1 - x)) (y / (1 - y)) 1 =
      (rq : K))
    (hl : ∀ j ∈ [2, 3, 4, 5],
      lam ((1 : ℚ) : K) (bq : K) (dq : K) (Bq : K) (Cq : K) (x / (1 - x)) (y / (1 - y)) j = 0)
    (ρ : K →+* ℝ) (hρx : 0 < ρ x ∧ ρ x < 1) (hρy : ρ y < 1) (hbm1 : bq ≠ -1)
    (hprod : x + y = 1 → dq - bq ^ 2 ≠ -1) :
    (Finset.univ.filter fun σ : K →ₐ[ℚ] PadicAlgCl 7 => ‖emb σ x‖ = 1 ∧
      ‖emb σ (1 - x)‖ = 1 ∧ ‖emb σ y‖ = 1 ∧ ‖emb σ (1 - y)‖ = 1 ∧
      ‖emb σ (hessDet ((1 : ℚ) : K) (bq : K) (dq : K) (x / (1 - x)) (y / (1 - y)))‖ = 1).card ≤
      1 := by
  have hb' : (b0 + (7 - b0) % 7) % 7 = 0 % 7 := by omega
  have hdJ : (d0 + (8 - d0) % 7) % 7 = 1 % 7 := by omega
  have hdT : ((d0 + 6 * (b0 * b0)) % 7 + b0 * b0) % 7 = d0 % 7 := by
    generalize b0 * b0 = t
    omega
  rcases route3 b0 hb0 d0 hd0 hb0z hR3 with hJ | hT | hM
  · exact ucount_J hm bq dq Bq Cq rq hea heb hed cb cd hJ hb' hdJ hpole hgen hx0 hy0 hx1 hy1
      E1 E2 hl1 hl
  · exact ucount_T hm bq dq Bq Cq rq hea heb hed cb cd hT hb' hdT hpole hgen hx0 hy0 hx1 hy1
      E1 E2 hDK hl1 hl
  · exact ucount_M hm bq dq Bq Cq rq hea heb hed hb0 hd0 cb cd hb0z hM hpole hgen hx0 hy0 hx1
      hy1 E1 E2 hl1 hl ρ hρx hρy hbm1 hprod

end NahmDR.CanU
