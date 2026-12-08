import NahmDR.FP24Fld
import NahmDR.Ent24Excl
import NahmDR.Conic24

/-!
# Section 24: the bound four in the chart of one pair of directions

"A complete classification of modular Nahm sums of rank two" (arXiv:2611.12868), Theorem 24.8, for
one matrix direction and one integral shift direction. The matrix is
`(tp, 1 + tq; 1 + tq, tg)` with `‖t‖ = 7^{-(k+1)}` and `(p, q, g) ≡ (α, β, γ)`, one of the `57`
normalized directions; the shift has a pole of `C` and `B/C ≡ u ∈ 𝔽₇`.

* `flat7Chk_ok`, `flat_cases`: the pairs with outcome `1` (the flat curve `S ≡ 0`) are the two
  boundary pairs `((0 : 0 : 1), 0)`, `((1 : −1 : 1), −1)` and the five pairs
  `((1 : H : H²), 1/H)`, `H = 1, …, 5` (one compiled check of the `399` pairs).
* `conic_closed`: **the exact conic** `x + y = 1` (Section 24.10). At a real embedding the Nahm
  equations give `x^{αδ − n²} = 1` for the exponents `α`, `δ` and `n = m − β`; a root of unity
  is `±1`, which the global units `1 + X`, `1 + Y` exclude. So `pg = q²`; in the same way
  `g ≠ 0`, `q ≠ 0`, `q ≠ −g`, and `Conic24.conic_finrank` gives `[K : ℚ] ≤ 4`.
* `mid_none`: for a pair that is not flat, no embedding `K → ℚ̄₇` has `‖t‖ ≤ ‖D‖` (the row
  `v(D) = 0` by `Ent24.unit_row`; the rows `0 < v(D) ≤ v(t)` by `Ent24.mid_row`, where a pair
  without a residue point is empty and an isolated point is excluded by `Ent24.iso_excluded`).
* `bdry_zero`, `bdry_one`: the two boundary pairs in these coordinates (`BP.bp_closed`).
* `pair_finrank`: **`[K : ℚ] ≤ 4`**. On the conic by `conic_closed`. Off the conic: a boundary
  pair has no field; a flat pair of a rank-one direction has at most three deep embeddings
  (`Ent24.deep_card_le_three`) and at most one other (`FP.flat_card_le_one`); for every other
  pair all embeddings are deep, so there are at most three for a rank-one direction and none
  otherwise (`Ent24.deep_row_emb`).

What is left of Theorem 24.8 after this file: the normalization of a matrix `A ≡ A₀` to this
chart, the eighth shift direction (the exchange of the coordinates), the centre `A = A₀`, and
the reflection `J`.
-/

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

open NahmDR.Strassmann NahmDR.Branch7 NahmDR.Gauss7 NahmDR.Calc NahmDR.QPoly NahmDR.Univ
  NahmDR.Univ5 NahmDR.Deriv7 NahmDR.Soft24 NahmDR.Res22 NahmDR.Ncap NahmDR.BP

namespace NahmDR.Asm24

/-! ## The flat pairs -/

/-- The seven flat pairs `((α, β, γ), u)`. -/
def flat7 : List ((ℕ × ℕ × ℕ) × ℕ) :=
  [((0, 0, 1), 0), ((1, 6, 1), 6), ((1, 1, 1), 1), ((1, 2, 4), 4), ((1, 3, 2), 5),
    ((1, 4, 2), 2), ((1, 5, 4), 3)]

/-- Every pair with outcome `1` is in the list. -/
def flat7Chk : Bool :=
  Ent24.dirs57.all fun d => (List.range 7).all fun u =>
    decide ((Ent24.pairOut d.1 d.2.1 d.2.2 u).1 = 1 → (d, u) ∈ flat7)

theorem flat7Chk_ok : flat7Chk = true := by native_decide

/-- The members of the list: two boundary pairs, and five pairs of a rank-one direction with
`β ≡ uγ`. -/
theorem flat7_facts : ∀ p ∈ flat7,
    (p.1.1 = 0 ∧ p.1.2.1 = 0 ∧ p.1.2.2 = 1 ∧ p.2 = 0) ∨
    (p.1.1 = 1 ∧ p.1.2.1 = 6 ∧ p.1.2.2 = 1 ∧ p.2 = 6) ∨
    (p.1 ∈ Ent24.rk5 ∧ p.2 ∈ [1, 2, 3, 4, 5] ∧ (p.2 * p.1.2.2 + 6 * p.1.2.1) % 7 = 0) := by
  native_decide

/-- **The flat pairs.** -/
theorem flat_cases {α β γ u : ℕ} (hd : (α, β, γ) ∈ Ent24.dirs57) (hu : u < 7)
    (ho : (Ent24.pairOut α β γ u).1 = 1) :
    (α = 0 ∧ β = 0 ∧ γ = 1 ∧ u = 0) ∨ (α = 1 ∧ β = 6 ∧ γ = 1 ∧ u = 6) ∨
    ((α, β, γ) ∈ Ent24.rk5 ∧ u ∈ [1, 2, 3, 4, 5] ∧ (u * γ + 6 * β) % 7 = 0) := by
  have h := flat7Chk_ok
  unfold flat7Chk at h
  have h1 : ((List.range 7).all fun u =>
      decide ((Ent24.pairOut α β γ u).1 = 1 → ((α, β, γ), u) ∈ flat7)) = true :=
    List.all_eq_true.mp h (α, β, γ) hd
  have h2 : decide ((Ent24.pairOut α β γ u).1 = 1 → ((α, β, γ), u) ∈ flat7) = true :=
    List.all_eq_true.mp h1 u (List.mem_range.mpr hu)
  exact flat7_facts ((α, β, γ), u) (of_decide_eq_true h2 ho)

/-- A direction is not zero modulo `7`. -/
theorem dir_ne_zero : ∀ d ∈ Ent24.dirs57, d.1 % 7 ≠ 0 ∨ d.2.1 % 7 ≠ 0 ∨ d.2.2 % 7 ≠ 0 := by
  native_decide

/-! ## Small lemmas in `ℂ₇` -/

/-- `a ≡ 6` gives `a ≡ −1`. -/
theorem add_one_of_six {a : C7} (h : ‖a - ((6 : ℕ) : C7)‖ < 1) : ‖a + 1‖ < 1 := by
  have e : a + 1 = (a - ((6 : ℕ) : C7)) + 7 := by
    push_cast
    ring
  have h7 : ‖(7 : C7)‖ < 1 := by
    rw [Frob24.norm_seven]
    norm_num
  rw [e]
  exact slt_add h h7

/-- `g ≡ 1` is a unit. -/
theorem unit_of_one {g : C7} (h : ‖g - 1‖ < 1) : ‖g‖ = 1 :=
  Cen22.unit_of_cong norm_one h

/-- A quotient by a unit. -/
theorem norm_div_unit (a : C7) {g : C7} (ug : ‖g‖ = 1) : ‖a / g‖ = ‖a‖ := by
  rw [norm_div, ug, div_one]

/-- `q ≡ β`, `g ≡ γ` and `uγ ≡ β` modulo `7` give `q ≡ ug`. -/
theorem cong_mul {q g : C7} {β γ u : ℕ} (hβ : ‖q - (β : C7)‖ < 1) (hγ : ‖g - (γ : C7)‖ < 1)
    (h : (u * γ + 6 * β) % 7 = 0) : ‖q - (u : C7) * g‖ < 1 := by
  have iu : ‖(u : C7)‖ ≤ 1 := FlatExtra.norm_nat_le u
  have iβ : ‖(β : C7)‖ ≤ 1 := FlatExtra.norm_nat_le β
  have n4 : ‖((u * γ + 6 * β : ℕ) : C7)‖ < 1 :=
    lt_of_le_of_lt (FlatExtra.norm_nat_dvd7 (Nat.dvd_of_mod_eq_zero h)) (by norm_num)
  have t2 : ‖(u : C7) * (g - (γ : C7))‖ < 1 := lt_of_le_of_lt (Frob24.small_mul iu le_rfl) hγ
  have t5 : ‖7 * (β : C7)‖ < 1 :=
    lt_of_le_of_lt (FlatExtra.norm_seven_mul_le _ iβ) (by norm_num)
  have e : q - (u : C7) * g = (q - (β : C7)) - (u : C7) * (g - (γ : C7)) -
      ((u * γ + 6 * β : ℕ) : C7) + 7 * (β : C7) := by
    push_cast
    ring
  rw [e]
  exact slt_add (slt_sub (slt_sub hβ t2) n4) t5

/-! ## The exact conic -/

section Conic

variable {K : Type*} [Field K] [CharZero K]

/-- At a real embedding `x^δ = 1`, `δ ≠ 0`, gives `x = ±1`; `x = 1` is excluded, and for
`x = −1` the unit `1 + X = 1/(1 − x)` would be `1/2`. -/
theorem pow_one_false (ρ : K →+* ℝ) {x : K} (hx1 : x ≠ 1)
    (gX1 : Thm221.IsGlobalUnit (1 + x / (1 - x))) {δ : ℤ} (hδ : δ ≠ 0) (h : x ^ δ = 1) :
    False := by
  rcases pm_one_of_zpow ρ hδ h with h1 | h1
  · exact hx1 h1
  · have e : 1 + x / (1 - x) = (2 : K)⁻¹ := by
      rw [h1]
      norm_num
    have hint := gX1.2.1
    rw [e] at hint
    exact half_not_integral hint

set_option maxHeartbeats 1000000 in
/-- **The exact conic** (Section 24.10). Let `K = ℚ(x, y)` with `x + y = 1`, a solution of the
Nahm equations of the matrix `(tp, 1 + tq; 1 + tq, tg)` (`ea = tpm`, `eb = (1 + tq)m`,
`ed = tgm`, `m ≠ 0`), `t ≠ 0`, `(p, q, g) ≠ 0`, `1 + tq ≠ 0`, with `1 + X`, `1 + Y` global
units, a real embedding, `D ≠ 0` and `λ₁ = r ∈ ℚ`. Then `[K : ℚ] ≤ 4`. -/
theorem conic_closed {m : ℕ} {ea eb ed : ℤ} (hm : m ≠ 0) (tq pq qq gq Bq Cq rq : ℚ)
    (hea : tq * pq * m = ea) (heb : (1 + tq * qq) * m = eb) (hed : tq * gq * m = ed)
    (ht0 : tq ≠ 0) (hne : ¬ (pq = 0 ∧ qq = 0 ∧ gq = 0)) (hb : 1 + tq * qq ≠ 0) {x y : K}
    (hgen : Algebra.adjoin ℚ {x, y} = ⊤) (hx1 : x ≠ 1) (hy1 : y ≠ 1) (hxy : x + y = 1)
    (E1 : (1 - x) ^ m = x ^ ea * y ^ eb) (E2 : (1 - y) ^ m = x ^ eb * y ^ ed)
    (gX1 : Thm221.IsGlobalUnit (1 + x / (1 - x))) (gY1 : Thm221.IsGlobalUnit (1 + y / (1 - y)))
    (ρ : K →+* ℝ)
    (hD : hessDet ((tq : K) * (pq : K)) (1 + (tq : K) * (qq : K)) ((tq : K) * (gq : K))
      (x / (1 - x)) (y / (1 - y)) ≠ 0)
    (hl1 : lam ((tq : K) * (pq : K)) (1 + (tq : K) * (qq : K)) ((tq : K) * (gq : K)) (Bq : K)
      (Cq : K) (x / (1 - x)) (y / (1 - y)) 1 = (rq : K)) :
    Module.finrank ℚ K ≤ 4 := by
  have hmQ : (m : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hm
  have e1x : 1 - x = y := by linear_combination -hxy
  have e1y : 1 - y = x := by linear_combination -hxy
  have hx0 : x ≠ 0 := by
    intro h
    apply hy1
    linear_combination hxy - h
  have hy0 : y ≠ 0 := by
    intro h
    apply hx1
    linear_combination hxy - h
  -- the Nahm equations on the conic: `x^α = y^n`, `y^δ = x^n`, `n = m − β`
  obtain ⟨n, hn⟩ : ∃ n : ℤ, n = (m : ℤ) - eb := ⟨_, rfl⟩
  have A1 : x ^ ea = y ^ n := by
    rw [e1x] at E1
    have h : y ^ (m : ℤ) = x ^ ea * y ^ eb := by
      rw [zpow_natCast]
      exact E1
    rw [hn, zpow_sub₀ hy0, h, eq_div_iff (zpow_ne_zero eb hy0)]
  have A2 : y ^ ed = x ^ n := by
    rw [e1y] at E2
    have h : x ^ (m : ℤ) = x ^ eb * y ^ ed := by
      rw [zpow_natCast]
      exact E2
    rw [hn, zpow_sub₀ hx0, h, eq_div_iff (zpow_ne_zero eb hx0)]
    exact mul_comm _ _
  have hpow : x ^ (ea * ed - n * n) = 1 := by
    rw [zpow_sub₀ hx0, zpow_mul x ea ed, A1, ← zpow_mul y n ed, mul_comm n ed, zpow_mul y ed n,
      A2, ← zpow_mul x n n]
    exact div_self (zpow_ne_zero _ hx0)
  have hxpm : ∀ δ : ℤ, δ ≠ 0 → x ^ δ = 1 → False := fun δ hδ h =>
    pow_one_false ρ hx1 gX1 hδ h
  have hypm : ∀ δ : ℤ, δ ≠ 0 → y ^ δ = 1 → False := fun δ hδ h =>
    pow_one_false ρ hy1 gY1 hδ h
  -- the matrix of the exponents is singular
  have hsing : ea * ed = n * n := by
    by_contra hne'
    exact hxpm _ (sub_ne_zero.mpr hne') hpow
  have hnQ : (n : ℚ) = -(tq * qq * m) := by
    rw [hn, Int.cast_sub, Int.cast_natCast, ← heb]
    ring
  have hsingQ : (ea : ℚ) * (ed : ℚ) = (n : ℚ) * (n : ℚ) := by exact_mod_cast hsing
  rw [← hea, ← hed, hnQ] at hsingQ
  have hpg : pq * gq = qq ^ 2 := by
    have h : (tq * m) ^ 2 * (pq * gq - qq ^ 2) = 0 := by linear_combination hsingQ
    rcases mul_eq_zero.mp h with h' | h'
    · exact absurd h' (pow_ne_zero 2 (mul_ne_zero ht0 hmQ))
    · linear_combination h'
  have hed_ne : gq ≠ 0 → ed ≠ 0 := by
    intro hg h
    have h' : tq * gq * (m : ℚ) = 0 := by rw [hed, h, Int.cast_zero]
    exact mul_ne_zero (mul_ne_zero ht0 hg) hmQ h'
  have hea_ne : pq ≠ 0 → ea ≠ 0 := by
    intro hp h
    have h' : tq * pq * (m : ℚ) = 0 := by rw [hea, h, Int.cast_zero]
    exact mul_ne_zero (mul_ne_zero ht0 hp) hmQ h'
  have hn0 : qq = 0 → n = 0 := by
    intro hq
    have h : (n : ℚ) = 0 := by
      rw [hnQ, hq]
      ring
    exact_mod_cast h
  -- `g ≠ 0`: otherwise `q = 0`, `p ≠ 0` and `x^α = 1`
  have hg0 : gq ≠ 0 := by
    intro hg
    have hq : qq = 0 := by
      have h : qq * qq = 0 := by rw [← pow_two, ← hpg, hg, mul_zero]
      exact mul_self_eq_zero.mp h
    have hp : pq ≠ 0 := fun hp => hne ⟨hp, hq, hg⟩
    have h1 : x ^ ea = 1 := by rw [A1, hn0 hq, zpow_zero]
    exact hxpm ea (hea_ne hp) h1
  -- `q ≠ 0`: otherwise `p = 0` and `y^δ = 1`
  have hq0 : qq ≠ 0 := by
    intro hq
    have h1 : y ^ ed = 1 := by rw [A2, hn0 hq, zpow_zero]
    exact hypm ed (hed_ne hg0) h1
  -- `q ≠ −g`: otherwise `p = g` and `(x/y)^δ = 1`
  have hqg : qq + gq ≠ 0 := by
    intro h
    have hp : pq = gq := by
      have h2 : (pq - gq) * gq = 0 := by linear_combination hpg + (qq - gq) * h
      rcases mul_eq_zero.mp h2 with h' | h'
      · linear_combination h'
      · exact absurd h' hg0
    have hae : ea = ed := by
      have h3 : (ea : ℚ) = (ed : ℚ) := by rw [← hea, ← hed, hp]
      exact_mod_cast h3
    have hne2 : n = ed := by
      have h3 : (n : ℚ) = (ed : ℚ) := by
        rw [hnQ, ← hed]
        linear_combination (-(tq * (m : ℚ))) * h
      exact_mod_cast h3
    have hed0 := hed_ne hg0
    have hxy' : x ^ ed = y ^ ed := by
      rw [hae, hne2] at A1
      exact A1
    have hyd : y ^ ed ≠ 0 := zpow_ne_zero ed hy0
    have hq1 : (x / y) ^ ed = 1 := by
      rw [div_zpow, hxy']
      exact div_self hyd
    rcases pm_one_of_zpow ρ hed0 hq1 with h4 | h4
    · have exy : x = y := by
        have h5 := mul_of_div_eq hy0 h4
        rwa [one_mul] at h5
      have e : (1 + x / (1 - x))⁻¹ = (2 : K)⁻¹ := by
        rw [e1x, ← exy, div_self hx0]
        norm_num
      have hint := gX1.2.2
      rw [e] at hint
      exact half_not_integral hint
    · have exy : x = -y := by
        have h5 := mul_of_div_eq hy0 h4
        rwa [neg_one_mul] at h5
      have h01 : (0 : K) = 1 := by linear_combination hxy - exy
      exact zero_ne_one h01
  -- the rank-one coordinates `t′ = tg`, `z = q/g`
  obtain ⟨zq, hz⟩ : ∃ zq : ℚ, zq = qq / gq := ⟨_, rfl⟩
  obtain ⟨sq, hs⟩ : ∃ sq : ℚ, sq = tq * gq := ⟨_, rfl⟩
  have hzg : zq * gq = qq := by
    rw [hz]
    exact div_mul_cancel₀ qq hg0
  have hz0 : zq ≠ 0 := by
    intro h
    rw [h, zero_mul] at hzg
    exact hq0 hzg.symm
  have hz1 : zq + 1 ≠ 0 := by
    intro h
    apply hqg
    have e : (zq + 1) * gq = qq + gq := by linear_combination hzg
    rw [← e, h, zero_mul]
  have q2 : sq * zq = tq * qq := by
    rw [hs]
    linear_combination tq * hzg
  have q1 : sq * zq ^ 2 = tq * pq := by
    have h : (sq * zq ^ 2 - tq * pq) * gq = 0 := by
      rw [hs]
      linear_combination tq * (zq * gq + qq) * hzg - tq * hpg
    rcases mul_eq_zero.mp h with h' | h'
    · linear_combination h'
    · exact absurd h' hg0
  have hb' : 1 + sq * zq ≠ 0 := by
    rw [q2]
    exact hb
  have c1 : (sq : K) * (zq : K) ^ 2 = (tq : K) * (pq : K) := by
    have h := congrArg (fun r : ℚ => (r : K)) q1
    simp only [Rat.cast_mul, Rat.cast_pow] at h
    exact h
  have c2 : (sq : K) * (zq : K) = (tq : K) * (qq : K) := by
    have h := congrArg (fun r : ℚ => (r : K)) q2
    simp only [Rat.cast_mul] at h
    exact h
  have c3 : (sq : K) = (tq : K) * (gq : K) := by rw [hs, Rat.cast_mul]
  rw [← c1, ← c2, ← c3] at hD hl1
  have hXY : x / (1 - x) * (y / (1 - y)) = 1 := by
    rw [e1x, e1y, div_mul_div_comm, mul_comm y x]
    exact div_self (mul_ne_zero hx0 hy0)
  exact Conic24.conic_finrank hgen hx1 hy1 sq zq Bq Cq rq hz0 hz1 hb' hXY hD hl1

end Conic

section Field

variable {K : Type*} [Field K] [CharZero K] [FiniteDimensional ℚ K]

/-! ## The rows `v(D) ≤ v(t)` for a pair that is not flat -/

set_option maxHeartbeats 1000000 in
/-- **No place outside the deep row, unless the pair is flat.** For a pair `(α, β, γ; u)` with
outcome `0` (no residue point) or `2` (an isolated point), no embedding `K → ℚ̄₇` has
`‖t‖ ≤ ‖D‖`. -/
theorem mid_none {α β γ u : ℕ} (hd : (α, β, γ) ∈ Ent24.dirs57) (hu : u < 7)
    (ho : ¬ (Ent24.pairOut α β γ u).1 = 1) (hdeg : Module.finrank ℚ K ≤ 41) {m : ℕ}
    {ea eb : ℤ} (hm : Nat.Coprime 7 m) (tq pq qq gq Bq Cq rq : ℚ) {k : ℕ}
    (hea : tq * pq * m = ea) (heb : (1 + tq * qq) * m = eb) (hC0 : Cq ≠ 0) {x y : K}
    (hx1 : x ≠ 1) (hy1 : y ≠ 1) (E1 : (1 - x) ^ m = x ^ ea * y ^ eb)
    (gX : Thm221.IsGlobalUnit (x / (1 - x))) (gX1 : Thm221.IsGlobalUnit (1 + x / (1 - x)))
    (gY : Thm221.IsGlobalUnit (y / (1 - y))) (gY1 : Thm221.IsGlobalUnit (1 + y / (1 - y)))
    (hl1 : lam ((tq : K) * (pq : K)) (1 + (tq : K) * (qq : K)) ((tq : K) * (gq : K)) (Bq : K)
      (Cq : K) (x / (1 - x)) (y / (1 - y)) 1 = (rq : K))
    (hl : ∀ j ∈ [2, 3, 4],
      lam ((tq : K) * (pq : K)) (1 + (tq : K) * (qq : K)) ((tq : K) * (gq : K)) (Bq : K) (Cq : K)
        (x / (1 - x)) (y / (1 - y)) j = 0)
    (ht : ‖(tq : C7)‖ = (7⁻¹ : ℝ) ^ (k + 1)) (hα : ‖(pq : C7) - (α : C7)‖ < 1)
    (hβ : ‖(qq : C7) - (β : C7)‖ < 1) (hγ : ‖(gq : C7) - (γ : C7)‖ < 1)
    (hτ : ‖(Cq : C7)⁻¹‖ < 1) (hB : ‖(Cq : C7)⁻¹ * (Bq : C7) - (u : C7)‖ < 1)
    (σ : K →ₐ[ℚ] PadicAlgCl 7)
    (hlow : ‖(tq : C7)‖ ≤
      ‖emb σ (hessDet ((tq : K) * (pq : K)) (1 + (tq : K) * (qq : K)) ((tq : K) * (gq : K))
        (x / (1 - x)) (y / (1 - y)))‖) : False := by
  have hpos : (0 : ℝ) < (7⁻¹ : ℝ) ^ (k + 1) := by positivity
  have hlt1 : (7⁻¹ : ℝ) ^ (k + 1) < 1 := pow_lt_one₀ (by norm_num) (by norm_num) (by omega)
  have htq0 : tq ≠ 0 := by
    intro h
    rw [h, Rat.cast_zero, norm_zero] at ht
    exact absurd ht hpos.ne
  have htq1 : ‖(tq : C7)‖ < 1 := by
    rw [ht]
    exact hlt1
  have htqC0 : (tq : C7) ≠ 0 := Rat.cast_ne_zero.mpr htq0
  have hCC : (Cq : C7) ≠ 0 := Rat.cast_ne_zero.mpr hC0
  have hC : (Cq : C7)⁻¹ * (Cq : C7) = 1 := inv_mul_cancel₀ hCC
  have hC7 : 7 ≤ ‖(Cq : C7)‖ := by
    have h1 : ‖((Cq⁻¹ : ℚ) : C7)‖ < 1 := by
      rw [Rat.cast_inv]
      exact hτ
    have h2 := Val7.rat_small h1
    rw [Rat.cast_inv] at h2
    exact seven_le_of_inv hCC h2
  have hpole7 : 7 ≤ max ‖(Bq : C7)‖ ‖(Cq : C7)‖ := hC7.trans (le_max_right _ _)
  -- units at the embedding
  have aX : ‖emb σ (x / (1 - x))‖ = 1 := Thm221.unit_norm_emb gX σ
  have aX1 : ‖emb σ (1 + x / (1 - x))‖ = 1 := Thm221.unit_norm_emb gX1 σ
  have aY : ‖emb σ (y / (1 - y))‖ = 1 := Thm221.unit_norm_emb gY σ
  have aY1 : ‖emb σ (1 + y / (1 - y))‖ = 1 := Thm221.unit_norm_emb gY1 σ
  have eX1 : emb σ (1 + x / (1 - x)) = 1 + emb σ (x / (1 - x)) := by
    rw [map_add (emb σ), map_one (emb σ)]
  have eY1 : emb σ (1 + y / (1 - y)) = 1 + emb σ (y / (1 - y)) := by
    rw [map_add (emb σ), map_one (emb σ)]
  have bX1 : ‖1 + emb σ (x / (1 - x))‖ = 1 := by
    rw [← eX1]
    exact aX1
  have bY1 : ‖1 + emb σ (y / (1 - y))‖ = 1 := by
    rw [← eY1]
    exact aY1
  -- the determinant and the coefficients in `ℂ₇`
  have eDet : emb σ (hessDet ((tq : K) * (pq : K)) (1 + (tq : K) * (qq : K))
      ((tq : K) * (gq : K)) (x / (1 - x)) (y / (1 - y))) =
      hessDet ((tq : C7) * (pq : C7)) (1 + (tq : C7) * (qq : C7)) ((tq : C7) * (gq : C7))
        (emb σ (x / (1 - x))) (emb σ (y / (1 - y))) := by
    rw [map_hessDet (emb σ)]
    simp only [map_mul, map_add, map_one, map_ratCast]
  have hl1c : lam ((tq : C7) * (pq : C7)) (1 + (tq : C7) * (qq : C7)) ((tq : C7) * (gq : C7))
      (Bq : C7) (Cq : C7) (emb σ (x / (1 - x))) (emb σ (y / (1 - y))) 1 = (rq : C7) := by
    have h := congrArg (emb σ) hl1
    rw [map_lam (emb σ)] at h
    simp only [map_mul, map_add, map_one, map_ratCast] at h
    exact h
  have hlc : ∀ j ∈ [2, 3, 4], lam ((tq : C7) * (pq : C7)) (1 + (tq : C7) * (qq : C7))
      ((tq : C7) * (gq : C7)) (Bq : C7) (Cq : C7) (emb σ (x / (1 - x)))
      (emb σ (y / (1 - y))) j = 0 := by
    intro j hj
    have h := congrArg (emb σ) (hl j hj)
    rw [map_lam (emb σ), RingHom.map_zero (emb σ)] at h
    simp only [map_mul, map_add, map_one, map_ratCast] at h
    exact h
  -- the row `v(D) = 0`
  have ip : ‖(pq : C7)‖ ≤ 1 := Cen22.int_of_cong hα
  have iq : ‖(qq : C7)‖ ≤ 1 := Cen22.int_of_cong hβ
  have ig : ‖(gq : C7)‖ ≤ 1 := Cen22.int_of_cong hγ
  have na : ‖(tq : C7) * (pq : C7)‖ < 1 := slt_mul_right htq1 ip
  have nb : ‖1 + (tq : C7) * (qq : C7) - 1‖ < 1 := by
    have e : 1 + (tq : C7) * (qq : C7) - 1 = (tq : C7) * (qq : C7) := by ring
    rw [e]
    exact slt_mul_right htq1 iq
  have nd : ‖(tq : C7) * (gq : C7)‖ < 1 := slt_mul_right htq1 ig
  have hupC : ‖hessDet ((tq : C7) * (pq : C7)) (1 + (tq : C7) * (qq : C7))
      ((tq : C7) * (gq : C7)) (emb σ (x / (1 - x))) (emb σ (y / (1 - y)))‖ < 1 :=
    Ent24.unit_row na nb nd (Lemma223.isRat_rat Bq) (Lemma223.isRat_rat Cq)
      (Lemma223.isRat_rat rq) hpole7 aX bX1 aY bY1 hl1c (hlc 2 (by simp)) (hlc 3 (by simp))
  by_cases h2 : (Ent24.pairOut α β γ u).1 = 2
  · -- an isolated point
    have hupK : ‖emb σ (hessDet ((tq : K) * (pq : K)) (1 + (tq : K) * (qq : K))
        ((tq : K) * (gq : K)) (x / (1 - x)) (y / (1 - y)))‖ < 1 := by
      rw [eDet]
      exact hupC
    exact Ent24.iso_excluded hd hu h2 hdeg hm tq pq qq gq Bq Cq hea heb hC0 hx1 hy1 E1 hl ht
      hα hβ hγ hτ hB σ aX aX1 aY aY1 hlow hupK
  · -- no residue point
    have hlowC : ‖(tq : C7)‖ ≤ ‖hessDet ((tq : C7) * (pq : C7)) (1 + (tq : C7) * (qq : C7))
        ((tq : C7) * (gq : C7)) (emb σ (x / (1 - x))) (emb σ (y / (1 - y)))‖ := by
      rw [← eDet]
      exact hlow
    obtain ⟨T, S, hTD, hSD, uT, iS, hneed⟩ := Ent24.mid_row hd hu htqC0 htq1 hα hβ hγ hC hτ hB
      aX bX1 aY (fun j hj => Asm22.Psi_zero (hlc j hj)) hlowC hupC
    exact Ent24.need_empty ho h2 hneed

/-! ## The two boundary pairs -/

/-- **The boundary pair `((0 : 0 : 1), 0)`** in the coordinates of this file. -/
theorem bdry_zero (hdeg : Module.finrank ℚ K ≤ 41) {m : ℕ} {ea eb ed : ℤ}
    (hm : Nat.Coprime 7 m) (tq pq qq gq Bq Cq rq : ℚ) (hea : tq * pq * m = ea)
    (heb : (1 + tq * qq) * m = eb) (hed : tq * gq * m = ed) (hC0 : Cq ≠ 0) {x y : K}
    (hgen : Algebra.adjoin ℚ {x, y} = ⊤) (hx1 : x ≠ 1) (hy1 : y ≠ 1)
    (E1 : (1 - x) ^ m = x ^ ea * y ^ eb) (E2 : (1 - y) ^ m = x ^ eb * y ^ ed)
    (gX : Thm221.IsGlobalUnit (x / (1 - x))) (gX1 : Thm221.IsGlobalUnit (1 + x / (1 - x)))
    (gY : Thm221.IsGlobalUnit (y / (1 - y))) (gY1 : Thm221.IsGlobalUnit (1 + y / (1 - y)))
    (hl1 : lam ((tq : K) * (pq : K)) (1 + (tq : K) * (qq : K)) ((tq : K) * (gq : K)) (Bq : K)
      (Cq : K) (x / (1 - x)) (y / (1 - y)) 1 = (rq : K))
    (hl : ∀ j ∈ [2, 3, 4],
      lam ((tq : K) * (pq : K)) (1 + (tq : K) * (qq : K)) ((tq : K) * (gq : K)) (Bq : K) (Cq : K)
        (x / (1 - x)) (y / (1 - y)) j = 0)
    (ρ : K →+* ℝ) (htq0 : tq ≠ 0) (htq1 : ‖(tq : C7)‖ < 1) (hp : ‖(pq : C7)‖ < 1)
    (hq : ‖(qq : C7)‖ < 1) (hg : ‖(gq : C7) - 1‖ < 1) (hτ : ‖(Cq : C7)⁻¹‖ < 1)
    (hB : ‖(Cq : C7)⁻¹ * (Bq : C7)‖ < 1) : False := by
  have ug : ‖(gq : C7)‖ = 1 := unit_of_one hg
  have htqC0 : (tq : C7) ≠ 0 := Rat.cast_ne_zero.mpr htq0
  have hg0 : gq ≠ 0 := by
    intro h
    rw [h, Rat.cast_zero, norm_zero] at ug
    exact zero_ne_one ug
  have hl1' : lam ((tq * pq : ℚ) : K) ((1 + tq * qq : ℚ) : K) ((tq * gq : ℚ) : K) (Bq : K)
      (Cq : K) (x / (1 - x)) (y / (1 - y)) 1 = (rq : K) := by
    simp only [Rat.cast_mul, Rat.cast_add, Rat.cast_one]
    exact hl1
  have hl' : ∀ j ∈ [2, 3, 4], lam ((tq * pq : ℚ) : K) ((1 + tq * qq : ℚ) : K)
      ((tq * gq : ℚ) : K) (Bq : K) (Cq : K) (x / (1 - x)) (y / (1 - y)) j = 0 := by
    intro j hj
    simp only [Rat.cast_mul, Rat.cast_add, Rat.cast_one]
    exact hl j hj
  have ht' : ‖((tq * gq : ℚ) : C7)‖ < 1 := by
    rw [Rat.cast_mul]
    exact slt_mul_right htq1 ug.le
  have hu' : ‖uB 0 (Bq : C7) (Cq : C7)‖ < 1 := by
    have e : ((Bq : C7) - 1) * (Cq : C7)⁻¹ = (Cq : C7)⁻¹ * (Bq : C7) - (Cq : C7)⁻¹ := by ring
    rw [uB_zero, e]
    exact slt_sub hB hτ
  have hea' : ‖((tq * pq : ℚ) : C7) / ((tq * gq : ℚ) : C7) -
      BP.ell 0 (uB 0 (Bq : C7) (Cq : C7)) ^ 2‖ < 1 := by
    have e : ((tq * pq : ℚ) : C7) / ((tq * gq : ℚ) : C7) = (pq : C7) / (gq : C7) := by
      rw [Rat.cast_mul, Rat.cast_mul, mul_div_mul_left _ _ htqC0]
    rw [BP.ell_zero, e]
    refine slt_sub ?_ ?_
    · rw [norm_div_unit _ ug]
      exact hp
    · rw [norm_pow]
      exact pow_lt_one₀ (norm_nonneg _) hu' (by norm_num)
  have heb' : ‖(((1 + tq * qq : ℚ) : C7) - 1) / ((tq * gq : ℚ) : C7) -
      BP.ell 0 (uB 0 (Bq : C7) (Cq : C7))‖ < 1 := by
    have e : (((1 + tq * qq : ℚ) : C7) - 1) / ((tq * gq : ℚ) : C7) = (qq : C7) / (gq : C7) := by
      rw [Rat.cast_add, Rat.cast_one, Rat.cast_mul, Rat.cast_mul, add_sub_cancel_left,
        mul_div_mul_left _ _ htqC0]
    rw [BP.ell_zero, e]
    refine slt_sub ?_ hu'
    rw [norm_div_unit _ ug]
    exact hq
  exact bp_closed (z := 0) (Or.inl rfl) hdeg hm (tq * pq) (1 + tq * qq) (tq * gq) Bq Cq rq hea
    heb hed (mul_ne_zero htq0 hg0) hC0 hgen hx1 hy1 E1 E2 hl1' hl' gX gX1 gY gY1 ρ ht' hu' hτ
    hea' heb'

/-- **The boundary pair `((1 : −1 : 1), −1)`** in the coordinates of this file. -/
theorem bdry_one (hdeg : Module.finrank ℚ K ≤ 41) {m : ℕ} {ea eb ed : ℤ}
    (hm : Nat.Coprime 7 m) (tq pq qq gq Bq Cq rq : ℚ) (hea : tq * pq * m = ea)
    (heb : (1 + tq * qq) * m = eb) (hed : tq * gq * m = ed) (hC0 : Cq ≠ 0) {x y : K}
    (hgen : Algebra.adjoin ℚ {x, y} = ⊤) (hx1 : x ≠ 1) (hy1 : y ≠ 1)
    (E1 : (1 - x) ^ m = x ^ ea * y ^ eb) (E2 : (1 - y) ^ m = x ^ eb * y ^ ed)
    (gX : Thm221.IsGlobalUnit (x / (1 - x))) (gX1 : Thm221.IsGlobalUnit (1 + x / (1 - x)))
    (gY : Thm221.IsGlobalUnit (y / (1 - y))) (gY1 : Thm221.IsGlobalUnit (1 + y / (1 - y)))
    (hl1 : lam ((tq : K) * (pq : K)) (1 + (tq : K) * (qq : K)) ((tq : K) * (gq : K)) (Bq : K)
      (Cq : K) (x / (1 - x)) (y / (1 - y)) 1 = (rq : K))
    (hl : ∀ j ∈ [2, 3, 4],
      lam ((tq : K) * (pq : K)) (1 + (tq : K) * (qq : K)) ((tq : K) * (gq : K)) (Bq : K) (Cq : K)
        (x / (1 - x)) (y / (1 - y)) j = 0)
    (ρ : K →+* ℝ) (htq0 : tq ≠ 0) (htq1 : ‖(tq : C7)‖ < 1) (hp : ‖(pq : C7) - 1‖ < 1)
    (hq : ‖(qq : C7) + 1‖ < 1) (hg : ‖(gq : C7) - 1‖ < 1) (hτ : ‖(Cq : C7)⁻¹‖ < 1)
    (hB : ‖(Cq : C7)⁻¹ * (Bq : C7) + 1‖ < 1) : False := by
  have ug : ‖(gq : C7)‖ = 1 := unit_of_one hg
  have htqC0 : (tq : C7) ≠ 0 := Rat.cast_ne_zero.mpr htq0
  have hgC0 : (gq : C7) ≠ 0 := Val7.ne_zero_of_unit ug
  have hg0 : gq ≠ 0 := by
    intro h
    rw [h, Rat.cast_zero, norm_zero] at ug
    exact zero_ne_one ug
  have hl1' : lam ((tq * pq : ℚ) : K) ((1 + tq * qq : ℚ) : K) ((tq * gq : ℚ) : K) (Bq : K)
      (Cq : K) (x / (1 - x)) (y / (1 - y)) 1 = (rq : K) := by
    simp only [Rat.cast_mul, Rat.cast_add, Rat.cast_one]
    exact hl1
  have hl' : ∀ j ∈ [2, 3, 4], lam ((tq * pq : ℚ) : K) ((1 + tq * qq : ℚ) : K)
      ((tq * gq : ℚ) : K) (Bq : K) (Cq : K) (x / (1 - x)) (y / (1 - y)) j = 0 := by
    intro j hj
    simp only [Rat.cast_mul, Rat.cast_add, Rat.cast_one]
    exact hl j hj
  have ht' : ‖((tq * gq : ℚ) : C7)‖ < 1 := by
    rw [Rat.cast_mul]
    exact slt_mul_right htq1 ug.le
  obtain ⟨w, hw⟩ : ∃ w : C7, w = uB 1 (Bq : C7) (Cq : C7) := ⟨_, rfl⟩
  have hu' : ‖w‖ < 1 := by
    have e : (Bq : C7) * (Cq : C7)⁻¹ + 1 = (Cq : C7)⁻¹ * (Bq : C7) + 1 := by ring
    rw [hw, uB_one, e]
    exact hB
  have hea' : ‖((tq * pq : ℚ) : C7) / ((tq * gq : ℚ) : C7) - BP.ell 1 w ^ 2‖ < 1 := by
    have e : ((tq * pq : ℚ) : C7) / ((tq * gq : ℚ) : C7) = (pq : C7) / (gq : C7) := by
      rw [Rat.cast_mul, Rat.cast_mul, mul_div_mul_left _ _ htqC0]
    have e2 : (pq : C7) / (gq : C7) - (w - 1) ^ 2 =
        ((pq : C7) - (gq : C7)) / (gq : C7) - w * (w - 2) := by
      rw [sub_div, div_self hgC0]
      ring
    have e3 : (pq : C7) - (gq : C7) = ((pq : C7) - 1) - ((gq : C7) - 1) := by ring
    rw [BP.ell_one, e, e2]
    refine slt_sub ?_ ?_
    · rw [norm_div_unit _ ug, e3]
      exact slt_sub hp hg
    · exact slt_mul_right hu' (nle_sub' hu'.le Val7.norm_two.le)
  have heb' : ‖(((1 + tq * qq : ℚ) : C7) - 1) / ((tq * gq : ℚ) : C7) - BP.ell 1 w‖ < 1 := by
    have e : (((1 + tq * qq : ℚ) : C7) - 1) / ((tq * gq : ℚ) : C7) = (qq : C7) / (gq : C7) := by
      rw [Rat.cast_add, Rat.cast_one, Rat.cast_mul, Rat.cast_mul, add_sub_cancel_left,
        mul_div_mul_left _ _ htqC0]
    have e2 : (qq : C7) / (gq : C7) - (w - 1) =
        ((qq : C7) + (gq : C7)) / (gq : C7) - w := by
      rw [add_div, div_self hgC0]
      ring
    have e3 : (qq : C7) + (gq : C7) = ((qq : C7) + 1) + ((gq : C7) - 1) := by ring
    rw [BP.ell_one, e, e2]
    refine slt_sub ?_ hu'
    rw [norm_div_unit _ ug, e3]
    exact slt_add hq hg
  rw [hw] at hu' hea' heb'
  exact bp_closed (z := 1) (Or.inr rfl) hdeg hm (tq * pq) (1 + tq * qq) (tq * gq) Bq Cq rq hea
    heb hed (mul_ne_zero htq0 hg0) hC0 hgen hx1 hy1 E1 E2 hl1' hl' gX gX1 gY gY1 ρ ht' hu' hτ
    hea' heb'

/-! ## The bound four for one pair of directions -/

set_option maxHeartbeats 2000000 in
/-- **Theorem 24.8 in the chart of a pair** `(α, β, γ; u)`. Let `K = ℚ(x, y)` be a number field
of degree at most `41`, where `(x, y)` is a solution of the Nahm equations of the matrix
`(tp, 1 + tq; 1 + tq, tg)` (`ea = tpm`, `eb = (1 + tq)m`, `ed = tgm`, `m` prime to `7`) with
`X, 1 + X, Y, 1 + Y` global units, `D ≠ 0`, `λ₁ = r ∈ ℚ`, `λ₂ = λ₃ = λ₄ = 0` and a real
embedding; `t, p, q, g, B, C` are rational with `‖t‖ = 7^{-(k+1)}`, `(p, q, g) ≡ (α, β, γ)` one of
the `57` directions, a pole of `C` and `B/C ≡ u ∈ 𝔽₇`. Then `[K : ℚ] ≤ 4`. -/
theorem pair_finrank {α β γ u : ℕ} (hd : (α, β, γ) ∈ Ent24.dirs57) (hu : u < 7)
    (hdeg : Module.finrank ℚ K ≤ 41) {m : ℕ} {ea eb ed : ℤ} (hm : Nat.Coprime 7 m)
    (tq pq qq gq Bq Cq rq : ℚ) {k : ℕ} (hea : tq * pq * m = ea) (heb : (1 + tq * qq) * m = eb)
    (hed : tq * gq * m = ed) (hC0 : Cq ≠ 0) {x y : K} (hgen : Algebra.adjoin ℚ {x, y} = ⊤)
    (hx1 : x ≠ 1) (hy1 : y ≠ 1)
    (E1 : (1 - x) ^ m = x ^ ea * y ^ eb) (E2 : (1 - y) ^ m = x ^ eb * y ^ ed)
    (gX : Thm221.IsGlobalUnit (x / (1 - x))) (gX1 : Thm221.IsGlobalUnit (1 + x / (1 - x)))
    (gY : Thm221.IsGlobalUnit (y / (1 - y))) (gY1 : Thm221.IsGlobalUnit (1 + y / (1 - y)))
    (hl1 : lam ((tq : K) * (pq : K)) (1 + (tq : K) * (qq : K)) ((tq : K) * (gq : K)) (Bq : K)
      (Cq : K) (x / (1 - x)) (y / (1 - y)) 1 = (rq : K))
    (hl : ∀ j ∈ [2, 3, 4],
      lam ((tq : K) * (pq : K)) (1 + (tq : K) * (qq : K)) ((tq : K) * (gq : K)) (Bq : K) (Cq : K)
        (x / (1 - x)) (y / (1 - y)) j = 0)
    (ρ : K →+* ℝ)
    (ht : ‖(tq : C7)‖ = (7⁻¹ : ℝ) ^ (k + 1)) (hα : ‖(pq : C7) - (α : C7)‖ < 1)
    (hβ : ‖(qq : C7) - (β : C7)‖ < 1) (hγ : ‖(gq : C7) - (γ : C7)‖ < 1)
    (hτ : ‖(Cq : C7)⁻¹‖ < 1) (hB : ‖(Cq : C7)⁻¹ * (Bq : C7) - (u : C7)‖ < 1)
    (hD0 : hessDet ((tq : K) * (pq : K)) (1 + (tq : K) * (qq : K)) ((tq : K) * (gq : K))
      (x / (1 - x)) (y / (1 - y)) ≠ 0) :
    Module.finrank ℚ K ≤ 4 := by
  classical
  have hm0 : m ≠ 0 := by
    intro h0
    rw [h0] at hm
    exact absurd hm (by decide)
  have hpos : (0 : ℝ) < (7⁻¹ : ℝ) ^ (k + 1) := by positivity
  have hlt1 : (7⁻¹ : ℝ) ^ (k + 1) < 1 := pow_lt_one₀ (by norm_num) (by norm_num) (by omega)
  have htq0 : tq ≠ 0 := by
    intro h
    rw [h, Rat.cast_zero, norm_zero] at ht
    exact absurd ht hpos.ne
  have htq1 : ‖(tq : C7)‖ < 1 := by
    rw [ht]
    exact hlt1
  have iq : ‖(qq : C7)‖ ≤ 1 := Cen22.int_of_cong hβ
  have iB : ‖(Cq : C7)⁻¹ * (Bq : C7)‖ ≤ 1 := Cen22.int_of_cong hB
  -- the exact conic
  by_cases hxy : x + y - 1 = 0
  · have hne : ¬ (pq = 0 ∧ qq = 0 ∧ gq = 0) := by
      rintro ⟨hp, hq, hg⟩
      rw [hp, Rat.cast_zero, zero_sub, norm_neg] at hα
      rw [hq, Rat.cast_zero, zero_sub, norm_neg] at hβ
      rw [hg, Rat.cast_zero, zero_sub, norm_neg] at hγ
      rcases dir_ne_zero (α, β, γ) hd with h | h | h
      · have h' : ‖(α : C7)‖ = 1 := Ent24.unit_nat h
        rw [h'] at hα
        exact lt_irrefl 1 hα
      · have h' : ‖(β : C7)‖ = 1 := Ent24.unit_nat h
        rw [h'] at hβ
        exact lt_irrefl 1 hβ
      · have h' : ‖(γ : C7)‖ = 1 := Ent24.unit_nat h
        rw [h'] at hγ
        exact lt_irrefl 1 hγ
    have hb : 1 + tq * qq ≠ 0 := by
      intro h
      have h' : (tq : C7) * (qq : C7) = -1 := by
        have h2 := congrArg (fun r : ℚ => (r : C7)) h
        simp only [Rat.cast_add, Rat.cast_one, Rat.cast_mul, Rat.cast_zero] at h2
        linear_combination h2
      have h3 : ‖(tq : C7) * (qq : C7)‖ < 1 := slt_mul_right htq1 iq
      rw [h', norm_neg, norm_one] at h3
      exact lt_irrefl 1 h3
    have hxy1 : x + y = 1 := by linear_combination hxy
    exact conic_closed hm0 tq pq qq gq Bq Cq rq hea heb hed htq0 hne hb hgen hx1 hy1 hxy1 E1 E2
      gX1 gY1 ρ hD0 hl1
  -- off the conic
  have hc := card_embeddings (K := K)
  by_cases ho : (Ent24.pairOut α β γ u).1 = 1
  · rcases flat_cases hd hu ho with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨hr, hc5, hcg⟩
    · -- the boundary pair `((0 : 0 : 1), 0)`
      exfalso
      rw [Nat.cast_zero, sub_zero] at hα hβ hB
      rw [Nat.cast_one] at hγ
      exact bdry_zero hdeg hm tq pq qq gq Bq Cq rq hea heb hed hC0 hgen hx1 hy1 E1 E2 gX gX1 gY
        gY1 hl1 hl ρ htq0 htq1 hα hβ hγ hτ hB
    · -- the boundary pair `((1 : −1 : 1), −1)`
      exfalso
      rw [Nat.cast_one] at hα hγ
      exact bdry_one hdeg hm tq pq qq gq Bq Cq rq hea heb hed hC0 hgen hx1 hy1 E1 E2 gX gX1 gY
        gY1 hl1 hl ρ htq0 htq1 hα (add_one_of_six hβ) hγ hτ (add_one_of_six hB)
    · -- a flat pair of a rank-one direction: three deep embeddings and one other
      have h3 := Ent24.deep_card_le_three hd hdeg hm tq pq qq gq Bq Cq rq hea heb hed hC0 hgen
        hx1 hy1 hxy E1 E2 gX gX1 gY gY1 hl1 hl ht hα hβ hγ hτ iB hD0
      have h1 := FP.flat_card_le_one hd hr hc5 ho hm tq pq qq gq Bq Cq rq hea heb hed hC0 hgen
        hx1 hy1 hxy E1 E2 gX gX1 gY gY1 hl1 hl ht hα hβ hγ (cong_mul hβ hγ hcg) hτ hB
      refine le_trans ?_ (le_trans (Nat.add_le_add h3 h1) (by norm_num))
      refine le_trans ?_ (Finset.card_union_le _ _)
      rw [← hc, ← Finset.card_univ]
      refine Finset.card_le_card fun σ _ => ?_
      by_cases h : ‖emb σ (hessDet ((tq : K) * (pq : K)) (1 + (tq : K) * (qq : K))
          ((tq : K) * (gq : K)) (x / (1 - x)) (y / (1 - y)))‖ < ‖(tq : C7)‖
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ σ, h⟩)
      · exact Finset.mem_union_right _
          (Finset.mem_filter.mpr ⟨Finset.mem_univ σ, not_lt.mp h⟩)
  · -- the pair is not flat: every embedding is deep
    have hdeep : ∀ σ : K →ₐ[ℚ] PadicAlgCl 7,
        ‖emb σ (hessDet ((tq : K) * (pq : K)) (1 + (tq : K) * (qq : K)) ((tq : K) * (gq : K))
          (x / (1 - x)) (y / (1 - y)))‖ < ‖(tq : C7)‖ := fun σ =>
      not_le.mp fun hlow => mid_none hd hu ho hdeg hm tq pq qq gq Bq Cq rq hea heb hC0 hx1 hy1 E1
        gX gX1 gY gY1 hl1 hl ht hα hβ hγ hτ hB σ hlow
    by_cases hr : (α, β, γ) ∈ Ent24.rk5
    · have h3 := Ent24.deep_card_le_three hd hdeg hm tq pq qq gq Bq Cq rq hea heb hed hC0 hgen
        hx1 hy1 hxy E1 E2 gX gX1 gY gY1 hl1 hl ht hα hβ hγ hτ iB hD0
      refine le_trans ?_ (le_trans h3 (by norm_num))
      rw [← hc, ← Finset.card_univ]
      exact Finset.card_le_card fun σ _ =>
        Finset.mem_filter.mpr ⟨Finset.mem_univ σ, hdeep σ⟩
    · exfalso
      have hpos' : 0 < Fintype.card (K →ₐ[ℚ] PadicAlgCl 7) := by
        rw [hc]
        exact Module.finrank_pos
      obtain ⟨σ0⟩ := Fintype.card_pos_iff.mp hpos'
      exact hr (Ent24.deep_row_emb hd hdeg hm tq pq qq gq Bq Cq hea heb hed hC0 hx1 hy1 E1 E2 gX
        gX1 gY gY1 hl ht hα hβ hγ hτ iB σ0 hD0 (hdeep σ0)).1

end Field

end NahmDR.Asm24
