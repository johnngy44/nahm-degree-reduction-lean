import NahmDR.Ent24Uniq
import NahmDR.Ent24ExclData
import NahmDR.Conj24b

/-!
# The isolated points of the entry table are excluded

"A complete classification of modular Nahm sums of rank two" (arXiv:2611.12868), Section 24.3:
"The excluded nonflat points have unique unramified lifts by their Jacobian test. At an
equal-depth place the power lemma instead forces ramification divisible by seven, provided
`42 ∤ e`. Thus these points cannot occur."

Here, for the `108` pairs of directions with a point (`Ent24PairDefs.pairOut`, outcome `2`):
a number field `K` of degree at most `41` has **no embedding into `ℚ̄₇` with a place in the rows
`0 < v(D) ≤ v(t)`** (`iso_excluded`). The argument uses two embeddings in place of an
unramified lift.

* At such a place, `(X, T, S) ≡ (x₀, T₀, S₀)` (`Ent24Uniq.place_point`) and `S₀` is prime to
  `7` (`Ent24ExclData.sUnitChk_ok`), so `‖x + y − 1‖ = ‖XY − 1‖ = ‖t‖`: equal depth.
* The first Nahm equation gives `W^{7^{k+1}} = (1 − (x + y − 1)/y)^m` for `W = x^A y^B`, and
  Lemma 24.2 (`BPDeep.val_seventh`, with the denominators of valuations bounded by the degree
  of `K`) gives `v(W − 1) = 1/7` (`EqPl.seventh`).
* A second embedding `σ₁` moves `W − 1` and has the same norms (`Conj24.two_conj_isom_val`). It
  is therefore a place of the same pair, in the same rows.
* The uniqueness of the place (`Ent24Uniq.entry_unique`) gives `σ₁ X = σ₀ X`, `σ₁ Y = σ₀ Y`,
  hence `σ₁ x = σ₀ x`, `σ₁ y = σ₀ y` and `σ₁ W = σ₀ W`: a contradiction.
-/

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

open NahmDR.Strassmann NahmDR.Branch7 NahmDR.Gauss7 NahmDR.Calc NahmDR.QPoly NahmDR.Univ
  NahmDR.Univ5 NahmDR.Deriv7 NahmDR.Soft24 NahmDR.Res22 NahmDR.Ncap NahmDR.Lemma223 NahmDR.BP

namespace NahmDR.Ent24

/-- At a pair with a point, `S₀` is not divisible by `7`. -/
theorem s_unit {α β γ u : ℕ} (hd : (α, β, γ) ∈ dirs57) (hu : u < 7)
    (ho : (pairOut α β γ u).1 = 2) : (pairOut α β γ u).2.2.2 % 7 ≠ 0 := by
  have h := sUnitChk_ok
  unfold sUnitChk at h
  have h1 : ((List.range 7).all fun u => sUnitO (pairOut α β γ u)) = true :=
    List.all_eq_true.mp h (α, β, γ) hd
  have h2 : sUnitO (pairOut α β γ u) = true := List.all_eq_true.mp h1 u (List.mem_range.mpr hu)
  unfold sUnitO at h2
  rw [Bool.or_eq_true] at h2
  rcases h2 with h3 | h3
  · rw [ho] at h3
    exact absurd h3 (by decide)
  · intro h0
    rw [h0] at h3
    exact absurd h3 (by decide)

namespace EqPl

variable {t p q g B τ X Y T S : C7}

set_option maxHeartbeats 1000000 in
/-- **An element of valuation `1/7` at a place at equal depth** (Lemma 24.2). If `S` is a unit,
`‖t‖ = 7^{-(k+1)}` and `(x, y)` satisfies the first Nahm equation, then `W = x^A y^B` has
`v(W − 1) = 1/7`, provided the valuation of `W − 1` has a denominator at most `41`. -/
theorem seventh (P : EqPl t p q g B τ X Y T S) (uS : ‖S‖ = 1) {k : ℕ}
    (ht : ‖t‖ = (7⁻¹ : ℝ) ^ (k + 1)) (ip : ‖p‖ ≤ 1) (iq : ‖q‖ ≤ 1) {x y : C7}
    (hXx : X * (1 - x) = x) (hYy : Y * (1 - y) = y) (u1X : ‖1 + X‖ = 1) (u1Y : ‖1 + Y‖ = 1)
    {m : ℕ} (hm : Nat.Coprime 7 m) {ea eb : ℤ} (hea : t * p * (m : C7) = (ea : C7))
    (heb : (1 + t * q) * (m : C7) = (eb : C7)) (E1 : (1 - x) ^ m = x ^ ea * y ^ eb) :
    ∃ A B : ℤ,
      (x ^ A * y ^ B - 1 ≠ 0 →
        ∃ n : ℕ, 1 ≤ n ∧ n ≤ 41 ∧ ∃ N : ℤ, (n : ℝ) * Val7.val (x ^ A * y ^ B - 1) = (N : ℝ)) →
      x ^ A * y ^ B - 1 ≠ 0 ∧ Val7.val (x ^ A * y ^ B - 1) = 1 / 7 := by
  have h1X : (1 + X) * (1 - x) = 1 := by linear_combination hXx
  have h1Y : (1 + Y) * (1 - y) = 1 := by linear_combination hYy
  have u1x : ‖1 - x‖ = 1 := by
    have h := congrArg norm h1X
    rw [norm_mul, u1X, one_mul, norm_one] at h
    exact h
  have u1y : ‖1 - y‖ = 1 := by
    have h := congrArg norm h1Y
    rw [norm_mul, u1Y, one_mul, norm_one] at h
    exact h
  have ux : ‖x‖ = 1 := by
    have h := congrArg norm hXx
    rw [norm_mul, P.hX, u1x, mul_one] at h
    exact h.symm
  have uy : ‖y‖ = 1 := by
    have h := congrArg norm hYy
    rw [norm_mul, P.hY, u1y, mul_one] at h
    exact h.symm
  have hy0 : y ≠ 0 := Val7.ne_zero_of_unit uy
  -- equal depth
  have nXY : ‖X * Y - 1‖ = ‖t‖ := by
    have h := congrArg norm P.hSD
    rw [norm_mul, uS, one_mul, P.nD] at h
    exact h.symm
  have hsXY : x + y - 1 = (X * Y - 1) * ((1 - x) * (1 - y)) := by
    linear_combination (-(Y * (1 - y))) * hXx - x * hYy
  have u11 : ‖(1 - x) * (1 - y)‖ = 1 := by rw [norm_mul, u1x, u1y, one_mul]
  have ns : ‖x + y - 1‖ = ‖t‖ := by rw [hsXY, BPDeep.mul_unit u11, nXY]
  have hlt1 : (7⁻¹ : ℝ) ^ (k + 1) < 1 := pow_lt_one₀ (by norm_num) (by norm_num) (by omega)
  have hs1 : ‖x + y - 1‖ < 1 := by
    rw [ns, ht]
    exact hlt1
  -- the integers
  have um : ‖(m : C7)‖ = 1 := C7.norm_natCast_eq_one hm
  have nα : ‖(ea : C7)‖ ≤ (7⁻¹ : ℝ) ^ (k + 1) := by
    rw [← hea, ← ht, norm_mul, um, mul_one]
    exact Frob24.mul_small le_rfl ip
  obtain ⟨A, hA⟩ := BPDeep.int_div nα
  have hβC : ((eb - (m : ℤ) : ℤ) : C7) = t * q * (m : C7) := by
    rw [Int.cast_sub, Int.cast_natCast, ← heb]
    ring
  have nβ : ‖((eb - (m : ℤ) : ℤ) : C7)‖ ≤ (7⁻¹ : ℝ) ^ (k + 1) := by
    rw [hβC, ← ht, norm_mul, um, mul_one]
    exact Frob24.mul_small le_rfl iq
  obtain ⟨B, hB⟩ := BPDeep.int_div nβ
  -- `W^{7^{k+1}} = (1 − (x + y − 1)/y)^m`, and Lemma 24.2
  have e1 := BPDeep.W1_pow hy0 E1 hA hB
  have hU1 : ‖(1 - (x + y - 1) / y) ^ m - 1‖ = (7⁻¹ : ℝ) ^ (k + 1) :=
    (BPDeep.norm_U hm hs1 uy).trans (ns.trans ht)
  have uW1 : ‖x ^ A * y ^ B‖ = 1 := by
    rw [norm_mul, Frob24.unit_zpow ux A, Frob24.unit_zpow uy B, one_mul]
  exact ⟨A, B, fun hden => BPDeep.val_seventh uW1 e1 hU1 hden⟩

end EqPl

section Field

variable {K : Type*} [Field K] [CharZero K] [FiniteDimensional ℚ K]

set_option maxHeartbeats 2000000 in
/-- **No place over an isolated point.** Let `(α, β, γ; u)` be a pair with a point. Let `K` be
a number field of degree at most `41`, and `(x, y) ∈ K²` a solution of the first Nahm equation
of the matrix `(tp, 1 + tq; 1 + tq, tg)` (`ea = tpm`, `eb = (1 + tq)m`, `m` prime to `7`) with
`λ₂ = λ₃ = λ₄ = 0`, for rational `t, p, q, g, B, C` with `‖t‖ = 7^{-(k+1)}`,
`(p, q, g) ≡ (α, β, γ)`, a pole of `C` and `B/C ≡ u`. Then no embedding `σ : K → ℚ̄₇` has
`X, 1 + X, Y, 1 + Y` units and `‖t‖ ≤ ‖D‖ < 1`. -/
theorem iso_excluded {α β γ u : ℕ} (hd : (α, β, γ) ∈ dirs57) (hu : u < 7)
    (ho : (pairOut α β γ u).1 = 2) (hdeg : Module.finrank ℚ K ≤ 41) {m : ℕ} {ea eb : ℤ}
    (hm : Nat.Coprime 7 m) (tq pq qq gq Bq Cq : ℚ) {k : ℕ} (hea : tq * pq * m = ea)
    (heb : (1 + tq * qq) * m = eb) (hC0 : Cq ≠ 0) {x y : K} (hx1 : x ≠ 1) (hy1 : y ≠ 1)
    (E1 : (1 - x) ^ m = x ^ ea * y ^ eb)
    (hl : ∀ j ∈ [2, 3, 4],
      lam ((tq : K) * (pq : K)) (1 + (tq : K) * (qq : K)) ((tq : K) * (gq : K)) (Bq : K) (Cq : K)
        (x / (1 - x)) (y / (1 - y)) j = 0)
    (ht : ‖(tq : C7)‖ = (7⁻¹ : ℝ) ^ (k + 1)) (hα : ‖(pq : C7) - (α : C7)‖ < 1)
    (hβ : ‖(qq : C7) - (β : C7)‖ < 1) (hγ : ‖(gq : C7) - (γ : C7)‖ < 1)
    (hτ : ‖(Cq : C7)⁻¹‖ < 1) (hB : ‖(Cq : C7)⁻¹ * (Bq : C7) - (u : C7)‖ < 1)
    (σ : K →ₐ[ℚ] PadicAlgCl 7) (aX : ‖emb σ (x / (1 - x))‖ = 1)
    (aX1 : ‖emb σ (1 + x / (1 - x))‖ = 1) (aY : ‖emb σ (y / (1 - y))‖ = 1)
    (aY1 : ‖emb σ (1 + y / (1 - y))‖ = 1)
    (hlow : ‖(tq : C7)‖ ≤
      ‖emb σ (hessDet ((tq : K) * (pq : K)) (1 + (tq : K) * (qq : K)) ((tq : K) * (gq : K))
        (x / (1 - x)) (y / (1 - y)))‖)
    (hup : ‖emb σ (hessDet ((tq : K) * (pq : K)) (1 + (tq : K) * (qq : K))
      ((tq : K) * (gq : K)) (x / (1 - x)) (y / (1 - y)))‖ < 1) : False := by
  have h1x : (1 : K) - x ≠ 0 := sub_ne_zero.mpr hx1.symm
  have h1y : (1 : K) - y ≠ 0 := sub_ne_zero.mpr hy1.symm
  have hXx : x / (1 - x) * (1 - x) = x := div_mul_cancel₀ x h1x
  have hYy : y / (1 - y) * (1 - y) = y := div_mul_cancel₀ y h1y
  -- the equations at every embedding
  have hD : ∀ σ' : K →ₐ[ℚ] PadicAlgCl 7,
      emb σ' (hessDet ((tq : K) * (pq : K)) (1 + (tq : K) * (qq : K)) ((tq : K) * (gq : K))
        (x / (1 - x)) (y / (1 - y))) =
      hessDet ((tq : C7) * (pq : C7)) (1 + (tq : C7) * (qq : C7)) ((tq : C7) * (gq : C7))
        (emb σ' (x / (1 - x))) (emb σ' (y / (1 - y))) := by
    intro σ'
    rw [map_hessDet (emb σ')]
    simp only [map_mul, map_add, map_one, map_ratCast]
  have hPsi : ∀ σ' : K →ₐ[ℚ] PadicAlgCl 7, ∀ j ∈ [2, 3, 4],
      Psi ((tq : C7) * (pq : C7)) (1 + (tq : C7) * (qq : C7)) ((tq : C7) * (gq : C7)) (Bq : C7)
        (Cq : C7) (emb σ' (x / (1 - x))) (emb σ' (y / (1 - y))) j = 0 := by
    intro σ' j hj
    have h := congrArg (emb σ') (hl j hj)
    rw [map_lam (emb σ'), map_zero (emb σ')] at h
    simp only [map_mul, map_add, map_one, map_ratCast] at h
    unfold Psi
    rw [h, mul_zero]
  have s1 : ∀ (σ' : K →ₐ[ℚ] PadicAlgCl 7) (z : K), emb σ' (1 + z) = 1 + emb σ' z :=
    fun σ' z => by rw [map_add (emb σ'), map_one (emb σ')]
  have eXx : ∀ σ' : K →ₐ[ℚ] PadicAlgCl 7,
      emb σ' (x / (1 - x)) * (1 - emb σ' x) = emb σ' x := by
    intro σ'
    have e := congrArg (emb σ') hXx
    rw [map_mul (emb σ'), map_sub (emb σ'), map_one (emb σ')] at e
    exact e
  have eYy : ∀ σ' : K →ₐ[ℚ] PadicAlgCl 7,
      emb σ' (y / (1 - y)) * (1 - emb σ' y) = emb σ' y := by
    intro σ'
    have e := congrArg (emb σ') hYy
    rw [map_mul (emb σ'), map_sub (emb σ'), map_one (emb σ')] at e
    exact e
  -- the rational data
  have hCC : (Cq : C7) ≠ 0 := Rat.cast_ne_zero.mpr hC0
  have hC : (Cq : C7)⁻¹ * (Cq : C7) = 1 := inv_mul_cancel₀ hCC
  have hpos : (0 : ℝ) < (7⁻¹ : ℝ) ^ (k + 1) := by positivity
  have hlt1 : (7⁻¹ : ℝ) ^ (k + 1) < 1 := pow_lt_one₀ (by norm_num) (by norm_num) (by omega)
  have ht0 : (tq : C7) ≠ 0 := by
    intro h0
    rw [h0, norm_zero] at ht
    exact absurd ht hpos.ne
  have htlt : ‖(tq : C7)‖ < 1 := by
    rw [ht]
    exact hlt1
  have ip : ‖(pq : C7)‖ ≤ 1 := Cen22.int_of_cong hα
  have iq : ‖(qq : C7)‖ ≤ 1 := Cen22.int_of_cong hβ
  have heaC : (tq : C7) * (pq : C7) * (m : C7) = (ea : C7) := by
    have h := congrArg (fun r : ℚ => (r : C7)) hea
    simp only [Rat.cast_mul, Rat.cast_natCast, Rat.cast_intCast] at h
    exact h
  have hebC : (1 + (tq : C7) * (qq : C7)) * (m : C7) = (eb : C7) := by
    have h := congrArg (fun r : ℚ => (r : C7)) heb
    simp only [Rat.cast_mul, Rat.cast_add, Rat.cast_one, Rat.cast_natCast,
      Rat.cast_intCast] at h
    exact h
  -- the place at `σ`
  have bX1 : ‖1 + emb σ (x / (1 - x))‖ = 1 := by
    rw [← s1]
    exact aX1
  have bY1 : ‖1 + emb σ (y / (1 - y))‖ = 1 := by
    rw [← s1]
    exact aY1
  have hlow' : ‖(tq : C7)‖ ≤
      ‖hessDet ((tq : C7) * (pq : C7)) (1 + (tq : C7) * (qq : C7)) ((tq : C7) * (gq : C7))
        (emb σ (x / (1 - x))) (emb σ (y / (1 - y)))‖ := by
    rw [← hD σ]
    exact hlow
  have hup' : ‖hessDet ((tq : C7) * (pq : C7)) (1 + (tq : C7) * (qq : C7))
      ((tq : C7) * (gq : C7)) (emb σ (x / (1 - x))) (emb σ (y / (1 - y)))‖ < 1 := by
    rw [← hD σ]
    exact hup
  obtain ⟨T, S, P, cX, cT, cS⟩ :=
    place_point hd hu ho ht0 htlt hα hβ hγ hC hτ hB aX bX1 aY (hPsi σ) hlow' hup'
  -- `S` is a unit
  have hS0 := s_unit hd hu ho
  have uS0 : ‖(((pairOut α β γ u).2.2.2 : ℕ) : C7)‖ = 1 :=
    C7.norm_natCast_eq_one ((Nat.Prime.coprime_iff_not_dvd Nat.prime_seven).mpr
      fun hdvd => hS0 (Nat.mod_eq_zero_of_dvd hdvd))
  have uS : ‖S‖ = 1 := Cen22.unit_of_cong uS0 cS
  -- an element of valuation `1/7`
  have E1c : (1 - emb σ x) ^ m = emb σ x ^ ea * emb σ y ^ eb := by
    have e := congrArg (emb σ) E1
    simpa only [map_pow, map_sub, map_one, map_mul, map_zpow₀] using e
  obtain ⟨A, B, hW⟩ :=
    P.seventh uS ht ip iq (eXx σ) (eYy σ) bX1 bY1 hm heaC hebC E1c
  have eW : ∀ σ' : K →ₐ[ℚ] PadicAlgCl 7,
      emb σ' (x ^ A * y ^ B - 1) = emb σ' x ^ A * emb σ' y ^ B - 1 := by
    intro σ'
    simp only [map_sub, map_mul, map_one, map_zpow₀]
  have hden : emb σ x ^ A * emb σ y ^ B - 1 ≠ 0 →
      ∃ n : ℕ, 1 ≤ n ∧ n ≤ 41 ∧ ∃ N : ℤ,
        (n : ℝ) * Val7.val (emb σ x ^ A * emb σ y ^ B - 1) = (N : ℝ) := by
    intro h0
    have hw : x ^ A * y ^ B - 1 ≠ 0 := by
      intro h
      have e := eW σ
      rw [h, map_zero (emb σ)] at e
      exact h0 e.symm
    obtain ⟨n, hn1, hn, N, hN⟩ := Ram24.val_denom_emb σ hw
    rw [eW σ] at hN
    exact ⟨n, hn1, hn.trans hdeg, N, hN⟩
  obtain ⟨-, hWv⟩ := hW hden
  have hv : Val7.val (emb σ (x ^ A * y ^ B - 1)) = 1 / 7 := by
    rw [eW σ]
    exact hWv
  -- a second embedding with the same norms
  obtain ⟨σ₁, hne, hnorm⟩ := Conj24.two_conj_isom_val σ (x ^ A * y ^ B - 1) hv
  have cX1 : ‖emb σ₁ (x / (1 - x))‖ = 1 := (hnorm _).trans aX
  have cY1 : ‖emb σ₁ (y / (1 - y))‖ = 1 := (hnorm _).trans aY
  have cX11 : ‖1 + emb σ₁ (x / (1 - x))‖ = 1 := by
    rw [← s1, hnorm]
    exact aX1
  have hlow1 : ‖(tq : C7)‖ ≤
      ‖hessDet ((tq : C7) * (pq : C7)) (1 + (tq : C7) * (qq : C7)) ((tq : C7) * (gq : C7))
        (emb σ₁ (x / (1 - x))) (emb σ₁ (y / (1 - y)))‖ := by
    rw [← hD σ₁, hnorm]
    exact hlow
  have hup1 : ‖hessDet ((tq : C7) * (pq : C7)) (1 + (tq : C7) * (qq : C7))
      ((tq : C7) * (gq : C7)) (emb σ₁ (x / (1 - x))) (emb σ₁ (y / (1 - y)))‖ < 1 := by
    rw [← hD σ₁, hnorm]
    exact hup
  -- the two places coincide
  obtain ⟨eX, eY⟩ := entry_unique hd hu ho ht0 htlt hα hβ hγ hC hτ hB aX bX1 aY (hPsi σ) hlow'
    hup' cX1 cX11 cY1 (hPsi σ₁) hlow1 hup1
  have u1 : (1 : C7) + emb σ (x / (1 - x)) ≠ 0 := Val7.ne_zero_of_unit bX1
  have u2 : (1 : C7) + emb σ (y / (1 - y)) ≠ 0 := Val7.ne_zero_of_unit bY1
  have ex : emb σ x = emb σ₁ x := by
    have h0 := eXx σ
    have h1 := eXx σ₁
    rw [← eX] at h1
    refine mul_right_cancel₀ u1 ?_
    linear_combination h1 - h0
  have ey : emb σ y = emb σ₁ y := by
    have h0 := eYy σ
    have h1 := eYy σ₁
    rw [← eY] at h1
    refine mul_right_cancel₀ u2 ?_
    linear_combination h1 - h0
  exact hne (by rw [eW σ₁, eW σ, ex, ey])

end Field

end NahmDR.Ent24
