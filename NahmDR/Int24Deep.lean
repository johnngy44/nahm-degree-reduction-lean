import NahmDR.Ent24Deep
import NahmDR.Int24Cusp

/-!
# The deep row for integral shifts

"A complete classification of modular Nahm sums of rank two" (arXiv:2611.12868), Proposition 15.6.
The matrix is `(tp, 1 + tq; 1 + tq, tg)` with `‖t‖ = 7^{-(k+1)}` and `(p, q, g) ≡ (α, β, γ)`, one
of the `57` directions; the shifts `B, C` are `7`-integral. The statements and proofs are those
of `Ent24Deep.lean` (`deep_row`, `deep_row_emb`), with the cusp equation `F(h) ≡ 0` at a deep
place supplied by `Cusp24.deep_cusp_int` (from `Ψ₂ = 0` alone) in place of `deep_cusp`.
-/

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

open NahmDR.Strassmann NahmDR.Branch7 NahmDR.Gauss7 NahmDR.Calc NahmDR.QPoly NahmDR.Univ
  NahmDR.Univ5 NahmDR.Deriv7 NahmDR.Soft24 NahmDR.Res22 NahmDR.Ncap NahmDR.Lemma223 NahmDR.BP

namespace NahmDR.Ent24

section Place

variable {t p q g B C X Y : C7}

set_option maxHeartbeats 2000000 in
/-- **The deep row at a point, integral shifts.** For the matrix `(tp, 1 + tq; 1 + tq, tg)` with
`‖t‖ = 7^{-(k+1)}`, `(p, q, g) ≡ (α, β, γ)` one of the `57` directions, `7`-integral shifts
`B, C`, a solution `(x, y)` of the Nahm equations with `X, 1 + X, Y, 1 + Y` units and
`Ψ₂ = Ψ₃ = Ψ₄ = 0`: if `0 < ‖D‖ < ‖t‖`, then `(α, β, γ)` is one of the five rank-one
directions, `gX ≡ q` and `‖x + y − 1‖ < ‖t‖` (the deep-entry conclusion: the case
`‖x + y − 1‖ = ‖t‖` needs a unit `L(X)`, and Lemma 24.3 gives `L(X) ≡ 0`). -/
theorem deep_row_int {α β γ : ℕ} (hd : (α, β, γ) ∈ dirs57) (ht0 : t ≠ 0) {k : ℕ}
    (ht : ‖t‖ = (7⁻¹ : ℝ) ^ (k + 1)) (hα : ‖p - (α : C7)‖ < 1) (hβ : ‖q - (β : C7)‖ < 1)
    (hγ : ‖g - (γ : C7)‖ < 1) (iB : ‖B‖ ≤ 1) (iC : ‖C‖ ≤ 1)
    (hX : ‖X‖ = 1) (hX1 : ‖1 + X‖ = 1) (hY : ‖Y‖ = 1) (hY1 : ‖1 + Y‖ = 1)
    (hΨ : ∀ j ∈ [2, 3, 4], Psi (t * p) (1 + t * q) (t * g) B C X Y j = 0)
    (hD0 : hessDet (t * p) (1 + t * q) (t * g) X Y ≠ 0)
    (hdeep : ‖hessDet (t * p) (1 + t * q) (t * g) X Y‖ < ‖t‖) {x y : C7}
    (hXx : X * (1 - x) = x) (hYy : Y * (1 - y) = y) {m : ℕ} (hm : Nat.Coprime 7 m)
    {ea eb ed : ℤ} (hea : t * p * (m : C7) = (ea : C7))
    (heb : (1 + t * q) * (m : C7) = (eb : C7)) (hed : t * g * (m : C7) = (ed : C7))
    (E1 : (1 - x) ^ m = x ^ ea * y ^ eb) (E2 : (1 - y) ^ m = x ^ eb * y ^ ed)
    (hden : ∀ N1 N2 : ℤ, x ^ N1 * y ^ N2 - 1 ≠ 0 →
      ∃ n : ℕ, 1 ≤ n ∧ n ≤ 41 ∧ ∃ N : ℤ,
        (n : ℝ) * Val7.val (x ^ N1 * y ^ N2 - 1) = (N : ℝ))
    {f : ℕ} (hper : ‖x ^ 7 ^ (f + 1) - x‖ < 1) :
    (α, β, γ) ∈ rk5 ∧ ‖g * X - q‖ < 1 ∧ ‖x + y - 1‖ < ‖t‖ := by
  have hlt1 : (7⁻¹ : ℝ) ^ (k + 1) < 1 := pow_lt_one₀ (by norm_num) (by norm_num) (by omega)
  have htlt : ‖t‖ < 1 := by
    rw [ht]
    exact hlt1
  have ip : ‖p‖ ≤ 1 := Cen22.int_of_cong hα
  have iq : ‖q‖ ≤ 1 := Cen22.int_of_cong hβ
  have ig : ‖g‖ ≤ 1 := Cen22.int_of_cong hγ
  -- the cusp equation and the determinant
  have hcusp := Cusp24.deep_cusp_int ht0 htlt ip iq ig iB iC hX (hΨ 2 (by simp)) hD0 hdeep
  obtain ⟨hXY1, hdich⟩ := deep_det ht0 htlt ip iq ig hX hY hdeep
  -- the residues
  have sa : ‖t * p‖ < 1 := lt_of_le_of_lt (Frob24.mul_small le_rfl ip) htlt
  have hh : ‖t * p + X‖ = 1 := by
    refine Cen22.unit_of_cong hX ?_
    have e : t * p + X - X = t * p := by ring
    rw [e]
    exact sa
  have hsub : ‖t * p + X - X‖ < 1 := by
    have e : t * p + X - X = t * p := by ring
    rw [e]
    exact sa
  obtain ⟨H, hHd⟩ : ∃ H : k7, H = res (oc X hX.le) := ⟨_, rfl⟩
  have rh : res (oc (t * p + X) hh.le) = H := by
    rw [hHd]
    exact res_eq.mpr hsub
  have rp : res (oc p ip) = (α : k7) := res_nat (z := oc p ip) hα
  have rq : res (oc q iq) = (β : k7) := res_nat (z := oc q iq) hβ
  have rg : res (oc g ig) = (γ : k7) := res_nat (z := oc g ig) hγ
  have H0 : H ≠ 0 := by
    rw [hHd]
    exact res_unit (z := oc X hX.le) hX
  have H1 : 1 + H ≠ 0 := by
    rw [hHd, ← res_one_add hX.le hX1.le]
    exact res_unit (z := oc (1 + X) hX1.le) hX1
  have hFk : (2 * H + 1) * (α : k7) + (H - H ^ 2) * (β : k7) -
      (H ^ 3 + 2 * H ^ 2) * (γ : k7) = 0 := by
    have h := t_cusp (hO := oc (t * p + X) hh.le) (pO := oc p ip) (qO := oc q iq)
      (gO := oc g ig) hcusp
    rw [rh, rp, rq, rg] at h
    exact h
  -- the units `x`, `1 − x`, `y`, `1 − y`
  have h1X : (1 + X) * (1 - x) = 1 := by linear_combination hXx
  have h1Y : (1 + Y) * (1 - y) = 1 := by linear_combination hYy
  have u1x : ‖1 - x‖ = 1 := by
    have h := congrArg norm h1X
    rw [norm_mul, hX1, one_mul, norm_one] at h
    exact h
  have u1y : ‖1 - y‖ = 1 := by
    have h := congrArg norm h1Y
    rw [norm_mul, hY1, one_mul, norm_one] at h
    exact h
  have ux : ‖x‖ = 1 := by
    have h := congrArg norm hXx
    rw [norm_mul, hX, u1x, mul_one] at h
    exact h.symm
  have uy : ‖y‖ = 1 := by
    have h := congrArg norm hYy
    rw [norm_mul, hY, u1y, mul_one] at h
    exact h.symm
  have hsXY : x + y - 1 = (X * Y - 1) * ((1 - x) * (1 - y)) := by
    linear_combination (-(Y * (1 - y))) * hXx - x * hYy
  have u11 : ‖(1 - x) * (1 - y)‖ = 1 := by rw [norm_mul, u1x, u1y, one_mul]
  have nsXY : ‖x + y - 1‖ = ‖X * Y - 1‖ := by rw [hsXY, BPDeep.mul_unit u11]
  have hs1 : ‖x + y - 1‖ < 1 := by
    rw [nsXY]
    exact hXY1
  have hML : ((γ : k7) * H - (β : k7) = 0 ∧
      (α : k7) - 2 * (β : k7) * H + (γ : k7) * H ^ 2 = 0) ∧ ‖X * Y - 1‖ < ‖t‖ := by
    rcases hdich with ⟨hσ, hLu⟩ | ⟨hσs, hLs⟩
    · -- `‖XY − 1‖ = ‖t‖`: Lemma 24.3
      have hfr := deep_frob ht0 ht ip iq ig hX hX1 hY hY1 hσ hXx hYy hm hea heb hed E1 E2 hden
        hper
      obtain ⟨xb, hxb⟩ : ∃ xb : k7, xb = res (oc x ux.le) := ⟨_, rfl⟩
      obtain ⟨yb, hyb⟩ : ∃ yb : k7, yb = res (oc y uy.le) := ⟨_, rfl⟩
      have hk : yb * ((α : k7) * yb - (β : k7) * xb) ^ 7 -
          xb * ((β : k7) * yb - (γ : k7) * xb) ^ 7 = 0 := by
        have h := t_frob (xO := oc x ux.le) (yO := oc y uy.le) (pO := oc p ip) (qO := oc q iq)
          (gO := oc g ig) hfr
        rw [rp, rq, rg, ← hxb, ← hyb] at h
        exact h
      -- `ȳ = 1 − x̄`
      have ry : xb + yb - 1 = 0 := by
        have hz : res (oc x ux.le + oc y uy.le - 1) = 0 := Res22.res_small hs1
        rw [RingHom.map_sub res, RingHom.map_add res, RingHom.map_one res, ← hxb, ← hyb] at hz
        exact hz
      -- `H (1 − x̄) = x̄`
      have rX : H * (1 - xb) = xb := by
        have e : oc X hX.le * (1 - oc x ux.le) = oc x ux.le := oc_ext hXx
        have h := congrArg res e
        rw [RingHom.map_mul res, RingHom.map_sub res, RingHom.map_one res, ← hHd, ← hxb] at h
        exact h
      have rv : 1 - xb ≠ 0 := by
        have hz : res (1 - oc x ux.le) ≠ 0 := res_unit u1x
        rw [RingHom.map_sub res, RingHom.map_one res, ← hxb] at hz
        exact hz
      obtain ⟨v, hv⟩ : ∃ v : k7, v = 1 - xb := ⟨_, rfl⟩
      rw [← hv] at rX rv
      have hy' : yb = v := by
        rw [hv]
        linear_combination ry
      have hx' : xb = H * v := rX.symm
      have hN : ((α : k7) - (β : k7) * H) ^ 7 - H * ((β : k7) - (γ : k7) * H) ^ 7 = 0 := by
        rw [hy', hx'] at hk
        have e8 : v ^ 8 * (((α : k7) - (β : k7) * H) ^ 7 -
            H * ((β : k7) - (γ : k7) * H) ^ 7) = 0 := by
          linear_combination hk
        rcases mul_eq_zero.mp e8 with h | h
        · exact absurd h (pow_ne_zero 8 rv)
        · exact h
      -- `L(H) = 0`, but `L(X)` is a unit
      have hL' := (alg_frob hd H0 H1 hFk hN).2
      have hne := t_quad_unit (XO := oc X hX.le) (pO := oc p ip) (qO := oc q iq)
        (gO := oc g ig) hLu
      rw [rp, rq, rg, ← hHd] at hne
      exact absurd hL' hne
    · -- `L(H) = 0`
      have hLk : (α : k7) - 2 * (β : k7) * H + (γ : k7) * H ^ 2 = 0 := by
        have h := t_quad (XO := oc X hX.le) (pO := oc p ip) (qO := oc q iq) (gO := oc g ig) hLs
        rw [rp, rq, rg, ← hHd] at h
        exact h
      exact ⟨⟨alg_cusp (seven_eq_zero (R := k7)) H0 H1 hFk hLk, hLk⟩, hσs⟩
  obtain ⟨⟨hM, hL⟩, hσs⟩ := hML
  refine ⟨alg_dir hd H0 H1 hM hL, ?_, ?_⟩
  · refine t_back (XO := oc X hX.le) (qO := oc q iq) (gO := oc g ig) ?_
    rw [rq, rg, ← hHd]
    exact hM
  · rw [nsXY]
    exact hσs

end Place

section Field

variable {K : Type*} [Field K] [CharZero K] [FiniteDimensional ℚ K]

set_option maxHeartbeats 2000000 in
/-- **The deep row for integral shifts** (Proposition 15.6). Let `K` be a number field of degree at most `41`, and
`(x, y) ∈ K²` a solution of the Nahm equations of the matrix `(tp, 1 + tq; 1 + tq, tg)`
(`ea = tpm`, `eb = (1 + tq)m`, `ed = tgm`, `m` prime to `7`) with `X, 1 + X, Y, 1 + Y` global
units, `D ≠ 0` and `λ₂ = λ₃ = λ₄ = 0`, for rational `t, p, q, g, B, C` with
`‖t‖ = 7^{-(k+1)}`, `(p, q, g) ≡ (α, β, γ)` one of the `57` directions, `7`-integral shifts
`B, C`. If an embedding `σ : K → ℚ̄₇` is deep, `‖D‖ < ‖t‖`, then `(α, β, γ)` is one of the
five rank-one directions `(H², H, 1)`, `H = 1, …, 5`, and at `σ`: `gX ≡ q` and
`‖x + y − 1‖ < ‖t‖`. -/
theorem deep_row_emb_int {α β γ : ℕ} (hd : (α, β, γ) ∈ dirs57)
    (hdeg : Module.finrank ℚ K ≤ 41) {m : ℕ} {ea eb ed : ℤ} (hm : Nat.Coprime 7 m)
    (tq pq qq gq Bq Cq : ℚ) {k : ℕ} (hea : tq * pq * m = ea) (heb : (1 + tq * qq) * m = eb)
    (hed : tq * gq * m = ed) {x y : K} (hx1 : x ≠ 1) (hy1 : y ≠ 1)
    (E1 : (1 - x) ^ m = x ^ ea * y ^ eb) (E2 : (1 - y) ^ m = x ^ eb * y ^ ed)
    (gX : Thm221.IsGlobalUnit (x / (1 - x))) (gX1 : Thm221.IsGlobalUnit (1 + x / (1 - x)))
    (gY : Thm221.IsGlobalUnit (y / (1 - y))) (gY1 : Thm221.IsGlobalUnit (1 + y / (1 - y)))
    (hl : ∀ j ∈ [2, 3, 4],
      lam ((tq : K) * (pq : K)) (1 + (tq : K) * (qq : K)) ((tq : K) * (gq : K)) (Bq : K) (Cq : K)
        (x / (1 - x)) (y / (1 - y)) j = 0)
    (ht : ‖(tq : C7)‖ = (7⁻¹ : ℝ) ^ (k + 1)) (hα : ‖(pq : C7) - (α : C7)‖ < 1)
    (hβ : ‖(qq : C7) - (β : C7)‖ < 1) (hγ : ‖(gq : C7) - (γ : C7)‖ < 1)
    (iB : ‖(Bq : C7)‖ ≤ 1) (iC : ‖(Cq : C7)‖ ≤ 1)
    (σ : K →ₐ[ℚ] PadicAlgCl 7)
    (hD0 : hessDet ((tq : K) * (pq : K)) (1 + (tq : K) * (qq : K)) ((tq : K) * (gq : K))
      (x / (1 - x)) (y / (1 - y)) ≠ 0)
    (hdeep : ‖emb σ (hessDet ((tq : K) * (pq : K)) (1 + (tq : K) * (qq : K))
      ((tq : K) * (gq : K)) (x / (1 - x)) (y / (1 - y)))‖ < ‖(tq : C7)‖) :
    (α, β, γ) ∈ rk5 ∧ ‖(gq : C7) * emb σ (x / (1 - x)) - (qq : C7)‖ < 1 ∧
      ‖emb σ x + emb σ y - 1‖ < ‖(tq : C7)‖ := by
  have h1x : (1 : K) - x ≠ 0 := sub_ne_zero.mpr hx1.symm
  have h1y : (1 : K) - y ≠ 0 := sub_ne_zero.mpr hy1.symm
  have hXx : x / (1 - x) * (1 - x) = x := div_mul_cancel₀ x h1x
  have hYy : y / (1 - y) * (1 - y) = y := div_mul_cancel₀ y h1y
  have h1X1 : (1 + x / (1 - x)) * (1 - x) = 1 := by linear_combination hXx
  -- units at the embedding
  have aX : ‖emb σ (x / (1 - x))‖ = 1 := Thm221.unit_norm_emb gX σ
  have aX1 : ‖emb σ (1 + x / (1 - x))‖ = 1 := Thm221.unit_norm_emb gX1 σ
  have aY : ‖emb σ (y / (1 - y))‖ = 1 := Thm221.unit_norm_emb gY σ
  have aY1 : ‖emb σ (1 + y / (1 - y))‖ = 1 := Thm221.unit_norm_emb gY1 σ
  have s1 : ∀ z : K, emb σ (1 + z) = 1 + emb σ z :=
    fun z => by rw [map_add (emb σ), map_one (emb σ)]
  have bX1 : ‖1 + emb σ (x / (1 - x))‖ = 1 := by
    rw [← s1]
    exact aX1
  have bY1 : ‖1 + emb σ (y / (1 - y))‖ = 1 := by
    rw [← s1]
    exact aY1
  have eXx : emb σ (x / (1 - x)) * (1 - emb σ x) = emb σ x := by
    have e := congrArg (emb σ) hXx
    rw [map_mul (emb σ), map_sub (emb σ), map_one (emb σ)] at e
    exact e
  have eYy : emb σ (y / (1 - y)) * (1 - emb σ y) = emb σ y := by
    have e := congrArg (emb σ) hYy
    rw [map_mul (emb σ), map_sub (emb σ), map_one (emb σ)] at e
    exact e
  -- the equations at the embedding
  have hD : emb σ (hessDet ((tq : K) * (pq : K)) (1 + (tq : K) * (qq : K)) ((tq : K) * (gq : K))
        (x / (1 - x)) (y / (1 - y))) =
      hessDet ((tq : C7) * (pq : C7)) (1 + (tq : C7) * (qq : C7)) ((tq : C7) * (gq : C7))
        (emb σ (x / (1 - x))) (emb σ (y / (1 - y))) := by
    rw [map_hessDet (emb σ)]
    simp only [map_mul, map_add, map_one, map_ratCast]
  have hPsi : ∀ j ∈ [2, 3, 4],
      Psi ((tq : C7) * (pq : C7)) (1 + (tq : C7) * (qq : C7)) ((tq : C7) * (gq : C7)) (Bq : C7)
        (Cq : C7) (emb σ (x / (1 - x))) (emb σ (y / (1 - y))) j = 0 := by
    intro j hj
    have h := congrArg (emb σ) (hl j hj)
    rw [map_lam (emb σ), map_zero (emb σ)] at h
    simp only [map_mul, map_add, map_one, map_ratCast] at h
    unfold Psi
    rw [h, mul_zero]
  -- the rational data
  have hpos : (0 : ℝ) < (7⁻¹ : ℝ) ^ (k + 1) := by positivity
  have ht0 : (tq : C7) ≠ 0 := by
    intro h0
    rw [h0, norm_zero] at ht
    exact absurd ht hpos.ne
  have heaC : (tq : C7) * (pq : C7) * (m : C7) = (ea : C7) := by
    have h := congrArg (fun r : ℚ => (r : C7)) hea
    simp only [Rat.cast_mul, Rat.cast_natCast, Rat.cast_intCast] at h
    exact h
  have hebC : (1 + (tq : C7) * (qq : C7)) * (m : C7) = (eb : C7) := by
    have h := congrArg (fun r : ℚ => (r : C7)) heb
    simp only [Rat.cast_mul, Rat.cast_add, Rat.cast_one, Rat.cast_natCast,
      Rat.cast_intCast] at h
    exact h
  have hedC : (tq : C7) * (gq : C7) * (m : C7) = (ed : C7) := by
    have h := congrArg (fun r : ℚ => (r : C7)) hed
    simp only [Rat.cast_mul, Rat.cast_natCast, Rat.cast_intCast] at h
    exact h
  have hD0' : hessDet ((tq : C7) * (pq : C7)) (1 + (tq : C7) * (qq : C7))
      ((tq : C7) * (gq : C7)) (emb σ (x / (1 - x))) (emb σ (y / (1 - y))) ≠ 0 := by
    rw [← hD]
    exact (map_ne_zero (emb σ)).mpr hD0
  have hdeep' : ‖hessDet ((tq : C7) * (pq : C7)) (1 + (tq : C7) * (qq : C7))
      ((tq : C7) * (gq : C7)) (emb σ (x / (1 - x))) (emb σ (y / (1 - y)))‖ < ‖(tq : C7)‖ := by
    rw [← hD]
    exact hdeep
  have E1c : (1 - emb σ x) ^ m = emb σ x ^ ea * emb σ y ^ eb := by
    have e := congrArg (emb σ) E1
    simpa only [map_pow, map_sub, map_one, map_mul, map_zpow₀] using e
  have E2c : (1 - emb σ y) ^ m = emb σ x ^ eb * emb σ y ^ ed := by
    have e := congrArg (emb σ) E2
    simpa only [map_pow, map_sub, map_one, map_mul, map_zpow₀] using e
  -- denominators of valuations
  have hden : ∀ N1 N2 : ℤ, emb σ x ^ N1 * emb σ y ^ N2 - 1 ≠ 0 →
      ∃ n : ℕ, 1 ≤ n ∧ n ≤ 41 ∧ ∃ N : ℤ,
        (n : ℝ) * Val7.val (emb σ x ^ N1 * emb σ y ^ N2 - 1) = (N : ℝ) := by
    intro N1 N2 h0
    have e : emb σ (x ^ N1 * y ^ N2 - 1) = emb σ x ^ N1 * emb σ y ^ N2 - 1 := by
      simp only [map_sub, map_mul, map_one, map_zpow₀]
    have hw : x ^ N1 * y ^ N2 - 1 ≠ 0 := by
      intro h
      rw [h, map_zero (emb σ)] at e
      exact h0 e.symm
    obtain ⟨n, hn1, hn, N, hN⟩ := Ram24.val_denom_emb σ hw
    rw [e] at hN
    exact ⟨n, hn1, hn.trans hdeg, N, hN⟩
  -- the period of the residue of `x`
  have uX1 : 1 + x / (1 - x) ≠ 0 ∧ IsIntegral ℤ (1 + x / (1 - x)) ∧
      IsIntegral ℤ (1 + x / (1 - x))⁻¹ := gX1
  have hinv : (1 + x / (1 - x))⁻¹ = 1 - x :=
    mul_left_cancel₀ uX1.1 ((mul_inv_cancel₀ uX1.1).trans h1X1.symm)
  have hi1 : IsIntegral ℤ (1 - x) := by
    rw [← hinv]
    exact uX1.2.2
  have hxi : IsIntegral ℤ x := by
    have e : x = 1 - (1 - x) := by ring
    rw [e]
    exact IsIntegral.sub isIntegral_one hi1
  obtain ⟨f, hper⟩ := Per24.period_emb σ hxi
  exact deep_row_int hd ht0 ht hα hβ hγ iB iC aX bX1 aY bY1 hPsi hD0' hdeep' eXx eYy hm heaC
    hebC hedC E1c E2c hden hper

end Field

end NahmDR.Ent24
