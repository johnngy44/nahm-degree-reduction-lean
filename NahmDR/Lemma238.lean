import NahmDR.Pair23
import NahmDR.Cen23
import NahmDR.Transport

/-!
# Lemma 23.8: the determinant-unit contribution is at most one

"A complete classification of modular Nahm sums of rank two" (arXiv:2611.12868), Section 23.8:

> Lemma 23.8 (Total determinant-unit bound). The sum of `[K_p : ℚ₇]` over all places with
> `v(D) = 0` is at most one.

As `Lemma223.det_unit_embeddings_le_one`, for the residue set `M` of Section 23.7
(`Cen23.inM`) in place of the regular residues:

* `place_pair23`: two determinant-unit places of a rational datum with residues in `M` and a
  shift pole have the same residues of `X` and `Y`, unless the first one lies on the curve of an
  exact finite family (`ExactCurve`). Non-curve fibres: the leading census
  (`Cen23.leading_point23`). Curve fibres with direction `(1 : v)`: `curve_pair` (the three
  families of `Pair23`). Curve fibres with direction `(0 : 1)`: the exchange `S` (`lam_swap`)
  gives the direction `(1 : 0)` (`Norm23.curveOK23`).
* `det_unit_embeddings_le_one23`: over `K = ℚ(x, y)`. The exact curves are excluded or settled
  by global hypotheses, true at the real point of `(0, 1)²`: `xy ≠ 1`, `(1 - x)(1 - y) ≠ 1`,
  `ad - b² ≠ -1`, and `x = y = 1/2` when `x + y = 1`, `b = 1 - a`, `d = a`.
-/

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

open NahmDR.Strassmann NahmDR.Branch7 NahmDR.Gauss7 NahmDR.Ncap NahmDR.Calc NahmDR.QPoly
  NahmDR.Univ NahmDR.Univ5 NahmDR.Top5 NahmDR.Deriv7 NahmDR.Chart1 NahmDR.Cen22 NahmDR.Trunc22
  NahmDR.FlatExtra NahmDR.Norm22 NahmDR.Lemma223 NahmDR.Pair23

namespace NahmDR.Lemma238

/-! ## Exact curves and the exchange `S` -/

/-- The place lies on the curve of an exact finite family: the sum curve, the dual-sum curve, or
the product curve with `ad - b² = -1` or `(b, d) = (1 - a, a)`. -/
def ExactCurve (a b d X Y : C7) : Prop :=
  Y + 1 + X = 0 ∨ (1 + X) * (1 + Y) = 1 ∨
    (X * Y = 1 ∧ (a * d - b ^ 2 = -1 ∨ (b = 1 - a ∧ d = a)))

theorem exact_swap {a b d X Y : C7} (h : ExactCurve d b a Y X) : ExactCurve a b d X Y := by
  unfold ExactCurve at h ⊢
  rcases h with h | h | ⟨h1, h2⟩
  · left
    linear_combination h
  · right
    left
    linear_combination h
  · right
    right
    refine ⟨by linear_combination h1, ?_⟩
    rcases h2 with h2 | ⟨hb, hd⟩
    · left
      linear_combination h2
    · right
      exact ⟨by rw [hb, hd], hd.symm⟩

theorem hessDet_S (a b d X Y : C7) : hessDet d b a Y X = hessDet a b d X Y := by
  unfold hessDet
  ring

/-- **A place under the exchange `S`** (`lam_swap`). -/
theorem placeS {a b d B C r X Y : C7} (P : PlaceHyp a b d B C r X Y) :
    PlaceHyp d b a C B r Y X := by
  refine ⟨P.hY, P.hY1, P.hX, P.hX1, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hessDet_S]
    exact P.hD
  · rw [lam_swap]
    exact P.h1
  · rw [lam_swap]
    exact P.h2
  · rw [lam_swap]
    exact P.h3
  · rw [lam_swap]
    exact P.h4
  · rw [lam_swap]
    exact P.h5

/-! ## Two places -/

/-- **Two places of a curve fibre with direction `(1 : v)`**: one of the three families. -/
theorem curve_pair {a b d B C r θ : C7} {β : ℝ} {f : Fib} (hf : Norm23.curveOne23 f = true)
    (hfa : f.a < 7) (qa : IsRat a) (qb : IsRat b) (qd : IsRat d) (qC : IsRat C) (qr : IsRat r)
    (qθ : IsRat θ) (ca : ‖a - (f.a : C7)‖ < 1) (cb : ‖b - (f.b : C7)‖ < 1)
    (cd : ‖d - (f.d : C7)‖ < 1) (hθB : θ * B = 1) (cv : ‖θ * C - (f.v : C7)‖ < 1)
    (cr : ‖θ ^ 2 * r - (f.rho : C7)‖ < 1) (hβ : 7 ≤ β) (hθ : ‖θ‖ * β = 1) (hB : ‖B‖ ≤ β)
    (hC : ‖C‖ ≤ β) {X Y X' Y' : C7} (P : PlaceHyp a b d B C r X Y)
    (P' : PlaceHyp a b d B C r X' Y') :
    (‖X - X'‖ < 1 ∧ ‖Y - Y'‖ < 1) ∨ ExactCurve a b d X Y := by
  have h := hf
  unfold Norm23.curveOne23 at h
  simp only [Bool.and_eq_true, Bool.or_eq_true] at h
  obtain ⟨hu, (⟨hon, hcv⟩ | ⟨hon, hcv⟩) | ⟨hon, hcv⟩⟩ := h
  · rcases sum_pair23 hon hcv (eq_of_beq hu) hfa qa qb qd qC qr qθ ca cb cd hθB cv cr hβ hθ hB
      hC P P' with hag | hex
    · exact Or.inl hag
    · exact Or.inr (Or.inl hex)
  · rcases prod_pair23 hon hcv (eq_of_beq hu) qa qb qd qC qr qθ ca cb cd hθB cv cr hβ hθ hB hC
      P P' with hag | hex
    · exact Or.inl hag
    · exact Or.inr (Or.inr (Or.inr hex))
  · rcases dual_pair23 hon hcv (eq_of_beq hu) hfa qa qb qd qC qr qθ ca cb cd hθB cv cr hβ hθ hB
      hC P P' with hag | hex
    · exact Or.inl hag
    · exact Or.inr (Or.inr (Or.inl hex))

/-- **Any two determinant-unit places have the same residues of `X` and `Y`**, unless the first
one lies on the curve of an exact finite family. The matrix and the shifts are rational, the
residues `(a₀, b₀, d₀)` are in `M`, and the shift has a pole. -/
theorem place_pair23 {a b d B C r : C7} (qa : IsRat a) (qb : IsRat b) (qd : IsRat d)
    (qB : IsRat B) (qC : IsRat C) (qr : IsRat r) {a0 b0 d0 : ℕ} (ha0 : a0 < 7) (hb0 : b0 < 7)
    (hd0 : d0 < 7) (ca : ‖a - (a0 : C7)‖ < 1) (cb : ‖b - (b0 : C7)‖ < 1)
    (cd : ‖d - (d0 : C7)‖ < 1) (hm : Cen23.inM a0 b0 d0 = true) (hpole : 7 ≤ max ‖B‖ ‖C‖)
    {X Y X' Y' : C7} (P : PlaceHyp a b d B C r X Y) (P' : PlaceHyp a b d B C r X' Y') :
    (‖X - X'‖ < 1 ∧ ‖Y - Y'‖ < 1) ∨ ExactCurve a b d X Y := by
  have ia := int_of_cong ca
  have ib := int_of_cong cb
  have idd := int_of_cong cd
  by_cases hBC : ‖C‖ ≤ ‖B‖
  · -- `θ = 1/B`, direction `(1 : v)`
    have hβ : 7 ≤ ‖B‖ := by
      rw [max_eq_left hBC] at hpole
      exact hpole
    have hBpos : 0 < ‖B‖ := lt_of_lt_of_le (by norm_num) hβ
    have hB0 : B ≠ 0 := norm_pos_iff.mp hBpos
    obtain ⟨θ, hθd⟩ : ∃ θ : C7, θ = B⁻¹ := ⟨_, rfl⟩
    have hθB : θ * B = 1 := by
      rw [hθd]
      exact inv_mul_cancel₀ hB0
    have hθ : ‖θ‖ * ‖B‖ = 1 := by rw [← norm_mul, hθB, norm_one]
    have qθ : IsRat θ := by
      rw [hθd]
      exact qB.inv
    have iu : ‖θ * B‖ ≤ 1 := by
      rw [hθB]
      exact le_of_eq norm_one
    have iv : ‖θ * C‖ ≤ 1 := by
      rw [norm_mul]
      exact (mul_le_mul_of_nonneg_left hBC (norm_nonneg θ)).trans hθ.le
    obtain ⟨v0, hv0, cv⟩ := res_rat (qθ.mul qC) iv
    have hu : ‖θ * B - ((1 : ℕ) : C7)‖ < 1 := by
      rw [hθB, Nat.cast_one, sub_self, norm_zero]
      exact zero_lt_one
    have iρ : ‖θ ^ 2 * r‖ ≤ 1 :=
      rho_int ia ib idd P.hX P.hY P.hD hβ hθ le_rfl hBC iu iv P.h1
    obtain ⟨r0, hr0, cr⟩ := res_rat ((qθ.pow 2).mul qr) iρ
    by_cases hc : Cen23.isCurve23 ⟨a0, b0, d0, 1, v0, r0⟩ = true
    · -- a curve fibre
      have hok := Norm23.curveOK23_of_isCurve hc
      unfold Norm23.curveOK23 at hok
      rw [Bool.or_eq_true] at hok
      rcases hok with hone | hex1
      · exact curve_pair hone ha0 qa qb qd qC qr qθ ca cb cd hθB cv cr hβ hθ le_rfl hBC P P'
      · exfalso
        rw [Bool.and_eq_true, Bool.and_eq_true] at hex1
        have h10 : (1 : ℕ) = 0 := eq_of_beq hex1.1.1
        exact absurd h10 (by decide)
    · -- the leading census
      left
      have hnc : Cen23.isCurve23 ⟨a0, b0, d0, 1, v0, r0⟩ = false := Bool.eq_false_iff.mpr hc
      obtain ⟨xy, hpt, hx, hy⟩ := Cen23.leading_point23 ha0 hb0 hd0 (dirs_one v0 hv0) hr0 hm
        hnc ca cb cd hu cv cr P.hX P.hX1 P.hY P.hY1 P.hD hβ hθ le_rfl hBC P.h1 P.h2 P.h3
      obtain ⟨xy', hpt', hx', hy'⟩ := Cen23.leading_point23 ha0 hb0 hd0 (dirs_one v0 hv0) hr0
        hm hnc ca cb cd hu cv cr P'.hX P'.hX1 P'.hY P'.hY1 P'.hD hβ hθ le_rfl hBC P'.h1 P'.h2
        P'.h3
      have e : xy = xy' := same_pt hpt hpt'
      rw [← e] at hx' hy'
      exact ⟨cg_trans hx (cg_symm hx'), cg_trans hy (cg_symm hy')⟩
  · -- `θ = 1/C`, direction `(0 : 1)`
    have hlt : ‖B‖ < ‖C‖ := not_le.mp hBC
    have hβ : 7 ≤ ‖C‖ := by
      rw [max_eq_right hlt.le] at hpole
      exact hpole
    have hCpos : 0 < ‖C‖ := lt_of_lt_of_le (by norm_num) hβ
    have hC0 : C ≠ 0 := norm_pos_iff.mp hCpos
    obtain ⟨θ, hθd⟩ : ∃ θ : C7, θ = C⁻¹ := ⟨_, rfl⟩
    have hθC : θ * C = 1 := by
      rw [hθd]
      exact inv_mul_cancel₀ hC0
    have hθ : ‖θ‖ * ‖C‖ = 1 := by rw [← norm_mul, hθC, norm_one]
    have qθ : IsRat θ := by
      rw [hθd]
      exact qC.inv
    have hθpos : 0 < ‖θ‖ := norm_pos_iff.mpr (left_ne_zero_of_mul_eq_one hθC)
    have hu : ‖θ * B - ((0 : ℕ) : C7)‖ < 1 := by
      rw [Nat.cast_zero, sub_zero, norm_mul]
      exact lt_of_lt_of_le (mul_lt_mul_of_pos_left hlt hθpos) hθ.le
    have cv : ‖θ * C - ((1 : ℕ) : C7)‖ < 1 := by
      rw [hθC, Nat.cast_one, sub_self, norm_zero]
      exact zero_lt_one
    have iρ : ‖θ ^ 2 * r‖ ≤ 1 :=
      rho_int ia ib idd P.hX P.hY P.hD hβ hθ hlt.le le_rfl (int_of_cong hu) (int_of_cong cv) P.h1
    obtain ⟨r0, hr0, cr⟩ := res_rat ((qθ.pow 2).mul qr) iρ
    by_cases hc : Cen23.isCurve23 ⟨a0, b0, d0, 0, 1, r0⟩ = true
    · -- a curve fibre: the exchange `S` gives the direction `(1 : 0)`
      have hok := Norm23.curveOK23_of_isCurve hc
      unfold Norm23.curveOK23 at hok
      rw [Bool.or_eq_true] at hok
      rcases hok with hone | hex1
      · exfalso
        unfold Norm23.curveOne23 at hone
        rw [Bool.and_eq_true] at hone
        have h01 : (0 : ℕ) = 1 := eq_of_beq hone.1
        exact absurd h01 (by decide)
      · rw [Bool.and_eq_true] at hex1
        rcases curve_pair hex1.2 hd0 qd qb qa qB qr qθ cd cb ca hθC hu cr hβ hθ le_rfl hlt.le
          (placeS P) (placeS P') with ⟨hYY, hXX⟩ | hex
        · exact Or.inl ⟨hXX, hYY⟩
        · exact Or.inr (exact_swap hex)
    · -- the leading census
      left
      have hnc : Cen23.isCurve23 ⟨a0, b0, d0, 0, 1, r0⟩ = false := Bool.eq_false_iff.mpr hc
      obtain ⟨xy, hpt, hx, hy⟩ := Cen23.leading_point23 ha0 hb0 hd0 dirs_zero hr0 hm hnc ca cb
        cd hu cv cr P.hX P.hX1 P.hY P.hY1 P.hD hβ hθ hlt.le le_rfl P.h1 P.h2 P.h3
      obtain ⟨xy', hpt', hx', hy'⟩ := Cen23.leading_point23 ha0 hb0 hd0 dirs_zero hr0 hm hnc ca
        cb cd hu cv cr P'.hX P'.hX1 P'.hY P'.hY1 P'.hD hβ hθ hlt.le le_rfl P'.h1 P'.h2 P'.h3
      have e : xy = xy' := same_pt hpt hpt'
      rw [← e] at hx' hy'
      exact ⟨cg_trans hx (cg_symm hx'), cg_trans hy (cg_symm hy')⟩

/-! ## Over embeddings -/

variable {K : Type*} [Field K] [CharZero K]

/-- **A place on an exact curve.** The global hypotheses exclude the sum and dual-sum curves and
the product curve with `ad - b² = -1`; on the product curve with `(b, d) = (1 - a, a)` they
give `x = y = 1/2`, so every place has `X = Y = 1`. -/
theorem exact_pair (aq bq dq : ℚ) {x y : K} (hx1 : x ≠ 1) (hy1 : y ≠ 1)
    (hΔ : aq * dq - bq ^ 2 ≠ -1) (hxy : x * y ≠ 1) (hdual : (1 - x) * (1 - y) ≠ 1)
    (hhalf : x + y = 1 → bq = 1 - aq → dq = aq → x = 1 / 2 ∧ y = 1 / 2)
    (σ σ' : K →ₐ[ℚ] PadicAlgCl 7)
    (hex : ExactCurve (aq : C7) (bq : C7) (dq : C7) (emb σ (x / (1 - x)))
      (emb σ (y / (1 - y)))) :
    ‖emb σ (x / (1 - x)) - emb σ' (x / (1 - x))‖ < 1 ∧
      ‖emb σ (y / (1 - y)) - emb σ' (y / (1 - y))‖ < 1 := by
  have h1x : (1 : K) - x ≠ 0 := sub_ne_zero.mpr hx1.symm
  have h1y : (1 : K) - y ≠ 0 := sub_ne_zero.mpr hy1.symm
  have hX : x / (1 - x) * (1 - x) = x := div_mul_cancel₀ x h1x
  have hY : y / (1 - y) * (1 - y) = y := div_mul_cancel₀ y h1y
  unfold ExactCurve at hex
  rcases hex with h | h | ⟨h, h2⟩
  · -- the sum curve: `xy = 1`
    exfalso
    have e : emb σ (y / (1 - y) + 1 + x / (1 - x)) = 0 := by
      rw [map_add, map_add, map_one]
      exact h
    have e2 : y / (1 - y) + 1 + x / (1 - x) = 0 := (map_eq_zero (emb σ)).mp e
    have e3 : (y / (1 - y) + 1 + x / (1 - x)) * ((1 - x) * (1 - y)) = 1 - x * y := by
      linear_combination (1 - x) * hY + (1 - y) * hX
    rw [e2, zero_mul] at e3
    exact hxy (by linear_combination e3)
  · -- the dual-sum curve: `(1 - x)(1 - y) = 1`
    exfalso
    have e : emb σ ((1 + x / (1 - x)) * (1 + y / (1 - y))) = emb σ 1 := by
      rw [map_mul, map_add, map_add, map_one]
      exact h
    have e2 : (1 + x / (1 - x)) * (1 + y / (1 - y)) = 1 := (emb σ).injective e
    have e3 : (1 + x / (1 - x)) * (1 + y / (1 - y)) * ((1 - x) * (1 - y)) = 1 := by
      linear_combination ((1 - y) + y / (1 - y) * (1 - y)) * hX + hY
    rw [e2, one_mul] at e3
    exact hdual e3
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
    · exfalso
      apply hΔ
      have hc : ((aq * dq - bq ^ 2 : ℚ) : C7) = ((-1 : ℚ) : C7) := by
        push_cast
        exact hΔ'
      exact Rat.cast_injective hc
    · have hb' : bq = 1 - aq := by exact_mod_cast hb
      have hd' : dq = aq := by exact_mod_cast hd
      obtain ⟨hx2, hy2⟩ := hhalf hs hb' hd'
      have hxv : x / (1 - x) = 1 := by
        rw [hx2]
        norm_num
      have hyv : y / (1 - y) = 1 := by
        rw [hy2]
        norm_num
      rw [hxv, hyv, map_one, map_one, sub_self, norm_zero]
      exact ⟨zero_lt_one, zero_lt_one⟩

variable [FiniteDimensional ℚ K]

/-- **Lemma 23.8.** For a datum with residues in `M` (Section 23.7), a shift pole and the first
five coefficient conditions, `K = ℚ(x, y)` has at most one determinant-unit place over `7`.

`a = α/m`, `b = β/m`, `d = δ/m` with `m` prime to `7`; `a₀, b₀, d₀` are the residues of
`a, b, d`; the Nahm equations are `(1 - x)^m = x^α y^β`, `(1 - y)^m = x^β y^δ`. The last four
hypotheses (`ad - b² ≠ -1`, `xy ≠ 1`, `(1 - x)(1 - y) ≠ 1`, and `x = y = 1/2` on the exact
product family) hold at the real point of `(0, 1)²` of a positive definite matrix. -/
theorem det_unit_embeddings_le_one23 {m : ℕ} {α β δ : ℤ} (hm : Nat.Coprime 7 m)
    (aq bq dq Bq Cq rq : ℚ) (haq : aq * m = α) (hbq : bq * m = β) (hdq : dq * m = δ)
    {a0 b0 d0 : ℕ} (ha0 : a0 < 7) (hb0 : b0 < 7) (hd0 : d0 < 7)
    (ca : ‖(aq : C7) - (a0 : C7)‖ < 1) (cb : ‖(bq : C7) - (b0 : C7)‖ < 1)
    (cd : ‖(dq : C7) - (d0 : C7)‖ < 1) (hM : Cen23.inM a0 b0 d0 = true)
    (hpole : 7 ≤ max ‖(Bq : C7)‖ ‖(Cq : C7)‖) {x y : K}
    (hgen : Algebra.adjoin ℚ {x, y} = ⊤) (hx1 : x ≠ 1) (hy1 : y ≠ 1)
    (E1 : (1 - x) ^ m = x ^ α * y ^ β) (E2 : (1 - y) ^ m = x ^ β * y ^ δ)
    (hl1 : lam (aq : K) (bq : K) (dq : K) (Bq : K) (Cq : K) (x / (1 - x)) (y / (1 - y)) 1 =
      (rq : K))
    (hl : ∀ j ∈ [2, 3, 4, 5],
      lam (aq : K) (bq : K) (dq : K) (Bq : K) (Cq : K) (x / (1 - x)) (y / (1 - y)) j = 0)
    (hΔ : aq * dq - bq ^ 2 ≠ -1) (hxy : x * y ≠ 1) (hdual : (1 - x) * (1 - y) ≠ 1)
    (hhalf : x + y = 1 → bq = 1 - aq → dq = aq → x = 1 / 2 ∧ y = 1 / 2) :
    (Finset.univ.filter fun σ : K →ₐ[ℚ] PadicAlgCl 7 => ‖emb σ x‖ = 1 ∧
      ‖emb σ (1 - x)‖ = 1 ∧ ‖emb σ y‖ = 1 ∧ ‖emb σ (1 - y)‖ = 1 ∧
      ‖emb σ (hessDet (aq : K) (bq : K) (dq : K) (x / (1 - x)) (y / (1 - y)))‖ = 1).card ≤
      1 := by
  classical
  refine Unit22.unit_embeddings_le_one hm aq bq dq haq hbq hdq hgen hx1 hy1 E1 E2 ?_
  intro σ σ' hσ hσ'
  rcases place_pair23 (isRat_rat aq) (isRat_rat bq) (isRat_rat dq) (isRat_rat Bq)
      (isRat_rat Cq) (isRat_rat rq) ha0 hb0 hd0 ca cb cd hM hpole
      (place_of aq bq dq Bq Cq rq hx1 hy1 hl1 hl σ hσ)
      (place_of aq bq dq Bq Cq rq hx1 hy1 hl1 hl σ' hσ') with hag | hex
  · exact hag
  · exact exact_pair aq bq dq hx1 hy1 hΔ hxy hdual hhalf σ σ' hex

end NahmDR.Lemma238
