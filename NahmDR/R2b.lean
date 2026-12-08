import NahmDR.Thm231
import NahmDR.BP24Fld

/-!
# Row R2 at a real embedding (Theorem 23.1 without the hypotheses of the positive point)

"A complete classification of modular Nahm sums of rank two" (arXiv:2611.12868), Sections 23.8 and
19.3. `Thm231.finrank_le_four23` assumes `xy ≠ 1`, `(1 - x)(1 - y) ≠ 1` and `ad - b² ≠ -1`, which
hold at the positive point of a positive definite matrix. After the normalization of
Section 19.3 by `T₁` the point is `(1/(1 - x), y)` and these facts can fail: `xy = 1` there
means `x + y = 1` at the original point. As in the paper, the exact curves are excluded only
for the exact finite families, where the real signed Nahm equations and the global units give
a contradiction.

The first part of this file repeats, with a sharper conclusion, the proofs of
`Pair23.S1_core`, `Pair23.sum_pair23`, `Lemma238.curve_pair`, `Lemma238.place_pair23`,
`Lemma238.exact_pair`, `Lemma238.det_unit_embeddings_le_one23`, `Thm231.embeddings_core23` and
`Thm231.finrank_le_four23` (the texts are generated from those proofs by
`tools/entry/mk_r2b.py`): on the sum curve `Y + 1 + X = 0` the exact case records the matrix
relation `b = a` (family `S₁`) or `b = a - 1` (family `S₂ = J(S₁)`), and `b = d`, `b = d - 1`
after the exchange `S`.

* `ExactCurve'`: the exact curves with the matrix relations of the sum families.
* `finrank_le_four23'`: Theorem 23.1 with the hypotheses `xy = 1 → ¬(b ∈ {a, a - 1, d, d - 1})`,
  `(1 - x)(1 - y) ≠ 1`, and `ad - b² ≠ -1` only when `x + y = 1`.
* `sum_excl`: on `xy = 1` the families `b = a`, `b = a - 1` give `x = 2`, `x = 1/2` at a real
  embedding, contradicting the global units.
* `r2_finrank`: **row R2** for a field with a real embedding; the remaining hypotheses on the
  point are `(1 - x)(1 - y) ≠ 1` and `x + y = 1 → ad - b² ≠ -1`.
-/

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace NahmDR.R2b

section PairPart

open NahmDR.Strassmann NahmDR.Branch7 NahmDR.Gauss7 NahmDR.Ncap NahmDR.Calc NahmDR.QPoly
  NahmDR.Univ NahmDR.Univ5 NahmDR.Top5 NahmDR.Deriv7 NahmDR.Chart1 NahmDR.Cen22 NahmDR.Trunc22
  NahmDR.FlatExtra NahmDR.Norm22 NahmDR.Lemma223 NahmDR.Mix23 NahmDR.Pair23

/-! ## The sum family, with the matrix relation of the exact case -/

/-- **Two places of the family `S₁`** (`Pair23.S1_core`), with the matrix relation `b = a` of the
exact case. -/
theorem S1_core' {a b d B C r θ : C7} {β : ℝ} {a0 : ℕ} (hfib : (a0, 0) ∈ fibsS1)
    (qa : IsRat a) (qb : IsRat b) (qd : IsRat d) (qC : IsRat C) (qr : IsRat r) (qθ : IsRat θ)
    (ia : ‖a‖ ≤ 1) (ca : ‖a - (a0 : C7)‖ < 1) (hβ : 7 ≤ β) (hθ : ‖θ‖ * β = 1)
    (hθB : θ * B = 1) (s1 : ‖d - (1 + a + 2 * (b - a))‖ < 1) (s2 : ‖θ * C - 1 + θ / 2‖ < 1)
    (s3 : ‖θ ^ 2 * r - θ ^ 2 / 12‖ < 1) (su : ‖b - a‖ < 1) {X Y X' Y' : C7}
    (P : PlaceHyp a b d B C r X Y) (P' : PlaceHyp a b d B C r X' Y')
    (hΩ : ‖Y + 1 + X‖ < 1) (hΩ' : ‖Y' + 1 + X'‖ < 1) :
    (‖X - X'‖ < 1 ∧ ‖Y - Y'‖ < 1) ∨ (Y + 1 + X = 0 ∧ b = a) := by
  have hu7 : ‖b - a‖ ≤ 1 / 7 := rat_seventh (qb.sub qa) su
  have hθ7 : ‖θ‖ ≤ 1 / 7 := mix_theta7 hβ hθ
  have s4 : ‖θ * (b - a)‖ < 1 := by
    rw [norm_mul]
    calc ‖θ‖ * ‖b - a‖ ≤ 1 / 7 * (1 / 7) :=
          mul_le_mul hθ7 hu7 (norm_nonneg _) (by norm_num)
      _ < 1 := by norm_num
  by_cases hp : d - (1 + a + 2 * (b - a)) = 0 ∧ θ * C - 1 + θ / 2 = 0 ∧
      θ ^ 2 * r - θ ^ 2 / 12 = 0 ∧ θ * (b - a) = 0
  · right
    obtain ⟨e1, e2, e3, e4⟩ := hp
    have hθ00 : θ ≠ 0 := left_ne_zero_of_mul_eq_one hθB
    have hba : b = a := sub_eq_zero.mp ((mul_eq_zero.mp e4).resolve_left hθ00)
    refine ⟨?_, hba⟩
    by_contra hO0
    have k0 : ‖(0 : C7)‖ < 1 := by
      rw [norm_zero]
      exact zero_lt_one
    exact S1_phase hfib ia P.hX P.hX1 P.hD hβ hθ hθB P.h1 P.h2 P.h3 P.h4 P.h5 ca hu7 hO0 hΩ
      (z1 := 0) (z2 := 0) (z3 := 0) (z4 := 0) (by rw [mul_zero, e1]) (by rw [mul_zero, e2])
      (by rw [mul_zero, e3]) (by rw [mul_zero, e4]) k0 k0 k0 k0
  · left
    have q1 : IsRat (d - (1 + a + 2 * (b - a))) :=
      qd.sub ((isRat_one.add qa).add (isRat_two.mul (qb.sub qa)))
    have q2 : IsRat (θ * C - 1 + θ / 2) :=
      ((qθ.mul qC).sub isRat_one).add (isRat_div qθ isRat_two)
    have q3 : IsRat (θ ^ 2 * r - θ ^ 2 / 12) :=
      ((qθ.pow 2).mul qr).sub (isRat_div (qθ.pow 2) isRat_twelve)
    have q4 : IsRat (θ * (b - a)) := qθ.mul (qb.sub qa)
    obtain ⟨s, c1, c2, c3, c4, hs0, hs, b1, b2, b3, b4, k1, k2, k3, k4, hdir⟩ :=
      select_dir0 q1 q2 q3 q4 hp s1 s2 s3 s4
    obtain ⟨t0, e0, hT⟩ := S1_point hfib ia P.hX P.hX1 P.hD hβ hθ hθB P.h1 P.h2 P.h3 P.h4 P.h5
      ca hu7 hs0 hs hΩ b1 b2 b3 b4 k1 k2 k3 k4 hdir
    obtain ⟨t0', e0', hT'⟩ := S1_point hfib ia P'.hX P'.hX1 P'.hD hβ hθ hθB P'.h1 P'.h2 P'.h3
      P'.h4 P'.h5 ca hu7 hs0 hs hΩ' b1 b2 b3 b4 k1 k2 k3 k4 hdir
    have et : t0 = t0' := same_pt e0 e0'
    rw [← et] at hT'
    have hXX : ‖X - X'‖ < 1 := cg_trans hT (cg_symm hT')
    refine ⟨hXX, ?_⟩
    have e : Y - Y' = (Y + 1 + X) + -(Y' + 1 + X') + -(X - X') := by ring
    rw [e]
    exact FlatExtra.nlt_add (FlatExtra.nlt_add hΩ (small_neg hΩ')) (small_neg hXX)

/-- **Two places of a curve fibre of the sum family** (`Pair23.sum_pair23`), with the matrix
relation of the exact case: `b = a` (`S₁`) or `b = a - 1` (`S₂ = J(S₁)`). -/
theorem sum_pair23' {a b d B C r θ : C7} {β : ℝ} {f : Fib} (hon : Norm23.onSum23 f = true)
    (hcv : curveE0 f 0 = true) (hu1 : f.u = 1) (hfa : f.a < 7) (qa : IsRat a) (qb : IsRat b)
    (qd : IsRat d) (qC : IsRat C) (qr : IsRat r) (qθ : IsRat θ) (ca : ‖a - (f.a : C7)‖ < 1)
    (cb : ‖b - (f.b : C7)‖ < 1) (cd : ‖d - (f.d : C7)‖ < 1) (hθB : θ * B = 1)
    (cv : ‖θ * C - (f.v : C7)‖ < 1) (cr : ‖θ ^ 2 * r - (f.rho : C7)‖ < 1) (hβ : 7 ≤ β)
    (hθ : ‖θ‖ * β = 1) (hB : ‖B‖ ≤ β) (hC : ‖C‖ ≤ β) {X Y X' Y' : C7}
    (P : PlaceHyp a b d B C r X Y) (P' : PlaceHyp a b d B C r X' Y') :
    (‖X - X'‖ < 1 ∧ ‖Y - Y'‖ < 1) ∨ (Y + 1 + X = 0 ∧ (b = a ∨ b = a - 1)) := by
  have ia := int_of_cong ca
  have ib := int_of_cong cb
  have idd := int_of_cong cd
  have i2 := norm_two_le
  -- the fibre
  have h := hon
  unfold Norm23.onSum23 at h
  simp only [Bool.and_eq_true, Bool.or_eq_true] at h
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
  have e1 : (f.d + f.a) % 7 = (1 + 2 * f.b) % 7 := of_decide_eq_true h1
  have ev : f.v = 1 := eq_of_beq h2
  have er : f.rho = 0 := eq_of_beq h3
  have hu : ‖θ * B - (f.u : C7)‖ < 1 := by
    rw [hθB, hu1, Nat.cast_one, sub_self, norm_zero]
    exact zero_lt_one
  have hβ1 : 1 < β := by linarith
  have hθ1 : ‖θ‖ < 1 := theta_lt_one hβ1 hθ
  have hθ0 : θ ≠ 0 := left_ne_zero_of_mul_eq_one hθB
  -- the normal coordinates are small
  have s1 : ‖d - (1 + 2 * b - a)‖ < 1 := by
    have c1 : ‖(d + a) - ((f.d : C7) + (f.a : C7))‖ < 1 := cg_add cd ca
    have c2 : ‖(1 + 2 * b) - (1 + 2 * (f.b : C7))‖ < 1 :=
      cg_add (cg_refl 1) (cg_mul (cg_refl 2) cb i2 (TPoint.norm_nat_le_one f.b))
    have c3 : ‖((f.d : C7) + (f.a : C7)) - (1 + 2 * (f.b : C7))‖ < 1 :=
      nat_cg e1 (by cast_ring)
    have e : d - (1 + 2 * b - a) = ((d + a) - ((f.d : C7) + (f.a : C7))) +
        (((f.d : C7) + (f.a : C7)) - (1 + 2 * (f.b : C7))) +
        -((1 + 2 * b) - (1 + 2 * (f.b : C7))) := by ring
    rw [e]
    exact FlatExtra.nlt_add (FlatExtra.nlt_add c1 c3) (by rw [norm_neg]; exact c2)
  have s2 : ‖θ * C - 1‖ < 1 := by
    have h := cv
    rw [ev, Nat.cast_one] at h
    exact h
  have s3 : ‖θ ^ 2 * r‖ < 1 := by
    have h := cr
    rw [er, Nat.cast_zero, sub_zero] at h
    exact h
  -- the transverse coordinate
  have hΩ : ∀ {U V : C7}, PlaceHyp a b d B C r U V → ‖V + 1 + U‖ < 1 := by
    intro U V Q
    have hE := E0_res_small ca cb cd hu cv cr Q.hX Q.hY Q.hD hβ hθ hB hC Q.h1 Q.h2 Q.h3
    have hc := curve_small hcv Q.hX.le Q.hY.le hE
    rw [eval_curve0, wC0, wC1] at hc
    exact Om_sum hc
  rcases h4 with h4 | h4
  · -- a non-flat fibre: the normal census of `Norm23`
    left
    have hm : (f.a, f.b) ∈ Norm23.sumFibs23 := mem_of_contains h4
    obtain ⟨s, c1, c2, c3, c4, hs0, hs, b1, b2, b3, b4, k1, k2, k3, k4, hdir⟩ :=
      select_dir (qd.sub ((isRat_one.add (isRat_two.mul qb)).sub qa))
        ((qθ.mul qC).sub isRat_one) ((qθ.pow 2).mul qr) qθ hθ0 s1 s2 s3 hθ1
    obtain ⟨t0, e0, hT⟩ := Norm23.sum_point_of Norm23.census_sum23 hm ia ib idd P.hX P.hX1
      P.hY.le P.hD hβ hθ hB hC hθB P.h1 P.h2 P.h3 P.h4 P.h5 ca cb hs0 hs (hΩ P) b1 b2 b3 b4
      k1 k2 k3 k4 hdir
    obtain ⟨t0', e0', hT'⟩ := Norm23.sum_point_of Norm23.census_sum23 hm ia ib idd P'.hX
      P'.hX1 P'.hY.le P'.hD hβ hθ hB hC hθB P'.h1 P'.h2 P'.h3 P'.h4 P'.h5 ca cb hs0 hs (hΩ P')
      b1 b2 b3 b4 k1 k2 k3 k4 hdir
    have et : t0 = t0' := same_pt e0 e0'
    rw [← et] at hT'
    have hXX : ‖X - X'‖ < 1 := cg_trans hT (cg_symm hT')
    refine ⟨hXX, ?_⟩
    have e : Y - Y' = (Y + 1 + X) + -(Y' + 1 + X') + -(X - X') := by ring
    rw [e]
    exact FlatExtra.nlt_add (FlatExtra.nlt_add (hΩ P) (small_neg (hΩ P'))) (small_neg hXX)
  · -- a flat fibre: the mixed census
    have hm : (f.a, f.b) ∈ Norm23.sumFlat23 := mem_of_contains h4
    rcases sumFlat_cases hm with hS1 | hS2
    · -- `S₁`
      have s1' : ‖d - (1 + a + 2 * (b - a))‖ < 1 := by
        have e : d - (1 + a + 2 * (b - a)) = d - (1 + 2 * b - a) := by ring
        rw [e]
        exact s1
      have s2' : ‖θ * C - 1 + θ / 2‖ < 1 := FlatExtra.nlt_add s2 (small_half hθ1)
      have s3' : ‖θ ^ 2 * r - θ ^ 2 / 12‖ < 1 := small_sub s3 (small_sq_div hθ1 norm_twelve)
      have su : ‖b - a‖ < 1 := by
        have e : b - a = (b - (f.b : C7)) - (a - (f.a : C7)) := by
          rw [hS1]
          ring
        rw [e]
        exact small_sub cb ca
      rcases S1_core' (mem_fibsS1 hfa) qa qb qd qC qr qθ ia ca hβ hθ hθB s1' s2' s3' su P P'
        (hΩ P) (hΩ P') with hag | ⟨hex, hba⟩
      · exact Or.inl hag
      · exact Or.inr ⟨hex, Or.inl hba⟩
    · -- `S₂ = J(S₁)`
      obtain ⟨θ', hθB', hθk, hθn, hθd⟩ := scaleJ hθB hθ1
      have hθ' : ‖θ'‖ * β = 1 := by
        rw [hθn]
        exact hθ
      have qB : IsRat B := by
        rw [eq_inv_of_mul_eq_one_right hθB]
        exact qθ.inv
      have qθ' : IsRat θ' := by
        rw [hθd]
        exact ((isRat_div isRat_one isRat_two).sub qB).inv
      have hk : ‖θ / 2 - 1‖ = 1 := norm_k hθ1
      have hk2 : ‖(θ / 2 - 1) ^ 2‖ = 1 := by rw [norm_pow, hk, one_pow]
      have s1J : ‖(1 - d) - (1 + (1 - a) + 2 * (-b - (1 - a)))‖ < 1 := by
        have e : (1 - d) - (1 + (1 - a) + 2 * (-b - (1 - a))) = -(d - (1 + 2 * b - a)) := by
          ring
        rw [e]
        exact small_neg s1
      have s2J : ‖θ' * (1 / 2 - C) - 1 + θ' / 2‖ < 1 := by
        refine small_of_mul_unit hk (P := -(θ * C - 1) + θ / 2) ?_ ?_
        · linear_combination (1 - C) * hθk
        · exact FlatExtra.nlt_add (small_neg s2) (small_half hθ1)
      have s3J : ‖θ' ^ 2 * (1 / 6 - r) - θ' ^ 2 / 12‖ < 1 := by
        refine small_of_mul_unit hk2 (P := θ ^ 2 / 12 - θ ^ 2 * r) ?_ ?_
        · linear_combination (1 / 12 - r) * (θ' * (θ / 2 - 1) + θ) * hθk
        · exact small_sub (small_sq_div hθ1 norm_twelve) s3
      have suJ : ‖-b - (1 - a)‖ < 1 := by
        have c : ‖((f.b + 1 : ℕ) : C7) - (f.a : C7)‖ < 1 := cg_nat (by omega)
        have e : -b - (1 - a) =
            -((b - (f.b : C7)) - (a - (f.a : C7)) + (((f.b + 1 : ℕ) : C7) - (f.a : C7))) := by
          push_cast
          ring
        rw [e]
        exact small_neg (FlatExtra.nlt_add (small_sub cb ca) c)
      have hΩJ : ∀ {U V : C7}, PlaceHyp a b d B C r U V → ‖(-1 - V) + 1 + (-1 - U)‖ < 1 := by
        intro U V Q
        have e : (-1 - V) + 1 + (-1 - U) = -(V + 1 + U) := by ring
        rw [e]
        exact small_neg (hΩ Q)
      have ia' : ‖1 - a‖ ≤ 1 := FlatExtra.norm_one_sub_le_one ia
      rcases S1_core' (mem_fibsS1 (Nat.mod_lt (8 - f.a) (by norm_num))) (isRat_one.sub qa)
          (isRat_neg qb)
          (isRat_one.sub qd) ((isRat_div isRat_one isRat_two).sub qC)
          ((isRat_div isRat_one isRat_six).sub qr) qθ' ia' (res_J hfa ca) hβ hθ' hθB' s1J s2J
          s3J suJ (placeJ P) (placeJ P') (hΩJ P) (hΩJ P') with ⟨hXX, hYY⟩ | ⟨hex, hba⟩
      · left
        refine ⟨?_, ?_⟩
        · have e : X - X' = -((-1 - X) - (-1 - X')) := by ring
          rw [e]
          exact small_neg hXX
        · have e : Y - Y' = -((-1 - Y) - (-1 - Y')) := by ring
          rw [e]
          exact small_neg hYY
      · right
        refine ⟨by linear_combination -hex, Or.inr ?_⟩
        linear_combination -hba

end PairPart

section LemmaPart

open NahmDR.Strassmann NahmDR.Branch7 NahmDR.Gauss7 NahmDR.Ncap NahmDR.Calc NahmDR.QPoly
  NahmDR.Univ NahmDR.Univ5 NahmDR.Top5 NahmDR.Deriv7 NahmDR.Chart1 NahmDR.Cen22 NahmDR.Trunc22
  NahmDR.FlatExtra NahmDR.Norm22 NahmDR.Lemma223 NahmDR.Pair23 NahmDR.Lemma238

/-! ## Exact curves -/

/-- The place lies on the curve of an exact finite family: the sum curve with the matrix on an
exact sum family (`b = a`, `b = a - 1`, or after the exchange `b = d`, `b = d - 1`), the
dual-sum curve, or the product curve with `ad - b² = -1` or `(b, d) = (1 - a, a)`. -/
def ExactCurve' (a b d X Y : C7) : Prop :=
  (Y + 1 + X = 0 ∧ (b = a ∨ b = a - 1 ∨ b = d ∨ b = d - 1)) ∨ (1 + X) * (1 + Y) = 1 ∨
    (X * Y = 1 ∧ (a * d - b ^ 2 = -1 ∨ (b = 1 - a ∧ d = a)))

theorem exact_swap' {a b d X Y : C7} (h : ExactCurve' d b a Y X) : ExactCurve' a b d X Y := by
  unfold ExactCurve' at h ⊢
  rcases h with ⟨h, hmat⟩ | h | ⟨h1, h2⟩
  · left
    refine ⟨by linear_combination h, ?_⟩
    rcases hmat with hmat | hmat | hmat | hmat
    · exact Or.inr (Or.inr (Or.inl hmat))
    · exact Or.inr (Or.inr (Or.inr hmat))
    · exact Or.inl hmat
    · exact Or.inr (Or.inl hmat)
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

/-! ## Two places -/

/-- **Two places of a curve fibre with direction `(1 : v)`** (`Lemma238.curve_pair`). -/
theorem curve_pair' {a b d B C r θ : C7} {β : ℝ} {f : Fib} (hf : Norm23.curveOne23 f = true)
    (hfa : f.a < 7) (qa : IsRat a) (qb : IsRat b) (qd : IsRat d) (qC : IsRat C) (qr : IsRat r)
    (qθ : IsRat θ) (ca : ‖a - (f.a : C7)‖ < 1) (cb : ‖b - (f.b : C7)‖ < 1)
    (cd : ‖d - (f.d : C7)‖ < 1) (hθB : θ * B = 1) (cv : ‖θ * C - (f.v : C7)‖ < 1)
    (cr : ‖θ ^ 2 * r - (f.rho : C7)‖ < 1) (hβ : 7 ≤ β) (hθ : ‖θ‖ * β = 1) (hB : ‖B‖ ≤ β)
    (hC : ‖C‖ ≤ β) {X Y X' Y' : C7} (P : PlaceHyp a b d B C r X Y)
    (P' : PlaceHyp a b d B C r X' Y') :
    (‖X - X'‖ < 1 ∧ ‖Y - Y'‖ < 1) ∨ ExactCurve' a b d X Y := by
  have h := hf
  unfold Norm23.curveOne23 at h
  simp only [Bool.and_eq_true, Bool.or_eq_true] at h
  obtain ⟨hu, (⟨hon, hcv⟩ | ⟨hon, hcv⟩) | ⟨hon, hcv⟩⟩ := h
  · rcases sum_pair23' hon hcv (eq_of_beq hu) hfa qa qb qd qC qr qθ ca cb cd hθB cv cr hβ hθ hB
      hC P P' with hag | ⟨hex, hmat⟩
    · exact Or.inl hag
    · refine Or.inr (Or.inl ⟨hex, ?_⟩)
      rcases hmat with hmat | hmat
      · exact Or.inl hmat
      · exact Or.inr (Or.inl hmat)
  · rcases prod_pair23 hon hcv (eq_of_beq hu) qa qb qd qC qr qθ ca cb cd hθB cv cr hβ hθ hB hC
      P P' with hag | hex
    · exact Or.inl hag
    · exact Or.inr (Or.inr (Or.inr hex))
  · rcases dual_pair23 hon hcv (eq_of_beq hu) hfa qa qb qd qC qr qθ ca cb cd hθB cv cr hβ hθ hB
      hC P P' with hag | hex
    · exact Or.inl hag
    · exact Or.inr (Or.inr (Or.inl hex))

/-- **Any two determinant-unit places have the same residues of `X` and `Y`**, unless the first
one lies on the curve of an exact finite family (`Lemma238.place_pair23`). -/
theorem place_pair23' {a b d B C r : C7} (qa : IsRat a) (qb : IsRat b) (qd : IsRat d)
    (qB : IsRat B) (qC : IsRat C) (qr : IsRat r) {a0 b0 d0 : ℕ} (ha0 : a0 < 7) (hb0 : b0 < 7)
    (hd0 : d0 < 7) (ca : ‖a - (a0 : C7)‖ < 1) (cb : ‖b - (b0 : C7)‖ < 1)
    (cd : ‖d - (d0 : C7)‖ < 1) (hm : Cen23.inM a0 b0 d0 = true) (hpole : 7 ≤ max ‖B‖ ‖C‖)
    {X Y X' Y' : C7} (P : PlaceHyp a b d B C r X Y) (P' : PlaceHyp a b d B C r X' Y') :
    (‖X - X'‖ < 1 ∧ ‖Y - Y'‖ < 1) ∨ ExactCurve' a b d X Y := by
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
      · exact curve_pair' hone ha0 qa qb qd qC qr qθ ca cb cd hθB cv cr hβ hθ le_rfl hBC P P'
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
        rcases curve_pair' hex1.2 hd0 qd qb qa qB qr qθ cd cb ca hθC hu cr hβ hθ le_rfl hlt.le
          (placeS P) (placeS P') with ⟨hYY, hXX⟩ | hex
        · exact Or.inl ⟨hXX, hYY⟩
        · exact Or.inr (exact_swap' hex)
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

/-- **A place on an exact curve** (`Lemma238.exact_pair`). The sum curve is excluded when the
matrix is not on the exact sum families, the dual-sum curve always, the product curve with
`ad - b² = -1` when `x + y = 1` excludes it. -/
theorem exact_pair' (aq bq dq : ℚ) {x y : K} (hx1 : x ≠ 1) (hy1 : y ≠ 1)
    (hsum : x * y = 1 → (bq = aq ∨ bq = aq - 1 ∨ bq = dq ∨ bq = dq - 1) → False)
    (hdual : (1 - x) * (1 - y) ≠ 1) (hΔ : x + y = 1 → aq * dq - bq ^ 2 ≠ -1)
    (hhalf : x + y = 1 → bq = 1 - aq → dq = aq → x = 1 / 2 ∧ y = 1 / 2)
    (σ σ' : K →ₐ[ℚ] PadicAlgCl 7)
    (hex : ExactCurve' (aq : C7) (bq : C7) (dq : C7) (emb σ (x / (1 - x)))
      (emb σ (y / (1 - y)))) :
    ‖emb σ (x / (1 - x)) - emb σ' (x / (1 - x))‖ < 1 ∧
      ‖emb σ (y / (1 - y)) - emb σ' (y / (1 - y))‖ < 1 := by
  have h1x : (1 : K) - x ≠ 0 := sub_ne_zero.mpr hx1.symm
  have h1y : (1 : K) - y ≠ 0 := sub_ne_zero.mpr hy1.symm
  have hX : x / (1 - x) * (1 - x) = x := div_mul_cancel₀ x h1x
  have hY : y / (1 - y) * (1 - y) = y := div_mul_cancel₀ y h1y
  unfold ExactCurve' at hex
  rcases hex with ⟨h, hmat⟩ | h | ⟨h, h2⟩
  · -- the sum curve: `xy = 1`
    exfalso
    have e : emb σ (y / (1 - y) + 1 + x / (1 - x)) = 0 := by
      rw [map_add, map_add, map_one]
      exact h
    have e2 : y / (1 - y) + 1 + x / (1 - x) = 0 := (map_eq_zero (emb σ)).mp e
    have e3 : (y / (1 - y) + 1 + x / (1 - x)) * ((1 - x) * (1 - y)) = 1 - x * y := by
      linear_combination (1 - x) * hY + (1 - y) * hX
    rw [e2, zero_mul] at e3
    refine hsum (by linear_combination e3) ?_
    rcases hmat with hmat | hmat | hmat | hmat
    · exact Or.inl (by exact_mod_cast hmat)
    · exact Or.inr (Or.inl (by exact_mod_cast hmat))
    · exact Or.inr (Or.inr (Or.inl (by exact_mod_cast hmat)))
    · exact Or.inr (Or.inr (Or.inr (by exact_mod_cast hmat)))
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
      apply hΔ hs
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

/-- **Lemma 23.8** (`Lemma238.det_unit_embeddings_le_one23`) with the weaker hypotheses on the
exact curves. -/
theorem det_unit_embeddings_le_one23' {m : ℕ} {α β δ : ℤ} (hm : Nat.Coprime 7 m)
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
    (hsum : x * y = 1 → (bq = aq ∨ bq = aq - 1 ∨ bq = dq ∨ bq = dq - 1) → False)
    (hdual : (1 - x) * (1 - y) ≠ 1) (hΔ : x + y = 1 → aq * dq - bq ^ 2 ≠ -1)
    (hhalf : x + y = 1 → bq = 1 - aq → dq = aq → x = 1 / 2 ∧ y = 1 / 2) :
    (Finset.univ.filter fun σ : K →ₐ[ℚ] PadicAlgCl 7 => ‖emb σ x‖ = 1 ∧
      ‖emb σ (1 - x)‖ = 1 ∧ ‖emb σ y‖ = 1 ∧ ‖emb σ (1 - y)‖ = 1 ∧
      ‖emb σ (hessDet (aq : K) (bq : K) (dq : K) (x / (1 - x)) (y / (1 - y)))‖ = 1).card ≤
      1 := by
  classical
  refine Unit22.unit_embeddings_le_one hm aq bq dq haq hbq hdq hgen hx1 hy1 E1 E2 ?_
  intro σ σ' hσ hσ'
  rcases place_pair23' (isRat_rat aq) (isRat_rat bq) (isRat_rat dq) (isRat_rat Bq)
      (isRat_rat Cq) (isRat_rat rq) ha0 hb0 hd0 ca cb cd hM hpole
      (place_of aq bq dq Bq Cq rq hx1 hy1 hl1 hl σ hσ)
      (place_of aq bq dq Bq Cq rq hx1 hy1 hl1 hl σ' hσ') with hag | hex
  · exact hag
  · exact exact_pair' aq bq dq hx1 hy1 hsum hdual hΔ hhalf σ σ' hex

end LemmaPart

section ThmPart

open NahmDR.Strassmann NahmDR.Branch7 NahmDR.Ncap NahmDR.Chart1 NahmDR.Cen22 NahmDR.FlatExtra
  NahmDR.Lemma223 NahmDR.Asm22 NahmDR.Thm221 NahmDR.Thm231

variable {K : Type*} [Field K] [CharZero K] [FiniteDimensional ℚ K]

/-! ## Theorem 23.1 -/

set_option maxHeartbeats 1000000 in
/-- **Theorem 23.1 from the statements about embeddings** (`Thm231.embeddings_core23`). -/
theorem embeddings_core23' {m : ℕ} {α β δ : ℤ} (hm : Nat.Coprime 7 m)
    (aq bq dq Bq Cq rq : ℚ) (haq : aq * m = α) (hbq : bq * m = β) (hdq : dq * m = δ)
    {a0 b0 d0 : ℕ} (ha0 : a0 < 7) (hb0 : b0 < 7) (hd0 : d0 < 7)
    (ca : ‖(aq : C7) - (a0 : C7)‖ < 1) (cb : ‖(bq : C7) - (b0 : C7)‖ < 1)
    (cd : ‖(dq : C7) - (d0 : C7)‖ < 1) (hM : Cen23.inM a0 b0 d0 = true)
    (hpole : 7 ≤ max ‖(Bq : C7)‖ ‖(Cq : C7)‖) {x y : K}
    (hgen : Algebra.adjoin ℚ {x, y} = ⊤) (hx1 : x ≠ 1) (hy1 : y ≠ 1)
    (E1 : (1 - x) ^ m = x ^ α * y ^ β) (E2 : (1 - y) ^ m = x ^ β * y ^ δ)
    (hDK : hessDet (aq : K) (bq : K) (dq : K) (x / (1 - x)) (y / (1 - y)) ≠ 0)
    (hl1 : lam (aq : K) (bq : K) (dq : K) (Bq : K) (Cq : K) (x / (1 - x)) (y / (1 - y)) 1 =
      (rq : K))
    (hl : ∀ j ∈ [2, 3, 4, 5],
      lam (aq : K) (bq : K) (dq : K) (Bq : K) (Cq : K) (x / (1 - x)) (y / (1 - y)) j = 0)
    (hsum : x * y = 1 → (bq = aq ∨ bq = aq - 1 ∨ bq = dq ∨ bq = dq - 1) → False)
    (hdual : (1 - x) * (1 - y) ≠ 1) (hΔ : x + y = 1 → aq * dq - bq ^ 2 ≠ -1)
    (hhalf : x + y = 1 → bq = 1 - aq → dq = aq → x = 1 / 2 ∧ y = 1 / 2)
    (hcxK : x ^ 2 - x + 1 ≠ 0) (hcyK : y ^ 2 - y + 1 ≠ 0)
    (hU : ∀ σ : K →ₐ[ℚ] PadicAlgCl 7, ‖emb σ x‖ = 1 ∧ ‖emb σ (1 - x)‖ = 1 ∧ ‖emb σ y‖ = 1 ∧
      ‖emb σ (1 - y)‖ = 1)
    (nX : ∏ σ : K →ₐ[ℚ] PadicAlgCl 7, emb σ (x / (1 - x)) = 1 ∨
      ∏ σ : K →ₐ[ℚ] PadicAlgCl 7, emb σ (x / (1 - x)) = -1)
    (nX1 : ∏ σ : K →ₐ[ℚ] PadicAlgCl 7, emb σ (1 + x / (1 - x)) = 1 ∨
      ∏ σ : K →ₐ[ℚ] PadicAlgCl 7, emb σ (1 + x / (1 - x)) = -1)
    (nY : ∏ σ : K →ₐ[ℚ] PadicAlgCl 7, emb σ (y / (1 - y)) = 1 ∨
      ∏ σ : K →ₐ[ℚ] PadicAlgCl 7, emb σ (y / (1 - y)) = -1)
    (nY1 : ∏ σ : K →ₐ[ℚ] PadicAlgCl 7, emb σ (1 + y / (1 - y)) = 1 ∨
      ∏ σ : K →ₐ[ℚ] PadicAlgCl 7, emb σ (1 + y / (1 - y)) = -1) :
    Module.finrank ℚ K ≤ 4 := by
  classical
  have haC : (aq : C7) * m = α := by
    have h := congrArg (fun q : ℚ => (q : C7)) haq
    simp only [Rat.cast_mul, Rat.cast_natCast, Rat.cast_intCast] at h
    exact h
  have hbC : (bq : C7) * m = β := by
    have h := congrArg (fun q : ℚ => (q : C7)) hbq
    simp only [Rat.cast_mul, Rat.cast_natCast, Rat.cast_intCast] at h
    exact h
  have hdC : (dq : C7) * m = δ := by
    have h := congrArg (fun q : ℚ => (q : C7)) hdq
    simp only [Rat.cast_mul, Rat.cast_natCast, Rat.cast_intCast] at h
    exact h
  -- the scale of the shift
  obtain ⟨θ, βr, u0, v0, hβ, hθ, hB, hC, cu, cv, hprim⟩ :=
    Thm221.shift_scale (isRat_rat Bq) (isRat_rat Cq) hpole
  -- the places
  have hpt : ∀ σ : K →ₐ[ℚ] PadicAlgCl 7,
      PtFacts (aq : C7) (bq : C7) (dq : C7) (Bq : C7) (Cq : C7) (rq : C7) m α β δ (emb σ x)
        (emb σ y) (emb σ (x / (1 - x))) (emb σ (y / (1 - y))) :=
    fun σ => Thm221.pt_of aq bq dq Bq Cq rq hx1 hy1 E1 E2 hDK hl1 hl σ (hU σ)
  have sD : ∀ ρ : K →ₐ[ℚ] PadicAlgCl 7,
      emb ρ (hessDet (aq : K) (bq : K) (dq : K) (x / (1 - x)) (y / (1 - y))) =
        hessDet (aq : C7) (bq : C7) (dq : C7) (emb ρ (x / (1 - x))) (emb ρ (y / (1 - y))) := by
    intro ρ
    rw [map_hessDet (emb ρ), map_ratCast (emb ρ), map_ratCast (emb ρ), map_ratCast (emb ρ)]
  -- Lemma 23.8: at most one place with a unit determinant
  have hle := det_unit_embeddings_le_one23' hm aq bq dq Bq Cq rq haq hbq hdq ha0 hb0
    hd0 ca cb cd hM hpole hgen hx1 hy1 E1 E2 hl1 hl hsum hdual hΔ hhalf
  rw [Finset.card_le_one] at hle
  have hunit : ∀ σ τ : K →ₐ[ℚ] PadicAlgCl 7,
      ‖hessDet (aq : C7) (bq : C7) (dq : C7) (emb σ (x / (1 - x)))
        (emb σ (y / (1 - y)))‖ = 1 →
      ‖hessDet (aq : C7) (bq : C7) (dq : C7) (emb τ (x / (1 - x)))
        (emb τ (y / (1 - y)))‖ = 1 → σ = τ := by
    intro σ τ hσ hτ
    obtain ⟨a1, a2, a3, a4⟩ := hU σ
    obtain ⟨b1, b2, b3, b4⟩ := hU τ
    have dσ : ‖emb σ (hessDet (aq : K) (bq : K) (dq : K) (x / (1 - x)) (y / (1 - y)))‖ = 1 := by
      rw [sD σ]
      exact hσ
    have dτ : ‖emb τ (hessDet (aq : K) (bq : K) (dq : K) (x / (1 - x)) (y / (1 - y)))‖ = 1 := by
      rw [sD τ]
      exact hτ
    exact hle σ (Finset.mem_filter.mpr ⟨Finset.mem_univ σ, a1, a2, a3, a4, dσ⟩) τ
      (Finset.mem_filter.mpr ⟨Finset.mem_univ τ, b1, b2, b3, b4, dτ⟩)
  -- the norms
  have nX1' : ∏ σ : K →ₐ[ℚ] PadicAlgCl 7, (1 + emb σ (x / (1 - x))) = 1 ∨
      ∏ σ : K →ₐ[ℚ] PadicAlgCl 7, (1 + emb σ (x / (1 - x))) = -1 := by
    have ec : ∏ σ : K →ₐ[ℚ] PadicAlgCl 7, emb σ (1 + x / (1 - x)) =
        ∏ σ : K →ₐ[ℚ] PadicAlgCl 7, (1 + emb σ (x / (1 - x))) :=
      Finset.prod_congr rfl fun σ _ => by rw [map_add (emb σ), map_one (emb σ)]
    rw [ec] at nX1
    exact nX1
  have nY1' : ∏ σ : K →ₐ[ℚ] PadicAlgCl 7, (1 + emb σ (y / (1 - y))) = 1 ∨
      ∏ σ : K →ₐ[ℚ] PadicAlgCl 7, (1 + emb σ (y / (1 - y))) = -1 := by
    have ec : ∏ σ : K →ₐ[ℚ] PadicAlgCl 7, emb σ (1 + y / (1 - y)) =
        ∏ σ : K →ₐ[ℚ] PadicAlgCl 7, (1 + emb σ (y / (1 - y))) :=
      Finset.prod_congr rfl fun σ _ => by rw [map_add (emb σ), map_one (emb σ)]
    rw [ec] at nY1
    exact nY1
  -- the field is real: no cyclotomic points
  have hcx : ∀ σ : K →ₐ[ℚ] PadicAlgCl 7, emb σ x ^ 2 - emb σ x + 1 ≠ 0 := by
    intro σ
    have h := (map_ne_zero (emb σ)).mpr hcxK
    rwa [map_add (emb σ), map_sub (emb σ), map_pow (emb σ), map_one (emb σ)] at h
  have hcy : ∀ σ : K →ₐ[ℚ] PadicAlgCl 7, emb σ y ^ 2 - emb σ y + 1 ≠ 0 := by
    intro σ
    have h := (map_ne_zero (emb σ)).mpr hcyK
    rwa [map_add (emb σ), map_sub (emb σ), map_pow (emb σ), map_one (emb σ)] at h
  have hc := card_embeddings (K := K)
  rw [← hc]
  exact core23 hm (isRat_rat Bq) (isRat_rat Cq) (isRat_rat rq) (isRat_rat aq) (isRat_rat bq)
    (isRat_rat dq) haC hbC hdC ha0 hb0 hd0 ca cb cd cu cv hM hβ hθ hB hC hprim
    (fun σ : K →ₐ[ℚ] PadicAlgCl 7 => emb σ x) (fun σ : K →ₐ[ℚ] PadicAlgCl 7 => emb σ y)
    (fun σ : K →ₐ[ℚ] PadicAlgCl 7 => emb σ (x / (1 - x)))
    (fun σ : K →ₐ[ℚ] PadicAlgCl 7 => emb σ (y / (1 - y))) hpt
    (fun σ τ hx hy => embedding_ext hgen hx hy) hunit nX nX1' nY nY1' hcx hcy

set_option maxHeartbeats 1000000 in
/-- **Theorem 23.1** (`Thm231.finrank_le_four23`) with the weaker hypotheses on the exact
curves. -/
theorem finrank_le_four23' {m : ℕ} {α β δ : ℤ} (hm : Nat.Coprime 7 m)
    (aq bq dq Bq Cq rq : ℚ) (haq : aq * m = α) (hbq : bq * m = β) (hdq : dq * m = δ)
    {a0 b0 d0 : ℕ} (ha0 : a0 < 7) (hb0 : b0 < 7) (hd0 : d0 < 7)
    (ca : ‖(aq : C7) - (a0 : C7)‖ < 1) (cb : ‖(bq : C7) - (b0 : C7)‖ < 1)
    (cd : ‖(dq : C7) - (d0 : C7)‖ < 1) (hM : Cen23.inM a0 b0 d0 = true)
    (hpole : 7 ≤ max ‖(Bq : C7)‖ ‖(Cq : C7)‖) {x y : K}
    (hgen : Algebra.adjoin ℚ {x, y} = ⊤) (hx1 : x ≠ 1) (hy1 : y ≠ 1)
    (E1 : (1 - x) ^ m = x ^ α * y ^ β) (E2 : (1 - y) ^ m = x ^ β * y ^ δ)
    (hDK : hessDet (aq : K) (bq : K) (dq : K) (x / (1 - x)) (y / (1 - y)) ≠ 0)
    (hl1 : lam (aq : K) (bq : K) (dq : K) (Bq : K) (Cq : K) (x / (1 - x)) (y / (1 - y)) 1 =
      (rq : K))
    (hl : ∀ j ∈ [2, 3, 4, 5],
      lam (aq : K) (bq : K) (dq : K) (Bq : K) (Cq : K) (x / (1 - x)) (y / (1 - y)) j = 0)
    (hsum : x * y = 1 → (bq = aq ∨ bq = aq - 1 ∨ bq = dq ∨ bq = dq - 1) → False)
    (hdual : (1 - x) * (1 - y) ≠ 1) (hΔ : x + y = 1 → aq * dq - bq ^ 2 ≠ -1)
    (hhalf : x + y = 1 → bq = 1 - aq → dq = aq → x = 1 / 2 ∧ y = 1 / 2)
    (hcxK : x ^ 2 - x + 1 ≠ 0) (hcyK : y ^ 2 - y + 1 ≠ 0)
    (gX : Thm221.IsGlobalUnit (x / (1 - x))) (gX1 : Thm221.IsGlobalUnit (1 + x / (1 - x)))
    (gY : Thm221.IsGlobalUnit (y / (1 - y))) (gY1 : Thm221.IsGlobalUnit (1 + y / (1 - y))) :
    Module.finrank ℚ K ≤ 4 := by
  have h1x : (1 : K) - x ≠ 0 := sub_ne_zero.mpr hx1.symm
  have h1y : (1 : K) - y ≠ 0 := sub_ne_zero.mpr hy1.symm
  have hXx : x / (1 - x) * (1 - x) = x := div_mul_cancel₀ x h1x
  have hYy : y / (1 - y) * (1 - y) = y := div_mul_cancel₀ y h1y
  have h1X1 : (1 + x / (1 - x)) * (1 - x) = 1 := by linear_combination hXx
  have h1Y1 : (1 + y / (1 - y)) * (1 - y) = 1 := by linear_combination hYy
  have hU : ∀ σ : K →ₐ[ℚ] PadicAlgCl 7, ‖emb σ x‖ = 1 ∧ ‖emb σ (1 - x)‖ = 1 ∧
      ‖emb σ y‖ = 1 ∧ ‖emb σ (1 - y)‖ = 1 := by
    intro σ
    have aX : ‖emb σ (x / (1 - x))‖ = 1 := Thm221.unit_norm_emb gX σ
    have aX1 : ‖emb σ (1 + x / (1 - x))‖ = 1 := Thm221.unit_norm_emb gX1 σ
    have aY : ‖emb σ (y / (1 - y))‖ = 1 := Thm221.unit_norm_emb gY σ
    have aY1 : ‖emb σ (1 + y / (1 - y))‖ = 1 := Thm221.unit_norm_emb gY1 σ
    have n1x : ‖emb σ (1 - x)‖ = 1 := by
      have e : emb σ (1 + x / (1 - x)) * emb σ (1 - x) = 1 := by
        rw [← RingHom.map_mul (emb σ), h1X1, RingHom.map_one (emb σ)]
      have e2 := congrArg norm e
      rw [norm_mul, aX1, one_mul, norm_one] at e2
      exact e2
    have nx : ‖emb σ x‖ = 1 := by
      have e : emb σ (x / (1 - x)) * emb σ (1 - x) = emb σ x := by
        rw [← RingHom.map_mul (emb σ), hXx]
      have e2 := congrArg norm e
      rw [norm_mul, aX, n1x, mul_one] at e2
      exact e2.symm
    have n1y : ‖emb σ (1 - y)‖ = 1 := by
      have e : emb σ (1 + y / (1 - y)) * emb σ (1 - y) = 1 := by
        rw [← RingHom.map_mul (emb σ), h1Y1, RingHom.map_one (emb σ)]
      have e2 := congrArg norm e
      rw [norm_mul, aY1, one_mul, norm_one] at e2
      exact e2
    have ny : ‖emb σ y‖ = 1 := by
      have e : emb σ (y / (1 - y)) * emb σ (1 - y) = emb σ y := by
        rw [← RingHom.map_mul (emb σ), hYy]
      have e2 := congrArg norm e
      rw [norm_mul, aY, n1y, mul_one] at e2
      exact e2.symm
    exact ⟨nx, n1x, ny, n1y⟩
  exact embeddings_core23' hm aq bq dq Bq Cq rq haq hbq hdq ha0 hb0 hd0 ca cb cd hM hpole hgen
    hx1 hy1 E1 E2 hDK hl1 hl hsum hdual hΔ hhalf hcxK hcyK hU (Thm221.unit_prod_emb gX)
    (Thm221.unit_prod_emb gX1) (Thm221.unit_prod_emb gY) (Thm221.unit_prod_emb gY1)

/-! ## The exact families at a real embedding -/

/-- On the sum curve `xy = 1` the exact sum families `b = a` and `b = a - 1` contradict the
global units: at a real embedding the first Nahm equation gives `x = 2`, respectively
`x = 1/2`. -/
theorem sum_excl (ρ : K →+* ℝ) {m : ℕ} (hm0 : m ≠ 0) {α β : ℤ} {x y : K} (hx0 : x ≠ 0)
    (hx1 : x ≠ 1) (hxy : x * y = 1) (E : (1 - x) ^ m = x ^ α * y ^ β)
    (gX : Thm221.IsGlobalUnit (x / (1 - x))) (gX1 : Thm221.IsGlobalUnit (1 + x / (1 - x)))
    (h : β = α ∨ β = α - m) : False := by
  have hmZ : (m : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr hm0
  have hy : y = x⁻¹ := eq_inv_of_mul_eq_one_right hxy
  rw [hy, inv_zpow', ← zpow_add₀ hx0] at E
  rcases h with h | h
  · -- `b = a`: `(1 - x)^m = 1`, so `x = 2`
    have he : α + -β = 0 := by omega
    rw [he, zpow_zero] at E
    have E' : (1 - x) ^ (m : ℤ) = 1 := by
      rw [zpow_natCast]
      exact E
    rcases BP.pm_one_of_zpow ρ hmZ E' with h1 | h1
    · exact hx0 (by linear_combination -h1)
    · have hx2 : x = 2 := by linear_combination -h1
      have hint := gX.2.2
      have e : (x / (1 - x))⁻¹ = -(2 : K)⁻¹ := by
        rw [hx2]
        norm_num
      rw [e] at hint
      have h2 := hint.neg
      rw [neg_neg] at h2
      exact BP.half_not_integral h2
  · -- `b = a - 1`: `(1 - x)^m = x^m`, so `x = 1/2`
    have he : α + -β = (m : ℤ) := by omega
    rw [he, zpow_natCast] at E
    have E' : ((1 - x) / x) ^ (m : ℤ) = 1 := by
      rw [zpow_natCast, div_pow, E, div_self (pow_ne_zero m hx0)]
    rcases BP.pm_one_of_zpow ρ hmZ E' with h1 | h1
    · have h2 : 1 - x = x := by
        rw [div_eq_iff hx0, one_mul] at h1
        exact h1
      have hx2 : x = 1 / 2 := by linear_combination (-1 / 2 : K) * h2
      have hint := gX1.2.2
      have e : (1 + x / (1 - x))⁻¹ = (2 : K)⁻¹ := by
        rw [hx2]
        norm_num
      rw [e] at hint
      exact BP.half_not_integral hint
    · have h2 : 1 - x = -x := by
        rw [div_eq_iff hx0, neg_one_mul] at h1
        exact h1
      have h3 : (1 : K) = 0 := by linear_combination h2
      exact one_ne_zero h3

/-- A residue `n < 7` with small norm is zero. -/
theorem res_zero_of_small {n : ℕ} (hn : n < 7) (h : ‖(n : C7)‖ < 1) : n = 0 := by
  by_contra h0
  have hc : Nat.Coprime 7 n :=
    (Nat.Prime.coprime_iff_not_dvd Nat.prime_seven).mpr fun hd =>
      h0 (Nat.eq_zero_of_dvd_of_lt hd hn)
  have h1 := C7.norm_natCast_eq_one hc
  rw [h1] at h
  exact lt_irrefl _ h

/-- The residue row `(0, 1, 0)` of the zero-cubic centre is not in `M`. -/
theorem not_inM_centre : ¬ (Cen23.inM 0 1 0 = true) := by
  first
    | decide
    | native_decide

/-! ## The row -/

set_option maxHeartbeats 1000000 in
/-- **Row R2** (Theorem 23.1) for a field with a real embedding. Let `K = ℚ(x, y)`, where
`(x, y)` satisfies the Nahm equations `(1 - x)^m = x^α y^β`, `(1 - y)^m = x^β y^δ` of the matrix
`(α/m, β/m; β/m, δ/m)`, with `m` prime to `7`. Assume that the residue row `(a₀, b₀, d₀)` is in
`M23`, that the rational shifts `B, C` have a pole at `7`, that `X = x/(1 - x)`, `1 + X`,
`Y = y/(1 - y)`, `1 + Y` are global units, that `D ≠ 0`, that `λ₁ = r ∈ ℚ`,
`λ₂ = λ₃ = λ₄ = λ₅ = 0`, that `(1 - x)(1 - y) ≠ 1`, and that `ad - b² ≠ -1` if `x + y = 1`.
Then `[K : ℚ] ≤ 4`. -/
theorem r2_finrank (ρ : K →+* ℝ) {m : ℕ} {α β δ : ℤ} (hm : Nat.Coprime 7 m)
    (aq bq dq Bq Cq rq : ℚ) (haq : aq * m = α) (hbq : bq * m = β) (hdq : dq * m = δ)
    {a0 b0 d0 : ℕ} (ha0 : a0 < 7) (hb0 : b0 < 7) (hd0 : d0 < 7)
    (ca : ‖(aq : C7) - (a0 : C7)‖ < 1) (cb : ‖(bq : C7) - (b0 : C7)‖ < 1)
    (cd : ‖(dq : C7) - (d0 : C7)‖ < 1) (hM : Cen23.inM a0 b0 d0 = true)
    (hpole : 7 ≤ max ‖(Bq : C7)‖ ‖(Cq : C7)‖) {x y : K}
    (hgen : Algebra.adjoin ℚ {x, y} = ⊤) (hx1 : x ≠ 1) (hy1 : y ≠ 1)
    (E1 : (1 - x) ^ m = x ^ α * y ^ β) (E2 : (1 - y) ^ m = x ^ β * y ^ δ)
    (hDK : hessDet (aq : K) (bq : K) (dq : K) (x / (1 - x)) (y / (1 - y)) ≠ 0)
    (hl1 : lam (aq : K) (bq : K) (dq : K) (Bq : K) (Cq : K) (x / (1 - x)) (y / (1 - y)) 1 =
      (rq : K))
    (hl : ∀ j ∈ [2, 3, 4, 5],
      lam (aq : K) (bq : K) (dq : K) (Bq : K) (Cq : K) (x / (1 - x)) (y / (1 - y)) j = 0)
    (hdual : (1 - x) * (1 - y) ≠ 1) (hΔ : x + y = 1 → aq * dq - bq ^ 2 ≠ -1)
    (gX : Thm221.IsGlobalUnit (x / (1 - x))) (gX1 : Thm221.IsGlobalUnit (1 + x / (1 - x)))
    (gY : Thm221.IsGlobalUnit (y / (1 - y))) (gY1 : Thm221.IsGlobalUnit (1 + y / (1 - y))) :
    Module.finrank ℚ K ≤ 4 := by
  have hm0 : m ≠ 0 := by
    intro h0
    rw [h0] at hm
    exact absurd hm (by decide)
  have hmQ : (m : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hm0
  have hx0 : x ≠ 0 := fun h => gX.1 (by rw [h, zero_div])
  have hy0 : y ≠ 0 := fun h => gY.1 (by rw [h, zero_div])
  -- the exact sum families
  have hsum : x * y = 1 → (bq = aq ∨ bq = aq - 1 ∨ bq = dq ∨ bq = dq - 1) → False := by
    intro hxy hmat
    have hyx : y * x = 1 := by
      rw [mul_comm]
      exact hxy
    have E2' : (1 - y) ^ m = y ^ δ * x ^ β := by
      rw [mul_comm]
      exact E2
    rcases hmat with h | h | h | h
    · refine sum_excl ρ hm0 hx0 hx1 hxy E1 gX gX1 (Or.inl ?_)
      have e : (β : ℚ) = (α : ℚ) := by rw [← hbq, ← haq, h]
      exact_mod_cast e
    · refine sum_excl ρ hm0 hx0 hx1 hxy E1 gX gX1 (Or.inr ?_)
      have e : (β : ℚ) = (α : ℚ) - (m : ℚ) := by
        rw [← hbq, ← haq, h]
        ring
      exact_mod_cast e
    · refine sum_excl ρ hm0 hy0 hy1 hyx E2' gY gY1 (Or.inl ?_)
      have e : (β : ℚ) = (δ : ℚ) := by rw [← hbq, ← hdq, h]
      exact_mod_cast e
    · refine sum_excl ρ hm0 hy0 hy1 hyx E2' gY gY1 (Or.inr ?_)
      have e : (β : ℚ) = (δ : ℚ) - (m : ℚ) := by
        rw [← hbq, ← hdq, h]
        ring
      exact_mod_cast e
  -- the field is real: no cyclotomic points
  have hcxK : x ^ 2 - x + 1 ≠ 0 := by
    intro h
    have hr := congrArg ρ h
    rw [map_add, map_sub, map_pow, map_one, map_zero] at hr
    nlinarith [sq_nonneg (ρ x - 1 / 2)]
  have hcyK : y ^ 2 - y + 1 ≠ 0 := by
    intro h
    have hr := congrArg ρ h
    rw [map_add, map_sub, map_pow, map_one, map_zero] at hr
    nlinarith [sq_nonneg (ρ y - 1 / 2)]
  -- the exact product family `(a, 1 - a; 1 - a, a)`: `x = y = 1/2`
  have hhalf : x + y = 1 → bq = 1 - aq → dq = aq → x = 1 / 2 ∧ y = 1 / 2 := by
    intro hs hb hd
    -- `a ≠ 0`, because the residue row `(0, 1, 0)` is not in `M`
    have ha : aq ≠ 0 := by
      intro ha
      have hb1 : bq = 1 := by rw [hb, ha, sub_zero]
      have hd0' : dq = 0 := by rw [hd, ha]
      have ca' := ca
      have cb' := cb
      have cd' := cd
      rw [ha, Rat.cast_zero, zero_sub, norm_neg] at ca'
      rw [hb1, Rat.cast_one] at cb'
      rw [hd0', Rat.cast_zero, zero_sub, norm_neg] at cd'
      have ea : a0 = 0 := res_zero_of_small ha0 ca'
      have ed : d0 = 0 := res_zero_of_small hd0 cd'
      have eb : b0 = 1 := by
        by_contra hne
        rcases Nat.lt_or_ge b0 1 with hlt | hge
        · have e0 : b0 = 0 := by omega
          rw [e0, Nat.cast_zero, sub_zero, norm_one] at cb'
          exact lt_irrefl _ cb'
        · have hk : b0 - 1 < 7 := by omega
          have hk0 : b0 - 1 ≠ 0 := by omega
          have hsm : ‖((b0 - 1 : ℕ) : C7)‖ < 1 := by
            rw [Nat.cast_sub hge, Nat.cast_one, norm_sub_rev]
            exact cb'
          exact hk0 (res_zero_of_small hk hsm)
      have hM' := hM
      rw [ea, eb, ed] at hM'
      exact not_inM_centre hM'
    have hα : α ≠ 0 := by
      intro h0
      have e : aq * (m : ℚ) = 0 := by rw [haq, h0, Int.cast_zero]
      rcases mul_eq_zero.mp e with h | h
      · exact ha h
      · exact hmQ h
    have hβ : β = (m : ℤ) - α := by
      have e : (β : ℚ) = (m : ℚ) - (α : ℚ) := by
        rw [← hbq, ← haq, hb]
        ring
      exact_mod_cast e
    have e1 : 1 - x = y := by linear_combination -hs
    have E1' := E1
    rw [e1, hβ] at E1'
    have key : (y / x) ^ α = 1 := by
      rw [div_zpow, div_eq_one_iff_eq (zpow_ne_zero α hx0)]
      have h2 : y ^ (m : ℤ) = x ^ α * y ^ ((m : ℤ) - α) := by
        rw [zpow_natCast]
        exact E1'
      have h3 : y ^ (m : ℤ) = y ^ α * y ^ ((m : ℤ) - α) := by
        have e : α + ((m : ℤ) - α) = (m : ℤ) := by ring
        rw [← zpow_add₀ hy0, e]
      have hne : y ^ ((m : ℤ) - α) ≠ 0 := zpow_ne_zero _ hy0
      exact mul_right_cancel₀ hne (h3.symm.trans h2)
    rcases BP.pm_one_of_zpow ρ hα key with h1 | h1
    · have hyx : y = x := by
        rw [div_eq_iff hx0, one_mul] at h1
        exact h1
      refine ⟨?_, ?_⟩
      · linear_combination (1 / 2 : K) * hs - (1 / 2 : K) * hyx
      · linear_combination (1 / 2 : K) * hs + (1 / 2 : K) * hyx
    · exfalso
      have hyx : y = -x := by
        rw [div_eq_iff hx0, neg_one_mul] at h1
        exact h1
      have h3 : (0 : K) = 1 := by linear_combination hs - hyx
      exact zero_ne_one h3
  exact finrank_le_four23' hm aq bq dq Bq Cq rq haq hbq hdq ha0 hb0 hd0 ca cb cd hM hpole hgen
    hx1 hy1 E1 E2 hDK hl1 hl hsum hdual hΔ hhalf hcxK hcyK gX gX1 gY gY1

end ThmPart

end NahmDR.R2b
