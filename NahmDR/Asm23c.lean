import NahmDR.Asm23a
import NahmDR.B0Loc

/-!
# Section 23.9: the count for `b ≡ 0`

"A complete classification of modular Nahm sums of rank two" (arXiv:2611.12868), Lemma 23.9 and
Theorem 23.1 for the residue rows with `b ≡ 0`:

> When `b = 0` in the residue field and `h` is a unit, `Y = -d` on `D = 0` … giving length two.
> The other chart is symmetric. At a rank-zero point `b = h = d + Y = 0` … the length is at most
> four. There is at most one rank-zero point, `(-a, -d)`. … When `b̄ = 0`, the `h`-unit chart
> forces `V̄ = 0` and `h̄ = Ū²/(2r₀)`; the transposed chart forces `Ū = 0`. Primitivity prevents
> both orientations. Thus there is at most one fold in all cases.

A place with a small determinant has `h̄ j̄ = 0` (`h = a + X`, `j = d + Y`). A fold has `h` or `j`
a unit (`bz_fold_a`, `bz_fold_b`; at most two places by `B0Loc.fold_count`); a rank-zero place has
`h̄ = j̄ = 0` (at most four places by `B0Loc.rank_zero_count`). The fold pair shares a coordinate
with the rank-zero pair `(-a, -d)`, so the two are never opposite cyclotomic pairs.
-/

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option synthInstance.maxHeartbeats 200000

open NahmDR.Strassmann NahmDR.Branch7 NahmDR.Res22 NahmDR.R2

namespace NahmDR.Asm23

/-! ## Finite facts -/

theorem bz_two_nz : ∀ n : Fin 7, n.val ≠ 0 → ((n.val : ZMod 7) + (n.val : ZMod 7)) ≠ 0 := by
  native_decide

theorem bz_opp_same : ∀ p : ZMod 7, p + p = 6 → (p = 2 ∨ p = 4) → False := by
  native_decide

/-! ## Norms -/

theorem bz_hess_swap (a b d X Y : C7) : hessDet d b a Y X = hessDet a b d X Y := by
  unfold hessDet
  ring

theorem bz_unit_of_small {a X : C7} (uX : ‖X‖ = 1) (h : ‖a + X‖ < 1) : ‖a‖ = 1 := by
  have hlt : ‖a + X‖ < ‖-X‖ := by rw [norm_neg, uX]; exact h
  have h' := norm_add_dom hlt
  rw [norm_neg, uX, show -X + (a + X) = a by ring] at h'
  exact h'

theorem bz_lin_small {a X : C7} {n m : ℕ} {α : ℤ} (hm : Nat.Coprime 7 m) (ha : a * m = α)
    (h1 : ‖a + X‖ < 1) (h2 : ‖X - (n : C7)‖ < 1) : ‖(α : C7) + m * (n : C7)‖ < 1 := by
  have e : (α : C7) + m * (n : C7) = (m : C7) * ((a + X) - (X - n)) := by
    rw [← ha]
    ring
  rw [e, norm_mul, C7.norm_natCast_eq_one hm, one_mul]
  exact Ndc23.nlt_sub h1 h2

theorem bz_lin_unit {a X : C7} {n m : ℕ} {α : ℤ} (hm : Nat.Coprime 7 m) (ha : a * m = α)
    (h1 : ‖a + X‖ = 1) (h2 : ‖X - (n : C7)‖ < 1) : ‖(α : C7) + m * (n : C7)‖ = 1 := by
  have e : (α : C7) + m * (n : C7) = (m : C7) * ((a + X) + -(X - n)) := by
    rw [← ha]
    ring
  have hlt : ‖-(X - (n : C7))‖ < ‖a + X‖ := by rw [norm_neg, h1]; exact h2
  rw [e, norm_mul, C7.norm_natCast_eq_one hm, one_mul, norm_add_dom hlt, h1]

/-- With `b` small, `d` and `d - 1` units and `h` a unit, `q_A(h)` is a unit. -/
theorem bz_qcub_unit {a b d h : C7} (ia : ‖a‖ ≤ 1) (sb : ‖b‖ < 1) (ud : ‖d‖ = 1)
    (ud1 : ‖d - 1‖ = 1) (uh : ‖h‖ = 1) : ‖Cubic22.qcub a b d h‖ = 1 := by
  have ib : ‖b‖ ≤ 1 := sb.le
  have id : ‖d‖ ≤ 1 := le_of_eq ud
  have ih : ‖h‖ ≤ 1 := le_of_eq uh
  have i2 : ‖(2 : C7)‖ ≤ 1 := le_of_eq norm_two_C7
  have i1 : ‖(1 : C7)‖ ≤ 1 := le_of_eq norm_one
  obtain ⟨W, hW⟩ : ∃ W : C7, W = -(b * (b + 2 * d - 1) * h ^ 2) + b ^ 2 * (2 * a - 1 + b) * h -
      b ^ 2 * (a * (a - 1)) := ⟨_, rfl⟩
  have e : Cubic22.qcub a b d h = d * (d - 1) * h ^ 3 + b * W := by
    rw [hW]
    unfold Cubic22.qcub
    ring
  have iw : ‖W‖ ≤ 1 := by
    rw [hW]
    apply Cubic22.i_sub
    · apply Cubic22.i_add
      · exact Cubic22.i_neg (Cubic22.i_mul (Cubic22.i_mul ib
          (Cubic22.i_sub (Cubic22.i_add ib (Cubic22.i_mul i2 id)) i1)) (Cubic22.i_pow ih 2))
      · exact Cubic22.i_mul (Cubic22.i_mul (Cubic22.i_pow ib 2)
          (Cubic22.i_add (Cubic22.i_sub (Cubic22.i_mul i2 ia) i1) ib)) ih
    · exact Cubic22.i_mul (Cubic22.i_pow ib 2) (Cubic22.i_mul ia (Cubic22.i_sub ia i1))
  have hs : ‖b * W‖ < 1 := by
    rw [norm_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_right (norm_nonneg _) iw) sb
  have hu : ‖d * (d - 1) * h ^ 3‖ = 1 := by
    simp only [norm_mul, norm_pow, ud, ud1, uh, one_pow, one_mul]
  have hlt : ‖b * W‖ < ‖d * (d - 1) * h ^ 3‖ := by rw [hu]; exact hs
  rw [e, norm_add_dom hlt, hu]

/-! ## The folds -/

/-- **The fold with `h` a unit** (`b ≡ 0`): `j` is small, `q_A(h)` is a unit, `θB` is a unit and
`θC` is small; with `θ' = B⁻¹`, `2h · r/B² ≡ 1`. -/
theorem bz_fold_a {a b d B C X Y θ r : C7} {βr : ℝ} (ia : ‖a‖ ≤ 1) (sb : ‖b‖ < 1)
    (id : ‖d‖ ≤ 1) (uX : ‖X‖ = 1) (uY : ‖Y‖ = 1) (uY1 : ‖1 + Y‖ = 1)
    (hD0 : hessDet a b d X Y ≠ 0) (sD : ‖hessDet a b d X Y‖ < 1) (uh : ‖a + X‖ = 1)
    (hβ1 : 1 < βr) (hθ : ‖θ‖ * βr = 1) (iu : ‖θ * B‖ ≤ 1)
    (hprim : ‖θ * B‖ = 1 ∨ ‖θ * C‖ = 1) (h1 : lam a b d B C X Y 1 = r)
    (h2 : lam a b d B C X Y 2 = 0) (h3 : lam a b d B C X Y 3 = 0) :
    ‖d + Y‖ < 1 ∧ ‖Cubic22.qcub a b d (a + X)‖ = 1 ∧ ‖θ * B‖ = 1 ∧ ‖θ * C‖ < 1 ∧
      ‖B‖ = βr ∧ ‖B⁻¹ ^ 2 * r‖ = 1 ∧ ‖2 * ((a + X) * (B⁻¹ ^ 2 * r)) - 1‖ < 1 := by
  have ib : ‖b‖ ≤ 1 := sb.le
  have iX : ‖X‖ ≤ 1 := le_of_eq uX
  have iY : ‖Y‖ ≤ 1 := le_of_eq uY
  have hβ0 : (0 : ℝ) < βr := lt_trans zero_lt_one hβ1
  -- `j = d + Y` is small
  have sj : ‖d + Y‖ < 1 := by
    have e : (a + X) * (d + Y) = hessDet a b d X Y + b ^ 2 := by
      unfold hessDet
      ring
    have hb2 : ‖b ^ 2‖ < 1 := by
      rw [norm_pow, sq]
      exact lt_of_le_of_lt (mul_le_of_le_one_right (norm_nonneg _) ib) sb
    have hp : ‖(a + X) * (d + Y)‖ < 1 := by
      rw [e]
      exact nlt_add2 sD hb2
    rwa [norm_mul, uh, one_mul] at hp
  -- `d` and `d - 1` are units
  have ud : ‖d‖ = 1 := by
    have hlt : ‖d + Y‖ < ‖-Y‖ := by rw [norm_neg, uY]; exact sj
    have h := norm_add_dom hlt
    rw [norm_neg, uY, show -Y + (d + Y) = d by ring] at h
    exact h
  have ud1 : ‖d - 1‖ = 1 := by
    have hlt : ‖d + Y‖ < ‖-(1 + Y)‖ := by rw [norm_neg, uY1]; exact sj
    have h := norm_add_dom hlt
    rw [norm_neg, uY1, show -(1 + Y) + (d + Y) = d - 1 by ring] at h
    exact h
  have uq : ‖Cubic22.qcub a b d (a + X)‖ = 1 := bz_qcub_unit ia sb ud ud1 uh
  obtain ⟨f1, -, f3, -, -⟩ := Con23.fold_point ib uh iX iY uq hD0 sD hβ1 hθ iu hprim h1 h2 h3
  -- `θC` is small
  have sv : ‖θ * C‖ < 1 := by
    have e : (a + X) * (θ * C) = b * (θ * B) - (b * (θ * B) - (a + X) * (θ * C)) := by ring
    have hbu : ‖b * (θ * B)‖ < 1 := by
      rw [norm_mul]
      exact lt_of_le_of_lt (mul_le_of_le_one_right (norm_nonneg _) iu) sb
    have hp : ‖(a + X) * (θ * C)‖ < 1 := by
      rw [e]
      exact Ndc23.nlt_sub hbu (lt_of_le_of_lt f1 sD)
    rwa [norm_mul, uh, one_mul] at hp
  -- `‖B‖ = βr`
  have hθ0 : 0 < ‖θ‖ := by
    rcases (norm_nonneg θ).lt_or_eq with h | h
    · exact h
    · rw [← h, zero_mul] at hθ
      exact absurd hθ zero_ne_one
  have nB : ‖B‖ = βr := by
    have h := f3
    rw [norm_mul] at h
    exact mul_left_cancel₀ hθ0.ne' (h.trans hθ.symm)
  have hB0 : B ≠ 0 := by
    intro h0
    rw [h0, norm_zero] at nB
    linarith
  have hBB : B⁻¹ * B = 1 := inv_mul_cancel₀ hB0
  have nBi : ‖B⁻¹‖ * βr = 1 := by rw [norm_inv, nB, inv_mul_cancel₀ hβ0.ne']
  have iu' : ‖B⁻¹ * B‖ ≤ 1 := by rw [hBB, norm_one]
  have hp' : ‖B⁻¹ * B‖ = 1 ∨ ‖B⁻¹ * C‖ = 1 := Or.inl (by rw [hBB, norm_one])
  obtain ⟨-, -, -, g4, g5⟩ := Con23.fold_point ib uh iX iY uq hD0 sD hβ1 nBi iu' hp' h1 h2 h3
  refine ⟨sj, uq, f3, sv, nB, g5, ?_⟩
  rw [hBB] at g4
  have e : 2 * ((a + X) * (B⁻¹ ^ 2 * r)) - 1 =
      2 * ((a + X) * (B⁻¹ ^ 2 * r) - 1 ^ 2 / 2) := by ring
  rw [e, norm_mul, norm_two_C7, one_mul]
  exact g4

/-- **The fold with `j` a unit** (`b ≡ 0`), the transpose of `bz_fold_a`. -/
theorem bz_fold_b {a b d B C X Y θ r : C7} {βr : ℝ} (ia : ‖a‖ ≤ 1) (sb : ‖b‖ < 1)
    (id : ‖d‖ ≤ 1) (uX : ‖X‖ = 1) (uX1 : ‖1 + X‖ = 1) (uY : ‖Y‖ = 1)
    (hD0 : hessDet a b d X Y ≠ 0) (sD : ‖hessDet a b d X Y‖ < 1) (uj : ‖d + Y‖ = 1)
    (hβ1 : 1 < βr) (hθ : ‖θ‖ * βr = 1) (iv : ‖θ * C‖ ≤ 1)
    (hprim : ‖θ * B‖ = 1 ∨ ‖θ * C‖ = 1) (h1 : lam a b d B C X Y 1 = r)
    (h2 : lam a b d B C X Y 2 = 0) (h3 : lam a b d B C X Y 3 = 0) :
    ‖a + X‖ < 1 ∧ ‖Cubic22.qcub d b a (d + Y)‖ = 1 ∧ ‖θ * C‖ = 1 ∧ ‖θ * B‖ < 1 ∧
      ‖C‖ = βr ∧ ‖C⁻¹ ^ 2 * r‖ = 1 ∧ ‖2 * ((d + Y) * (C⁻¹ ^ 2 * r)) - 1‖ < 1 := by
  have hD0' : hessDet d b a Y X ≠ 0 := by rw [bz_hess_swap]; exact hD0
  have sD' : ‖hessDet d b a Y X‖ < 1 := by rw [bz_hess_swap]; exact sD
  have h1' : lam d b a C B Y X 1 = r := by rw [lam_swap]; exact h1
  have h2' : lam d b a C B Y X 2 = 0 := by rw [lam_swap]; exact h2
  have h3' : lam d b a C B Y X 3 = 0 := by rw [lam_swap]; exact h3
  exact bz_fold_a id sb ia uY uX uX1 hD0' sD' uj hβ1 hθ iv hprim.symm h1' h2' h3'

/-! ## Residues -/

/-- `y = c/z` in `k₇` by Fermat. -/
theorem bz_solve_lin {hb y : k7} {z c : ZMod 7} (hz : z ≠ 0) (eh : hb = φ7 z)
    (e : hb * y = φ7 c) : y = φ7 (c * z ^ 5) := by
  have h5 : φ7 z * φ7 (z ^ 5) = 1 := by
    rw [← RingHom.map_mul φ7, mul_comm, Asm22.fermat7 z hz, RingHom.map_one φ7]
  rw [RingHom.map_mul φ7, ← e, eh]
  linear_combination (-y) * h5

/-- A small `a + X` gives `X̄ = -ā`. -/
theorem bz_res_small {aO XO : O7} {a X : C7} {a0 : ℕ} (ea : (aO : C7) = a)
    (eX : (XO : C7) = X) (ra : res aO = φ7 (a0 : ZMod 7)) (h : ‖a + X‖ < 1) :
    res XO = φ7 (-(a0 : ZMod 7)) := by
  subst ea eX
  have e : ((aO + XO : O7) : C7) = (aO : C7) + (XO : C7) := by
    first
      | rfl
      | (push_cast; ring)
  have hz : res (aO + XO) = 0 := res_small (by rw [e]; exact h)
  rw [RingHom.map_add res, ra] at hz
  rw [RingHom.map_neg φ7]
  linear_combination hz

/-- The fold residue: `2hR ≡ 1` with `R ≡ ρ` gives `h̄ = (2ρ)⁻¹`. -/
theorem bz_res_fold {aO XO RO : O7} {a X R : C7} {a0 rho : ℕ} (ea : (aO : C7) = a)
    (eX : (XO : C7) = X) (eR : (RO : C7) = R) (ra : res aO = φ7 (a0 : ZMod 7))
    (rR : res RO = φ7 (rho : ZMod 7)) (hr : (rho : ZMod 7) + rho ≠ 0)
    (h : ‖2 * ((a + X) * R) - 1‖ < 1) :
    res XO = φ7 (((rho : ZMod 7) + rho) ^ 5 - (a0 : ZMod 7)) := by
  subst ea eX eR
  have e : (((aO + XO) * RO + (aO + XO) * RO : O7) : C7) - ((1 : O7) : C7) =
      2 * (((aO : C7) + (XO : C7)) * (RO : C7)) - 1 := by
    first
      | (push_cast; ring)
      | (show ((aO : C7) + XO) * RO + ((aO : C7) + XO) * RO - 1 = _; ring)
  have e1 : res ((aO + XO) * RO + (aO + XO) * RO) = res 1 := by
    apply res_eq.mpr
    rw [e]
    exact h
  rw [RingHom.map_add res, RingHom.map_mul res, RingHom.map_add res, RingHom.map_one res,
    rR] at e1
  have e2 : φ7 ((rho : ZMod 7) + rho) * (res aO + res XO) = φ7 1 := by
    rw [RingHom.map_add φ7, RingHom.map_one φ7]
    linear_combination e1
  have e3 := bz_solve_lin hr rfl e2
  rw [one_mul] at e3
  rw [RingHom.map_sub φ7, ← e3, ra]
  ring

/-! ## Integral base points and the local counts -/

/-- An integral base point over a rational residue `n` with `n, 1 + n` units. -/
theorem bz_base_coord {n : ℕ} (hn : ‖(n : C7)‖ = 1) (hn1 : ‖1 + (n : C7)‖ = 1) :
    ∃ x0 X0 : ℤ_[7], ιC X0 = (n : C7) ∧ X0 * (1 - x0) = x0 ∧ ‖x0‖ = 1 ∧ ‖1 - x0‖ = 1 ∧
      (n : C7) * (1 - ιC x0) = ιC x0 := by
  have h1 : (1 + (n : C7)) ≠ 0 := Ndc23.ne_zero_of_norm_one hn1
  obtain ⟨w, hw⟩ : ∃ w : C7, w = (1 + (n : C7))⁻¹ := ⟨_, rfl⟩
  have hw1 : (1 + (n : C7)) * w = 1 := by rw [hw]; exact mul_inv_cancel₀ h1
  have nw : ‖w‖ = 1 := by rw [hw, norm_inv, hn1, inv_one]
  have qn : Lemma223.IsRat (n : C7) := ⟨n, Rat.cast_natCast n⟩
  have qw : Lemma223.IsRat w := by
    rw [hw]
    exact (Lemma223.isRat_one.add qn).inv
  have nz : ‖(n : C7) * w‖ = 1 := by rw [norm_mul, hn, nw, one_mul]
  obtain ⟨t, ht⟩ := Ndc23.exists_zp (qn.mul qw) (le_of_eq nz)
  have e1 : (1 : C7) - n * w = w := by linear_combination -hw1
  have eX : (n : C7) * (1 - n * w) = n * w := by linear_combination (-(n : C7)) * hw1
  refine ⟨t, (n : ℤ_[7]), map_natCast ιC n, ?_, ?_, ?_, ?_⟩
  · apply Ndc23.ιC_inj
    rw [map_mul, map_sub, map_one, ht, map_natCast]
    exact eX
  · rw [← norm_ιC, ht]
    exact nz
  · rw [← norm_ιC, map_sub, map_one, ht, e1]
    exact nw
  · rw [ht]
    exact eX

/-- **The points of a residue class over an integral base point.** -/
theorem bz_disc_base {ι : Type*} [Fintype ι] [DecidableEq ι] {m : ℕ} {α β δ : ℤ}
    (xc yc Xc Yc : ι → C7) (hsol : ∀ i, Ndc23.Sol m α β δ (xc i) (yc i) (Xc i) (Yc i))
    (hinj : ∀ i j, xc i = xc j → yc i = yc j → i = j) (S : Finset ι) (j : ι) (hj : j ∈ S)
    {n1 n2 : ℕ} (hS : ∀ i ∈ S, ‖Xc i - (n1 : C7)‖ < 1 ∧ ‖Yc i - (n2 : C7)‖ < 1) :
    ∃ (x0 y0 X0 Y0 : ℤ_[7]) (T : Finset (C7 × C7)), T.card = S.card ∧
      ιC X0 = (n1 : C7) ∧ ιC Y0 = (n2 : C7) ∧ ‖x0‖ = 1 ∧ ‖y0‖ = 1 ∧
      ‖1 - x0‖ = 1 ∧ ‖1 - y0‖ = 1 ∧ X0 * (1 - x0) = x0 ∧ Y0 * (1 - y0) = y0 ∧
      ∀ p ∈ T, (1 - p.1) ^ m = p.1 ^ α * p.2 ^ β ∧
        (1 - p.2) ^ m = p.1 ^ β * p.2 ^ δ ∧ ‖p.1 - ιC x0‖ < 1 ∧ ‖p.2 - ιC y0‖ < 1 := by
  classical
  obtain ⟨cXj, cYj⟩ := hS j hj
  have cX' : ‖(n1 : C7) - Xc j‖ < 1 := by rw [norm_sub_rev]; exact cXj
  have cY' : ‖(n2 : C7) - Yc j‖ < 1 := by rw [norm_sub_rev]; exact cYj
  have u1 : ‖(n1 : C7)‖ = 1 := B0Loc.norm_of_close (hsol j).uX cX'
  have u2 : ‖(n2 : C7)‖ = 1 := B0Loc.norm_of_close (hsol j).uY cY'
  have cX1 : ‖(1 + (n1 : C7)) - (1 + Xc j)‖ < 1 := by
    rw [show (1 + (n1 : C7)) - (1 + Xc j) = (n1 : C7) - Xc j by ring]
    exact cX'
  have cY1 : ‖(1 + (n2 : C7)) - (1 + Yc j)‖ < 1 := by
    rw [show (1 + (n2 : C7)) - (1 + Yc j) = (n2 : C7) - Yc j by ring]
    exact cY'
  have u11 : ‖1 + (n1 : C7)‖ = 1 := B0Loc.norm_of_close (hsol j).uX1 cX1
  have u21 : ‖1 + (n2 : C7)‖ = 1 := B0Loc.norm_of_close (hsol j).uY1 cY1
  obtain ⟨x0, X0, eX0, hX0, nx0, n1x0, hX0C⟩ := bz_base_coord u1 u11
  obtain ⟨y0, Y0, eY0, hY0, ny0, n1y0, hY0C⟩ := bz_base_coord u2 u21
  refine ⟨x0, y0, X0, Y0, S.image fun i => (xc i, yc i), ?_, eX0, eY0, nx0, ny0, n1x0, n1y0,
    hX0, hY0, ?_⟩
  · exact Finset.card_image_of_injOn fun i _ i' _ e =>
      hinj i i' (congrArg Prod.fst e) (congrArg Prod.snd e)
  · intro p hp
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hp
    obtain ⟨cX, cY⟩ := hS i hi
    exact ⟨(hsol i).E1, (hsol i).E2, Asm22.x_cong (hsol i).hXx hX0C (hsol i).uX1 u11 cX,
      Asm22.x_cong (hsol i).hYy hY0C (hsol i).uY1 u21 cY⟩

theorem bz_normZ_int (k : ℤ) : ‖(k : ℤ_[7])‖ = ‖(k : C7)‖ := by
  rw [← norm_ιC, map_intCast]

theorem bz_normZ_lin (k : ℤ) (m : ℕ) (X0 : ℤ_[7]) {n : ℕ} (hX : ιC X0 = (n : C7)) :
    ‖(k : ℤ_[7]) + m * X0‖ = ‖(k : C7) + m * (n : C7)‖ := by
  rw [← norm_ιC, map_add, map_mul, map_intCast, map_natCast, hX]

/-- **A fold class has at most two places** (`B0Loc.fold_count`). -/
theorem bz_count_fold {ι : Type*} [Fintype ι] [DecidableEq ι] {m : ℕ} {α β δ : ℤ}
    (xc yc Xc Yc : ι → C7) (hsol : ∀ i, Ndc23.Sol m α β δ (xc i) (yc i) (Xc i) (Yc i))
    (hinj : ∀ i j, xc i = xc j → yc i = yc j → i = j) (S : Finset ι) (j : ι) (hj : j ∈ S)
    {n1 n2 : ℕ} (hS : ∀ i ∈ S, ‖Xc i - (n1 : C7)‖ < 1 ∧ ‖Yc i - (n2 : C7)‖ < 1)
    (hβ : ‖(β : C7)‖ < 1) (hδ : ‖(δ : C7)‖ = 1) (hh : ‖(α : C7) + m * (n1 : C7)‖ = 1)
    (hjj : ‖(δ : C7) + m * (n2 : C7)‖ < 1) : S.card ≤ 2 := by
  obtain ⟨x0, y0, X0, Y0, T, cardT, eX0, eY0, nx0, ny0, n1x0, n1y0, hX0, hY0, hT⟩ :=
    bz_disc_base xc yc Xc Yc hsol hinj S j hj hS
  have hβZ : ‖(β : ℤ_[7])‖ < 1 := by rw [bz_normZ_int]; exact hβ
  have hδZ : ‖(δ : ℤ_[7])‖ = 1 := by rw [bz_normZ_int]; exact hδ
  have hhZ : ‖(α : ℤ_[7]) + m * X0‖ = 1 := by rw [bz_normZ_lin α m X0 eX0]; exact hh
  have hjZ : ‖(δ : ℤ_[7]) + m * Y0‖ < 1 := by rw [bz_normZ_lin δ m Y0 eY0]; exact hjj
  rw [← cardT]
  exact B0Loc.fold_count hβZ hδZ nx0 ny0 n1x0 n1y0 hX0 hY0 hhZ hjZ T hT

/-- **The rank-zero class has at most four places** (`B0Loc.rank_zero_count`). -/
theorem bz_count_rz {ι : Type*} [Fintype ι] [DecidableEq ι] {m : ℕ} {α β δ : ℤ}
    (xc yc Xc Yc : ι → C7) (hsol : ∀ i, Ndc23.Sol m α β δ (xc i) (yc i) (Xc i) (Yc i))
    (hinj : ∀ i j, xc i = xc j → yc i = yc j → i = j) (S : Finset ι) (j : ι) (hj : j ∈ S)
    {n1 n2 : ℕ} (hS : ∀ i ∈ S, ‖Xc i - (n1 : C7)‖ < 1 ∧ ‖Yc i - (n2 : C7)‖ < 1)
    (hβ : ‖(β : C7)‖ < 1) (hα : ‖(α : C7)‖ = 1) (hδ : ‖(δ : C7)‖ = 1)
    (hh : ‖(α : C7) + m * (n1 : C7)‖ < 1) (hjj : ‖(δ : C7) + m * (n2 : C7)‖ < 1) :
    S.card ≤ 4 := by
  obtain ⟨x0, y0, X0, Y0, T, cardT, eX0, eY0, nx0, ny0, n1x0, n1y0, hX0, hY0, hT⟩ :=
    bz_disc_base xc yc Xc Yc hsol hinj S j hj hS
  have hβZ : ‖(β : ℤ_[7])‖ < 1 := by rw [bz_normZ_int]; exact hβ
  have hαZ : ‖(α : ℤ_[7])‖ = 1 := by rw [bz_normZ_int]; exact hα
  have hδZ : ‖(δ : ℤ_[7])‖ = 1 := by rw [bz_normZ_int]; exact hδ
  have hhZ : ‖(α : ℤ_[7]) + m * X0‖ < 1 := by rw [bz_normZ_lin α m X0 eX0]; exact hh
  have hjZ : ‖(δ : ℤ_[7]) + m * Y0‖ < 1 := by rw [bz_normZ_lin δ m Y0 eY0]; exact hjj
  rw [← cardT]
  exact B0Loc.rank_zero_count hβZ hαZ hδZ nx0 ny0 n1x0 n1y0 hX0 hY0 hhZ hjZ T hT

/-! ## The count -/

set_option maxHeartbeats 8000000 in
/-- **Lemma 23.9 for `b ≡ 0`.** -/
theorem core_bzero {ι : Type*} [Fintype ι] [DecidableEq ι] {m : ℕ} {α β δ : ℤ}
    (hm : Nat.Coprime 7 m) {a b d B C r θ : C7} {βr : ℝ}
    (qB : Lemma223.IsRat B) (qC : Lemma223.IsRat C) (qr : Lemma223.IsRat r)
    (qa : Lemma223.IsRat a) (qb : Lemma223.IsRat b) (qd : Lemma223.IsRat d)
    (ha : a * m = α) (hb : b * m = β) (hd : d * m = δ)
    {a0 b0 d0 u0 v0 : ℕ} (ha0 : a0 < 7) (hb0 : b0 < 7) (hd0 : d0 < 7)
    (ca : ‖a - (a0 : C7)‖ < 1) (cb : ‖b - (b0 : C7)‖ < 1) (cd : ‖d - (d0 : C7)‖ < 1)
    (cu : ‖θ * B - (u0 : C7)‖ < 1) (cv : ‖θ * C - (v0 : C7)‖ < 1)
    (hM : Cen23.inM a0 b0 d0 = true) (hbz : b0 = 0) (hβ : 7 ≤ βr) (hθ : ‖θ‖ * βr = 1)
    (hB : ‖B‖ ≤ βr) (hC : ‖C‖ ≤ βr) (hprim : ‖θ * B‖ = 1 ∨ ‖θ * C‖ = 1)
    (xc yc Xc Yc : ι → C7)
    (hpt : ∀ i, Asm22.PtFacts a b d B C r m α β δ (xc i) (yc i) (Xc i) (Yc i))
    (hinj : ∀ i j, xc i = xc j → yc i = yc j → i = j)
    (hunit : ∀ i j, ‖hessDet a b d (Xc i) (Yc i)‖ = 1 → ‖hessDet a b d (Xc j) (Yc j)‖ = 1 →
      i = j)
    (nX : ∏ i, Xc i = 1 ∨ ∏ i, Xc i = -1)
    (nX1 : ∏ i, (1 + Xc i) = 1 ∨ ∏ i, (1 + Xc i) = -1)
    (nY : ∏ i, Yc i = 1 ∨ ∏ i, Yc i = -1)
    (nY1 : ∏ i, (1 + Yc i) = 1 ∨ ∏ i, (1 + Yc i) = -1)
    (hcx : ∀ i, xc i ^ 2 - xc i + 1 ≠ 0) (hcy : ∀ i, yc i ^ 2 - yc i + 1 ≠ 0) :
    Fintype.card ι ≤ 4 := by
  classical
  subst hbz
  have ia : ‖a‖ ≤ 1 := Cen22.int_of_cong ca
  have id : ‖d‖ ≤ 1 := Cen22.int_of_cong cd
  have iu : ‖θ * B‖ ≤ 1 := Cen22.int_of_cong cu
  have iv : ‖θ * C‖ ≤ 1 := Cen22.int_of_cong cv
  have sb : ‖b‖ < 1 := by
    have h := cb
    rwa [Nat.cast_zero, sub_zero] at h
  have ib : ‖b‖ ≤ 1 := sb.le
  have hβ1' : (1 : ℝ) < βr := by linarith
  have hβs : ‖(β : C7)‖ < 1 := by
    rw [← hb, norm_mul, C7.norm_natCast_eq_one hm, mul_one]
    exact sb
  -- the elements of the unit disc
  obtain ⟨aO, eaO⟩ : ∃ aO : O7, (aO : C7) = a := ⟨oc a ia, rfl⟩
  obtain ⟨dO, edO⟩ : ∃ dO : O7, (dO : C7) = d := ⟨oc d id, rfl⟩
  obtain ⟨XO, eXO⟩ : ∃ XO : ι → O7, ∀ i, (XO i : C7) = Xc i :=
    ⟨fun i => oc (Xc i) (le_of_eq (hpt i).uX), fun i => rfl⟩
  obtain ⟨YO, eYO⟩ : ∃ YO : ι → O7, ∀ i, (YO i : C7) = Yc i :=
    ⟨fun i => oc (Yc i) (le_of_eq (hpt i).uY), fun i => rfl⟩
  have ra : res aO = φ7 (a0 : ZMod 7) := res_of_cong (by rw [eaO]; exact ca)
  have rd : res dO = φ7 (d0 : ZMod 7) := res_of_cong (by rw [edO]; exact cd)
  have iD : ∀ i, ‖hessDet a b d (Xc i) (Yc i)‖ ≤ 1 := by
    intro i
    unfold hessDet
    exact Cubic22.i_sub (Cubic22.i_mul (Cubic22.i_add ia (le_of_eq (hpt i).uX))
      (Cubic22.i_add id (le_of_eq (hpt i).uY))) (Cubic22.i_pow ib 2)
  have hsD : ∀ i, ‖hessDet a b d (Xc i) (Yc i)‖ ≠ 1 → ‖hessDet a b d (Xc i) (Yc i)‖ < 1 :=
    fun i hi => lt_of_le_of_ne (iD i) hi
  have ih : ∀ i, ‖a + Xc i‖ ≤ 1 := fun i => Cubic22.i_add ia (le_of_eq (hpt i).uX)
  have ij : ∀ i, ‖d + Yc i‖ ≤ 1 := fun i => Cubic22.i_add id (le_of_eq (hpt i).uY)
  -- the two fold orientations
  have tA : ∀ i, ‖hessDet a b d (Xc i) (Yc i)‖ ≠ 1 → ‖a + Xc i‖ = 1 →
      ‖d + Yc i‖ < 1 ∧ ‖Cubic22.qcub a b d (a + Xc i)‖ = 1 ∧ ‖θ * B‖ = 1 ∧ ‖θ * C‖ < 1 ∧
        ‖B‖ = βr ∧ ‖B⁻¹ ^ 2 * r‖ = 1 ∧ ‖2 * ((a + Xc i) * (B⁻¹ ^ 2 * r)) - 1‖ < 1 :=
    fun i hi hh => bz_fold_a ia sb id (hpt i).uX (hpt i).uY (hpt i).uY1 (hpt i).hD0 (hsD i hi)
      hh hβ1' hθ iu hprim (hpt i).h1 ((hpt i).hl 2 (by simp)) ((hpt i).hl 3 (by simp))
  have tB : ∀ i, ‖hessDet a b d (Xc i) (Yc i)‖ ≠ 1 → ‖d + Yc i‖ = 1 →
      ‖a + Xc i‖ < 1 ∧ ‖Cubic22.qcub d b a (d + Yc i)‖ = 1 ∧ ‖θ * C‖ = 1 ∧ ‖θ * B‖ < 1 ∧
        ‖C‖ = βr ∧ ‖C⁻¹ ^ 2 * r‖ = 1 ∧ ‖2 * ((d + Yc i) * (C⁻¹ ^ 2 * r)) - 1‖ < 1 :=
    fun i hi hj => bz_fold_b ia sb id (hpt i).uX (hpt i).uX1 (hpt i).uY (hpt i).hD0 (hsD i hi)
      hj hβ1' hθ iv hprim (hpt i).h1 ((hpt i).hl 2 (by simp)) ((hpt i).hl 3 (by simp))
  -- the classes
  let F : Finset ι := Finset.univ.filter fun i =>
    ‖hessDet a b d (Xc i) (Yc i)‖ ≠ 1 ∧ (‖a + Xc i‖ = 1 ∨ ‖d + Yc i‖ = 1)
  let Cs : Finset ι := Finset.univ.filter fun i =>
    ‖hessDet a b d (Xc i) (Yc i)‖ ≠ 1 ∧ ‖a + Xc i‖ ≠ 1 ∧ ‖d + Yc i‖ ≠ 1
  have hF : ∀ i, i ∈ F ↔
      ‖hessDet a b d (Xc i) (Yc i)‖ ≠ 1 ∧ (‖a + Xc i‖ = 1 ∨ ‖d + Yc i‖ = 1) := fun i => by
    simp only [F, Finset.mem_filter, Finset.mem_univ, true_and]
  have hCs : ∀ i, i ∈ Cs ↔
      ‖hessDet a b d (Xc i) (Yc i)‖ ≠ 1 ∧ ‖a + Xc i‖ ≠ 1 ∧ ‖d + Yc i‖ ≠ 1 := fun i => by
    simp only [Cs, Finset.mem_filter, Finset.mem_univ, true_and]
  have hsmall : ∀ i, ‖hessDet a b d (Xc i) (Yc i)‖ ≠ 1 → i ∈ F ∨ i ∈ Cs := by
    intro i hi
    by_cases h1 : ‖a + Xc i‖ = 1
    · exact Or.inl ((hF i).mpr ⟨hi, Or.inl h1⟩)
    · by_cases h2 : ‖d + Yc i‖ = 1
      · exact Or.inl ((hF i).mpr ⟨hi, Or.inr h2⟩)
      · exact Or.inr ((hCs i).mpr ⟨hi, h1, h2⟩)
  have hCD : ∀ i ∈ Cs, ‖hessDet a b d (Xc i) (Yc i)‖ < 1 := fun i hi =>
    hsD i ((hCs i).mp hi).1
  -- the rank-zero pair
  obtain ⟨PC, hPC1, hPC2⟩ : ∃ P : ZMod 7 × ZMod 7,
      P.1 = -(a0 : ZMod 7) ∧ P.2 = -(d0 : ZMod 7) := ⟨(-(a0 : ZMod 7), -(d0 : ZMod 7)), rfl, rfl⟩
  have resC : ∀ i ∈ Cs, res (XO i) = φ7 PC.1 ∧ res (YO i) = φ7 PC.2 := by
    intro i hi
    obtain ⟨-, hi2, hi3⟩ := (hCs i).mp hi
    rw [hPC1, hPC2]
    exact ⟨bz_res_small eaO (eXO i) ra (lt_of_le_of_ne (ih i) hi2),
      bz_res_small edO (eYO i) rd (lt_of_le_of_ne (ij i) hi3)⟩
  -- the fold pair
  obtain ⟨PF, resF, hshare⟩ : ∃ PF : ZMod 7 × ZMod 7,
      (∀ i ∈ F, res (XO i) = φ7 PF.1 ∧ res (YO i) = φ7 PF.2) ∧ (PF.1 = PC.1 ∨ PF.2 = PC.2) := by
    by_cases hA : ∃ j ∈ F, ‖a + Xc j‖ = 1
    · obtain ⟨j, hjF, hja⟩ := hA
      obtain ⟨-, -, uB, -, -, nR, -⟩ := tA j ((hF j).mp hjF).1 hja
      have qR : Lemma223.IsRat (B⁻¹ ^ 2 * r) := (qB.inv.pow 2).mul qr
      obtain ⟨rho, hr7, hρ⟩ := Lemma223.res_rat qR (le_of_eq nR)
      have hne : rho ≠ 0 := by
        intro h0
        rw [h0, Nat.cast_zero, sub_zero, nR] at hρ
        exact lt_irrefl _ hρ
      have hr0 : (rho : ZMod 7) + rho ≠ 0 := bz_two_nz ⟨rho, hr7⟩ hne
      obtain ⟨RO, eRO⟩ : ∃ RO : O7, (RO : C7) = B⁻¹ ^ 2 * r := ⟨oc _ (le_of_eq nR), rfl⟩
      have rR : res RO = φ7 (rho : ZMod 7) := res_of_cong (by rw [eRO]; exact hρ)
      refine ⟨(((rho : ZMod 7) + rho) ^ 5 - a0, -(d0 : ZMod 7)), fun i hi => ?_,
        Or.inr hPC2.symm⟩
      obtain ⟨hi1, hi2⟩ := (hF i).mp hi
      have hia : ‖a + Xc i‖ = 1 := by
        rcases hi2 with h | h
        · exact h
        · obtain ⟨-, -, -, sB, -, -, -⟩ := tB i hi1 h
          rw [uB] at sB
          exact absurd sB (lt_irrefl 1)
      obtain ⟨sj, -, -, -, -, -, h2r⟩ := tA i hi1 hia
      exact ⟨bz_res_fold eaO (eXO i) eRO ra rR hr0 h2r, bz_res_small edO (eYO i) rd sj⟩
    · by_cases hB' : ∃ j ∈ F, ‖d + Yc j‖ = 1
      · obtain ⟨j, hjF, hjd⟩ := hB'
        obtain ⟨-, -, uC, -, -, nR, -⟩ := tB j ((hF j).mp hjF).1 hjd
        have qR : Lemma223.IsRat (C⁻¹ ^ 2 * r) := (qC.inv.pow 2).mul qr
        obtain ⟨rho, hr7, hρ⟩ := Lemma223.res_rat qR (le_of_eq nR)
        have hne : rho ≠ 0 := by
          intro h0
          rw [h0, Nat.cast_zero, sub_zero, nR] at hρ
          exact lt_irrefl _ hρ
        have hr0 : (rho : ZMod 7) + rho ≠ 0 := bz_two_nz ⟨rho, hr7⟩ hne
        obtain ⟨RO, eRO⟩ : ∃ RO : O7, (RO : C7) = C⁻¹ ^ 2 * r := ⟨oc _ (le_of_eq nR), rfl⟩
        have rR : res RO = φ7 (rho : ZMod 7) := res_of_cong (by rw [eRO]; exact hρ)
        refine ⟨(-(a0 : ZMod 7), ((rho : ZMod 7) + rho) ^ 5 - d0), fun i hi => ?_,
          Or.inl hPC1.symm⟩
        obtain ⟨hi1, hi2⟩ := (hF i).mp hi
        have hid : ‖d + Yc i‖ = 1 := by
          rcases hi2 with h | h
          · exact (hA ⟨i, hi, h⟩).elim
          · exact h
        obtain ⟨sh, -, -, -, -, -, h2r⟩ := tB i hi1 hid
        exact ⟨bz_res_small eaO (eXO i) ra sh, bz_res_fold edO (eYO i) eRO rd rR hr0 h2r⟩
      · refine ⟨PC, fun i hi => ?_, Or.inl rfl⟩
        exfalso
        rcases ((hF i).mp hi).2 with h | h
        · exact hA ⟨i, hi, h⟩
        · exact hB' ⟨i, hi, h⟩
  -- the fold class has at most two places
  have hF2 : F.card ≤ 2 := by
    rcases F.eq_empty_or_nonempty with h0 | ⟨j, hj⟩
    · rw [h0]
      simp
    · obtain ⟨hj1, hj2⟩ := (hF j).mp hj
      have hres : ∀ i ∈ F, ‖Xc i - ((PF.1.val : ℕ) : C7)‖ < 1 ∧
          ‖Yc i - ((PF.2.val : ℕ) : C7)‖ < 1 := by
        intro i hi
        constructor
        · have h := near_of_res (resF i hi).1
          rwa [eXO] at h
        · have h := near_of_res (resF i hi).2
          rwa [eYO] at h
      rcases hj2 with hja | hjd
      · obtain ⟨sj, -, -, -, -, -, -⟩ := tA j hj1 hja
        have hδ1 : ‖(δ : C7)‖ = 1 := by
          rw [← hd, norm_mul, bz_unit_of_small (hpt j).uY sj, C7.norm_natCast_eq_one hm,
            one_mul]
        exact bz_count_fold xc yc Xc Yc (fun i => sol_of_pt (hpt i)) hinj F j hj hres hβs hδ1
          (bz_lin_unit hm ha hja (hres j hj).1) (bz_lin_small hm hd sj (hres j hj).2)
      · obtain ⟨sh, -, -, -, -, -, -⟩ := tB j hj1 hjd
        have hα1 : ‖(α : C7)‖ = 1 := by
          rw [← ha, norm_mul, bz_unit_of_small (hpt j).uX sh, C7.norm_natCast_eq_one hm,
            one_mul]
        have hres' : ∀ i ∈ F, ‖Yc i - ((PF.2.val : ℕ) : C7)‖ < 1 ∧
            ‖Xc i - ((PF.1.val : ℕ) : C7)‖ < 1 := fun i hi => ⟨(hres i hi).2, (hres i hi).1⟩
        have hinj' : ∀ i k, yc i = yc k → xc i = xc k → i = k := fun i k h1 h2 =>
          hinj i k h2 h1
        exact bz_count_fold yc xc Yc Xc (fun i => Ndc23.sol_S (sol_of_pt (hpt i))) hinj' F j hj
          hres' hβs hα1 (bz_lin_unit hm hd hjd (hres j hj).2)
          (bz_lin_small hm ha sh (hres j hj).1)
  -- the rank-zero class has at most four places
  have hCcap : Cs.card ≤ 4 := by
    rcases Cs.eq_empty_or_nonempty with h0 | ⟨j, hj⟩
    · rw [h0]
      simp
    · obtain ⟨-, hj2, hj3⟩ := (hCs j).mp hj
      have sh : ‖a + Xc j‖ < 1 := lt_of_le_of_ne (ih j) hj2
      have sj : ‖d + Yc j‖ < 1 := lt_of_le_of_ne (ij j) hj3
      have hres : ∀ i ∈ Cs, ‖Xc i - ((PC.1.val : ℕ) : C7)‖ < 1 ∧
          ‖Yc i - ((PC.2.val : ℕ) : C7)‖ < 1 := by
        intro i hi
        constructor
        · have h := near_of_res (resC i hi).1
          rwa [eXO] at h
        · have h := near_of_res (resC i hi).2
          rwa [eYO] at h
      have hα1 : ‖(α : C7)‖ = 1 := by
        rw [← ha, norm_mul, bz_unit_of_small (hpt j).uX sh, C7.norm_natCast_eq_one hm, one_mul]
      have hδ1 : ‖(δ : C7)‖ = 1 := by
        rw [← hd, norm_mul, bz_unit_of_small (hpt j).uY sj, C7.norm_natCast_eq_one hm, one_mul]
      exact bz_count_rz xc yc Xc Yc (fun i => sol_of_pt (hpt i)) hinj Cs j hj hres hβs hα1 hδ1
        (bz_lin_small hm ha sh (hres j hj).1) (bz_lin_small hm hd sj (hres j hj).2)
  -- the fold and rank-zero pairs differ
  have hPFC : F.Nonempty → Cs.Nonempty → PF ≠ PC := by
    rintro ⟨i, hi⟩ ⟨j, hj⟩ hPF
    obtain ⟨-, hi2⟩ := (hF i).mp hi
    obtain ⟨-, hj2, hj3⟩ := (hCs j).mp hj
    have ex : res (XO i) = res (XO j) := by rw [(resF i hi).1, (resC j hj).1, hPF]
    have ey : res (YO i) = res (YO j) := by rw [(resF i hi).2, (resC j hj).2, hPF]
    have nx : ‖Xc i - Xc j‖ < 1 := by
      have h := res_eq.mp ex
      rwa [eXO, eXO] at h
    have ny : ‖Yc i - Yc j‖ < 1 := by
      have h := res_eq.mp ey
      rwa [eYO, eYO] at h
    have sh : ‖a + Xc j‖ < 1 := lt_of_le_of_ne (ih j) hj2
    have sj : ‖d + Yc j‖ < 1 := lt_of_le_of_ne (ij j) hj3
    rcases hi2 with h | h
    · have e : a + Xc i = (a + Xc j) + (Xc i - Xc j) := by ring
      rw [e] at h
      exact absurd h (ne_of_lt (nlt_add2 sh nx))
    · have e : d + Yc i = (d + Yc j) + (Yc i - Yc j) := by ring
      rw [e] at h
      exact absurd h (ne_of_lt (nlt_add2 sj ny))
  -- the fold excludes a determinant-unit place
  have hUF : ∀ u, ‖hessDet a b d (Xc u) (Yc u)‖ = 1 → F = ∅ := by
    intro u hu
    by_contra hne
    obtain ⟨f, hf⟩ := Finset.nonempty_iff_ne_empty.mpr hne
    obtain ⟨hf1, hf2⟩ := (hF f).mp hf
    have sDf := hsD f hf1
    rcases hf2 with hfa | hfd
    · obtain ⟨-, uqf, -, -, -, -, -⟩ := tA f hf1 hfa
      exact excl_UF qB qC qr ha0 hb0 hd0 hM ca cb cd hβ hθ hB hC hprim (le_of_eq (hpt f).uX)
        (le_of_eq (hpt f).uY) hfa uqf (hpt f).hD0 sDf (hpt f).h1 ((hpt f).hl 2 (by simp))
        ((hpt f).hl 3 (by simp)) (hpt u).uX (hpt u).uX1 (hpt u).uY (hpt u).uY1 hu (hpt u).h1
        ((hpt u).hl 2 (by simp)) ((hpt u).hl 3 (by simp))
    · obtain ⟨-, uqf, -, -, -, -, -⟩ := tB f hf1 hfd
      have hM' : Cen23.inM d0 0 a0 = true := inM_b0 ⟨d0, hd0⟩ ⟨a0, ha0⟩
      have hD0f : hessDet d b a (Yc f) (Xc f) ≠ 0 := by
        rw [bz_hess_swap]
        exact (hpt f).hD0
      have sDf' : ‖hessDet d b a (Yc f) (Xc f)‖ < 1 := by
        rw [bz_hess_swap]
        exact sDf
      have h1f : lam d b a C B (Yc f) (Xc f) 1 = r := by
        rw [lam_swap]
        exact (hpt f).h1
      have h2f : lam d b a C B (Yc f) (Xc f) 2 = 0 := by
        rw [lam_swap]
        exact (hpt f).hl 2 (by simp)
      have h3f : lam d b a C B (Yc f) (Xc f) 3 = 0 := by
        rw [lam_swap]
        exact (hpt f).hl 3 (by simp)
      have hDu : ‖hessDet d b a (Yc u) (Xc u)‖ = 1 := by
        rw [bz_hess_swap]
        exact hu
      have h1u : lam d b a C B (Yc u) (Xc u) 1 = r := by
        rw [lam_swap]
        exact (hpt u).h1
      have h2u : lam d b a C B (Yc u) (Xc u) 2 = 0 := by
        rw [lam_swap]
        exact (hpt u).hl 2 (by simp)
      have h3u : lam d b a C B (Yc u) (Xc u) 3 = 0 := by
        rw [lam_swap]
        exact (hpt u).hl 3 (by simp)
      exact excl_UF qC qB qr hd0 hb0 ha0 hM' cd cb ca hβ hθ hC hB hprim.symm
        (le_of_eq (hpt f).uY) (le_of_eq (hpt f).uX) hfd uqf hD0f sDf' h1f h2f h3f
        (hpt u).uY (hpt u).uY1 (hpt u).uX (hpt u).uX1 hDu h1u h2u h3u
  -- the pairs are never opposite cyclotomic pairs
  have noOpp : ¬Cyc23.Opp PF PC := by
    rintro ⟨o1, o2, o3, o4⟩
    rcases hshare with h | h
    · rw [h] at o1 o2
      exact bz_opp_same _ o1 o2
    · rw [h] at o3 o4
      exact bz_opp_same _ o3 o4
  have hrem : F.Nonempty → Cs.Nonempty → Cyc23.Opp PF PC → Cs.card + 1 ≤ 4 :=
    fun _ _ h => absurd h noOpp
  have hT : F.card = 1 → Cs.card = 4 → (∀ i, ‖hessDet a b d (Xc i) (Yc i)‖ < 1) →
      Cyc23.Opp PF PC → False := fun _ _ _ h => noOpp h
  exact assemble hm ha hb hd ia ib id xc yc Xc Yc XO YO eXO eYO hpt hunit nX nX1 nY nY1 hcx
    F Cs PF PC hsmall hCD resF resC hF2 hCcap (by norm_num) hPFC hUF hrem hT

end NahmDR.Asm23
