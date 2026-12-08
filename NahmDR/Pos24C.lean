import NahmDR.Flat24G
import NahmDR.UCnt24
import NahmDR.Con24R
import NahmDR.Con24R2
import NahmDR.Asm24

/-!
# Integral shifts with `‖tr‖ ≤ 1`: the local count

"A complete classification of modular Nahm sums of rank two" (arXiv:2611.12868), Section 17. Let
`(x, y)` run over the images in `ℂ₇` of a solution under the embeddings of `K` (`NPt`: units
`x, 1 − x, y, 1 − y`, the Nahm equations, the denominators of valuations, a Frobenius period,
`D ≠ 0`, `‖D‖ ≥ ‖t‖` and `λ₁ = r`, `λ₂ = λ₃ = λ₄ = 0`). Every such point is a
determinant-unit place or a conic place (`classify`: the rows `R2` (`‖t‖ < ‖D‖ < 1`, Proposition
15.5) and `R1` (`‖D‖ = ‖XY − 1‖ = ‖t‖`) are empty). Determinant-unit places force `r` integral, so
`r̄ = 0`, and number at most two (`UC.u_count`); conic places number at most `bnd r̄`
(`g1_count`). Hence at most four points (`pos_card`).
-/

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option synthInstance.maxHeartbeats 200000

open NahmDR.Strassmann NahmDR.Calc NahmDR.QPoly NahmDR.Cusp24 NahmDR.FPoly NahmDR.Res22
  NahmDR.Lemma223

namespace NahmDR.Con24

/-- **The data at one embedding.** -/
structure NPt (m : ℕ) (ea eb ed : ℤ) (t α β γ B C rr : C7) (x y : C7) : Prop where
  hx : ‖x‖ = 1
  h1x : ‖1 - x‖ = 1
  hy : ‖y‖ = 1
  h1y : ‖1 - y‖ = 1
  hxy : x + y - 1 ≠ 0
  E1 : (1 - x) ^ m = x ^ ea * y ^ eb
  E2 : (1 - y) ^ m = x ^ eb * y ^ ed
  hden : ∀ N1 N2 : ℤ, x ^ N1 * y ^ N2 - 1 ≠ 0 →
    ∃ n : ℕ, 1 ≤ n ∧ n ≤ 41 ∧ ∃ N : ℤ, (n : ℝ) * Val7.val (x ^ N1 * y ^ N2 - 1) = (N : ℝ)
  hper : ∃ f : ℕ, ‖x ^ 7 ^ (f + 1) - x‖ < 1
  hD0 : hessDet (t * α) (1 + t * β) (t * γ) (x / (1 - x)) (y / (1 - y)) ≠ 0
  hnd : ‖t‖ ≤ ‖hessDet (t * α) (1 + t * β) (t * γ) (x / (1 - x)) (y / (1 - y))‖
  hl1 : lam (t * α) (1 + t * β) (t * γ) B C (x / (1 - x)) (y / (1 - y)) 1 = rr
  hl : ∀ j ∈ [2, 3, 4], lam (t * α) (1 + t * β) (t * γ) B C (x / (1 - x)) (y / (1 - y)) j = 0

namespace NPt

variable {m : ℕ} {ea eb ed : ℤ} {t α β γ B C rr x y : C7}

theorem h1x0 (Q : NPt m ea eb ed t α β γ B C rr x y) : (1 : C7) - x ≠ 0 := fun h => by
  have h1 := Q.h1x
  rw [h, norm_zero] at h1
  exact zero_ne_one h1

theorem h1y0 (Q : NPt m ea eb ed t α β γ B C rr x y) : (1 : C7) - y ≠ 0 := fun h => by
  have h1 := Q.h1y
  rw [h, norm_zero] at h1
  exact zero_ne_one h1

theorem hXx (Q : NPt m ea eb ed t α β γ B C rr x y) : x / (1 - x) * (1 - x) = x :=
  div_mul_cancel₀ x Q.h1x0

theorem hYy (Q : NPt m ea eb ed t α β γ B C rr x y) : y / (1 - y) * (1 - y) = y :=
  div_mul_cancel₀ y Q.h1y0

theorem hX1x (Q : NPt m ea eb ed t α β γ B C rr x y) : (1 + x / (1 - x)) * (1 - x) = 1 := by
  linear_combination Q.hXx

theorem hY1y (Q : NPt m ea eb ed t α β γ B C rr x y) : (1 + y / (1 - y)) * (1 - y) = 1 := by
  linear_combination Q.hYy

theorem nX (Q : NPt m ea eb ed t α β γ B C rr x y) : ‖x / (1 - x)‖ = 1 := by
  rw [norm_div, Q.hx, Q.h1x, div_one]

theorem nY (Q : NPt m ea eb ed t α β γ B C rr x y) : ‖y / (1 - y)‖ = 1 := by
  rw [norm_div, Q.hy, Q.h1y, div_one]

theorem nX1 (Q : NPt m ea eb ed t α β γ B C rr x y) : ‖1 + x / (1 - x)‖ = 1 := by
  have h := congrArg norm Q.hX1x
  rw [norm_mul, Q.h1x, mul_one, norm_one] at h
  exact h

theorem nY1 (Q : NPt m ea eb ed t α β γ B C rr x y) : ‖1 + y / (1 - y)‖ = 1 := by
  have h := congrArg norm Q.hY1y
  rw [norm_mul, Q.h1y, mul_one, norm_one] at h
  exact h

theorem e1 (Q : NPt m ea eb ed t α β γ B C rr x y) :
    Psi (t * α) (1 + t * β) (t * γ) B C (x / (1 - x)) (y / (1 - y)) 1 =
      rr * hessDet (t * α) (1 + t * β) (t * γ) (x / (1 - x)) (y / (1 - y)) ^ 3 := by
  unfold Psi
  rw [Q.hl1]
  ring

theorem eP (Q : NPt m ea eb ed t α β γ B C rr x y) {j : ℕ} (hj : j ∈ [2, 3, 4]) :
    Psi (t * α) (1 + t * β) (t * γ) B C (x / (1 - x)) (y / (1 - y)) j = 0 := by
  unfold Psi
  rw [Q.hl j hj, mul_zero]

/-- `XY ≠ 1`: `(x + y − 1)(1 + X)(1 + Y) = XY − 1`. -/
theorem hXY (Q : NPt m ea eb ed t α β γ B C rr x y) : x / (1 - x) * (y / (1 - y)) ≠ 1 := by
  intro h
  have e : (x + y - 1) * ((1 + x / (1 - x)) * (1 + y / (1 - y))) =
      x / (1 - x) * (y / (1 - y)) - 1 := by
    linear_combination (-(1 + y / (1 - y))) * Q.hXx + (-(1 + x / (1 - x))) * Q.hYy
  rw [h, sub_self] at e
  have hne : (1 + x / (1 - x)) * (1 + y / (1 - y)) ≠ 0 := by
    refine mul_ne_zero (fun h0 => ?_) (fun h0 => ?_)
    · have h1 := Q.nX1
      rw [h0, norm_zero] at h1
      exact zero_ne_one h1
    · have h1 := Q.nY1
      rw [h0, norm_zero] at h1
      exact zero_ne_one h1
  exact Q.hxy ((mul_eq_zero.mp e).resolve_right hne)

end NPt

/-- `x` is determined by `X = x/(1 − x)`. -/
theorem x_inj {x x' : C7} (h : (1 : C7) - x ≠ 0) (h' : (1 : C7) - x' ≠ 0)
    (e : x / (1 - x) = x' / (1 - x')) : x = x' := by
  have k : (1 + x / (1 - x)) * (1 - x) = 1 := by linear_combination div_mul_cancel₀ x h
  have k' : (1 + x' / (1 - x')) * (1 - x') = 1 := by linear_combination div_mul_cancel₀ x' h'
  rw [e] at k
  have hne : 1 + x' / (1 - x') ≠ 0 := by
    intro h0
    rw [h0, zero_mul] at k'
    exact zero_ne_one k'
  have e2 := mul_left_cancel₀ hne (k.trans k'.symm)
  linear_combination -e2

/-! ## The types of places -/

set_option maxHeartbeats 1000000 in
/-- **Every point is a determinant-unit place or a conic place**: the rows `R2` and `R1` are
empty (`R2.excluded`, `R1.PlR.excluded`). -/
theorem classify {a b g B0 C0 : ℕ} (hd : (a, b, g) ∈ Ent24.dirs57) (hB0 : B0 < 7)
    (hC0 : C0 < 7) {t α β γ B C : C7} {rq : ℚ} {k : ℕ} (htk : ‖t‖ = (7⁻¹ : ℝ) ^ (k + 1))
    (cα : ‖α - (a : C7)‖ ≤ 7⁻¹) (cβ : ‖β - (b : C7)‖ ≤ 7⁻¹) (cγ : ‖γ - (g : C7)‖ ≤ 7⁻¹)
    (cB : ‖B - (B0 : C7)‖ ≤ 7⁻¹) (cC : ‖C - (C0 : C7)‖ ≤ 7⁻¹) {m : ℕ}
    (hm : Nat.Coprime 7 m) {ea eb ed : ℤ} (hea : t * α * (m : C7) = (ea : C7))
    (heb : (1 + t * β) * (m : C7) = (eb : C7)) (hed : t * γ * (m : C7) = (ed : C7))
    {x y : C7} (Q : NPt m ea eb ed t α β γ B C (rq : C7) x y) :
    ‖hessDet (t * α) (1 + t * β) (t * γ) (x / (1 - x)) (y / (1 - y))‖ = 1 ∨
      (‖hessDet (t * α) (1 + t * β) (t * γ) (x / (1 - x)) (y / (1 - y))‖ = ‖t‖ ∧
        ‖x / (1 - x) * (y / (1 - y)) - 1‖ < ‖t‖) := by
  have hpos : (0 : ℝ) < (7⁻¹ : ℝ) ^ (k + 1) := by positivity
  have h71 : (7⁻¹ : ℝ) ^ (k + 1) ≤ 7⁻¹ :=
    pow_le_of_le_one (by norm_num) (by norm_num) (by omega)
  have ht0 : t ≠ 0 := by
    intro h0
    rw [h0, norm_zero] at htk
    exact absurd htk hpos.ne
  have ht7 : ‖t‖ ≤ 7⁻¹ := by
    rw [htk]
    exact h71
  have ht : ‖t‖ < 1 := lt_of_le_of_lt ht7 (by norm_num)
  have lt1 : ∀ {z : C7}, ‖z‖ ≤ 7⁻¹ → ‖z‖ < 1 := fun h => lt_of_le_of_lt h (by norm_num)
  have iα : ‖α‖ ≤ 1 := R1.near_nat cα
  have iβ : ‖β‖ ≤ 1 := R1.near_nat cβ
  have iγ : ‖γ‖ ≤ 1 := R1.near_nat cγ
  -- the point
  obtain ⟨X, hXd⟩ : ∃ X : C7, X = x / (1 - x) := ⟨_, rfl⟩
  obtain ⟨Y, hYd⟩ : ∃ Y : C7, Y = y / (1 - y) := ⟨_, rfl⟩
  have nX : ‖X‖ = 1 := by
    rw [hXd]
    exact Q.nX
  have nX1 : ‖1 + X‖ = 1 := by
    rw [hXd]
    exact Q.nX1
  have nY : ‖Y‖ = 1 := by
    rw [hYd]
    exact Q.nY
  have hXx : X * (1 - x) = x := by
    rw [hXd]
    exact Q.hXx
  have hYy : Y * (1 - y) = y := by
    rw [hYd]
    exact Q.hYy
  have hD0 : hessDet (t * α) (1 + t * β) (t * γ) X Y ≠ 0 := by
    rw [hXd, hYd]
    exact Q.hD0
  have hnd : ‖t‖ ≤ ‖hessDet (t * α) (1 + t * β) (t * γ) X Y‖ := by
    rw [hXd, hYd]
    exact Q.hnd
  have hr : lam (t * α) (1 + t * β) (t * γ) B C X Y 1 = (rq : C7) := by
    rw [hXd, hYd]
    exact Q.hl1
  have e2 : Psi (t * α) (1 + t * β) (t * γ) B C X Y 2 = 0 := by
    rw [hXd, hYd]
    exact Q.eP (by simp)
  have e3 : Psi (t * α) (1 + t * β) (t * γ) B C X Y 3 = 0 := by
    rw [hXd, hYd]
    exact Q.eP (by simp)
  have e4 : Psi (t * α) (1 + t * β) (t * γ) B C X Y 4 = 0 := by
    rw [hXd, hYd]
    exact Q.eP (by simp)
  rw [← hXd, ← hYd]
  -- `D` is integral
  have i1β : ‖1 + t * β‖ ≤ 1 := FlatExtra.nle_add (le_of_eq norm_one) (nle_mul ht.le iβ)
  have hDi : ‖hessDet (t * α) (1 + t * β) (t * γ) X Y‖ ≤ 1 := by
    unfold hessDet
    exact Unit22.nsub_le (nle_mul (FlatExtra.nle_add (nle_mul ht.le iα) nX.le)
      (FlatExtra.nle_add (nle_mul ht.le iγ) nY.le)) (by rw [sq]; exact nle_mul i1β i1β)
  by_cases hD1 : ‖hessDet (t * α) (1 + t * β) (t * γ) X Y‖ = 1
  · exact Or.inl hD1
  right
  have hD1' : ‖hessDet (t * α) (1 + t * β) (t * γ) X Y‖ < 1 := lt_of_le_of_ne hDi hD1
  by_cases hDt : ‖t‖ < ‖hessDet (t * α) (1 + t * β) (t * γ) X Y‖
  · exfalso
    have P : R2.PlS B0 C0 t α β γ B C X Y := {
      ht0 := ht0
      ht := ht
      iα := iα
      iβ := iβ
      iγ := iγ
      cB := lt1 cB
      cC := lt1 cC
      hX := nX
      hX1 := nX1
      hD0 := hD0
      hDt := hDt
      hD1 := hD1'
      e2 := e2
      e3 := e3
      e4 := e4 }
    exact R2.excluded hB0 hC0 chk2H1_ok chk2H2_ok chk2H3_ok chk2H4_ok P hr htk hXx hYy hm hea
      heb Q.E1 Q.hden
  have hDe : ‖hessDet (t * α) (1 + t * β) (t * γ) X Y‖ = ‖t‖ := le_antisymm (not_lt.mp hDt) hnd
  refine ⟨hDe, ?_⟩
  -- `XY − 1 = D − t W`
  have iW : ‖α * Y + γ * X + t * α * γ - 2 * β - t * β ^ 2‖ ≤ 1 :=
    Unit22.nsub_le (Unit22.nsub_le (FlatExtra.nle_add (FlatExtra.nle_add (nle_mul iα nY.le)
      (nle_mul iγ nX.le)) (nle_mul (nle_mul ht.le iα) iγ)) (nle_mul n_two iβ))
      (nle_mul ht.le (by rw [sq]; exact nle_mul iβ iβ))
  have eW : X * Y - 1 = hessDet (t * α) (1 + t * β) (t * γ) X Y -
      t * (α * Y + γ * X + t * α * γ - 2 * β - t * β ^ 2) := by
    unfold hessDet
    ring
  have hle : ‖X * Y - 1‖ ≤ ‖t‖ := by
    rw [eW]
    exact Unit22.nsub_le hDe.le (nmul_r iW)
  by_contra hs
  have hσ : ‖X * Y - 1‖ = ‖t‖ := le_antisymm hle (not_lt.mp hs)
  have hcan : ∀ z : C7, t * (z * t⁻¹) = z := fun z => by
    rw [mul_comm z, mul_inv_cancel_left₀ ht0]
  have ntp : 0 < ‖t‖ := norm_pos_iff.mpr ht0
  have hδ : ‖hessDet (t * α) (1 + t * β) (t * γ) X Y * t⁻¹‖ = 1 := by
    rw [norm_mul, norm_inv, hDe, mul_inv_cancel₀ ntp.ne']
  have P : R1.PlR a b g B0 C0 t α β γ B C X Y (hessDet (t * α) (1 + t * β) (t * γ) X Y * t⁻¹) := {
    ht0 := ht0
    ht := ht7
    cα := cα
    cβ := cβ
    cγ := cγ
    cB := cB
    cC := cC
    hX := nX
    hX1 := nX1
    hD := (hcan _).symm
    hδ := hδ
    hσ := hσ
    e2 := e2
    e3 := e3
    e4 := e4 }
  obtain ⟨f, hper⟩ := Q.hper
  exact R1.PlR.excluded hd hB0 hC0 chk2H2_ok chk2H3_ok chk2H4_ok P htk hXx hYy hm hea heb hed
    Q.E1 Q.E2 Q.hden hper

/-- A conic point is a conic place. -/
theorem mkPl {a b g B0 C0 r : ℕ} {t α β γ B C rr : C7} {m : ℕ} {ea eb ed : ℤ} {x y : C7}
    (Q : NPt m ea eb ed t α β γ B C rr x y) (ht0 : t ≠ 0) (ht : ‖t‖ < 1)
    (cα : ‖α - (a : C7)‖ < 1) (cβ : ‖β - (b : C7)‖ < 1) (cγ : ‖γ - (g : C7)‖ < 1)
    (cB : ‖B - (B0 : C7)‖ < 1) (cC : ‖C - (C0 : C7)‖ < 1) (cρ : ‖t * rr - (r : C7)‖ < 1)
    (hDe : ‖hessDet (t * α) (1 + t * β) (t * γ) (x / (1 - x)) (y / (1 - y))‖ = ‖t‖)
    (hσ : ‖x / (1 - x) * (y / (1 - y)) - 1‖ < ‖t‖) :
    Pl a b g B0 C0 r t α β γ B C rr (x / (1 - x)) (y / (1 - y))
      (hessDet (t * α) (1 + t * β) (t * γ) (x / (1 - x)) (y / (1 - y)) * t⁻¹) := by
  have hcan : ∀ z : C7, t * (z * t⁻¹) = z := fun z => by
    rw [mul_comm z, mul_inv_cancel_left₀ ht0]
  have ntp : 0 < ‖t‖ := norm_pos_iff.mpr ht0
  exact {
    ht0 := ht0
    ht := ht
    cα := cα
    cβ := cβ
    cγ := cγ
    cB := cB
    cC := cC
    cρ := cρ
    hX := Q.nX
    hX1 := Q.nX1
    hD := (hcan _).symm
    hδ := by rw [norm_mul, norm_inv, hDe, mul_inv_cancel₀ ntp.ne']
    hσ := hσ
    e1 := Q.e1
    e2 := Q.eP (by simp)
    e3 := Q.eP (by simp)
    e4 := Q.eP (by simp) }

/-- A determinant-unit point is a determinant-unit place. -/
theorem mkPlU {B0 C0 r0 : ℕ} {t α β γ B C rr : C7} {m : ℕ} {ea eb ed : ℤ} {x y : C7}
    (Q : NPt m ea eb ed t α β γ B C rr x y) (nta : ‖t * α‖ < 1) (ntb : ‖t * β‖ < 1)
    (ntd : ‖t * γ‖ < 1) (cB : ‖B - (B0 : C7)‖ < 1) (cC : ‖C - (C0 : C7)‖ < 1)
    (cr : ‖rr - (r0 : C7)‖ < 1)
    (hD : ‖hessDet (t * α) (1 + t * β) (t * γ) (x / (1 - x)) (y / (1 - y))‖ = 1) :
    UC.PlU B0 C0 r0 (t * α) (t * β) (t * γ) B C rr (x / (1 - x)) (y / (1 - y)) := {
  na := nta
  nβ := ntb
  nd := ntd
  cB := cB
  cC := cC
  cr := cr
  hX := Q.nX
  hX1 := Q.nX1
  hY := Q.nY
  hY1 := Q.nY1
  hD := hD
  e1 := Q.e1
  e2 := Q.eP (by simp)
  e3 := Q.eP (by simp)
  e4 := Q.eP (by simp) }

/-! ## The count -/

set_option maxHeartbeats 1000000 in
/-- **At most four points** (Section 17, `‖tr‖ ≤ 1`). -/
theorem pos_card {a b g B0 C0 r : ℕ} (hd : (a, b, g) ∈ Ent24.dirs57) (hB0 : B0 < 7)
    (hC0 : C0 < 7) (hr : r < 7) {t α β γ B C : C7} {rq : ℚ} {k : ℕ}
    (rt : IsRat t) (rα : IsRat α) (rβ : IsRat β) (rγ : IsRat γ) (rB : IsRat B) (rC : IsRat C)
    (htk : ‖t‖ = (7⁻¹ : ℝ) ^ (k + 1))
    (cα : ‖α - (a : C7)‖ ≤ 7⁻¹) (cβ : ‖β - (b : C7)‖ ≤ 7⁻¹) (cγ : ‖γ - (g : C7)‖ ≤ 7⁻¹)
    (cB : ‖B - (B0 : C7)‖ ≤ 7⁻¹) (cC : ‖C - (C0 : C7)‖ ≤ 7⁻¹)
    (cρ : ‖t * (rq : C7) - (r : C7)‖ < 1) {m : ℕ} (hm : Nat.Coprime 7 m) {ea eb ed : ℤ}
    (hea : t * α * (m : C7) = (ea : C7)) (heb : (1 + t * β) * (m : C7) = (eb : C7))
    (hed : t * γ * (m : C7) = (ed : C7)) (S : Finset (C7 × C7))
    (hS : ∀ p ∈ S, NPt m ea eb ed t α β γ B C (rq : C7) p.1 p.2) : S.card ≤ 4 := by
  classical
  have hpos : (0 : ℝ) < (7⁻¹ : ℝ) ^ (k + 1) := by positivity
  have h71 : (7⁻¹ : ℝ) ^ (k + 1) ≤ 7⁻¹ :=
    pow_le_of_le_one (by norm_num) (by norm_num) (by omega)
  have ht0 : t ≠ 0 := by
    intro h0
    rw [h0, norm_zero] at htk
    exact absurd htk hpos.ne
  have ht : ‖t‖ < 1 := by
    rw [htk]
    exact lt_of_le_of_lt h71 (by norm_num)
  have lt1 : ∀ {z : C7}, ‖z‖ ≤ 7⁻¹ → ‖z‖ < 1 := fun h => lt_of_le_of_lt h (by norm_num)
  have iα : ‖α‖ ≤ 1 := R1.near_nat cα
  have iβ : ‖β‖ ≤ 1 := R1.near_nat cβ
  have iγ : ‖γ‖ ≤ 1 := R1.near_nat cγ
  have nta : ‖t * α‖ < 1 := BP.slt_mul_right ht iα
  have ntb : ‖t * β‖ < 1 := BP.slt_mul_right ht iβ
  have ntd : ‖t * γ‖ < 1 := BP.slt_mul_right ht iγ
  have rr' : IsRat (rq : C7) := isRat_rat rq
  -- `θ ≠ 0`
  have hθ : ¬ (t * α = 0 ∧ t * β = 0 ∧ t * γ = 0 ∧ B - (B0 : C7) = 0 ∧ C - (C0 : C7) = 0) := by
    rintro ⟨h1, h2, h3, -, -⟩
    have hα0 : α = 0 := (mul_eq_zero.mp h1).resolve_left ht0
    have hβ0 : β = 0 := (mul_eq_zero.mp h2).resolve_left ht0
    have hγ0 : γ = 0 := (mul_eq_zero.mp h3).resolve_left ht0
    rw [hα0, zero_sub, norm_neg] at cα
    rw [hβ0, zero_sub, norm_neg] at cβ
    rw [hγ0, zero_sub, norm_neg] at cγ
    rcases Asm24.dir_ne_zero (a, b, g) hd with h | h | h
    · have h' : ‖(a : C7)‖ = 1 := Ent24.unit_nat h
      rw [h'] at cα
      norm_num at cα
    · have h' : ‖(b : C7)‖ = 1 := Ent24.unit_nat h
      rw [h'] at cβ
      norm_num at cβ
    · have h' : ‖(g : C7)‖ = 1 := Ent24.unit_nat h
      rw [h'] at cγ
      norm_num at cγ
  -- the split by `‖D‖ = 1`
  obtain ⟨D, hDd⟩ : ∃ D : C7 × C7 → C7, D = fun p =>
      hessDet (t * α) (1 + t * β) (t * γ) (p.1 / (1 - p.1)) (p.2 / (1 - p.2)) := ⟨_, rfl⟩
  have hsplit := Finset.filter_card_add_filter_neg_card_eq_card (s := S) (fun p => ‖D p‖ = 1)
  rw [← hsplit]
  -- the determinant-unit places
  have uf : ∀ p ∈ S.filter (fun p => ‖D p‖ = 1), NPt m ea eb ed t α β γ B C (rq : C7) p.1 p.2 ∧
      ‖hessDet (t * α) (1 + t * β) (t * γ) (p.1 / (1 - p.1)) (p.2 / (1 - p.2))‖ = 1 := by
    intro p hp
    obtain ⟨hpS, hpD⟩ := Finset.mem_filter.mp hp
    refine ⟨hS p hpS, ?_⟩
    rw [hDd] at hpD
    exact hpD
  have hrr : (S.filter fun p => ‖D p‖ = 1).Nonempty → ‖(rq : C7)‖ ≤ 1 := by
    rintro ⟨p, hp⟩
    obtain ⟨Q, hD1⟩ := uf p hp
    exact UC.u_int nta ntb ntd (R1.near_nat cB) (R1.near_nat cC) Q.nX hD1 Q.e1
  have hU1 : (S.filter fun p => ‖D p‖ = 1).card ≤ 2 := by
    rcases (S.filter fun p => ‖D p‖ = 1).eq_empty_or_nonempty with he | hne
    · rw [he, Finset.card_empty]
      exact Nat.zero_le 2
    · obtain ⟨r0, -, hr0⟩ := res_rat rr' (hrr hne)
      exact UC.u_count hB0 hC0 rt rα rβ rγ rB rC nta ntb ntd (lt1 cB) (lt1 cC) hθ hm hea heb hed
        _ Prod.fst Prod.snd
        (fun p hp => mkPlU (uf p hp).1 nta ntb ntd (lt1 cB) (lt1 cC) hr0 (uf p hp).2)
        (fun p hp => (uf p hp).1.hx) (fun p hp => (uf p hp).1.h1x)
        (fun p hp => (uf p hp).1.hy) (fun p hp => (uf p hp).1.h1y)
        (fun p hp => (uf p hp).1.E1) (fun p hp => (uf p hp).1.E2)
        (fun p _ q _ h1 h2 => Prod.ext h1 h2)
  have hU2 : (S.filter fun p => ‖D p‖ = 1).Nonempty → (r : ZMod 7) = 0 := by
    intro hne
    have h1 := hrr hne
    have h2 : ‖t * (rq : C7)‖ < 1 := BP.slt_mul_right ht h1
    have h3 : ‖((r : ℕ) : C7)‖ < 1 := by
      have e : ((r : ℕ) : C7) = t * (rq : C7) - (t * (rq : C7) - (r : C7)) := by ring
      rw [e]
      exact nlt_sub h2 cρ
    exact Flat.natCast_zmod_eq_zero h3
  -- the conic places
  have gf : ∀ p ∈ S.filter (fun p => ¬ ‖D p‖ = 1), Pl a b g B0 C0 r t α β γ B C (rq : C7)
      (p.1 / (1 - p.1)) (p.2 / (1 - p.2))
      (hessDet (t * α) (1 + t * β) (t * γ) (p.1 / (1 - p.1)) (p.2 / (1 - p.2)) * t⁻¹) := by
    intro p hp
    obtain ⟨hpS, hpD⟩ := Finset.mem_filter.mp hp
    have Q := hS p hpS
    rw [hDd] at hpD
    rcases classify hd hB0 hC0 htk cα cβ cγ cB cC hm hea heb hed Q with h | ⟨hDe, hσ⟩
    · exact absurd h hpD
    · exact mkPl Q ht0 ht (lt1 cα) (lt1 cβ) (lt1 cγ) (lt1 cB) (lt1 cC) cρ hDe hσ
  have hG : (S.filter fun p => ¬ ‖D p‖ = 1).card ≤ bnd (r : ZMod 7) :=
    g1_count hd hB0 hC0 hr rt rα rβ rγ rB rC rr' _ (fun p => p.1 / (1 - p.1))
      (fun p => p.2 / (1 - p.2))
      (fun p => hessDet (t * α) (1 + t * β) (t * γ) (p.1 / (1 - p.1)) (p.2 / (1 - p.2)) * t⁻¹)
      gf (fun p hp => (hS p (Finset.mem_filter.mp hp).1).nY1)
      (fun p hp => (hS p (Finset.mem_filter.mp hp).1).hXY)
      (fun p hp q hq hX hY => Prod.ext
        (x_inj (hS p (Finset.mem_filter.mp hp).1).h1x0 (hS q (Finset.mem_filter.mp hq).1).h1x0 hX)
        (x_inj (hS p (Finset.mem_filter.mp hp).1).h1y0 (hS q (Finset.mem_filter.mp hq).1).h1y0
          hY))
  -- the total
  by_cases hr0 : (r : ZMod 7) = 0
  · have hb : bnd (r : ZMod 7) = 2 := by
      unfold bnd
      rw [if_pos hr0]
    omega
  · have hb : bnd (r : ZMod 7) = 4 := by
      unfold bnd
      rw [if_neg hr0]
    have h0 : (S.filter fun p => ‖D p‖ = 1).card = 0 := by
      rw [Finset.card_eq_zero]
      by_contra hne
      exact hr0 (hU2 (Finset.nonempty_iff_ne_empty.mpr hne))
    omega

end NahmDR.Con24
