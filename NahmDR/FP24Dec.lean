import NahmDR.FP24Loc

/-!
# The five flat pairs: the decomposition for a family of places

"A complete classification of modular Nahm sums of rank two" (arXiv:2611.12868), Sections 24.13 and
24.14 (as Section 24.18 for the boundary pairs, `BP24Dec.lean`). The proof of the local
approximation (`Place.local_approx`) writes the error of the first-order approximation at a place
as the error at its base point plus differences of three remainders between the place and its
base point. Here the same identity is proved for a family of places with the same
`t, u, τ, εa, εb, εR` (`decomp`), **with the same three remainders for all the places**. This is
what the uniqueness of the lift needs: two places are then compared through four points.

Generated from `BP24Dec.lean` by `tools/fp24/gendec.py`.
-/

noncomputable section

set_option linter.unusedSectionVars false

open NahmDR.Strassmann NahmDR.Branch7 NahmDR.Gauss7 NahmDR.Calc NahmDR.QPoly NahmDR.Univ
  NahmDR.Univ5 NahmDR.Deriv7 NahmDR.Soft24 NahmDR.BP

namespace NahmDR.FP

/-! ## A place or its base point -/

/-- The point of the first-order computation at a place (`true`) or at its base point
(`false`). -/
def wLb (z : ℕ) (t u τ ea eb eR X Q : C7) (b : Bool) : ℕ → C7 :=
  cond b (wL z t u τ X Q ea eb eR) (wL z t u τ X 0 0 0 0)

theorem wLb9 (z : ℕ) (t u τ ea eb eR X Q : C7) (b : Bool) :
    wLb z t u τ ea eb eR X Q b 9 =
      eval (wLb z t u τ ea eb eR X Q b) (add (mul (ellLF z) (ellLF z)) (xL 6)) := by
  cases b <;> simp only [wLb, cond_true, cond_false, eval_add, eval_mul, eval_ellL, eval_xL, wL2,
    wL6, wL9] <;> ring

theorem wLb10 (z : ℕ) (t u τ ea eb eR X Q : C7) (b : Bool) :
    wLb z t u τ ea eb eR X Q b 10 = eval (wLb z t u τ ea eb eR X Q b) (add (ellLF z) (xL 7)) := by
  cases b <;> simp only [wLb, cond_true, cond_false, eval_add, eval_ellL, eval_xL, wL2, wL7, wL10]

theorem wLb11 (z : ℕ) (t u τ ea eb eR X Q : C7) (b : Bool) :
    wLb z t u τ ea eb eR X Q b 11 = eval (wLb z t u τ ea eb eR X Q b) (cL 1) := by
  cases b <;> simp only [wLb, cond_true, cond_false, eval_cL, map_one, wL11]

theorem wLb12 (z : ℕ) (t u τ ea eb eR X Q : C7) (b : Bool) :
    wLb z t u τ ea eb eR X Q b 12 = eval (wLb z t u τ ea eb eR X Q b) (xL 5) := by
  cases b <;> simp only [wLb, cond_true, cond_false, eval_xL, wL5, wL12]

theorem wLb13 (z : ℕ) (t u τ ea eb eR X Q : C7) (b : Bool) :
    wLb z t u τ ea eb eR X Q b 13 = eval (wLb z t u τ ea eb eR X Q b) (ellLF z) := by
  cases b <;> simp only [wLb, cond_true, cond_false, eval_bpL, wL2, wL3, wL13]

theorem wLb_inv (z : ℕ) (t u τ ea eb eR : C7) {X : C7} (hX : X ≠ 0) (Q : C7) (b : Bool) :
    wLb z t u τ ea eb eR X Q b 0 * wLb z t u τ ea eb eR X Q b 1 = 1 := by
  cases b <;> exact mul_inv_cancel₀ hX

/-- The points of the first-order computation for a family of places and their base points. -/
def wFam (z : ℕ) (t u τ ea eb eR : C7) {ι : Type*} (X Q : ι → C7) (p : ι × Bool) : ℕ → C7 :=
  wLb z t u τ ea eb eR (X p.1) (Q p.1) p.2

theorem wFam_true (z : ℕ) (t u τ ea eb eR : C7) {ι : Type*} (X Q : ι → C7) (n : ι) :
    wFam z t u τ ea eb eR X Q (n, true) = wL z t u τ (X n) (Q n) ea eb eR := rfl

theorem wFam_false (z : ℕ) (t u τ ea eb eR : C7) {ι : Type*} (X Q : ι → C7) (n : ι) :
    wFam z t u τ ea eb eR X Q (n, false) = wL z t u τ (X n) 0 0 0 0 := rfl

/-- The points of `KA` for a family of places and their base points. -/
def vFam (z : ℕ) (t u τ ea eb : C7) {ι : Type*} (X Q : ι → C7) (p : ι × Bool) : ℕ → C7 :=
  cond p.2 (vA z t u τ (X p.1) (Q p.1) ea eb) (vA z t u τ (X p.1) 0 0 0)

/-! ## The decomposition -/

/-- **The decomposition for a family of places.** The error of the first-order approximation at a
place is the error at its base point plus the differences of three remainders (of weight
`≥ 2j + 1`, and two of the first-order computation) between the place and its base point; the
remainders are the same for all places of the family. -/
theorem decomp {ι : Type*} {z : ℕ} {t u τ ea eb eR : C7} {μ s : ℝ} (X Q : ι → C7)
    (P : ∀ n, Place z t u τ (X n) (Q n) ea eb eR μ s) {i : ℕ} (hi : i ≤ 3)
    (hz : z ∈ [1, 2, 3, 4, 5]) :
    ∃ Rm R1 R0 : QPoly, RawOK (dropA (2 * (i + 1))) Rm ∧ RawOK dropL R1 ∧ RawOK dropL R0 ∧
      ∀ n, Eqn z i t u τ (X n) (Q n) ea eb eR - (τ * (X n ^ (4 * (i + 1)))⁻¹ *
            eval (wB z t u τ (X n)) (kbarF (i + 1) (baseEF z i)) +
          eval (wL z t u τ (X n) (Q n) ea eb eR) (linEF z i (KA (i + 1))).1) =
        (Eqn z i t u τ (X n) 0 0 0 0 - τ * (X n ^ (4 * (i + 1)))⁻¹ *
            eval (wB z t u τ (X n)) (kbarF (i + 1) (baseEF z i))) +
          (eval (wL z t u τ (X n) (Q n) ea eb eR) R1 - eval (wL z t u τ (X n) 0 0 0 0) R1) -
          (eval (wL z t u τ (X n) (Q n) ea eb eR) R0 - eval (wL z t u τ (X n) 0 0 0 0) R0) +
          (eval (vA z t u τ (X n) (Q n) ea eb) Rm - eval (vA z t u τ (X n) 0 0 0) Rm) /
            t ^ (2 * (i + 1)) := by
  obtain ⟨hK2, hord, hbok, hbint, hLf, hlsh, hwm⟩ := data_of (z := z) hi hz
  have hj : i + 1 ∈ [1, 2, 3, 4] := by simp; omega
  have hordK : ∀ m ∈ (KA (i + 1)).1, wdegA m.1 = 2 * (i + 1) ∧ m.1.getD 4 0 = 0 ∧
      m.1.getD 5 0 = 0 := by
    intro m hm
    have h := List.all_eq_true.mp hord m hm
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    exact ⟨h.1.1, h.1.2, h.2⟩
  -- **the computation in the four small variables**, at the places and their base points
  obtain ⟨Rm, hRm, eRm⟩ := val_KA hj (vFam z t u τ ea eb X Q)
    (fun p : ι × Bool => cond p.2 (aP z t u ea) (aP z t u 0))
    (fun p : ι × Bool => cond p.2 (bP z t u eb) (bP z t u 0))
    (fun _ => t) (fun _ => tauB z u τ / τ) (fun _ => τ⁻¹) (fun p : ι × Bool => X p.1)
    (fun p : ι × Bool => cond p.2 (yP t (X p.1) (Q p.1)) (yP t (X p.1) 0)) (fun _ => τ)
    (fun p => by
      obtain ⟨n, b⟩ := p
      cases b
      · exact (P n).base.chartA
      · exact (P n).chartA)
    (fun p => by
      obtain ⟨n, b⟩ := p
      cases b
      · exact (P n).base.hP_ne
      · exact (P n).hP_ne) hK2
  have eA : ∀ n, τ ^ (i + 1 + 1) * X n ^ (3 * (i + 1)) * Psi (aP z t u ea) (bP z t u eb) t
      (tauB z u τ / τ) τ⁻¹ (X n) (yP t (X n) (Q n)) (i + 1) =
      eval (vA z t u τ (X n) (Q n) ea eb) (KA (i + 1)).1 +
        eval (vA z t u τ (X n) (Q n) ea eb) Rm := fun n => eRm (n, true)
  have eB : ∀ n, τ ^ (i + 1 + 1) * X n ^ (3 * (i + 1)) * Psi (aP z t u 0) (bP z t u 0) t
      (tauB z u τ / τ) τ⁻¹ (X n) (yP t (X n) 0) (i + 1) =
      eval (vA z t u τ (X n) 0 0 0) (KA (i + 1)).1 + eval (vA z t u τ (X n) 0 0 0) Rm :=
    fun n => eRm (n, false)
  -- **the first-order computation**
  obtain ⟨hLK, hE0⟩ := linE_flag hLf
  obtain ⟨⟨RmL, hRmL, eLin⟩, hLint⟩ := val_linKF z (KA (i + 1)) (wFam z t u τ ea eb eR X Q)
    (fun p => wLb9 z t u τ ea eb eR (X p.1) (Q p.1) p.2)
    (fun p => wLb10 z t u τ ea eb eR (X p.1) (Q p.1) p.2)
    (fun p => wLb11 z t u τ ea eb eR (X p.1) (Q p.1) p.2)
    (fun p => wLb12 z t u τ ea eb eR (X p.1) (Q p.1) p.2)
    (fun p => wLb13 z t u τ ea eb eR (X p.1) (Q p.1) p.2) hLK
  -- `R X³ δ³` for `E₀` (an empty remainder otherwise)
  have hRX : ∃ Rm0 : QPoly, RawOK dropL Rm0 ∧ ∀ p : ι × Bool, (if i = 0 then
      eval (wFam z t u τ ea eb eR X Q p) sRF * wFam z t u τ ea eb eR X Q p 0 ^ 3 *
        (eval (wFam z t u τ ea eb eR X Q p) (sDelF z) *
          eval (wFam z t u τ ea eb eR X Q p) (sDelF z) *
          eval (wFam z t u τ ea eb eR X Q p) (sDelF z)) else 0) =
      (if i = 0 then eval (wFam z t u τ ea eb eR X Q p) (e0xF z).1 else 0) +
        eval (wFam z t u τ ea eb eR X Q p) Rm0 := by
    by_cases h0 : i = 0
    · obtain ⟨⟨Rm0, hR0, e0⟩, -⟩ := val_e0xF z (wFam z t u τ ea eb eR X Q)
        (fun p => wLb_inv z t u τ ea eb eR (P p.1).hX0 (Q p.1) p.2) (hE0 h0).1
      exact ⟨Rm0, hR0, fun p => by rw [if_pos h0, if_pos h0]; exact e0 p⟩
    · exact ⟨[], rawOK_nil _, fun p => by rw [if_neg h0, if_neg h0]; simp⟩
  obtain ⟨Rm0, hRm0, eR0⟩ := hRX
  have hrint : intOK (linPreF z i (KA (i + 1))).1 = true := by
    by_cases h0 : i = 0
    · exact (hE0 h0).2
    · rw [linPre_fst _ h0]; exact hLint
  -- the identity at each point
  set r := (linPreF z i (KA (i + 1))).1 with hr
  set fk : Mon × ℚ → Bool := fun t => !dropL t.1 with hfk
  have hpt : ∀ p : ι × Bool, eval (wFam z t u τ ea eb eR X Q p) (transKA (KA (i + 1)).1) -
      (if i = 0 then
        eval (wFam z t u τ ea eb eR X Q p) sRF * wFam z t u τ ea eb eR X Q p 0 ^ 3 *
          (eval (wFam z t u τ ea eb eR X Q p) (sDelF z) *
            eval (wFam z t u τ ea eb eR X Q p) (sDelF z) *
            eval (wFam z t u τ ea eb eR X Q p) (sDelF z)) else 0) =
      eval (wFam z t u τ ea eb eR X Q p) (keepL r) +
        eval (wFam z t u τ ea eb eR X Q p) (r.filter fun t => !fk t) +
        eval (wFam z t u τ ea eb eR X Q p) RmL - eval (wFam z t u τ ea eb eR X Q p) Rm0 := by
    intro p
    have e1 := eLin p
    have e2 := eR0 p
    have e3 := eval_filter_add (wFam z t u τ ea eb eR X Q p) fk r
    have e4 := eval_linPre (wFam z t u τ ea eb eR X Q p) z i (KA (i + 1))
    have ek : keepL r = r.filter fk := rfl
    rw [ek]
    rw [← hr] at e4
    linear_combination e1 - e2 + e3 - e4
  refine ⟨Rm, (r.filter fun t => !fk t) ++ RmL, Rm0, hRm,
    rawOK_append (rawOK_dropped r hrint) hRmL, hRm0, fun n => ?_⟩
  have ht2 : t ^ (2 * (i + 1)) ≠ 0 := pow_ne_zero _ (P n).ht0
  have hA := eA n
  have hB := eB n
  rw [(P n).KA_scale _ hordK] at hA
  rw [(P n).base.KA_scale _ hordK] at hB
  have hptA := hpt (n, true)
  have hptB := hpt (n, false)
  simp only [wFam_true, wFam_false] at hptA hptB
  rw [eval_sDel, eval_sR, wL0] at hptA hptB
  have eEqA : Eqn z i t u τ (X n) (Q n) ea eb eR =
      eval (wL z t u τ (X n) (Q n) ea eb eR) (keepL r) +
        eval (wL z t u τ (X n) (Q n) ea eb eR) (r.filter fun t => !fk t) +
        eval (wL z t u τ (X n) (Q n) ea eb eR) RmL - eval (wL z t u τ (X n) (Q n) ea eb eR) Rm0 +
        eval (vA z t u τ (X n) (Q n) ea eb) Rm / t ^ (2 * (i + 1)) := by
    unfold Eqn
    rw [hP_eq (P n).hX0, mul_div_cancel_left₀ _ (P n).ht0]
    have hpow : τ ^ (i + 2) = τ ^ (i + 1 + 1) := rfl
    rw [hpow, hA, ← hptA, add_div, mul_div_cancel_left₀ _ ht2]
    split_ifs <;> ring
  have eEqB : Eqn z i t u τ (X n) 0 0 0 0 =
      eval (wL z t u τ (X n) 0 0 0 0) (keepL r) +
        eval (wL z t u τ (X n) 0 0 0 0) (r.filter fun t => !fk t) +
        eval (wL z t u τ (X n) 0 0 0 0) RmL - eval (wL z t u τ (X n) 0 0 0 0) Rm0 +
        eval (vA z t u τ (X n) 0 0 0) Rm / t ^ (2 * (i + 1)) := by
    unfold Eqn
    rw [hP_eq (P n).hX0, mul_div_cancel_left₀ _ (P n).ht0]
    have hpow : τ ^ (i + 2) = τ ^ (i + 1 + 1) := rfl
    rw [hpow, hB, ← hptB, add_div, mul_div_cancel_left₀ _ ht2]
    split_ifs <;> ring
  have hdiff := eval_lin_diff (w := wL z t u τ (X n) (Q n) ea eb eR)
    (w' := wL z t u τ (X n) 0 0 0 0) r hlsh rfl rfl fun k h5 h8 => (P n).wL_base_e h5 h8
  rw [linE_fst, ← hr, eEqA, eEqB, ← hdiff, eval_append, eval_append]
  ring

end NahmDR.FP
