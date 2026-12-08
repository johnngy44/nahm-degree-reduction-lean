import NahmDR.BP24Loc
import NahmDR.FP24Est
import NahmDR.FP24Pt
import NahmDR.FP24Data0
import NahmDR.FP24Data1
import NahmDR.FP24Data2
import NahmDR.FP24Data3

/-!
# The five flat pairs: the local approximation

"A complete classification of modular Nahm sums of rank two" (arXiv:2611.12868), Sections
24.13–24.14. At a place of a flat pair (`Place`), each normalized equation

  `Eⱼ₋₁ = τ^{j+1} X^{3j} Ψⱼ / t^{2j}` (minus `R X³ δ³` for `j = 1`)

is, up to `μ s`, the sum of the base coefficient `τ K̄(X)` and the first-order part
`Q N(X) + εa La(X) + εb Lb(X) + εR LR(X)` (`local_approx`). The proof is that of
`BP24Loc.lean`, with the exact base `val_basePF` and its first-order part `norm_base_subF`
(the base is divisible by `t^{2j} τ`, and `τ` is one of the transverse parameters).
-/

noncomputable section

set_option linter.unusedSectionVars false

open NahmDR.Strassmann NahmDR.Branch7 NahmDR.Gauss7 NahmDR.Calc NahmDR.QPoly NahmDR.Univ
  NahmDR.Univ5 NahmDR.Deriv7 NahmDR.Soft24 NahmDR.BP

namespace NahmDR.FP

/-- **The normalized equation** `Eᵢ` (`j = i + 1`) at a place of a flat pair. -/
def Eqn (z i : ℕ) (t u τ X Q ea eb eR : C7) : C7 :=
  τ ^ (i + 2) * X ^ (3 * (i + 1)) * Psi (aP z t u ea) (bP z t u eb) t (tauB z u τ / τ) τ⁻¹ X
      (yP t X Q) (i + 1) / t ^ (2 * (i + 1)) -
    (if i = 0 then (1 / 2 + eR) * X ^ 3 * (hP z t u X Q ea eb / t) ^ 3 else 0)

/-! ## The checked data -/

/-- The checks of the equation `Eᵢ`. -/
theorem fpChk_all {i : ℕ} (hi : i ≤ 3) : fpChk i = true := by
  interval_cases i
  · exact fpChk_0
  · exact fpChk_1
  · exact fpChk_2
  · exact fpChk_3

/-- The seventeen checks of `eqChkF`. -/
theorem eqChkF_of {z i : ℕ} (hi : i ≤ 3) (hz : z ∈ [1, 2, 3, 4, 5]) :
    eqChkF z i (KA (i + 1)) = true := by
  have h := fpChk_all hi
  unfold fpChk at h
  rw [Bool.and_eq_true] at h
  exact List.all_eq_true.mp h.2 z hz

theorem data_of {z i : ℕ} (hi : i ≤ 3) (hz : z ∈ [1, 2, 3, 4, 5]) :
    (KA (i + 1)).2 = true ∧ ordOK (i + 1) (KA (i + 1)).1 = true ∧
      baseOKF (i + 1) (baseEF z i) = true ∧ intOK (baseEF z i) = true ∧
      (linPreF z i (KA (i + 1))).2 = true ∧ linShape (linPreF z i (KA (i + 1))).1 = true ∧
      wMax (psiLit (i + 1)) = 4 * (i + 1) := by
  obtain ⟨hK2, hord, -, -, -, -, hwm⟩ := BP.data_of (z := 0) hi (Or.inl rfl)
  have h := eqChkF_of hi hz
  simp only [eqChkF, Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨a1, a2⟩, a3⟩, a4⟩, a5⟩, a6⟩, a7⟩, a8⟩, a9⟩, a10⟩, a11⟩, a12⟩, a13⟩, a14⟩,
    a15⟩, a16⟩, a17⟩ := h
  exact ⟨hK2, hord, a1, a2, a5, a6, hwm⟩

theorem linE_fst (z i : ℕ) (K : QPoly × Bool) :
    (linEF z i K).1 = (keepL (linPreF z i K).1).filter fun t => edeg t.1 == 1 := rfl

theorem linPre_fst {z i : ℕ} (K : QPoly × Bool) (h0 : ¬ i = 0) :
    (linPreF z i K).1 = (linKF z K).1 := by
  unfold linPreF
  rw [if_neg h0]

theorem linPre_zero (z : ℕ) (K : QPoly × Bool) :
    (linPreF z 0 K).1 = sub (linKF z K).1 (e0xF z).1 := rfl

theorem linE_flag {z i : ℕ} {K : QPoly × Bool} (h : (linPreF z i K).2 = true) :
    (linKF z K).2 = true ∧ (i = 0 → (e0xF z).2 = true ∧ intOK (linPreF z i K).1 = true) := by
  by_cases h0 : i = 0
  · subst h0
    have h' : ((linKF z K).2 && (e0xF z).2 && intOK (sub (linKF z K).1 (e0xF z).1)) = true := h
    simp only [Bool.and_eq_true] at h'
    exact ⟨h'.1.1, fun _ => ⟨h'.1.2, h'.2⟩⟩
  · have e : linPreF z i K = linKF z K := by
      unfold linPreF
      rw [if_neg h0]
    rw [e] at h
    exact ⟨h, fun h' => absurd h' h0⟩

theorem eval_linPre (w : ℕ → C7) (z i : ℕ) (K : QPoly × Bool) :
    eval w (linPreF z i K).1 =
      eval w (linKF z K).1 - (if i = 0 then eval w (e0xF z).1 else 0) := by
  by_cases h0 : i = 0
  · subst h0
    rw [linPre_zero, eval_sub, if_pos rfl]
  · rw [linPre_fst K h0, if_neg h0, sub_zero]

namespace Place

variable {z : ℕ} {t u τ X Q ea eb eR : C7} {μ s : ℝ} (P : Place z t u τ X Q ea eb eR μ s)
include P

theorem aP_zero : aP z t u 0 = t * ell z u ^ 2 := by unfold aP; ring

theorem bP_zero : bP z t u 0 = 1 + t * ell z u := by unfold bP; ring

theorem yP_zero : yP t X 0 = X⁻¹ := by unfold yP; ring

/-- **Homogeneity and the change of variables.** `KA` at the place is `t^{2j}` times its
transform at the first-order point. -/
theorem KA_scale {j : ℕ} (K : QPoly)
    (hK : ∀ m ∈ K, wdegA m.1 = 2 * j ∧ m.1.getD 4 0 = 0 ∧ m.1.getD 5 0 = 0) :
    eval (vA z t u τ X Q ea eb) K = t ^ (2 * j) * eval (wL z t u τ X Q ea eb eR) (transKA K) := by
  set vS : ℕ → C7 := fun k => if k ≤ 3 then [ell z u ^ 2 + ea, ell z u + eb, 1, Q].getD k 0
    else vA z t u τ X Q ea eb k with hvS
  have hs : ∀ k, k ≤ 3 → vA z t u τ X Q ea eb k = t * vS k := by
    intro k hk
    have hXi := mul_inv_cancel₀ P.hX0
    interval_cases k
    · show aP z t u ea = t * (ell z u ^ 2 + ea)
      rfl
    · show bP z t u eb - 1 = t * (ell z u + eb)
      unfold bP; ring
    · show t = t * 1
      ring
    · show X * yP t X Q - 1 = t * Q
      unfold yP
      linear_combination (1 + t * Q) * hXi
  have ho : ∀ k, 3 < k → vA z t u τ X Q ea eb k = vS k := by
    intro k hk
    simp only [hvS, if_neg (show ¬ k ≤ 3 by omega)]
  have hv : ∀ k, 10 ≤ k → vS k = 1 := by
    intro k hk
    simp only [hvS, if_neg (show ¬ k ≤ 3 by omega)]
    exact vA_big hk
  rw [eval_scale hs ho K fun m hm => ⟨(hK m hm).1, (hK m hm).2.1⟩,
    ← eval_transKA (w := wL z t u τ X Q ea eb eR) hv rfl rfl rfl rfl rfl rfl rfl rfl K
      fun m hm => (hK m hm).2]

/-- **The base equation, exactly.** -/
theorem base_eval {i : ℕ} (hi : i ≤ 3) (hw : wMax (psiLit (i + 1)) = 4 * (i + 1)) :
    eval (wB z t u τ X) (baseEF z i) =
      X ^ (4 * (i + 1)) * t ^ (2 * (i + 1)) * Eqn z i t u τ X 0 0 0 0 := by
  have hj : i + 1 ∈ [1, 2, 3, 4] := by simp; omega
  have hD : hessDet (t * ell z u ^ 2) (1 + t * ell z u) t X X⁻¹ ≠ 0 := by
    have := P.base.hP_ne
    unfold hP at this
    rwa [P.aP_zero, P.bP_zero, P.yP_zero] at this
  have hb := val_basePF hj P.chartZ hD
  rw [hw] at hb
  have ht2 : t ^ (2 * (i + 1)) ≠ 0 := pow_ne_zero _ P.ht0
  unfold Eqn
  rw [P.aP_zero, P.bP_zero, P.yP_zero]
  have hpow : τ ^ (i + 2) = τ ^ (i + 1 + 1) := rfl
  have hX0 := P.hX0
  have ht0 := P.ht0
  rw [hpow]
  by_cases h0 : i = 0
  · subst h0
    simp only [zero_add, mul_one] at hb hw ⊢
    have e : baseEF z 0 = baseE0F z := rfl
    rw [e, baseE0F, eval_sub, hb]
    try rw [if_pos rfl]
    try simp only [if_true]
    try simp only [↓reduceIte]
    simp only [eval_mul, eval_pow, eval_xZ, eval_sub, eval_ellZ, eval_cZ]
    have h12 : algebraMap ℚ C7 (1 / 2) = 1 / 2 := by simp
    rw [hw, h12]
    have e0 : wB z t u τ X 0 = t := rfl
    have e1 : wB z t u τ X 1 = u := rfl
    have e3 : wB z t u τ X 3 = X := rfl
    rw [e0, e1, e3, hP_eq P.hX0, dl_base P.hX0]
    field_simp
    try ring
  · have e : baseEF z i = basePF z (i + 1) := by unfold baseEF; rw [if_neg h0]
    rw [e, hb, if_neg h0, sub_zero]
    field_simp
    try ring

/-- **The local approximation at a place of a flat pair.** -/
theorem local_approx {i : ℕ} (hi : i ≤ 3) (hz : z ∈ [1, 2, 3, 4, 5]) :
    ‖Eqn z i t u τ X Q ea eb eR - (τ * (X ^ (4 * (i + 1)))⁻¹ *
        eval (wB z t u τ X) (kbarF (i + 1) (baseEF z i)) +
      eval (wL z t u τ X Q ea eb eR) (linEF z i (KA (i + 1))).1)‖ ≤ μ * s := by
  obtain ⟨hK2, hord, hbok, hbint, hLf, hlsh, hwm⟩ := data_of (z := z) hi hz
  have hj : i + 1 ∈ [1, 2, 3, 4] := by simp; omega
  have hordK : ∀ m ∈ (KA (i + 1)).1, wdegA m.1 = 2 * (i + 1) ∧ m.1.getD 4 0 = 0 ∧
      m.1.getD 5 0 = 0 := by
    intro m hm
    have h := List.all_eq_true.mp hord m hm
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    exact ⟨h.1.1, h.1.2, h.2⟩
  have hμ0 := P.hμ0
  have hs0 := P.hs0
  have hXi : X * X⁻¹ = 1 := mul_inv_cancel₀ P.hX0
  have ht2 : t ^ (2 * (i + 1)) ≠ 0 := pow_ne_zero _ P.ht0
  -- **the computation in the four small variables**, at the place and its base point
  obtain ⟨Rm, hRm, eRm⟩ := val_KA hj
    (fun n => cond n (vA z t u τ X Q ea eb) (vA z t u τ X 0 0 0))
    (fun n => cond n (aP z t u ea) (aP z t u 0)) (fun n => cond n (bP z t u eb) (bP z t u 0))
    (fun _ => t) (fun _ => tauB z u τ / τ) (fun _ => τ⁻¹) (fun _ => X)
    (fun n => cond n (yP t X Q) (yP t X 0)) (fun _ => τ)
    (fun n => by cases n; exact P.base.chartA; exact P.chartA)
    (fun n => by cases n; exact P.base.hP_ne; exact P.hP_ne) hK2
  have eA : τ ^ (i + 1 + 1) * X ^ (3 * (i + 1)) * Psi (aP z t u ea) (bP z t u eb) t
      (tauB z u τ / τ) τ⁻¹ X (yP t X Q) (i + 1) =
      eval (vA z t u τ X Q ea eb) (KA (i + 1)).1 + eval (vA z t u τ X Q ea eb) Rm := eRm true
  have eB : τ ^ (i + 1 + 1) * X ^ (3 * (i + 1)) * Psi (aP z t u 0) (bP z t u 0) t
      (tauB z u τ / τ) τ⁻¹ X (yP t X 0) (i + 1) =
      eval (vA z t u τ X 0 0 0) (KA (i + 1)).1 + eval (vA z t u τ X 0 0 0) Rm := eRm false
  rw [P.KA_scale _ hordK] at eA
  rw [P.base.KA_scale _ hordK] at eB
  have hRA : ‖eval (vA z t u τ X Q ea eb) Rm - eval (vA z t u τ X 0 0 0) Rm‖ ≤
      ‖t‖ ^ (2 * (i + 1) + 1) * s :=
    norm_remA (norm_nonneg _) P.ht1 hs0 P.vA_le P.base.vA_le P.vA_sub _ Rm hRm
  -- **the first-order computation**
  obtain ⟨hLK, hE0⟩ := linE_flag hLf
  set w : Bool → ℕ → C7 := fun n => cond n (wL z t u τ X Q ea eb eR) (wL z t u τ X 0 0 0 0)
    with hw
  have hlin := val_linKF z (KA (i + 1)) w
    (fun n => by
      cases n <;> simp only [hw, cond_true, cond_false, eval_add, eval_mul, eval_ellL, eval_xL,
        wL2, wL6, wL9] <;> ring)
    (fun n => by
      cases n <;> simp only [hw, cond_true, cond_false, eval_add, eval_ellL, eval_xL, wL2, wL7,
        wL10])
    (fun n => by
      cases n <;> simp only [hw, cond_true, cond_false, eval_cL, map_one, wL11])
    (fun n => by
      cases n <;> simp only [hw, cond_true, cond_false, eval_xL, wL5, wL12])
    (fun n => by
      cases n <;> simp only [hw, cond_true, cond_false, eval_bpL, wL2, wL3, wL13]) hLK
  obtain ⟨⟨RmL, hRmL, eLin⟩, hLint⟩ := hlin
  -- `R X³ δ³` for `E₀` (an empty remainder otherwise)
  have hRX : ∃ Rm0 : QPoly, RawOK dropL Rm0 ∧ ∀ n, (if i = 0 then
      eval (w n) sRF * w n 0 ^ 3 * (eval (w n) (sDelF z) * eval (w n) (sDelF z) *
        eval (w n) (sDelF z)) else 0) =
      (if i = 0 then eval (w n) (e0xF z).1 else 0) + eval (w n) Rm0 := by
    by_cases h0 : i = 0
    · obtain ⟨⟨Rm0, hR0, e0⟩, -⟩ := val_e0xF z w (fun n => by cases n <;> exact hXi)
        (hE0 h0).1
      exact ⟨Rm0, hR0, fun n => by rw [if_pos h0, if_pos h0]; exact e0 n⟩
    · exact ⟨[], rawOK_nil _, fun n => by rw [if_neg h0, if_neg h0]; simp⟩
  obtain ⟨Rm0, hRm0, eR0⟩ := hRX
  have hrint : intOK (linPreF z i (KA (i + 1))).1 = true := by
    by_cases h0 : i = 0
    · exact (hE0 h0).2
    · rw [linPre_fst _ h0]; exact hLint
  -- the identity at each point
  set r := (linPreF z i (KA (i + 1))).1 with hr
  set fk : Mon × ℚ → Bool := fun t => !dropL t.1 with hfk
  have hpt : ∀ n, eval (w n) (transKA (KA (i + 1)).1) - (if i = 0 then
      eval (w n) sRF * w n 0 ^ 3 * (eval (w n) (sDelF z) * eval (w n) (sDelF z) *
        eval (w n) (sDelF z)) else 0) =
      eval (w n) (keepL r) + eval (w n) (r.filter fun t => !fk t) + eval (w n) RmL -
        eval (w n) Rm0 := by
    intro n
    have e1 := eLin n
    have e2 := eR0 n
    have e3 := eval_filter_add (w n) fk r
    have e4 := eval_linPre (w n) z i (KA (i + 1))
    have ek : keepL r = r.filter fk := rfl
    rw [ek]
    rw [← hr] at e4
    linear_combination e1 - e2 + e3 - e4
  have hptA := hpt true
  have hptB := hpt false
  simp only [hw, cond_true, cond_false] at hptA hptB
  rw [eval_sDel, eval_sR, wL0] at hptA hptB
  -- **the base**
  have hbase := P.base_eval hi hwm
  have hbn := norm_base_subF (w := wB z t u τ X) (ν := μ) (baseEF z i) hbok hbint P.wB_le P.ht
    P.hu P.hτ P.hμ1.le
  -- assemble
  have eEqA : Eqn z i t u τ X Q ea eb eR =
      eval (wL z t u τ X Q ea eb eR) (keepL r) +
        eval (wL z t u τ X Q ea eb eR) (r.filter fun t => !fk t) +
        eval (wL z t u τ X Q ea eb eR) RmL - eval (wL z t u τ X Q ea eb eR) Rm0 +
        eval (vA z t u τ X Q ea eb) Rm / t ^ (2 * (i + 1)) := by
    unfold Eqn
    rw [hP_eq P.hX0, mul_div_cancel_left₀ _ P.ht0]
    have hpow : τ ^ (i + 2) = τ ^ (i + 1 + 1) := rfl
    rw [hpow, eA, ← hptA, add_div, mul_div_cancel_left₀ _ ht2]
    split_ifs <;> ring
  have eEqB : Eqn z i t u τ X 0 0 0 0 =
      eval (wL z t u τ X 0 0 0 0) (keepL r) +
        eval (wL z t u τ X 0 0 0 0) (r.filter fun t => !fk t) +
        eval (wL z t u τ X 0 0 0 0) RmL - eval (wL z t u τ X 0 0 0 0) Rm0 +
        eval (vA z t u τ X 0 0 0) Rm / t ^ (2 * (i + 1)) := by
    unfold Eqn
    rw [hP_eq P.hX0, mul_div_cancel_left₀ _ P.ht0]
    have hpow : τ ^ (i + 2) = τ ^ (i + 1 + 1) := rfl
    rw [hpow, eB, ← hptB, add_div, mul_div_cancel_left₀ _ ht2]
    split_ifs <;> ring
  have hdiff := eval_lin_diff (w := wL z t u τ X Q ea eb eR) (w' := wL z t u τ X 0 0 0 0) r hlsh
    rfl rfl fun k h5 h8 => P.wL_base_e h5 h8
  rw [linE_fst, ← hr]
  -- the five errors
  set kb := eval (wB z t u τ X) (kbarF (i + 1) (baseEF z i)) with hkb
  set X4 := X ^ (4 * (i + 1)) with hX4
  have hX4n : ‖X4‖ = 1 := by rw [hX4, norm_pow, P.hX, one_pow]
  have hX40 : X4 ≠ 0 := pow_ne_zero _ P.hX0
  have hEb : ‖Eqn z i t u τ X 0 0 0 0 - τ * X4⁻¹ * kb‖ ≤ μ * s := by
    have e : Eqn z i t u τ X 0 0 0 0 - τ * X4⁻¹ * kb =
        (eval (wB z t u τ X) (baseEF z i) - t ^ (2 * (i + 1)) * τ * kb) /
          (X4 * t ^ (2 * (i + 1))) := by
      rw [hbase]
      field_simp
      try ring
    rw [e, norm_div, norm_mul, hX4n, one_mul, norm_pow]
    have hb' := hbn
    have e0 : wB z t u τ X 0 = t := rfl
    have e2 : wB z t u τ X 2 = τ := rfl
    rw [e0, e2] at hb'
    have htp : 0 < ‖t‖ ^ (2 * (i + 1)) := pow_pos (norm_pos_iff.mpr P.ht0) _
    rw [div_le_iff₀ htp]
    calc ‖eval (wB z t u τ X) (baseEF z i) - t ^ (2 * (i + 1)) * τ * kb‖ ≤
        ‖t‖ ^ (2 * (i + 1)) * ‖τ‖ * μ := hb'
      _ = ‖t‖ ^ (2 * (i + 1)) * (‖τ‖ * μ) := by ring
      _ ≤ ‖t‖ ^ (2 * (i + 1)) * (s * μ) := by
          apply mul_le_mul_of_nonneg_left _ htp.le
          exact mul_le_mul_of_nonneg_right P.hτs hμ0
      _ = μ * s * ‖t‖ ^ (2 * (i + 1)) := by ring
  have hdrop := norm_remL hs0 P.hsμ P.hμ1.le P.wL_le P.base.wL_le (fun k hk => P.wL_agree hk)
    (fun k h5 h8 => P.wL_base_e h5 h8) (fun k hk => P.wL_sub hk) _ (rawOK_dropped r hrint)
  have hL := norm_remL hs0 P.hsμ P.hμ1.le P.wL_le P.base.wL_le (fun k hk => P.wL_agree hk)
    (fun k h5 h8 => P.wL_base_e h5 h8) (fun k hk => P.wL_sub hk) RmL hRmL
  have h0 := norm_remL hs0 P.hsμ P.hμ1.le P.wL_le P.base.wL_le (fun k hk => P.wL_agree hk)
    (fun k h5 h8 => P.wL_base_e h5 h8) (fun k hk => P.wL_sub hk) Rm0 hRm0
  have hA : ‖(eval (vA z t u τ X Q ea eb) Rm - eval (vA z t u τ X 0 0 0) Rm) /
      t ^ (2 * (i + 1))‖ ≤ μ * s := by
    rw [norm_div, norm_pow, div_le_iff₀ (pow_pos (norm_pos_iff.mpr P.ht0) _)]
    calc ‖eval (vA z t u τ X Q ea eb) Rm - eval (vA z t u τ X 0 0 0) Rm‖ ≤
        ‖t‖ ^ (2 * (i + 1) + 1) * s := hRA
      _ = ‖t‖ * s * ‖t‖ ^ (2 * (i + 1)) := by ring
      _ ≤ μ * s * ‖t‖ ^ (2 * (i + 1)) := by
          apply mul_le_mul_of_nonneg_right _ (pow_nonneg (norm_nonneg _) _)
          exact mul_le_mul_of_nonneg_right P.ht hs0
  have key : Eqn z i t u τ X Q ea eb eR - (τ * X4⁻¹ * kb +
      eval (wL z t u τ X Q ea eb eR) ((keepL r).filter fun t => edeg t.1 == 1)) =
      (Eqn z i t u τ X 0 0 0 0 - τ * X4⁻¹ * kb) +
        (eval (wL z t u τ X Q ea eb eR) (r.filter fun t => !fk t) -
          eval (wL z t u τ X 0 0 0 0) (r.filter fun t => !fk t)) +
        (eval (wL z t u τ X Q ea eb eR) RmL - eval (wL z t u τ X 0 0 0 0) RmL) -
        (eval (wL z t u τ X Q ea eb eR) Rm0 - eval (wL z t u τ X 0 0 0 0) Rm0) +
        (eval (vA z t u τ X Q ea eb) Rm - eval (vA z t u τ X 0 0 0) Rm) /
          t ^ (2 * (i + 1)) := by
    rw [eEqA, eEqB, ← hdiff]
    ring
  rw [key]
  exact nle_add' (nle_sub' (nle_add' (nle_add' hEb hdrop) hL) h0) hA

end Place

end NahmDR.FP
