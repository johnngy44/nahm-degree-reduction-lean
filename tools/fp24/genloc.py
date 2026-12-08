src = open("/home/claude/nahm_degree_reduction_lean/NahmDR/BP24Loc.lean", encoding="utf-8").read()
body = src.split("namespace NahmDR.BP\n")[1].split("end NahmDR.BP")[0]
pre, place = body.split("namespace Place\n")
# ---------- custom preamble (Eqn, data, linE lemmas) ----------
PRE = r'''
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

'''
# ---------- the Place part: textual adaptation ----------
P = place
def rep(a, b, cnt=None):
    global P
    n = P.count(a)
    assert n >= 1 and (cnt is None or n == cnt), (a, n)
    P = P.replace(a, b)
# base_eval, i = 0 branch
rep("""    have e : baseE z 0 = baseE0 z := rfl
    rw [e, baseE0, eval_sub, hb]
    try rw [if_pos rfl]
    try simp only [if_true]
    try simp only [↓reduceIte]
    simp only [eval_mul, eval_pow, eval_xZ, eval_sub, eval_ellZ, eval_sRs]
    rw [hw]""",
"""    have e : baseEF z 0 = baseE0F z := rfl
    rw [e, baseE0F, eval_sub, hb]
    try rw [if_pos rfl]
    try simp only [if_true]
    try simp only [↓reduceIte]
    simp only [eval_mul, eval_pow, eval_xZ, eval_sub, eval_ellZ, eval_cZ]
    have h12 : algebraMap ℚ C7 (1 / 2) = 1 / 2 := by simp
    rw [hw, h12]""", 1)
rep("  · have e : baseE z i = baseP z (i + 1) := by unfold baseE; rw [if_neg h0]",
    "  · have e : baseEF z i = basePF z (i + 1) := by unfold baseEF; rw [if_neg h0]", 1)
rep("eval (wB z t u τ X) (baseE z i) =\n      X ^ (4 * (i + 1)) * t ^ (2 * (i + 1)) * Eqn z i t u τ X 0 0 0 0",
    "eval (wB z t u τ X) (baseEF z i) =\n      X ^ (4 * (i + 1)) * t ^ (2 * (i + 1)) * Eqn z i t u τ X 0 0 0 0", 1)
rep("have hb := val_baseP hj P.chartZ hD", "have hb := val_basePF hj P.chartZ hD", 1)
# local_approx statement
rep("""/-- **The local approximation at a place of a boundary pair.** -/
theorem local_approx {i : ℕ} (hi : i ≤ 3) (hz : z = 0 ∨ z = 1) :
    ‖Eqn z i t u τ X Q ea eb eR - (u * τ * (X ^ (4 * (i + 1)))⁻¹ *
        eval (wB z t u τ X) (kbar (i + 1) (baseE z i)) +
      eval (wL z t u τ X Q ea eb eR) (linE z i (KA (i + 1))).1)‖ ≤ μ * s := by""",
"""/-- **The local approximation at a place of a flat pair.** -/
theorem local_approx {i : ℕ} (hi : i ≤ 3) (hz : z ∈ [1, 2, 3, 4, 5]) :
    ‖Eqn z i t u τ X Q ea eb eR - (τ * (X ^ (4 * (i + 1)))⁻¹ *
        eval (wB z t u τ X) (kbarF (i + 1) (baseEF z i)) +
      eval (wL z t u τ X Q ea eb eR) (linEF z i (KA (i + 1))).1)‖ ≤ μ * s := by""", 1)
rep("have hlin := val_linK z (KA (i + 1)) w", "have hlin := val_linKF z (KA (i + 1)) w", 1)
rep("eval (w n) sR * w n 0 ^ 3 * (eval (w n) (sDel z) * eval (w n) (sDel z) *\n        eval (w n) (sDel z))",
    "eval (w n) sRF * w n 0 ^ 3 * (eval (w n) (sDelF z) * eval (w n) (sDelF z) *\n        eval (w n) (sDelF z))", 2)
rep("(if i = 0 then eval (w n) (e0x z).1 else 0)", "(if i = 0 then eval (w n) (e0xF z).1 else 0)", 1)
rep("obtain ⟨⟨Rm0, hR0, e0⟩, -⟩ := val_e0x z w", "obtain ⟨⟨Rm0, hR0, e0⟩, -⟩ := val_e0xF z w", 1)
rep("""  have hrint : intOK (linPre z i (KA (i + 1))) = true := by
    by_cases h0 : i = 0
    · exact (hE0 h0).2
    · unfold linPre; rw [if_neg h0]; exact hLint""",
"""  have hrint : intOK (linPreF z i (KA (i + 1))).1 = true := by
    by_cases h0 : i = 0
    · exact (hE0 h0).2
    · rw [linPre_fst _ h0]; exact hLint""", 1)
rep("set r := linPre z i (KA (i + 1)) with hr", "set r := (linPreF z i (KA (i + 1))).1 with hr", 1)
rep("""  have hbn := norm_base_sub (w := wB z t u τ X) (ν := μ) (baseE z i) hbok hbint P.wB_le P.ht
    P.hu P.hτ P.hμ1.le""",
"""  have hbn := norm_base_subF (w := wB z t u τ X) (ν := μ) (baseEF z i) hbok hbint P.wB_le P.ht
    P.hu P.hτ P.hμ1.le""", 1)
rep("set kb := eval (wB z t u τ X) (kbar (i + 1) (baseE z i)) with hkb",
    "set kb := eval (wB z t u τ X) (kbarF (i + 1) (baseEF z i)) with hkb", 1)
rep("""  have hEb : ‖Eqn z i t u τ X 0 0 0 0 - u * τ * X4⁻¹ * kb‖ ≤ μ * s := by
    have e : Eqn z i t u τ X 0 0 0 0 - u * τ * X4⁻¹ * kb =
        (eval (wB z t u τ X) (baseE z i) - t ^ (2 * (i + 1)) * u * τ * kb) /
          (X4 * t ^ (2 * (i + 1))) := by""",
"""  have hEb : ‖Eqn z i t u τ X 0 0 0 0 - τ * X4⁻¹ * kb‖ ≤ μ * s := by
    have e : Eqn z i t u τ X 0 0 0 0 - τ * X4⁻¹ * kb =
        (eval (wB z t u τ X) (baseEF z i) - t ^ (2 * (i + 1)) * τ * kb) /
          (X4 * t ^ (2 * (i + 1))) := by""", 1)
rep("""    have e0 : wB z t u τ X 0 = t := rfl
    have e1 : wB z t u τ X 1 = u := rfl
    have e2 : wB z t u τ X 2 = τ := rfl
    rw [e0, e1, e2] at hb'
    have htp : 0 < ‖t‖ ^ (2 * (i + 1)) := pow_pos (norm_pos_iff.mpr P.ht0) _
    rw [div_le_iff₀ htp]
    calc ‖eval (wB z t u τ X) (baseE z i) - t ^ (2 * (i + 1)) * u * τ * kb‖ ≤
        ‖t‖ ^ (2 * (i + 1)) * ‖u‖ * ‖τ‖ * μ := hb'
      _ = ‖t‖ ^ (2 * (i + 1)) * (‖u * τ‖ * μ) := by rw [norm_mul]; ring
      _ ≤ ‖t‖ ^ (2 * (i + 1)) * (s * μ) := by
          apply mul_le_mul_of_nonneg_left _ htp.le
          exact mul_le_mul_of_nonneg_right P.huτ hμ0
      _ = μ * s * ‖t‖ ^ (2 * (i + 1)) := by ring""",
"""    have e0 : wB z t u τ X 0 = t := rfl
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
      _ = μ * s * ‖t‖ ^ (2 * (i + 1)) := by ring""", 1)
rep("""  have key : Eqn z i t u τ X Q ea eb eR - (u * τ * X4⁻¹ * kb +""",
    """  have key : Eqn z i t u τ X Q ea eb eR - (τ * X4⁻¹ * kb +""", 1)
rep("""      (Eqn z i t u τ X 0 0 0 0 - u * τ * X4⁻¹ * kb) +""", """      (Eqn z i t u τ X 0 0 0 0 - τ * X4⁻¹ * kb) +""", 1)
for bad in ["baseE z", "baseP z", "kbar (", "linPre z", "linK z", "linE z", "e0x z", "sDel z", " sR ", "u * τ", "huτ", "norm_base_sub ", "eval_sRs", "z = 0 ∨"]:
    assert bad not in P, bad
head = '''import NahmDR.BP24Loc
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
'''
out = head + PRE + "namespace Place\n" + P + "end NahmDR.FP\n"
open("FP24Loc.lean", "w", encoding="utf-8").write(out)
L = out.split("\n"); print(len(L), max(len(l) for l in L))
