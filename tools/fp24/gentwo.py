"""FP24Two.lean from BP24Two.lean (two places, flat pairs)."""
import sys, re
repo = sys.argv[1]
src = open(repo + "/NahmDR/BP24Two.lean", encoding="utf-8").read()
sec = src.split("section Two\n")[1].split("end Two")[0]
P = sec
def rep(a, b, cnt=None):
    global P
    n = P.count(a)
    assert n >= 1 and (cnt is None or n == cnt), (a, n)
    P = P.replace(a, b)
# xy_sub_one is generic: use the one of BP24Two
a = P.index("theorem xy_sub_one")
b = P.index("theorem invQ_sub")
P = P[:a] + P[b:]
rep("(hz : z = 0 ∨ z = 1)", "(hz : z ∈ [1, 2, 3, 4, 5])", 3)
# Gb
rep("""  Eqn z i t u τ X 0 0 0 0 - u * τ * (X ^ (4 * (i + 1)))⁻¹ *
    eval (wB z t u τ X) (kbar (i + 1) (baseE z i))""",
"""  Eqn z i t u τ X 0 0 0 0 - τ * (X ^ (4 * (i + 1)))⁻¹ *
    eval (wB z t u τ X) (kbarF (i + 1) (baseEF z i))""", 1)
# Gb_eq
rep("restK (i + 1) (baseE z i)", "restKF (i + 1) (baseEF z i)")
rep("have hs := base_split (wB z t u τ X) (i + 1) (baseE z i)",
    "have hs := base_splitF (wB z t u τ X) (i + 1) (baseEF z i)", 1)
rep("""  have e0 : wB z t u τ X 0 = t := rfl
  have e1 : wB z t u τ X 1 = u := rfl
  have e2 : wB z t u τ X 2 = τ := rfl
  rw [e0, e1, e2] at hs""",
"""  have e0 : wB z t u τ X 0 = t := rfl
  have e2 : wB z t u τ X 2 = τ := rfl
  rw [e0, e2] at hs""", 1)
# Gb_two
rep("‖t‖ ^ (2 * (i + 1)) * ‖u‖ * ‖τ‖ * μ", "‖t‖ ^ (2 * (i + 1)) * ‖τ‖ * μ")
rep("norm_rest_le (w := wB z t u τ X') (baseE z i)", "norm_rest_leF (w := wB z t u τ X') (baseEF z i)", 1)
rep("norm_rest_sub (w := wB z t u τ X') (w' := wB z t u τ X) (baseE z i)",
    "norm_rest_subF (w := wB z t u τ X') (w' := wB z t u τ X) (baseEF z i)", 1)
rep("""  have huτ : ‖u‖ * ‖τ‖ ≤ s := by
    rw [← norm_mul]
    exact P.huτ
  have hcom : ‖t‖ ^ (2 * (i + 1)) * ‖τ‖ * μ * rh ≤ μ * (s * rh) * ‖t‖ ^ (2 * (i + 1)) := by
    have h := mul_le_mul_of_nonneg_left huτ
      (mul_nonneg (mul_nonneg htp.le P.hμ0) hrh)
    calc ‖t‖ ^ (2 * (i + 1)) * ‖τ‖ * μ * rh =
          ‖t‖ ^ (2 * (i + 1)) * μ * rh * (‖u‖ * ‖τ‖) := by ring
      _ ≤ ‖t‖ ^ (2 * (i + 1)) * μ * rh * s := h""",
"""  have hcom : ‖t‖ ^ (2 * (i + 1)) * ‖τ‖ * μ * rh ≤ μ * (s * rh) * ‖t‖ ^ (2 * (i + 1)) := by
    have h := mul_le_mul_of_nonneg_left P.hτs
      (mul_nonneg (mul_nonneg htp.le P.hμ0) hrh)
    calc ‖t‖ ^ (2 * (i + 1)) * ‖τ‖ * μ * rh =
          ‖t‖ ^ (2 * (i + 1)) * μ * rh * ‖τ‖ := by ring
      _ ≤ ‖t‖ ^ (2 * (i + 1)) * μ * rh * s := h""", 1)
# two_point
rep("u * τ * (X' ^ (4 * (i + 1)))⁻¹", "τ * (X' ^ (4 * (i + 1)))⁻¹", 2)
rep("u * τ * (X ^ (4 * (i + 1)))⁻¹", "τ * (X ^ (4 * (i + 1)))⁻¹", 2)
rep("kbar (i + 1) (baseE z i)", "kbarF (i + 1) (baseEF z i)", 4)
rep("(linE z i (KA (i + 1))).1", "(linEF z i (KA (i + 1))).1", 2)
left = re.findall(r"\b(ellL|bpL|sDel|sR|e0x|linPre|linE|linK|baseE|kbar|restK|selK|base_split|norm_rest_le|norm_rest_sub|huτ)\b|‖u‖ \* ‖τ‖|u \* τ", P)
assert not left, left
CUSTOM = open(sys.argv[3], encoding="utf-8").read()
open(sys.argv[2], "w", encoding="utf-8").write(CUSTOM + "section Two\n" + P + "end Two\n\nend NahmDR.FP\n")
