"""FP24Log.lean: the variant of End24b.norm_G for a flat place, and the handwritten log step."""
import sys
repo = sys.argv[1]
src = open(repo + "/NahmDR/End24b.lean", encoding="utf-8").read()
a = src.index("/-- The linear term of the second identity: `‖G - 1‖ = ‖σ‖ ‖w‖`. -/")
b = src.index("/-! ## The unit `x^{E'}` -/")
P = src[a:b]
def rep(x, y, cnt=1):
    global P
    n = P.count(x)
    assert n == cnt, (x, n)
    P = P.replace(x, y)
rep("/-- The linear term of the second identity: `‖G - 1‖ = ‖σ‖ ‖w‖`. -/",
    "/-- The linear term of the second identity, `‖G - 1‖ = ‖σ‖ ‖w‖`, whenever `‖σ‖ < ‖w‖` (the\nproof of `norm_G`, which is the case `7⁻¹ < ‖w‖² `, `‖w‖ < 1`). -/")
rep("theorem norm_G (D", "theorem norm_G_flat (D")
rep("""    (hN : (N1 : C7) = (N2 : C7) * (zq : C7)) (hw : ‖x / (1 - x) - (zq : C7)‖ < 1)
    (hw2 : 7⁻¹ < ‖x / (1 - x) - (zq : C7)‖ ^ 2) :""",
"""    (hN : (N1 : C7) = (N2 : C7) * (zq : C7))
    (hw : ‖x + y - 1‖ < ‖x / (1 - x) - (zq : C7)‖) :""")
rep("""  rw [← hz] at hN hw hw2 ⊢
  rw [← hw'] at hw hw2 ⊢
  rw [← hσ]
""", """  rw [← hz] at hN hw ⊢
  rw [← hw'] at hw ⊢
  rw [← hσ] at hw ⊢
""")
rep("""  have hw7 : 7⁻¹ < ‖w‖ := lt_of_sq (norm_nonneg w) hw hw2
  have hσw : ‖σ‖ < ‖w‖ := lt_trans nσ7 hw7
""", """  have hσw : ‖σ‖ < ‖w‖ := hw
""")
assert "hw2" not in P and "hw7" not in P
HEAD = open(sys.argv[3], encoding="utf-8").read()
TAIL = open(sys.argv[4], encoding="utf-8").read()
open(sys.argv[2], "w", encoding="utf-8").write(HEAD + P + TAIL)
