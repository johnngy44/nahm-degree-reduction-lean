# Generate NahmDR/R2b.lean from the built texts of Pair23, Lemma238, Thm231 with a refined exact case.
# usage: python3 mk_r2b.py <repo>/NahmDR/ <output file>
# The texts of the proofs are taken from the three Lean files (read as text).
import os, sys
R=os.path.join(sys.argv[1],'')
HERE=os.path.dirname(os.path.abspath(__file__))
def lines(f): return open(R+f,encoding='utf-8').read().split('\n')
P=lines('Pair23.lean'); L=lines('Lemma238.lean'); T=lines('Thm231.lean')
def blk(src,a,b): return '\n'.join(src[a-1:b])
def rep(s,old,new,count=1):
    n=s.count(old)
    assert n==count, (n,count,old[:80])
    return s.replace(old,new)

# ---- S1_core'
s1=blk(P,267,313)
assert s1.startswith('theorem S1_core ')
s1=rep(s1,'theorem S1_core ',"theorem S1_core' ")
s1=rep(s1,"(‖X - X'‖ < 1 ∧ ‖Y - Y'‖ < 1) ∨ Y + 1 + X = 0 := by","(‖X - X'‖ < 1 ∧ ‖Y - Y'‖ < 1) ∨ (Y + 1 + X = 0 ∧ b = a) := by")
s1=rep(s1,"""  · right
    by_contra hO0
    obtain ⟨e1, e2, e3, e4⟩ := hp
""","""  · right
    obtain ⟨e1, e2, e3, e4⟩ := hp
    have hθ00 : θ ≠ 0 := left_ne_zero_of_mul_eq_one hθB
    have hba : b = a := sub_eq_zero.mp ((mul_eq_zero.mp e4).resolve_left hθ00)
    refine ⟨?_, hba⟩
    by_contra hO0
""")

# ---- sum_pair23'
sp=blk(P,438,583)
assert sp.startswith('theorem sum_pair23 ')
sp=rep(sp,'theorem sum_pair23 ',"theorem sum_pair23' ")
sp=rep(sp,"(‖X - X'‖ < 1 ∧ ‖Y - Y'‖ < 1) ∨ Y + 1 + X = 0 := by","(‖X - X'‖ < 1 ∧ ‖Y - Y'‖ < 1) ∨ (Y + 1 + X = 0 ∧ (b = a ∨ b = a - 1)) := by")
sp=rep(sp,"""      exact S1_core (mem_fibsS1 hfa) qa qb qd qC qr qθ ia ca hβ hθ hθB s1' s2' s3' su P P'
        (hΩ P) (hΩ P')
""","""      rcases S1_core' (mem_fibsS1 hfa) qa qb qd qC qr qθ ia ca hβ hθ hθB s1' s2' s3' su P P'
        (hΩ P) (hΩ P') with hag | ⟨hex, hba⟩
      · exact Or.inl hag
      · exact Or.inr ⟨hex, Or.inl hba⟩
""")
sp=rep(sp,"      rcases S1_core (mem_fibsS1 (Nat.mod_lt (8 - f.a) (by norm_num))) (isRat_one.sub qa)","      rcases S1_core' (mem_fibsS1 (Nat.mod_lt (8 - f.a) (by norm_num))) (isRat_one.sub qa)")
sp=rep(sp,"s3J suJ (placeJ P) (placeJ P') (hΩJ P) (hΩJ P') with ⟨hXX, hYY⟩ | hex","s3J suJ (placeJ P) (placeJ P') (hΩJ P) (hΩJ P') with ⟨hXX, hYY⟩ | ⟨hex, hba⟩")
sp=rep(sp,"""      · right
        linear_combination -hex""","""      · right
        refine ⟨by linear_combination -hex, Or.inr ?_⟩
        linear_combination -hba""")

# ---- curve_pair'
cp=blk(L,87,110)
assert cp.startswith('theorem curve_pair ')
cp=rep(cp,'theorem curve_pair ',"theorem curve_pair' ")
cp=rep(cp,"(‖X - X'‖ < 1 ∧ ‖Y - Y'‖ < 1) ∨ ExactCurve a b d X Y := by","(‖X - X'‖ < 1 ∧ ‖Y - Y'‖ < 1) ∨ ExactCurve' a b d X Y := by")
cp=rep(cp,"""  · rcases sum_pair23 hon hcv (eq_of_beq hu) hfa qa qb qd qC qr qθ ca cb cd hθB cv cr hβ hθ hB
      hC P P' with hag | hex
    · exact Or.inl hag
    · exact Or.inr (Or.inl hex)""","""  · rcases sum_pair23' hon hcv (eq_of_beq hu) hfa qa qb qd qC qr qθ ca cb cd hθB cv cr hβ hθ hB
      hC P P' with hag | ⟨hex, hmat⟩
    · exact Or.inl hag
    · refine Or.inr (Or.inl ⟨hex, ?_⟩)
      rcases hmat with hmat | hmat
      · exact Or.inl hmat
      · exact Or.inr (Or.inl hmat)""")

# ---- place_pair23'
pp=blk(L,115,224)
assert pp.startswith('theorem place_pair23 ')
pp=rep(pp,'theorem place_pair23 ',"theorem place_pair23' ")
pp=rep(pp,"(‖X - X'‖ < 1 ∧ ‖Y - Y'‖ < 1) ∨ ExactCurve a b d X Y := by","(‖X - X'‖ < 1 ∧ ‖Y - Y'‖ < 1) ∨ ExactCurve' a b d X Y := by")
pp=rep(pp,"      · exact curve_pair hone ha0 qa qb qd qC qr qθ ca cb cd hθB cv cr hβ hθ le_rfl hBC P P'","      · exact curve_pair' hone ha0 qa qb qd qC qr qθ ca cb cd hθB cv cr hβ hθ le_rfl hBC P P'")
pp=rep(pp,"        rcases curve_pair hex1.2 hd0 qd qb qa qB qr qθ cd cb ca hθC hu cr hβ hθ le_rfl hlt.le","        rcases curve_pair' hex1.2 hd0 qd qb qa qB qr qθ cd cb ca hθC hu cr hβ hθ le_rfl hlt.le")
pp=rep(pp,"        · exact Or.inr (exact_swap hex)","        · exact Or.inr (exact_swap' hex)")
assert 'curve_pair ' not in pp and 'ExactCurve ' not in pp and 'exact_swap ' not in pp

# ---- exact_pair'
ep=blk(L,233,293)
assert ep.startswith('theorem exact_pair ')
ep=rep(ep,'theorem exact_pair ',"theorem exact_pair' ")
ep=rep(ep,"""    (hΔ : aq * dq - bq ^ 2 ≠ -1) (hxy : x * y ≠ 1) (hdual : (1 - x) * (1 - y) ≠ 1)
    (hhalf : x + y = 1 → bq = 1 - aq → dq = aq → x = 1 / 2 ∧ y = 1 / 2)
    (σ σ' : K →ₐ[ℚ] PadicAlgCl 7)
    (hex : ExactCurve (aq : C7) (bq : C7) (dq : C7) (emb σ (x / (1 - x)))""","""    (hsum : x * y = 1 → (bq = aq ∨ bq = aq - 1 ∨ bq = dq ∨ bq = dq - 1) → False)
    (hdual : (1 - x) * (1 - y) ≠ 1) (hΔ : x + y = 1 → aq * dq - bq ^ 2 ≠ -1)
    (hhalf : x + y = 1 → bq = 1 - aq → dq = aq → x = 1 / 2 ∧ y = 1 / 2)
    (σ σ' : K →ₐ[ℚ] PadicAlgCl 7)
    (hex : ExactCurve' (aq : C7) (bq : C7) (dq : C7) (emb σ (x / (1 - x)))""")
ep=rep(ep,"  unfold ExactCurve at hex\n  rcases hex with h | h | ⟨h, h2⟩","  unfold ExactCurve' at hex\n  rcases hex with ⟨h, hmat⟩ | h | ⟨h, h2⟩")
ep=rep(ep,"    exact hxy (by linear_combination e3)","""    refine hsum (by linear_combination e3) ?_
    rcases hmat with hmat | hmat | hmat | hmat
    · exact Or.inl (by exact_mod_cast hmat)
    · exact Or.inr (Or.inl (by exact_mod_cast hmat))
    · exact Or.inr (Or.inr (Or.inl (by exact_mod_cast hmat)))
    · exact Or.inr (Or.inr (Or.inr (by exact_mod_cast hmat)))""")
ep=rep(ep,"      apply hΔ\n","      apply hΔ hs\n")

# ---- det_unit_embeddings_le_one23'
du=blk(L,304,330)
assert du.startswith('theorem det_unit_embeddings_le_one23 ')
du=rep(du,'theorem det_unit_embeddings_le_one23 ',"theorem det_unit_embeddings_le_one23' ")
HOLD="""    (hΔ : aq * dq - bq ^ 2 ≠ -1) (hxy : x * y ≠ 1) (hdual : (1 - x) * (1 - y) ≠ 1)
    (hhalf : x + y = 1 → bq = 1 - aq → dq = aq → x = 1 / 2 ∧ y = 1 / 2)"""
HNEW="""    (hsum : x * y = 1 → (bq = aq ∨ bq = aq - 1 ∨ bq = dq ∨ bq = dq - 1) → False)
    (hdual : (1 - x) * (1 - y) ≠ 1) (hΔ : x + y = 1 → aq * dq - bq ^ 2 ≠ -1)
    (hhalf : x + y = 1 → bq = 1 - aq → dq = aq → x = 1 / 2 ∧ y = 1 / 2)"""
du=rep(du,HOLD,HNEW)
du=rep(du,"  rcases place_pair23 (isRat_rat aq)","  rcases place_pair23' (isRat_rat aq)")
du=rep(du,"  · exact exact_pair aq bq dq hx1 hy1 hΔ hxy hdual hhalf σ σ' hex","  · exact exact_pair' aq bq dq hx1 hy1 hsum hdual hΔ hhalf σ σ' hex")

# ---- embeddings_core23'
ec=blk(T,64,168)
assert ec.startswith('theorem embeddings_core23 ')
ec=rep(ec,'theorem embeddings_core23 ',"theorem embeddings_core23' ")
ec=rep(ec,HOLD,HNEW)
ec=rep(ec,"""  have hle := Lemma238.det_unit_embeddings_le_one23 hm aq bq dq Bq Cq rq haq hbq hdq ha0 hb0
    hd0 ca cb cd hM hpole hgen hx1 hy1 E1 E2 hl1 hl hΔ hxy hdual hhalf""","""  have hle := det_unit_embeddings_le_one23' hm aq bq dq Bq Cq rq haq hbq hdq ha0 hb0
    hd0 ca cb cd hM hpole hgen hx1 hy1 E1 E2 hl1 hl hsum hdual hΔ hhalf""")

# ---- finrank_le_four23'
ff=blk(T,178,237)
assert ff.startswith('theorem finrank_le_four23 ')
ff=rep(ff,'theorem finrank_le_four23 ',"theorem finrank_le_four23' ")
ff=rep(ff,HOLD,HNEW)
ff=rep(ff,"""  exact embeddings_core23 hm aq bq dq Bq Cq rq haq hbq hdq ha0 hb0 hd0 ca cb cd hM hpole hgen
    hx1 hy1 E1 E2 hDK hl1 hl hΔ hxy hdual hhalf hcxK hcyK hU (Thm221.unit_prod_emb gX)""","""  exact embeddings_core23' hm aq bq dq Bq Cq rq haq hbq hdq ha0 hb0 hd0 ca cb cd hM hpole hgen
    hx1 hy1 E1 E2 hDK hl1 hl hsum hdual hΔ hhalf hcxK hcyK hU (Thm221.unit_prod_emb gX)""")

HEAD=open(os.path.join(HERE,'r2b_head.txt'),encoding='utf-8').read()
MID1=open(os.path.join(HERE,'r2b_mid1.txt'),encoding='utf-8').read()
MID2=open(os.path.join(HERE,'r2b_mid2.txt'),encoding='utf-8').read()
TAIL=open(os.path.join(HERE,'r2b_tail.txt'),encoding='utf-8').read()
out=HEAD
out+="/-- **Two places of the family `S₁`** (`Pair23.S1_core`), with the matrix relation `b = a` of the\nexact case. -/\n"+s1+"\n\n"
out+="/-- **Two places of a curve fibre of the sum family** (`Pair23.sum_pair23`), with the matrix\nrelation of the exact case: `b = a` (`S₁`) or `b = a - 1` (`S₂ = J(S₁)`). -/\n"+sp+"\n\n"
out+=MID1
out+="/-- **Two places of a curve fibre with direction `(1 : v)`** (`Lemma238.curve_pair`). -/\n"+cp+"\n\n"
out+="/-- **Any two determinant-unit places have the same residues of `X` and `Y`**, unless the first\none lies on the curve of an exact finite family (`Lemma238.place_pair23`). -/\n"+pp+"\n\n"
out+="/-! ## Over embeddings -/\n\nvariable {K : Type*} [Field K] [CharZero K]\n\n"
out+="/-- **A place on an exact curve** (`Lemma238.exact_pair`). The sum curve is excluded when the\nmatrix is not on the exact sum families, the dual-sum curve always, the product curve with\n`ad - b² = -1` when `x + y = 1` excludes it. -/\n"+ep+"\n\n"
out+="variable [FiniteDimensional ℚ K]\n\n"
out+="/-- **Lemma 23.8** (`Lemma238.det_unit_embeddings_le_one23`) with the weaker hypotheses on the\nexact curves. -/\n"+du+"\n\n"
out+=MID2
out+="set_option maxHeartbeats 1000000 in\n/-- **Theorem 23.1 from the statements about embeddings** (`Thm231.embeddings_core23`). -/\n"+ec+"\n\n"
out+="set_option maxHeartbeats 1000000 in\n/-- **Theorem 23.1** (`Thm231.finrank_le_four23`) with the weaker hypotheses on the exact\ncurves. -/\n"+ff+"\n\n"
out+=TAIL
open(sys.argv[2],'w',encoding='utf-8').write(out)
print('written',len(out.split('\n')),'lines')
