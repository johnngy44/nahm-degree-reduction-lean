# Generate NahmDR/RowNegT2.lean: the rows E1b.neg->n.tpole without the hypothesis 0 < y at the real place.
# usage: python3 mk_rownegt2.py <repo>/NahmDR/ <output file>
# The text of the proof is taken from NahmDR/RowNegT.lean (read as text).
import os, sys
R=os.path.join(sys.argv[1],'')
HERE=os.path.dirname(os.path.abspath(__file__))
L=open(R+'RowNegT.lean',encoding='utf-8').read().split('\n')
def blk(a,b): return '\n'.join(L[a-1:b])
def rep(s,old,new,count=1):
    n=s.count(old); assert n==count,(n,count,old[:70]); return s.replace(old,new)
i0=[i for i,l in enumerate(L) if l.startswith('theorem finrank_le_four_neg_tpole ')][0]+1
i1=[i for i,l in enumerate(L) if l.startswith('end NahmDR.RowNeg')][0]   # 0-based index of the end line
th=blk(i0,i1-1).rstrip('\n')
th=rep(th,'theorem finrank_le_four_neg_tpole ',"theorem finrank_le_four_neg_tpole' ")
th=rep(th,"    (ρ : K →+* ℝ) (hρx : 0 < ρ x ∧ ρ x < 1) (hρy : 0 < ρ y ∧ ρ y < 1) :","    (ρ : K →+* ℝ) (hρx : 0 < ρ x ∧ ρ x < 1) :")
old="""      have hr := congrArg ρ h1
      rw [map_mul, map_sub, map_sub, map_one] at hr
      nlinarith [mul_pos hρx.1 (sub_pos.mpr hρy.2), hρy.1]"""
new="""      have hr : (1 - ρ y) * (1 - ρ x) = 1 := by
        have h := congrArg ρ h1
        rw [map_mul, map_sub, map_sub, map_one] at h
        exact h
      have E1r : (1 - ρ x) ^ (2 * N) * ρ y ^ (2 * M) = ρ x ^ (2 * N) := by
        have e := congrArg ρ E1
        simpa only [map_mul, map_pow, map_sub, map_one] using e
      have E2r : (1 - ρ y) ^ (2 * N * d) * ρ x ^ (2 * M * d) = ρ y ^ (2 * n * N) := by
        have e := congrArg ρ E2
        simpa only [map_mul, map_pow, map_sub, map_one, map_zpow₀] using e
      have hNM : N ≠ M := by
        intro h
        have h7 : 7 ∣ N := by
          rw [hN]
          exact Dvd.dvd.mul_right (dvd_pow_self 7 (by omega)) N0
        rw [h] at h7
        exact (Nat.Prime.coprime_iff_not_dvd Nat.prime_seven).mp hM7 h7
      exact real_dual_false hdpos hNM hρx.1 hρx.2 hr E1r E2r"""
th=rep(th,old,new)
assert 'hρy' not in th
head=open(os.path.join(HERE,'rownegt2_head.txt'),encoding='utf-8').read()
out=head+th+"\n\nend NahmDR.RowNeg\n"
open(sys.argv[2],'w',encoding='utf-8').write(out)
print('written',len(out.split('\n')))
