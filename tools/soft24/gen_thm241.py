FACES={'A':[0],'B':[1],'C':[2],'D':[3],'E':[4],'AB':[0,1],'AE':[0,4],'BC':[1,2],'CD':[2,3],'CE':[2,4],'DE':[3,4],'CDE':[2,3,4],'ABCE':[0,1,2,4]}
ORDER=['A','B','C','D','E','AB','AE','BC','CD','CE','DE','CDE','ABCE']
BASE=[0,1,2,3,4,0,0,1,2,2,3,2,0]
for n,b in zip(ORDER,BASE): assert FACES[n][0]==b
def W(j): return [(2*j,0,0,j+1),(j-1,j+1,j+1,0),(0,2*j,2,0),(0,2*j+2,0,0),(0,2*j,0,1)]
def expr(v):
    parts=[]
    for c,n in zip(v,'KMSP'):
        if c==0: continue
        parts.append(n if c==1 else '%d * %s'%(c,n))
    return ' + '.join(parts)
lem=[]; names=[]
for j in (2,3,4):
    for i,v in enumerate(W(j)):
        nm='wv_%d_%d'%(j,i); names.append(nm)
        lem.append(f'''theorem {nm} : Wt K M S P ((vtxS {j}).getD {i} (0, 0, 0, 0)) = {expr(v)} := by
  show Wt K M S P ({v[0]}, {v[1]}, {v[2]}, {v[3]}) = _
  simp only [Wt]
  first | (push_cast; ring) | push_cast | norm_num
''')
WV=', '.join(names)
x2=[expr(v) for v in W(2)]
def leaf(S):
    if not S: return ['rcases hatt with h | h | h | h | h <;> linarith']
    nm=[n for n,v in FACES.items() if v==S]
    if not nm: return ['exfalso', 'linarith']
    n=nm[0]; f=ORDER.index(n)
    hF='(hFx.elim Or.inl fun hc => by exfalso; linarith)' if (0 in S or 1 in S) else '(Or.inr (by decide))'
    hZ='(hZx.elim Or.inl fun hc => by exfalso; linarith)' if (1 in S or 2 in S) else '(Or.inr (by decide))'
    fv='[' + ', '.join(map(str,S)) + ']'
    return [f'-- face {n}',
            f'refine face_close Cx (faceOK_of {f} (by norm_num)) hbd',
            f'  {hF}',
            f'  {hZ} ?_ hs',
            'intro j hj i hi',
            'simp only [List.mem_cons, List.mem_nil_iff, or_false] at hj',
            'rcases hj with rfl | rfl | rfl <;> interval_cases i <;>',
            f'  simp only [show faceV {f} = {fv} from rfl, show faceB {f} = {S[0]} from rfl, {WV}] <;>',
            '  simp <;> linarith']
def tree(i,S,ind):
    pad='  '*ind
    if i==5: return [pad+l for l in leaf(S)]
    out=[pad+f'rcases e{i} with e{i} | e{i}']
    out.append(pad+'· '+('\n'.join(tree(i+1,S+[i],ind+1))).lstrip())
    out.append(pad+'· '+('\n'.join(tree(i+1,S,ind+1))).lstrip())
    return out
T='\n'.join(tree(0,[],1))
hdr=open('thm241_head.lean').read()
mid=f'''
/-! ## The vertex weights -/

section Wts

variable {{K M S P : ℝ}}

{chr(10).join(lem)}
end Wts

/-! ## The case analysis -/

/-- The lightest of five reals. -/
theorem min5 (x0 x1 x2 x3 x4 : ℝ) : ∃ m : ℝ, m ≤ x0 ∧ m ≤ x1 ∧ m ≤ x2 ∧ m ≤ x3 ∧ m ≤ x4 ∧
    (m = x0 ∨ m = x1 ∨ m = x2 ∨ m = x3 ∨ m = x4) := by
  refine ⟨min (min (min (min x0 x1) x2) x3) x4, by simp [min_le_iff], by simp [min_le_iff],
    by simp [min_le_iff], by simp [min_le_iff], by simp [min_le_iff], ?_⟩
  rcases min_choice (min (min (min x0 x1) x2) x3) x4 with h | h <;> rw [h]
  · rcases min_choice (min (min x0 x1) x2) x3 with h | h <;> rw [h]
    · rcases min_choice (min x0 x1) x2 with h | h <;> rw [h]
      · rcases min_choice x0 x1 with h | h <;> rw [h] <;> simp
      · simp
    · simp
  · simp

set_option maxHeartbeats 40000000 in
/-- **The lightest vertices of `P₂` form one of the thirteen faces, and no face can lead.** The
set of lightest vertices of `P₂` is a face (the other subsets are excluded by the weights); it is
also the set of lightest vertices of `P₃` and `P₄`; a face containing `A` or `B` forces
`‖F‖ = e^{{-K}}` unless `M ≤ K` excludes it, and a face containing `B` or `C` forces
`‖Z‖ = e^{{-S}}` unless `M < S` excludes it. -/
theorem cases_false {{F D Z pz h V : C7}} {{K M S P : ℝ}} (Cx : WtCtx F D Z pz h V K M S P)
    (hbd : ∀ j ∈ [2, 3, 4], bdOK j = true ∧ bdIntOK j = true)
    (hs : ∀ j ∈ [2, 3, 4], ∀ w0 : ℝ, (∀ i < 5, w0 ≤ Wt K M S P ((vtxS j).getD i (0, 0, 0, 0))) →
      ‖((bdFull j).map (bdVal F D Z pz h V)).sum‖ < Real.exp (-w0))
    (hFx : ‖F‖ = Real.exp (-K) ∨ M ≤ K) (hZx : ‖Z‖ = Real.exp (-S) ∨ M < S) : False := by
  have hK := Cx.hK
  have hM := Cx.hM
  have hS := Cx.hS
  have hP := Cx.hP
  obtain ⟨mn, l0, l1, l2, l3, l4, hatt⟩ :=
    min5 ({x2[0]}) ({x2[1]}) ({x2[2]}) ({x2[3]}) ({x2[4]})
  have e0 := l0.eq_or_lt
  have e1 := l1.eq_or_lt
  have e2 := l2.eq_or_lt
  have e3 := l3.eq_or_lt
  have e4 := l4.eq_or_lt
  clear l0 l1 l2 l3 l4
{T}
'''
tail=open('thm241_tail.lean').read()
open('lean/Thm241.lean','w').write(hdr+mid+tail)
print(len((hdr+mid+tail).splitlines()))
