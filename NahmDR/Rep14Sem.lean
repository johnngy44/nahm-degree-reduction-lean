import NahmDR.Rep14Defs
import NahmDR.Rep14Chk
import NahmDR.Mix14
import NahmDR.Loc14
import NahmDR.Cap23
import NahmDR.Asm23b
import NahmDR.DU14
import NahmDR.DU14Sem
import NahmDR.Unit22
import NahmDR.Int14
import NahmDR.Ctr14
import NahmDR.SemTr14
import NahmDR.Thm163Move

/-!
# Row U1.repeated.int: the bound at a fibre of a representative (Section 14)

"A complete classification of modular Nahm sums of rank two" (arXiv:2611.12868), Propositions 14.11,
14.12 and 14.15. At a fibre of a representative `(a₀, b₀, d₀)` of the repeated-root stratum
passing the census `Rep14.repOK`, the points `(x, y)` of the embeddings of a field `K` (the
`PtFacts` of `Asm22`, distinct, with norms `±1` of `X, 1 + X, Y, 1 + Y`) number at most four.

* The points with a small determinant lie over the critical point `(critX, critY)` of `Cap23`
  (`cen_res`: `Loc14.R_small`, `Loc14.q_small`, `Cap23.crit_gen` over `κ₇`) and number at most
  `capZ` (`cen_card`: `Cap23.soft_cap`).
* The points with a unit determinant lie on the leaves of `Elim14.solve` or of
  `DU14.refine4` (`DU14.point_facts`); on a leaf with `m` linear they are the rational point
  (`rat_point`), on the quadratic leaf of a mixed fibre they are `xr ± xi θ` with `θ² = -340`
  (`quad_point`).
* `rep_count` is the count in `κ₇` (the norm tests of `leavesOK`); four centre points and a
  point of the quadratic leaf contradict `Mix14.mix_false` (`rep_card`).
-/

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace NahmDR.Rep14

open FPoly BPoly Elim14 Kap14 DU14 NahmDR.Strassmann NahmDR.FlatExtra NahmDR.Mod14 NahmDR.Asm22

/-! ## Evaluations -/

section Eval

variable {K : Type*} [CommRing K] (φ : ZMod 7 →+* K)

theorem ev1_phi (c : ZMod 7) : ∀ p : FP, ev1 φ (φ c) p = φ (fev p c)
  | [] => by simp [fev]
  | a :: l => by
    have e : fev (a :: l) c = a + c * fev l c := rfl
    rw [ev1_cons, ev1_phi c l, e, map_add, map_mul]

theorem ev1_fcompL (x : K) (U : FP) : ∀ p : FP, ev1 φ x (fcompL p U) = ev1 φ (ev1 φ x U) p
  | [] => by simp [fcompL]
  | c :: l => by
    simp only [fcompL, ev1_fadd, ev1_fmul, ev1_fcompL x U l, ev1_cons, ev1_nil, mul_zero,
      add_zero]

theorem ev1_bcompL (x : K) (U V : FP) :
    ∀ G : BP, ev1 φ x (bcompL G U V) = ev2 φ (ev1 φ x U) (ev1 φ x V) G
  | [] => by simp [bcompL]
  | g :: l => by
    simp only [bcompL, ev1_fadd, ev1_fmul, ev1_fcompL, ev1_bcompL x U V l, ev2_cons]

end Eval

/-! ## Small facts -/

theorem list2 {α : Type*} : ∀ (l : List α), l.length = 2 → ∃ a b, l = [a, b]
  | [a, b], _ => ⟨a, b, rfl⟩
  | [], h => by rw [List.length_nil] at h; omega
  | [_], h => by rw [List.length_cons, List.length_nil] at h; omega
  | _ :: _ :: _ :: t, h => by rw [List.length_cons, List.length_cons, List.length_cons] at h; omega

theorem list3 {α : Type*} : ∀ (l : List α), l.length = 3 → ∃ a b c, l = [a, b, c]
  | [a, b, c], _ => ⟨a, b, c, rfl⟩
  | [], h => by rw [List.length_nil] at h; omega
  | [_], h => by rw [List.length_cons, List.length_nil] at h; omega
  | [_, _], h => by rw [List.length_cons, List.length_cons, List.length_nil] at h; omega
  | _ :: _ :: _ :: _ :: t, h => by
    rw [List.length_cons, List.length_cons, List.length_cons, List.length_cons] at h; omega

theorem rk_close2 {z : κ7} {c c' : C7} (h : RK z c) (h' : RK z c') : ‖c - c'‖ < 1 := by
  have h2 := h.sub h'
  rw [sub_self] at h2
  exact h2.eq_zero_iff.mp rfl

theorem pm1_of {z : ZMod 7} (h : φκ z = 1 ∨ φκ z = -1) : pm1 z = true := by
  have hφ : Function.Injective φκ := φκ.injective
  rcases h with h | h
  · have e : z = 1 := hφ (by rw [h, map_one])
    simp [pm1, e]
  · have e : z = -1 := hφ (by rw [h, map_neg, map_one])
    simp [pm1, e]

theorem prod_split {ι : Type*} [Fintype ι] [DecidableEq ι] (f : ι → κ7) (Cs : Finset ι) (u : κ7)
    (hc : ∀ i ∈ Cs, f i = u) : ∏ i, f i = u ^ Cs.card * ∏ i ∈ Csᶜ, f i := by
  rw [← Finset.prod_mul_prod_compl Cs f, Finset.prod_congr rfl hc, Finset.prod_const]

/-- The sign of a product whose factors have known residues. -/
theorem pm1_split {ι : Type*} [Fintype ι] [DecidableEq ι] (f : ι → κ7) (Cs : Finset ι)
    (u w : ZMod 7) (hc : ∀ i ∈ Cs, f i = φκ u) (hd : ∏ i ∈ Csᶜ, f i = φκ w)
    (hn : ∏ i, f i = 1 ∨ ∏ i, f i = -1) : pm1 (u ^ Cs.card * w) = true := by
  apply pm1_of
  rw [map_mul, map_pow, ← hd, ← prod_split f Cs (φκ u) hc]
  exact hn

theorem prod_const_res {ι : Type*} [Fintype ι] [DecidableEq ι] (f : ι → κ7) (Cs : Finset ι)
    (v : ZMod 7) (hd : ∀ i ∉ Cs, f i = φκ v) : ∏ i ∈ Csᶜ, f i = φκ (v ^ Csᶜ.card) := by
  rw [map_pow, Finset.prod_congr rfl (fun i hi => hd i (Finset.mem_compl.mp hi)),
    Finset.prod_const]

/-! ## The points of a leaf -/

/-- **The rational point** of a leaf with `m` and `G` linear. -/
theorem rat_point {p : FP × BP} (hlin : (btr p.2).length = 2) (h2 : (ftr p.1).length = 2)
    (hm1 : (ftr p.1).getD 1 0 ≠ 0) (hg1 : fev ((btr p.2).getD 1 []) (ratC p) ≠ 0)
    {x y : κ7} (h : OnLeaf φκ x y p) : x = φκ (ratC p) ∧ y = φκ (ratE p) := by
  obtain ⟨hx, hy⟩ := h
  rw [← ev1_ftr] at hx
  rw [← ev2_btr] at hy
  obtain ⟨m0, m1, hm⟩ := list2 _ h2
  obtain ⟨G0, G1, hG⟩ := list2 _ hlin
  have g0 : (ftr p.1).getD 0 0 = m0 := by rw [hm]; rfl
  have g1 : (ftr p.1).getD 1 0 = m1 := by rw [hm]; rfl
  have k0 : (btr p.2).getD 0 [] = G0 := by rw [hG]; rfl
  have k1 : (btr p.2).getD 1 [] = G1 := by rw [hG]; rfl
  rw [g1] at hm1
  rw [k1] at hg1
  -- `m₀ + m₁ x = 0`
  rw [hm, ev1_cons, ev1_cons, ev1_nil, mul_zero, add_zero] at hx
  have hc : ratC p * m1 = -m0 := by
    rw [ratC, g0, g1]
    simp only [neg_mul]
    rw [mul_assoc, inv_mul_cancel₀ hm1, mul_one]
  have ex : x = φκ (ratC p) := by
    have h1 : φκ m1 ≠ 0 := Sec16.T163.φκ_ne_zero hm1
    apply mul_right_cancel₀ h1
    rw [← map_mul, hc, map_neg]
    linear_combination hx
  refine ⟨ex, ?_⟩
  -- `G₀(x) + y G₁(x) = 0`
  rw [hG, ev2_cons, ev2_cons, ev2_nil, mul_zero, add_zero, ex, ev1_phi, ev1_phi] at hy
  have he : ratE p * fev G1 (ratC p) = -fev G0 (ratC p) := by
    rw [ratE, k0, k1]
    simp only [neg_mul]
    rw [mul_assoc, inv_mul_cancel₀ hg1, mul_one]
  have h1 : φκ (fev G1 (ratC p)) ≠ 0 := Sec16.T163.φκ_ne_zero hg1
  apply mul_right_cancel₀ h1
  rw [← map_mul, he, map_neg]
  linear_combination hy

/-- **The quadratic point** of a mixed fibre: `x = xr + xi (sθ)`, `y = yr + yi (sθ)` with
`s = ±1`, `θ² = -h₀`. -/
theorem quad_point {p : FP × BP} (hp : leafOK p = true) (hlin : (btr p.2).length = 2)
    {M : Mix14.MixE} (h3 : (ftr p.1).length = 3) (hm2 : (ftr p.1).getD 2 0 ≠ 0)
    (hm0 : (ftr p.1).getD 0 0 = (ftr p.1).getD 2 0 *
      ((M.Xr : ZMod 7) ^ 2 + (M.h0 : ZMod 7) * (M.Xi : ZMod 7) ^ 2))
    (hm1 : (ftr p.1).getD 1 0 = -(2 * (ftr p.1).getD 2 0 * (M.Xr : ZMod 7)))
    (hG : fzero (fmd (bcompL (btr p.2) [(M.Xr : ZMod 7), (M.Xi : ZMod 7)]
      [(M.Yr : ZMod 7), (M.Yi : ZMod 7)]) [(M.h0 : ZMod 7), 0, 1]) = true)
    {θ : κ7} (hθ : θ * θ = -φκ (M.h0 : ZMod 7)) {x y : κ7} (h : OnLeaf φκ x y p) :
    ∃ s : κ7, (s = 1 ∨ s = -1) ∧ x = φκ (M.Xr : ZMod 7) + φκ (M.Xi : ZMod 7) * (s * θ) ∧
      y = φκ (M.Yr : ZMod 7) + φκ (M.Yi : ZMod 7) * (s * θ) := by
  obtain ⟨hx, hy⟩ := h
  -- `y` is determined by `x` on the leaf
  have key : ∀ t : κ7, t * t = -φκ (M.h0 : ZMod 7) →
      x = φκ (M.Xr : ZMod 7) + φκ (M.Xi : ZMod 7) * t →
      y = φκ (M.Yr : ZMod 7) + φκ (M.Yi : ZMod 7) * t := by
    intro t ht hxt
    have e1 : ev1 φκ t [(M.h0 : ZMod 7), 0, 1] = 0 := by
      simp only [ev1_cons, ev1_nil, map_zero, map_one, mul_zero, add_zero, zero_add, mul_one]
      linear_combination ht
    have e2 := ev1_zero_of_fmd φκ t hG e1
    rw [ev1_bcompL] at e2
    have eU : ev1 φκ t [(M.Xr : ZMod 7), (M.Xi : ZMod 7)] = x := by
      simp only [ev1_cons, ev1_nil, mul_zero, add_zero]
      rw [hxt]
      ring
    have eV : ev1 φκ t [(M.Yr : ZMod 7), (M.Yi : ZMod 7)] =
        φκ (M.Yr : ZMod 7) + φκ (M.Yi : ZMod 7) * t := by
      simp only [ev1_cons, ev1_nil, mul_zero, add_zero]
      ring
    rw [eU, eV, ev2_btr] at e2
    exact U1S.onLeaf_lin φκ hp hlin ⟨hx, hy⟩ ⟨hx, e2⟩
  -- the two roots of `m`
  have hx' := hx
  rw [← ev1_ftr] at hx'
  obtain ⟨m0, m1, m2, hm⟩ := list3 _ h3
  have g0 : (ftr p.1).getD 0 0 = m0 := by rw [hm]; rfl
  have g1 : (ftr p.1).getD 1 0 = m1 := by rw [hm]; rfl
  have g2 : (ftr p.1).getD 2 0 = m2 := by rw [hm]; rfl
  rw [g0, g2] at hm0
  rw [g1, g2] at hm1
  rw [g2] at hm2
  rw [hm, ev1_cons, ev1_cons, ev1_cons, ev1_nil, mul_zero, add_zero, hm0, hm1] at hx'
  simp only [map_mul, map_add, map_pow, map_neg, map_ofNat] at hx'
  have hfac : φκ m2 * ((x - (φκ (M.Xr : ZMod 7) + φκ (M.Xi : ZMod 7) * (1 * θ))) *
      (x - (φκ (M.Xr : ZMod 7) + φκ (M.Xi : ZMod 7) * (-1 * θ)))) = 0 := by
    linear_combination hx' + (-(φκ m2 * φκ (M.Xi : ZMod 7) ^ 2)) * hθ
  have hc2 : φκ m2 ≠ 0 := Sec16.T163.φκ_ne_zero hm2
  rcases mul_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_left hc2) with h1 | h1
  · refine ⟨1, Or.inl rfl, sub_eq_zero.mp h1, key _ (by linear_combination hθ) ?_⟩
    linear_combination h1
  · refine ⟨-1, Or.inr rfl, sub_eq_zero.mp h1, key _ (by linear_combination hθ) ?_⟩
    linear_combination h1

/-! ## The count in `κ₇` -/

/-- **The count at a fibre** (residues in `κ₇`): the centre points `Cs` at the critical point, at
most `capZ` of them, the other points distinct on the leaves `L` with `leavesOK`, and the four
norms `±1`. Either there are at most four points, or the fibre is mixed with four centre points
and a point of the quadratic leaf. -/
theorem rep_count {ι : Type*} [Fintype ι] [DecidableEq ι] {a0 b0 d0 B0 C0 : ZMod 7}
    {L : List (FP × BP)} (hL : leavesOK a0 b0 d0 B0 C0 L = true) {θ : κ7}
    (hθ : θ * θ = -φκ ((340 : ℕ) : ZMod 7)) (Xb Yb : ι → κ7) (Cs : Finset ι)
    (hcen : ∀ i ∈ Cs, Xb i = φκ (Cap23.critX a0 b0 d0) ∧ Yb i = φκ (Cap23.critY a0 b0 d0))
    (hdu : ∀ i ∉ Cs, ∃ p ∈ L, OnLeaf φκ (Xb i) (Yb i) p)
    (hinj : ∀ i j, i ∉ Cs → j ∉ Cs → Xb i = Xb j → Yb i = Yb j → i = j)
    (hcap : Cs.card ≤ Cap23.capZ a0 b0 d0)
    (nX : ∏ i, Xb i = 1 ∨ ∏ i, Xb i = -1) (nX1 : ∏ i, (1 + Xb i) = 1 ∨ ∏ i, (1 + Xb i) = -1)
    (nY : ∏ i, Yb i = 1 ∨ ∏ i, Yb i = -1) (nY1 : ∏ i, (1 + Yb i) = 1 ∨ ∏ i, (1 + Yb i) = -1) :
    Fintype.card ι ≤ 4 ∨ ∃ M ∈ Mix14.mixEnts, mixAt a0 b0 d0 B0 C0 M = true ∧ 4 ≤ Cs.card ∧
      ∃ i, i ∉ Cs ∧ ∃ s : κ7, (s = 1 ∨ s = -1) ∧
        Xb i = φκ (M.Xr : ZMod 7) + φκ (M.Xi : ZMod 7) * (s * θ) ∧
        Yb i = φκ (M.Yr : ZMod 7) + φκ (M.Yi : ZMod 7) * (s * θ) := by
  classical
  have hcard : Cs.card + Csᶜ.card = Fintype.card ι := Finset.card_add_card_compl Cs
  have hnc : Cs.card ∈ List.range (Cap23.capZ a0 b0 d0 + 1) := List.mem_range.mpr (by omega)
  -- the centre letters
  have c1 : ∀ i ∈ Cs, Xb i = φκ (Cap23.critX a0 b0 d0) := fun i hi => (hcen i hi).1
  have c2 : ∀ i ∈ Cs, 1 + Xb i = φκ (1 + Cap23.critX a0 b0 d0) := fun i hi => by
    rw [(hcen i hi).1, map_add, map_one]
  have c3 : ∀ i ∈ Cs, Yb i = φκ (Cap23.critY a0 b0 d0) := fun i hi => (hcen i hi).2
  have c4 : ∀ i ∈ Cs, 1 + Yb i = φκ (1 + Cap23.critY a0 b0 d0) := fun i hi => by
    rw [(hcen i hi).2, map_add, map_one]
  -- only centre points: the test `cenChk`
  have only_cen : Csᶜ = ∅ →
      cenChk (Cap23.capZ a0 b0 d0) (Cap23.critX a0 b0 d0) (Cap23.critY a0 b0 d0) = true →
      Fintype.card ι ≤ 4 := by
    intro hc0 hm
    have e1 : ∀ f : ι → κ7, ∏ i ∈ Csᶜ, f i = φκ 1 := fun f => by
      rw [hc0, Finset.prod_empty, map_one]
    have p1 := pm1_split Xb Cs _ 1 c1 (e1 _) nX
    have p2 := pm1_split (fun i => 1 + Xb i) Cs _ 1 c2 (e1 _) nX1
    have p3 := pm1_split Yb Cs _ 1 c3 (e1 _) nY
    have p4 := pm1_split (fun i => 1 + Yb i) Cs _ 1 c4 (e1 _) nY1
    rw [mul_one] at p1 p2 p3 p4
    unfold cenChk at hm
    have h := List.all_eq_true.mp hm _ hnc
    simp only [p1, p2, p3, p4, Bool.and_self, Bool.not_true, Bool.or_false,
      decide_eq_true_eq] at h
    have h0 : Csᶜ.card = 0 := by rw [hc0, Finset.card_empty]
    omega
  -- the leaves
  unfold leavesOK at hL
  rw [Bool.and_eq_true] at hL
  obtain ⟨hall, hm⟩ := hL
  have hall' : ∀ p ∈ L, leafOK p = true ∧ (btr p.2).length ≤ 2 := by
    intro p hp
    have h := List.all_eq_true.mp hall p hp
    simpa only [Bool.and_eq_true, decide_eq_true_eq] using h
  have hlive : ∀ i ∉ Cs, ∃ p ∈ L.filter U1S.linLeaf, OnLeaf φκ (Xb i) (Yb i) p := by
    intro i hi
    obtain ⟨p, hp, hon⟩ := hdu i hi
    obtain ⟨hok, hle⟩ := hall' p hp
    refine ⟨p, List.mem_filter.mpr ⟨hp, ?_⟩, hon⟩
    have h2 : 2 ≤ (btr p.2).length := by
      by_contra hlt
      exact U1S.not_onLeaf_const φκ hok (by omega) hon
    simp only [U1S.linLeaf, decide_eq_true_eq]
    omega
  generalize hF : L.filter U1S.linLeaf = F at hm hlive
  rcases F with _ | ⟨p, _ | ⟨q, F'⟩⟩
  · -- no leaf linear in `Y`: only centre points
    simp only at hm
    left
    refine only_cen (Finset.subset_empty.mp fun i hi => ?_) hm
    obtain ⟨p, hp, -⟩ := hlive i (Finset.mem_compl.mp hi)
    simp at hp
  · -- one leaf linear in `Y`
    simp only at hm
    have hpF : p ∈ L.filter U1S.linLeaf := by
      rw [hF]
      exact List.mem_singleton_self p
    obtain ⟨hpL, hplin⟩ := List.mem_filter.mp hpF
    have hlin : (btr p.2).length = 2 := by
      simpa only [U1S.linLeaf, decide_eq_true_eq] using hplin
    obtain ⟨hok, -⟩ := hall' p hpL
    have hon : ∀ i ∉ Cs, OnLeaf φκ (Xb i) (Yb i) p := by
      intro i hi
      obtain ⟨q, hq, hq'⟩ := hlive i hi
      rw [List.mem_singleton] at hq
      subst hq
      exact hq'
    unfold liveOK at hm
    split_ifs at hm with h2
    · -- `m` linear: the rational point
      unfold ratLeaf at hm
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hm
      obtain ⟨⟨hm1, hg1⟩, hr⟩ := hm
      have hpt : ∀ i ∉ Cs, Xb i = φκ (ratC p) ∧ Yb i = φκ (ratE p) := fun i hi =>
        rat_point hlin h2 hm1 hg1 (hon i hi)
      have hnd : Csᶜ.card ≤ 1 := by
        refine Finset.card_le_one.mpr fun i hi j hj => ?_
        have hi' := Finset.mem_compl.mp hi
        have hj' := Finset.mem_compl.mp hj
        exact hinj i j hi' hj' ((hpt i hi').1.trans (hpt j hj').1.symm)
          ((hpt i hi').2.trans (hpt j hj').2.symm)
      have d1 : ∀ i ∉ Cs, Xb i = φκ (ratC p) := fun i hi => (hpt i hi).1
      have d2 : ∀ i ∉ Cs, 1 + Xb i = φκ (1 + ratC p) := fun i hi => by
        rw [(hpt i hi).1, map_add, map_one]
      have d3 : ∀ i ∉ Cs, Yb i = φκ (ratE p) := fun i hi => (hpt i hi).2
      have d4 : ∀ i ∉ Cs, 1 + Yb i = φκ (1 + ratE p) := fun i hi => by
        rw [(hpt i hi).2, map_add, map_one]
      have p1 := pm1_split Xb Cs _ _ c1 (prod_const_res Xb Cs _ d1) nX
      have p2 := pm1_split (fun i => 1 + Xb i) Cs _ _ c2
        (prod_const_res (fun i => 1 + Xb i) Cs _ d2) nX1
      have p3 := pm1_split Yb Cs _ _ c3 (prod_const_res Yb Cs _ d3) nY
      have p4 := pm1_split (fun i => 1 + Yb i) Cs _ _ c4
        (prod_const_res (fun i => 1 + Yb i) Cs _ d4) nY1
      unfold ratChk at hr
      have h := List.all_eq_true.mp hr _ hnc
      have h' := List.all_eq_true.mp h _ (List.mem_range.mpr (by omega : Csᶜ.card < 2))
      simp only [p1, p2, p3, p4, Bool.and_self, Bool.not_true, Bool.or_false,
        decide_eq_true_eq] at h'
      left
      omega
    · -- `m` quadratic: the mixed fibres
      obtain ⟨M, hM, hMq⟩ := List.any_eq_true.mp hm
      rw [Bool.and_eq_true] at hMq
      obtain ⟨hat, hq⟩ := hMq
      unfold quadM at hq
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hq
      obtain ⟨⟨⟨⟨⟨⟨⟨⟨h340, h10⟩, h3⟩, hm2⟩, hm0⟩, hm1⟩, hG⟩, hcc⟩, hnd2⟩ := hq
      have hθM : θ * θ = -φκ (M.h0 : ZMod 7) := by rw [h340]; exact hθ
      have hqp : ∀ i ∉ Cs, ∃ s : κ7, (s = 1 ∨ s = -1) ∧
          Xb i = φκ (M.Xr : ZMod 7) + φκ (M.Xi : ZMod 7) * (s * θ) ∧
          Yb i = φκ (M.Yr : ZMod 7) + φκ (M.Yi : ZMod 7) * (s * θ) := fun i hi =>
        quad_point hok hlin h3 hm2 hm0 hm1 hG hθM (hon i hi)
      -- `X` separates the points
      have hXinj : ∀ i j, i ∉ Cs → j ∉ Cs → Xb i = Xb j → i = j := by
        intro i j hi hj e
        have h2' : OnLeaf φκ (Xb i) (Yb j) p := by
          rw [e]
          exact hon j hj
        exact hinj i j hi hj e (U1S.onLeaf_lin φκ hok hlin (hon i hi) h2')
      have hnd : Csᶜ.card ≤ 2 := by
        have himg : Csᶜ.image Xb ⊆ {φκ (M.Xr : ZMod 7) + φκ (M.Xi : ZMod 7) * (1 * θ),
            φκ (M.Xr : ZMod 7) + φκ (M.Xi : ZMod 7) * (-1 * θ)} := by
          intro z hz
          obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hz
          obtain ⟨s, hs, hxs, -⟩ := hqp i (Finset.mem_compl.mp hi)
          rcases hs with rfl | rfl
          · rw [hxs]
            exact Finset.mem_insert_self _ _
          · rw [hxs]
            exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
        have hinjOn : Set.InjOn Xb (Csᶜ : Finset ι) := fun i hi j hj e =>
          hXinj i j (Finset.mem_compl.mp (Finset.mem_coe.mp hi))
            (Finset.mem_compl.mp (Finset.mem_coe.mp hj)) e
        rw [← Finset.card_image_of_injOn hinjOn]
        exact (Finset.card_le_card himg).trans Finset.card_le_two
      rcases Nat.lt_or_ge Csᶜ.card 1 with h0 | h1
      · -- no unit point
        left
        exact only_cen (Finset.card_eq_zero.mp (by omega)) hcc
      · rcases Nat.lt_or_ge Cs.card 4 with hc | hc
        · rcases Nat.lt_or_ge Csᶜ.card 2 with hd1 | hd2
          · left
            omega
          · -- two unit points: the norm of `X`
            have hd2' : Csᶜ.card = 2 := by omega
            obtain ⟨i, j, hij, hIJ⟩ := Finset.card_eq_two.mp hd2'
            have hi : i ∉ Cs := Finset.mem_compl.mp (by rw [hIJ]; exact Finset.mem_insert_self _ _)
            have hj : j ∉ Cs := Finset.mem_compl.mp (by
              rw [hIJ]
              exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
            have hprod : ∏ k ∈ Csᶜ, Xb k =
                φκ ((M.Xr : ZMod 7) ^ 2 + (M.h0 : ZMod 7) * (M.Xi : ZMod 7) ^ 2) := by
              rw [hIJ, Finset.prod_pair hij]
              obtain ⟨s, hs, hxs, -⟩ := hqp i hi
              obtain ⟨s', hs', hxs', -⟩ := hqp j hj
              have hne : Xb i ≠ Xb j := fun e => hij (hXinj i j hi hj e)
              rw [hxs, hxs'] at hne ⊢
              simp only [map_add, map_mul, map_pow]
              rcases hs with rfl | rfl <;> rcases hs' with rfl | rfl
              · exact absurd rfl hne
              · linear_combination (-(φκ (M.Xi : ZMod 7) ^ 2)) * hθM
              · linear_combination (-(φκ (M.Xi : ZMod 7) ^ 2)) * hθM
              · exact absurd rfl hne
            have p1 := pm1_split Xb Cs _ _ c1 hprod nX
            have h := List.all_eq_true.mp hnd2 _ hnc
            simp only [p1, Bool.not_true, Bool.false_or, Bool.or_eq_true,
              decide_eq_true_eq] at h
            left
            omega
        · -- four centre points and a unit point
          right
          obtain ⟨i, hi⟩ : ∃ i, i ∈ Csᶜ := Finset.card_pos.mp (by omega)
          exact ⟨M, hM, hat, hc, i, Finset.mem_compl.mp hi, hqp i (Finset.mem_compl.mp hi)⟩
  · -- two leaves linear in `Y`: excluded by the census
    simp at hm

/-! ## The centre -/

/-- **A centre point** (small determinant) lies over the critical point. -/
theorem cen_res {a b d B C r : C7} {m : ℕ} {α β δ : ℤ} {a0 b0 d0 : ℕ} (ca : ‖a - a0‖ < 1)
    (cb : ‖b - b0‖ < 1) (cd : ‖d - d0‖ < 1) (iB : ‖B‖ ≤ 1) (iC : ‖C‖ ≤ 1)
    (hbz : (b0 : ZMod 7) ≠ 0) (hcap : Cap23.capChk a0 b0 d0 = true)
    {x y X Y : C7} (P : PtFacts a b d B C r m α β δ x y X Y) (hD : ‖hessDet a b d X Y‖ ≠ 1) :
    RK (φκ (Cap23.critX (a0 : ZMod 7) (b0 : ZMod 7) (d0 : ZMod 7))) X ∧
      RK (φκ (Cap23.critY (a0 : ZMod 7) (b0 : ZMod 7) (d0 : ZMod 7))) Y := by
  have ra := RK.digit ca
  have rb := RK.digit cb
  have rd := RK.digit cd
  have ia := ra.norm_le
  have ib := rb.norm_le
  have id := rd.norm_le
  have rX := RK_res P.uX.le
  have rY := RK_res P.uY.le
  -- `D` is small
  have rD : RK ((φκ (a0 : ZMod 7) + res X) * (φκ (d0 : ZMod 7) + res Y) - φκ (b0 : ZMod 7) ^ 2)
      (hessDet a b d X Y) := ((ra.add rX).mul (rd.add rY)).sub (rb.pow 2)
  have hDs : ‖hessDet a b d X Y‖ < 1 := lt_of_le_of_ne rD.norm_le hD
  have hD0 := sub_eq_zero.mp (rD.eq_zero_iff.mpr hDs)
  -- `q(h)` is small
  obtain ⟨iR, iA, iJ⟩ := Int14.int_vals ia ib id iB iC P.uX.le P.uY.le
  have hR := Loc14.R_small ia ib id iB iC P.uX.le P.uY.le P.hD0 hDs
    (Psi_zero (P.hl 2 (by decide))) iR iA iJ
  have hq := Loc14.q_small ia ib id iB iC (ra.add rX).norm_le hDs hR
  have hq0 := (Loc14.RK_qcub ra rb rd (ra.add rX)).eq_zero_iff.mpr hq
  -- the letters
  have uX : res X ≠ 0 := rX.ne_zero P.uX
  have uX1 : 1 + res X ≠ 0 := (RK.one.add rX).ne_zero P.uX1
  have uY : res Y ≠ 0 := rY.ne_zero P.uY
  have uY1 : 1 + res Y ≠ 0 := (RK.one.add rY).ne_zero P.uY1
  obtain ⟨hs, hok, hcz⟩ := Asm23.capChk_facts hcap
  obtain ⟨hcrit, hz⟩ := Cap23.crit_gen φκ φκ.injective hs hok hbz rfl hD0 hq0 uX uX1 uY uY1
  obtain ⟨hz0, -, -⟩ := hcz hcrit
  constructor
  · have e : res X = φκ (Cap23.critX (a0 : ZMod 7) (b0 : ZMod 7) (d0 : ZMod 7)) := by
      rw [Cap23.critX, map_sub, ← hz]
      ring
    rw [← e]
    exact rX
  · have hz6 : Cap23.critZ (a0 : ZMod 7) (b0 : ZMod 7) (d0 : ZMod 7) ^ 6 = 1 :=
      ZMod.pow_card_sub_one_eq_one hz0
    have h6 : φκ (Cap23.critZ (a0 : ZMod 7) (b0 : ZMod 7) (d0 : ZMod 7)) ^ 6 = 1 := by
      rw [← map_pow, hz6, map_one]
    have e : res Y = φκ (Cap23.critY (a0 : ZMod 7) (b0 : ZMod 7) (d0 : ZMod 7)) := by
      rw [Asm23.critY_eq, map_sub, map_mul, map_pow, map_pow]
      rw [hz] at hD0
      linear_combination φκ (Cap23.critZ (a0 : ZMod 7) (b0 : ZMod 7) (d0 : ZMod 7)) ^ 5 * hD0 -
        (φκ (d0 : ZMod 7) + res Y) * h6
    rw [← e]
    exact rY

theorem RK_Pg (n : ℕ) {za zb zd zX zY : κ7} {a b d X Y : C7} (ra : RK za a) (rb : RK zb b)
    (rd : RK zd d) (rX : RK zX X) (rY : RK zY Y) :
    RK (Cap23.Pg n za zb zd zX zY) (Cap23.Pg n a b d X Y) := by
  obtain ⟨oa, rfl, rfl⟩ := ra
  obtain ⟨ob, rfl, rfl⟩ := rb
  obtain ⟨od, rfl, rfl⟩ := rd
  obtain ⟨oX, rfl, rfl⟩ := rX
  obtain ⟨oY, rfl, rfl⟩ := rY
  exact ⟨Cap23.Pg n oa ob od oX oY, Cap23.map_Pg O7.subtype n oa ob od oX oY,
    Cap23.map_Pg πκ n oa ob od oX oY⟩

/-- **At most `capZ` centre points.** -/
theorem cen_card {ι : Type*} [Fintype ι] [DecidableEq ι] {m : ℕ} {α β δ : ℤ}
    (hm : Nat.Coprime 7 m) {a b d B C r : C7} (ha : a * m = α) (hb : b * m = β)
    (hd : d * m = δ) {a0 b0 d0 : ℕ} (ca : ‖a - a0‖ < 1) (cb : ‖b - b0‖ < 1) (cd : ‖d - d0‖ < 1)
    (hbz : (b0 : ZMod 7) ≠ 0) (hcap : Cap23.capChk a0 b0 d0 = true)
    (hcrit : Cap23.hasCritZ (a0 : ZMod 7) (b0 : ZMod 7) (d0 : ZMod 7) = true)
    (x y X Y : ι → C7) (hpt : ∀ i, PtFacts a b d B C r m α β δ (x i) (y i) (X i) (Y i))
    (hinj : ∀ i j, x i = x j → y i = y j → i = j) (Cs : Finset ι)
    (hres : ∀ i ∈ Cs, RK (φκ (Cap23.critX (a0 : ZMod 7) (b0 : ZMod 7) (d0 : ZMod 7))) (X i) ∧
      RK (φκ (Cap23.critY (a0 : ZMod 7) (b0 : ZMod 7) (d0 : ZMod 7))) (Y i)) :
    Cs.card ≤ Cap23.capZ (a0 : ZMod 7) (b0 : ZMod 7) (d0 : ZMod 7) := by
  classical
  rcases Cs.eq_empty_or_nonempty with h0 | ⟨i0, hi0⟩
  · rw [h0, Finset.card_empty]
    exact Nat.zero_le _
  have P0 := hpt i0
  have hinjOn : Set.InjOn (fun i => (x i, y i)) (Cs : Set ι) := fun i _ j _ e =>
    hinj i j (congrArg Prod.fst e) (congrArg Prod.snd e)
  rw [← Finset.card_image_of_injOn hinjOn]
  have rb := RK.digit cb
  have nb : ‖b‖ = 1 := Sec16.T163.rk_norm_one rb (Sec16.T163.φκ_ne_zero hbz)
  have hβ : ‖(β : C7)‖ = 1 := by
    rw [← hb, norm_mul, nb, one_mul, Branch7.C7.norm_natCast_eq_one hm]
  obtain ⟨hs, hok, hcz⟩ := Asm23.capChk_facts hcap
  obtain ⟨-, -, hP⟩ := hcz hcrit
  refine Cap23.soft_cap hm hβ ha hb hd _ (x i0) (y i0)
    (Finset.mem_image_of_mem (fun i => (x i, y i)) hi0) ?_
    P0.hXx P0.hYy (Asm23.capZ_pos _ _ _) ?_
  · intro p hp
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hp
    have P := hpt i
    have nXX : ‖X i - X i0‖ < 1 := rk_close2 (hres i hi).1 (hres i0 hi0).1
    have nYY : ‖Y i - Y i0‖ < 1 := rk_close2 (hres i hi).2 (hres i0 hi0).2
    have dx : x i - x i0 = (X i - X i0) * (1 - x i0) * (1 - x i) := by
      linear_combination (-(1 - x i0)) * P.hXx + (1 - x i) * P0.hXx
    have dy : y i - y i0 = (Y i - Y i0) * (1 - y i0) * (1 - y i) := by
      linear_combination (-(1 - y i0)) * P.hYy + (1 - y i) * P0.hYy
    refine ⟨P.ux, P.u1x, P.uy, P.u1y, P.E1, P.E2, ?_, ?_⟩
    · show ‖x i - x i0‖ < 1
      rw [dx, norm_mul, norm_mul, P0.u1x, P.u1x, mul_one, mul_one]
      exact nXX
    · show ‖y i - y i0‖ < 1
      rw [dy, norm_mul, norm_mul, P0.u1y, P.u1y, mul_one, mul_one]
      exact nYY
  · have r := RK_Pg (Cap23.capZ (a0 : ZMod 7) (b0 : ZMod 7) (d0 : ZMod 7)) (RK.digit ca)
      (RK.digit cb) (RK.digit cd) (hres i0 hi0).1 (hres i0 hi0).2
    rw [← Cap23.map_Pg φκ] at r
    exact Sec16.T163.rk_norm_one r (Sec16.T163.φκ_ne_zero hP)

/-! ## The centre of a mixed fibre -/

theorem x_close {X Xc x : C7} (hXx : X * (1 - x) = x) (n1X : ‖1 + X‖ = 1) (hc : ‖X - Xc‖ < 1) :
    ‖x - Xc * (1 + Xc)⁻¹‖ < 1 := by
  have n1Xc : ‖1 + Xc‖ = 1 :=
    Ctr14.unit_of_close n1X (by rw [show (1 + X) - (1 + Xc) = X - Xc by ring]; exact hc)
  have h0 : (1 + X) ≠ 0 := fun h => by rw [h, norm_zero] at n1X; exact zero_ne_one n1X
  have h0c : (1 + Xc) ≠ 0 := fun h => by rw [h, norm_zero] at n1Xc; exact zero_ne_one n1Xc
  have hu : (1 + X) * (1 + X)⁻¹ = 1 := mul_inv_cancel₀ h0
  have hv : (1 + Xc) * (1 + Xc)⁻¹ = 1 := mul_inv_cancel₀ h0c
  have hx : x = X * (1 + X)⁻¹ := by
    rw [eq_mul_inv_iff_mul_eq₀ h0]
    linear_combination (-1 : C7) * hXx
  have e : x - Xc * (1 + Xc)⁻¹ = (X - Xc) * ((1 + X)⁻¹ * (1 + Xc)⁻¹) := by
    rw [hx]
    linear_combination (-(X * (1 + X)⁻¹)) * hv + (Xc * (1 + Xc)⁻¹) * hu
  rw [e, norm_mul, norm_mul, norm_inv, norm_inv, n1X, n1Xc, inv_one, mul_one, mul_one]
  exact hc

/-- **A centre point of a mixed fibre** is close to `(xc H a, yc H b d)` when `H` is the
critical root. -/
theorem cen_close_mix {a b d : C7} {a0 b0 d0 H : ℕ} (ca : ‖a - a0‖ < 1) (cb : ‖b - b0‖ < 1)
    (cd : ‖d - d0‖ < 1)
    (hH : (H : ZMod 7) = Cap23.critZ (a0 : ZMod 7) (b0 : ZMod 7) (d0 : ZMod 7))
    (hz : Cap23.critZ (a0 : ZMod 7) (b0 : ZMod 7) (d0 : ZMod 7) ≠ 0)
    {x y X Y : C7} (hXx : X * (1 - x) = x) (hYy : Y * (1 - y) = y) (n1X : ‖1 + X‖ = 1)
    (n1Y : ‖1 + Y‖ = 1)
    (rX : RK (φκ (Cap23.critX (a0 : ZMod 7) (b0 : ZMod 7) (d0 : ZMod 7))) X)
    (rY : RK (φκ (Cap23.critY (a0 : ZMod 7) (b0 : ZMod 7) (d0 : ZMod 7))) Y) :
    ‖x - Brg14.xc H a‖ < 1 ∧ ‖y - Brg14.yc H b d‖ < 1 := by
  have ra := RK.digit ca
  have rb := RK.digit cb
  have rd := RK.digit cd
  have hH0 : (H : ZMod 7) ≠ 0 := hH ▸ hz
  have nH : ‖(H : C7)‖ = 1 := Sec16.T163.rk_norm_one (RK.φnat H) (Sec16.T163.φκ_ne_zero hH0)
  have rXc : RK (φκ (Cap23.critX (a0 : ZMod 7) (b0 : ZMod 7) (d0 : ZMod 7))) (Brg14.Xc H a) := by
    have h := (RK.φnat H).sub ra
    rw [← map_sub, hH] at h
    exact h
  have hH6 : (H : ZMod 7) ^ 6 = 1 := ZMod.pow_card_sub_one_eq_one hH0
  have h6 : φκ (H : ZMod 7) ^ 6 = 1 := by
    rw [← map_pow, hH6, map_one]
  have hinv : φκ (H : ZMod 7) ^ 5 = (φκ (H : ZMod 7))⁻¹ :=
    eq_inv_of_mul_eq_one_left (by rw [← pow_succ]; exact h6)
  have rYc : RK (φκ (Cap23.critY (a0 : ZMod 7) (b0 : ZMod 7) (d0 : ZMod 7)))
      (Brg14.Yc H b d) := by
    have hi := Sec16.T163.rk_inv (RK.φnat H) nH
    have h := ((rb.mul rb).mul hi).sub rd
    have e : φκ (b0 : ZMod 7) * φκ (b0 : ZMod 7) * (φκ (H : ZMod 7))⁻¹ - φκ (d0 : ZMod 7) =
        φκ (Cap23.critY (a0 : ZMod 7) (b0 : ZMod 7) (d0 : ZMod 7)) := by
      rw [← hinv, Asm23.critY_eq, ← hH, map_sub, map_mul, map_pow, map_pow]
      ring
    rw [e] at h
    exact h
  exact ⟨x_close hXx n1X (rk_close2 rX rXc), x_close hYy n1Y (rk_close2 rY rYc)⟩

/-! ## Digits -/

theorem qmod2_digit {q : ℚ} {a0 : ℕ} (ha0 : a0 < 7) (ca : ‖(q : C7) - (a0 : C7)‖ < 1) :
    Nat.Coprime 7 q.den ∧ (qmod 2 q).val % 7 = a0 := by
  have hq : Nat.Coprime 7 q.den := SemTr14.coprime_den_of_norm_le (RK.digit ca).norm_le
  refine ⟨hq, ?_⟩
  have h1 := Mix14.rat_close_digit hq (a := (qmod 2 q).val % 7) rfl
  have r1 : RK (φκ (((qmod 2 q).val % 7 : ℕ) : ZMod 7)) (q : C7) :=
    RK.digit (lt_of_le_of_lt h1 (by norm_num))
  have e := φκ.injective (Sec16.T163.rk_unique r1 (RK.digit ca))
  have e2 := congrArg ZMod.val e
  rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_mod, Nat.mod_eq_of_lt ha0] at e2
  exact e2

theorem nat_eq7 {u v : ℕ} (hu : u < 7) (hv : v < 7) (h : (u : ZMod 7) = (v : ZMod 7)) : u = v := by
  have e := congrArg ZMod.val h
  rwa [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt hu, Nat.mod_eq_of_lt hv] at e

/-! ## The fibre -/

/-- The leaves of `solve` at a fibre. -/
def fibS (a0 b0 d0 : ZMod 7) (B0 C0 r0 : ℕ) : List (FP × BP) :=
  solve (F1 (stage2 (B0 : ZMod 7) (C0 : ZMod 7) (stage1 a0 b0 d0 cR)) (Dbp a0 b0 d0) (r0 : ZMod 7))
    (F2 (stage2 (B0 : ZMod 7) (C0 : ZMod 7) (stage1 a0 b0 d0 cJ2))
      (stage2 (B0 : ZMod 7) (C0 : ZMod 7) (stage1 a0 b0 d0 cAG)) (Dbp a0 b0 d0) (r0 : ZMod 7))
    (F3 (stage2 (B0 : ZMod 7) (C0 : ZMod 7) (stage1 a0 b0 d0 cJ3))
      (stage2 (B0 : ZMod 7) (C0 : ZMod 7) (stage1 a0 b0 d0 cVG))
      (stage2 (B0 : ZMod 7) (C0 : ZMod 7) (stage1 a0 b0 d0 cAG)) (Dbp a0 b0 d0) (r0 : ZMod 7))
    (Dbp a0 b0 d0)

theorem rep_fib {a0 b0 d0 : ZMod 7} (h : repOK a0 b0 d0 = true) {B0 C0 r0 : ℕ} (hB : B0 < 7)
    (hC : C0 < 7) (hr : r0 < 7) :
    leavesOK a0 b0 d0 (B0 : ZMod 7) (C0 : ZMod 7) (fibS a0 b0 d0 B0 C0 r0) = true ∨
      leavesOK a0 b0 d0 (B0 : ZMod 7) (C0 : ZMod 7)
        (refine4 (vals4 a0 b0 d0 (B0 : ZMod 7) (C0 : ZMod 7)) (fibS a0 b0 d0 B0 C0 r0)) = true := by
  simp only [repOK, List.all_eq_true, List.mem_range] at h
  have h' := h B0 hB C0 hC r0 hr
  rw [Bool.or_eq_true] at h'
  exact h'

/-! ## The bound at a fibre of a representative -/

set_option maxHeartbeats 1600000 in
/-- **At most four points at a fibre of a representative** (Propositions 14.11, 14.12, 14.15). -/
theorem rep_card {ι : Type*} [Fintype ι] [DecidableEq ι] {m : ℕ} {α β δ : ℤ}
    (hm : Nat.Coprime 7 m) {aQ bQ dQ BQ CQ rQ : ℚ} (ha : (aQ : C7) * m = α)
    (hb : (bQ : C7) * m = β) (hd : (dQ : C7) * m = δ) {a0 b0 d0 B0 C0 r0 : ℕ} (ha0 : a0 < 7)
    (hb0 : b0 < 7) (hd0 : d0 < 7) (hB0 : B0 < 7) (hC0 : C0 < 7) (hr0 : r0 < 7)
    (ca : ‖(aQ : C7) - a0‖ < 1) (cb : ‖(bQ : C7) - b0‖ < 1) (cd : ‖(dQ : C7) - d0‖ < 1)
    (cB : ‖(BQ : C7) - B0‖ < 1) (cC : ‖(CQ : C7) - C0‖ < 1) (cr : ‖(rQ : C7) - r0‖ < 1)
    (hrep : repOK (a0 : ZMod 7) (b0 : ZMod 7) (d0 : ZMod 7) = true)
    (hcap : Cap23.capChk a0 b0 d0 = true)
    (hcrit : Cap23.hasCritZ (a0 : ZMod 7) (b0 : ZMod 7) (d0 : ZMod 7) = true)
    (hbz : (b0 : ZMod 7) ≠ 0)
    (x y X Y : ι → C7)
    (hpt : ∀ i, PtFacts (aQ : C7) (bQ : C7) (dQ : C7) (BQ : C7) (CQ : C7) (rQ : C7) m α β δ (x i)
      (y i) (X i) (Y i))
    (hinj : ∀ i j, x i = x j → y i = y j → i = j)
    (nX : ∏ i, X i = 1 ∨ ∏ i, X i = -1) (nX1 : ∏ i, (1 + X i) = 1 ∨ ∏ i, (1 + X i) = -1)
    (nY : ∏ i, Y i = 1 ∨ ∏ i, Y i = -1) (nY1 : ∏ i, (1 + Y i) = 1 ∨ ∏ i, (1 + Y i) = -1) :
    Fintype.card ι ≤ 4 := by
  classical
  -- `θ` with `θ² = -340`
  obtain ⟨κ, hκ⟩ := IsAlgClosed.exists_pow_nat_eq (-(340 : PadicAlgCl 7)) (by norm_num : 0 < 2)
  have hθ2 : Branch7.ιA κ * Branch7.ιA κ = -((340 : ℕ) : C7) := by
    rw [← map_mul, ← sq, hκ, map_neg, map_ofNat, Nat.cast_ofNat]
  have nθ : ‖Branch7.ιA κ‖ = 1 := by
    have h := congrArg norm hθ2
    rw [norm_mul, norm_neg, Branch7.C7.norm_natCast_eq_one (by decide : Nat.Coprime 7 340)] at h
    refine (mul_self_eq_one_iff.mp h).resolve_right fun h' => ?_
    have := norm_nonneg (Branch7.ιA κ)
    linarith
  obtain ⟨θO, hθOd⟩ : ∃ θO : O7, (θO : C7) = Branch7.ιA κ := ⟨⟨_, mem_O7.mpr nθ.le⟩, rfl⟩
  have hθO : θO * θO = -((340 : ℕ) : O7) := by
    apply Subtype.ext
    rw [MulMemClass.coe_mul, NegMemClass.coe_neg, Subring.coe_natCast, hθOd]
    exact hθ2
  obtain ⟨θ, hθd⟩ : ∃ θ : κ7, θ = πκ θO := ⟨_, rfl⟩
  have hθ : θ * θ = -φκ ((340 : ℕ) : ZMod 7) := by
    rw [hθd, ← map_mul, hθO, map_neg, map_natCast, map_natCast]
  -- the points
  have iB : ‖(BQ : C7)‖ ≤ 1 := (RK.digit cB).norm_le
  have iC : ‖(CQ : C7)‖ ≤ 1 := (RK.digit cC).norm_le
  have eX : ∀ i, x i / (1 - x i) = X i := fun i => by
    have h1x : (1 : C7) - x i ≠ 0 := fun h => by
      have := (hpt i).u1x
      rw [h, norm_zero] at this
      exact zero_ne_one this
    exact ((eq_div_iff h1x).mpr (hpt i).hXx).symm
  have eY : ∀ i, y i / (1 - y i) = Y i := fun i => by
    have h1y : (1 : C7) - y i ≠ 0 := fun h => by
      have := (hpt i).u1y
      rw [h, norm_zero] at this
      exact zero_ne_one this
    exact ((eq_div_iff h1y).mpr (hpt i).hYy).symm
  obtain ⟨Cs, hCsd⟩ : ∃ Cs : Finset ι,
      Cs = Finset.univ.filter fun i => ‖hessDet (aQ : C7) bQ dQ (X i) (Y i)‖ ≠ 1 := ⟨_, rfl⟩
  have hCs : ∀ i ∈ Cs, ‖hessDet (aQ : C7) bQ dQ (X i) (Y i)‖ ≠ 1 := fun i hi => by
    rw [hCsd] at hi
    exact (Finset.mem_filter.mp hi).2
  have hDu : ∀ i ∉ Cs, ‖hessDet (aQ : C7) bQ dQ (X i) (Y i)‖ = 1 := fun i hi => by
    by_contra h
    exact hi (by rw [hCsd]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ i, h⟩)
  -- the centre points
  have hres : ∀ i ∈ Cs, RK (φκ (Cap23.critX (a0 : ZMod 7) (b0 : ZMod 7) (d0 : ZMod 7))) (X i) ∧
      RK (φκ (Cap23.critY (a0 : ZMod 7) (b0 : ZMod 7) (d0 : ZMod 7))) (Y i) := fun i hi =>
    cen_res ca cb cd iB iC hbz hcap (hpt i) (hCs i hi)
  have hcapc := cen_card hm ha hb hd ca cb cd hbz hcap hcrit x y X Y hpt hinj Cs hres
  -- the determinant-unit points
  have hpf : ∀ i ∉ Cs,
      (∃ p ∈ fibS (a0 : ZMod 7) (b0 : ZMod 7) (d0 : ZMod 7) B0 C0 r0,
        OnLeaf φκ (res (X i)) (res (Y i)) p) ∧
      (∃ p ∈ refine4 (vals4 (a0 : ZMod 7) (b0 : ZMod 7) (d0 : ZMod 7) (B0 : ZMod 7) (C0 : ZMod 7))
        (fibS (a0 : ZMod 7) (b0 : ZMod 7) (d0 : ZMod 7) B0 C0 r0),
        OnLeaf φκ (res (X i)) (res (Y i)) p) := by
    intro i hi
    have P := hpt i
    have hpf := point_facts ca cb cd cB cC cr P.uX P.uX1 P.uY P.uY1 (hDu i hi) (Psi_one P.h1)
      (Psi_zero (P.hl 2 (by decide))) (Psi_zero (P.hl 3 (by decide)))
      (Psi_zero (P.hl 4 (by decide))) (RK_res P.uX.le) (RK_res P.uY.le)
    try dsimp only at hpf
    obtain ⟨h1, h2, h3, hx, hx1, hy, hy1, hD, h4⟩ := hpf
    have hs : ∃ p ∈ fibS (a0 : ZMod 7) (b0 : ZMod 7) (d0 : ZMod 7) B0 C0 r0,
        OnLeaf φκ (res (X i)) (res (Y i)) p := solve_sound φκ h1 h2 h3 hx hx1 hy hy1 hD
    exact ⟨hs, refine4_sound φκ h4 hs⟩
  have hinj' : ∀ i j, i ∉ Cs → j ∉ Cs → res (X i) = res (X j) → res (Y i) = res (Y j) →
      i = j := by
    intro i j hi hj e1 e2
    have P := hpt i
    have Q := hpt j
    have nXX : ‖X j - X i‖ < 1 := by
      rw [norm_sub_rev]
      exact close_of_res P.uX.le Q.uX.le e1
    have nYY : ‖Y j - Y i‖ < 1 := by
      rw [norm_sub_rev]
      exact close_of_res P.uY.le Q.uY.le e2
    have dx : x j - x i = (X j - X i) * (1 - x i) * (1 - x j) := by
      linear_combination (-(1 - x i)) * Q.hXx + (1 - x j) * P.hXx
    have dy : y j - y i = (Y j - Y i) * (1 - y i) * (1 - y j) := by
      linear_combination (-(1 - y i)) * Q.hYy + (1 - y j) * P.hYy
    have ndx : ‖x j - x i‖ < 1 := by
      rw [dx, norm_mul, norm_mul, P.u1x, Q.u1x, mul_one, mul_one]
      exact nXX
    have ndy : ‖y j - y i‖ < 1 := by
      rw [dy, norm_mul, norm_mul, P.u1y, Q.u1y, mul_one, mul_one]
      exact nYY
    obtain ⟨ex, ey⟩ := Unit22.unit_unique hm ha hb hd P.ux P.u1x P.uy P.u1y P.hXx P.hYy P.E1
      P.E2 Q.E1 Q.E2 (hDu i hi) ndx ndy
    exact (hinj j i ex ey).symm
  -- the norms in `κ₇`
  have sgn : ∀ {z : κ7} {c : C7}, RK z c → (c = 1 ∨ c = -1) → (z = 1 ∨ z = -1) := by
    intro z c h hc
    rcases hc with rfl | rfl
    · exact Or.inl (Sec16.T163.rk_unique h RK.one)
    · exact Or.inr (Sec16.T163.rk_unique h RK.one.neg)
  have rprod : ∀ (f : ι → κ7) (F : ι → C7), (∀ i, RK (f i) (F i)) →
      RK (∏ i, f i) (∏ i, F i) := by
    intro f F h
    have hh := Finset.prod_induction (s := (Finset.univ : Finset ι)) (fun i => (f i, F i))
      (fun p : κ7 × C7 => RK p.1 p.2) (fun p q hp hq => RK.mul hp hq) RK.one (fun i _ => h i)
    simpa only [Prod.fst_prod, Prod.snd_prod] using hh
  have nXb := sgn (rprod (fun i => res (X i)) X fun i => RK_res (hpt i).uX.le) nX
  have nX1b := sgn (rprod (fun i => 1 + res (X i)) (fun i => 1 + X i)
    fun i => RK.one.add (RK_res (hpt i).uX.le)) nX1
  have nYb := sgn (rprod (fun i => res (Y i)) Y fun i => RK_res (hpt i).uY.le) nY
  have nY1b := sgn (rprod (fun i => 1 + res (Y i)) (fun i => 1 + Y i)
    fun i => RK.one.add (RK_res (hpt i).uY.le)) nY1
  have hcen : ∀ i ∈ Cs, res (X i) = φκ (Cap23.critX (a0 : ZMod 7) (b0 : ZMod 7) (d0 : ZMod 7)) ∧
      res (Y i) = φκ (Cap23.critY (a0 : ZMod 7) (b0 : ZMod 7) (d0 : ZMod 7)) := fun i hi =>
    ⟨Sec16.T163.rk_unique (RK_res (hpt i).uX.le) (hres i hi).1,
      Sec16.T163.rk_unique (RK_res (hpt i).uY.le) (hres i hi).2⟩
  -- the count, with the leaves of `solve` or of `refine4`
  have key : ∀ L : List (FP × BP),
      leavesOK (a0 : ZMod 7) (b0 : ZMod 7) (d0 : ZMod 7) (B0 : ZMod 7) (C0 : ZMod 7) L = true →
      (∀ i ∉ Cs, ∃ p ∈ L, OnLeaf φκ (res (X i)) (res (Y i)) p) → Fintype.card ι ≤ 4 := by
    intro L hL hdu
    rcases rep_count hL hθ (fun i => res (X i)) (fun i => res (Y i)) Cs hcen hdu hinj' hcapc nXb
        nX1b nYb nY1b with h | ⟨M, hM, hat, h4, i, hi, s, hs, hxs, hys⟩
    · exact h
    exfalso
    -- the entry
    obtain ⟨lta, ltb, ltd, ltB, ltC, hM1, hM0⟩ := mixEnts_lt M hM
    unfold mixAt at hat
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hat
    obtain ⟨⟨⟨⟨⟨eA, eB⟩, eD⟩, eBB⟩, eC⟩, eH⟩ := hat
    obtain ⟨ia, da⟩ := qmod2_digit ha0 ca
    obtain ⟨ib, db⟩ := qmod2_digit hb0 cb
    obtain ⟨idd, dd⟩ := qmod2_digit hd0 cd
    obtain ⟨iBB, dB⟩ := qmod2_digit hB0 cB
    obtain ⟨iCC, dC⟩ := qmod2_digit hC0 cC
    obtain ⟨ir, -⟩ := qmod2_digit hr0 cr
    have da' : (qmod 2 aQ).val % 7 = M.a := da.trans (nat_eq7 lta ha0 eA).symm
    have db' : (qmod 2 bQ).val % 7 = M.b := db.trans (nat_eq7 ltb hb0 eB).symm
    have dd' : (qmod 2 dQ).val % 7 = M.d := dd.trans (nat_eq7 ltd hd0 eD).symm
    have dB' : (qmod 2 BQ).val % 7 = M.B := dB.trans (nat_eq7 ltB hB0 eBB).symm
    have dC' : (qmod 2 CQ).val % 7 = M.C := dC.trans (nat_eq7 ltC hC0 eC).symm
    -- four centre points
    obtain ⟨T, hTs, hTc⟩ := Finset.exists_subset_card_eq h4
    let e : T ≃ Fin 4 := T.equivFin.trans (finCongr hTc)
    let g : Fin 4 → ι := fun k => (e.symm k).1
    have hgC : ∀ k, g k ∈ Cs := fun k => hTs (e.symm k).2
    have hginj : Function.Injective g := fun k k' h => e.symm.injective (Subtype.ext h)
    have hz : Cap23.critZ (a0 : ZMod 7) (b0 : ZMod 7) (d0 : ZMod 7) ≠ 0 :=
      ((Asm23.capChk_facts hcap).2.2 hcrit).1
    have hcl : ∀ k, ‖x (g k) - Brg14.xc M.H (aQ : C7)‖ < 1 ∧
        ‖y (g k) - Brg14.yc M.H (bQ : C7) (dQ : C7)‖ < 1 := fun k =>
      cen_close_mix ca cb cd eH hz (hpt (g k)).hXx (hpt (g k)).hYy (hpt (g k)).uX1
        (hpt (g k)).uY1 (hres _ (hgC k)).1 (hres _ (hgC k)).2
    -- the sign of `θ`
    obtain ⟨θ', hθ'O, hθ'⟩ : ∃ θ' : O7, θ' * θ' = -((340 : ℕ) : O7) ∧ πκ θ' = s * θ := by
      rcases hs with rfl | rfl
      · exact ⟨θO, hθO, by rw [one_mul, hθd]⟩
      · exact ⟨-θO, by rw [neg_mul_neg]; exact hθO, by rw [map_neg, neg_one_mul, hθd]⟩
    have hθM : θ' * θ' = -(M.h0 : O7) - (M.h1 : O7) * θ' := by
      rw [hM1, hM0, Nat.cast_zero, zero_mul, sub_zero]
      exact hθ'O
    have rθ : RK (s * θ) (θ' : C7) := ⟨θ', rfl, hθ'⟩
    have rXv := (RK.φnat M.Xr).add ((RK.φnat M.Xi).mul rθ)
    have rYv := (RK.φnat M.Yr).add ((RK.φnat M.Yi).mul rθ)
    have hxs' : res (X i) = φκ (M.Xr : ZMod 7) + φκ (M.Xi : ZMod 7) * (s * θ) := hxs
    have hys' : res (Y i) = φκ (M.Yr : ZMod 7) + φκ (M.Yi : ZMod 7) * (s * θ) := hys
    have rXi := RK_res (hpt i).uX.le
    have rYi := RK_res (hpt i).uY.le
    rw [hxs'] at rXi
    rw [hys'] at rYi
    refine Mix14.mix_false hM ia ib idd iBB iCC ir da' db' dd' dB' dC' hm ha hb hd
      (fun k => (x (g k), y (g k))) ?_ ?_ ?_ ?_ ?_ θ' hθM (hpt i).ux (hpt i).u1x (hpt i).uy
      (hpt i).u1y (hpt i).E1 (hpt i).E2 ?_ ?_ ?_ ?_ ?_ ?_
    · intro k k' h
      exact hginj (hinj _ _ (congrArg Prod.fst h) (congrArg Prod.snd h))
    · intro k
      exact ⟨(hpt (g k)).E1, (hpt (g k)).E2, (hcl k).1, (hcl k).2⟩
    · intro k
      show hessDet (aQ : C7) bQ dQ (x (g k) / (1 - x (g k))) (y (g k) / (1 - y (g k))) ≠ 0
      rw [eX, eY]
      exact (hpt (g k)).hD0
    · intro k
      show Psi (aQ : C7) bQ dQ BQ CQ (x (g k) / (1 - x (g k))) (y (g k) / (1 - y (g k))) 1 =
        (rQ : C7) * hessDet (aQ : C7) bQ dQ (x (g k) / (1 - x (g k))) (y (g k) / (1 - y (g k))) ^ 3
      rw [eX, eY, Psi_one (hpt (g k)).h1, mul_comm]
    · intro k
      show Psi (aQ : C7) bQ dQ BQ CQ (x (g k) / (1 - x (g k))) (y (g k) / (1 - y (g k))) 2 = 0
      rw [eX, eY]
      exact Psi_zero ((hpt (g k)).hl 2 (by decide))
    · rw [eX, eY]
      exact hDu i hi
    · rw [eX]
      exact rk_close2 rXi rXv
    · rw [eY]
      exact rk_close2 rYi rYv
    · rw [eX, eY]
      exact Psi_zero ((hpt i).hl 2 (by decide))
    · rw [eX, eY]
      exact Psi_zero ((hpt i).hl 3 (by decide))
    · rw [eX, eY]
      exact Psi_zero ((hpt i).hl 4 (by decide))
  rcases rep_fib hrep hB0 hC0 hr0 with h | h
  · exact key _ h fun i hi => (hpf i hi).1
  · exact key _ h fun i hi => (hpf i hi).2

end NahmDR.Rep14
