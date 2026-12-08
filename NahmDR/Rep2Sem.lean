import NahmDR.Rep14
import NahmDR.Rep2Defs
import NahmDR.Rep2C1
import NahmDR.Rep2C2

/-!
# Row E1b.u.int at the repeated residues: the bound at a fibre (Section 11)

"A complete classification of modular Nahm sums of rank two" (arXiv:2611.12868), Section 11, the
canonical matrix with integral shifts at the repeated residues `(1, 3, 5)`, `(1, 5, 6)`. The
places of a field `K` (the `PtFacts` of `Asm22`, distinct) with the norms of `X` and
`y = Y/(1 + Y)` equal to `±1` number at most four.

* `rep_count2`: the count in `κ₇` (the test `leavesOK2` with the two norms);
* `rep_card2`: an integral scalar: the centre places (small determinant) lie over the critical
  point and number at most `capZ` (`Rep14.cen_res`, `Rep14.cen_card`), the determinant-unit
  places lie on the leaves of `solve` or `refine4`, and `rep_count2` applies;
* `rep_pole2`: a non-integral scalar: every place is a centre place, and `capZ ≤ 4`.
-/

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option synthInstance.maxHeartbeats 200000

namespace NahmDR.Rep2

open FPoly BPoly Elim14 Kap14 DU14 NahmDR.Strassmann NahmDR.FlatExtra NahmDR.Mod14 NahmDR.Asm22
  NahmDR.Rep14

/-- The residue of `y = Y/(1 + Y)`. -/
theorem ycan_res {Yb yb : κ7} {Y0 : ZMod 7} (hY : Yb = φκ Y0) (h1 : 1 + Yb ≠ 0)
    (hy : yb * (1 + Yb) = Yb) : yb = φκ (ycan Y0) := by
  have h1' : φκ (1 + Y0) ≠ 0 := by
    rw [RingHom.map_add, RingHom.map_one, ← hY]
    exact h1
  rw [ycan, RingHom.map_mul, map_inv₀, eq_mul_inv_iff_mul_eq₀ h1', RingHom.map_add,
    RingHom.map_one, ← hY]
  exact hy

/-! ## The count in `κ₇` -/

/-- **The count with the two norms.** -/
theorem rep_count2 {ι : Type*} [Fintype ι] [DecidableEq ι] {a0 b0 d0 : ZMod 7}
    {L : List (FP × BP)} (hL : leavesOK2 a0 b0 d0 L = true) (Xb Yb yb : ι → κ7) (Cs : Finset ι)
    (hcen : ∀ i ∈ Cs, Xb i = φκ (Cap23.critX a0 b0 d0) ∧ Yb i = φκ (Cap23.critY a0 b0 d0))
    (hdu : ∀ i ∉ Cs, ∃ p ∈ L, OnLeaf φκ (Xb i) (Yb i) p)
    (hinj : ∀ i j, i ∉ Cs → j ∉ Cs → Xb i = Xb j → Yb i = Yb j → i = j)
    (hcap : Cs.card ≤ Cap23.capZ a0 b0 d0)
    (hY1 : ∀ i, 1 + Yb i ≠ 0) (hyc : ∀ i, yb i * (1 + Yb i) = Yb i)
    (nX : ∏ i, Xb i = 1 ∨ ∏ i, Xb i = -1) (ny : ∏ i, yb i = 1 ∨ ∏ i, yb i = -1) :
    Fintype.card ι ≤ 4 := by
  classical
  have hcard : Cs.card + Csᶜ.card = Fintype.card ι := Finset.card_add_card_compl Cs
  have hnc : Cs.card ∈ List.range (Cap23.capZ a0 b0 d0 + 1) := List.mem_range.mpr (by omega)
  -- the centre letters
  have c1 : ∀ i ∈ Cs, Xb i = φκ (Cap23.critX a0 b0 d0) := fun i hi => (hcen i hi).1
  have c3 : ∀ i ∈ Cs, yb i = φκ (ycan (Cap23.critY a0 b0 d0)) := fun i hi =>
    ycan_res (hcen i hi).2 (hY1 i) (hyc i)
  -- only centre points: the test `cenChk2`
  have only_cen : Csᶜ = ∅ →
      cenChk2 (Cap23.capZ a0 b0 d0) (Cap23.critX a0 b0 d0) (Cap23.critY a0 b0 d0) = true →
      Fintype.card ι ≤ 4 := by
    intro hc0 hm
    have e1 : ∀ f : ι → κ7, ∏ i ∈ Csᶜ, f i = φκ 1 := fun f => by
      rw [hc0, Finset.prod_empty, RingHom.map_one]
    have p1 := pm1_split Xb Cs _ 1 c1 (e1 _) nX
    have p3 := pm1_split yb Cs _ 1 c3 (e1 _) ny
    rw [mul_one] at p1 p3
    unfold cenChk2 at hm
    have h := List.all_eq_true.mp hm _ hnc
    simp only [p1, p3, Bool.and_self, Bool.not_true, Bool.or_false,
      decide_eq_true_eq] at h
    have h0 : Csᶜ.card = 0 := by rw [hc0, Finset.card_empty]
    omega
  -- the leaves
  unfold leavesOK2 at hL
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
    refine only_cen (Finset.subset_empty.mp fun i hi => ?_) hm
    obtain ⟨p, hp, -⟩ := hlive i (Finset.mem_compl.mp hi)
    simp at hp
  · -- one leaf linear in `Y`, with `m` linear: the rational point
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
    rw [Bool.and_eq_true, decide_eq_true_eq] at hm
    obtain ⟨h2, hm⟩ := hm
    unfold ratLeaf2 at hm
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
    have d3 : ∀ i ∉ Cs, yb i = φκ (ycan (ratE p)) := fun i hi =>
      ycan_res (hpt i hi).2 (hY1 i) (hyc i)
    have p1 := pm1_split Xb Cs _ _ c1 (prod_const_res Xb Cs _ d1) nX
    have p3 := pm1_split yb Cs _ _ c3 (prod_const_res yb Cs _ d3) ny
    unfold ratChk2 at hr
    have h := List.all_eq_true.mp hr _ hnc
    have h' := List.all_eq_true.mp h _ (List.mem_range.mpr (by omega : Csᶜ.card < 2))
    simp only [p1, p3, Bool.and_self, Bool.not_true, Bool.or_false,
      decide_eq_true_eq] at h'
    omega
  · -- two leaves linear in `Y`: excluded by the census
    simp at hm

/-! ## The fibre -/

theorem rep_fib2 {a0 b0 d0 : ZMod 7} (h : repOK2 a0 b0 d0 = true) {B0 C0 r0 : ℕ} (hB : B0 < 7)
    (hC : C0 < 7) (hr : r0 < 7) :
    leavesOK2 a0 b0 d0 (fibS a0 b0 d0 B0 C0 r0) = true ∨
      leavesOK2 a0 b0 d0
        (refine4 (vals4 a0 b0 d0 (B0 : ZMod 7) (C0 : ZMod 7)) (fibS a0 b0 d0 B0 C0 r0)) = true := by
  simp only [repOK2, List.all_eq_true, List.mem_range] at h
  have h' := h B0 hB C0 hC r0 hr
  rw [Bool.or_eq_true] at h'
  exact h'

/-! ## The bound at a fibre -/

set_option maxHeartbeats 1600000 in
/-- **At most four places at a fibre of a repeated residue, integral scalar** (two norms). -/
theorem rep_card2 {ι : Type*} [Fintype ι] [DecidableEq ι] {m : ℕ} {α β δ : ℤ}
    (hm : Nat.Coprime 7 m) {aQ bQ dQ BQ CQ rQ : ℚ} (ha : (aQ : C7) * m = α)
    (hb : (bQ : C7) * m = β) (hd : (dQ : C7) * m = δ) {a0 b0 d0 B0 C0 r0 : ℕ}
    (hB0 : B0 < 7) (hC0 : C0 < 7) (hr0 : r0 < 7)
    (ca : ‖(aQ : C7) - a0‖ < 1) (cb : ‖(bQ : C7) - b0‖ < 1) (cd : ‖(dQ : C7) - d0‖ < 1)
    (cB : ‖(BQ : C7) - B0‖ < 1) (cC : ‖(CQ : C7) - C0‖ < 1) (cr : ‖(rQ : C7) - r0‖ < 1)
    (hrep : repOK2 (a0 : ZMod 7) (b0 : ZMod 7) (d0 : ZMod 7) = true)
    (hcap : Cap23.capChk a0 b0 d0 = true)
    (hcrit : Cap23.hasCritZ (a0 : ZMod 7) (b0 : ZMod 7) (d0 : ZMod 7) = true)
    (hbz : (b0 : ZMod 7) ≠ 0)
    (x y X Y : ι → C7)
    (hpt : ∀ i, PtFacts (aQ : C7) (bQ : C7) (dQ : C7) (BQ : C7) (CQ : C7) (rQ : C7) m α β δ (x i)
      (y i) (X i) (Y i))
    (hinj : ∀ i j, x i = x j → y i = y j → i = j)
    (nX : ∏ i, X i = 1 ∨ ∏ i, X i = -1) (ny : ∏ i, y i = 1 ∨ ∏ i, y i = -1) :
    Fintype.card ι ≤ 4 := by
  classical
  have iB : ‖(BQ : C7)‖ ≤ 1 := (RK.digit cB).norm_le
  have iC : ‖(CQ : C7)‖ ≤ 1 := (RK.digit cC).norm_le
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
  have nyb := sgn (rprod (fun i => res (y i)) y fun i => RK_res (hpt i).uy.le) ny
  have hcen : ∀ i ∈ Cs, res (X i) = φκ (Cap23.critX (a0 : ZMod 7) (b0 : ZMod 7) (d0 : ZMod 7)) ∧
      res (Y i) = φκ (Cap23.critY (a0 : ZMod 7) (b0 : ZMod 7) (d0 : ZMod 7)) := fun i hi =>
    ⟨Sec16.T163.rk_unique (RK_res (hpt i).uX.le) (hres i hi).1,
      Sec16.T163.rk_unique (RK_res (hpt i).uY.le) (hres i hi).2⟩
  -- `y = Y/(1 + Y)` in `κ₇`
  have hY1 : ∀ i, 1 + res (Y i) ≠ 0 := fun i =>
    (RK.one.add (RK_res (hpt i).uY.le)).ne_zero (hpt i).uY1
  have hyc : ∀ i, res (y i) * (1 + res (Y i)) = res (Y i) := fun i => by
    have r1 := (RK_res (hpt i).uy.le).mul (RK.one.add (RK_res (hpt i).uY.le))
    have e : y i * (1 + Y i) = Y i := by linear_combination (-1 : C7) * (hpt i).hYy
    rw [e] at r1
    exact Sec16.T163.rk_unique r1 (RK_res (hpt i).uY.le)
  -- the count, with the leaves of `solve` or of `refine4`
  have key : ∀ L : List (FP × BP),
      leavesOK2 (a0 : ZMod 7) (b0 : ZMod 7) (d0 : ZMod 7) L = true →
      (∀ i ∉ Cs, ∃ p ∈ L, OnLeaf φκ (res (X i)) (res (Y i)) p) → Fintype.card ι ≤ 4 :=
    fun L hL hdu => rep_count2 hL (fun i => res (X i)) (fun i => res (Y i))
      (fun i => res (y i)) Cs hcen hdu hinj' hcapc hY1 hyc nXb nyb
  rcases rep_fib2 hrep hB0 hC0 hr0 with h | h
  · exact key _ h fun i hi => (hpf i hi).1
  · exact key _ h fun i hi => (hpf i hi).2

/-- **At most four places at a fibre of a repeated residue, non-integral scalar**: every place
has a small determinant (`Ψ₁ = D³ r` with `Ψ₁` integral), so lies over the critical point, and
there are at most `capZ ≤ 4` of them. -/
theorem rep_pole2 {ι : Type*} [Fintype ι] [DecidableEq ι] {m : ℕ} {α β δ : ℤ}
    (hm : Nat.Coprime 7 m) {a b d B C r : C7} (ha : a * m = α) (hb : b * m = β)
    (hd : d * m = δ) {a0 b0 d0 : ℕ} (ca : ‖a - a0‖ < 1) (cb : ‖b - b0‖ < 1) (cd : ‖d - d0‖ < 1)
    (iB : ‖B‖ ≤ 1) (iC : ‖C‖ ≤ 1) (hr : 1 < ‖r‖)
    (hbz : (b0 : ZMod 7) ≠ 0) (hcap : Cap23.capChk a0 b0 d0 = true)
    (hcrit : Cap23.hasCritZ (a0 : ZMod 7) (b0 : ZMod 7) (d0 : ZMod 7) = true)
    (hc4 : Cap23.capZ (a0 : ZMod 7) (b0 : ZMod 7) (d0 : ZMod 7) ≤ 4)
    (x y X Y : ι → C7) (hpt : ∀ i, PtFacts a b d B C r m α β δ (x i) (y i) (X i) (Y i))
    (hinj : ∀ i j, x i = x j → y i = y j → i = j) :
    Fintype.card ι ≤ 4 := by
  classical
  have ia := (RK.digit ca).norm_le
  have ib := (RK.digit cb).norm_le
  have id := (RK.digit cd).norm_le
  have hsmall : ∀ i, ‖hessDet a b d (X i) (Y i)‖ ≠ 1 := by
    intro i hD1
    have P := hpt i
    obtain ⟨iR, -, -⟩ := Int14.int_vals ia ib id iB iC P.uX.le P.uY.le
    have e := (Psi_one P.h1).symm.trans (Div14.psi_one _ _ _ _ _ _ _ P.hD0)
    have h := congrArg norm e
    rw [norm_mul, norm_pow, hD1, one_pow, one_mul] at h
    rw [← h] at iR
    linarith
  have hres : ∀ i ∈ (Finset.univ : Finset ι),
      RK (φκ (Cap23.critX (a0 : ZMod 7) (b0 : ZMod 7) (d0 : ZMod 7))) (X i) ∧
        RK (φκ (Cap23.critY (a0 : ZMod 7) (b0 : ZMod 7) (d0 : ZMod 7))) (Y i) := fun i _ =>
    cen_res ca cb cd iB iC hbz hcap (hpt i) (hsmall i)
  have h := cen_card hm ha hb hd ca cb cd hbz hcap hcrit x y X Y hpt hinj Finset.univ hres
  rw [Finset.card_univ] at h
  omega

/-! ## The two residues -/

/-- The facts of `Cap23` at the two residues. -/
theorem cap_facts2 {b0 d0 : ℕ} (h : (b0 = 3 ∧ d0 = 5) ∨ (b0 = 5 ∧ d0 = 6)) :
    Cap23.capChk 1 b0 d0 = true ∧
      Cap23.hasCritZ ((1 : ℕ) : ZMod 7) (b0 : ZMod 7) (d0 : ZMod 7) = true ∧
      Cap23.capZ ((1 : ℕ) : ZMod 7) (b0 : ZMod 7) (d0 : ZMod 7) ≤ 4 := by
  have h2 := capOK2_ok
  unfold capOK2 at h2
  simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true,
    decide_eq_true_eq] at h2
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact ⟨h2.1.1.1, h2.1.1.2, h2.1.2⟩
  · exact ⟨h2.2.1.1, h2.2.1.2, h2.2.2⟩

/-- The census at the two residues. -/
theorem rep2_of {b0 d0 : ℕ} (h : (b0 = 3 ∧ d0 = 5) ∨ (b0 = 5 ∧ d0 = 6)) :
    repOK2 ((1 : ℕ) : ZMod 7) (b0 : ZMod 7) (d0 : ZMod 7) = true := by
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact rep2_ok1
  · exact rep2_ok2

end NahmDR.Rep2
