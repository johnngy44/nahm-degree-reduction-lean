import NahmDR.Soft24Face
import NahmDR.Soft24Data
import NahmDR.Soft24Data4

/-!
# Theorem 24.1: soft-point reduction

"A complete classification of modular Nahm sums of rank two" (arXiv:2611.12868), Theorem 24.1. At a
soft point of the conic chart (`v(D) > 0`, `v(Z) > 0`, with `h, h + 1, V` units and `a, b - 1, d`
of size at most `u = |7ᵏ|`), the vanishing of `Ψ₂, Ψ₃, Ψ₄` forces

  `‖D‖ < u` and `‖F‖ < u`,  `F = (2h + 1)a + (h - h²)(b - 1) - (h³ + 2h²)d`,

i.e. `v(D) > k` and `v(F) > k`.

**Proof.** Suppose not. Put `K = -log u`, `M = -log ‖D‖`, `P = -log ‖π‖`, and `S = -log ‖Z‖`
(`S = M + 1` if `Z = 0`). Either `‖F‖ = u`, or `u ≤ ‖D‖`, i.e. `M ≤ K`.

* The truncated `Pⱼ = π^{j+1} b^{j+1} h^{3j} Ψⱼ` equals the boundary form (`Soft24Data`) and
  differs from `Pⱼ = 0` by at most the largest generator size, which is below the lightest vertex
  (`Soft24Approx`, `Soft24Wt`). So the boundary sum of each `Pⱼ` is smaller than its lightest
  vertex (`hs_of`).
* The lightest vertices of `P₂` form one of thirteen faces, the same for `P₃, P₄`; the face
  certificates exclude each (`Soft24Face`, `cases_false`).

The proof uses neither the degree-24 input, the rationality of `r`, nor the Nahm equations.
-/

noncomputable section

open NahmDR.Strassmann NahmDR.Branch7 NahmDR.Gauss7 NahmDR.Calc NahmDR.QPoly NahmDR.Univ

namespace NahmDR.Soft24

/-! ## The point -/

/-- The chart values: `a, b - 1, d, h, 1/h, D, Z, V, π, X, Y` at the variables `30, …, 40`. -/
def wpt (a b d h V D Z pz X Y : C7) (i : ℕ) : C7 :=
  if i = 30 then a else if i = 31 then b - 1 else if i = 32 then d else if i = 33 then h else
    if i = 34 then h⁻¹ else if i = 35 then D else if i = 36 then Z else if i = 37 then V else
      if i = 38 then pz else if i = 39 then X else if i = 40 then Y else 0

/-- `F = (2h + 1)a + (h - h²)(b - 1) - (h³ + 2h²)d`. -/
def Fv (a b d h : C7) : C7 :=
  (2 * h + 1) * a + (h - h ^ 2) * (b - 1) - (h ^ 3 + 2 * h ^ 2) * d

section Pt

variable {a b d h V D Z pz X Y : C7}

theorem wpt_30 : wpt a b d h V D Z pz X Y 30 = a := by simp [wpt]
theorem wpt_31 : wpt a b d h V D Z pz X Y 31 = b - 1 := by simp [wpt]
theorem wpt_32 : wpt a b d h V D Z pz X Y 32 = d := by simp [wpt]
theorem wpt_33 : wpt a b d h V D Z pz X Y 33 = h := by simp [wpt]
theorem wpt_34 : wpt a b d h V D Z pz X Y 34 = h⁻¹ := by simp [wpt]
theorem wpt_35 : wpt a b d h V D Z pz X Y 35 = D := by simp [wpt]
theorem wpt_36 : wpt a b d h V D Z pz X Y 36 = Z := by simp [wpt]
theorem wpt_37 : wpt a b d h V D Z pz X Y 37 = V := by simp [wpt]
theorem wpt_38 : wpt a b d h V D Z pz X Y 38 = pz := by simp [wpt]
theorem wpt_39 : wpt a b d h V D Z pz X Y 39 = X := by simp [wpt]
theorem wpt_40 : wpt a b d h V D Z pz X Y 40 = Y := by simp [wpt]

theorem wpt_norm (ha : ‖a‖ ≤ 1) (hb : ‖b - 1‖ ≤ 1) (hd : ‖d‖ ≤ 1) (hh : ‖h‖ = 1)
    (hV : ‖V‖ = 1) (hD : ‖D‖ ≤ 1) (hZ : ‖Z‖ ≤ 1) (hp : ‖pz‖ ≤ 1) (hX : ‖X‖ ≤ 1) (hY : ‖Y‖ ≤ 1) :
    ∀ i, ‖wpt a b d h V D Z pz X Y i‖ ≤ 1 := by
  intro i
  by_cases h30 : i = 30
  · rw [h30, wpt_30]; exact ha
  by_cases h31 : i = 31
  · rw [h31, wpt_31]; exact hb
  by_cases h32 : i = 32
  · rw [h32, wpt_32]; exact hd
  by_cases h33 : i = 33
  · rw [h33, wpt_33]; exact hh.le
  by_cases h34 : i = 34
  · (rw [h34, wpt_34, norm_inv, hh, inv_one]) <;> exact le_rfl
  by_cases h35 : i = 35
  · rw [h35, wpt_35]; exact hD
  by_cases h36 : i = 36
  · rw [h36, wpt_36]; exact hZ
  by_cases h37 : i = 37
  · rw [h37, wpt_37]; exact hV.le
  by_cases h38 : i = 38
  · rw [h38, wpt_38]; exact hp
  by_cases h39 : i = 39
  · rw [h39, wpt_39]; exact hX
  by_cases h40 : i = 40
  · rw [h40, wpt_40]; exact hY
  have e : wpt a b d h V D Z pz X Y i = 0 := by
    unfold wpt
    rw [if_neg h30, if_neg h31, if_neg h32, if_neg h33, if_neg h34, if_neg h35, if_neg h36,
      if_neg h37, if_neg h38, if_neg h39, if_neg h40]
  rw [e, norm_zero]
  exact zero_le_one

theorem eval_sF : eval (wpt a b d h V D Z pz X Y) sF = Fv a b d h := by
  simp only [sF, eval_sub, eval_add, eval_mul, eval_smul, eval_pow, cS, eval_const, sh, sa, sbp,
    sd, xS, eval_var, wpt_30, wpt_31, wpt_32, wpt_33, map_one, map_ofNat]
  rw [Fv]
  first | ring | (simp only [algebraMap_F, Rat.cast_ofNat]; ring)

theorem eval_bdTerm (r : ℚ × (ℕ × ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ)) :
    eval (wpt a b d h V D Z pz X Y) (bdTerm r) =
      (r.1 : C7) * Fv a b d h ^ r.2.1.1 * h ^ r.2.2.1 * (1 + h) ^ r.2.2.2.1 * V ^ r.2.2.2.2 *
        D ^ r.2.1.2.1 * Z ^ r.2.1.2.2.1 * pz ^ r.2.1.2.2.2 := by
  simp only [bdTerm, eval_smul, eval_mul, eval_pow, eval_add, eval_sF, cS, eval_const, map_one,
    sh, sV, sD, sZ, sp, xS, eval_var, wpt_33, wpt_35, wpt_36, wpt_37, wpt_38, algebraMap_F,
    Rat.cast_one]
  ring

/-- **The boundary form is the boundary sum.** -/
theorem eval_bdForm {j : ℕ} (hok : bdOK j = true) :
    eval (wpt a b d h V D Z pz X Y) (bdForm j) =
      ((bdFull j).map (bdVal (Fv a b d h) D Z pz h V)).sum := by
  have hmap : (bdFull j).map (fun r => (r.1, r.2.1, r.2.2.1)) = bdData j := by
    simp only [bdOK, Bool.and_eq_true, beq_iff_eq] at hok
    exact hok.1
  rw [bdForm, TData.eval_bsum, ← hmap, List.map_map, List.map_map]
  congr 1
  apply List.map_congr_left
  intro r _
  show eval (wpt a b d h V D Z pz X Y) (bdTerm (r.1, r.2.1, r.2.2.1)) = bdVal _ _ _ _ _ _ r
  exact eval_bdTerm _

/-- `‖F‖ ≤ u`. -/
theorem norm_Fv_le {u : ℝ} (ha : ‖a‖ ≤ u) (hb : ‖b - 1‖ ≤ u) (hd : ‖d‖ ≤ u) (hh : ‖h‖ = 1) :
    ‖Fv a b d h‖ ≤ u := by
  have h2 : ‖(2 : C7)‖ ≤ 1 := by
    have := FlatExtra.norm_nat_le 2
    rwa [Nat.cast_ofNat] at this
  have hp : ∀ n : ℕ, ‖h ^ n‖ = 1 := fun n => by rw [norm_pow, hh, one_pow]
  have c1 : ‖2 * h + 1‖ ≤ 1 :=
    FlatExtra.nle_add (by rw [norm_mul, hh, mul_one]; exact h2) (by rw [norm_one])
  have c2 : ‖h - h ^ 2‖ ≤ 1 := by
    rw [sub_eq_add_neg]
    exact FlatExtra.nle_add hh.le (by rw [norm_neg, hp])
  have c3 : ‖h ^ 3 + 2 * h ^ 2‖ ≤ 1 :=
    FlatExtra.nle_add (hp 3).le (by rw [norm_mul, hp, mul_one]; exact h2)
  have m : ∀ x y : C7, ‖x‖ ≤ 1 → ‖y‖ ≤ u → ‖x * y‖ ≤ u := by
    intro x y hx hy
    rw [norm_mul]
    calc ‖x‖ * ‖y‖ ≤ 1 * u := mul_le_mul hx hy (norm_nonneg _) zero_le_one
      _ = u := one_mul u
  rw [Fv, sub_eq_add_neg]
  exact FlatExtra.nle_add (FlatExtra.nle_add (m _ _ c1 ha) (m _ _ c2 hb))
    (by rw [norm_neg]; exact m _ _ c3 hd)

end Pt

/-! ## The boundary sums are small -/

theorem le_foldr_max : ∀ {L : List ℝ} {x : ℝ}, x ∈ L → x ≤ L.foldr max 0
  | [], _, h => by simp at h
  | y :: L, x, h => by
    rcases List.mem_cons.mp h with rfl | h'
    · exact le_max_left _ _
    · exact (le_foldr_max h').trans (le_max_right _ _)

theorem foldr_max_nonneg : ∀ L : List ℝ, 0 ≤ L.foldr max 0
  | [] => le_rfl
  | _ :: L => (foldr_max_nonneg L).trans (le_max_right _ _)

theorem foldr_max_lt {c : ℝ} (hc : 0 < c) : ∀ {L : List ℝ}, (∀ x ∈ L, x < c) → L.foldr max 0 < c
  | [], _ => hc
  | y :: L, h => max_lt (h y (by simp)) (foldr_max_lt hc fun x hx => h x (List.mem_cons_of_mem _ hx))

theorem exp_neg_le_one {x : ℝ} (hx : 0 < x) : Real.exp (-x) ≤ 1 := by
  have h := Real.exp_le_exp.mpr (show -x ≤ 0 by linarith)
  rwa [Real.exp_zero] at h

theorem mon_exp (K M S P : ℝ) (g : Rec) :
    Real.exp (-K) ^ g.1 * Real.exp (-M) ^ g.2.1 * Real.exp (-S) ^ g.2.2.1 * Real.exp (-P) ^ g.2.2.2 =
      Real.exp (-Wt K M S P g) := by
  rw [exp_pow, exp_pow, exp_pow, exp_pow, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
  congr 1
  simp only [Wt]
  ring

/-- **The boundary sum of `Pⱼ` is below every lower bound of the vertex weights**, at a point
where `Ψⱼ = 0`. -/
theorem hs_of {a b d h V D Z pz B C X Y : C7} {K M S P : ℝ}
    (Cx : WtCtx (Fv a b d h) D Z pz h V K M S P) (ha : ‖a‖ ≤ Real.exp (-K))
    (hb : ‖b - 1‖ ≤ Real.exp (-K)) (hd : ‖d‖ ≤ Real.exp (-K)) (hX1 : ‖X‖ ≤ 1) (hY1 : ‖Y‖ ≤ 1)
    (H : Chart (wpt a b d h V D Z pz X Y) a b d B C X Y) {j : ℕ} (hj : j ∈ [1, 2, 3, 4])
    (hchk : softChk j = true) (hgen : genOK j = true) (hbd : bdOK j = true)
    (hpsi : Psi a b d B C X Y j = 0) (w0 : ℝ)
    (h0 : ∀ i < 5, w0 ≤ Wt K M S P ((vtxS j).getD i (0, 0, 0, 0))) :
    ‖((bdFull j).map (bdVal (Fv a b d h) D Z pz h V)).sum‖ < Real.exp (-w0) := by
  have hgl := gen_lt hgen Cx.hK Cx.hM Cx.hS Cx.hP h0
  have hK1 := exp_neg_le_one Cx.hK
  have hM1 := exp_neg_le_one Cx.hM
  have hS1 := exp_neg_le_one Cx.hS
  have hP1 := exp_neg_le_one Cx.hP
  obtain ⟨L, hL⟩ : ∃ L : List ℝ, L = (gensS j).map fun g => Real.exp (-Wt K M S P g) := ⟨_, rfl⟩
  have hρ : L.foldr max 0 < Real.exp (-w0) := by
    refine foldr_max_lt (Real.exp_pos _) fun x hx => ?_
    rw [hL] at hx
    obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hx
    exact Real.exp_lt_exp.mpr (by linarith [hgl g hg])
  have P0 : Pt j (wpt a b d h V D Z pz X Y) (L.foldr max 0) (Real.exp (-K)) (Real.exp (-M))
      (Real.exp (-S)) (Real.exp (-P)) :=
    { hw := wpt_norm (ha.trans hK1) (hb.trans hK1) (hd.trans hK1) Cx.nh Cx.nV
        (Cx.nD.le.trans hM1) (Cx.nZ.trans hS1) (Cx.np.le.trans hP1) hX1 hY1
      hh := by rw [wpt_33, wpt_34]; exact mul_inv_cancel₀ Cx.h0
      hu0 := (Real.exp_pos _).le
      hu1 := hK1
      hδ0 := (Real.exp_pos _).le
      hδ1 := hM1
      hζ0 := (Real.exp_pos _).le
      hζ1 := hS1
      hp0 := (Real.exp_pos _).le
      hp1 := hP1
      na := by rw [wpt_30]; exact ha
      nb := by rw [wpt_31]; exact hb
      nd := by rw [wpt_32]; exact hd
      nD := by rw [wpt_35]; exact Cx.nD.le
      nZ := by rw [wpt_36]; exact Cx.nZ
      np := by rw [wpt_38]; exact Cx.np.le
      hρ := foldr_max_nonneg L
      hgen := by
        intro g hg
        rw [mon_exp]
        exact le_foldr_max (by rw [hL]; exact List.mem_map.mpr ⟨g, hg, rfl⟩) }
  have hDne : hessDet a b d X Y ≠ 0 := by rw [H.hD, wpt_35]; exact Cx.D0
  simp only [softChk, Bool.and_eq_true] at hchk
  obtain ⟨⟨hc1, hc2⟩, hc3⟩ := hchk
  have happ := approx_TS P0 H hDne hj hc1 hc2
  rw [hpsi, mul_zero, zero_sub, norm_neg] at happ
  have he : eval (wpt a b d h V D Z pz X Y) (TS j).1 = eval (wpt a b d h V D Z pz X Y) (bdForm j) := by
    have h1 := eq_nil_of_isEmpty hc3
    have h2 : eval (wpt a b d h V D Z pz X Y) (normalize (sub (TS j).1 (bdForm j))) = 0 := by
      rw [h1, eval_nil]
    rw [eval_normalize, eval_sub] at h2
    exact sub_eq_zero.mp h2
  rw [he, eval_bdForm hbd] at happ
  exact happ.trans_lt hρ

/-! ## The vertex weights -/

section Wts

variable {K M S P : ℝ}

theorem wv_2_0 : Wt K M S P ((vtxS 2).getD 0 (0, 0, 0, 0)) = 4 * K + 3 * P := by
  show Wt K M S P (4, 0, 0, 3) = _
  simp only [Wt]
  first | (push_cast; ring) | push_cast | norm_num

theorem wv_2_1 : Wt K M S P ((vtxS 2).getD 1 (0, 0, 0, 0)) = K + 3 * M + 3 * S := by
  show Wt K M S P (1, 3, 3, 0) = _
  simp only [Wt]
  first | (push_cast; ring) | push_cast | norm_num

theorem wv_2_2 : Wt K M S P ((vtxS 2).getD 2 (0, 0, 0, 0)) = 4 * M + 2 * S := by
  show Wt K M S P (0, 4, 2, 0) = _
  simp only [Wt]
  first | (push_cast; ring) | push_cast | norm_num

theorem wv_2_3 : Wt K M S P ((vtxS 2).getD 3 (0, 0, 0, 0)) = 6 * M := by
  show Wt K M S P (0, 6, 0, 0) = _
  simp only [Wt]
  first | (push_cast; ring) | push_cast | norm_num

theorem wv_2_4 : Wt K M S P ((vtxS 2).getD 4 (0, 0, 0, 0)) = 4 * M + P := by
  show Wt K M S P (0, 4, 0, 1) = _
  simp only [Wt]
  first | (push_cast; ring) | push_cast | norm_num

theorem wv_3_0 : Wt K M S P ((vtxS 3).getD 0 (0, 0, 0, 0)) = 6 * K + 4 * P := by
  show Wt K M S P (6, 0, 0, 4) = _
  simp only [Wt]
  first | (push_cast; ring) | push_cast | norm_num

theorem wv_3_1 : Wt K M S P ((vtxS 3).getD 1 (0, 0, 0, 0)) = 2 * K + 4 * M + 4 * S := by
  show Wt K M S P (2, 4, 4, 0) = _
  simp only [Wt]
  first | (push_cast; ring) | push_cast | norm_num

theorem wv_3_2 : Wt K M S P ((vtxS 3).getD 2 (0, 0, 0, 0)) = 6 * M + 2 * S := by
  show Wt K M S P (0, 6, 2, 0) = _
  simp only [Wt]
  first | (push_cast; ring) | push_cast | norm_num

theorem wv_3_3 : Wt K M S P ((vtxS 3).getD 3 (0, 0, 0, 0)) = 8 * M := by
  show Wt K M S P (0, 8, 0, 0) = _
  simp only [Wt]
  first | (push_cast; ring) | push_cast | norm_num

theorem wv_3_4 : Wt K M S P ((vtxS 3).getD 4 (0, 0, 0, 0)) = 6 * M + P := by
  show Wt K M S P (0, 6, 0, 1) = _
  simp only [Wt]
  first | (push_cast; ring) | push_cast | norm_num

theorem wv_4_0 : Wt K M S P ((vtxS 4).getD 0 (0, 0, 0, 0)) = 8 * K + 5 * P := by
  show Wt K M S P (8, 0, 0, 5) = _
  simp only [Wt]
  first | (push_cast; ring) | push_cast | norm_num

theorem wv_4_1 : Wt K M S P ((vtxS 4).getD 1 (0, 0, 0, 0)) = 3 * K + 5 * M + 5 * S := by
  show Wt K M S P (3, 5, 5, 0) = _
  simp only [Wt]
  first | (push_cast; ring) | push_cast | norm_num

theorem wv_4_2 : Wt K M S P ((vtxS 4).getD 2 (0, 0, 0, 0)) = 8 * M + 2 * S := by
  show Wt K M S P (0, 8, 2, 0) = _
  simp only [Wt]
  first | (push_cast; ring) | push_cast | norm_num

theorem wv_4_3 : Wt K M S P ((vtxS 4).getD 3 (0, 0, 0, 0)) = 10 * M := by
  show Wt K M S P (0, 10, 0, 0) = _
  simp only [Wt]
  first | (push_cast; ring) | push_cast | norm_num

theorem wv_4_4 : Wt K M S P ((vtxS 4).getD 4 (0, 0, 0, 0)) = 8 * M + P := by
  show Wt K M S P (0, 8, 0, 1) = _
  simp only [Wt]
  first | (push_cast; ring) | push_cast | norm_num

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
`‖F‖ = e^{-K}` unless `M ≤ K` excludes it, and a face containing `B` or `C` forces
`‖Z‖ = e^{-S}` unless `M < S` excludes it. -/
theorem cases_false {F D Z pz h V : C7} {K M S P : ℝ} (Cx : WtCtx F D Z pz h V K M S P)
    (hbd : ∀ j ∈ [2, 3, 4], bdOK j = true ∧ bdIntOK j = true)
    (hs : ∀ j ∈ [2, 3, 4], ∀ w0 : ℝ, (∀ i < 5, w0 ≤ Wt K M S P ((vtxS j).getD i (0, 0, 0, 0))) →
      ‖((bdFull j).map (bdVal F D Z pz h V)).sum‖ < Real.exp (-w0))
    (hFx : ‖F‖ = Real.exp (-K) ∨ M ≤ K) (hZx : ‖Z‖ = Real.exp (-S) ∨ M < S) : False := by
  have hK := Cx.hK
  have hM := Cx.hM
  have hS := Cx.hS
  have hP := Cx.hP
  obtain ⟨mn, l0, l1, l2, l3, l4, hatt⟩ :=
    min5 (4 * K + 3 * P) (K + 3 * M + 3 * S) (4 * M + 2 * S) (6 * M) (4 * M + P)
  have e0 := l0.eq_or_lt
  have e1 := l1.eq_or_lt
  have e2 := l2.eq_or_lt
  have e3 := l3.eq_or_lt
  have e4 := l4.eq_or_lt
  clear l0 l1 l2 l3 l4
  rcases e0 with e0 | e0
  · rcases e1 with e1 | e1
    · rcases e2 with e2 | e2
      · rcases e3 with e3 | e3
        · rcases e4 with e4 | e4
          · exfalso
            linarith
          · exfalso
            linarith
        · rcases e4 with e4 | e4
          · -- face ABCE
            refine face_close Cx (faceOK_of 12 (by norm_num)) hbd
              (hFx.elim Or.inl fun hc => by exfalso; linarith)
              (hZx.elim Or.inl fun hc => by exfalso; linarith) ?_ hs
            intro j hj i hi
            simp only [List.mem_cons, List.mem_nil_iff, or_false] at hj
            rcases hj with rfl | rfl | rfl <;> interval_cases i <;>
              simp only [show faceV 12 = [0, 1, 2, 4] from rfl, show faceB 12 = 0 from rfl, wv_2_0, wv_2_1, wv_2_2, wv_2_3, wv_2_4, wv_3_0, wv_3_1, wv_3_2, wv_3_3, wv_3_4, wv_4_0, wv_4_1, wv_4_2, wv_4_3, wv_4_4] <;>
              simp <;> linarith
          · exfalso
            linarith
      · rcases e3 with e3 | e3
        · rcases e4 with e4 | e4
          · exfalso
            linarith
          · exfalso
            linarith
        · rcases e4 with e4 | e4
          · exfalso
            linarith
          · -- face AB
            refine face_close Cx (faceOK_of 5 (by norm_num)) hbd
              (hFx.elim Or.inl fun hc => by exfalso; linarith)
              (hZx.elim Or.inl fun hc => by exfalso; linarith) ?_ hs
            intro j hj i hi
            simp only [List.mem_cons, List.mem_nil_iff, or_false] at hj
            rcases hj with rfl | rfl | rfl <;> interval_cases i <;>
              simp only [show faceV 5 = [0, 1] from rfl, show faceB 5 = 0 from rfl, wv_2_0, wv_2_1, wv_2_2, wv_2_3, wv_2_4, wv_3_0, wv_3_1, wv_3_2, wv_3_3, wv_3_4, wv_4_0, wv_4_1, wv_4_2, wv_4_3, wv_4_4] <;>
              simp <;> linarith
    · rcases e2 with e2 | e2
      · rcases e3 with e3 | e3
        · rcases e4 with e4 | e4
          · exfalso
            linarith
          · exfalso
            linarith
        · rcases e4 with e4 | e4
          · exfalso
            linarith
          · exfalso
            linarith
      · rcases e3 with e3 | e3
        · rcases e4 with e4 | e4
          · exfalso
            linarith
          · exfalso
            linarith
        · rcases e4 with e4 | e4
          · -- face AE
            refine face_close Cx (faceOK_of 6 (by norm_num)) hbd
              (hFx.elim Or.inl fun hc => by exfalso; linarith)
              (Or.inr (by decide)) ?_ hs
            intro j hj i hi
            simp only [List.mem_cons, List.mem_nil_iff, or_false] at hj
            rcases hj with rfl | rfl | rfl <;> interval_cases i <;>
              simp only [show faceV 6 = [0, 4] from rfl, show faceB 6 = 0 from rfl, wv_2_0, wv_2_1, wv_2_2, wv_2_3, wv_2_4, wv_3_0, wv_3_1, wv_3_2, wv_3_3, wv_3_4, wv_4_0, wv_4_1, wv_4_2, wv_4_3, wv_4_4] <;>
              simp <;> linarith
          · -- face A
            refine face_close Cx (faceOK_of 0 (by norm_num)) hbd
              (hFx.elim Or.inl fun hc => by exfalso; linarith)
              (Or.inr (by decide)) ?_ hs
            intro j hj i hi
            simp only [List.mem_cons, List.mem_nil_iff, or_false] at hj
            rcases hj with rfl | rfl | rfl <;> interval_cases i <;>
              simp only [show faceV 0 = [0] from rfl, show faceB 0 = 0 from rfl, wv_2_0, wv_2_1, wv_2_2, wv_2_3, wv_2_4, wv_3_0, wv_3_1, wv_3_2, wv_3_3, wv_3_4, wv_4_0, wv_4_1, wv_4_2, wv_4_3, wv_4_4] <;>
              simp <;> linarith
  · rcases e1 with e1 | e1
    · rcases e2 with e2 | e2
      · rcases e3 with e3 | e3
        · rcases e4 with e4 | e4
          · exfalso
            linarith
          · exfalso
            linarith
        · rcases e4 with e4 | e4
          · exfalso
            linarith
          · -- face BC
            refine face_close Cx (faceOK_of 7 (by norm_num)) hbd
              (hFx.elim Or.inl fun hc => by exfalso; linarith)
              (hZx.elim Or.inl fun hc => by exfalso; linarith) ?_ hs
            intro j hj i hi
            simp only [List.mem_cons, List.mem_nil_iff, or_false] at hj
            rcases hj with rfl | rfl | rfl <;> interval_cases i <;>
              simp only [show faceV 7 = [1, 2] from rfl, show faceB 7 = 1 from rfl, wv_2_0, wv_2_1, wv_2_2, wv_2_3, wv_2_4, wv_3_0, wv_3_1, wv_3_2, wv_3_3, wv_3_4, wv_4_0, wv_4_1, wv_4_2, wv_4_3, wv_4_4] <;>
              simp <;> linarith
      · rcases e3 with e3 | e3
        · rcases e4 with e4 | e4
          · exfalso
            linarith
          · exfalso
            linarith
        · rcases e4 with e4 | e4
          · exfalso
            linarith
          · -- face B
            refine face_close Cx (faceOK_of 1 (by norm_num)) hbd
              (hFx.elim Or.inl fun hc => by exfalso; linarith)
              (hZx.elim Or.inl fun hc => by exfalso; linarith) ?_ hs
            intro j hj i hi
            simp only [List.mem_cons, List.mem_nil_iff, or_false] at hj
            rcases hj with rfl | rfl | rfl <;> interval_cases i <;>
              simp only [show faceV 1 = [1] from rfl, show faceB 1 = 1 from rfl, wv_2_0, wv_2_1, wv_2_2, wv_2_3, wv_2_4, wv_3_0, wv_3_1, wv_3_2, wv_3_3, wv_3_4, wv_4_0, wv_4_1, wv_4_2, wv_4_3, wv_4_4] <;>
              simp <;> linarith
    · rcases e2 with e2 | e2
      · rcases e3 with e3 | e3
        · rcases e4 with e4 | e4
          · -- face CDE
            refine face_close Cx (faceOK_of 11 (by norm_num)) hbd
              (Or.inr (by decide))
              (hZx.elim Or.inl fun hc => by exfalso; linarith) ?_ hs
            intro j hj i hi
            simp only [List.mem_cons, List.mem_nil_iff, or_false] at hj
            rcases hj with rfl | rfl | rfl <;> interval_cases i <;>
              simp only [show faceV 11 = [2, 3, 4] from rfl, show faceB 11 = 2 from rfl, wv_2_0, wv_2_1, wv_2_2, wv_2_3, wv_2_4, wv_3_0, wv_3_1, wv_3_2, wv_3_3, wv_3_4, wv_4_0, wv_4_1, wv_4_2, wv_4_3, wv_4_4] <;>
              simp <;> linarith
          · -- face CD
            refine face_close Cx (faceOK_of 8 (by norm_num)) hbd
              (Or.inr (by decide))
              (hZx.elim Or.inl fun hc => by exfalso; linarith) ?_ hs
            intro j hj i hi
            simp only [List.mem_cons, List.mem_nil_iff, or_false] at hj
            rcases hj with rfl | rfl | rfl <;> interval_cases i <;>
              simp only [show faceV 8 = [2, 3] from rfl, show faceB 8 = 2 from rfl, wv_2_0, wv_2_1, wv_2_2, wv_2_3, wv_2_4, wv_3_0, wv_3_1, wv_3_2, wv_3_3, wv_3_4, wv_4_0, wv_4_1, wv_4_2, wv_4_3, wv_4_4] <;>
              simp <;> linarith
        · rcases e4 with e4 | e4
          · -- face CE
            refine face_close Cx (faceOK_of 9 (by norm_num)) hbd
              (Or.inr (by decide))
              (hZx.elim Or.inl fun hc => by exfalso; linarith) ?_ hs
            intro j hj i hi
            simp only [List.mem_cons, List.mem_nil_iff, or_false] at hj
            rcases hj with rfl | rfl | rfl <;> interval_cases i <;>
              simp only [show faceV 9 = [2, 4] from rfl, show faceB 9 = 2 from rfl, wv_2_0, wv_2_1, wv_2_2, wv_2_3, wv_2_4, wv_3_0, wv_3_1, wv_3_2, wv_3_3, wv_3_4, wv_4_0, wv_4_1, wv_4_2, wv_4_3, wv_4_4] <;>
              simp <;> linarith
          · -- face C
            refine face_close Cx (faceOK_of 2 (by norm_num)) hbd
              (Or.inr (by decide))
              (hZx.elim Or.inl fun hc => by exfalso; linarith) ?_ hs
            intro j hj i hi
            simp only [List.mem_cons, List.mem_nil_iff, or_false] at hj
            rcases hj with rfl | rfl | rfl <;> interval_cases i <;>
              simp only [show faceV 2 = [2] from rfl, show faceB 2 = 2 from rfl, wv_2_0, wv_2_1, wv_2_2, wv_2_3, wv_2_4, wv_3_0, wv_3_1, wv_3_2, wv_3_3, wv_3_4, wv_4_0, wv_4_1, wv_4_2, wv_4_3, wv_4_4] <;>
              simp <;> linarith
      · rcases e3 with e3 | e3
        · rcases e4 with e4 | e4
          · -- face DE
            refine face_close Cx (faceOK_of 10 (by norm_num)) hbd
              (Or.inr (by decide))
              (Or.inr (by decide)) ?_ hs
            intro j hj i hi
            simp only [List.mem_cons, List.mem_nil_iff, or_false] at hj
            rcases hj with rfl | rfl | rfl <;> interval_cases i <;>
              simp only [show faceV 10 = [3, 4] from rfl, show faceB 10 = 3 from rfl, wv_2_0, wv_2_1, wv_2_2, wv_2_3, wv_2_4, wv_3_0, wv_3_1, wv_3_2, wv_3_3, wv_3_4, wv_4_0, wv_4_1, wv_4_2, wv_4_3, wv_4_4] <;>
              simp <;> linarith
          · -- face D
            refine face_close Cx (faceOK_of 3 (by norm_num)) hbd
              (Or.inr (by decide))
              (Or.inr (by decide)) ?_ hs
            intro j hj i hi
            simp only [List.mem_cons, List.mem_nil_iff, or_false] at hj
            rcases hj with rfl | rfl | rfl <;> interval_cases i <;>
              simp only [show faceV 3 = [3] from rfl, show faceB 3 = 3 from rfl, wv_2_0, wv_2_1, wv_2_2, wv_2_3, wv_2_4, wv_3_0, wv_3_1, wv_3_2, wv_3_3, wv_3_4, wv_4_0, wv_4_1, wv_4_2, wv_4_3, wv_4_4] <;>
              simp <;> linarith
        · rcases e4 with e4 | e4
          · -- face E
            refine face_close Cx (faceOK_of 4 (by norm_num)) hbd
              (Or.inr (by decide))
              (Or.inr (by decide)) ?_ hs
            intro j hj i hi
            simp only [List.mem_cons, List.mem_nil_iff, or_false] at hj
            rcases hj with rfl | rfl | rfl <;> interval_cases i <;>
              simp only [show faceV 4 = [4] from rfl, show faceB 4 = 4 from rfl, wv_2_0, wv_2_1, wv_2_2, wv_2_3, wv_2_4, wv_3_0, wv_3_1, wv_3_2, wv_3_3, wv_3_4, wv_4_0, wv_4_1, wv_4_2, wv_4_3, wv_4_4] <;>
              simp <;> linarith
          · rcases hatt with h | h | h | h | h <;> linarith

/-! ## Theorem 24.1 -/

/-- **Theorem 24.1 (soft-point reduction).** Let `0 < u < 1` with `‖a‖, ‖b - 1‖, ‖d‖ ≤ u`, let
`h, 1 + h, V` be units, `0 < ‖D‖ < 1`, `0 < ‖π‖ < 1`, `‖Z‖ < 1`, and put
`X = h - a`, `Y = (b² + D)/h - d`, `bπB = Z + hV`, `πC = V`. If `Ψ₂ = Ψ₃ = Ψ₄ = 0`, then
`‖D‖ < u` and `‖F‖ < u`. -/
theorem soft_point_reduction {a b d h V D Z pz B C X Y : C7} {u : ℝ} (hu0 : 0 < u) (hu1 : u < 1)
    (ha : ‖a‖ ≤ u) (hb : ‖b - 1‖ ≤ u) (hd : ‖d‖ ≤ u) (hh : ‖h‖ = 1) (hh1 : ‖1 + h‖ = 1)
    (hV : ‖V‖ = 1) (hD0 : D ≠ 0) (hD1 : ‖D‖ < 1) (hp0 : pz ≠ 0) (hp1 : ‖pz‖ < 1)
    (hZ1 : ‖Z‖ < 1) (hX : X = h - a) (hY : Y = (b ^ 2 + D) * h⁻¹ - d)
    (hB : B * (b * pz) = Z + h * V) (hC : C * pz = V)
    (hpsi : ∀ j ∈ [2, 3, 4], Psi a b d B C X Y j = 0) :
    ‖D‖ < u ∧ ‖Fv a b d h‖ < u := by
  have hh0 : h ≠ 0 := by
    intro h'
    rw [h', norm_zero] at hh
    exact zero_ne_one hh
  have hDpos : 0 < ‖D‖ := norm_pos_iff.mpr hD0
  have hppos : 0 < ‖pz‖ := norm_pos_iff.mpr hp0
  obtain ⟨K, hKdef⟩ : ∃ K, K = -Real.log u := ⟨_, rfl⟩
  obtain ⟨M, hMdef⟩ : ∃ M, M = -Real.log ‖D‖ := ⟨_, rfl⟩
  obtain ⟨P, hPdef⟩ : ∃ P, P = -Real.log ‖pz‖ := ⟨_, rfl⟩
  have hK : 0 < K := by rw [hKdef]; linarith [Real.log_neg hu0 hu1]
  have hM : 0 < M := by rw [hMdef]; linarith [Real.log_neg hDpos hD1]
  have hP : 0 < P := by rw [hPdef]; linarith [Real.log_neg hppos hp1]
  have eK : Real.exp (-K) = u := by rw [hKdef, neg_neg, Real.exp_log hu0]
  have eM : Real.exp (-M) = ‖D‖ := by rw [hMdef, neg_neg, Real.exp_log hDpos]
  have eP : Real.exp (-P) = ‖pz‖ := by rw [hPdef, neg_neg, Real.exp_log hppos]
  obtain ⟨S, hS, hZS⟩ : ∃ S : ℝ, 0 < S ∧ (‖Z‖ = Real.exp (-S) ∨ (Z = 0 ∧ M < S)) := by
    by_cases hZ0 : Z = 0
    · exact ⟨M + 1, by linarith, Or.inr ⟨hZ0, by linarith⟩⟩
    · have hZpos : 0 < ‖Z‖ := norm_pos_iff.mpr hZ0
      refine ⟨-Real.log ‖Z‖, by linarith [Real.log_neg hZpos hZ1], Or.inl ?_⟩
      rw [neg_neg, Real.exp_log hZpos]
  have nZ : ‖Z‖ ≤ Real.exp (-S) := by
    rcases hZS with h1 | ⟨h1, -⟩
    · exact h1.le
    · rw [h1, norm_zero]
      exact (Real.exp_pos _).le
  have hZx : ‖Z‖ = Real.exp (-S) ∨ M < S := hZS.imp id fun h => h.2
  have nF : ‖Fv a b d h‖ ≤ u := norm_Fv_le ha hb hd hh
  have Cx : WtCtx (Fv a b d h) D Z pz h V K M S P :=
    ⟨hK, hM, hS, hP, by rw [eK]; exact nF, eM.symm, nZ, eP.symm, hh, hh1, hV⟩
  have H : Chart (wpt a b d h V D Z pz X Y) a b d B C X Y :=
    { ha := wpt_30
      hb := wpt_31
      hd := wpt_32
      hξ := wpt_39
      hη := wpt_40
      hX := by rw [wpt_33]; exact hX
      hY := by rw [wpt_35, wpt_34]; exact hY
      hD := by
        rw [wpt_35]
        unfold hessDet
        rw [hX, hY]
        linear_combination (b ^ 2 + D) * mul_inv_cancel₀ hh0
      hB := by rw [wpt_36, wpt_33, wpt_37, wpt_38]; exact hB
      hC := by rw [wpt_37, wpt_38]; exact hC }
  have hbn : ‖b‖ ≤ 1 := by
    have e : b = 1 + (b - 1) := by ring
    rw [e]
    exact FlatExtra.nle_add norm_one.le (hb.trans hu1.le)
  have hX1 : ‖X‖ ≤ 1 := by
    rw [hX, sub_eq_add_neg]
    exact FlatExtra.nle_add hh.le (by rw [norm_neg]; exact ha.trans hu1.le)
  have hY1 : ‖Y‖ ≤ 1 := by
    rw [hY, sub_eq_add_neg]
    refine FlatExtra.nle_add ?_ (by rw [norm_neg]; exact hd.trans hu1.le)
    rw [norm_mul, norm_inv, hh, inv_one, mul_one]
    exact FlatExtra.nle_add (by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) hbn) hD1.le
  have ha' : ‖a‖ ≤ Real.exp (-K) := by rw [eK]; exact ha
  have hb' : ‖b - 1‖ ≤ Real.exp (-K) := by rw [eK]; exact hb
  have hd' : ‖d‖ ≤ Real.exp (-K) := by rw [eK]; exact hd
  have hs : ∀ j ∈ [2, 3, 4], ∀ w0 : ℝ,
      (∀ i < 5, w0 ≤ Wt K M S P ((vtxS j).getD i (0, 0, 0, 0))) →
        ‖((bdFull j).map (bdVal (Fv a b d h) D Z pz h V)).sum‖ < Real.exp (-w0) := by
    intro j hj w0 h0
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hj
    rcases hj with rfl | rfl | rfl
    · exact hs_of Cx ha' hb' hd' hX1 hY1 H (by simp) softChk_two genOK_two bdOK_two
        (hpsi 2 (by simp)) w0 h0
    · exact hs_of Cx ha' hb' hd' hX1 hY1 H (by simp) softChk_three genOK_three bdOK_three
        (hpsi 3 (by simp)) w0 h0
    · exact hs_of Cx ha' hb' hd' hX1 hY1 H (by simp) softChk_four genOK_four bdOK_four
        (hpsi 4 (by simp)) w0 h0
  have hbd : ∀ j ∈ [2, 3, 4], bdOK j = true ∧ bdIntOK j = true := by
    intro j hj
    refine ⟨?_, List.all_eq_true.mp bdIntOK_all j hj⟩
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hj
    rcases hj with rfl | rfl | rfl
    · exact bdOK_two
    · exact bdOK_three
    · exact bdOK_four
  by_contra hcon
  have hFx : ‖Fv a b d h‖ = Real.exp (-K) ∨ M ≤ K := by
    rw [eK]
    by_cases h1 : ‖Fv a b d h‖ < u
    · right
      have h2 : u ≤ ‖D‖ := by
        by_contra h3
        exact hcon ⟨not_le.mp h3, h1⟩
      rw [← eK, ← eM] at h2
      have := Real.exp_le_exp.mp h2
      linarith
    · left
      exact le_antisymm nF (not_lt.mp h1)
  exact cases_false Cx hbd hs hFx hZx

end NahmDR.Soft24
