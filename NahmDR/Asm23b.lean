import NahmDR.Asm23a
import NahmDR.Ndc23
import NahmDR.Cap23

/-!
# Section 23.9: the count for `b ≢ 0`

"A complete classification of modular Nahm sums of rank two" (arXiv:2611.12868), Lemma 23.9 and
Theorem 23.1 for the residue rows of `M23` with `b` a unit.

A place with a small determinant is a fold (`q_A(h)` a unit: Lemma 23.6 gives `b̄Ū = h̄V̄`, so
`h̄ = b̄Ū/V̄`; at most two places by `Soft22.soft_core`) or critical (`q̄_A(h̄) = 0`: `h̄` is the
critical root, `Cap23.crit_res`; at most `cap` places by `Cap23.soft_cap`). The fold excludes a
determinant-unit place (`excl_UF`). Over a cyclotomic critical pair the cap drops by one
(`Cyc23.cyc_removal`). The configuration of four critical places at a cap-five row and one fold
is excluded by Theorem 23.4 (`Ndc23.depth_compare`) against the barrier at the critical places
(`Con23.barrier_point`) and the fold depth (`Con23.fold_point`).
-/

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option synthInstance.maxHeartbeats 200000

open NahmDR.Strassmann NahmDR.Branch7 NahmDR.Res22 NahmDR.R2

namespace NahmDR.Asm23

/-! ## Finite facts -/

theorem capChk_of {a0 b0 d0 : ℕ} (hM : Cen23.inM a0 b0 d0 = true) (hb : b0 ≠ 0) :
    Cap23.capChk a0 b0 d0 = true := by
  have hmem : (a0, b0, d0) ∈ Cen23.M23 := by
    unfold Cen23.inM at hM
    exact of_decide_eq_true hM
  have hchk := Cap23.capAll_ok
  unfold Cap23.capAll at hchk
  have h := List.all_eq_true.mp hchk (a0, b0, d0) hmem
  simp only [Bool.or_eq_true, decide_eq_true_eq] at h
  rcases h with h | h
  · exact absurd h hb
  · exact h

theorem capChk_facts {a b d : ℕ} (h : Cap23.capChk a b d = true) :
    Cap23.splitZ (a : ZMod 7) (b : ZMod 7) (d : ZMod 7) = true ∧
      Cap23.rootsOK (a : ZMod 7) (b : ZMod 7) (d : ZMod 7) = true ∧
      (Cap23.hasCritZ (a : ZMod 7) (b : ZMod 7) (d : ZMod 7) = true →
        Cap23.critZ (a : ZMod 7) (b : ZMod 7) (d : ZMod 7) ≠ 0 ∧
        Cap23.capZ (a : ZMod 7) (b : ZMod 7) (d : ZMod 7) ≤ 5 ∧
        Cap23.Pg (Cap23.capZ (a : ZMod 7) (b : ZMod 7) (d : ZMod 7)) (a : ZMod 7) (b : ZMod 7)
          (d : ZMod 7) (Cap23.critX (a : ZMod 7) (b : ZMod 7) (d : ZMod 7))
          (Cap23.critY (a : ZMod 7) (b : ZMod 7) (d : ZMod 7)) ≠ 0) := by
  unfold Cap23.capChk at h
  rw [Bool.and_eq_true, Bool.and_eq_true] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  refine ⟨h1, h2, fun hc => ?_⟩
  rw [hc, Bool.not_true, Bool.false_or, Bool.and_eq_true, Bool.and_eq_true] at h3
  obtain ⟨⟨h4, h5⟩, h6⟩ := h3
  exact ⟨of_decide_eq_true h4, of_decide_eq_true h5, of_decide_eq_true h6⟩

theorem six_of_cap {a0 b0 d0 : ℕ} (hM : Cen23.inM a0 b0 d0 = true) (hb : b0 ≠ 0)
    (hc : Cap23.hasCritZ (a0 : ZMod 7) (b0 : ZMod 7) (d0 : ZMod 7) = true)
    (h5 : Cap23.capZ (a0 : ZMod 7) (b0 : ZMod 7) (d0 : ZMod 7) = 5) :
    (a0, b0, d0) ∈ Cap23.six23 := by
  have hmem : (a0, b0, d0) ∈ Cen23.M23 := by
    unfold Cen23.inM at hM
    exact of_decide_eq_true hM
  have hchk := Cap23.sixChk_ok
  unfold Cap23.sixChk at hchk
  have h := List.all_eq_true.mp hchk (a0, b0, d0) hmem
  simp only [Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq, decide_eq_decide] at h
  rcases h with h | h
  · exact absurd h hb
  · exact h.mp ⟨hc, h5⟩

theorem capZ_pos : ∀ a b d : ZMod 7, 1 ≤ Cap23.capZ a b d := by
  native_decide

theorem six_crit : ∀ t ∈ Cap23.six23,
    Cap23.critX (t.1 : ZMod 7) (t.2.1 : ZMod 7) (t.2.2 : ZMod 7) =
        ((Ndc23.cyc6 t.2.1).1 : ZMod 7) ∧
      Cap23.critY (t.1 : ZMod 7) (t.2.1 : ZMod 7) (t.2.2 : ZMod 7) =
        ((Ndc23.cyc6 t.2.1).1 : ZMod 7) := by
  native_decide

theorem critY_eq : ∀ a b d : ZMod 7,
    Cap23.critY a b d = b ^ 2 * Cap23.critZ a b d ^ 5 - d := by
  native_decide

theorem opp_x_ne : ∀ p q : ZMod 7, p + q = 6 → (p = 2 ∨ p = 4) → p - q ≠ 0 := by
  native_decide

theorem nat_zmod_ne_zero : ∀ n : Fin 7, n.val ≠ 0 → ((n.val : ℕ) : ZMod 7) ≠ 0 := by
  native_decide

theorem cyc6_sum (b0 : ℕ) :
    ((Ndc23.cyc6 b0).1 : ZMod 7) + ((Ndc23.cyc6 b0).2 : ZMod 7) = 6 := by
  unfold Ndc23.cyc6
  split_ifs
  · decide
  · decide

theorem opp_snd {P Q : ZMod 7 × ZMod 7} (h : Cyc23.Opp P Q) :
    (Q.1 = 2 ∨ Q.1 = 4) ∧ (Q.2 = 2 ∨ Q.2 = 4) := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  constructor
  · rcases h2 with h2 | h2
    · right
      linear_combination h1 - h2
    · left
      linear_combination h1 - h2
  · rcases h4 with h4 | h4
    · right
      linear_combination h3 - h4
    · left
      linear_combination h3 - h4

/-! ## Residue computations -/

/-- `y = c/z` in `k₇` by Fermat. -/
theorem solve_lin {hb y : k7} {z c : ZMod 7} (hz : z ≠ 0) (eh : hb = φ7 z)
    (e : hb * y = φ7 c) : y = φ7 (c * z ^ 5) := by
  have h5 : φ7 z * φ7 (z ^ 5) = 1 := by
    rw [← RingHom.map_mul φ7, mul_comm, Asm22.fermat7 z hz, RingHom.map_one φ7]
  rw [RingHom.map_mul φ7, ← e, eh]
  linear_combination (-y) * h5

/-- The norms of `x` and `1 - x` from those of `X` and `1 + X`. -/
theorem prod_x_norm {ι : Type*} [Fintype ι] (xc Xc : ι → C7)
    (hXx : ∀ i, Xc i * (1 - xc i) = xc i) (nX : ∏ i, Xc i = 1 ∨ ∏ i, Xc i = -1)
    (nX1 : ∏ i, (1 + Xc i) = 1 ∨ ∏ i, (1 + Xc i) = -1) :
    (∏ i, xc i = 1 ∨ ∏ i, xc i = -1) ∧ (∏ i, (1 - xc i) = 1 ∨ ∏ i, (1 - xc i) = -1) := by
  have e1 : ∀ i, xc i * (1 + Xc i) = Xc i := fun i => by linear_combination -(hXx i)
  have e2 : ∀ i, (1 - xc i) * (1 + Xc i) = 1 := fun i => by linear_combination hXx i
  have p1 : (∏ i, xc i) * ∏ i, (1 + Xc i) = ∏ i, Xc i := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun i _ => e1 i
  have p2 : (∏ i, (1 - xc i)) * ∏ i, (1 + Xc i) = 1 := by
    rw [← Finset.prod_mul_distrib]
    calc ∏ i, (1 - xc i) * (1 + Xc i) = ∏ _i : ι, (1 : C7) :=
          Finset.prod_congr rfl fun i _ => e2 i
      _ = 1 := Finset.prod_const_one
  constructor
  · rcases nX1 with h | h <;> rcases nX with h' | h' <;> rw [h, h'] at p1
    · left
      linear_combination p1
    · right
      linear_combination p1
    · right
      linear_combination -p1
    · left
      linear_combination -p1
  · rcases nX1 with h | h <;> rw [h] at p2
    · left
      linear_combination p2
    · right
      linear_combination -p2

/-- A product over the places split into four places and one place. -/
theorem prod_split {ι : Type*} [Fintype ι] [DecidableEq ι] (g : ι → C7) (Cs : Finset ι)
    (f : ι) (hcov : ∀ i, i ∈ Cs ∨ i = f) (hf : f ∉ Cs) (e : Fin 4 ≃ Cs) :
    ∏ i, g i = (∏ k, g (e k)) * g f := by
  have huniv : (Finset.univ : Finset ι) = insert f Cs := by
    ext i
    simp only [Finset.mem_univ, Finset.mem_insert, true_iff]
    rcases hcov i with h | h
    · exact Or.inr h
    · exact Or.inl h
  rw [huniv, Finset.prod_insert hf, mul_comm]
  congr 1
  rw [← Finset.prod_coe_sort Cs g]
  exact (Equiv.prod_comp e (fun i : Cs => g i)).symm

/-! ## The count -/

set_option maxHeartbeats 8000000 in
/-- **Lemma 23.9 for `b ≢ 0`.** -/
theorem core_bunit {ι : Type*} [Fintype ι] [DecidableEq ι] {m : ℕ} {α β δ : ℤ}
    (hm : Nat.Coprime 7 m) {a b d B C r θ : C7} {βr : ℝ}
    (qB : Lemma223.IsRat B) (qC : Lemma223.IsRat C) (qr : Lemma223.IsRat r)
    (qa : Lemma223.IsRat a) (qb : Lemma223.IsRat b) (qd : Lemma223.IsRat d)
    (ha : a * m = α) (hb : b * m = β) (hd : d * m = δ)
    {a0 b0 d0 u0 v0 : ℕ} (ha0 : a0 < 7) (hb0 : b0 < 7) (hd0 : d0 < 7)
    (ca : ‖a - (a0 : C7)‖ < 1) (cb : ‖b - (b0 : C7)‖ < 1) (cd : ‖d - (d0 : C7)‖ < 1)
    (cu : ‖θ * B - (u0 : C7)‖ < 1) (cv : ‖θ * C - (v0 : C7)‖ < 1)
    (hM : Cen23.inM a0 b0 d0 = true) (hbz : b0 ≠ 0) (hβ : 7 ≤ βr) (hθ : ‖θ‖ * βr = 1)
    (hB : ‖B‖ ≤ βr) (hC : ‖C‖ ≤ βr) (hprim : ‖θ * B‖ = 1 ∨ ‖θ * C‖ = 1)
    (xc yc Xc Yc : ι → C7)
    (hpt : ∀ i, Asm22.PtFacts a b d B C r m α β δ (xc i) (yc i) (Xc i) (Yc i))
    (hinj : ∀ i j, xc i = xc j → yc i = yc j → i = j)
    (hunit : ∀ i j, ‖hessDet a b d (Xc i) (Yc i)‖ = 1 → ‖hessDet a b d (Xc j) (Yc j)‖ = 1 →
      i = j)
    (nX : ∏ i, Xc i = 1 ∨ ∏ i, Xc i = -1)
    (nX1 : ∏ i, (1 + Xc i) = 1 ∨ ∏ i, (1 + Xc i) = -1)
    (nY : ∏ i, Yc i = 1 ∨ ∏ i, Yc i = -1)
    (nY1 : ∏ i, (1 + Yc i) = 1 ∨ ∏ i, (1 + Yc i) = -1)
    (hcx : ∀ i, xc i ^ 2 - xc i + 1 ≠ 0) (hcy : ∀ i, yc i ^ 2 - yc i + 1 ≠ 0) :
    Fintype.card ι ≤ 4 := by
  classical
  have ia : ‖a‖ ≤ 1 := Cen22.int_of_cong ca
  have ib : ‖b‖ ≤ 1 := Cen22.int_of_cong cb
  have id : ‖d‖ ≤ 1 := Cen22.int_of_cong cd
  have iu : ‖θ * B‖ ≤ 1 := Cen22.int_of_cong cu
  have iv : ‖θ * C‖ ≤ 1 := Cen22.int_of_cong cv
  have hβ1' : (1 : ℝ) < βr := by linarith
  have hβ0 : (0 : ℝ) < βr := by linarith
  -- the elements of the unit disc
  obtain ⟨aO, eaO⟩ : ∃ aO : O7, (aO : C7) = a := ⟨oc a ia, rfl⟩
  obtain ⟨bO, ebO⟩ : ∃ bO : O7, (bO : C7) = b := ⟨oc b ib, rfl⟩
  obtain ⟨dO, edO⟩ : ∃ dO : O7, (dO : C7) = d := ⟨oc d id, rfl⟩
  obtain ⟨uO, euO⟩ : ∃ uO : O7, (uO : C7) = θ * B := ⟨oc (θ * B) iu, rfl⟩
  obtain ⟨vO, evO⟩ : ∃ vO : O7, (vO : C7) = θ * C := ⟨oc (θ * C) iv, rfl⟩
  obtain ⟨XO, eXO⟩ : ∃ XO : ι → O7, ∀ i, (XO i : C7) = Xc i :=
    ⟨fun i => oc (Xc i) (le_of_eq (hpt i).uX), fun i => rfl⟩
  obtain ⟨YO, eYO⟩ : ∃ YO : ι → O7, ∀ i, (YO i : C7) = Yc i :=
    ⟨fun i => oc (Yc i) (le_of_eq (hpt i).uY), fun i => rfl⟩
  have ra : res aO = φ7 (a0 : ZMod 7) := res_of_cong (by rw [eaO]; exact ca)
  have rb : res bO = φ7 (b0 : ZMod 7) := res_of_cong (by rw [ebO]; exact cb)
  have rd : res dO = φ7 (d0 : ZMod 7) := res_of_cong (by rw [edO]; exact cd)
  have ru : res uO = φ7 (u0 : ZMod 7) := res_of_cong (by rw [euO]; exact cu)
  have rv : res vO = φ7 (v0 : ZMod 7) := res_of_cong (by rw [evO]; exact cv)
  -- `b` is a unit
  have hb0z : (b0 : ZMod 7) ≠ 0 := nat_zmod_ne_zero ⟨b0, hb0⟩ hbz
  have rb0 : res bO ≠ 0 := by
    rw [rb]
    exact fun h => hb0z (φ7_injective (h.trans (RingHom.map_zero φ7).symm))
  have ub : ‖b‖ = 1 := by
    rw [← ebO]
    exact res_ne_zero.mp rb0
  have hβ1 : ‖(β : C7)‖ = 1 := by
    rw [← hb, norm_mul, ub, C7.norm_natCast_eq_one hm, one_mul]
  -- the checks of the row
  obtain ⟨hs, hok, hcrit⟩ := capChk_facts (capChk_of hM hbz)
  -- the residue letters
  have hX0 : ∀ i, res (XO i) ≠ 0 := fun i =>
    res_ne_zero.mpr (by rw [eXO]; exact (hpt i).uX)
  have hY0 : ∀ i, res (YO i) ≠ 0 := fun i =>
    res_ne_zero.mpr (by rw [eYO]; exact (hpt i).uY)
  have eX1 : ∀ i, ((1 + XO i : O7) : C7) = 1 + Xc i := fun i => by
    show (1 : C7) + (XO i : C7) = 1 + Xc i
    rw [eXO]
  have eY1 : ∀ i, ((1 + YO i : O7) : C7) = 1 + Yc i := fun i => by
    show (1 : C7) + (YO i : C7) = 1 + Yc i
    rw [eYO]
  have hX10 : ∀ i, 1 + res (XO i) ≠ 0 := fun i => by
    rw [← res_one_add]
    exact res_ne_zero.mpr (by rw [eX1]; exact (hpt i).uX1)
  have hY10 : ∀ i, 1 + res (YO i) ≠ 0 := fun i => by
    rw [← res_one_add]
    exact res_ne_zero.mpr (by rw [eY1]; exact (hpt i).uY1)
  -- the residue of `h = a + X`
  obtain ⟨hbar, ehb⟩ : ∃ hbar : ι → k7, ∀ i, hbar i = res aO + res (XO i) :=
    ⟨fun i => res aO + res (XO i), fun i => rfl⟩
  have iD : ∀ i, ‖hessDet a b d (Xc i) (Yc i)‖ ≤ 1 := by
    intro i
    unfold hessDet
    exact Cubic22.i_sub (Cubic22.i_mul (Cubic22.i_add ia (le_of_eq (hpt i).uX))
      (Cubic22.i_add id (le_of_eq (hpt i).uY))) (Cubic22.i_pow ib 2)
  have keyD : ∀ i, ‖hessDet a b d (Xc i) (Yc i)‖ ≠ 1 →
      ‖hessDet a b d (Xc i) (Yc i)‖ < 1 ∧ hbar i * (res dO + res (YO i)) = res bO ^ 2 := by
    intro i hi
    have sD : ‖hessDet a b d (Xc i) (Yc i)‖ < 1 := lt_of_le_of_ne (iD i) hi
    refine ⟨sD, ?_⟩
    rw [ehb i]
    exact Asm22.t_hess eaO ebO edO (eXO i) (eYO i) sD
  have hbne : ∀ i, ‖hessDet a b d (Xc i) (Yc i)‖ ≠ 1 → hbar i ≠ 0 := by
    intro i hi h0
    have h := (keyD i hi).2
    rw [h0, zero_mul] at h
    have e0 : res bO * res bO = 0 := by
      rw [← pow_two]
      exact h.symm
    rcases mul_eq_zero.mp e0 with h' | h'
    · exact rb0 h'
    · exact rb0 h'
  have cubC : ∀ i, ∃ z : O7, (z : C7) = Cubic22.qcub a b d (a + Xc i) ∧
      res z = Cubic22.qcub (φ7 (a0 : ZMod 7)) (φ7 (b0 : ZMod 7)) (φ7 (d0 : ZMod 7))
        (hbar i) := by
    intro i
    obtain ⟨z, hz1, hz2⟩ := Asm22.t_qcub eaO ebO edO (eXO i)
    refine ⟨z, hz1, ?_⟩
    rw [hz2, Cubic22.qcub_eq, ehb i, ra, rb, rd]
  -- the fold residue `h̄ = b̄Ū/V̄`
  obtain ⟨hzF, hzFdef⟩ : ∃ z : ZMod 7, z = (b0 : ZMod 7) * u0 * v0 ^ 5 := ⟨_, rfl⟩
  have foldF : ∀ i, ‖hessDet a b d (Xc i) (Yc i)‖ ≠ 1 →
      ‖Cubic22.qcub a b d (a + Xc i)‖ = 1 →
      res vO ≠ 0 ∧ hbar i * res vO = res bO * res uO ∧ hbar i = φ7 hzF := by
    intro i hi hq
    obtain ⟨sD, -⟩ := keyD i hi
    have uh : ‖a + Xc i‖ = 1 :=
      Iface22.unit_h ia ub id (le_of_eq (hpt i).uX) (le_of_eq (hpt i).uY) sD
    obtain ⟨f1, -, f3, -, -⟩ := Con23.fold_point ib uh (le_of_eq (hpt i).uX)
      (le_of_eq (hpt i).uY) hq (hpt i).hD0 sD hβ1' hθ iu hprim (hpt i).h1
      ((hpt i).hl 2 (by simp)) ((hpt i).hl 3 (by simp))
    obtain ⟨z, hz1, hz2⟩ := Asm22.t_soft ebO euO evO eaO (eXO i)
    have hz0 : res z = 0 := res_small (by rw [hz1]; exact lt_of_le_of_lt f1 sD)
    have hu0 : res uO ≠ 0 := res_ne_zero.mpr (by rw [euO]; exact f3)
    have rel : hbar i * res vO = res bO * res uO := by
      rw [ehb i]
      linear_combination hz2 - hz0
    have hv0 : res vO ≠ 0 := by
      intro h0
      rw [h0, mul_zero] at rel
      rcases mul_eq_zero.mp rel.symm with h | h
      · exact rb0 h
      · exact hu0 h
    have hv0z : (v0 : ZMod 7) ≠ 0 := by
      intro h
      apply hv0
      rw [rv, h, RingHom.map_zero φ7]
    refine ⟨hv0, rel, ?_⟩
    have rel' : φ7 (v0 : ZMod 7) * hbar i = φ7 ((b0 : ZMod 7) * u0) := by
      rw [RingHom.map_mul φ7, ← rb, ← ru, ← rv, mul_comm]
      exact rel
    rw [hzFdef]
    exact solve_lin hv0z rfl rel'
  obtain ⟨PF, hPFdef⟩ : ∃ P : ZMod 7 × ZMod 7,
      P = (hzF - a0, (b0 : ZMod 7) ^ 2 * hzF ^ 5 - d0) := ⟨_, rfl⟩
  have hPF1 : PF.1 = hzF - (a0 : ZMod 7) := congrArg Prod.fst hPFdef
  have hPF2 : PF.2 = (b0 : ZMod 7) ^ 2 * hzF ^ 5 - (d0 : ZMod 7) := congrArg Prod.snd hPFdef
  have foldRes : ∀ i, ‖hessDet a b d (Xc i) (Yc i)‖ ≠ 1 →
      ‖Cubic22.qcub a b d (a + Xc i)‖ = 1 →
      res (XO i) = φ7 PF.1 ∧ res (YO i) = φ7 PF.2 := by
    intro i hi hq
    obtain ⟨-, -, hh⟩ := foldF i hi hq
    have hzF0 : hzF ≠ 0 := by
      intro h0
      apply hbne i hi
      rw [hh, h0, RingHom.map_zero φ7]
    constructor
    · rw [hPF1, RingHom.map_sub φ7, ← hh, ehb i, ra]
      ring
    · have e := (keyD i hi).2
      rw [hh] at e
      have e2 : φ7 hzF * (res dO + res (YO i)) = φ7 ((b0 : ZMod 7) ^ 2) := by
        rw [e, RingHom.map_pow φ7, rb]
      have e3 := solve_lin hzF0 rfl e2
      rw [hPF2, RingHom.map_sub φ7, ← e3, rd]
      ring
  -- the critical residue
  obtain ⟨PC, hPCdef⟩ : ∃ P : ZMod 7 × ZMod 7,
      P = (Cap23.critX (a0 : ZMod 7) (b0 : ZMod 7) (d0 : ZMod 7),
        Cap23.critY (a0 : ZMod 7) (b0 : ZMod 7) (d0 : ZMod 7)) := ⟨_, rfl⟩
  have hPC1 : PC.1 = Cap23.critX (a0 : ZMod 7) (b0 : ZMod 7) (d0 : ZMod 7) :=
    congrArg Prod.fst hPCdef
  have hPC2 : PC.2 = Cap23.critY (a0 : ZMod 7) (b0 : ZMod 7) (d0 : ZMod 7) :=
    congrArg Prod.snd hPCdef
  have critF : ∀ i, ‖hessDet a b d (Xc i) (Yc i)‖ ≠ 1 →
      ‖Cubic22.qcub a b d (a + Xc i)‖ ≠ 1 →
      Cap23.hasCritZ (a0 : ZMod 7) (b0 : ZMod 7) (d0 : ZMod 7) = true ∧
        hbar i = φ7 (Cap23.critZ (a0 : ZMod 7) (b0 : ZMod 7) (d0 : ZMod 7)) := by
    intro i hi hq
    obtain ⟨sD, hessi⟩ := keyD i hi
    obtain ⟨z, hz1, hz2⟩ := cubC i
    have hz0 : res z = 0 := by
      by_contra h
      apply hq
      rw [← hz1]
      exact res_ne_zero.mp h
    have hq0 : Cubic22.qcub (φ7 (a0 : ZMod 7)) (φ7 (b0 : ZMod 7)) (φ7 (d0 : ZMod 7))
        (hbar i) = 0 := hz2.symm.trans hz0
    have eh : hbar i = φ7 (a0 : ZMod 7) + res (XO i) := by rw [ehb i, ra]
    have hD : hbar i * (φ7 (d0 : ZMod 7) + res (YO i)) = φ7 (b0 : ZMod 7) ^ 2 := by
      rw [← rd, ← rb]
      exact hessi
    exact Cap23.crit_res hs hok hb0z eh hD hq0 (hX0 i) (hX10 i) (hY0 i) (hY10 i)
  have critRes : ∀ i, ‖hessDet a b d (Xc i) (Yc i)‖ ≠ 1 →
      ‖Cubic22.qcub a b d (a + Xc i)‖ ≠ 1 →
      res (XO i) = φ7 PC.1 ∧ res (YO i) = φ7 PC.2 := by
    intro i hi hq
    obtain ⟨hc, hh⟩ := critF i hi hq
    obtain ⟨hz0, -, -⟩ := hcrit hc
    constructor
    · rw [hPC1, Cap23.critX, RingHom.map_sub φ7, ← hh, ehb i, ra]
      ring
    · have e := (keyD i hi).2
      rw [hh] at e
      have e2 : φ7 (Cap23.critZ (a0 : ZMod 7) (b0 : ZMod 7) (d0 : ZMod 7)) *
          (res dO + res (YO i)) = φ7 ((b0 : ZMod 7) ^ 2) := by
        rw [e, RingHom.map_pow φ7, rb]
      have e3 := solve_lin hz0 rfl e2
      rw [hPC2, critY_eq, RingHom.map_sub φ7, ← e3, rd]
      ring
  -- the cap of the critical class
  obtain ⟨capc, hcapc, hcap5⟩ : ∃ capc : ℕ,
      (Cap23.hasCritZ (a0 : ZMod 7) (b0 : ZMod 7) (d0 : ZMod 7) = true →
        capc = Cap23.capZ (a0 : ZMod 7) (b0 : ZMod 7) (d0 : ZMod 7)) ∧ capc ≤ 5 := by
    by_cases hc : Cap23.hasCritZ (a0 : ZMod 7) (b0 : ZMod 7) (d0 : ZMod 7) = true
    · exact ⟨_, fun _ => rfl, (hcrit hc).2.1⟩
    · exact ⟨0, fun h => absurd h hc, Nat.zero_le _⟩
  -- the classes
  let F : Finset ι := Finset.univ.filter fun i =>
    ‖hessDet a b d (Xc i) (Yc i)‖ ≠ 1 ∧ ‖Cubic22.qcub a b d (a + Xc i)‖ = 1
  let Cs : Finset ι := Finset.univ.filter fun i =>
    ‖hessDet a b d (Xc i) (Yc i)‖ ≠ 1 ∧ ‖Cubic22.qcub a b d (a + Xc i)‖ ≠ 1
  have hF : ∀ i, i ∈ F ↔
      ‖hessDet a b d (Xc i) (Yc i)‖ ≠ 1 ∧ ‖Cubic22.qcub a b d (a + Xc i)‖ = 1 := fun i => by
    simp only [F, Finset.mem_filter, Finset.mem_univ, true_and]
  have hCs : ∀ i, i ∈ Cs ↔
      ‖hessDet a b d (Xc i) (Yc i)‖ ≠ 1 ∧ ‖Cubic22.qcub a b d (a + Xc i)‖ ≠ 1 := fun i => by
    simp only [Cs, Finset.mem_filter, Finset.mem_univ, true_and]
  have hsmall : ∀ i, ‖hessDet a b d (Xc i) (Yc i)‖ ≠ 1 → i ∈ F ∨ i ∈ Cs := by
    intro i hi
    by_cases hq : ‖Cubic22.qcub a b d (a + Xc i)‖ = 1
    · exact Or.inl ((hF i).mpr ⟨hi, hq⟩)
    · exact Or.inr ((hCs i).mpr ⟨hi, hq⟩)
  have hCD : ∀ i ∈ Cs, ‖hessDet a b d (Xc i) (Yc i)‖ < 1 := fun i hi =>
    (keyD i ((hCs i).mp hi).1).1
  have resF : ∀ i ∈ F, res (XO i) = φ7 PF.1 ∧ res (YO i) = φ7 PF.2 := fun i hi =>
    foldRes i ((hF i).mp hi).1 ((hF i).mp hi).2
  have resC : ∀ i ∈ Cs, res (XO i) = φ7 PC.1 ∧ res (YO i) = φ7 PC.2 := fun i hi =>
    critRes i ((hCs i).mp hi).1 ((hCs i).mp hi).2
  -- the fold class has at most two places
  have hF2 : F.card ≤ 2 := by
    rcases F.eq_empty_or_nonempty with h0 | ⟨j, hj⟩
    · rw [h0]
      simp
    · have hjF := (hF j).mp hj
      have hresF : ∀ i ∈ F, res (XO i) = res (XO j) ∧ res (YO i) = res (YO j) := by
        intro i hi
        exact ⟨(resF i hi).1.trans (resF j hj).1.symm, (resF i hi).2.trans (resF j hj).2.symm⟩
      obtain ⟨P, cardP, hp0, hP⟩ :=
        disc_points xc yc Xc Yc XO YO eXO eYO hpt hinj F j hj hresF
      have sc := Soft22.soft_core hm hβ1 ha hb hd P (xc j) (yc j) hp0 hP (hpt j).hXx
        (hpt j).hYy (keyD j hjF.1).1
      rw [← cardP]
      exact sc.1 hjF.2
  -- the critical class has at most `cap` places
  have hCcap : Cs.card ≤ capc := by
    rcases Cs.eq_empty_or_nonempty with h0 | ⟨j, hj⟩
    · rw [h0]
      simp
    · have hjC := (hCs j).mp hj
      obtain ⟨hc, -⟩ := critF j hjC.1 hjC.2
      obtain ⟨-, -, hPg⟩ := hcrit hc
      rw [hcapc hc]
      have hresC : ∀ i ∈ Cs, res (XO i) = res (XO j) ∧ res (YO i) = res (YO j) := by
        intro i hi
        exact ⟨(resC i hi).1.trans (resC j hj).1.symm, (resC i hi).2.trans (resC j hj).2.symm⟩
      obtain ⟨P, cardP, hp0, hP⟩ :=
        disc_points xc yc Xc Yc XO YO eXO eYO hpt hinj Cs j hj hresC
      have rXj : res (XO j) = φ7 (Cap23.critX (a0 : ZMod 7) (b0 : ZMod 7) (d0 : ZMod 7)) :=
        (resC j hj).1.trans (congrArg φ7 hPC1)
      have rYj : res (YO j) = φ7 (Cap23.critY (a0 : ZMod 7) (b0 : ZMod 7) (d0 : ZMod 7)) :=
        (resC j hj).2.trans (congrArg φ7 hPC2)
      have hPj : ‖Cap23.Pg (Cap23.capZ (a0 : ZMod 7) (b0 : ZMod 7) (d0 : ZMod 7)) a b d
          (Xc j) (Yc j)‖ = 1 := by
        have h := Cap23.norm_Pg ra rb rd rXj rYj hPg
        rwa [eaO, ebO, edO, eXO, eYO] at h
      rw [← cardP]
      exact Cap23.soft_cap hm hβ1 ha hb hd P (xc j) (yc j) hp0 hP (hpt j).hXx (hpt j).hYy
        (capZ_pos _ _ _) hPj
  -- the fold and critical pairs differ
  have hPFC : F.Nonempty → Cs.Nonempty → PF ≠ PC := by
    rintro ⟨i, hi⟩ ⟨j, hj⟩ hPF
    have hiF := (hF i).mp hi
    have hjC := (hCs j).mp hj
    have ex : res (XO i) = res (XO j) := by
      rw [(resF i hi).1, (resC j hj).1, hPF]
    have hb_eq : hbar i = hbar j := by rw [ehb i, ehb j, ex]
    obtain ⟨zi, hzi1, hzi2⟩ := cubC i
    obtain ⟨zj, hzj1, hzj2⟩ := cubC j
    have hi0 : res zi ≠ 0 := res_ne_zero.mpr (by rw [hzi1]; exact hiF.2)
    have hj0 : res zj = 0 := by
      by_contra h
      apply hjC.2
      rw [← hzj1]
      exact res_ne_zero.mp h
    apply hi0
    rw [hzi2, hb_eq, ← hzj2, hj0]
  -- the fold excludes a determinant-unit place
  have hUF : ∀ u, ‖hessDet a b d (Xc u) (Yc u)‖ = 1 → F = ∅ := by
    intro u hu
    by_contra hne
    obtain ⟨f, hf⟩ := Finset.nonempty_iff_ne_empty.mpr hne
    have hfF := (hF f).mp hf
    obtain ⟨sD, -⟩ := keyD f hfF.1
    have uh : ‖a + Xc f‖ = 1 :=
      Iface22.unit_h ia ub id (le_of_eq (hpt f).uX) (le_of_eq (hpt f).uY) sD
    exact excl_UF qB qC qr ha0 hb0 hd0 hM ca cb cd hβ hθ hB hC hprim (le_of_eq (hpt f).uX)
      (le_of_eq (hpt f).uY) uh hfF.2 (hpt f).hD0 sD (hpt f).h1 ((hpt f).hl 2 (by simp))
      ((hpt f).hl 3 (by simp)) (hpt u).uX (hpt u).uX1 (hpt u).uY (hpt u).uY1 hu (hpt u).h1
      ((hpt u).hl 2 (by simp)) ((hpt u).hl 3 (by simp))
  -- cyclotomic removal at the critical pair
  have hrem : F.Nonempty → Cs.Nonempty → Cyc23.Opp PF PC → Cs.card + 1 ≤ capc := by
    rintro - ⟨j, hj⟩ hopp
    have hjC := (hCs j).mp hj
    obtain ⟨hc, -⟩ := critF j hjC.1 hjC.2
    obtain ⟨-, -, hPg⟩ := hcrit hc
    rw [hcapc hc]
    obtain ⟨hcy1, hcy2⟩ := opp_snd hopp
    obtain ⟨c1, hc1, e1⟩ := cyc_nat hcy1
    obtain ⟨c2, hc2, e2⟩ := cyc_nat hcy2
    have hcX : Cap23.critX (a0 : ZMod 7) (b0 : ZMod 7) (d0 : ZMod 7) = (c1 : ZMod 7) :=
      hPC1.symm.trans e1
    have hcY : Cap23.critY (a0 : ZMod 7) (b0 : ZMod 7) (d0 : ZMod 7) = (c2 : ZMod 7) :=
      hPC2.symm.trans e2
    have hS : ∀ p ∈ Cs.image (fun i => (xc i, yc i)), ‖p.1‖ = 1 ∧ ‖1 - p.1‖ = 1 ∧
        ‖p.2‖ = 1 ∧ ‖1 - p.2‖ = 1 ∧
        (1 - p.1) ^ m = p.1 ^ α * p.2 ^ β ∧ (1 - p.2) ^ m = p.1 ^ β * p.2 ^ δ ∧
        ‖p.1 / (1 - p.1) - (c1 : C7)‖ < 1 ∧ ‖p.2 / (1 - p.2) - (c2 : C7)‖ < 1 ∧
        p.1 ^ 2 - p.1 + 1 ≠ 0 := by
      intro p hp
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hp
      obtain ⟨eX, eY⟩ := resC i hi
      have rX : ‖Xc i - (c1 : C7)‖ < 1 := by
        have h := res_nat_iff.mp (eX.trans (congrArg φ7 e1))
        rwa [eXO] at h
      have rY : ‖Yc i - (c2 : C7)‖ < 1 := by
        have h := res_nat_iff.mp (eY.trans (congrArg φ7 e2))
        rwa [eYO] at h
      refine ⟨(hpt i).ux, (hpt i).u1x, (hpt i).uy, (hpt i).u1y, (hpt i).E1, (hpt i).E2, ?_, ?_,
        hcx i⟩
      · show ‖xc i / (1 - xc i) - (c1 : C7)‖ < 1
        rw [← Ndc23.X_eq (hpt i).hXx (hpt i).u1x]
        exact rX
      · show ‖yc i / (1 - yc i) - (c2 : C7)‖ < 1
        rw [← Ndc23.X_eq (hpt i).hYy (hpt i).u1y]
        exact rY
    have cardS : (Cs.image fun i => (xc i, yc i)).card = Cs.card :=
      Finset.card_image_of_injOn fun i _ i' _ e =>
        hinj i i' (congrArg Prod.fst e) (congrArg Prod.snd e)
    have hP : ∀ X Y : C7, ‖X‖ ≤ 1 → ‖Y‖ ≤ 1 → ‖X - (c1 : C7)‖ < 1 → ‖Y - (c2 : C7)‖ < 1 →
        ‖Cap23.Pg (Cap23.capZ (a0 : ZMod 7) (b0 : ZMod 7) (d0 : ZMod 7)) a b d X Y‖ = 1 := by
      intro X Y iX iY hX hY
      have rX : res (oc X iX) = φ7 (Cap23.critX (a0 : ZMod 7) (b0 : ZMod 7) (d0 : ZMod 7)) := by
        rw [hcX]
        exact res_of_cong hX
      have rY : res (oc Y iY) = φ7 (Cap23.critY (a0 : ZMod 7) (b0 : ZMod 7) (d0 : ZMod 7)) := by
        rw [hcY]
        exact res_of_cong hY
      have h := Cap23.norm_Pg ra rb rd rX rY hPg
      rwa [eaO, ebO, edO, coe_oc, coe_oc] at h
    have hcr := Cyc23.cyc_removal hm hβ1 ha hb hd hc1 hc2 _ hS (capZ_pos _ _ _) hP
    rw [cardS] at hcr
    exact hcr
  -- Theorem 23.4 excludes four critical places and a fold
  have hT : F.card = 1 → Cs.card = 4 → (∀ i, ‖hessDet a b d (Xc i) (Yc i)‖ < 1) →
      Cyc23.Opp PF PC → False := by
    intro hF1 hC4 hall hopp
    obtain ⟨f, hFf⟩ := Finset.card_eq_one.mp hF1
    have hf : f ∈ F := by
      rw [hFf]
      exact Finset.mem_singleton_self f
    have hfF := (hF f).mp hf
    have hCne : Cs.Nonempty := Finset.card_pos.mp (by omega)
    have hr := hrem ⟨f, hf⟩ hCne hopp
    obtain ⟨j0, hj0⟩ := hCne
    have hj0C := (hCs j0).mp hj0
    obtain ⟨hc, -⟩ := critF j0 hj0C.1 hj0C.2
    obtain ⟨-, hc5, -⟩ := hcrit hc
    have h5 : Cap23.capZ (a0 : ZMod 7) (b0 : ZMod 7) (d0 : ZMod 7) = 5 := by
      rw [hcapc hc] at hr
      omega
    have hsix := six_of_cap hM hbz hc h5
    have scX : Cap23.critX (a0 : ZMod 7) (b0 : ZMod 7) (d0 : ZMod 7) =
        ((Ndc23.cyc6 b0).1 : ZMod 7) := (six_crit _ hsix).1
    have scY : Cap23.critY (a0 : ZMod 7) (b0 : ZMod 7) (d0 : ZMod 7) =
        ((Ndc23.cyc6 b0).1 : ZMod 7) := (six_crit _ hsix).2
    have hPC1' : PC.1 = ((Ndc23.cyc6 b0).1 : ZMod 7) := hPC1.trans scX
    have hPC2' : PC.2 = ((Ndc23.cyc6 b0).1 : ZMod 7) := hPC2.trans scY
    have hs6 := cyc6_sum b0
    have hPF1' : PF.1 = ((Ndc23.cyc6 b0).2 : ZMod 7) := by
      linear_combination hopp.1 - hPC1' - hs6
    have hPF2' : PF.2 = ((Ndc23.cyc6 b0).2 : ZMod 7) := by
      linear_combination hopp.2.2.1 - hPC2' - hs6
    -- the places
    have hcov : ∀ i, i ∈ Cs ∨ i = f := by
      intro i
      rcases hsmall i (hall i).ne with h | h
      · right
        rw [hFf] at h
        exact Finset.mem_singleton.mp h
      · exact Or.inl h
    have hfC : f ∉ Cs := fun h => ((hCs f).mp h).2 hfF.2
    obtain ⟨e⟩ : Nonempty (Fin 4 ≃ Cs) := ⟨(Finset.equivFinOfCardEq hC4).symm⟩
    -- the residue discs
    have rX : ∀ k, ‖Xc (e k) - (((Ndc23.cyc6 b0).1 : ℕ) : C7)‖ < 1 := by
      intro k
      have h := res_nat_iff.mp (((resC _ (e k).2).1).trans (congrArg φ7 hPC1'))
      rwa [eXO] at h
    have rY : ∀ k, ‖Yc (e k) - (((Ndc23.cyc6 b0).1 : ℕ) : C7)‖ < 1 := by
      intro k
      have h := res_nat_iff.mp (((resC _ (e k).2).2).trans (congrArg φ7 hPC2'))
      rwa [eYO] at h
    have rXf : ‖Xc f - (((Ndc23.cyc6 b0).2 : ℕ) : C7)‖ < 1 := by
      have h := res_nat_iff.mp (((resF f hf).1).trans (congrArg φ7 hPF1'))
      rwa [eXO] at h
    have rYf : ‖Yc f - (((Ndc23.cyc6 b0).2 : ℕ) : C7)‖ < 1 := by
      have h := res_nat_iff.mp (((resF f hf).2).trans (congrArg φ7 hPF2'))
      rwa [eYO] at h
    -- a coordinate determines the place in the critical class
    have cXY : ∀ i ∈ Cs, ∀ j ∈ Cs, ‖Xc i - Xc j‖ < 1 ∧ ‖Yc i - Yc j‖ < 1 := by
      intro i hi j hj
      have ex : res (XO i) = res (XO j) := (resC i hi).1.trans (resC j hj).1.symm
      have ey : res (YO i) = res (YO j) := (resC i hi).2.trans (resC j hj).2.symm
      constructor
      · have h := res_eq.mp ex
        rwa [eXO, eXO] at h
      · have h := res_eq.mp ey
        rwa [eYO, eYO] at h
    have injX : ∀ i ∈ Cs, ∀ j ∈ Cs, xc i = xc j → i = j := by
      intro i hi j hj hx
      obtain ⟨-, cY⟩ := cXY i hi j hj
      have ny : ‖yc i - yc j‖ < 1 :=
        Asm22.x_cong (hpt i).hYy (hpt j).hYy (hpt i).uY1 (hpt j).uY1 cY
      have E' : (1 - xc i) ^ m = xc i ^ α * yc j ^ β := by
        rw [hx]
        exact (hpt j).E1
      have hy := root_det hβ1 (Ndc23.ne_zero_of_norm_one (hpt i).ux) (hpt i).uy (hpt j).uy ny
        (hpt i).E1 E'
      exact hinj i j hx hy
    have injY : ∀ i ∈ Cs, ∀ j ∈ Cs, yc i = yc j → i = j := by
      intro i hi j hj hy
      obtain ⟨cX, -⟩ := cXY i hi j hj
      have nx : ‖xc i - xc j‖ < 1 :=
        Asm22.x_cong (hpt i).hXx (hpt j).hXx (hpt i).uX1 (hpt j).uX1 cX
      have E : (1 - yc i) ^ m = yc i ^ δ * xc i ^ β := by
        rw [mul_comm]
        exact (hpt i).E2
      have E' : (1 - yc i) ^ m = yc i ^ δ * xc j ^ β := by
        rw [mul_comm, hy]
        exact (hpt j).E2
      have hx := root_det hβ1 (Ndc23.ne_zero_of_norm_one (hpt i).uy) (hpt i).ux (hpt j).ux nx
        E E'
      exact hinj i j hx hy
    have hinjx : Function.Injective fun k => xc (e k) := by
      intro k k' hkk
      exact e.injective (Subtype.ext (injX _ (e k).2 _ (e k').2 hkk))
    have hinjy : Function.Injective fun k => yc (e k) := by
      intro k k' hkk
      exact e.injective (Subtype.ext (injY _ (e k).2 _ (e k').2 hkk))
    -- the norms
    obtain ⟨px, p1x⟩ := prod_x_norm xc Xc (fun i => (hpt i).hXx) nX nX1
    obtain ⟨-, p1y⟩ := prod_x_norm yc Yc (fun i => (hpt i).hYy) nY nY1
    have nx : (∏ k, xc (e k)) * xc f = 1 ∨ (∏ k, xc (e k)) * xc f = -1 := by
      rw [← prod_split xc Cs f hcov hfC e]
      exact px
    have n1x : (∏ k, (1 - xc (e k))) * (1 - xc f) = 1 ∨
        (∏ k, (1 - xc (e k))) * (1 - xc f) = -1 := by
      have h : ∏ i, (1 - xc i) = (∏ k, (1 - xc (e k))) * (1 - xc f) :=
        prod_split (fun i => 1 - xc i) Cs f hcov hfC e
      rw [← h]
      exact p1x
    have n1y : (∏ k, (1 - yc (e k))) * (1 - yc f) = 1 ∨
        (∏ k, (1 - yc (e k))) * (1 - yc f) = -1 := by
      have h : ∏ i, (1 - yc i) = (∏ k, (1 - yc (e k))) * (1 - yc f) :=
        prod_split (fun i => 1 - yc i) Cs f hcov hfC e
      rw [← h]
      exact p1y
    -- Theorem 23.4
    obtain ⟨k, hk⟩ := Ndc23.depth_compare hm qa qb qd ha hb hd ca cb cd hsix
      (x := fun k => xc (e k)) (y := fun k => yc (e k)) (X := fun k => Xc (e k))
      (Y := fun k => Yc (e k)) (xf := xc f) (yf := yc f) (Xf := Xc f) (Yf := Yc f)
      (fun k => sol_of_pt (hpt (e k))) (sol_of_pt (hpt f)) rX rY rXf rYf hinjx hinjy
      (fun k => hcx (e k)) (fun k => hcy (e k)) (hcx f) (hcy f) nx n1x n1y
    have hk' : ‖hessDet a b d (Xc f) (Yc f)‖ ≤ ‖hessDet a b d (Xc (e k)) (Yc (e k))‖ := hk
    -- the fold depth against the barrier
    have key : ∀ c ∈ Cs,
        ‖hessDet a b d (Xc f) (Yc f)‖ ≤ ‖hessDet a b d (Xc c) (Yc c)‖ → False := by
      intro c hcC hle
      have hcC' := (hCs c).mp hcC
      obtain ⟨sDc, -⟩ := keyD c hcC'.1
      obtain ⟨sDf, -⟩ := keyD f hfF.1
      have uhf : ‖a + Xc f‖ = 1 :=
        Iface22.unit_h ia ub id (le_of_eq (hpt f).uX) (le_of_eq (hpt f).uY) sDf
      have uhc : ‖a + Xc c‖ = 1 :=
        Iface22.unit_h ia ub id (le_of_eq (hpt c).uX) (le_of_eq (hpt c).uY) sDc
      obtain ⟨-, g2, -, -, g5⟩ := Con23.fold_point ib uhf (le_of_eq (hpt f).uX)
        (le_of_eq (hpt f).uY) hfF.2 (hpt f).hD0 sDf hβ1' hθ iu hprim (hpt f).h1
        ((hpt f).hl 2 (by simp)) ((hpt f).hl 3 (by simp))
      obtain ⟨hv0, relf, -⟩ := foldF f hfF.1 hfF.2
      obtain ⟨z, hz1, hz2⟩ := Asm22.t_soft ebO euO evO eaO (eXO c)
      have hdiff : res (XO f) - res (XO c) ≠ 0 := by
        rw [(resF f hf).1, (resC c hcC).1, ← RingHom.map_sub φ7]
        intro h0
        exact opp_x_ne PF.1 PC.1 hopp.1 hopp.2.1
          (φ7_injective (h0.trans (RingHom.map_zero φ7).symm))
      have hz0 : res z ≠ 0 := by
        have e1 : res bO * res uO - (res aO + res (XO c)) * res vO =
            (res (XO f) - res (XO c)) * res vO := by
          rw [← relf, ehb f]
          ring
        rw [hz2, e1]
        exact mul_ne_zero hdiff hv0
      have hs' : ‖b * (θ * B) - (a + Xc c) * (θ * C)‖ = 1 := by
        rw [← hz1]
        exact res_ne_zero.mp hz0
      have g := Con23.barrier_point ib uhc (le_of_eq (hpt c).uX) (le_of_eq (hpt c).uY)
        (hpt c).hD0 sDc hβ1' hθ hB hC hs' (hpt c).h1 (le_of_eq g5)
      have n0 : 0 ≤ ‖hessDet a b d (Xc f) (Yc f)‖ := norm_nonneg _
      have h1 : ‖hessDet a b d (Xc f) (Yc f)‖ * ‖hessDet a b d (Xc f) (Yc f)‖ ≤
          ‖hessDet a b d (Xc c) (Yc c)‖ * ‖hessDet a b d (Xc c) (Yc c)‖ :=
        mul_self_le_mul_self n0 hle
      have h2 : ‖hessDet a b d (Xc f) (Yc f)‖ ^ 2 * βr ≤
          ‖hessDet a b d (Xc c) (Yc c)‖ * ‖hessDet a b d (Xc c) (Yc c)‖ * βr := by
        rw [sq]
        exact mul_le_mul_of_nonneg_right h1 hβ0.le
      have h3 : ‖hessDet a b d (Xc c) (Yc c)‖ * ‖hessDet a b d (Xc c) (Yc c)‖ * βr ≤
          ‖hessDet a b d (Xc c) (Yc c)‖ * 1 := by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left g (norm_nonneg _)
      linarith
    exact key _ (e k).2 hk'
  exact assemble hm ha hb hd ia ib id xc yc Xc Yc XO YO eXO eYO hpt hunit nX nX1 nY nY1 hcx
    F Cs PF PC hsmall hCD resF resC hF2 hCcap hcap5 hPFC hUF hrem hT

end NahmDR.Asm23
