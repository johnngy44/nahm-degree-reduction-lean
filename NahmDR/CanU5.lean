import NahmDR.CanU4
import NahmDR.Cap23
import NahmDR.Asm23a

/-!
# Canonical shift poles at the two repeated residues (Proposition 11.13)

"A complete classification of modular Nahm sums of rank two" (arXiv:2611.12868), Section 11.17,
Proposition 11.13: at the residues `(a, b, d) ≡ (1, 3, 5)`, `(1, 5, 6)` the admissible root
`H = 2` of `q` is double, with the critical residue point `P : (X, Y) = (1, 3)`, `y = -1`.

* A place with `D` small and `q(h)` small lies above `P` (`Cap23.crit_res`); there are at most
  four of them (`Cap23.soft_cap`, the local length four at `P`: `Pg 4` is a unit there).
* A place with `D` small and `q(h)` a unit (a fold) is soft (`CanU.nonsoft_none`, whose regularity
  hypothesis is empty there); the folds share one rational residue point and there are at most two
  of them (`Soft22.soft_core`). A fold excludes the determinant-unit places (Lemma 23.9,
  `Asm23.excl_UF`).
* At most one place has `D` a unit (`CanU.ucountC`).
* The norms of the global units `X` and `y` are `±1`. Modulo `7` the places above `P` have
  `X² = y² = 1`. With folds and no unit place, the fold residue `c` of `X` (rational) has
  `c^{2n} = 1`, `n ∈ {1, 2}`, so `c = 1` and the fold lies above the critical root: impossible.
  With a unit place and no fold, its residues have `X² = y² = 1`, so it lies above `P`, where
  `D ≡ 0`: impossible. So every place lies above `P`, and `[K : ℚ] ≤ 4`.

* `core_le_fourR`: the count over `ℂ₇`;
* `repeated_finrank`: the theorem over `K = ℚ(x, y)`;
* `canon_pole_finrank`: **row `E1b.u.pole`** (`v₇(h) = 0`, `(h̄, τ̄) ≠ (1, 1)`, a shift pole):
  the 39 simple residues (`CanU4.simple_finrank`) and the two repeated ones.
-/

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option synthInstance.maxHeartbeats 200000

open NahmDR.Strassmann NahmDR.Branch7 NahmDR.Gauss7 NahmDR.Ncap NahmDR.Calc NahmDR.QPoly
  NahmDR.Univ NahmDR.Univ5 NahmDR.Top5 NahmDR.Deriv7 NahmDR.Chart1 NahmDR.Cen22 NahmDR.Trunc22
  NahmDR.FlatExtra NahmDR.Wt22 NahmDR.Deep22 NahmDR.Iface22 NahmDR.Bdry22 NahmDR.Res22
  NahmDR.Asm22

open NahmDR.Cubic22 (qcub dqcub)

namespace NahmDR.CanU

/-! ## The two rows -/

/-- The repeated residues `(b, d) = (3, 5), (5, 6)` (with `a = 1`). -/
def repC (b d : ℕ) : Bool := (b == 3 && d == 5) || (b == 5 && d == 6)

/-- The check behind `rep_chk`. -/
def repChkOK : Bool :=
  (List.range 7).all fun b => (List.range 7).all fun d =>
    decide (repC b d = true →
      Cap23.splitZ ((1 : ℕ) : ZMod 7) (b : ZMod 7) (d : ZMod 7) = true ∧
        Cap23.rootsOK ((1 : ℕ) : ZMod 7) (b : ZMod 7) (d : ZMod 7) = true ∧
        Cap23.critZ ((1 : ℕ) : ZMod 7) (b : ZMod 7) (d : ZMod 7) = 2 ∧
        Cap23.Pg 4 ((1 : ℕ) : ZMod 7) (b : ZMod 7) (d : ZMod 7) 1 3 ≠ 0 ∧
        2 * ((d : ZMod 7) + 3) = (b : ZMod 7) ^ 2 ∧
        qcub ((1 : ℕ) : ZMod 7) (b : ZMod 7) (d : ZMod 7) 2 = 0 ∧
        (b : ZMod 7) ≠ 0 ∧ Cen23.inM 1 b d = true ∧ b ≠ 0 ∧ ¬(b = 6 ∧ d = 1))

theorem repChkOK_ok : repChkOK = true := by native_decide

/-- The finite facts of the two rows. -/
theorem rep_chk : ∀ b < 7, ∀ d < 7, repC b d = true →
    Cap23.splitZ ((1 : ℕ) : ZMod 7) (b : ZMod 7) (d : ZMod 7) = true ∧
      Cap23.rootsOK ((1 : ℕ) : ZMod 7) (b : ZMod 7) (d : ZMod 7) = true ∧
      Cap23.critZ ((1 : ℕ) : ZMod 7) (b : ZMod 7) (d : ZMod 7) = 2 ∧
      Cap23.Pg 4 ((1 : ℕ) : ZMod 7) (b : ZMod 7) (d : ZMod 7) 1 3 ≠ 0 ∧
      2 * ((d : ZMod 7) + 3) = (b : ZMod 7) ^ 2 ∧
      qcub ((1 : ℕ) : ZMod 7) (b : ZMod 7) (d : ZMod 7) 2 = 0 ∧
      (b : ZMod 7) ≠ 0 ∧ Cen23.inM 1 b d = true ∧ b ≠ 0 ∧ ¬(b = 6 ∧ d = 1) := by
  intro b hb d hd
  exact of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp repChkOK_ok b
    (List.mem_range.mpr hb)) d (List.mem_range.mpr hd))

/-- The squares of order dividing `2` or `4` in `𝔽₇`. -/
theorem sq_four : ∀ c : ZMod 7, (c ^ 2 = 1 ∨ c ^ 4 = 1) → c = 1 ∨ c = 6 := by native_decide

theorem sq_eq_one_k7 {z : k7} (h : z ^ 2 = 1) : z = 1 ∨ z = -1 := by
  have e : (z - 1) * (z + 1) = 0 := by linear_combination h
  rcases mul_eq_zero.mp e with h1 | h1
  · left
    linear_combination h1
  · right
    linear_combination h1

theorem φ7_two : φ7 2 = (2 : k7) := by
  have h := map_natCast φ7 2
  simpa using h

/-! ## The count over `ℂ₇` -/

set_option maxHeartbeats 8000000 in
/-- **At most four places** at a repeated canonical residue, given the norms of `X` and `y`. -/
theorem core_le_fourR {ι : Type*} [Fintype ι] {m : ℕ} {α β δ : ℤ} (hm : Nat.Coprime 7 m)
    {a b d B C r θ : C7} {βr : ℝ} (ha : a * m = α) (hb : b * m = β) (hd : d * m = δ)
    {b0 d0 u0 v0 : ℕ} (hb0 : b0 < 7) (hd0 : d0 < 7) (hrep : repC b0 d0 = true)
    (qB : Lemma223.IsRat B) (qC : Lemma223.IsRat C) (qr : Lemma223.IsRat r)
    (ca : ‖a - ((1 : ℕ) : C7)‖ < 1) (cb : ‖b - (b0 : C7)‖ < 1) (cd : ‖d - (d0 : C7)‖ < 1)
    (cu : ‖θ * B - (u0 : C7)‖ < 1) (cv : ‖θ * C - (v0 : C7)‖ < 1)
    (hβ : 7 ≤ βr) (hθ : ‖θ‖ * βr = 1) (hB : ‖B‖ ≤ βr) (hC : ‖C‖ ≤ βr)
    (hprim : ‖θ * B‖ = 1 ∨ ‖θ * C‖ = 1) (xc yc Xc Yc : ι → C7)
    (hpt : ∀ i, PtFacts a b d B C r m α β δ (xc i) (yc i) (Xc i) (Yc i))
    (hinj : ∀ i j, xc i = xc j → yc i = yc j → i = j)
    (hunit : ∀ i j, ‖hessDet a b d (Xc i) (Yc i)‖ = 1 → ‖hessDet a b d (Xc j) (Yc j)‖ = 1 →
      i = j)
    (nX : ∏ i, Xc i = 1 ∨ ∏ i, Xc i = -1) (ny : ∏ i, yc i = 1 ∨ ∏ i, yc i = -1) :
    Fintype.card ι ≤ 4 := by
  classical
  obtain ⟨hs, hok, hcrit, hPg, hY3, hq2, hbZ, hM, hb0z, hR3⟩ := rep_chk b0 hb0 d0 hd0 hrep
  have hcop : Nat.Coprime 7 b0 :=
    (Nat.Prime.coprime_iff_not_dvd (by norm_num)).mpr fun hdv =>
      hb0z (Nat.eq_zero_of_dvd_of_lt hdv hb0)
  have ub : ‖b‖ = 1 := unit_of_cong (C7.norm_natCast_eq_one hcop) cb
  have ia : ‖a‖ ≤ 1 := int_of_cong ca
  have ib : ‖b‖ ≤ 1 := le_of_eq ub
  have id : ‖d‖ ≤ 1 := int_of_cong cd
  have iu : ‖θ * B‖ ≤ 1 := int_of_cong cu
  have iv : ‖θ * C‖ ≤ 1 := int_of_cong cv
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
  obtain ⟨yO, eyO⟩ : ∃ yO : ι → O7, ∀ i, (yO i : C7) = yc i :=
    ⟨fun i => oc (yc i) (le_of_eq (hpt i).uy), fun i => rfl⟩
  -- the residues
  have ra : res aO = φ7 ((1 : ℕ) : ZMod 7) := res_of_cong (by rw [eaO]; exact ca)
  have rb : res bO = φ7 (b0 : ZMod 7) := res_of_cong (by rw [ebO]; exact cb)
  have rd : res dO = φ7 (d0 : ZMod 7) := res_of_cong (by rw [edO]; exact cd)
  have ru : res uO = φ7 (u0 : ZMod 7) := res_of_cong (by rw [euO]; exact cu)
  have rv : res vO = φ7 (v0 : ZMod 7) := res_of_cong (by rw [evO]; exact cv)
  have ra1 : res aO = 1 := by rw [ra, Nat.cast_one, map_one]
  have rb0 : res bO ≠ 0 := res_ne_zero.mpr (by rw [ebO]; exact ub)
  have hβ1 : ‖(β : C7)‖ = 1 := by
    rw [← hb, norm_mul, ub, C7.norm_natCast_eq_one hm, one_mul]
  -- the letters modulo `7`
  have rX0 : ∀ i, res (XO i) ≠ 0 := fun i => res_ne_zero.mpr (by rw [eXO i]; exact (hpt i).uX)
  have rY0 : ∀ i, res (YO i) ≠ 0 := fun i => res_ne_zero.mpr (by rw [eYO i]; exact (hpt i).uY)
  have rX1 : ∀ i, 1 + res (XO i) ≠ 0 := by
    intro i
    have h : res (1 + XO i) ≠ 0 := by
      apply res_ne_zero.mpr
      have e : ((1 + XO i : O7) : C7) = 1 + Xc i := by
        rw [← eXO i]
        rfl
      rw [e]
      exact (hpt i).uX1
    rwa [map_add, map_one] at h
  have rY1 : ∀ i, 1 + res (YO i) ≠ 0 := by
    intro i
    have h : res (1 + YO i) ≠ 0 := by
      apply res_ne_zero.mpr
      have e : ((1 + YO i : O7) : C7) = 1 + Yc i := by
        rw [← eYO i]
        rfl
      rw [e]
      exact (hpt i).uY1
    rwa [map_add, map_one] at h
  have ry1 : ∀ i, 1 - res (yO i) ≠ 0 := by
    intro i
    have h : res (1 - yO i) ≠ 0 := by
      apply res_ne_zero.mpr
      have e : ((1 - yO i : O7) : C7) = 1 - yc i := by
        rw [← eyO i]
        rfl
      rw [e]
      exact (hpt i).u1y
    rwa [map_sub, map_one] at h
  have rYy : ∀ i, res (YO i) * (1 - res (yO i)) = res (yO i) := by
    intro i
    have e : ((YO i * (1 - yO i) : O7) : C7) = ((yO i : O7) : C7) := by
      have e1 : ((YO i * (1 - yO i) : O7) : C7) = (YO i : C7) * (1 - (yO i : C7)) := rfl
      rw [e1, eYO i, eyO i]
      exact (hpt i).hYy
    have e2 := congrArg res (oc_ext e)
    rwa [map_mul, map_sub, map_one] at e2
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
    exact t_hess eaO ebO edO (eXO i) (eYO i) sD
  have softC : ∀ i, ∃ z : O7, (z : C7) = b * (θ * B) - (a + Xc i) * (θ * C) ∧
      res z = res bO * res uO - hbar i * res vO := by
    intro i
    obtain ⟨z, hz1, hz2⟩ := t_soft ebO euO evO eaO (eXO i)
    exact ⟨z, hz1, by rw [hz2, ehb i]⟩
  have cubC : ∀ i, ∃ z : O7, (z : C7) = qcub a b d (a + Xc i) ∧
      res z = qcub (φ7 ((1 : ℕ) : ZMod 7)) (φ7 (b0 : ZMod 7)) (φ7 (d0 : ZMod 7)) (hbar i) := by
    intro i
    obtain ⟨z, hz1, hz2⟩ := t_qcub eaO ebO edO (eXO i)
    refine ⟨z, hz1, ?_⟩
    rw [hz2, Cubic22.qcub_eq, ehb i, ra, rb, rd]
  have iq : ∀ i, ‖qcub a b d (a + Xc i)‖ ≤ 1 := fun i =>
    (Cubic22.norm_qcub ia ib id (Cubic22.i_add ia (le_of_eq (hpt i).uX))).1
  -- the critical places lie above `P = (1, 3)`
  have critP : ∀ i, ‖hessDet a b d (Xc i) (Yc i)‖ ≠ 1 → ‖qcub a b d (a + Xc i)‖ < 1 →
      res (XO i) = 1 ∧ res (YO i) = 3 ∧ res (yO i) = -1 := by
    intro i hi hq
    obtain ⟨sD, hDi⟩ := keyD i hi
    obtain ⟨z, hz1, hz2⟩ := cubC i
    have hq0 : res z = 0 := res_small (by rw [hz1]; exact hq)
    rw [hz2] at hq0
    have hDi' : hbar i * (φ7 (d0 : ZMod 7) + res (YO i)) = φ7 (b0 : ZMod 7) ^ 2 := by
      rw [← rd, ← rb]
      exact hDi
    have hcr := Cap23.crit_res hs hok hbZ (hb := hbar i) (Xb := res (XO i)) (Yb := res (YO i))
      (by rw [ehb i, ra]) hDi' hq0 (rX0 i) (rX1 i) (rY0 i) (rY1 i)
    rw [hcrit, φ7_two] at hcr
    have hh2 : hbar i = 2 := hcr.2
    have hX1 : res (XO i) = 1 := by
      have e := ehb i
      rw [hh2, ra1] at e
      linear_combination -e
    -- `2 (d + Y) = b² = 2 (d + 3)`
    have hY : res (YO i) = 3 := by
      have e1 := congrArg φ7 hY3
      rw [map_mul, map_add, map_pow, φ7_two] at e1
      have e2 : (2 : k7) * (res (YO i) - φ7 (3 : ZMod 7)) = 0 := by
        rw [hh2] at hDi'
        linear_combination hDi' - e1
      have h20 : (2 : k7) ≠ 0 := by
        rw [← φ7_two]
        exact Cap23.phi_ne (by decide)
      have e3 := (mul_eq_zero.mp e2).resolve_left h20
      have h3 : φ7 (3 : ZMod 7) = (3 : k7) := by
        have h := map_natCast φ7 3
        simpa using h
      rw [← h3]
      exact sub_eq_zero.mp e3
    have hy : res (yO i) = -1 := by
      have e := rYy i
      rw [hY] at e
      linear_combination (-2 : k7) * e + (1 - res (yO i)) * (BP.seven_eq_zero (R := k7))
    exact ⟨hX1, hY, hy⟩
  -- a fold is soft
  have foldSoft : ∀ i, ‖hessDet a b d (Xc i) (Yc i)‖ ≠ 1 → ‖qcub a b d (a + Xc i)‖ = 1 →
      res bO * res uO = hbar i * res vO := by
    intro i hi hq1
    by_contra hns
    obtain ⟨sD, -⟩ := keyD i hi
    obtain ⟨z, hz1, hz2⟩ := softC i
    have hS : ‖b * (θ * B) - (a + Xc i) * (θ * C)‖ = 1 := by
      rw [← hz1]
      apply res_ne_zero.mp
      rw [hz2]
      exact sub_ne_zero.mpr hns
    have uh : ‖a + Xc i‖ = 1 := unit_h ia ub id (le_of_eq (hpt i).uX) (le_of_eq (hpt i).uY) sD
    have hh : a + Xc i ≠ 0 := ne_of_unit uh
    have hreg : ‖qof a b d (Xc i) (Yc i)‖ < 1 →
        ‖dqW b (a + Xc i) (Xc i) (Y0of a b d (Xc i) (Yc i))‖ = 1 := by
      intro hq
      rw [qof_eq hh, hq1] at hq
      exact absurd hq (lt_irrefl 1)
    exact nonsoft_none ia ub id uh (hpt i).uX (hpt i).uX1 (le_of_eq (hpt i).uY) (hpt i).hD0 sD
      hβ hθ hB hC hS hreg (fun j hj => Psi_zero ((hpt i).hl j (mem234 hj)))
  -- the soft residue is rational
  have vne : ∀ i, res bO * res uO = hbar i * res vO → res vO ≠ 0 := by
    intro i hi hv0
    rw [hv0, mul_zero] at hi
    have hu0 : res uO = 0 := by
      rcases mul_eq_zero.mp hi with h | h
      · exact absurd h rb0
      · exact h
    rcases hprim with h | h
    · have hu1 : ‖(uO : C7)‖ = 1 := by
        rw [euO]
        exact h
      exact res_ne_zero.mpr hu1 hu0
    · have hv1 : ‖(vO : C7)‖ = 1 := by
        rw [evO]
        exact h
      exact res_ne_zero.mpr hv1 hv0
  have softRat : ∀ i, res bO * res uO = hbar i * res vO →
      hbar i = φ7 ((b0 : ZMod 7) * (u0 : ZMod 7) * (v0 : ZMod 7) ^ 5) := by
    intro j hsj
    have hv : res vO ≠ 0 := vne j hsj
    have hv0z : (v0 : ZMod 7) ≠ 0 := by
      intro h0
      rw [rv, h0, RingHom.map_zero φ7] at hv
      exact hv rfl
    have ez : (b0 : ZMod 7) * (u0 : ZMod 7) * (v0 : ZMod 7) ^ 5 * (v0 : ZMod 7) =
        (b0 : ZMod 7) * (u0 : ZMod 7) := by
      rw [mul_assoc, fermat7 (v0 : ZMod 7) hv0z, mul_one]
    have e1 : φ7 ((b0 : ZMod 7) * (u0 : ZMod 7) * (v0 : ZMod 7) ^ 5) * res vO =
        res bO * res uO := by
      rw [rv, rb, ru, ← RingHom.map_mul φ7, ← RingHom.map_mul φ7, ez]
    have e : (hbar j - φ7 ((b0 : ZMod 7) * (u0 : ZMod 7) * (v0 : ZMod 7) ^ 5)) * res vO = 0 := by
      linear_combination (-1 : k7) * hsj - e1
    rcases mul_eq_zero.mp e with h | h
    · exact sub_eq_zero.mp h
    · exact absurd h hv
  have congX : ∀ i j, hbar i = hbar j → ‖Xc i - Xc j‖ < 1 := by
    intro i j e
    have e1 : res (XO i) = res (XO j) := by
      rw [ehb i, ehb j] at e
      exact add_left_cancel e
    have e2 := res_eq.mp e1
    rw [eXO i, eXO j] at e2
    exact e2
  have congY : ∀ i j, ‖hessDet a b d (Xc i) (Yc i)‖ ≠ 1 → ‖hessDet a b d (Xc j) (Yc j)‖ ≠ 1 →
      hbar i = hbar j → ‖Yc i - Yc j‖ < 1 := by
    intro i j hi hj eh
    obtain ⟨-, hessi⟩ := keyD i hi
    obtain ⟨-, hessj⟩ := keyD j hj
    have hbj : hbar j ≠ 0 := by
      rw [ehb j, ra1]
      exact rX1 j
    rw [eh] at hessi
    have e : hbar j * (res (YO i) - res (YO j)) = 0 := by linear_combination hessi - hessj
    have e1 : res (YO i) = res (YO j) := by
      rcases mul_eq_zero.mp e with h | h
      · exact absurd h hbj
      · exact sub_eq_zero.mp h
    have e2 := res_eq.mp e1
    rw [eYO i, eYO j] at e2
    exact e2
  -- a residue disc of places with a small determinant
  have discCount : ∀ (S : Finset ι) (j : ι), j ∈ S →
      (∀ i ∈ S, ‖hessDet a b d (Xc i) (Yc i)‖ ≠ 1 ∧ hbar i = hbar j) →
      ∃ P : Finset (C7 × C7), P.card = S.card ∧ (xc j, yc j) ∈ P ∧
        ∀ p ∈ P, ‖p.1‖ = 1 ∧ ‖1 - p.1‖ = 1 ∧ ‖p.2‖ = 1 ∧ ‖1 - p.2‖ = 1 ∧
          (1 - p.1) ^ m = p.1 ^ α * p.2 ^ β ∧ (1 - p.2) ^ m = p.1 ^ β * p.2 ^ δ ∧
          ‖p.1 - xc j‖ < 1 ∧ ‖p.2 - yc j‖ < 1 := by
    intro S j hjS hS
    refine ⟨S.image fun i => (xc i, yc i), ?_, Finset.mem_image.mpr ⟨j, hjS, rfl⟩, ?_⟩
    · exact Finset.card_image_of_injOn fun i _ i' _ e =>
        hinj i i' (congrArg Prod.fst e) (congrArg Prod.snd e)
    · intro p hp
      obtain ⟨i, hiS, rfl⟩ := Finset.mem_image.mp hp
      obtain ⟨hDi, eh⟩ := hS i hiS
      have hDj := (hS j hjS).1
      exact ⟨(hpt i).ux, (hpt i).u1x, (hpt i).uy, (hpt i).u1y, (hpt i).E1, (hpt i).E2,
        x_cong (hpt i).hXx (hpt j).hXx (hpt i).uX1 (hpt j).uX1 (congX i j eh),
        x_cong (hpt i).hYy (hpt j).hYy (hpt i).uY1 (hpt j).uY1 (congY i j hDi hDj eh)⟩
  -- the norms modulo `7`
  have pX : ∏ i, res (XO i) ^ 2 = 1 := by
    rw [Finset.prod_pow]
    rcases t_prod XO Xc eXO nX with h | h
    · rw [h, one_pow]
    · rw [h, neg_one_sq]
  have py : ∏ i, res (yO i) ^ 2 = 1 := by
    rw [Finset.prod_pow]
    rcases t_prod yO yc eyO ny with h | h
    · rw [h, one_pow]
    · rw [h, neg_one_sq]
  -- no fold
  have noFold : ∀ i, ‖hessDet a b d (Xc i) (Yc i)‖ ≠ 1 → ‖qcub a b d (a + Xc i)‖ < 1 := by
    intro i0 hi0
    by_contra hf0
    have hq0 : ‖qcub a b d (a + Xc i0)‖ = 1 := le_antisymm (iq i0) (not_lt.mp hf0)
    obtain ⟨sD0, -⟩ := keyD i0 hi0
    -- no place with a unit determinant
    have noU : ∀ j, ‖hessDet a b d (Xc j) (Yc j)‖ ≠ 1 := by
      intro j hj
      have uh0 : ‖a + Xc i0‖ = 1 :=
        unit_h ia ub id (le_of_eq (hpt i0).uX) (le_of_eq (hpt i0).uY) sD0
      exact Asm23.excl_UF qB qC qr (a0 := 1) (by norm_num) hb0 hd0 hM ca cb cd hβ hθ hB hC hprim
        (le_of_eq (hpt i0).uX) (le_of_eq (hpt i0).uY) uh0 hq0 (hpt i0).hD0 sD0 (hpt i0).h1
        ((hpt i0).hl 2 (by decide)) ((hpt i0).hl 3 (by decide)) (hpt j).uX (hpt j).uX1
        (hpt j).uY (hpt j).uY1 hj (hpt j).h1 ((hpt j).hl 2 (by decide))
        ((hpt j).hl 3 (by decide))
    -- the folds
    obtain ⟨F, hFdef⟩ : ∃ F : Finset ι, ∀ i, i ∈ F ↔ ‖qcub a b d (a + Xc i)‖ = 1 :=
      ⟨Finset.univ.filter fun i => ‖qcub a b d (a + Xc i)‖ = 1, fun i => by
        rw [Finset.mem_filter]
        exact ⟨fun h => h.2, fun h => ⟨Finset.mem_univ i, h⟩⟩⟩
    have hs0 := foldSoft i0 hi0 hq0
    have hbar0 := softRat i0 hs0
    have hFeq : ∀ i ∈ F, hbar i = hbar i0 := by
      intro i hi
      have hqi := (hFdef i).mp hi
      rw [softRat i (foldSoft i (noU i) hqi), hbar0]
    obtain ⟨P, hPc, hp0, hP⟩ := discCount F i0 ((hFdef i0).mpr hq0)
      fun i hi => ⟨noU i, hFeq i hi⟩
    have sc := Soft22.soft_core hm hβ1 ha hb hd P (xc i0) (yc i0) hp0 hP (hpt i0).hXx
      (hpt i0).hYy sD0
    have hF2 : F.card ≤ 2 := by
      rw [← hPc]
      exact sc.1 hq0
    have hF1 : 1 ≤ F.card := Finset.card_pos.mpr ⟨i0, (hFdef i0).mpr hq0⟩
    -- the residue of `X` at the folds
    obtain ⟨c0, hc0⟩ : ∃ c0 : ZMod 7,
        c0 = (b0 : ZMod 7) * (u0 : ZMod 7) * (v0 : ZMod 7) ^ 5 - 1 := ⟨_, rfl⟩
    have hXF : ∀ i ∈ F, res (XO i) = φ7 c0 := by
      intro i hi
      have e := ehb i
      rw [hFeq i hi, hbar0, ra1] at e
      rw [hc0, map_sub, map_one]
      linear_combination -e
    -- the norm: `c^{2|F|} = 1`
    have hprod : (φ7 c0) ^ (2 * F.card) = 1 := by
      have e1 : ∏ i, res (XO i) ^ 2 = ∏ i ∈ F, res (XO i) ^ 2 := by
        refine (Finset.prod_subset (Finset.subset_univ F) ?_).symm
        intro i _ hi
        have hqi : ‖qcub a b d (a + Xc i)‖ < 1 :=
          lt_of_le_of_ne (iq i) fun h => hi ((hFdef i).mpr h)
        rw [(critP i (noU i) hqi).1, one_pow]
      have e2 : ∏ i ∈ F, res (XO i) ^ 2 = ∏ i ∈ F, (φ7 c0) ^ 2 :=
        Finset.prod_congr rfl fun i hi => by rw [hXF i hi]
      rw [pX, e2, Finset.prod_const, ← pow_mul] at e1
      exact e1.symm
    have hc0' : c0 ^ (2 * F.card) = 1 := by
      apply φ7_injective
      rw [map_pow, map_one]
      exact hprod
    have hsq : c0 ^ 2 = 1 ∨ c0 ^ 4 = 1 := by
      rcases (by omega : F.card = 1 ∨ F.card = 2) with h | h
      · left
        have e : 2 * F.card = 2 := by omega
        rw [e] at hc0'
        exact hc0'
      · right
        have e : 2 * F.card = 4 := by omega
        rw [e] at hc0'
        exact hc0'
    have hc1 : c0 = 1 := by
      rcases sq_four c0 hsq with h | h
      · exact h
      · exfalso
        have e := rX1 i0
        rw [hXF i0 ((hFdef i0).mpr hq0), h] at e
        apply e
        rw [← map_one φ7, ← map_add]
        have h7 : (1 + 6 : ZMod 7) = 0 := by decide
        rw [h7, map_zero]
    -- so the fold lies above the critical root
    have hh2 : hbar i0 = φ7 2 := by
      have h2 : (1 + 1 : ZMod 7) = 2 := by decide
      rw [ehb i0, ra1, hXF i0 ((hFdef i0).mpr hq0), hc1, ← map_one φ7, ← map_add, h2]
    obtain ⟨z, hz1, hz2⟩ := cubC i0
    have hzu : res z ≠ 0 := res_ne_zero.mpr (by rw [hz1]; exact hq0)
    apply hzu
    rw [hz2, hh2, ← Cubic22.map_qcub φ7, hq2, map_zero]
  -- at most one place with a unit determinant, and then none
  have noU : ∀ j, ‖hessDet a b d (Xc j) (Yc j)‖ ≠ 1 := by
    intro j0 hj0
    -- every other place is critical
    have hcr : ∀ i, i ≠ j0 → res (XO i) = 1 ∧ res (YO i) = 3 ∧ res (yO i) = -1 := by
      intro i hi
      have hDi : ‖hessDet a b d (Xc i) (Yc i)‖ ≠ 1 := fun h => hi (hunit i j0 h hj0)
      exact critP i hDi (noFold i hDi)
    have eX : ∏ i, res (XO i) ^ 2 = res (XO j0) ^ 2 := by
      refine Finset.prod_eq_single j0 (fun i _ hi => ?_) (fun h => absurd (Finset.mem_univ j0) h)
      rw [(hcr i hi).1, one_pow]
    have ey : ∏ i, res (yO i) ^ 2 = res (yO j0) ^ 2 := by
      refine Finset.prod_eq_single j0 (fun i _ hi => ?_) (fun h => absurd (Finset.mem_univ j0) h)
      rw [(hcr i hi).2.2, neg_one_sq]
    rw [eX] at pX
    rw [ey] at py
    have hX1 : res (XO j0) = 1 := by
      rcases sq_eq_one_k7 pX with h | h
      · exact h
      · exfalso
        apply rX1 j0
        rw [h]
        ring
    have hym : res (yO j0) = -1 := by
      rcases sq_eq_one_k7 py with h | h
      · exfalso
        apply ry1 j0
        rw [h]
        ring
      · exact h
    have hY3' : res (YO j0) = 3 := by
      have e := rYy j0
      rw [hym] at e
      linear_combination (4 : k7) * e + (-(res (YO j0)) - 1) * (BP.seven_eq_zero (R := k7))
    -- then `D ≡ 0` at `j₀`
    have hDO : ((((aO + XO j0) * (dO + YO j0) - bO ^ 2 : O7)) : C7) =
        hessDet a b d (Xc j0) (Yc j0) := by
      rw [← eaO, ← ebO, ← edO, ← eXO j0, ← eYO j0]
      first
        | rfl
        | (unfold hessDet; push_cast <;> ring)
    have hres : res ((aO + XO j0) * (dO + YO j0) - bO ^ 2) = 0 := by
      rw [map_sub, map_mul, map_add, map_add, map_pow, ra1, hX1, hY3', rd, rb]
      have e1 := congrArg φ7 hY3
      rw [map_mul, map_add, map_pow, φ7_two] at e1
      have h3 : φ7 (3 : ZMod 7) = (3 : k7) := by
        have h := map_natCast φ7 3
        simpa using h
      rw [h3] at e1
      linear_combination e1
    have hsm : ‖hessDet a b d (Xc j0) (Yc j0)‖ < 1 := by
      rw [← hDO]
      exact res_eq_zero.mp hres
    rw [hj0] at hsm
    exact lt_irrefl _ hsm
  -- every place is critical: one residue disc, at most four places
  rcases isEmpty_or_nonempty ι with hι | hne
  · have h0 := Fintype.card_eq_zero_iff.mpr hι
    omega
  obtain ⟨j0⟩ := hne
  have hcrit' : ∀ i, res (XO i) = 1 ∧ res (YO i) = 3 ∧ res (yO i) = -1 := fun i =>
    critP i (noU i) (noFold i (noU i))
  have hheq : ∀ i, hbar i = hbar j0 := by
    intro i
    rw [ehb i, ehb j0, (hcrit' i).1, (hcrit' j0).1]
  obtain ⟨P, hPc, hp0, hP⟩ := discCount Finset.univ j0 (Finset.mem_univ j0)
    fun i _ => ⟨noU i, hheq i⟩
  obtain ⟨sD0, -⟩ := keyD j0 (noU j0)
  have h1 : (1 : k7) = φ7 1 := (map_one φ7).symm
  have h3 : (3 : k7) = φ7 3 := by
    have h := map_natCast φ7 3
    simpa using h.symm
  have hPu : ‖Cap23.Pg 4 a b d (Xc j0) (Yc j0)‖ = 1 := by
    have e := Cap23.norm_Pg (n := 4) ra rb rd (XO := XO j0) (YO := YO j0) (X0 := 1) (Y0 := 3)
      (by rw [(hcrit' j0).1, h1]) (by rw [(hcrit' j0).2.1, h3]) hPg
    rw [eaO, ebO, edO, eXO j0, eYO j0] at e
    exact e
  have hc := Cap23.soft_cap hm hβ1 ha hb hd P (xc j0) (yc j0) hp0 hP (hpt j0).hXx (hpt j0).hYy
    (N := 4) (by norm_num) hPu
  rw [hPc, Finset.card_univ] at hc
  exact hc

/-! ## Over `K = ℚ(x, y)` -/

/-- The check behind `rep_or_simple`. -/
def repOrSimpleOK : Bool :=
  (List.range 7).all fun b => (List.range 7).all fun d =>
    decide (b ≠ 0 → ¬(b = 6 ∧ d = 1) → repC b d = true ∨ simpleC b d = true)

theorem repOrSimpleOK_ok : repOrSimpleOK = true := by native_decide

/-- Every canonical residue `b ≢ 0`, `(b, d) ≢ (-1, 1)` is repeated or simple. -/
theorem rep_or_simple : ∀ b < 7, ∀ d < 7, b ≠ 0 → ¬(b = 6 ∧ d = 1) →
    repC b d = true ∨ simpleC b d = true := by
  intro b hb d hd
  exact of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp repOrSimpleOK_ok b
    (List.mem_range.mpr hb)) d (List.mem_range.mpr hd))

variable {K : Type*} [Field K] [CharZero K] [FiniteDimensional ℚ K]

set_option maxHeartbeats 2000000 in
/-- **Proposition 11.13** (row `E1b.u.pole` at the two repeated residues): as
`CanU4.simple_finrank`, with `X = x/(1 - x)` and `y` global units. -/
theorem repeated_finrank {m : ℕ} {ea eb ed : ℤ} (hm : Nat.Coprime 7 m) (bq dq Bq Cq rq : ℚ)
    (hea : (1 : ℚ) * m = ea) (heb : bq * m = eb) (hed : dq * m = ed) {b0 d0 : ℕ}
    (hb0 : b0 < 7) (hd0 : d0 < 7) (cb : ‖(bq : C7) - (b0 : C7)‖ < 1)
    (cd : ‖(dq : C7) - (d0 : C7)‖ < 1) (hrep : repC b0 d0 = true)
    (hpole : 7 ≤ max ‖(Bq : C7)‖ ‖(Cq : C7)‖) {x y : K}
    (hgen : Algebra.adjoin ℚ {x, y} = ⊤) (hx0 : x ≠ 0) (hy0 : y ≠ 0) (hx1 : x ≠ 1)
    (hy1 : y ≠ 1) (E1 : (1 - x) ^ m = x ^ ea * y ^ eb) (E2 : (1 - y) ^ m = x ^ eb * y ^ ed)
    (hDK : hessDet ((1 : ℚ) : K) (bq : K) (dq : K) (x / (1 - x)) (y / (1 - y)) ≠ 0)
    (hl1 : lam ((1 : ℚ) : K) (bq : K) (dq : K) (Bq : K) (Cq : K) (x / (1 - x)) (y / (1 - y)) 1 =
      (rq : K))
    (hl : ∀ j ∈ [2, 3, 4, 5],
      lam ((1 : ℚ) : K) (bq : K) (dq : K) (Bq : K) (Cq : K) (x / (1 - x)) (y / (1 - y)) j = 0)
    (hU : ∀ σ : K →ₐ[ℚ] PadicAlgCl 7, ‖emb σ x‖ = 1 ∧ ‖emb σ (1 - x)‖ = 1 ∧ ‖emb σ y‖ = 1 ∧
      ‖emb σ (1 - y)‖ = 1)
    (gX : Thm221.IsGlobalUnit (x / (1 - x))) (gy : Thm221.IsGlobalUnit y)
    (ρ : K →+* ℝ) (hρx : 0 < ρ x ∧ ρ x < 1) (hρy : ρ y < 1) (hbm1 : bq ≠ -1)
    (hprod : x + y = 1 → dq - bq ^ 2 ≠ -1) :
    Module.finrank ℚ K ≤ 4 := by
  classical
  obtain ⟨-, -, -, -, -, -, -, -, hb0z, hR3⟩ := rep_chk b0 hb0 d0 hd0 hrep
  have haC : ((1 : ℚ) : C7) * m = ea := by
    have h := congrArg (fun q : ℚ => (q : C7)) hea
    simp only [Rat.cast_mul, Rat.cast_natCast, Rat.cast_intCast] at h
    exact h
  have hbC : (bq : C7) * m = eb := by
    have h := congrArg (fun q : ℚ => (q : C7)) heb
    simp only [Rat.cast_mul, Rat.cast_natCast, Rat.cast_intCast] at h
    exact h
  have hdC : (dq : C7) * m = ed := by
    have h := congrArg (fun q : ℚ => (q : C7)) hed
    simp only [Rat.cast_mul, Rat.cast_natCast, Rat.cast_intCast] at h
    exact h
  have ca : ‖((1 : ℚ) : C7) - ((1 : ℕ) : C7)‖ < 1 := by
    rw [Rat.cast_one, Nat.cast_one, sub_self, norm_zero]
    exact zero_lt_one
  -- the scale of the shift
  obtain ⟨θ, βr, u0, v0, hβ, hθ, hB, hC, cu, cv, hprim⟩ :=
    Thm221.shift_scale (Lemma223.isRat_rat Bq) (Lemma223.isRat_rat Cq) hpole
  -- the places
  have hpt : ∀ σ : K →ₐ[ℚ] PadicAlgCl 7,
      PtFacts ((1 : ℚ) : C7) (bq : C7) (dq : C7) (Bq : C7) (Cq : C7) (rq : C7) m ea eb ed
        (emb σ x) (emb σ y) (emb σ (x / (1 - x))) (emb σ (y / (1 - y))) :=
    fun σ => Thm221.pt_of 1 bq dq Bq Cq rq hx1 hy1 E1 E2 hDK hl1 hl σ (hU σ)
  have sD : ∀ σ : K →ₐ[ℚ] PadicAlgCl 7,
      emb σ (hessDet ((1 : ℚ) : K) (bq : K) (dq : K) (x / (1 - x)) (y / (1 - y))) =
        hessDet ((1 : ℚ) : C7) (bq : C7) (dq : C7) (emb σ (x / (1 - x)))
          (emb σ (y / (1 - y))) := by
    intro σ
    rw [map_hessDet (emb σ), map_ratCast (emb σ), map_ratCast (emb σ), map_ratCast (emb σ)]
  -- Proposition 11.4
  have hle := ucountC hm bq dq Bq Cq rq hea heb hed hb0 hd0 cb cd hb0z hR3 hpole hgen hx0 hy0
    hx1 hy1 E1 E2 hDK hl1 hl ρ hρx hρy hbm1 hprod
  rw [Finset.card_le_one] at hle
  have hunit : ∀ σ τ : K →ₐ[ℚ] PadicAlgCl 7,
      ‖hessDet ((1 : ℚ) : C7) (bq : C7) (dq : C7) (emb σ (x / (1 - x)))
        (emb σ (y / (1 - y)))‖ = 1 →
      ‖hessDet ((1 : ℚ) : C7) (bq : C7) (dq : C7) (emb τ (x / (1 - x)))
        (emb τ (y / (1 - y)))‖ = 1 → σ = τ := by
    intro σ τ hσ hτ
    obtain ⟨a1, a2, a3, a4⟩ := hU σ
    obtain ⟨b1, b2, b3, b4⟩ := hU τ
    have dσ : ‖emb σ (hessDet ((1 : ℚ) : K) (bq : K) (dq : K) (x / (1 - x)) (y / (1 - y)))‖ =
        1 := by
      rw [sD σ]
      exact hσ
    have dτ : ‖emb τ (hessDet ((1 : ℚ) : K) (bq : K) (dq : K) (x / (1 - x)) (y / (1 - y)))‖ =
        1 := by
      rw [sD τ]
      exact hτ
    exact hle σ (Finset.mem_filter.mpr ⟨Finset.mem_univ σ, a1, a2, a3, a4, dσ⟩) τ
      (Finset.mem_filter.mpr ⟨Finset.mem_univ τ, b1, b2, b3, b4, dτ⟩)
  have hcard := card_embeddings (K := K)
  rw [← hcard]
  exact core_le_fourR hm haC hbC hdC hb0 hd0 hrep (Lemma223.isRat_rat Bq)
    (Lemma223.isRat_rat Cq) (Lemma223.isRat_rat rq) ca cb cd cu cv hβ hθ hB hC hprim
    (fun σ : K →ₐ[ℚ] PadicAlgCl 7 => emb σ x) (fun σ : K →ₐ[ℚ] PadicAlgCl 7 => emb σ y)
    (fun σ : K →ₐ[ℚ] PadicAlgCl 7 => emb σ (x / (1 - x)))
    (fun σ : K →ₐ[ℚ] PadicAlgCl 7 => emb σ (y / (1 - y))) hpt
    (fun σ τ hx hy => embedding_ext hgen hx hy) hunit (Thm221.unit_prod_emb gX)
    (Thm221.unit_prod_emb gy)

set_option maxHeartbeats 1000000 in
/-- **Row `E1b.u.pole`** (Theorem 11.8(ii) with a shift pole). `K = ℚ(x, y)`, `(x, y)` a point of
the Nahm equations of the canonical matrix `(1, b; b, d)` (`b = -h`, `d = τ`) with `b ≢ 0`,
`(b, d) ≢ (-1, 1)` at `7`, a rational shift pole, `D ≠ 0`, `λ₁ = r`, `λ₂ = … = λ₅ = 0`; the four
letters local units at every embedding into `ℚ̄₇` and `X`, `y` global units (Proposition 11.1);
at a real embedding `0 < x < 1`, `y < 1`; `b ≠ -1` (`h ≠ 1`) and `x + y = 1 → d - b² ≠ -1`.
Then `[K : ℚ] ≤ 4`. -/
theorem canon_pole_finrank {m : ℕ} {ea eb ed : ℤ} (hm : Nat.Coprime 7 m) (bq dq Bq Cq rq : ℚ)
    (hea : (1 : ℚ) * m = ea) (heb : bq * m = eb) (hed : dq * m = ed) {b0 d0 : ℕ}
    (hb0 : b0 < 7) (hd0 : d0 < 7) (cb : ‖(bq : C7) - (b0 : C7)‖ < 1)
    (cd : ‖(dq : C7) - (d0 : C7)‖ < 1) (hb0z : b0 ≠ 0) (hR3 : ¬(b0 = 6 ∧ d0 = 1))
    (hpole : 7 ≤ max ‖(Bq : C7)‖ ‖(Cq : C7)‖) {x y : K}
    (hgen : Algebra.adjoin ℚ {x, y} = ⊤) (hx0 : x ≠ 0) (hy0 : y ≠ 0) (hx1 : x ≠ 1)
    (hy1 : y ≠ 1) (E1 : (1 - x) ^ m = x ^ ea * y ^ eb) (E2 : (1 - y) ^ m = x ^ eb * y ^ ed)
    (hDK : hessDet ((1 : ℚ) : K) (bq : K) (dq : K) (x / (1 - x)) (y / (1 - y)) ≠ 0)
    (hl1 : lam ((1 : ℚ) : K) (bq : K) (dq : K) (Bq : K) (Cq : K) (x / (1 - x)) (y / (1 - y)) 1 =
      (rq : K))
    (hl : ∀ j ∈ [2, 3, 4, 5],
      lam ((1 : ℚ) : K) (bq : K) (dq : K) (Bq : K) (Cq : K) (x / (1 - x)) (y / (1 - y)) j = 0)
    (hU : ∀ σ : K →ₐ[ℚ] PadicAlgCl 7, ‖emb σ x‖ = 1 ∧ ‖emb σ (1 - x)‖ = 1 ∧ ‖emb σ y‖ = 1 ∧
      ‖emb σ (1 - y)‖ = 1)
    (gX : Thm221.IsGlobalUnit (x / (1 - x))) (gy : Thm221.IsGlobalUnit y)
    (ρ : K →+* ℝ) (hρx : 0 < ρ x ∧ ρ x < 1) (hρy : ρ y < 1) (hbm1 : bq ≠ -1)
    (hprod : x + y = 1 → dq - bq ^ 2 ≠ -1) :
    Module.finrank ℚ K ≤ 4 := by
  rcases rep_or_simple b0 hb0 d0 hd0 hb0z hR3 with hrep | hsimp
  · exact repeated_finrank hm bq dq Bq Cq rq hea heb hed hb0 hd0 cb cd hrep hpole hgen hx0 hy0
      hx1 hy1 E1 E2 hDK hl1 hl hU gX gy ρ hρx hρy hbm1 hprod
  · exact simple_finrank hm bq dq Bq Cq rq hea heb hed hb0 hd0 cb cd hsimp hpole hgen hx0 hy0
      hx1 hy1 E1 E2 hDK hl1 hl hU ρ hρx hρy hbm1 hprod

end NahmDR.CanU
