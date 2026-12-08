import NahmDR.Cfg14
import NahmDR.JetChk14a
import NahmDR.JetChk14b
import NahmDR.Chart14b

/-!
# The jet census at the regular centres: semantics (Section 14)

"A complete classification of modular Nahm sums of rank two" (arXiv:2611.12868), Section 14.
At a point of the chart (`Chart14.wS`) whose coordinates `a, b, d, B, C` have residues
`a₀, b₀, d₀, B₀, C₀` and whose centre `H` (an exact root of `q`) has residue `θ` in the residue
ring `S`:

* `Rg_jet`: the census value of checked split data is the residue of the value of the
  polynomial (`JetChk14a`, `JetChk14b`: the split data represent the chart jets);
* `jets_rel`: the eighteen relations `Cfg14.JRg` and the side conditions `Cfg14.JSide` for the
  jets `Chart14.jetsAt` (Lemma 14.3: `j₀₀ = 7M₂`, `k₀₀ = 7M₃` and `k₁₀ = q'G₃ + 7M₃₁` at the
  root, the jets `j₁₀, α₀₀, v₀₀, v₁₀` divisible by `7`);
* `ent_cfg`, `ent_mask`: an entry with `entRes … = true` gives `Cfg14.cfg_spec` and
  `Cfg14.mask_spec` at every configuration `n = 7B + C`.
-/

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 800000

open NahmDR.Strassmann NahmDR.FlatExtra NahmDR.Mod14 NahmDR.Res14 NahmDR.Cen14J NahmDR.Cfg14
  NahmDR.QPoly NahmDR.Univ

namespace NahmDR.Cen14J

/-! ## The split facts -/

/-- The quotients of Lemma 14.3 and the jets divisible by `7`. -/
def M2T : QPoly := smul (1 / 7) (Chart14.jet 4 0 0 Div14.J2)
def j10T : QPoly := smul (1 / 7) (Chart14.jet 4 0 1 Div14.J2)
def a00T : QPoly := smul (1 / 7) (Chart14.jet 2 0 0 Div14.AG)
def v00T : QPoly := smul (1 / 7) (Chart14.jet 4 0 0 Div14b.VG)
def v10T : QPoly := smul (1 / 7) (Chart14.jet 4 0 1 Div14b.VG)
def M3T : QPoly := smul (1 / 7) (sub (Chart14.jet 6 0 0 Div14b.J3) (mul Chart14.qP G3P))
def M31T : QPoly :=
  smul (1 / 7) (sub (sub (Chart14.jet 6 0 1 Div14b.J3) (mul Chart14.dqP G3P)) (mul Chart14.qP G3HP))

theorem chkR_parts :
    splitChk (Chart14.jet 3 0 2 Div14.R1) gR20 = true ∧
      splitChk (Chart14.jet 3 0 3 Div14.R1) gR30 = true ∧
      splitChk (Chart14.jet 3 1 0 Div14.R1) gR01 = true ∧
      splitChk (Chart14.jet 3 1 1 Div14.R1) gR11 = true := by
  have h : chkR = true := chkR_ok
  simp only [chkR, Bool.and_eq_true] at h
  exact ⟨h.1.1.1, h.1.1.2, h.1.2, h.2⟩

theorem chkJ2_parts :
    splitChk (Chart14.jet 4 0 2 Div14.J2) gJ20 = true ∧
      splitChk (Chart14.jet 4 0 3 Div14.J2) gJ30 = true ∧
      splitChk (Chart14.jet 4 1 0 Div14.J2) gJ01 = true ∧
      splitChk (Chart14.jet 4 1 1 Div14.J2) gJ11 = true ∧
      splitChk M2T gM2 = true ∧ Chart14.intB j10T = true := by
  have h : chkJ2 = true := chkJ2_ok
  simp only [chkJ2, Bool.and_eq_true] at h
  exact ⟨h.1.1.1.1.1, h.1.1.1.1.2, h.1.1.1.2, h.1.1.2, h.1.2, h.2⟩

theorem chkAG_parts :
    splitChk (Chart14.jet 2 0 1 Div14.AG) gA10 = true ∧ Chart14.intB a00T = true := by
  have h : chkAG = true := chkAG_ok
  simp only [chkAG, Bool.and_eq_true] at h
  exact ⟨h.1, h.2⟩

theorem chkVG_parts :
    splitChk (Chart14.jet 4 0 2 Div14b.VG) gV20 = true ∧
      splitChk (Chart14.jet 4 1 0 Div14b.VG) gV01 = true ∧
      Chart14.intB v00T = true ∧ Chart14.intB v10T = true := by
  have h : chkVG = true := chkVG_ok
  simp only [chkVG, Bool.and_eq_true] at h
  exact ⟨h.1.1.1, h.1.1.2, h.1.2, h.2⟩

theorem chkJ3_parts :
    splitChk (Chart14.jet 6 0 2 Div14b.J3) gK20 = true ∧
      splitChk (Chart14.jet 6 0 3 Div14b.J3) gK30 = true ∧
      splitChk (Chart14.jet 6 1 0 Div14b.J3) gK01 = true ∧
      splitChk (Chart14.jet 6 1 1 Div14b.J3) gK11 = true ∧
      splitChk M3T gM3 = true ∧ splitChk G3P gG3 = true ∧ Chart14.intB M31T = true := by
  have h : chkJ3 = true := chkJ3_ok
  simp only [chkJ3, Bool.and_eq_true] at h
  exact ⟨h.1.1.1.1.1.1, h.1.1.1.1.1.2, h.1.1.1.1.2, h.1.1.1.2, h.1.1.2, h.1.2, h.2⟩

/-! ## Values at a point -/

/-- `x = 7 · (x/7)` for the polynomials. -/
theorem eval_smul7 (v : ℕ → C7) (p : QPoly) : eval v p = 7 * eval v (smul (1 / 7) p) := by
  rw [eval_smul, ← mul_assoc]
  have e : (7 : C7) * algebraMap ℚ C7 (1 / 7) = 1 := by
    rw [← map_ofNat (algebraMap ℚ C7) 7, ← map_mul]
    norm_num
  rw [e, one_mul]

/-- A polynomial whose seventh is integral has a value of norm at most `1/7`. -/
theorem norm_le_of_intB {v : ℕ → C7} (hv : ∀ i, ‖v i‖ ≤ 1) {p : QPoly}
    (h : Chart14.intB (smul (1 / 7) p) = true) : ‖eval v p‖ ≤ 7⁻¹ := by
  rw [eval_smul7]
  exact norm_seven_mul_le _ (UFlat.norm_eval_le_one' hv _ (Chart14.intB_spec h))

section Point

variable {S : Type*} [CommRing S] {ψ : S →+* Rk 1} (κ : F7 →+* S)
  (hκ : ∀ x, ψ (κ x) = ιk 1 x) {a0 b0 d0 B0 C0 : F7} {θ : S} {a b d B C H D t h : C7}

include hκ in
/-- **The census value of checked split data** is the residue of the value at the point. -/
theorem Rg_jet (ra : Rg (ιk 1) a0 a) (rb : Rg (ιk 1) b0 b) (rd : Rg (ιk 1) d0 d)
    (rB : Rg (ιk 1) B0 B) (rC : Rg (ιk 1) C0 C) (hθ : Rg ψ θ H) {T : QPoly} {G : JD}
    (hT : splitChk T G = true) :
    Rg ψ (bval κ B0 C0 (btab κ θ (rtab (toJZ G) (pt3 a0 b0 d0))))
      (eval (Chart14.wS a b d B C H D t h) T) := by
  have hv : ∀ i < 3, Rg (ιk 1) (pt3 a0 b0 d0 i) (Chart14.wS a b d B C H D t h (i + 30)) := by
    intro i hi
    interval_cases i
    · simpa [pt3, Chart14.wS] using ra
    · simpa [pt3, Chart14.wS] using rb
    · simpa [pt3, Chart14.wS] using rd
  have e := splitChk_eval hT (Chart14.wS a b d B C H D t h)
  have w33 : Chart14.wS a b d B C H D t h 33 = B := by simp [Chart14.wS]
  have w34 : Chart14.wS a b d B C H D t h 34 = C := by simp [Chart14.wS]
  have w35 : Chart14.wS a b d B C H D t h 35 = H := by simp [Chart14.wS]
  rw [w33, w34, w35] at e
  rw [e]
  exact Rg_jv κ hκ hv hθ rB rC G (splitChk_data hT)

include hκ in
/-- **The relations of the jets at a point** (an exact root `H` of `q`). -/
theorem jets_rel (ra : Rg (ιk 1) a0 a) (rb : Rg (ιk 1) b0 b) (rd : Rg (ιk 1) d0 d)
    (rB : Rg (ιk 1) B0 B) (rC : Rg (ιk 1) C0 C) (hθ : Rg ψ θ H) (hD : ‖D‖ ≤ 1) (ht : ‖t‖ ≤ 1)
    (hh : ‖h‖ ≤ 1) (hq : Cubic22.qcub a b d H = 0) :
    JRg ψ (jvAt κ (btAt κ θ (rtAt (pt3 a0 b0 d0))) B0 C0) (Chart14.jetsAt a b d B C H D t h)
        (eval (Chart14.wS a b d B C H D t h) M2T) (eval (Chart14.wS a b d B C H D t h) M3T)
        (eval (Chart14.wS a b d B C H D t h) G3P) ∧
      JSide (Chart14.jetsAt a b d B C H D t h) (eval (Chart14.wS a b d B C H D t h) M2T)
        (eval (Chart14.wS a b d B C H D t h) M3T) (eval (Chart14.wS a b d B C H D t h) G3P) := by
  obtain ⟨pR20, pR30, pR01, pR11⟩ := chkR_parts
  obtain ⟨pJ20, pJ30, pJ01, pJ11, pM2, pj10⟩ := chkJ2_parts
  obtain ⟨pA10, pa00⟩ := chkAG_parts
  obtain ⟨pV20, pV01, pv00, pv10⟩ := chkVG_parts
  obtain ⟨pK20, pK30, pK01, pK11, pM3, pG3, pM31⟩ := chkJ3_parts
  have hw : ∀ i, ‖Chart14.wS a b d B C H D t h i‖ ≤ 1 :=
    Chart14.wS_le ra.norm_le rb.norm_le rd.norm_le rB.norm_le rC.norm_le hθ.norm_le hD ht hh
  have hqP : eval (Chart14.wS a b d B C H D t h) Chart14.qP = 0 := by
    rw [Chart14.eval_qP, hq]
  -- Every field is first put in reduced form by `dsimp`: unifying a value against an unreduced
  -- projection such as `(jvAt …).r20` or `(jetsAt …).ρ20` makes the unifier unfold `bval`/`eval`
  -- into the data (this is what overflowed before).
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩,
    ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · dsimp only [jvAt, btAt, rtAt, Chart14.jetsAt, Chart14.Jv, zR20]
    exact Rg_jet (D := D) (t := t) (h := h) κ hκ ra rb rd rB rC hθ pR20
  · dsimp only [jvAt, btAt, rtAt, Chart14.jetsAt, Chart14.Jv, zR30]
    exact Rg_jet (D := D) (t := t) (h := h) κ hκ ra rb rd rB rC hθ pR30
  · dsimp only [jvAt, btAt, rtAt, Chart14.jetsAt, Chart14.Jv, zR01]
    exact Rg_jet (D := D) (t := t) (h := h) κ hκ ra rb rd rB rC hθ pR01
  · dsimp only [jvAt, btAt, rtAt, Chart14.jetsAt, Chart14.Jv, zR11]
    exact Rg_jet (D := D) (t := t) (h := h) κ hκ ra rb rd rB rC hθ pR11
  · dsimp only [jvAt, btAt, rtAt, Chart14.jetsAt, Chart14.Jv, zJ20]
    exact Rg_jet (D := D) (t := t) (h := h) κ hκ ra rb rd rB rC hθ pJ20
  · dsimp only [jvAt, btAt, rtAt, Chart14.jetsAt, Chart14.Jv, zJ30]
    exact Rg_jet (D := D) (t := t) (h := h) κ hκ ra rb rd rB rC hθ pJ30
  · dsimp only [jvAt, btAt, rtAt, Chart14.jetsAt, Chart14.Jv, zJ01]
    exact Rg_jet (D := D) (t := t) (h := h) κ hκ ra rb rd rB rC hθ pJ01
  · dsimp only [jvAt, btAt, rtAt, Chart14.jetsAt, Chart14.Jv, zJ11]
    exact Rg_jet (D := D) (t := t) (h := h) κ hκ ra rb rd rB rC hθ pJ11
  · dsimp only [jvAt, btAt, rtAt, zM2]
    exact Rg_jet (D := D) (t := t) (h := h) κ hκ ra rb rd rB rC hθ pM2
  · dsimp only [jvAt, btAt, rtAt, Chart14.jetsAt, Chart14.Jv, zA10]
    exact Rg_jet (D := D) (t := t) (h := h) κ hκ ra rb rd rB rC hθ pA10
  · dsimp only [jvAt, btAt, rtAt, Chart14.jetsAt, Chart14.Jv, zK20]
    exact Rg_jet (D := D) (t := t) (h := h) κ hκ ra rb rd rB rC hθ pK20
  · dsimp only [jvAt, btAt, rtAt, Chart14.jetsAt, Chart14.Jv, zK30]
    exact Rg_jet (D := D) (t := t) (h := h) κ hκ ra rb rd rB rC hθ pK30
  · dsimp only [jvAt, btAt, rtAt, Chart14.jetsAt, Chart14.Jv, zK01]
    exact Rg_jet (D := D) (t := t) (h := h) κ hκ ra rb rd rB rC hθ pK01
  · dsimp only [jvAt, btAt, rtAt, Chart14.jetsAt, Chart14.Jv, zK11]
    exact Rg_jet (D := D) (t := t) (h := h) κ hκ ra rb rd rB rC hθ pK11
  · dsimp only [jvAt, btAt, rtAt, zM3]
    exact Rg_jet (D := D) (t := t) (h := h) κ hκ ra rb rd rB rC hθ pM3
  · dsimp only [jvAt, btAt, rtAt, zG3]
    exact Rg_jet (D := D) (t := t) (h := h) κ hκ ra rb rd rB rC hθ pG3
  · dsimp only [jvAt, btAt, rtAt, Chart14.jetsAt, Chart14.Jv, zV20]
    exact Rg_jet (D := D) (t := t) (h := h) κ hκ ra rb rd rB rC hθ pV20
  · dsimp only [jvAt, btAt, rtAt, Chart14.jetsAt, Chart14.Jv, zV01]
    exact Rg_jet (D := D) (t := t) (h := h) κ hκ ra rb rd rB rC hθ pV01
  · dsimp only [Chart14.jetsAt, Chart14.Jv]
  · dsimp only [Chart14.jetsAt, Chart14.Jv]
  · dsimp only [Chart14.jetsAt, Chart14.Jv]
    rw [M2T]
    exact eval_smul7 _ _
  · dsimp only [Chart14.jetsAt, Chart14.Jv]
    rw [j10T] at pj10
    exact norm_le_of_intB hw pj10
  · dsimp only [Chart14.jetsAt, Chart14.Jv]
    rw [a00T] at pa00
    exact norm_le_of_intB hw pa00
  · dsimp only [Chart14.jetsAt, Chart14.Jv]
    have e := eval_smul7 (Chart14.wS a b d B C H D t h)
      (sub (Chart14.jet 6 0 0 Div14b.J3) (mul Chart14.qP G3P))
    rw [eval_sub, eval_mul, hqP, zero_mul, sub_zero] at e
    rw [M3T]
    exact e
  · dsimp only [Chart14.jetsAt, Chart14.Jv]
    refine ⟨eval (Chart14.wS a b d B C H D t h) Chart14.dqP,
      eval (Chart14.wS a b d B C H D t h) M31T, ?_,
      UFlat.norm_eval_le_one' hw _ (Chart14.intB_spec pM31), ?_⟩
    · rw [Chart14.eval_dqP]
      exact (Cubic22.norm_qcub ra.norm_le rb.norm_le rd.norm_le hθ.norm_le).2
    · have e := eval_smul7 (Chart14.wS a b d B C H D t h)
        (sub (sub (Chart14.jet 6 0 1 Div14b.J3) (mul Chart14.dqP G3P)) (mul Chart14.qP G3HP))
      rw [eval_sub, eval_sub, eval_mul, eval_mul, hqP, zero_mul, sub_zero] at e
      rw [M31T, ← e]
      ring
  · dsimp only [Chart14.jetsAt, Chart14.Jv]
    rw [v00T] at pv00
    exact norm_le_of_intB hw pv00
  · dsimp only [Chart14.jetsAt, Chart14.Jv]
    rw [v10T] at pv10
    exact norm_le_of_intB hw pv10

end Point

/-! ## Entries -/

theorem cfg_index {n : ℕ} (hn : n < 49) {B0 C0 : ℕ} (hB : B0 < 7) (hC : C0 < 7)
    (e : n = 7 * B0 + C0) : n / 7 = B0 ∧ n % 7 = C0 := by
  subst e
  omega

section Ent

variable {S : Type*} [CommRing S] [DecidableEq S] {ψ : S →+* Rk 1} (κ : F7 →+* S)
  (hκ : ∀ x, ψ (κ x) = ιk 1 x) {inv : S → S} {θ : S} {R : RT}

/-- The checks of an entry at the configuration `n`. -/
theorem entRes_cfg (hres : (entRes κ inv θ R).1 = true) {n : ℕ} (hn : n < 49) :
    cfgOK inv (jvAt κ (btAt κ θ R) ((n / 7 : ℕ) : F7) ((n % 7 : ℕ) : F7)) = true := by
  unfold entRes at hres
  simp only at hres
  have h := List.all_eq_true.mp hres _ (List.mem_map.mpr ⟨n, List.mem_range.mpr hn, rfl⟩)
  exact h

/-- The mask of an entry at the configuration `n`. -/
theorem entRes_mask {n : ℕ} (hn : n < 49) :
    (entRes κ inv θ R).2.getD n [] =
      cfgMask κ inv θ (jvAt κ (btAt κ θ R) ((n / 7 : ℕ) : F7) ((n % 7 : ℕ) : F7)) := by
  unfold entRes
  simp only [List.map_map]
  rw [getD_map_range _ _ hn]
  rfl

end Ent

end NahmDR.Cen14J
