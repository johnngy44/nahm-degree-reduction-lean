import NahmDR.DU14Sem
import NahmDR.Div14b
import NahmDR.Asm22
import NahmDR.Unit22

/-!
# The determinant-unit census: at most four determinant-unit places (Proposition 14.13)

"A complete classification of modular Nahm sums of rank two" (arXiv:2611.12868), Proposition 14.13.

* `RK_stage`: at a point of `ℂ₇` with integral coordinates, the residue of a divided form is the
  value of its specialisation at the residues of the digits and of `X, Y`.
* `point_facts`: at a determinant-unit point with `Ψ₁ = rD³`, `Ψ₂ = Ψ₃ = Ψ₄ = 0`, the residues
  satisfy the conditions of `DU14Sem.fib_card`.
* **`du_card`**: points with these properties and pairwise different Nahm points (`PtFacts`),
  all with a unit determinant, at a matrix residue whose census passes: at most four.
  Two such points with the same residues are equal (`Unit22.unit_unique`).
-/

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 800000

namespace NahmDR.DU14

open FPoly BPoly Elim14 Kap14 NahmDR.Strassmann NahmDR.FlatExtra NahmDR.Mod14 NahmDR.Asm22

/-! ## The data -/

theorem dataOK_ok : dataOK = true := by native_decide

theorem data_parts : shapeOK 30 7 Div14.R1 = true ∧ shapeOK 30 7 Div14.AG = true ∧
    shapeOK 30 7 Div14.J2 = true ∧ shapeOK 30 7 Div14b.VG = true ∧
    shapeOK 30 7 Div14b.J3 = true ∧ shapeOK 2 28 (BP.psiLit 4) = true ∧ intOK cR = true ∧
    intOK cAG = true ∧ intOK cJ2 = true ∧ intOK cVG = true ∧ intOK cJ3 = true ∧
    intOK c4 = true := by
  have h := dataOK_ok
  simp only [dataOK, Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩, h11⟩, h12⟩ := h
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩

/-! ## Residues of the specialised polynomials -/

theorem RK_int (c : ℤ) : RK (φκ (c : ZMod 7)) (c : C7) := by
  rw [map_intCast]
  exact ⟨(c : O7), rfl, map_intCast _ _⟩

/-- The residue of `Σ cᵢ Xⁱ` (integer coefficients). -/
theorem RK_horner {x : κ7} {X : C7} (rX : RK x X) :
    ∀ l : List ℤ, RK (ev1 φκ x (l.map fun z : ℤ => (z : ZMod 7))) (Calc.hornerVal X l)
  | [] => by
    rw [List.map_nil, ev1_nil]
    exact RK.zero
  | c :: l => by
    rw [List.map_cons, ev1_cons]
    exact (RK_int c).add (rX.mul (RK_horner rX l))

/-- The same in `Y`. -/
theorem RK_hornerY {x y : κ7} {Y : C7} (rY : RK y Y) :
    ∀ l : List ℤ, RK (ev2 φκ x y ((l.map fun z : ℤ => (z : ZMod 7)).map fun c => [c]))
      (Calc.hornerVal Y l)
  | [] => by
    rw [List.map_nil, List.map_nil, ev2_nil]
    exact RK.zero
  | c :: l => by
    rw [List.map_cons, List.map_cons, ev2_cons, ev1_const]
    exact (RK_int c).add (rY.mul (RK_hornerY rY l))

theorem RK_evalP_X {x : κ7} {X : C7} (rX : RK x X) (k : ℕ) :
    RK (ev1 φκ x (pk k)) (evalP k X) := by
  rw [Calc.evalP_eq_hornerVal]
  exact RK_horner rX (Calc.pnc k)

theorem RK_evalP_Y {x y : κ7} {Y : C7} (rY : RK y Y) (k : ℕ) :
    RK (ev2 φκ x y ((pk k).map fun c => [c])) (evalP k Y) := by
  rw [Calc.evalP_eq_hornerVal]
  exact RK_hornerY rY (Calc.pnc k)

section Point

variable {a b d B C X Y : C7} {a0 b0 d0 B0 C0 : ℕ} {x y : κ7}

theorem RK_stage (ra : ‖a - a0‖ < 1) (rb : ‖b - b0‖ < 1) (rd : ‖d - d0‖ < 1)
    (rB : ‖B - B0‖ < 1) (rC : ‖C - C0‖ < 1) (rX : RK x X) (rY : RK y Y) {P : QPoly}
    (hP : shapeOK 30 7 P = true) (hI : intOK (compact 30 7 P) = true) :
    RK (ev2 φκ x y (stage2 (B0 : ZMod 7) (C0 : ZMod 7)
        (stage1 (a0 : ZMod 7) (b0 : ZMod 7) (d0 : ZMod 7) (compact 30 7 P))))
      (QPoly.eval (Div14.pt a b d B C X Y) P) := by
  rw [ev2_stage φκ x y _ _ _ _ _ _ length_compact, eval_compact hP]
  refine RK_evT (fun j => ?_) _ hI
  dsimp only
  rcases j with _ | _ | _ | _ | _ | _ | _ | j
  · simpa [v7, Div14.pt] using RK.digit ra
  · simpa [v7, Div14.pt] using RK.digit rb
  · simpa [v7, Div14.pt] using RK.digit rd
  · simpa [v7, Div14.pt] using RK.digit rB
  · simpa [v7, Div14.pt] using RK.digit rC
  · simpa [v7, Div14.pt] using rX
  · simpa [v7, Div14.pt] using rY
  · have h1 : v7 φκ x y (a0 : ZMod 7) (b0 : ZMod 7) (d0 : ZMod 7) (φκ (B0 : ZMod 7))
        (φκ (C0 : ZMod 7)) (j + 1 + 1 + 1 + 1 + 1 + 1 + 1) = 0 := by
      simp only [v7]
      rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
        if_neg (by omega), if_neg (by omega), if_neg (by omega)]
    have h2 : Div14.pt a b d B C X Y (30 + (j + 1 + 1 + 1 + 1 + 1 + 1 + 1)) = 0 := by
      simp only [Div14.pt]
      rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
        if_neg (by omega), if_neg (by omega), if_neg (by omega)]
    rw [h1, h2]
    exact RK.zero

theorem RK_Dbp (ra : ‖a - a0‖ < 1) (rb : ‖b - b0‖ < 1) (rd : ‖d - d0‖ < 1) (rX : RK x X)
    (rY : RK y Y) :
    RK (ev2 φκ x y (Dbp (a0 : ZMod 7) (b0 : ZMod 7) (d0 : ZMod 7))) (hessDet a b d X Y) := by
  rw [ev2_Dbp, hessDet, sq]
  exact ((RK.digit ra).add rX |>.mul ((RK.digit rd).add rY)).sub
    ((RK.digit rb).mul (RK.digit rb))

/-- The residues of the universal variables. -/
theorem RK_vals4 (ra : ‖a - a0‖ < 1) (rb : ‖b - b0‖ < 1) (rd : ‖d - d0‖ < 1)
    (rB : ‖B - B0‖ < 1) (rC : ‖C - C0‖ < 1) (rX : RK x X) (rY : RK y Y) (j : ℕ) :
    RK (ev2 φκ x y (vals4 (a0 : ZMod 7) (b0 : ZMod 7) (d0 : ZMod 7) (B0 : ZMod 7) (C0 : ZMod 7) j))
      (Top5.uval5 a b d B C X Y (2 + j)) := by
  by_cases h6 : j < 6
  · interval_cases j
    · rw [show (2 + 0 : ℕ) = 2 from rfl, Top5.uv2]
      simpa [vals4] using RK_Dbp ra rb rd rX rY
    · rw [show (2 + 1 : ℕ) = 3 from rfl, Top5.uv3]
      have e : ev2 φκ x y (vals4 (a0 : ZMod 7) b0 d0 B0 C0 1) = φκ (d0 : ZMod 7) + y := by
        simp [vals4, ev2_cons, ev1_cons]
      rw [e]
      exact (RK.digit rd).add rY
    · rw [show (2 + 2 : ℕ) = 4 from rfl, Top5.uv4]
      have e : ev2 φκ x y (vals4 (a0 : ZMod 7) b0 d0 B0 C0 2) = -φκ (b0 : ZMod 7) := by
        simp [vals4, ev2_cons, ev1_cons]
      rw [e]
      exact (RK.digit rb).neg
    · rw [show (2 + 3 : ℕ) = 5 from rfl, Top5.uv5]
      have e : ev2 φκ x y (vals4 (a0 : ZMod 7) b0 d0 B0 C0 3) = φκ (a0 : ZMod 7) + x := by
        simp [vals4, ev2_cons, ev1_cons]
      rw [e]
      exact (RK.digit ra).add rX
    · rw [show (2 + 4 : ℕ) = 6 from rfl, Top5.uv6]
      have e : ev2 φκ x y (vals4 (a0 : ZMod 7) b0 d0 B0 C0 4) = φκ (B0 : ZMod 7) := by
        simp [vals4, ev2_cons, ev1_cons]
      rw [e]
      exact RK.digit rB
    · rw [show (2 + 5 : ℕ) = 7 from rfl, Top5.uv7]
      have e : ev2 φκ x y (vals4 (a0 : ZMod 7) b0 d0 B0 C0 5) = φκ (C0 : ZMod 7) := by
        simp [vals4, ev2_cons, ev1_cons]
      rw [e]
      exact RK.digit rC
  · by_cases h16 : j ≤ 16
    · have e1 : vals4 (a0 : ZMod 7) (b0 : ZMod 7) (d0 : ZMod 7) (B0 : ZMod 7) (C0 : ZMod 7) j =
          [pk (j - 6)] := by
        simp only [vals4]
        rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
          if_neg (by omega), if_neg (by omega), if_pos h16]
      have e2 : Top5.uval5 a b d B C X Y (2 + j) = evalP (j - 6) X := by
        simp only [Top5.uval5]
        rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
          if_neg (by omega), if_neg (by omega), if_pos (by omega),
          show 2 + j - 8 = j - 6 by omega]
      rw [e1, e2, ev2_cons, ev2_nil, mul_zero, add_zero]
      exact RK_evalP_X rX (j - 6)
    · by_cases h27 : j ≤ 27
      · have e1 : vals4 (a0 : ZMod 7) (b0 : ZMod 7) (d0 : ZMod 7) (B0 : ZMod 7) (C0 : ZMod 7) j =
            (pk (j - 17)).map fun c => [c] := by
          simp only [vals4]
          rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
            if_neg (by omega), if_neg (by omega), if_neg h16, if_pos h27]
        have e2 : Top5.uval5 a b d B C X Y (2 + j) = evalP (j - 17) Y := by
          simp only [Top5.uval5]
          rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
            if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos (by omega),
            show 2 + j - 19 = j - 17 by omega]
        rw [e1, e2]
        exact RK_evalP_Y rY (j - 17)
      · have e1 : vals4 (a0 : ZMod 7) (b0 : ZMod 7) (d0 : ZMod 7) (B0 : ZMod 7) (C0 : ZMod 7) j =
            [] := by
          simp only [vals4]
          rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
            if_neg (by omega), if_neg (by omega), if_neg h16, if_neg h27]
        have e2 : Top5.uval5 a b d B C X Y (2 + j) = 0 := by
          simp only [Top5.uval5]
          rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
            if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]
        rw [e1, e2, ev2_nil]
        exact RK.zero

end Point

/-! ## The facts at a determinant-unit point -/

/-- `‖c‖ < 1` from a residue `0`. -/
theorem zero_of_RK {z : κ7} {c : C7} (h : RK z c) (hc : ‖c‖ < 1) : z = 0 := h.eq_zero_iff.mpr hc

theorem rat_rk (q : ℚ) (hq : ¬ 7 ∣ q.den) : RK (φκ (Residue7.red q)) (q : C7) := by
  have h := RK.rat hq
  rwa [eq_ratCast] at h

theorem den36 : ¬ 7 ∣ (36 / 5 : ℚ).den := by native_decide
theorem den138 : ¬ 7 ∣ (138 / 5 : ℚ).den := by native_decide
theorem den2652 : ¬ 7 ∣ (2652 / 25 : ℚ).den := by native_decide

theorem cast36 : ((36 / 5 : ℚ) : C7) = 36 / 5 := by rw [Rat.cast_div, Rat.cast_ofNat, Rat.cast_ofNat]
theorem cast138 : ((138 / 5 : ℚ) : C7) = 138 / 5 := by rw [Rat.cast_div, Rat.cast_ofNat, Rat.cast_ofNat]
theorem cast2652 : ((2652 / 25 : ℚ) : C7) = 2652 / 25 := by rw [Rat.cast_div, Rat.cast_ofNat, Rat.cast_ofNat]

/-- **The residues at a determinant-unit point satisfy the conditions of a fibre.** -/
theorem point_facts {a b d B C r X Y : C7} {a0 b0 d0 B0 C0 r0 : ℕ}
    (ra : ‖a - a0‖ < 1) (rb : ‖b - b0‖ < 1) (rd : ‖d - d0‖ < 1) (rB : ‖B - B0‖ < 1)
    (rC : ‖C - C0‖ < 1) (rr : ‖r - r0‖ < 1) (nX : ‖X‖ = 1) (n1X : ‖1 + X‖ = 1) (nY : ‖Y‖ = 1)
    (n1Y : ‖1 + Y‖ = 1) (nD : ‖hessDet a b d X Y‖ = 1)
    (h1 : Psi a b d B C X Y 1 = hessDet a b d X Y ^ 3 * r) (h2 : Psi a b d B C X Y 2 = 0)
    (h3 : Psi a b d B C X Y 3 = 0) (h4 : Psi a b d B C X Y 4 = 0) {x y : κ7} (rX : RK x X)
    (rY : RK y Y) :
    let R := stage2 (B0 : ZMod 7) (C0 : ZMod 7) (stage1 (a0 : ZMod 7) (b0 : ZMod 7) (d0 : ZMod 7) cR)
    let AG := stage2 (B0 : ZMod 7) (C0 : ZMod 7) (stage1 (a0 : ZMod 7) (b0 : ZMod 7) (d0 : ZMod 7) cAG)
    let J2 := stage2 (B0 : ZMod 7) (C0 : ZMod 7) (stage1 (a0 : ZMod 7) (b0 : ZMod 7) (d0 : ZMod 7) cJ2)
    let VG := stage2 (B0 : ZMod 7) (C0 : ZMod 7) (stage1 (a0 : ZMod 7) (b0 : ZMod 7) (d0 : ZMod 7) cVG)
    let J3 := stage2 (B0 : ZMod 7) (C0 : ZMod 7) (stage1 (a0 : ZMod 7) (b0 : ZMod 7) (d0 : ZMod 7) cJ3)
    let D := Dbp (a0 : ZMod 7) (b0 : ZMod 7) (d0 : ZMod 7)
    ev2 φκ x y (F1 R D (r0 : ZMod 7)) = 0 ∧ ev2 φκ x y (F2 J2 AG D (r0 : ZMod 7)) = 0 ∧
      ev2 φκ x y (F3 J3 VG AG D (r0 : ZMod 7)) = 0 ∧ x ≠ 0 ∧ 1 + x ≠ 0 ∧ y ≠ 0 ∧ 1 + y ≠ 0 ∧
      ev2 φκ x y D ≠ 0 ∧
      ∀ (m s : FP) (G : BP), ev1 φκ x m = 0 → ev2 φκ x y G = 0 →
        ev2 φκ x y (evL m s G (vals4 (a0 : ZMod 7) (b0 : ZMod 7) (d0 : ZMod 7) (B0 : ZMod 7)
          (C0 : ZMod 7)) c4) = 0 := by
  intro R AG J2 VG J3 D
  obtain ⟨sR, sA, sJ2, sV, sJ3, s4, iR, iA, iJ2, iV, iJ3, i4⟩ := data_parts
  have hD0 : hessDet a b d X Y ≠ 0 := fun h => by rw [h, norm_zero] at nD; exact zero_ne_one nD
  -- the residues of the specialised polynomials
  have rR := RK_stage ra rb rd rB rC rX rY sR iR
  have rA := RK_stage ra rb rd rB rC rX rY sA iA
  have rJ2 := RK_stage ra rb rd rB rC rX rY sJ2 iJ2
  have rV := RK_stage ra rb rd rB rC rX rY sV iV
  have rJ3 := RK_stage ra rb rd rB rC rX rY sJ3 iJ3
  have rD := RK_Dbp ra rb rd rX rY
  have r0r : RK (φκ (r0 : ZMod 7)) r := RK.digit rr
  have r36 : RK (φκ c36) (36 / 5) := by
    have h := rat_rk (36 / 5) den36
    rwa [cast36] at h
  have r138 : RK (φκ c138) (138 / 5) := by
    have h := rat_rk (138 / 5) den138
    rwa [cast138] at h
  have r2652 : RK (φκ c2652) (2652 / 25) := by
    have h := rat_rk (2652 / 25) den2652
    rwa [cast2652] at h
  -- the values at the point
  have p1 := Div14.psi_one a b d B C X Y hD0
  have p2 := Div14.psi2_div a b d B C X Y hD0
  have p3 := Div14b.psi3_div a b d B C X Y hD0
  rw [h1] at p1
  rw [h2, h1] at p2
  rw [h3, h1] at p3
  have hE2 : hessDet a b d X Y ^ 2 ≠ 0 := pow_ne_zero 2 hD0
  have hE3 : hessDet a b d X Y ^ 3 ≠ 0 := pow_ne_zero 3 hD0
  generalize hE : hessDet a b d X Y = E at p1 p2 p3 rD nD hE2 hE3
  generalize hvR : QPoly.eval (Div14.pt a b d B C X Y) Div14.R1 = vR at p1 rR
  generalize hvA : QPoly.eval (Div14.pt a b d B C X Y) Div14.AG = vA at p2 p3 rA
  generalize hvJ2 : QPoly.eval (Div14.pt a b d B C X Y) Div14.J2 = vJ2 at p2 rJ2
  generalize hvV : QPoly.eval (Div14.pt a b d B C X Y) Div14b.VG = vV at p3 rV
  generalize hvJ3 : QPoly.eval (Div14.pt a b d B C X Y) Div14b.J3 = vJ3 at p3 rJ3
  have e2 : vJ2 + r * (E ^ 2 * vA) + 36 / 5 * r ^ 2 * E ^ 4 = 0 := by
    have h' : E ^ 2 * (vJ2 + r * (E ^ 2 * vA) + 36 / 5 * r ^ 2 * E ^ 4) = 0 := by
      linear_combination -p2
    exact (mul_eq_zero.mp h').resolve_left hE2
  have e3 : vJ3 + r * (E ^ 2 * vV) + 138 / 5 * r ^ 2 * (E ^ 4 * vA) +
      2652 / 25 * r ^ 3 * E ^ 6 = 0 := by
    have h' : E ^ 3 * (vJ3 + r * (E ^ 2 * vV) + 138 / 5 * r ^ 2 * (E ^ 4 * vA) +
        2652 / 25 * r ^ 3 * E ^ 6) = 0 := by
      linear_combination -p3
    exact (mul_eq_zero.mp h').resolve_left hE3
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- `F₁ = R - r₀D³`
    have h := rR.sub (r0r.mul (rD.pow 3))
    rw [← ev2_F1] at h
    refine h.eq_zero_iff.mpr ?_
    rw [← p1, show E ^ 3 * r - r * E ^ 3 = 0 by ring, norm_zero]
    norm_num
  · -- `F₂ = J₂ + r₀D²A_G + 36/5 r₀²D⁴`
    have h := (rJ2.add (r0r.mul ((rD.pow 2).mul rA))).add ((r36.mul (r0r.pow 2)).mul (rD.pow 4))
    rw [← ev2_F2] at h
    refine h.eq_zero_iff.mpr ?_
    rw [e2, norm_zero]
    norm_num
  · -- `F₃`
    have h := ((rJ3.add (r0r.mul ((rD.pow 2).mul rV))).add
      ((r138.mul (r0r.pow 2)).mul ((rD.pow 4).mul rA))).add ((r2652.mul (r0r.pow 3)).mul (rD.pow 6))
    rw [← ev2_F3] at h
    refine h.eq_zero_iff.mpr ?_
    rw [e3, norm_zero]
    norm_num
  · exact rX.ne_zero nX
  · exact (RK.one.add rX).ne_zero n1X
  · exact rY.ne_zero nY
  · exact (RK.one.add rY).ne_zero n1Y
  · exact rD.ne_zero nD
  · intro m s G hm hG
    rw [ev2_evL φκ hm hG]
    have hv := RK_evT (fun j => RK_vals4 (a0 := a0) (b0 := b0) (d0 := d0) (B0 := B0) (C0 := C0)
      ra rb rd rB rC rX rY j) c4 i4
    refine hv.eq_zero_iff.mpr ?_
    have e4 : evT (algebraMap ℚ C7) (fun j => Top5.uval5 a b d B C X Y (2 + j)) c4 = 0 := by
      have j4 : (4 : ℕ) ∈ [1, 2, 3, 4] := by decide
      rw [c4, ← eval_compact s4, Div14.eval_psiLit' j4, Wt22.eval_psi4 hD0 j4, h4]
    rw [e4, norm_zero]
    norm_num


/-! ## Determinant-unit points -/

theorem fib_of_mat {a0 b0 d0 : ZMod 7} (h : matOK a0 b0 d0 = true) {B0 C0 r0 : ℕ} (hB : B0 < 7)
    (hC : C0 < 7) (hr : r0 < 7) :
    fibOK (stage2 (B0 : ZMod 7) (C0 : ZMod 7) (stage1 a0 b0 d0 cR))
      (stage2 (B0 : ZMod 7) (C0 : ZMod 7) (stage1 a0 b0 d0 cAG))
      (stage2 (B0 : ZMod 7) (C0 : ZMod 7) (stage1 a0 b0 d0 cJ2))
      (stage2 (B0 : ZMod 7) (C0 : ZMod 7) (stage1 a0 b0 d0 cVG))
      (stage2 (B0 : ZMod 7) (C0 : ZMod 7) (stage1 a0 b0 d0 cJ3)) (Dbp a0 b0 d0)
      (vals4 a0 b0 d0 (B0 : ZMod 7) (C0 : ZMod 7)) (r0 : ZMod 7) = true := by
  simp only [matOK, List.all_eq_true, List.mem_range] at h
  exact h B0 hB C0 hC r0 hr

/-- **At most four determinant-unit points** (Proposition 14.13). Points indexed by `ι`, with
the Nahm facts `PtFacts` and a unit determinant, different points having different `(x, y)`,
at a matrix residue whose census passes. -/
theorem du_card {ι : Type*} [Fintype ι] {m : ℕ} {α β δ : ℤ} (hm : Nat.Coprime 7 m)
    {a b d B C r : C7} (ha : a * m = α) (hb : b * m = β) (hd : d * m = δ)
    {a0 b0 d0 B0 C0 r0 : ℕ} (hB0 : B0 < 7) (hC0 : C0 < 7) (hr0 : r0 < 7)
    (ca : ‖a - a0‖ < 1) (cb : ‖b - b0‖ < 1) (cd : ‖d - d0‖ < 1) (cB : ‖B - B0‖ < 1)
    (cC : ‖C - C0‖ < 1) (cr : ‖r - r0‖ < 1)
    (hmat : matOK (a0 : ZMod 7) (b0 : ZMod 7) (d0 : ZMod 7) = true)
    (x y X Y : ι → C7) (hpt : ∀ i, PtFacts a b d B C r m α β δ (x i) (y i) (X i) (Y i))
    (hinj : ∀ i j, x i = x j → y i = y j → i = j)
    (hDu : ∀ i, ‖hessDet a b d (X i) (Y i)‖ = 1) :
    Fintype.card ι ≤ 4 := by
  classical
  have hf : Function.Injective fun i => (res (X i), res (Y i)) := by
    intro i j hij
    have e1 : res (X i) = res (X j) := congrArg Prod.fst hij
    have e2 : res (Y i) = res (Y j) := congrArg Prod.snd hij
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
      P.E2 Q.E1 Q.E2 (hDu i) ndx ndy
    exact (hinj j i ex ey).symm
  rw [← Finset.card_univ, ← Finset.card_image_of_injective _ hf]
  refine fib_card φκ (fib_of_mat hmat hB0 hC0 hr0) _ fun z hz => ?_
  obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hz
  have P := hpt i
  exact point_facts ca cb cd cB cC cr P.uX P.uX1 P.uY P.uY1 (hDu i) (Psi_one P.h1)
    (Psi_zero (P.hl 2 (by decide))) (Psi_zero (P.hl 3 (by decide)))
    (Psi_zero (P.hl 4 (by decide))) (RK_res P.uX.le) (RK_res P.uY.le)

/-! ## The census over the regular residues -/

theorem chunkOK_append (L1 L2 : List ℕ) : chunkOK (L1 ++ L2) = (chunkOK L1 && chunkOK L2) := by
  simp only [chunkOK, List.all_append]

theorem mem_regs {a0 b0 d0 : ℕ} (ha : a0 < 7) (hb : b0 < 7) (hd : d0 < 7)
    (hreg : Cen22.regular (a0 : ZMod 7) (b0 : ZMod 7) (d0 : ZMod 7) = true) :
    49 * a0 + 7 * b0 + d0 ∈ regs := by
  have e1 : (49 * a0 + 7 * b0 + d0) / 49 = a0 := by omega
  have e2 : (49 * a0 + 7 * b0 + d0) / 7 % 7 = b0 := by omega
  have e3 : (49 * a0 + 7 * b0 + d0) % 7 = d0 := by omega
  simp only [regs, List.mem_filter, List.mem_range]
  refine ⟨by omega, ?_⟩
  rw [e1, e2, e3]
  exact hreg

theorem matOK_of_chunk {a0 b0 d0 : ℕ} (ha : a0 < 7) (hb : b0 < 7) (hd : d0 < 7)
    (hreg : Cen22.regular (a0 : ZMod 7) (b0 : ZMod 7) (d0 : ZMod 7) = true)
    (hall : chunkOK regs = true) : matOK (a0 : ZMod 7) (b0 : ZMod 7) (d0 : ZMod 7) = true := by
  have h := List.all_eq_true.mp hall _ (mem_regs ha hb hd hreg)
  have e1 : (49 * a0 + 7 * b0 + d0) / 49 = a0 := by omega
  have e2 : (49 * a0 + 7 * b0 + d0) / 7 % 7 = b0 := by omega
  have e3 : (49 * a0 + 7 * b0 + d0) % 7 = d0 := by omega
  rw [e1, e2, e3] at h
  exact h

end NahmDR.DU14
