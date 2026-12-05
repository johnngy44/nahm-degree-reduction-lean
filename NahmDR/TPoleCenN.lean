import NahmDR.TPoleCenNDefs
import NahmDR.TPoleNorm
import NahmDR.DUZ

/-!
# The eight fibres with a quadratic unit point: semantics

`TPoleCenNDefs`: at a fibre passing the check `fibOKn q`, the determinant-unit points are at most
two and their coordinate `X` is a root of `q` in the residue field (`fib_factsn`). At the places
of an index type `ι` whose points are determinant-unit points this gives `du_factsn`: at most two
places, and `X² + bX + c ≡ 0` modulo the maximal ideal at each of them. With the norm of `X`
(`TPoleNorm.no_unit_53`, `TPoleNorm.no_unit_45`) there is no such place: `no_place_53`,
`no_place_45`.
-/

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 1000000

namespace NahmDR.TPoleCen

open FPoly BPoly Elim14 Kap14 NahmDR.Strassmann NahmDR.FlatExtra NahmDR.Mod14 NahmDR.Asm22
  NahmDR.DU14 NahmDR.DUZ

section Fib

variable {K : Type*} [Field K] (φ : ZMod 7 →+* K)

/-- **The points of a fibre with a quadratic leaf**: at most two, on the modulus `q`. -/
theorem fib_factsn {q : FP} {a0 d0 : ZMod 7} {R AG J2 VG J3 D : BP} {v : ℕ → BP} {r0 : ZMod 7}
    (hchk : fibOKn q a0 d0 R AG J2 VG J3 D r0 = true) (T : Finset (K × K))
    (hT : ∀ z ∈ T, ev2 φ z.1 z.2 (F1 R D r0) = 0 ∧ ev2 φ z.1 z.2 (F2 J2 AG D r0) = 0 ∧
      ev2 φ z.1 z.2 (F3 J3 VG AG D r0) = 0 ∧ z.1 ≠ 0 ∧ 1 + z.1 ≠ 0 ∧ z.2 ≠ 0 ∧ 1 + z.2 ≠ 0 ∧
      ev2 φ z.1 z.2 D ≠ 0 ∧
      ∀ (m s : FP) (G : BP), ev1 φ z.1 m = 0 → ev2 φ z.1 z.2 G = 0 →
        ev2 φ z.1 z.2 (evL m s G v c4) = 0) :
    T.card ≤ 2 ∧ ∀ z ∈ T, ev1 φ z.1 q = 0 := by
  have hsol : ∀ z ∈ T, ∃ p ∈ solve (stripD a0 d0 D 6 (F1 R D r0))
      (stripD a0 d0 D 6 (F2 J2 AG D r0)) (stripD a0 d0 D 6 (F3 J3 VG AG D r0)) D,
      OnLeaf φ z.1 z.2 p := by
    intro z hz
    obtain ⟨h1, h2, h3, hx, hx1, hy, hy1, hD, -⟩ := hT z hz
    exact solve_sound φ (ev2_stripD φ hD 6 _ h1) (ev2_stripD φ hD 6 _ h2)
      (ev2_stripD φ hD 6 _ h3) hx hx1 hy hy1 hD
  rw [fibOKn, Bool.and_eq_true] at hchk
  obtain ⟨hbd, hall⟩ := hchk
  refine ⟨card_le_of_boundOK φ hbd T hsol, fun z hz => ?_⟩
  obtain ⟨p, hp, hp'⟩ := hsol z hz
  have hq : feq p.1 q = true := List.all_eq_true.mp hall p hp
  rw [← ev1_of_feq φ z.1 hq]
  exact hp'.1

end Fib

/-! ## The census -/

/-- A fibre of `matOKn`. -/
theorem fib_of_matn {q : FP} {r0 : ℕ} {a0 b0 d0 : ZMod 7} (h : matOKn q r0 a0 b0 d0 = true)
    {B0 C0 : ℕ} (hB : B0 = 3 ∨ B0 = 4) (hC : C0 = 0 ∨ C0 = 1) :
    fibOKn q a0 d0 (stage2 (B0 : ZMod 7) (C0 : ZMod 7) (stage1 a0 b0 d0 cR))
      (stage2 (B0 : ZMod 7) (C0 : ZMod 7) (stage1 a0 b0 d0 cAG))
      (stage2 (B0 : ZMod 7) (C0 : ZMod 7) (stage1 a0 b0 d0 cJ2))
      (stage2 (B0 : ZMod 7) (C0 : ZMod 7) (stage1 a0 b0 d0 cVG))
      (stage2 (B0 : ZMod 7) (C0 : ZMod 7) (stage1 a0 b0 d0 cJ3)) (Dbp a0 b0 d0)
      (r0 : ZMod 7) = true := by
  simp only [matOKn, List.all_eq_true] at h
  have mB : B0 ∈ ([3, 4] : List ℕ) := by
    rcases hB with rfl | rfl <;> decide
  have mC : C0 ∈ ([0, 1] : List ℕ) := by
    rcases hC with rfl | rfl <;> decide
  exact h B0 mB C0 mC

/-- A root of `nq b c` in the residue field. -/
theorem root_of_ev1 {b c : ℕ} {X : C7} (hX : ‖X‖ ≤ 1) (h : ev1 φκ (res X) (nq b c) = 0) :
    ‖X ^ 2 + (b : C7) * X + (c : C7)‖ < 1 := by
  have R := RK_res hX
  have R2 : RK (ev1 φκ (res X) (nq b c))
      ((c : C7) + X * ((b : C7) + X * (((1 : ℕ) : C7) + X * 0))) := by
    rw [nq, ev1_cons, ev1_cons, ev1_cons, ev1_nil]
    exact (RK.φnat c).add (R.mul ((RK.φnat b).add (R.mul ((RK.φnat 1).add (R.mul RK.zero)))))
  rw [h] at R2
  have h0 : ‖(c : C7) + X * ((b : C7) + X * (((1 : ℕ) : C7) + X * 0))‖ < 1 :=
    R2.eq_zero_iff.mp rfl
  have e : X ^ 2 + (b : C7) * X + (c : C7) =
      (c : C7) + X * ((b : C7) + X * (((1 : ℕ) : C7) + X * 0)) := by
    first
      | (rw [Nat.cast_one]; ring)
      | (push_cast; ring)
  rw [e]
  exact h0

/-- **The determinant-unit places of a fibre of `matOKn`**: at most two, and the coordinate `X`
is a root of `X² + qb X + qc` modulo the maximal ideal. -/
theorem du_factsn {ι : Type*} [Fintype ι] {m : ℕ} {α β δ : ℤ} (hm : Nat.Coprime 7 m)
    {a b d B C r : C7} (ha : a * m = α) (hb : b * m = β) (hd : d * m = δ)
    {a0 b0 d0 B0 C0 r0 qb qc : ℕ} (hB0 : B0 = 3 ∨ B0 = 4) (hC0 : C0 = 0 ∨ C0 = 1)
    (ca : ‖a - a0‖ < 1) (cb : ‖b - b0‖ < 1) (cd : ‖d - d0‖ < 1) (cB : ‖B - B0‖ < 1)
    (cC : ‖C - C0‖ < 1) (cr : ‖r - r0‖ < 1)
    (hmat : matOKn (nq qb qc) r0 (a0 : ZMod 7) (b0 : ZMod 7) (d0 : ZMod 7) = true)
    (x y X Y : ι → C7) (hpt : ∀ i, PtFacts a b d B C r m α β δ (x i) (y i) (X i) (Y i))
    (hinj : ∀ i j, x i = x j → y i = y j → i = j)
    (hDu : ∀ i, ‖hessDet a b d (X i) (Y i)‖ = 1) :
    Fintype.card ι ≤ 2 ∧ ∀ i, ‖X i ^ 2 + (qb : C7) * X i + (qc : C7)‖ < 1 := by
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
  have hc : (Finset.univ.image fun i => (res (X i), res (Y i))).card = Fintype.card ι := by
    rw [Finset.card_image_of_injective _ hf, Finset.card_univ]
  have key := fib_factsn φκ
    (v := vals4 (a0 : ZMod 7) (b0 : ZMod 7) (d0 : ZMod 7) (B0 : ZMod 7) (C0 : ZMod 7))
    (fib_of_matn hmat hB0 hC0) (Finset.univ.image fun i => (res (X i), res (Y i)))
    fun z hz => by
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hz
      have P := hpt i
      exact point_facts ca cb cd cB cC cr P.uX P.uX1 P.uY P.uY1 (hDu i) (Psi_one P.h1)
        (Psi_zero (P.hl 2 (by decide))) (Psi_zero (P.hl 3 (by decide)))
        (Psi_zero (P.hl 4 (by decide))) (RK_res P.uX.le) (RK_res P.uY.le)
  refine ⟨?_, fun i => ?_⟩
  · rw [← hc]
    exact key.1
  · have P := hpt i
    exact root_of_ev1 P.uX.le
      (key.2 (res (X i), res (Y i))
        (Finset.mem_image_of_mem (fun i => (res (X i), res (Y i))) (Finset.mem_univ i)))

/-- **No determinant-unit place on the fibres `R̄ = 2`**, when the product of the coordinates `X`
over the places is congruent to `±1`. -/
theorem no_place_53 {ι : Type*} [Fintype ι] {m : ℕ} {α β δ : ℤ} (hm : Nat.Coprime 7 m)
    {a b d B C r : C7} (ha : a * m = α) (hb : b * m = β) (hd : d * m = δ)
    {a0 b0 d0 B0 C0 r0 : ℕ} (hB0 : B0 = 3 ∨ B0 = 4) (hC0 : C0 = 0 ∨ C0 = 1)
    (ca : ‖a - a0‖ < 1) (cb : ‖b - b0‖ < 1) (cd : ‖d - d0‖ < 1) (cB : ‖B - B0‖ < 1)
    (cC : ‖C - C0‖ < 1) (cr : ‖r - r0‖ < 1)
    (hmat : matOKn (nq 5 3) r0 (a0 : ZMod 7) (b0 : ZMod 7) (d0 : ZMod 7) = true)
    (x y X Y : ι → C7) (hpt : ∀ i, PtFacts a b d B C r m α β δ (x i) (y i) (X i) (Y i))
    (hinj : ∀ i j, x i = x j → y i = y j → i = j)
    (hDu : ∀ i, ‖hessDet a b d (X i) (Y i)‖ = 1)
    (hprod : ‖∏ i, X i - 1‖ < 1 ∨ ‖∏ i, X i + 1‖ < 1) : Fintype.card ι = 0 := by
  classical
  obtain ⟨h2, hroot⟩ := du_factsn hm ha hb hd hB0 hC0 ca cb cd cB cC cr hmat x y X Y hpt hinj hDu
  have h := TPoleNorm.no_unit_53 (Finset.univ : Finset ι) X (fun i _ => (hpt i).uX.le)
    (fun i _ => hroot i) (by rw [Finset.card_univ]; exact h2) hprod
  rw [Finset.card_univ] at h
  exact h

/-- **No determinant-unit place on the fibres `R̄ = 4`**, when the product of the coordinates `X`
over the places is congruent to `±1`. -/
theorem no_place_45 {ι : Type*} [Fintype ι] {m : ℕ} {α β δ : ℤ} (hm : Nat.Coprime 7 m)
    {a b d B C r : C7} (ha : a * m = α) (hb : b * m = β) (hd : d * m = δ)
    {a0 b0 d0 B0 C0 r0 : ℕ} (hB0 : B0 = 3 ∨ B0 = 4) (hC0 : C0 = 0 ∨ C0 = 1)
    (ca : ‖a - a0‖ < 1) (cb : ‖b - b0‖ < 1) (cd : ‖d - d0‖ < 1) (cB : ‖B - B0‖ < 1)
    (cC : ‖C - C0‖ < 1) (cr : ‖r - r0‖ < 1)
    (hmat : matOKn (nq 4 5) r0 (a0 : ZMod 7) (b0 : ZMod 7) (d0 : ZMod 7) = true)
    (x y X Y : ι → C7) (hpt : ∀ i, PtFacts a b d B C r m α β δ (x i) (y i) (X i) (Y i))
    (hinj : ∀ i j, x i = x j → y i = y j → i = j)
    (hDu : ∀ i, ‖hessDet a b d (X i) (Y i)‖ = 1)
    (hprod : ‖∏ i, X i - 1‖ < 1 ∨ ‖∏ i, X i + 1‖ < 1) : Fintype.card ι = 0 := by
  classical
  obtain ⟨h2, hroot⟩ := du_factsn hm ha hb hd hB0 hC0 ca cb cd cB cC cr hmat x y X Y hpt hinj hDu
  have h := TPoleNorm.no_unit_45 (Finset.univ : Finset ι) X (fun i _ => (hpt i).uX.le)
    (fun i _ => hroot i) (by rw [Finset.card_univ]; exact h2) hprod
  rw [Finset.card_univ] at h
  exact h

end NahmDR.TPoleCen
