import NahmDR.DU14Defs

/-!
# The determinant-unit census: values of the fibre polynomials (Proposition 14.13)

"A complete classification of modular Nahm sums of rank two" (arXiv:2611.12868), Proposition 14.13.
In a commutative ring `K` with `φ : 𝔽₇ → K`, at a point `(x, y)`:

* `ev2_stage`: the value of `stage2 B₀ C₀ (stage1 a₀ b₀ d₀ L)` is the value `evT` of the compact
  terms `L` at `(a₀, b₀, d₀, B₀, C₀, x, y)` (`v7`);
* `ev2_F1`, `ev2_F2`, `ev2_F3`, `ev2_Dbp`: the fibre polynomials;
* `ev2_evL`: on a leaf (`m(x) = 0`, `G(x, y) = 0`) the value of `evL` is the value `evT` at the
  values of the universal variables (`vals4`);
* `fib_sound` (in a field): if `F₁, F₂, F₃` vanish, the units do not, and (when it is used) `Ψ₄`
  vanishes, the point lies on a leaf of the list that `fibOK` checks.
-/

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 800000

namespace NahmDR.DU14

open FPoly BPoly Elim14 Kap14 NahmDR.Mod14

section Stage

variable {K : Type*} [CommRing K] (φ : ZMod 7 →+* K) (x y : K)

/-- The value of a row (a polynomial in `C`). -/
def evRow (C : K) : List BP → K
  | [] => 0
  | A :: row => ev2 φ x y A + C * evRow C row

/-- The value of a polynomial in `B, C`. -/
def evS (B C : K) : List (List BP) → K
  | [] => 0
  | row :: S => evRow φ x y C row + B * evS B C S

theorem ev1_const (c : ZMod 7) : ev1 φ x [c] = φ c := by
  rw [ev1_cons, ev1_nil, mul_zero, add_zero]

theorem ev2_monXY (c : ZMod 7) (k l : ℕ) : ev2 φ x y (monXY c k l) = φ c * x ^ k * y ^ l := by
  rw [monXY, ev2_bshift, ev2_cons, ev2_nil, ev1_fshift, ev1_const]
  ring

theorem evRow_modD (C : K) (M : BP) : ∀ (j : ℕ) (row : List BP),
    evRow φ x y C (modD (fun A => badd A M) [] j row) = evRow φ x y C row + C ^ j * ev2 φ x y M
  | 0, [] => by
    simp only [modD, evRow, badd, ev2_nil]
    ring
  | 0, A :: row => by
    simp only [modD, evRow, ev2_badd]
    ring
  | j + 1, [] => by
    simp only [modD, evRow]
    rw [evRow_modD C M j []]
    simp only [evRow, ev2_nil]
    ring
  | j + 1, A :: row => by
    simp only [modD, evRow]
    rw [evRow_modD C M j row]
    ring

theorem evS_modD (B C : K) (M : BP) (j : ℕ) : ∀ (i : ℕ) (S : List (List BP)),
    evS φ x y B C (modD (fun row => modD (fun A => badd A M) [] j row) [] i S) =
      evS φ x y B C S + B ^ i * (C ^ j * ev2 φ x y M)
  | 0, [] => by
    simp only [modD, evS, evRow_modD, evRow]
    ring
  | 0, row :: S => by
    simp only [modD, evS, evRow_modD]
    ring
  | i + 1, [] => by
    simp only [modD, evS]
    rw [evS_modD B C M j i []]
    simp only [evS, evRow]
    ring
  | i + 1, row :: S => by
    simp only [modD, evS]
    rw [evS_modD B C M j i S]
    ring

/-- The point `(a₀, b₀, d₀, B, C, x, y)`. -/
def v7 (a0 b0 d0 : ZMod 7) (B C : K) (j : ℕ) : K :=
  if j = 0 then φ a0 else if j = 1 then φ b0 else if j = 2 then φ d0 else if j = 3 then B else
    if j = 4 then C else if j = 5 then x else if j = 6 then y else 0

theorem evalMonZ_seven (a0 b0 d0 : ZMod 7) (B C : K) {e : List ℕ} (he : e.length ≤ 7) :
    evalMonZ (v7 φ x y a0 b0 d0 B C) 0 e =
      φ a0 ^ e.getD 0 0 * φ b0 ^ e.getD 1 0 * φ d0 ^ e.getD 2 0 * B ^ e.getD 3 0 *
        C ^ e.getD 4 0 * x ^ e.getD 5 0 * y ^ e.getD 6 0 := by
  rw [evalMonZ_prod _ e 0 7 he]
  simp only [Finset.prod_range_succ, Finset.prod_range_zero, one_mul, zero_add, v7]
  simp

theorem evS_stage1 (a0 b0 d0 : ZMod 7) (B C : K) (L : List (List ℕ × ℚ))
    (hL : ∀ t ∈ L, t.1.length ≤ 7) :
    evS φ x y B C (stage1 a0 b0 d0 L) =
      evT (fun q => φ (Residue7.red q)) (v7 φ x y a0 b0 d0 B C) L := by
  have key : ∀ (L : List (List ℕ × ℚ)), (∀ t ∈ L, t.1.length ≤ 7) → ∀ S : List (List BP),
      evS φ x y B C (L.foldl (fun S t => addMon (tcoef a0 b0 d0 t) (t.1.getD 3 0) (t.1.getD 4 0)
        (t.1.getD 5 0) (t.1.getD 6 0) S) S) =
        evS φ x y B C S + evT (fun q => φ (Residue7.red q)) (v7 φ x y a0 b0 d0 B C) L := by
    intro L
    induction L with
    | nil => intro _ S; simp [evT]
    | cons t L ih =>
      intro hL S
      rw [List.foldl_cons, ih (fun t' ht' => hL t' (List.mem_cons_of_mem _ ht')), addMon,
        evS_modD, ev2_monXY, evT, evalMonZ_seven φ x y a0 b0 d0 B C (hL t (List.mem_cons.mpr
          (Or.inl rfl))), tcoef, map_mul, map_mul, map_mul, map_pow, map_pow, map_pow]
      ring
  rw [stage1, key L hL []]
  simp [evS]

theorem ev2_rowAt (C0 : ZMod 7) : ∀ row : List BP, ev2 φ x y (rowAt C0 row) = evRow φ x y (φ C0) row
  | [] => rfl
  | A :: row => by
    rw [rowAt, ev2_badd, ev2_bscale, ev2_rowAt C0 row, ev1_const, evRow]

theorem ev2_stage2 (B0 C0 : ZMod 7) :
    ∀ S : List (List BP), ev2 φ x y (stage2 B0 C0 S) = evS φ x y (φ B0) (φ C0) S
  | [] => rfl
  | row :: S => by
    rw [stage2, ev2_badd, ev2_bscale, ev2_stage2 B0 C0 S, ev1_const, ev2_rowAt, evS]

/-- **The value of a specialised polynomial.** -/
theorem ev2_stage (a0 b0 d0 B0 C0 : ZMod 7) (L : List (List ℕ × ℚ))
    (hL : ∀ t ∈ L, t.1.length ≤ 7) :
    ev2 φ x y (stage2 B0 C0 (stage1 a0 b0 d0 L)) =
      evT (fun q => φ (Residue7.red q)) (v7 φ x y a0 b0 d0 (φ B0) (φ C0)) L := by
  rw [ev2_stage2, evS_stage1 φ x y a0 b0 d0 _ _ L hL]

theorem length_compact {base n : ℕ} {P : QPoly} : ∀ t ∈ compact base n P, t.1.length ≤ n := by
  intro t ht
  obtain ⟨u, -, rfl⟩ := List.mem_map.mp ht
  simp [win]

theorem ev2_Dbp (a0 b0 d0 : ZMod 7) :
    ev2 φ x y (Dbp a0 b0 d0) = (φ a0 + x) * (φ d0 + y) - φ b0 * φ b0 := by
  simp only [Dbp, ev2_bsub, ev2_bmul, ev2_cons, ev2_nil, ev1_cons, ev1_nil, map_mul, map_one]
  ring

theorem ev2_F1 (R D : BP) (r0 : ZMod 7) :
    ev2 φ x y (F1 R D r0) = ev2 φ x y R - φ r0 * ev2 φ x y D ^ 3 := by
  rw [F1, ev2_bsub, ev2_bscale, ev2_bpow, ev1_const]

theorem ev2_F2 (J2 AG D : BP) (r0 : ZMod 7) :
    ev2 φ x y (F2 J2 AG D r0) = ev2 φ x y J2 + φ r0 * (ev2 φ x y D ^ 2 * ev2 φ x y AG) +
      φ c36 * φ r0 ^ 2 * ev2 φ x y D ^ 4 := by
  rw [F2, ev2_badd, ev2_badd, ev2_bscale, ev2_bscale, ev2_bmul, ev2_bpow, ev2_bpow, ev1_const,
    ev1_const, map_mul, map_pow]
  ring

theorem ev2_F3 (J3 VG AG D : BP) (r0 : ZMod 7) :
    ev2 φ x y (F3 J3 VG AG D r0) = ev2 φ x y J3 + φ r0 * (ev2 φ x y D ^ 2 * ev2 φ x y VG) +
      φ c138 * φ r0 ^ 2 * (ev2 φ x y D ^ 4 * ev2 φ x y AG) + φ c2652 * φ r0 ^ 3 * ev2 φ x y D ^ 6 := by
  rw [F3, ev2_badd, ev2_badd, ev2_badd, ev2_bscale, ev2_bscale, ev2_bscale, ev2_bmul,
    ev2_bmul, ev2_bpow, ev2_bpow, ev2_bpow, ev1_const, ev1_const, ev1_const, map_mul,
    map_mul, map_pow, map_pow]
  ring

end Stage

/-! ## `Ψ₄` on a leaf -/

section Leaf

variable {K : Type*} [CommRing K] (φ : ZMod 7 →+* K) {x y : K} {m s : FP} {G : BP}

theorem ev2_rdL (hm : ev1 φ x m = 0) (hG : ev2 φ x y G = 0) (A : BP) :
    ev2 φ x y (rdL m s G A) = ev2 φ x y A := by
  rw [rdL, ev2_remY φ hm _ hG, ev2_bred φ x y hm]

theorem ev2_powL (hm : ev1 φ x m = 0) (hG : ev2 φ x y G = 0) (A : BP) :
    ∀ n : ℕ, ev2 φ x y (powL m s G A n) = ev2 φ x y A ^ n
  | 0 => by
    rw [powL, ev2_cons, ev2_nil, ev1_const, map_one, pow_zero]
    ring
  | n + 1 => by rw [powL, ev2_rdL φ hm hG, ev2_bmul, ev2_powL hm hG A n, pow_succ]

theorem ev2_monL (hm : ev1 φ x m = 0) (hG : ev2 φ x y G = 0) (v : ℕ → BP) :
    ∀ (e : List ℕ) (i : ℕ), ev2 φ x y (monL m s G v i e) = evalMonZ (fun j => ev2 φ x y (v j)) i e
  | [], i => by
    rw [monL, ev2_cons, ev2_nil, ev1_const, map_one]
    show 1 + y * 0 = 1
    ring
  | e :: es, i => by
    rw [monL, ev2_rdL φ hm hG, ev2_bmul, ev2_powL φ hm hG, ev2_monL hm hG v es (i + 1)]
    rfl

/-- `ev2 [[1]] = 1`. -/
theorem ev2_one : ev2 φ x y [[1]] = 1 := by
  rw [ev2_cons, ev2_nil, ev1_const, map_one]
  ring

theorem ev2_powsAux (hm : ev1 φ x m = 0) (hG : ev2 φ x y G = 0) (A : BP) :
    ∀ (n : ℕ) (P : BP) (k : ℕ) (Q : BP), (powsAux m s G A n P)[k]? = some Q →
      ev2 φ x y Q = ev2 φ x y P * ev2 φ x y A ^ k
  | 0, P, k, Q, h => by
    rw [powsAux] at h
    cases k with
    | zero =>
      rw [List.getElem?_cons_zero, Option.some.injEq] at h
      subst h
      ring
    | succ k => simp at h
  | n + 1, P, k, Q, h => by
    rw [powsAux] at h
    cases k with
    | zero =>
      rw [List.getElem?_cons_zero, Option.some.injEq] at h
      subst h
      ring
    | succ k =>
      rw [List.getElem?_cons_succ] at h
      rw [ev2_powsAux hm hG A n _ k Q h, ev2_rdL φ hm hG, ev2_bmul, pow_succ]
      ring

theorem powTab_row {v : ℕ → BP} {i : ℕ} (hi : i < 28) :
    (powTab m s G v).getD i [] = powsAux m s G (v i) 12 [[1]] := by
  simp [powTab, hi]

theorem powTab_row' {v : ℕ → BP} {i : ℕ} (hi : ¬ i < 28) : (powTab m s G v).getD i [] = [] := by
  simp [powTab, hi]

theorem ev2_tabPow (hm : ev1 φ x m = 0) (hG : ev2 φ x y G = 0) (v : ℕ → BP) (i e : ℕ) :
    ev2 φ x y (tabPow m s G (powTab m s G v) v i e) = ev2 φ x y (v i) ^ e := by
  unfold tabPow
  split
  · rename_i P hP
    by_cases hi : i < 28
    · rw [powTab_row hi] at hP
      rw [ev2_powsAux φ hm hG (v i) 12 [[1]] e P hP, ev2_one φ, one_mul]
    · rw [powTab_row' hi] at hP
      simp at hP
  · exact ev2_powL φ hm hG (v i) e

theorem ev2_monT (hm : ev1 φ x m = 0) (hG : ev2 φ x y G = 0) (v : ℕ → BP) :
    ∀ (e : List ℕ) (i : ℕ), ev2 φ x y (monT m s G (powTab m s G v) v i e) =
      evalMonZ (fun j => ev2 φ x y (v j)) i e
  | [], i => by
    rw [monT, ev2_one φ]
    rfl
  | 0 :: es, i => by
    rw [monT, ev2_monT hm hG v es (i + 1)]
    show _ = ev2 φ x y (v i) ^ 0 * evalMonZ (fun j => ev2 φ x y (v j)) (i + 1) es
    rw [pow_zero, one_mul]
  | (e + 1) :: es, i => by
    rw [monT, ev2_rdL φ hm hG, ev2_bmul, ev2_tabPow φ hm hG, ev2_monT hm hG v es (i + 1)]
    rfl

theorem ev2_evLAux (hm : ev1 φ x m = 0) (hG : ev2 φ x y G = 0) (v : ℕ → BP) :
    ∀ (L : List (List ℕ × ℚ)) (acc : BP),
      ev2 φ x y (evLAux m s G (powTab m s G v) v acc L) =
        ev2 φ x y acc + evT (fun q => φ (Residue7.red q)) (fun j => ev2 φ x y (v j)) L
  | [], acc => by
    rw [evLAux]
    show ev2 φ x y acc = ev2 φ x y acc + 0
    rw [add_zero]
  | t :: L, acc => by
    rw [evLAux, ev2_evLAux hm hG v L, ev2_badd, ev2_bscale, ev1_const, ev2_monT φ hm hG, evT]
    ring

theorem ev2_evL (hm : ev1 φ x m = 0) (hG : ev2 φ x y G = 0) (v : ℕ → BP)
    (L : List (List ℕ × ℚ)) : ev2 φ x y (evL m s G v L) =
      evT (fun q => φ (Residue7.red q)) (fun j => ev2 φ x y (v j)) L := by
  rw [evL, ev2_evLAux φ hm hG v L [], ev2_nil, zero_add]

end Leaf

/-! ## Soundness at a fibre -/

section Fib

variable {K : Type*} [Field K] (φ : ZMod 7 →+* K) {x y : K}

theorem refine4_sound {v : ℕ → BP}
    (h4 : ∀ (m s : FP) (G : BP), ev1 φ x m = 0 → ev2 φ x y G = 0 →
      ev2 φ x y (evL m s G v c4) = 0)
    {L : List (FP × BP)} (hL : ∃ p ∈ L, OnLeaf φ x y p) :
    ∃ p ∈ refine4 v L, OnLeaf φ x y p := by
  have L1 : ∃ p ∈ L.flatMap (fun p =>
      gcdY 200 p.1 p.2 (evL p.1 (finvMod ((btr (bred p.1 p.2)).getLastD []) p.1)
        (btr (bred p.1 p.2)) v c4)), OnLeaf φ x y p := by
    refine flatMap_sound φ (fun p hp => ?_) hL
    have hG' : ev2 φ x y (btr (bred p.1 p.2)) = 0 := by rw [ev2_btr, ev2_bred φ x y hp.1, hp.2]
    obtain ⟨q, hq, hq'⟩ := gcdY_sound φ 200 p.1 p.2 _ hp.1 hp.2 (h4 _ _ _ hp.1 hG')
    exact ⟨q, hq, hq'⟩
  have L2 := flatMap_sound φ (fun p hp => normY_sound φ 200 p.1 p.2 hp.1 hp.2) L1
  have L3 := flatMap_sound φ (fun p hp => radStep_sound φ 200 hp.1 hp.2) L2
  exact flatMap_sound φ (fun p hp => normY_sound φ 200 p.1 p.2 hp.1 hp.2) L3

/-- **The fibre check bounds the points.** -/
theorem fib_card {R AG J2 VG J3 D : BP} {v : ℕ → BP} {r0 : ZMod 7}
    (hchk : fibOK R AG J2 VG J3 D v r0 = true) (T : Finset (K × K))
    (hT : ∀ z ∈ T, ev2 φ z.1 z.2 (F1 R D r0) = 0 ∧ ev2 φ z.1 z.2 (F2 J2 AG D r0) = 0 ∧
      ev2 φ z.1 z.2 (F3 J3 VG AG D r0) = 0 ∧ z.1 ≠ 0 ∧ 1 + z.1 ≠ 0 ∧ z.2 ≠ 0 ∧ 1 + z.2 ≠ 0 ∧
      ev2 φ z.1 z.2 D ≠ 0 ∧
      ∀ (m s : FP) (G : BP), ev1 φ z.1 m = 0 → ev2 φ z.1 z.2 G = 0 →
        ev2 φ z.1 z.2 (evL m s G v c4) = 0) :
    T.card ≤ 4 := by
  have hsol : ∀ z ∈ T, ∃ p ∈ solve (F1 R D r0) (F2 J2 AG D r0) (F3 J3 VG AG D r0) D,
      OnLeaf φ z.1 z.2 p := by
    intro z hz
    obtain ⟨h1, h2, h3, hx, hx1, hy, hy1, hD, -⟩ := hT z hz
    exact solve_sound φ h1 h2 h3 hx hx1 hy hy1 hD
  rw [fibOK, Bool.or_eq_true] at hchk
  rcases hchk with h | h
  · exact card_le_of_boundOK φ h T hsol
  · refine card_le_of_boundOK φ h T fun z hz => ?_
    exact refine4_sound φ (hT z hz).2.2.2.2.2.2.2.2 (hsol z hz)

end Fib

end NahmDR.DU14
