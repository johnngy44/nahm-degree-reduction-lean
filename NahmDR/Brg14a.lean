import NahmDR.Cen14
import NahmDR.Div14

/-!
# The single-point census: from the computed checks to statements (Section 14)

"A complete classification of modular Nahm sums of rank two" (arXiv:2611.12868), Section 14.
`Cen14.checkEnt` computes in the jet ring `T = J5 (ZMod 343)`. This file turns its Boolean checks
into statements about series over `O7`:

* the evaluations at second digits `ψ₃ u : T → O7/343` and `ψ₂ u : T → O7/49` (`ψ3`, `ψ2`), and
  the digits of `7`-integral rationals (`dig2`, `ψ2_par`);
* `R2 ψ j c`: the jet `j` gives the value `c ∈ ℂ₇` modulo `49`; it is closed under the ring
  operations and under inverses of jets that the census inverted (`R2.inv`);
* `M7 j z`: `7ʲ ∣ z` in `ZMod 343`; the checks `dv`, `jdv` give it at every digit vector
  (`dv_M7`, `jdv_M7`), and it gives norms (`norm_ψ3`, `norm_ψ2`);
* the blocks: `blockS` is the series of `Cen14.blockL` (`Rep_blockL`), and its value at a point
  is the polynomial at the values (`ev_blockS`);
* the hats: lifts of `ψ₃`-values (`hat`), represented by the truncated lists at level `343`
  (`Rep_hat`) and congruent to the level-`49` data (`πk2_hat`);
* `checkEnt_spec`: the checks of `checkEnt` as one conjunction.
-/

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option synthInstance.maxHeartbeats 200000

open PowerSeries NahmDR.Strassmann NahmDR.Branch7 NahmDR.Gauss7 NahmDR.FlatExtra NahmDR.Mod14
  NahmDR.Img14 NahmDR.Curve14 NahmDR.Jet14 NahmDR.Cen14

namespace NahmDR.Brg14

/-! ## The base ring and the reduction to `49` -/

theorem h343 : (343 : B3) = 0 := by
  rw [show (343 : B3) = ((7 ^ 3 : ℕ) : B3) by norm_num]
  exact ZMod.natCast_self _

/-- `ZMod 343 → ZMod 49`. -/
def c49 : B3 →+* ZMod (7 ^ 2) :=
  ZMod.castHom (show (7 ^ 2 : ℕ) ∣ 7 ^ 3 from pow_dvd_pow 7 (by norm_num)) (ZMod (7 ^ 2))

/-- `ZMod 343 → ZMod 7`. -/
def c7 : B3 →+* ZMod 7 := ZMod.castHom (show (7 : ℕ) ∣ 7 ^ 3 from dvd_pow_self 7 (by norm_num)) (ZMod 7)

theorem c7_val (z : B3) : (c7 z).val = z.val % 7 := by
  have e : c7 z = ((z.val : ℕ) : ZMod 7) := by
    rw [← map_natCast c7, ZMod.natCast_zmod_val]
  rw [e, ZMod.val_natCast]

theorem c49_natCast (n : ℕ) : c49 (n : B3) = (n : ZMod (7 ^ 2)) := map_natCast c49 n

theorem c49_val (z : B3) : c49 z = ((z.val : ℕ) : ZMod (7 ^ 2)) := by
  rw [← c49_natCast, ZMod.natCast_zmod_val]

/-- `qmod` is compatible with the reduction. -/
theorem c49_qmod (q : ℚ) (hq : Nat.Coprime 7 q.den) : c49 (qmod 3 q) = qmod 2 q := by
  have h3 : ((q.den : B3) * (q.den : B3)⁻¹) = 1 :=
    ZMod.coe_mul_inv_eq_one q.den (Nat.Coprime.pow_right 3 hq.symm)
  have h2 : ((q.den : ZMod (7 ^ 2)) * (q.den : ZMod (7 ^ 2))⁻¹) = 1 :=
    ZMod.coe_mul_inv_eq_one q.den (Nat.Coprime.pow_right 2 hq.symm)
  have hi : c49 ((q.den : B3)⁻¹) = (q.den : ZMod (7 ^ 2))⁻¹ := by
    have e : (q.den : ZMod (7 ^ 2)) * c49 ((q.den : B3)⁻¹) = 1 := by
      rw [← c49_natCast, ← map_mul, h3, map_one]
    calc c49 ((q.den : B3)⁻¹)
        = ((q.den : ZMod (7 ^ 2))⁻¹ * (q.den : ZMod (7 ^ 2))) * c49 ((q.den : B3)⁻¹) := by
          rw [mul_comm ((q.den : ZMod (7 ^ 2))⁻¹), h2, one_mul]
      _ = (q.den : ZMod (7 ^ 2))⁻¹ := by rw [mul_assoc, e, mul_one]
  unfold qmod
  rw [map_mul, map_intCast, hi]

/-- `ιₖ x` is the residue of the lift `x.val`. -/
theorem ιk_val (k : ℕ) (x : ZMod (7 ^ k)) : ιk k x = πk k ((x.val : ℕ) : O7) := by
  rw [← ιk_natCast, ZMod.natCast_zmod_val]

/-! ## Digits and the evaluations -/

/-- A vector of second digits. -/
structure U5 where
  u0 : B3
  u1 : B3
  u2 : B3
  u3 : B3
  u4 : B3

/-- Evaluation of a jet at a digit vector. -/
def U5.ev (u : U5) (x : T) : B3 := J5.evF u.u0 u.u1 u.u2 u.u3 u.u4 x

/-- Evaluation modulo `343`. -/
def ψ3 (u : U5) : T →+* Rk 3 := (ιk 3).comp (J5.ev u.u0 u.u1 u.u2 u.u3 u.u4 h343)

/-- Evaluation modulo `49`. -/
def ψ2 (u : U5) : T →+* Rk 2 := (ιk 2).comp (c49.comp (J5.ev u.u0 u.u1 u.u2 u.u3 u.u4 h343))

theorem ψ3_apply (u : U5) (x : T) : ψ3 u x = ιk 3 (u.ev x) := rfl

theorem ψ2_apply (u : U5) (x : T) : ψ2 u x = ιk 2 (c49 (u.ev x)) := rfl

theorem ev_add (u : U5) (x y : T) : u.ev (x + y) = u.ev x + u.ev y :=
  map_add (J5.ev u.u0 u.u1 u.u2 u.u3 u.u4 h343) x y

theorem ev_mul (u : U5) (x y : T) : u.ev (x * y) = u.ev x * u.ev y :=
  map_mul (J5.ev u.u0 u.u1 u.u2 u.u3 u.u4 h343) x y

theorem ev_const (u : U5) (b : B3) : u.ev (J5.const b) = b := by
  simp [U5.ev, J5.evF, J5.const]

theorem ev_eps0 (u : U5) : u.ev (J5.eps 0) = 7 * u.u0 := by simp [U5.ev, J5.evF, J5.eps]
theorem ev_eps1 (u : U5) : u.ev (J5.eps 1) = 7 * u.u1 := by simp [U5.ev, J5.evF, J5.eps]
theorem ev_eps2 (u : U5) : u.ev (J5.eps 2) = 7 * u.u2 := by simp [U5.ev, J5.evF, J5.eps]
theorem ev_eps3 (u : U5) : u.ev (J5.eps 3) = 7 * u.u3 := by simp [U5.ev, J5.evF, J5.eps]
theorem ev_eps4 (u : U5) : u.ev (J5.eps 4) = 7 * u.u4 := by simp [U5.ev, J5.evF, J5.eps]

theorem ψ3_const (u : U5) (b : B3) : ψ3 u (J5.const b) = ιk 3 b := by
  rw [ψ3_apply, ev_const]

theorem ψ2_const (u : U5) (b : B3) : ψ2 u (J5.const b) = ιk 2 (c49 b) := by
  rw [ψ2_apply, ev_const]

/-- The second digit of a `7`-integral rational. -/
def dig2 (q : ℚ) : ℕ := (qmod 2 q).val / 7

theorem dig2_lt (q : ℚ) : dig2 q < 7 := by
  have h : (qmod 2 q).val < 49 := by simpa using ZMod.val_lt (qmod 2 q)
  unfold dig2
  omega

theorem c49_par {q : ℚ} {a : ℕ} (hd : (qmod 2 q).val % 7 = a) :
    c49 ((a : B3) + 7 * ((dig2 q : ℕ) : B3)) = qmod 2 q := by
  have e : a + 7 * dig2 q = (qmod 2 q).val := by
    unfold dig2
    rw [← hd]
    exact Nat.mod_add_div _ _
  have e2 : ((a : B3) + 7 * ((dig2 q : ℕ) : B3)) = ((a + 7 * dig2 q : ℕ) : B3) := by
    rw [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
  rw [e2, e, c49_natCast, ZMod.natCast_zmod_val]

/-- The digit vector of five `7`-integral rationals. -/
def digs (a b d B C : ℚ) : U5 :=
  ⟨(dig2 a : B3), (dig2 b : B3), (dig2 d : B3), (dig2 B : B3), (dig2 C : B3)⟩

/-- **A parameter modulo `49`.** -/
theorem ψ2_parj {q : ℚ} (hq : Nat.Coprime 7 q.den) {a : ℕ} (hd : (qmod 2 q).val % 7 = a)
    (u : U5) {j : T} (hj : u.ev j = (a : B3) + 7 * ((dig2 q : ℕ) : B3)) :
    πk 2 (qO q hq) = ψ2 u j := by
  rw [ψ2_apply, hj, c49_par hd, πk_qO]

theorem ev_pa (E : Ent) (u : U5) : u.ev (pa E) = (E.a : B3) + 7 * u.u0 := by
  rw [pa, ev_add, ev_const, ev_eps0]

theorem ev_pb (E : Ent) (u : U5) : u.ev (pb E) = (E.b : B3) + 7 * u.u1 := by
  rw [pb, ev_add, ev_const, ev_eps1]

theorem ev_pd (E : Ent) (u : U5) : u.ev (pd E) = (E.d : B3) + 7 * u.u2 := by
  rw [pd, ev_add, ev_const, ev_eps2]

theorem ev_pB (E : Ent) (u : U5) : u.ev (pB E) = (E.B : B3) + 7 * u.u3 := by
  rw [pB, ev_add, ev_const, ev_eps3]

theorem ev_pC (E : Ent) (u : U5) : u.ev (pC E) = (E.C : B3) + 7 * u.u4 := by
  rw [pC, ev_add, ev_const, ev_eps4]

/-- The coefficients of the polynomials modulo `49`. -/
theorem ψ2_qmod (u : U5) (c : ℚ) (h : Nat.Coprime 7 c.den) :
    πk 2 (qO c h) = ψ2 u (J5.const (qmod 3 c)) := by
  rw [ψ2_const, c49_qmod c h, πk_qO]

/-- The coefficients modulo `343`. -/
theorem ψ3_qmod (u : U5) (c : ℚ) (h : Nat.Coprime 7 c.den) :
    πk 3 (qO c h) = ψ3 u (J5.const (qmod 3 c)) := by
  rw [ψ3_const, πk_qO]

/-! ## Values modulo `49` -/

/-- `j` gives the value `c` modulo `49` under `ψ`. -/
def R2 (ψ : T →+* Rk 2) (j : T) (c : C7) : Prop := ∃ z : O7, (z : C7) = c ∧ πk 2 z = ψ j

namespace R2

variable {ψ : T →+* Rk 2}

theorem add {j j' : T} {c c' : C7} (h : R2 ψ j c) (h' : R2 ψ j' c') : R2 ψ (j + j') (c + c') := by
  obtain ⟨z, hz, hπ⟩ := h
  obtain ⟨z', hz', hπ'⟩ := h'
  exact ⟨z + z', by rw [AddMemClass.coe_add, hz, hz'], by rw [map_add, map_add, hπ, hπ']⟩

theorem sub {j j' : T} {c c' : C7} (h : R2 ψ j c) (h' : R2 ψ j' c') : R2 ψ (j - j') (c - c') := by
  obtain ⟨z, hz, hπ⟩ := h
  obtain ⟨z', hz', hπ'⟩ := h'
  exact ⟨z - z', by rw [AddSubgroupClass.coe_sub, hz, hz'], by rw [map_sub, map_sub, hπ, hπ']⟩

theorem mul {j j' : T} {c c' : C7} (h : R2 ψ j c) (h' : R2 ψ j' c') : R2 ψ (j * j') (c * c') := by
  obtain ⟨z, hz, hπ⟩ := h
  obtain ⟨z', hz', hπ'⟩ := h'
  exact ⟨z * z', by rw [MulMemClass.coe_mul, hz, hz'], by rw [map_mul, map_mul, hπ, hπ']⟩

theorem neg {j : T} {c : C7} (h : R2 ψ j c) : R2 ψ (-j) (-c) := by
  obtain ⟨z, hz, hπ⟩ := h
  exact ⟨-z, by rw [NegMemClass.coe_neg, hz], by rw [map_neg, map_neg, hπ]⟩

theorem pow {j : T} {c : C7} (h : R2 ψ j c) (n : ℕ) : R2 ψ (j ^ n) (c ^ n) := by
  obtain ⟨z, hz, hπ⟩ := h
  exact ⟨z ^ n, by rw [SubmonoidClass.coe_pow, hz], by rw [map_pow, map_pow, hπ]⟩

theorem one : R2 ψ 1 1 := ⟨1, OneMemClass.coe_one _, by rw [map_one, map_one]⟩

theorem natCast (n : ℕ) : R2 ψ (n : T) (n : C7) := ⟨(n : O7), by simp, by rw [map_natCast, map_natCast]⟩

theorem congr_jet {j j' : T} {c : C7} (h : R2 ψ j c) (e : j = j') : R2 ψ j' c := e ▸ h

theorem congr_val {j : T} {c c' : C7} (h : R2 ψ j c) (e : c = c') : R2 ψ j c' := e ▸ h

/-- A residue that is invertible modulo `49` belongs to a value of norm one. -/
theorem norm_eq_one {j ji : T} {c : C7} (h : R2 ψ j c) (hji : j * ji = 1) : ‖c‖ = 1 := by
  obtain ⟨z, hz, hπ⟩ := h
  obtain ⟨w, hw⟩ := Ideal.Quotient.mk_surjective (ψ ji)
  have hw' : πk 2 w = ψ ji := hw
  have h1 : πk 2 (z * w) = πk 2 1 := by
    rw [map_mul, hπ, hw', ← map_mul, hji, map_one, map_one]
  rw [πk_eq, MulMemClass.coe_mul, OneMemClass.coe_one] at h1
  have hlt : ‖(z : C7) * (w : C7) - 1‖ < ‖(1 : C7)‖ := by
    rw [norm_one]
    exact lt_of_le_of_lt h1 (by norm_num)
  have hzw : ‖(z : C7) * (w : C7)‖ = 1 := by
    have e := nadd_of_lt hlt
    have e2 : (1 : C7) + ((z : C7) * (w : C7) - 1) = (z : C7) * (w : C7) := by ring
    rw [e2, norm_one] at e
    exact e
  have nz : ‖(z : C7)‖ ≤ 1 := mem_O7.mp z.2
  have nw : ‖(w : C7)‖ ≤ 1 := mem_O7.mp w.2
  rw [norm_mul] at hzw
  have hle : ‖(z : C7)‖ * ‖(w : C7)‖ ≤ ‖(z : C7)‖ := mul_le_of_le_one_right (norm_nonneg _) nw
  rw [← hz]
  exact le_antisymm nz (by linarith)

/-- **Inverses.** -/
theorem inv {j ji : T} {c : C7} (h : R2 ψ j c) (hji : j * ji = 1) : R2 ψ ji c⁻¹ := by
  have hc1 : ‖c‖ = 1 := h.norm_eq_one hji
  obtain ⟨z, hz, hπ⟩ := h
  have hc0 : c ≠ 0 := by
    intro h0
    rw [h0, norm_zero] at hc1
    exact zero_ne_one hc1
  obtain ⟨zi, hzi⟩ : ∃ zi : O7, (zi : C7) = c⁻¹ :=
    ⟨⟨c⁻¹, mem_O7.mpr (by rw [norm_inv, hc1, inv_one])⟩, rfl⟩
  have e1 : zi * z = 1 := by
    apply Subtype.ext
    rw [MulMemClass.coe_mul, hzi, hz, OneMemClass.coe_one]
    exact inv_mul_cancel₀ hc0
  refine ⟨zi, hzi, ?_⟩
  have h2 : πk 2 zi * ψ j = 1 := by rw [← hπ, ← map_mul, e1, map_one]
  have h3 : ψ j * ψ ji = 1 := by rw [← map_mul, hji, map_one]
  calc πk 2 zi = πk 2 zi * (ψ j * ψ ji) := by rw [h3, mul_one]
    _ = (πk 2 zi * ψ j) * ψ ji := by ring
    _ = ψ ji := by rw [h2, one_mul]

/-- The witness is any element with the value. -/
theorem πk_of {j : T} {c : C7} (h : R2 ψ j c) {z : O7} (hz : (z : C7) = c) : πk 2 z = ψ j := by
  obtain ⟨z', hz', hπ⟩ := h
  have e : z = z' := Subtype.ext (hz.trans hz'.symm)
  rw [e, hπ]

/-- The value lies in the closed unit disc. -/
theorem norm_le {j : T} {c : C7} (h : R2 ψ j c) : ‖c‖ ≤ 1 := by
  obtain ⟨z, hz, -⟩ := h
  rw [← hz]
  exact mem_O7.mp z.2

/-- An exponent in `ℤ₇` with the value. -/
theorem ιZ_of {j : T} {e : ℤ_[7]} (h : R2 ψ j (ιC e)) : πk 2 (ιZ e) = ψ j := h.πk_of rfl

end R2

/-- Constants are multiplicative. -/
theorem const_mul (a b : B3) : J5.const a * J5.const b = J5.const (a * b) := by
  ext <;> simp [J5.const]

theorem const_one : J5.const (1 : B3) = 1 := by
  ext <;> simp [J5.const]

theorem const_natCast (n : ℕ) : J5.const (n : B3) = (n : T) := by
  induction n with
  | zero => ext <;> simp [J5.const]
  | succ n ih =>
    rw [Nat.cast_succ, Nat.cast_succ, ← ih, ← const_one]
    ext <;> simp [J5.const]

/-- A natural-number constant modulo `49`. -/
theorem R2_constNat (u : U5) (n : ℕ) : R2 (ψ2 u) (J5.const (n : B3)) (n : C7) := by
  rw [const_natCast]
  exact R2.natCast n

/-- A `7`-integral parameter modulo `49`. -/
theorem R2_par {q : ℚ} (hq : Nat.Coprime 7 q.den) {a : ℕ} (hd : (qmod 2 q).val % 7 = a)
    (u : U5) {j : T} (hj : u.ev j = (a : B3) + 7 * ((dig2 q : ℕ) : B3)) :
    R2 (ψ2 u) j (q : C7) :=
  ⟨qO q hq, coe_qO q hq, ψ2_parj hq hd u hj⟩

/-! ## Divisibility in `ZMod 343` -/

/-- `7ʲ ∣ z`. -/
def M7 (j : ℕ) (z : B3) : Prop := ∃ w : B3, z = 7 ^ j * w

theorem M7.add {j : ℕ} {a b : B3} (ha : M7 j a) (hb : M7 j b) : M7 j (a + b) := by
  obtain ⟨x, rfl⟩ := ha
  obtain ⟨y, rfl⟩ := hb
  exact ⟨x + y, by ring⟩

theorem M7.mul_right {j : ℕ} {a : B3} (ha : M7 j a) (b : B3) : M7 j (a * b) := by
  obtain ⟨x, rfl⟩ := ha
  exact ⟨x * b, by ring⟩

theorem M7.mono {i j : ℕ} (hij : i ≤ j) {a : B3} (ha : M7 j a) : M7 i a := by
  obtain ⟨x, rfl⟩ := ha
  refine ⟨7 ^ (j - i) * x, ?_⟩
  rw [← mul_assoc, ← pow_add, Nat.add_sub_of_le hij]

theorem M7.seven {j : ℕ} {a : B3} (ha : M7 j a) : M7 (j + 1) (7 * a) := by
  obtain ⟨x, rfl⟩ := ha
  exact ⟨x, by ring⟩

theorem dv_M7 {j : ℕ} {z : B3} (h : dv j z = true) : M7 j z := by
  unfold dv at h
  have h0 : z.val % 7 ^ j = 0 := beq_iff_eq.mp h
  obtain ⟨q, hq⟩ := Nat.dvd_of_mod_eq_zero h0
  refine ⟨(q : B3), ?_⟩
  rw [← ZMod.natCast_zmod_val z, hq, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]

/-- **`jdv` at every digit vector.** -/
theorem jdv_M7 {k : ℕ} {x : T} (h : jdv k x = true) (u : U5) : M7 k (u.ev x) := by
  unfold jdv at h
  simp only [Bool.and_eq_true, List.all_cons, List.all_nil, Bool.and_true] at h
  obtain ⟨⟨hc, h0, h1, h2, h3, h4⟩, g00, g01, g02, g03, g04, g11, g12, g13, g14, g22, g23, g24,
    g33, g34, g44⟩ := h
  have hA : M7 (k - 1) (x.l0 * u.u0 + x.l1 * u.u1 + x.l2 * u.u2 + x.l3 * u.u3 + x.l4 * u.u4) :=
    (((((dv_M7 h0).mul_right _).add ((dv_M7 h1).mul_right _)).add ((dv_M7 h2).mul_right _)).add
      ((dv_M7 h3).mul_right _)).add ((dv_M7 h4).mul_right _)
  have t : ∀ {z : B3} (hz : dv (k - 2) z = true) (a b : B3), M7 (k - 2) (z * a * b) :=
    fun hz a b => ((dv_M7 hz).mul_right a).mul_right b
  have hB : M7 (k - 2) (x.q00 * u.u0 * u.u0 + x.q01 * u.u0 * u.u1 + x.q02 * u.u0 * u.u2 +
      x.q03 * u.u0 * u.u3 + x.q04 * u.u0 * u.u4 + x.q11 * u.u1 * u.u1 + x.q12 * u.u1 * u.u2 +
      x.q13 * u.u1 * u.u3 + x.q14 * u.u1 * u.u4 + x.q22 * u.u2 * u.u2 + x.q23 * u.u2 * u.u3 +
      x.q24 * u.u2 * u.u4 + x.q33 * u.u3 * u.u3 + x.q34 * u.u3 * u.u4 + x.q44 * u.u4 * u.u4) :=
    ((((((((((((((t g00 _ _).add (t g01 _ _)).add (t g02 _ _)).add (t g03 _ _)).add
      (t g04 _ _)).add (t g11 _ _)).add (t g12 _ _)).add (t g13 _ _)).add (t g14 _ _)).add
      (t g22 _ _)).add (t g23 _ _)).add (t g24 _ _)).add (t g33 _ _)).add (t g34 _ _)).add
      (t g44 _ _)
  have hA' := (hA.seven).mono (by omega : k ≤ k - 1 + 1)
  have hB' : M7 k (49 * (x.q00 * u.u0 * u.u0 + x.q01 * u.u0 * u.u1 + x.q02 * u.u0 * u.u2 +
      x.q03 * u.u0 * u.u3 + x.q04 * u.u0 * u.u4 + x.q11 * u.u1 * u.u1 + x.q12 * u.u1 * u.u2 +
      x.q13 * u.u1 * u.u3 + x.q14 * u.u1 * u.u4 + x.q22 * u.u2 * u.u2 + x.q23 * u.u2 * u.u3 +
      x.q24 * u.u2 * u.u4 + x.q33 * u.u3 * u.u3 + x.q34 * u.u3 * u.u4 + x.q44 * u.u4 * u.u4)) := by
    have e := (hB.seven.seven).mono (by omega : k ≤ k - 2 + 1 + 1)
    obtain ⟨w, hw⟩ := e
    exact ⟨w, by rw [← hw]; ring⟩
  exact ((dv_M7 hc).add hA').add hB'

/-! ## Norms from residues -/

/-- If `πₖ x = πₖ (7ʲ y)` with `j ≤ k`, then `‖x‖ ≤ 7⁻ʲ`. -/
theorem norm_le_of_πk {j k : ℕ} (hjk : j ≤ k) {x y : O7}
    (h : πk k x = πk k (((7 ^ j : ℕ) : O7) * y)) : ‖(x : C7)‖ ≤ 7⁻¹ ^ j := by
  rw [πk_eq] at h
  have e1 : ((((7 ^ j : ℕ) : O7) * y : O7) : C7) = (7 : C7) ^ j * (y : C7) := by
    rw [MulMemClass.coe_mul, Subring.coe_natCast, Nat.cast_pow, Nat.cast_ofNat]
  have e : (x : C7) = (7 : C7) ^ j * (y : C7) +
      ((x : C7) - ((((7 ^ j : ℕ) : O7) * y : O7) : C7)) := by
    rw [e1]
    ring
  rw [e]
  refine nle_add ?_ (h.trans (pow_le_pow_of_le_one (by norm_num) (by norm_num) hjk))
  rw [norm_mul, norm_pow, C7.norm_seven]
  exact mul_le_of_le_one_right (pow_nonneg (by norm_num) _) (mem_O7.mp y.2)

theorem ιk_M7 {k i : ℕ} (w : ZMod (7 ^ k)) :
    ιk k (7 ^ i * w) = πk k (((7 ^ i : ℕ) : O7) * ((w.val : ℕ) : O7)) := by
  rw [map_mul, map_mul, ← ιk_natCast, ← ιk_natCast, ZMod.natCast_zmod_val, Nat.cast_pow,
    Nat.cast_ofNat]

/-- **A census divisibility gives a norm** (level `343`). -/
theorem norm_ψ3 {u : U5} {x : O7} {j : T} {i : ℕ} (hi : i ≤ 3) (hx : πk 3 x = ψ3 u j)
    (hM : M7 i (u.ev j)) : ‖(x : C7)‖ ≤ 7⁻¹ ^ i := by
  obtain ⟨w, hw⟩ := hM
  rw [ψ3_apply, hw, ιk_M7] at hx
  exact norm_le_of_πk hi hx

/-- **A census divisibility gives a norm** (level `49`). -/
theorem norm_ψ2 {u : U5} {x : O7} {j : T} {i : ℕ} (hi : i ≤ 2) (hx : πk 2 x = ψ2 u j)
    (hM : M7 i (u.ev j)) : ‖(x : C7)‖ ≤ 7⁻¹ ^ i := by
  obtain ⟨w, hw⟩ := hM
  rw [ψ2_apply, hw, map_mul, map_pow, map_ofNat, ιk_M7] at hx
  exact norm_le_of_πk hi hx

/-- **A unit at every digit vector.** -/
theorem unit7_spec {x : T} (h : unit7 x = true) (u : U5) : (u.ev x).val % 7 ≠ 0 := by
  unfold unit7 at h
  have hc : x.c.val % 7 ≠ 0 := bne_iff_ne.mp h
  obtain ⟨y, hy⟩ : ∃ y : B3, u.ev x = x.c + 7 * y :=
    ⟨x.l0 * u.u0 + x.l1 * u.u1 + x.l2 * u.u2 + x.l3 * u.u3 + x.l4 * u.u4 +
      7 * (x.q00 * u.u0 * u.u0 + x.q01 * u.u0 * u.u1 + x.q02 * u.u0 * u.u2 +
      x.q03 * u.u0 * u.u3 + x.q04 * u.u0 * u.u4 + x.q11 * u.u1 * u.u1 + x.q12 * u.u1 * u.u2 +
      x.q13 * u.u1 * u.u3 + x.q14 * u.u1 * u.u4 + x.q22 * u.u2 * u.u2 + x.q23 * u.u2 * u.u3 +
      x.q24 * u.u2 * u.u4 + x.q33 * u.u3 * u.u3 + x.q34 * u.u3 * u.u4 + x.q44 * u.u4 * u.u4),
      by unfold U5.ev J5.evF; ring⟩
  have h70 : (7 : ZMod 7) = 0 := by
    rw [show (7 : ZMod 7) = ((7 : ℕ) : ZMod 7) by norm_num]
    exact ZMod.natCast_self 7
  rw [← c7_val, hy, map_add, map_mul, map_ofNat, h70, zero_mul, add_zero, c7_val]
  exact hc

/-- The lift of a unit residue has norm one. -/
theorem norm_val_unit {z : B3} (h : z.val % 7 ≠ 0) : ‖((z.val : ℕ) : C7)‖ = 1 := by
  refine C7.norm_natCast_eq_one ?_
  refine (Nat.Prime.coprime_iff_not_dvd (by norm_num)).mpr ?_
  omega

/-- The lift of a residue divisible by `49`: zero or of norm `7⁻²`. -/
theorem norm_val_M7two {z : B3} (h : M7 2 z) :
    ((z.val : ℕ) : C7) = 0 ∨ ‖((z.val : ℕ) : C7)‖ = 7⁻¹ ^ 2 := by
  obtain ⟨w, rfl⟩ := h
  have h49 : (7 ^ 2 : B3).val = 49 := by
    rw [show (7 ^ 2 : B3) = ((49 : ℕ) : B3) by norm_num, ZMod.val_natCast] <;>
      exact Nat.mod_eq_of_lt (by norm_num)
  have e : (7 ^ 2 * w : B3).val = 49 * (w.val % 7) := by
    rw [ZMod.val_mul, h49]
    generalize w.val = v
    rw [show (7 : ℕ) ^ 3 = 49 * 7 by norm_num, Nat.mul_mod_mul_left]
  rw [e]
  by_cases hr : w.val % 7 = 0
  · left
    rw [hr, mul_zero, Nat.cast_zero]
  · right
    have hr7 : ‖((w.val % 7 : ℕ) : C7)‖ = 1 := by
      refine C7.norm_natCast_eq_one ((Nat.Prime.coprime_iff_not_dvd (by norm_num)).mpr ?_)
      omega
    have h49' : ‖((49 : ℕ) : C7)‖ = 7⁻¹ ^ 2 := by
      rw [show ((49 : ℕ) : C7) = (7 : C7) ^ 2 by norm_num, norm_pow, C7.norm_seven]
    rw [Nat.cast_mul, norm_mul, h49', hr7, mul_one]

/-! ## Lists of lists and folds -/

theorem getD_map_range {β : Type*} (f : ℕ → β) (d : β) {n i : ℕ} (hi : i < n) :
    ((List.range n).map f).getD i d = f i := by
  simp [List.getD_eq_getElem?_getD, hi]

section Fold

variable {R : Type*} [CommRing R] {k N : ℕ} {ψ : R →+* Rk k}

theorem Rep_foldl {α : Type*} (fL : List R → α → List R) (fS : PowerSeries O7 → α → PowerSeries O7) :
    ∀ l : List α, (∀ aL aS x, x ∈ l → Rep k N ψ aL aS → Rep k N ψ (fL aL x) (fS aS x)) →
      ∀ aL aS, Rep k N ψ aL aS → Rep k N ψ (l.foldl fL aL) (l.foldl fS aS) := by
  intro l
  induction l with
  | nil => intro _ aL aS h0; exact h0
  | cons x l ih =>
    intro h aL aS h0
    exact ih (fun aL aS y hy hr => h aL aS y (List.mem_cons.mpr (Or.inr hy)) hr) _ _
      (h aL aS x (List.mem_cons.mpr (Or.inl rfl)) h0)

end Fold

/-! ## Polynomials at jets -/

theorem πk_evalMonR {ψ : T →+* Rk 2} (v : ℕ → T) (w : ℕ → O7) (hvw : ∀ i, πk 2 (w i) = ψ (v i)) :
    ∀ (m : Mon) (i : ℕ), πk 2 (evalMonZ w i m) = ψ (evalMonR v i m) := by
  intro m
  induction m with
  | nil => intro i; simp [evalMonZ, evalMonR]
  | cons e es ih =>
    intro i
    by_cases he : e = 0
    · have h1 : evalMonZ w i (e :: es) = evalMonZ w (i + 1) es := by
        show w i ^ e * evalMonZ w (i + 1) es = evalMonZ w (i + 1) es
        rw [he, pow_zero, one_mul]
      have h2 : evalMonR v i (e :: es) = evalMonR v (i + 1) es := by
        rw [evalMonR, if_pos he]
      rw [h1, h2]
      exact ih (i + 1)
    · have h1 : evalMonZ w i (e :: es) = w i ^ e * evalMonZ w (i + 1) es := rfl
      have h2 : evalMonR v i (e :: es) = v i ^ e * evalMonR v (i + 1) es := by
        rw [evalMonR, if_neg he]
      rw [h1, h2, map_mul, map_mul, map_pow, map_pow, hvw, ih]

/-- **A polynomial at jets** represents the polynomial at the parameters. -/
theorem πk_evalR {ψ : T →+* Rk 2} (v : ℕ → T) (w : ℕ → O7) (hvw : ∀ i, πk 2 (w i) = ψ (v i))
    (hq : ∀ (c : ℚ) (h : Nat.Coprime 7 c.den), πk 2 (qO c h) = ψ (J5.const (qmod 3 c))) :
    ∀ P : QPoly, Integral P → πk 2 (evalO w P) = ψ (evalR v P) := by
  intro P
  induction P with
  | nil => intro _; simp [evalO, evalR]
  | cons t p ih =>
    obtain ⟨m, c⟩ := t
    intro hP
    have hc : Nat.Coprime 7 c.den := hP (m, c) (List.mem_cons.mpr (Or.inl rfl))
    have hp : Integral p := fun t ht => hP t (List.mem_cons.mpr (Or.inr ht))
    show πk 2 ((if h : Nat.Coprime 7 c.den then qO c h else 0) * evalMonZ w 0 m + evalO w p) =
      ψ (J5.const (qmod 3 c) * evalMonR v 0 m + evalR v p)
    rw [dif_pos hc, map_add, map_mul, map_add, map_mul, hq c hc, πk_evalMonR v w hvw, ih hp]

/-! ## The blocks as series -/

/-- The series of a block `Σ_{i,j<5} Pᵢⱼ(params) Fⁱ Gʲ` (the shape of `Cen14.blockL`). -/
def blockS (pc : List (List QPoly)) (w : ℕ → O7) (F G : PowerSeries O7) : PowerSeries O7 :=
  (List.range 5).foldl (fun acc i => (List.range 5).foldl (fun acc j =>
    acc + C (evalO w ((pc.getD i []).getD j [])) * (F ^ i * G ^ j)) acc) 0

theorem mkTab_get (XsL YsL : List T) {i j : ℕ} (hi : i < 5) (hj : j < 5) :
    ((mkTab XsL YsL).getD i []).getD j [] = lmul 6 (lpow 6 XsL i) (lpow 6 YsL j) := by
  simp only [mkTab, getD_map_range _ _ hi, getD_map_range _ _ hj]

/-- **A block modulo `49`.** -/
theorem Rep_blockL {ψ : T →+* Rk 2} (pc : List (List QPoly))
    (hpc : ∀ i j, i < 5 → j < 5 → Integral ((pc.getD i []).getD j []))
    (v : ℕ → T) (w : ℕ → O7) (hvw : ∀ i, πk 2 (w i) = ψ (v i))
    (hq : ∀ (c : ℚ) (h : Nat.Coprime 7 c.den), πk 2 (qO c h) = ψ (J5.const (qmod 3 c)))
    {XsL YsL : List T} {F G : PowerSeries O7} (hX : Rep 2 6 ψ XsL F) (hY : Rep 2 6 ψ YsL G) :
    Rep 2 6 ψ (blockL pc v (mkTab XsL YsL)) (blockS pc w F G) := by
  unfold blockL blockS
  refine Rep_foldl _ _ (List.range 5) (fun aL aS i hi hA => ?_) _ _ ?_
  · have hi5 : i < 5 := List.mem_range.mp hi
    refine Rep_foldl _ _ (List.range 5) (fun aL' aS' j hj hA' => ?_) _ _ hA
    have hj5 : j < 5 := List.mem_range.mp hj
    have hT : Rep 2 6 ψ (((mkTab XsL YsL).getD i []).getD j []) (F ^ i * G ^ j) := by
      rw [mkTab_get XsL YsL hi5 hj5]
      exact Rep_mul (Rep_pow hX i) (Rep_pow hY j)
    exact Rep_add hA' (Rep_scale _ (πk_evalR v w hvw hq _ (hpc i j hi5 hj5)) hT)
  · have h := Rep_C (k := 2) (N := 6) (ψ := ψ) (0 : O7) (0 : T) (by rw [map_zero, map_zero])
    simpa only [map_zero] using h

theorem foldl_add_range {M : Type*} [AddCommMonoid M] (f : ℕ → M) :
    ∀ (n : ℕ) (a : M), (List.range n).foldl (fun acc i => acc + f i) a =
      a + ∑ i ∈ Finset.range n, f i := by
  intro n
  induction n with
  | zero => intro a; simp
  | succ n ih =>
    intro a
    rw [List.range_succ, List.foldl_append, ih, Finset.sum_range_succ]
    simp only [List.foldl_cons, List.foldl_nil]
    rw [add_assoc]

/-- The block series as a double sum. -/
theorem blockS_eq (pc : List (List QPoly)) (w : ℕ → O7) (F G : PowerSeries O7) :
    blockS pc w F G = ∑ i ∈ Finset.range 5, ∑ j ∈ Finset.range 5,
      C (evalO w ((pc.getD i []).getD j [])) * (F ^ i * G ^ j) := by
  unfold blockS
  have inner : ∀ (i : ℕ) (acc : PowerSeries O7), (List.range 5).foldl (fun acc j =>
      acc + C (evalO w ((pc.getD i []).getD j [])) * (F ^ i * G ^ j)) acc =
      acc + ∑ j ∈ Finset.range 5, C (evalO w ((pc.getD i []).getD j [])) * (F ^ i * G ^ j) :=
    fun i acc =>
      foldl_add_range (fun j => C (evalO w ((pc.getD i []).getD j [])) * (F ^ i * G ^ j)) 5 acc
  simp only [inner]
  rw [foldl_add_range (fun i => ∑ j ∈ Finset.range 5,
    C (evalO w ((pc.getD i []).getD j [])) * (F ^ i * G ^ j)) 5 0, zero_add]

/-- **The value of a block** at a point of the disc. -/
theorem coe_ev_blockS (pc : List (List QPoly)) (w : ℕ → O7) (F G : PowerSeries O7) {t : O7}
    (ht : ‖(t : C7)‖ < 1) :
    ((evO t ht (blockS pc w F G) : O7) : C7) = ∑ i ∈ Finset.range 5, ∑ j ∈ Finset.range 5,
      ((evalO w ((pc.getD i []).getD j []) : O7) : C7) *
        (((evO t ht F : O7) : C7) ^ i * ((evO t ht G : O7) : C7) ^ j) := by
  rw [blockS_eq]
  simp only [map_sum, map_mul, map_pow, NahmDR.TCount.evO_C, AddSubmonoidClass.coe_finset_sum,
    MulMemClass.coe_mul, SubmonoidClass.coe_pow]

/-! ## Splitting a polynomial by the powers of `X` and `Y` -/

theorem getD_set_self (l : List ℕ) (k : ℕ) : (l.set k 0).getD k 0 = 0 := by
  induction l generalizing k with
  | nil => simp
  | cons x xs ih =>
    cases k with
    | zero => simp
    | succ k => simpa using ih k

theorem getD_set_ne (l : List ℕ) {k j : ℕ} (h : k ≠ j) : (l.set k 0).getD j 0 = l.getD j 0 := by
  induction l generalizing k j with
  | nil => simp
  | cons x xs ih =>
    cases k with
    | zero =>
      cases j with
      | zero => exact absurd rfl h
      | succ j => simp
    | succ k =>
      cases j with
      | zero => simp
      | succ j => simpa using ih (show k ≠ j by omega)

theorem evalMonAux_set (w : ℕ → C7) : ∀ (m : Mon) (i k : ℕ),
    QPoly.evalMonAux w i m = QPoly.evalMonAux w i (m.set k 0) * w (i + k) ^ (m.getD k 0) := by
  intro m
  induction m with
  | nil => intro i k; simp [QPoly.evalMonAux]
  | cons e es ih =>
    intro i k
    cases k with
    | zero =>
      simp only [List.set_cons_zero, List.getD_cons_zero, QPoly.evalMonAux, pow_zero, one_mul,
        add_zero]
      ring
    | succ k =>
      simp only [List.set_cons_succ, List.getD_cons_succ, QPoly.evalMonAux]
      rw [ih (i + 1) k, show i + (k + 1) = i + 1 + k by omega]
      ring

/-- A monomial splits off its powers of the variables `35, 36`. -/
theorem evalMon_split (w : ℕ → C7) (m : Mon) :
    QPoly.evalMon w m = QPoly.evalMon w ((m.set 35 0).set 36 0) * w 35 ^ (m.getD 35 0) *
      w 36 ^ (m.getD 36 0) := by
  unfold QPoly.evalMon
  rw [evalMonAux_set w m 0 35, evalMonAux_set w (m.set 35 0) 0 36,
    getD_set_ne m (by norm_num : (35 : ℕ) ≠ 36)]
  simp only [zero_add]
  ring

theorem evalMonAux_congr {w w' : ℕ → C7} : ∀ (m : Mon) (i : ℕ),
    (∀ k, m.getD k 0 ≠ 0 → w (i + k) = w' (i + k)) →
      QPoly.evalMonAux w i m = QPoly.evalMonAux w' i m := by
  intro m
  induction m with
  | nil => intro i _; rfl
  | cons e es ih =>
    intro i h
    show w i ^ e * QPoly.evalMonAux w (i + 1) es = w' i ^ e * QPoly.evalMonAux w' (i + 1) es
    have h1 : QPoly.evalMonAux w (i + 1) es = QPoly.evalMonAux w' (i + 1) es := by
      refine ih (i + 1) fun k hk => ?_
      have := h (k + 1) (by simpa using hk)
      rwa [show i + (k + 1) = i + 1 + k by omega] at this
    rw [h1]
    by_cases he : e = 0
    · rw [he, pow_zero, pow_zero]
    · have := h 0 (by simpa using he)
      rw [add_zero] at this
      rw [this]

/-- The monomials of a piece have no `X, Y`. -/
theorem piece_zero (P : QPoly) (i j : ℕ) :
    ∀ t ∈ pieceXY P i j, t.1.getD 35 0 = 0 ∧ t.1.getD 36 0 = 0 := by
  intro t ht
  unfold pieceXY at ht
  obtain ⟨t0, -, rfl⟩ := List.mem_map.mp ht
  dsimp only
  exact ⟨by rw [getD_set_ne _ (by norm_num : (36 : ℕ) ≠ 35), getD_set_self], getD_set_self _ _⟩

theorem eval_congr_of_zero {w w' : ℕ → C7} (hw : ∀ k, k ≠ 35 → k ≠ 36 → w k = w' k) :
    ∀ L : QPoly, (∀ t ∈ L, t.1.getD 35 0 = 0 ∧ t.1.getD 36 0 = 0) →
      QPoly.eval w L = QPoly.eval w' L := by
  intro L
  induction L with
  | nil => intro _; rfl
  | cons t q ih =>
    obtain ⟨m, c⟩ := t
    intro hL
    have hm : m.getD 35 0 = 0 ∧ m.getD 36 0 = 0 := hL (m, c) (List.mem_cons.mpr (Or.inl rfl))
    rw [QPoly.eval_cons, QPoly.eval_cons, ih (fun t ht => hL t (List.mem_cons.mpr (Or.inr ht)))]
    congr 2
    unfold QPoly.evalMon
    refine evalMonAux_congr m 0 fun k hk => ?_
    rw [zero_add]
    refine hw k ?_ ?_
    · rintro rfl
      exact hk hm.1
    · rintro rfl
      exact hk hm.2

/-- The pieces do not see the variables `35, 36`. -/
theorem eval_piece_congr {w w' : ℕ → C7} (hw : ∀ k, k ≠ 35 → k ≠ 36 → w k = w' k)
    (P : QPoly) (i j : ℕ) : QPoly.eval w (pieceXY P i j) = QPoly.eval w' (pieceXY P i j) :=
  eval_congr_of_zero hw _ (piece_zero P i j)

theorem int_piece {P : QPoly} (hP : Integral P) (i j : ℕ) : Integral (pieceXY P i j) := by
  intro t ht
  unfold pieceXY at ht
  obtain ⟨t0, ht0, rfl⟩ := List.mem_map.mp ht
  exact hP t0 (List.mem_filter.mp ht0).1

theorem pieces_get (P : QPoly) {i j : ℕ} (hi : i < 5) (hj : j < 5) :
    ((pieces P).getD i []).getD j [] = pieceXY P i j := by
  simp only [pieces, getD_map_range _ _ hi, getD_map_range _ _ hj]

/-- **The split identity**: `P = Σ_{i,j<5} Pᵢⱼ Xⁱ Yʲ` when the degrees in `X, Y` are below `5`. -/
theorem eval_split (w : ℕ → C7) : ∀ P : QPoly,
    (∀ t ∈ P, t.1.getD 35 0 < 5 ∧ t.1.getD 36 0 < 5) →
      QPoly.eval w P = ∑ i ∈ Finset.range 5, ∑ j ∈ Finset.range 5,
        QPoly.eval w (pieceXY P i j) * (w 35 ^ i * w 36 ^ j) := by
  intro P
  induction P with
  | nil => intro _; simp [pieceXY]
  | cons t p ih =>
    obtain ⟨m, c⟩ := t
    intro hP
    have hm : m.getD 35 0 < 5 ∧ m.getD 36 0 < 5 := hP (m, c) (List.mem_cons.mpr (Or.inl rfl))
    have hm1 := hm.1
    have hm2 := hm.2
    have hp : ∀ t ∈ p, t.1.getD 35 0 < 5 ∧ t.1.getD 36 0 < 5 :=
      fun t ht => hP t (List.mem_cons.mpr (Or.inr ht))
    have hpiece : ∀ i j, QPoly.eval w (pieceXY ((m, c) :: p) i j) =
        (if m.getD 35 0 = i then (if m.getD 36 0 = j then
          algebraMap ℚ C7 c * QPoly.evalMon w ((m.set 35 0).set 36 0) else 0) else 0) +
          QPoly.eval w (pieceXY p i j) := by
      intro i j
      by_cases h1 : m.getD 35 0 = i
      · by_cases h2 : m.getD 36 0 = j
        · rw [List.getD_eq_getElem?_getD] at h1 h2
          simp [pieceXY, List.filter_cons, QPoly.eval_cons, h1, h2]
        · rw [List.getD_eq_getElem?_getD] at h1 h2
          simp [pieceXY, List.filter_cons, QPoly.eval_cons, h1, h2]
      · rw [List.getD_eq_getElem?_getD] at h1
        simp [pieceXY, List.filter_cons, QPoly.eval_cons, h1]
    rw [QPoly.eval_cons, ih hp]
    simp only [hpiece, add_mul, Finset.sum_add_distrib]
    congr 1
    simp only [ite_mul, zero_mul]
    rw [Finset.sum_comm]
    simp only [Finset.sum_ite_eq, Finset.mem_range, hm1, hm2, ite_true]
    rw [evalMon_split w m]
    ring

/-! ## The blocks of `Div14` -/

/-- The degrees in `X, Y` of the blocks are below `5`. -/
theorem degChk_ok : ((Div14.R1 ++ Div14.AG ++ Div14.J2).all fun t =>
    decide (t.1.getD 35 0 < 5) && decide (t.1.getD 36 0 < 5)) = true := by
  native_decide

theorem deg_of_mem {t : Mon × ℚ} (h : t ∈ Div14.R1 ++ Div14.AG ++ Div14.J2) :
    t.1.getD 35 0 < 5 ∧ t.1.getD 36 0 < 5 := by
  have h' := List.all_eq_true.mp degChk_ok t h
  rw [Bool.and_eq_true] at h'
  exact ⟨of_decide_eq_true h'.1, of_decide_eq_true h'.2⟩

theorem deg_R1 : ∀ t ∈ Div14.R1, t.1.getD 35 0 < 5 ∧ t.1.getD 36 0 < 5 := fun t ht =>
  deg_of_mem (List.mem_append.mpr (Or.inl (List.mem_append.mpr (Or.inl ht))))

theorem deg_AG : ∀ t ∈ Div14.AG, t.1.getD 35 0 < 5 ∧ t.1.getD 36 0 < 5 := fun t ht =>
  deg_of_mem (List.mem_append.mpr (Or.inl (List.mem_append.mpr (Or.inr ht))))

theorem deg_J2 : ∀ t ∈ Div14.J2, t.1.getD 35 0 < 5 ∧ t.1.getD 36 0 < 5 := fun t ht =>
  deg_of_mem (List.mem_append.mpr (Or.inr ht))

theorem int_of_mem {t : Mon × ℚ} (h : t ∈ Div14.R1 ++ Div14.AG ++ Div14.J2 ++ Div14.Dq) :
    Nat.Coprime 7 t.2.den :=
  of_decide_eq_true (List.all_eq_true.mp Div14.intChk_ok t h)

theorem int_R1 : Integral Div14.R1 := fun t ht => int_of_mem
  (List.mem_append.mpr (Or.inl (List.mem_append.mpr (Or.inl (List.mem_append.mpr (Or.inl ht))))))

theorem int_AG : Integral Div14.AG := fun t ht => int_of_mem
  (List.mem_append.mpr (Or.inl (List.mem_append.mpr (Or.inl (List.mem_append.mpr (Or.inr ht))))))

theorem int_J2 : Integral Div14.J2 := fun t ht => int_of_mem
  (List.mem_append.mpr (Or.inl (List.mem_append.mpr (Or.inr ht))))

/-- **The value of a block**: the polynomial at the parameters and at the values of `F, G`. -/
theorem coe_ev_block (P : QPoly) (hP : Integral P)
    (hdeg : ∀ t ∈ P, t.1.getD 35 0 < 5 ∧ t.1.getD 36 0 < 5) (wO : ℕ → O7) (a b d B C : C7)
    (hw : ∀ k, k ≠ 35 → k ≠ 36 → (wO k : C7) = Div14.pt a b d B C 0 0 k)
    (F G : PowerSeries O7) {t : O7} (ht : ‖(t : C7)‖ < 1) :
    ((evO t ht (blockS (pieces P) wO F G) : O7) : C7) =
      QPoly.eval (Div14.pt a b d B C ((evO t ht F : O7) : C7) ((evO t ht G : O7) : C7)) P := by
  rw [coe_ev_blockS, eval_split _ P hdeg]
  refine Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun j hj => ?_
  rw [pieces_get P (Finset.mem_range.mp hi) (Finset.mem_range.mp hj),
    coe_evalO _ _ (int_piece hP i j)]
  congr 1
  · refine eval_piece_congr (fun k h35 h36 => ?_) P i j
    show (wO k : C7) = _
    rw [hw k h35 h36]
    simp only [Div14.pt, if_neg h35, if_neg h36]

/-! ## The hats -/

/-- The lift of the first `n0` entries of a list at a digit vector. -/
def hat (u : U5) (L : List T) (n0 : ℕ) : PowerSeries O7 :=
  PowerSeries.mk fun n => if n < n0 then (((u.ev (lget L n)).val : ℕ) : O7) else 0

theorem coeff_hat (u : U5) (L : List T) (n0 n : ℕ) :
    coeff n (hat u L n0) = if n < n0 then (((u.ev (lget L n)).val : ℕ) : O7) else 0 :=
  coeff_mk _ _

theorem hat_zero (u : U5) (L : List T) {n0 n : ℕ} (hn : n0 ≤ n) : coeff n (hat u L n0) = 0 := by
  rw [coeff_hat, if_neg (by omega)]

/-- **The hat at level `343`.** -/
theorem Rep_hat (u : U5) (L : List T) (n0 : ℕ) (hn0 : n0 ≤ 9) :
    Rep 3 9 (ψ3 u) (tr9 n0 L) (hat u L n0) := by
  intro n hn
  rw [coeff_hat, tr9, lget_map_range _ hn]
  by_cases h : n < n0
  · rw [if_pos h, if_pos h, ψ3_apply, ιk_val]
  · rw [if_neg h, if_neg h, map_zero, map_zero]

/-- **The hat at level `49`.** -/
theorem πk2_hat (u : U5) (L : List T) {n0 n : ℕ} (hn : n < n0) :
    πk 2 (coeff n (hat u L n0)) = ψ2 u (lget L n) := by
  rw [coeff_hat, if_pos hn, ψ2_apply, c49_val, ιk_natCast]

/-- A list that vanishes from `3` on is the hat of its first three entries. -/
theorem Rep_hat3 (u : U5) (L : List T) (hL : ∀ n < 6, lget L (n + 3) = 0) :
    Rep 3 9 (ψ3 u) L (hat u L 3) := by
  intro n hn
  rw [coeff_hat]
  by_cases h : n < 3
  · rw [if_pos h, ψ3_apply, ιk_val]
  · rw [if_neg h, map_zero]
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
    rw [hL m (by omega), map_zero]

/-! ## The checks of `checkEnt` -/

/-- The lists of the census, by name. -/
def RL (E : Ent) : List T := blockL R1p (parV E) (mkTab (XsL E) (YsL E))
def AL (E : Ent) : List T := blockL AGp (parV E) (mkTab (XsL E) (YsL E))
def JL (E : Ent) : List T := blockL J2p (parV E) (mkTab (XsL E) (YsL E))
def DLE (E : Ent) : List T := DL E (XsL E) (YsL E)
def G9 (E : Ent) : List T := tr9 6 (GsL E)
def F9 (E : Ent) : List T := FL (tr9 6 (RL E)) (tr9 5 (DLE E)) (tr9 4 (AL E)) (tr9 5 (JL E))
def QC (E : Ent) : List T × List T := wdiv (F9 E) (G9 E)
def E9 (E : Ent) : List T := EL (F9 E) (QC E).1 (G9 E) (QC E).2

/-- **The checks of `checkEnt`.** -/
theorem checkEnt_spec (E : Ent) (h : checkEnt E = true) :
    ((E.H : B3) * (E.H : B3)⁻¹ == 1) = true ∧ ((6 : B3) * (6 : B3)⁻¹ == 1) = true ∧
    ((List.range 5).all fun j => ((j + 1 : ℕ) : T) * invT (j + 1) == 1) = true ∧
    invOK (1 + X0 E) = true ∧ invOK (1 + Y0 E) = true ∧ invOK (J5.const 6 * pb E) = true ∧
    invOK (pb E) = true ∧ invOK (1 - x0 E) = true ∧ invOK (1 - y0 E * C1 E) = true ∧
    invOK (lget (G9 E) 3) = true ∧
    jdv 1 (ξx E) = true ∧ jdv 1 (ξy E) = true ∧ jdv 1 (ξ1x E) = true ∧ jdv 1 (ξ1y E) = true ∧
    jdv 1 (lget (RL E) 0) = true ∧ jdv 1 (lget (RL E) 1) = true ∧ jdv 1 (lget (RL E) 2) = true ∧
    jdv 1 (lget (DLE E) 0) = true ∧ jdv 1 (lget (DLE E) 1) = true ∧
    unit7 (lget (DLE E) 2) = true ∧
    jdv 1 (lget (AL E) 0) = true ∧ jdv 1 (lget (JL E) 0) = true ∧ jdv 1 (lget (JL E) 1) = true ∧
    jdv 1 (lget (GsL E) 0) = true ∧ jdv 1 (lget (GsL E) 1) = true ∧
    jdv 1 (lget (GsL E) 2) = true ∧ unit7 (lget (GsL E) 3) = true ∧
    ((List.range 9).all fun n => jdv (min 3 ((11 - n) / 3)) (lget (E9 E) n)) = true ∧
    jdv 1 (lget (QC E).1 0) = true ∧ jdv 1 (lget (QC E).1 1) = true ∧
    jdv 1 (lget (QC E).1 2) = true ∧
    jdv 2 (lget (QC E).2 0) = true ∧ jdv 2 (lget (QC E).2 1) = true ∧
    jdv 2 (lget (QC E).2 2) = true ∧
    ((List.range 6).all fun n => lget (QC E).2 (n + 3) == 0) = true ∧
    kill (lget (QC E).2 0) (lget (QC E).2 1) (lget (QC E).2 2) = true := by
  unfold checkEnt at h
  simp only [Bool.and_eq_true, and_assoc] at h
  exact h

/-- `invOK` is a product identity. -/
theorem invOK_spec {x : T} (h : invOK x = true) : x * jinv x = 1 := by
  unfold invOK at h
  exact beq_iff_eq.mp h

/-- **The verdict at every digit vector.** -/
theorem kill_spec {c0 c1 c2 : T} (h : kill c0 c1 c2 = true) (u : U5) (h0 : u.u0.val < 7)
    (h1 : u.u1.val < 7) (h2 : u.u2.val < 7) :
    u.ev c0 ≠ 0 ∨ u.ev c1 ≠ 0 ∨ u.ev c2 ≠ 0 := by
  unfold kill at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨⟨i0, i1⟩, i2⟩, hall⟩ := h
  -- the last two digits do not matter
  have ind : ∀ {c : T}, indep34 c = true →
      u.ev c = J5.evF u.u0 u.u1 u.u2 0 0 c := by
    intro c hc
    unfold indep34 at hc
    simp only [Bool.and_eq_true, beq_iff_eq] at hc
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨l3, l4⟩, q03⟩, q04⟩, q13⟩, q14⟩, q23⟩, q24⟩, q33⟩, q34⟩, q44⟩ := hc
    unfold U5.ev J5.evF
    linear_combination (u.u3) * l3 + (u.u4) * l4 + (u.u0 * u.u3) * q03 + (u.u0 * u.u4) * q04 +
      (u.u1 * u.u3) * q13 + (u.u1 * u.u4) * q14 + (u.u2 * u.u3) * q23 + (u.u2 * u.u4) * q24 +
      (u.u3 * u.u3) * q33 + (u.u3 * u.u4) * q34 + (u.u4 * u.u4) * q44
  rw [ind i0, ind i1, ind i2]
  have h' := List.all_eq_true.mp hall u.u0.val (List.mem_range.mpr h0)
  have h'' := List.all_eq_true.mp h' u.u1.val (List.mem_range.mpr h1)
  have h''' := List.all_eq_true.mp h'' u.u2.val (List.mem_range.mpr h2)
  simp only [Bool.or_eq_true, bne_iff_ne, ne_eq, ZMod.natCast_zmod_val, or_assoc] at h'''
  simpa only [ne_eq] using h'''

end NahmDR.Brg14
