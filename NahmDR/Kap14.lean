import NahmDR.Mod14
import NahmDR.BPoly
import NahmDR.Residue7

/-!
# The residue field of `ℂ₇` and reduction of polynomials (the determinant-unit census)

"A complete classification of modular Nahm sums of rank two" (arXiv:2611.12868), Proposition 14.13.

* `mIdeal = {‖x‖ < 1}`, a maximal ideal of `O7`; `κ7 = O7 ⧸ mIdeal` is a field, `πκ` the
  reduction, `φκ : 𝔽₇ → κ7`.
* `RK z c`: `c ∈ ℂ₇` is integral with residue `z` (`RK.add`, `RK.mul`, …, `RK.rat`,
  `RK.digit`, `RK.eq_zero_iff`).
* Compact terms (`win`, `compact`, `evT`): a `QPoly` whose variables are `base, …, base + n - 1`
  (`shapeOK`) has the value `evT` of its exponent windows (`eval_compact`); `RK_evT`: the value at
  residues is the residue of the value.
-/

namespace NahmDR.Kap14

open NahmDR.QPoly

/-! ## Compact terms (computable) -/

/-- The exponents of the variables `base, …, base + n - 1`. -/
def win (base n : ℕ) (m : Mon) : List ℕ := (List.range n).map fun j => m.getD (base + j) 0

/-- The terms with their exponent windows. -/
def compact (base n : ℕ) (P : QPoly) : List (List ℕ × ℚ) := P.map fun t => (win base n t.1, t.2)

/-- Only the variables `base, …, base + n - 1` occur. -/
def shapeOK (base n : ℕ) (P : QPoly) : Bool :=
  P.all fun t => decide (t.1.length ≤ base + n) && (List.range base).all fun k => decide (t.1.getD k 0 = 0)

/-- `7`-integral coefficients. -/
def intOK (L : List (List ℕ × ℚ)) : Bool := L.all fun t => decide (¬ 7 ∣ t.2.den)

end NahmDR.Kap14

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 800000

open NahmDR.Strassmann NahmDR.FlatExtra NahmDR.Mod14 NahmDR.QPoly

namespace NahmDR.Kap14

/-! ## The residue field -/

/-- The open unit ball of `O7`. -/
def mIdeal : Ideal O7 where
  carrier := {x | ‖(x : C7)‖ < 1}
  add_mem' {a b} ha hb := lt_of_le_of_lt (C7.isNonarchimedean a b) (max_lt ha hb)
  zero_mem' := by
    show ‖((0 : O7) : C7)‖ < 1
    simp
  smul_mem' c {x} hx := by
    show ‖((c * x : O7) : C7)‖ < 1
    have hx' : ‖(x : C7)‖ < 1 := hx
    have hc : ‖(c : C7)‖ ≤ 1 := c.2
    rw [MulMemClass.coe_mul, norm_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg _) hc) hx'

theorem mem_mIdeal {x : O7} : x ∈ mIdeal ↔ ‖(x : C7)‖ < 1 := Iff.rfl

theorem isUnit_of_norm_one {x : O7} (h : ‖(x : C7)‖ = 1) : IsUnit x := by
  have hx0 : (x : C7) ≠ 0 := fun h0 => by rw [h0, norm_zero] at h; exact zero_ne_one h
  have hi : ‖(x : C7)⁻¹‖ ≤ 1 := by rw [norm_inv, h, inv_one]
  refine ⟨⟨x, ⟨(x : C7)⁻¹, mem_O7.mpr hi⟩, ?_, ?_⟩, rfl⟩
  · apply Subtype.ext
    show (x : C7) * (x : C7)⁻¹ = 1
    exact mul_inv_cancel₀ hx0
  · apply Subtype.ext
    show (x : C7)⁻¹ * (x : C7) = 1
    exact inv_mul_cancel₀ hx0

instance mIdeal_isMaximal : mIdeal.IsMaximal := by
  rw [Ideal.isMaximal_iff]
  refine ⟨fun h => ?_, ?_⟩
  · have h' : ‖((1 : O7) : C7)‖ < 1 := h
    simp at h'
  · intro J x hle hx hxJ
    have hx1 : ‖(x : C7)‖ = 1 :=
      le_antisymm (mem_O7.mp x.2) (not_lt.mp fun h => hx (mem_mIdeal.mpr h))
    obtain ⟨u, rfl⟩ := isUnit_of_norm_one hx1
    have h := J.mul_mem_left (↑u⁻¹ : O7) hxJ
    rwa [Units.inv_mul] at h

/-- The residue field. -/
abbrev κ7 : Type := O7 ⧸ mIdeal

instance instCommRingκ7 : CommRing κ7 := Ideal.Quotient.commRing mIdeal

instance instFieldκ7 : Field κ7 := Ideal.Quotient.field mIdeal

/-- The reduction. -/
def πκ : O7 →+* κ7 := Ideal.Quotient.mk mIdeal

theorem πκ_eq_zero {x : O7} : πκ x = 0 ↔ ‖(x : C7)‖ < 1 := by
  rw [πκ, Ideal.Quotient.eq_zero_iff_mem, mem_mIdeal]

theorem πκ_seven : ((7 : ℕ) : κ7) = 0 := by
  rw [← map_natCast πκ, πκ_eq_zero]
  have e : (((7 : ℕ) : O7) : C7) = ((7 : ℕ) : C7) := rfl
  rw [e, Nat.cast_ofNat, NahmDR.Gauss7.C7.norm_seven]
  norm_num

instance charP_κ7 : CharP κ7 7 := (CharP.charP_iff_prime_eq_zero Nat.prime_seven).mpr πκ_seven

/-- `𝔽₇ → κ7`. -/
def φκ : ZMod 7 →+* κ7 := ZMod.castHom (dvd_refl 7) κ7

/-! ## Residues -/

/-- `c` is integral with residue `z`. -/
def RK (z : κ7) (c : C7) : Prop := ∃ o : O7, (o : C7) = c ∧ πκ o = z

namespace RK

variable {z z' : κ7} {c c' : C7}

theorem add (h : RK z c) (h' : RK z' c') : RK (z + z') (c + c') := by
  obtain ⟨o, rfl, rfl⟩ := h
  obtain ⟨o', rfl, rfl⟩ := h'
  exact ⟨o + o', rfl, map_add _ _ _⟩

theorem mul (h : RK z c) (h' : RK z' c') : RK (z * z') (c * c') := by
  obtain ⟨o, rfl, rfl⟩ := h
  obtain ⟨o', rfl, rfl⟩ := h'
  exact ⟨o * o', rfl, map_mul _ _ _⟩

theorem neg (h : RK z c) : RK (-z) (-c) := by
  obtain ⟨o, rfl, rfl⟩ := h
  exact ⟨-o, rfl, map_neg _ _⟩

theorem sub (h : RK z c) (h' : RK z' c') : RK (z - z') (c - c') := by
  rw [sub_eq_add_neg, sub_eq_add_neg]
  exact h.add h'.neg

theorem one : RK 1 1 := ⟨1, rfl, map_one _⟩

theorem zero : RK 0 0 := ⟨0, rfl, map_zero _⟩

theorem pow (h : RK z c) (n : ℕ) : RK (z ^ n) (c ^ n) := by
  induction n with
  | zero => simpa using one
  | succ n ih => simpa [pow_succ] using ih.mul h

theorem nat (n : ℕ) : RK (n : κ7) (n : C7) := ⟨(n : O7), rfl, map_natCast _ _⟩

theorem norm_le (h : RK z c) : ‖c‖ ≤ 1 := by
  obtain ⟨o, rfl, -⟩ := h
  exact mem_O7.mp o.2

theorem eq_zero_iff (h : RK z c) : z = 0 ↔ ‖c‖ < 1 := by
  obtain ⟨o, rfl, rfl⟩ := h
  exact πκ_eq_zero

theorem ne_zero (h : RK z c) (hc : ‖c‖ = 1) : z ≠ 0 := fun h0 => by
  have := h.eq_zero_iff.mp h0
  rw [hc] at this
  exact lt_irrefl _ this

theorem of_norm_le (hc : ‖c‖ ≤ 1) : RK (πκ ⟨c, mem_O7.mpr hc⟩) c := ⟨_, rfl, rfl⟩

/-- Congruent values have the same residue. -/
theorem congr (h : RK z c) (h' : ‖c' - c‖ < 1) : RK z c' := by
  obtain ⟨o, rfl, rfl⟩ := h
  have hc' : ‖c'‖ ≤ 1 := by
    have e : c' = (c' - o) + o := by ring
    rw [e]
    exact nle_add h'.le (mem_O7.mp o.2)
  refine ⟨⟨c', mem_O7.mpr hc'⟩, rfl, ?_⟩
  rw [← sub_eq_zero, ← map_sub, πκ_eq_zero]
  exact h'

theorem φnat (n : ℕ) : RK (φκ (n : ZMod 7)) (n : C7) := by
  rw [map_natCast]
  exact nat n

/-- A value close to a digit. -/
theorem digit {n : ℕ} (h : ‖c - n‖ < 1) : RK (φκ (n : ZMod 7)) c := (φnat n).congr h

/-- A `7`-integral rational. -/
theorem rat {q : ℚ} (hq : ¬ 7 ∣ q.den) : RK (φκ (Residue7.red q)) (algebraMap ℚ C7 q) := by
  have hcop : Nat.Coprime 7 q.den := (Nat.Prime.coprime_iff_not_dvd Nat.prime_seven).mpr hq
  have hd1 : ‖((q.den : ℕ) : C7)‖ = 1 := NahmDR.Branch7.C7.norm_natCast_eq_one hcop
  have hd0 : ((q.den : ℕ) : C7) ≠ 0 := fun h => by rw [h, norm_zero] at hd1; exact zero_ne_one hd1
  have hq1 : ‖(q : C7)‖ ≤ 1 := norm_rat_le hcop
  rw [eq_ratCast]
  refine ⟨⟨(q : C7), mem_O7.mpr hq1⟩, rfl, ?_⟩
  -- `q · den = num` in `O7`
  have e : (⟨(q : C7), mem_O7.mpr hq1⟩ : O7) * ((q.den : ℕ) : O7) = ((q.num : ℤ) : O7) := by
    apply Subtype.ext
    show (q : C7) * ((q.den : ℕ) : C7) = ((q.num : ℤ) : C7)
    rw [Rat.cast_def, div_mul_cancel₀ _ hd0]
  have e2 := congrArg πκ e
  rw [map_mul, map_natCast, map_intCast] at e2
  have hden : ((q.den : ℕ) : κ7) ≠ 0 := by
    rw [← map_natCast πκ]
    intro h0
    have := πκ_eq_zero.mp h0
    rw [show (((q.den : ℕ) : O7) : C7) = ((q.den : ℕ) : C7) from rfl, hd1] at this
    exact lt_irrefl _ this
  rw [Residue7.red, map_mul, map_inv₀, map_intCast, map_natCast, ← e2,
    mul_inv_cancel_right₀ hden]

end RK

/-! ## The residue of an integral element -/

/-- The residue (`0` outside `O7`). -/
def res (c : C7) : κ7 := if h : ‖c‖ ≤ 1 then πκ ⟨c, mem_O7.mpr h⟩ else 0

theorem RK_res {c : C7} (h : ‖c‖ ≤ 1) : RK (res c) c := by
  rw [res, dif_pos h]
  exact RK.of_norm_le h

theorem close_of_res {c c' : C7} (h : ‖c‖ ≤ 1) (h' : ‖c'‖ ≤ 1) (e : res c = res c') :
    ‖c - c'‖ < 1 := by
  have h2 := (RK_res h).sub (RK_res h')
  rw [e, sub_self] at h2
  exact h2.eq_zero_iff.mp rfl

/-! ## Values of compact terms -/

/-- The value of compact terms. -/
def evT {R : Type*} [CommRing R] (f : ℚ → R) (v : ℕ → R) : List (List ℕ × ℚ) → R
  | [] => 0
  | t :: l => f t.2 * evalMonZ v 0 t.1 + evT f v l

section Mon

variable {R : Type*} [CommRing R]

theorem evalMonZ_prod (v : ℕ → R) : ∀ (m : List ℕ) (i N : ℕ), m.length ≤ N →
    evalMonZ v i m = ∏ k ∈ Finset.range N, v (i + k) ^ m.getD k 0
  | [], i, N, _ => by simp [evalMonZ]
  | e :: es, i, N, hN => by
    obtain ⟨N', rfl⟩ : ∃ N', N = N' + 1 := ⟨N - 1, by simp at hN; omega⟩
    have hes : es.length ≤ N' := by simp at hN; omega
    show v i ^ e * evalMonZ v (i + 1) es = _
    rw [evalMonZ_prod v es (i + 1) N' hes, Finset.prod_range_succ', mul_comm (v i ^ e)]
    congr 1
    refine Finset.prod_congr rfl fun k _ => ?_
    rw [show i + (k + 1) = i + 1 + k by omega]
    rfl

theorem evalMonAux_eq_evalMonZ (v : ℕ → R) [Algebra ℚ R] :
    ∀ (m : List ℕ) (i : ℕ), evalMonAux v i m = evalMonZ v i m
  | [], i => rfl
  | e :: es, i => by
    show v i ^ e * evalMonAux v (i + 1) es = v i ^ e * evalMonZ v (i + 1) es
    rw [evalMonAux_eq_evalMonZ v es (i + 1)]

theorem getD_win {base n j : ℕ} (m : Mon) (hj : j < n) : (win base n m).getD j 0 = m.getD (base + j) 0 := by
  rw [win, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hj]
  rfl

theorem evalMonZ_win (v : ℕ → R) {base n : ℕ} {m : Mon} (hlen : m.length ≤ base + n)
    (hz : ∀ k < base, m.getD k 0 = 0) :
    evalMonZ v 0 m = evalMonZ (fun j => v (base + j)) 0 (win base n m) := by
  rw [evalMonZ_prod v m 0 (base + n) hlen,
    evalMonZ_prod _ (win base n m) 0 n (by simp [win]), Finset.prod_range_add]
  rw [Finset.prod_eq_one (fun k hk => by rw [hz k (Finset.mem_range.mp hk), pow_zero]), one_mul]
  refine Finset.prod_congr rfl fun j hj => ?_
  rw [getD_win m (Finset.mem_range.mp hj)]
  simp

end Mon

theorem eval_compact {base n : ℕ} {P : QPoly} (h : shapeOK base n P = true) (w : ℕ → C7) :
    eval w P = evT (algebraMap ℚ C7) (fun j => w (base + j)) (compact base n P) := by
  induction P with
  | nil => rfl
  | cons t P ih =>
    simp only [shapeOK, List.all_cons, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
      List.mem_range] at h
    obtain ⟨⟨hlen, hz⟩, hP⟩ := h
    have hP' : shapeOK base n P = true := by
      simp only [shapeOK, List.all_eq_true, Bool.and_eq_true, decide_eq_true_eq, List.mem_range]
      exact hP
    show algebraMap ℚ C7 t.2 * evalMon w t.1 + eval w P =
      algebraMap ℚ C7 t.2 * evalMonZ (fun j => w (base + j)) 0 (win base n t.1) +
        evT (algebraMap ℚ C7) (fun j => w (base + j)) (compact base n P)
    rw [ih hP', evalMon, evalMonAux_eq_evalMonZ, evalMonZ_win w hlen hz]

theorem RK_evalMonZ {v : ℕ → κ7} {w : ℕ → C7} (hv : ∀ j, RK (v j) (w j)) :
    ∀ (m : List ℕ) (i : ℕ), RK (evalMonZ v i m) (evalMonZ w i m)
  | [], i => RK.one
  | e :: es, i => ((hv i).pow e).mul (RK_evalMonZ hv es (i + 1))

/-- **The residue of a value.** -/
theorem RK_evT {v : ℕ → κ7} {w : ℕ → C7} (hv : ∀ j, RK (v j) (w j)) :
    ∀ (L : List (List ℕ × ℚ)), intOK L = true →
      RK (evT (fun q => φκ (Residue7.red q)) v L) (evT (algebraMap ℚ C7) w L)
  | [], _ => RK.zero
  | t :: L, h => by
    simp only [intOK, List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at h
    exact ((RK.rat h.1).mul (RK_evalMonZ hv t.1 0)).add (RK_evT hv L (by
      simp only [intOK]
      exact h.2))

end NahmDR.Kap14
