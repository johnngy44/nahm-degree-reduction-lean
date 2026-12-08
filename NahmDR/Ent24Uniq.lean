import NahmDR.Ent24Two

/-!
# The isolated points of the entry table: uniqueness over the residue point

"A complete classification of modular Nahm sums of rank two" (arXiv:2611.12868), Section 24.3.
For the `108` pairs of directions with a point (`Ent24PairDefs.pairOut`, outcome `2`), a place
with `Ψ₂ = Ψ₃ = Ψ₄ = 0`, `X`, `1 + X`, `Y` units and `‖t‖ ≤ ‖D‖ < 1` lies over the residue point
`(X, T, S) ≡ (x₀, T₀, S₀)` (`Ent24Pair.mid_row`). Here: **there is at most one such place**
(`entry_unique`), for one matrix and one shift.

Two such places differ in `X` and in `σ = (XY − 1)/t = S/T`, both congruent to `(x₀, σ₀)`,
`σ₀ = S₀/T₀`. If `ρ = max(‖X − X′‖, ‖σ − σ′‖)` were positive, the linear relations of
`Ent24Two.two_lin` for `j = i` and `j = 4`,

  `‖(σ − σ′) Q₃ⱼ + (X − X′) Q₆ⱼ‖ < ρ`,

with the determinant `Q₃ᵢ Q₆₄ − Q₃₄ Q₆ᵢ` a unit (the Jacobian test `Ent24JacData.jacChk_ok` at
the residue point, `i = 2` at `96` pairs and `i = 3` at `12`), would give `‖σ − σ′‖ < ρ` and
`‖X − X′‖ < ρ` (`cramer_lt`).

* `res_spJ`: the residue of a polynomial at a point over the residue point
  (`Ent24JacDefs.congJ`);
* `place_point`: the data of a place (`EqPl`) and its residue point;
* `point_unique`, `entry_unique`: the uniqueness.
-/

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

open NahmDR.Strassmann NahmDR.Branch7 NahmDR.Gauss7 NahmDR.Calc NahmDR.QPoly NahmDR.Univ
  NahmDR.Univ5 NahmDR.Deriv7 NahmDR.Soft24 NahmDR.Res22 NahmDR.Ncap NahmDR.Lemma223 NahmDR.BP

namespace NahmDR.Ent24

/-! ## Residues -/

/-- Natural numbers that are congruent modulo `7` are congruent in `ℂ₇`. -/
theorem nat_mod_cong {a b : ℕ} (h : a % 7 = b % 7) : ‖(a : C7) - (b : C7)‖ < 1 := by
  have ha : ((7 * (a / 7) + a % 7 : ℕ) : C7) = (a : C7) :=
    congrArg (Nat.cast : ℕ → C7) (Nat.div_add_mod a 7)
  have hb : ((7 * (b / 7) + b % 7 : ℕ) : C7) = (b : C7) :=
    congrArg (Nat.cast : ℕ → C7) (Nat.div_add_mod b 7)
  rw [h] at ha
  push_cast at ha hb
  have e : (a : C7) - (b : C7) = 7 * (((a / 7 : ℕ) : C7) - ((b / 7 : ℕ) : C7)) := by
    linear_combination hb - ha
  rw [e]
  exact lt_of_le_of_lt
    (FlatExtra.norm_seven_mul_le _
      (Cubic22.i_sub (TPoint.norm_nat_le_one _) (TPoint.norm_nat_le_one _))) (by norm_num)

/-- An integral point stays integral when a coordinate is replaced by an integral value. -/
theorem upd_int {W : ℕ → C7} (iW : ∀ k, ‖W k‖ ≤ 1) (i : ℕ) {c : C7} (hc : ‖c‖ ≤ 1) :
    ∀ k, ‖Function.update W i c k‖ ≤ 1 := by
  intro k
  by_cases hk : k = i
  · rw [hk, Function.update_self]
    exact hc
  · rw [Function.update_of_ne hk]
    exact iW k

/-- A point stays congruent when a coordinate is replaced by a congruent value. -/
theorem upd_cong {W V : ℕ → C7} (h : ∀ k, ‖W k - V k‖ < 1) (i : ℕ) {c : C7}
    (hc : ‖W i - c‖ < 1) : ∀ k, ‖W k - Function.update V i c k‖ < 1 := by
  intro k
  by_cases hk : k = i
  · rw [hk, Function.update_self]
    exact hc
  · rw [Function.update_of_ne hk]
    exact h k

/-- The specialization `spJ`, evaluated: the coordinates `0, …, 7` are replaced. -/
theorem eval_spJ (W : ℕ → C7) (α β γ s x u : ℕ) (P : QPoly) :
    eval W (spJ α β γ s x u P) =
      eval (Function.update (Function.update (Function.update (Function.update (Function.update
        (Function.update (Function.update (Function.update W 0 (α : C7)) 1 (β : C7)) 2 (γ : C7))
          3 (s : C7)) 4 (s : C7)) 5 (x : C7)) 6 (x : C7)) 7 (u : C7)) P := by
  unfold spJ
  rw [eval_substVar, eval_substVar, eval_substVar, eval_substVar, eval_substVar, eval_substVar,
    eval_substVar, eval_substVar]
  simp only [eval_cA, algebraMap_F, Rat.cast_natCast]

set_option maxHeartbeats 1000000 in
/-- **The residue of a polynomial at a point over the residue point** `(α, β, γ, s, s, x, x, u)`:
it is the constant `jc` of the check `congJ`. -/
theorem res_spJ {α β γ s x u : ℕ} {W : ℕ → C7} (iW : ∀ k, ‖W k‖ ≤ 1)
    (c0 : ‖W 0 - (α : C7)‖ < 1) (c1 : ‖W 1 - (β : C7)‖ < 1) (c2 : ‖W 2 - (γ : C7)‖ < 1)
    (c3 : ‖W 3 - (s : C7)‖ < 1) (c4 : ‖W 4 - (s : C7)‖ < 1) (c5 : ‖W 5 - (x : C7)‖ < 1)
    (c6 : ‖W 6 - (x : C7)‖ < 1) (c7 : ‖W 7 - (u : C7)‖ < 1) {P : QPoly}
    (hP : intOK P = true) (hc : congJ α β γ s x u P = true) :
    ‖eval W P - ((jc α β γ s x u P : ℕ) : C7)‖ < 1 := by
  have hz : ∀ k, ‖W k - W k‖ < 1 := fun k => by
    rw [sub_self, norm_zero]
    exact zero_lt_one
  have iV := upd_int (upd_int (upd_int (upd_int (upd_int (upd_int (upd_int (upd_int iW 0
    (TPoint.norm_nat_le_one α)) 1 (TPoint.norm_nat_le_one β)) 2 (TPoint.norm_nat_le_one γ)) 3
    (TPoint.norm_nat_le_one s)) 4 (TPoint.norm_nat_le_one s)) 5 (TPoint.norm_nat_le_one x)) 6
    (TPoint.norm_nat_le_one x)) 7 (TPoint.norm_nat_le_one u)
  have dV := upd_cong (upd_cong (upd_cong (upd_cong (upd_cong (upd_cong (upd_cong (upd_cong hz 0
    c0) 1 c1) 2 c2) 3 c3) 4 c4) 5 c5) 6 c6) 7 c7
  have h1 := UCensus.norm_eval_sub_lt iW iV dV P hP
  have e0 := eval_spJ W α β γ s x u P
  rw [← e0] at h1
  unfold congJ at hc
  have h2 : ‖eval W (normalize (sub (spJ α β γ s x u P)
      (cA ((jc α β γ s x u P : ℕ) : ℚ))))‖ < 1 := Deriv7.norm_eval_small iW _ hc
  rw [eval_normalize, eval_sub, eval_cA, algebraMap_F, Rat.cast_natCast] at h2
  have e : eval W P - ((jc α β γ s x u P : ℕ) : C7) =
      (eval W P - eval W (spJ α β γ s x u P)) +
        (eval W (spJ α β γ s x u P) - ((jc α β γ s x u P : ℕ) : C7)) := by ring
  rw [e]
  exact FlatExtra.nlt_add h1 h2

/-! ## The Jacobian test -/

/-- The Jacobian test at a pair with a point. -/
theorem jac_ok {α β γ u : ℕ} (hd : (α, β, γ) ∈ dirs57) (hu : u < 7)
    (ho : (pairOut α β γ u).1 = 2) : jacO α β γ u (pairOut α β γ u) = true := by
  have h := jacChk_ok
  unfold jacChk at h
  have h1 : ((List.range 7).all fun u =>
      (pairOut α β γ u).1 != 2 || jacO α β γ u (pairOut α β γ u)) = true :=
    List.all_eq_true.mp h (α, β, γ) hd
  have h2 : ((pairOut α β γ u).1 != 2 || jacO α β γ u (pairOut α β γ u)) = true :=
    List.all_eq_true.mp h1 u (List.mem_range.mpr hu)
  rw [Bool.or_eq_true] at h2
  rcases h2 with h3 | h3
  · rw [ho] at h3
    exact absurd h3 (by decide)
  · exact h3

/-- The content of the Jacobian test: the equation `i` paired with `R′₄`, the residues of the
four divided differences, and the determinant. -/
theorem jac_facts {α β γ u : ℕ} {o : ℕ × ℕ × ℕ × ℕ} (h : jacO α β γ u o = true) :
    ∃ i, (i = 2 ∨ i = 3 ∨ i = 4) ∧ (sig0 o * o.2.2.1) % 7 = o.2.2.2 % 7 ∧
      congJ α β γ (sig0 o) o.2.1 u (Q3 i) = true ∧
      congJ α β γ (sig0 o) o.2.1 u (Q6 i) = true ∧
      congJ α β γ (sig0 o) o.2.1 u (Q3 4) = true ∧
      congJ α β γ (sig0 o) o.2.1 u (Q6 4) = true ∧
      detJ α β γ (sig0 o) o.2.1 u i % 7 ≠ 0 := by
  unfold jacO at h
  rw [Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true,
    Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨k0, k1⟩, k2⟩, k3⟩, k4⟩, k5⟩ := h
  have k0' := of_decide_eq_true k0
  have k5' := of_decide_eq_true k5
  by_cases hc : detJ α β γ (sig0 o) o.2.1 u 2 % 7 = 0
  · have e : pickJ α β γ (sig0 o) o.2.1 u = 3 := by
      unfold pickJ
      rw [if_pos hc]
    rw [e] at k1 k2 k5'
    exact ⟨3, Or.inr (Or.inl rfl), k0', k1, k2, k3, k4, k5'⟩
  · have e : pickJ α β γ (sig0 o) o.2.1 u = 2 := by
      unfold pickJ
      rw [if_neg hc]
    rw [e] at k1 k2 k5'
    exact ⟨2, Or.inl rfl, k0', k1, k2, k3, k4, k5'⟩

/-! ## Two small combinations with a unit determinant -/

set_option maxHeartbeats 1000000 in
/-- **Cramer's rule with strict inequalities.** If the determinant `q₃ r₆ − r₃ q₆` is a unit
(its residue is prime to `7`) and both combinations `a q₃ + b q₆`, `a r₃ + b r₆` are smaller
than `ρ`, then so are `a` and `b`. -/
theorem cramer_lt {a b q3 q6 r3 r6 : C7} {n3 n6 m3 m6 : ℕ} {ρ : ℝ}
    (c3 : ‖q3 - (n3 : C7)‖ < 1) (c6 : ‖q6 - (n6 : C7)‖ < 1) (e3 : ‖r3 - (m3 : C7)‖ < 1)
    (e6 : ‖r6 - (m6 : C7)‖ < 1) (hdet : (n3 * m6 + 6 * (m3 * n6)) % 7 ≠ 0)
    (h1 : ‖a * q3 + b * q6‖ < ρ) (h2 : ‖a * r3 + b * r6‖ < ρ) : ‖a‖ < ρ ∧ ‖b‖ < ρ := by
  have iq3 : ‖q3‖ ≤ 1 := Cen22.int_of_cong c3
  have iq6 : ‖q6‖ ≤ 1 := Cen22.int_of_cong c6
  have ir3 : ‖r3‖ ≤ 1 := Cen22.int_of_cong e3
  have ir6 : ‖r6‖ ≤ 1 := Cen22.int_of_cong e6
  have hnd : ¬ 7 ∣ n3 * m6 + 6 * (m3 * n6) := fun hdvd => hdet (Nat.mod_eq_zero_of_dvd hdvd)
  have uN : ‖((n3 * m6 + 6 * (m3 * n6) : ℕ) : C7)‖ = 1 :=
    C7.norm_natCast_eq_one ((Nat.Prime.coprime_iff_not_dvd Nat.prime_seven).mpr hnd)
  have hc : ((n3 * m6 + 6 * (m3 * n6) : ℕ) : C7) =
      (n3 : C7) * (m6 : C7) + 6 * ((m3 : C7) * (n6 : C7)) := by
    push_cast
    ring
  have i7 : ‖(7 : C7) * ((m3 : C7) * (n6 : C7))‖ < 1 :=
    lt_of_le_of_lt
      (FlatExtra.norm_seven_mul_le _
        (Cubic22.i_mul (TPoint.norm_nat_le_one m3) (TPoint.norm_nat_le_one n6))) (by norm_num)
  have t1 : ‖(q3 - (n3 : C7)) * r6‖ < 1 := lt_of_le_of_lt (Frob24.mul_small le_rfl ir6) c3
  have t2 : ‖(n3 : C7) * (r6 - (m6 : C7))‖ < 1 :=
    lt_of_le_of_lt (Frob24.small_mul (TPoint.norm_nat_le_one n3) le_rfl) e6
  have t3 : ‖(r3 - (m3 : C7)) * q6‖ < 1 := lt_of_le_of_lt (Frob24.mul_small le_rfl iq6) e3
  have t4 : ‖(m3 : C7) * (q6 - (n6 : C7))‖ < 1 :=
    lt_of_le_of_lt (Frob24.small_mul (TPoint.norm_nat_le_one m3) le_rfl) c6
  have ed : q3 * r6 - r3 * q6 - ((n3 * m6 + 6 * (m3 * n6) : ℕ) : C7) =
      (q3 - (n3 : C7)) * r6 + (n3 : C7) * (r6 - (m6 : C7)) -
        ((r3 - (m3 : C7)) * q6 + (m3 : C7) * (q6 - (n6 : C7))) -
        7 * ((m3 : C7) * (n6 : C7)) := by
    rw [hc]
    ring
  have hd1 : ‖q3 * r6 - r3 * q6 - ((n3 * m6 + 6 * (m3 * n6) : ℕ) : C7)‖ < 1 := by
    rw [ed]
    exact Frob24.lt_sub (Frob24.lt_sub (FlatExtra.nlt_add t1 t2) (FlatExtra.nlt_add t3 t4)) i7
  have ud : ‖q3 * r6 - r3 * q6‖ = 1 := Cen22.unit_of_cong uN hd1
  have ea : a * (q3 * r6 - r3 * q6) = r6 * (a * q3 + b * q6) - q6 * (a * r3 + b * r6) := by
    ring
  have eb : b * (q3 * r6 - r3 * q6) = q3 * (a * r3 + b * r6) - r3 * (a * q3 + b * q6) := by
    ring
  have na : ‖a * (q3 * r6 - r3 * q6)‖ < ρ := by
    rw [ea]
    exact Frob24.lt_sub (lt_of_le_of_lt (Frob24.small_mul ir6 le_rfl) h1)
      (lt_of_le_of_lt (Frob24.small_mul iq6 le_rfl) h2)
  have nb : ‖b * (q3 * r6 - r3 * q6)‖ < ρ := by
    rw [eb]
    exact Frob24.lt_sub (lt_of_le_of_lt (Frob24.small_mul iq3 le_rfl) h2)
      (lt_of_le_of_lt (Frob24.small_mul ir3 le_rfl) h1)
  rw [norm_mul, ud, mul_one] at na nb
  exact ⟨na, nb⟩

/-! ## A place and its residue point -/

namespace EqPl

variable {t p q g B τ X Y T S : C7}

/-- `σ = S/T ≡ σ₀` when `T ≡ T₀`, `S ≡ S₀` and `σ₀ T₀ ≡ S₀`. -/
theorem sig_cong (P : EqPl t p q g B τ X Y T S) (ht0 : t ≠ 0) {T0 S0 s0 : ℕ}
    (cT : ‖T - (T0 : C7)‖ < 1) (cS : ‖S - (S0 : C7)‖ < 1) (h : (s0 * T0) % 7 = S0 % 7) :
    ‖(X * Y - 1) / t - (s0 : C7)‖ < 1 := by
  have hk : ‖((s0 * T0 : ℕ) : C7) - (S0 : C7)‖ < 1 := nat_mod_cong h
  rw [Nat.cast_mul] at hk
  have e : T * ((X * Y - 1) / t - (s0 : C7)) =
      (S - (S0 : C7)) - ((s0 : C7) * (T0 : C7) - (S0 : C7)) - (T - (T0 : C7)) * (s0 : C7) := by
    linear_combination P.sig ht0
  have h1 : ‖T * ((X * Y - 1) / t - (s0 : C7))‖ < 1 := by
    rw [e]
    exact Frob24.lt_sub (Frob24.lt_sub cS hk)
      (lt_of_le_of_lt (Frob24.mul_small le_rfl (TPoint.norm_nat_le_one s0)) cT)
  rw [norm_mul, P.uT, one_mul] at h1
  exact h1

end EqPl

section Place

variable {t p q g B C X Y τ : C7}

set_option maxHeartbeats 1000000 in
/-- **A place of a pair with a point**: its data (`EqPl`) and its residue point. -/
theorem place_point {α β γ u : ℕ} (hd : (α, β, γ) ∈ dirs57) (hu : u < 7)
    (ho : (pairOut α β γ u).1 = 2) (ht0 : t ≠ 0) (ht : ‖t‖ < 1) (hα : ‖p - (α : C7)‖ < 1)
    (hβ : ‖q - (β : C7)‖ < 1) (hγ : ‖g - (γ : C7)‖ < 1) (hC : τ * C = 1) (hτ : ‖τ‖ < 1)
    (hB : ‖τ * B - (u : C7)‖ < 1) (hX : ‖X‖ = 1) (hX1 : ‖1 + X‖ = 1) (hY : ‖Y‖ = 1)
    (hΨ : ∀ j ∈ [2, 3, 4], Psi (t * p) (1 + t * q) (t * g) B C X Y j = 0)
    (hlow : ‖t‖ ≤ ‖hessDet (t * p) (1 + t * q) (t * g) X Y‖)
    (hup : ‖hessDet (t * p) (1 + t * q) (t * g) X Y‖ < 1) :
    ∃ T S : C7, EqPl t p q g B τ X Y T S ∧ ‖X - ((pairOut α β γ u).2.1 : C7)‖ < 1 ∧
      ‖T - ((pairOut α β γ u).2.2.1 : C7)‖ < 1 ∧ ‖S - ((pairOut α β γ u).2.2.2 : C7)‖ < 1 := by
  have ip : ‖p‖ ≤ 1 := Cen22.int_of_cong hα
  have iq : ‖q‖ ≤ 1 := Cen22.int_of_cong hβ
  have ig : ‖g‖ ≤ 1 := Cen22.int_of_cong hγ
  have iB : ‖τ * B‖ ≤ 1 := Cen22.int_of_cong hB
  obtain ⟨hsoft, T, S, hTD, hSD, iT, iS, hG, hR⟩ :=
    mid_reduced ht0 ht ip iq ig hC hτ iB hX hX1 hY hΨ hlow hup
  obtain ⟨T1, S1, hTD1, hSD1, uT1, iS1, need⟩ :=
    mid_row hd hu ht0 ht hα hβ hγ hC hτ hB hX hX1 hY hΨ hlow hup
  have hD0 : hessDet (t * p) (1 + t * q) (t * g) X Y ≠ 0 := by
    intro h0
    rw [h0, norm_zero] at hlow
    exact ht0 (norm_le_zero_iff.mp hlow)
  have eT : T1 = T := mul_right_cancel₀ hD0 (hTD1.trans hTD.symm)
  have eS : S1 = S := mul_right_cancel₀ hD0 (hSD1.trans hSD.symm)
  rw [eT] at uT1 need
  rw [eS] at need
  obtain ⟨c6, c4, c3⟩ := need_point ho need
  exact ⟨T, S, ⟨hX, hY, hTD, hSD, uT1, iS, hG, hsoft, hR⟩, c6, c4, c3⟩

end Place

/-! ## Uniqueness -/

set_option maxHeartbeats 1000000 in
/-- **Two places at equal depth over one residue point coincide**, when the Jacobian test
holds at the residue point `o = (2, x₀, T₀, S₀)`. -/
theorem point_unique {α β γ u : ℕ} {o : ℕ × ℕ × ℕ × ℕ} (hJ : jacO α β γ u o = true)
    {t p q g B C τ X Y T S X' Y' T' S' : C7} (ht0 : t ≠ 0) (ht : ‖t‖ < 1)
    (hα : ‖p - (α : C7)‖ < 1) (hβ : ‖q - (β : C7)‖ < 1) (hγ : ‖g - (γ : C7)‖ < 1)
    (hC : τ * C = 1) (hτ : ‖τ‖ < 1) (hB : ‖τ * B - (u : C7)‖ < 1)
    (P : EqPl t p q g B τ X Y T S) (P' : EqPl t p q g B τ X' Y' T' S')
    (hΨ : ∀ j ∈ [2, 3, 4], Psi (t * p) (1 + t * q) (t * g) B C X Y j = 0)
    (hΨ' : ∀ j ∈ [2, 3, 4], Psi (t * p) (1 + t * q) (t * g) B C X' Y' j = 0)
    (cX : ‖X - (o.2.1 : C7)‖ < 1) (cT : ‖T - (o.2.2.1 : C7)‖ < 1)
    (cS : ‖S - (o.2.2.2 : C7)‖ < 1) (cX' : ‖X' - (o.2.1 : C7)‖ < 1)
    (cT' : ‖T' - (o.2.2.1 : C7)‖ < 1) (cS' : ‖S' - (o.2.2.2 : C7)‖ < 1) :
    X = X' ∧ Y = Y' := by
  obtain ⟨i, hi, k0, k1, k2, k3, k4, k5⟩ := jac_facts hJ
  unfold detJ at k5
  have hmem : i ∈ [2, 3, 4] := by
    rcases hi with rfl | rfl | rfl <;> simp
  have ip : ‖p‖ ≤ 1 := Cen22.int_of_cong hα
  have iq : ‖q‖ ≤ 1 := Cen22.int_of_cong hβ
  have ig : ‖g‖ ≤ 1 := Cen22.int_of_cong hγ
  have iB : ‖τ * B‖ ≤ 1 := Cen22.int_of_cong hB
  have cσ : ‖(X * Y - 1) / t - (sig0 o : C7)‖ < 1 := P.sig_cong ht0 cT cS k0
  have cσ' : ‖(X' * Y' - 1) / t - (sig0 o : C7)‖ < 1 := P'.sig_cong ht0 cT' cS' k0
  have hXi : ‖X⁻¹‖ ≤ 1 := le_of_eq (by rw [norm_inv, P.hX, inv_one])
  -- the point with both places, over the residue point
  obtain ⟨W, hW⟩ : ∃ W : ℕ → C7,
      W = ptK p q g ((X * Y - 1) / t) ((X' * Y' - 1) / t) X' X (τ * B) τ X⁻¹ := ⟨_, rfl⟩
  have iW : ∀ k, ‖W k‖ ≤ 1 := by
    rw [hW]
    exact ptK_int ip iq ig (P.isig ht0) (P'.isig ht0) P'.hX.le P.hX.le iB hτ.le hXi
  have w0 : ‖W 0 - (α : C7)‖ < 1 := by
    rw [hW]
    exact hα
  have w1 : ‖W 1 - (β : C7)‖ < 1 := by
    rw [hW]
    exact hβ
  have w2 : ‖W 2 - (γ : C7)‖ < 1 := by
    rw [hW]
    exact hγ
  have w3 : ‖W 3 - (sig0 o : C7)‖ < 1 := by
    rw [hW]
    exact cσ
  have w4 : ‖W 4 - (sig0 o : C7)‖ < 1 := by
    rw [hW]
    exact cσ'
  have w5 : ‖W 5 - (o.2.1 : C7)‖ < 1 := by
    rw [hW]
    exact cX'
  have w6 : ‖W 6 - (o.2.1 : C7)‖ < 1 := by
    rw [hW]
    exact cX
  have w7 : ‖W 7 - (u : C7)‖ < 1 := by
    rw [hW]
    exact hB
  -- the residues of the four divided differences
  obtain ⟨-, i3, i6, -, -, -⟩ := dd_facts hi
  obtain ⟨-, j3, j6, -, -, -⟩ := dd_facts (j := 4) (Or.inr (Or.inr rfl))
  have r3 := res_spJ iW w0 w1 w2 w3 w4 w5 w6 w7 i3 k1
  have r6 := res_spJ iW w0 w1 w2 w3 w4 w5 w6 w7 i6 k2
  have s3 := res_spJ iW w0 w1 w2 w3 w4 w5 w6 w7 j3 k3
  have s6 := res_spJ iW w0 w1 w2 w3 w4 w5 w6 w7 j6 k4
  -- the two differences vanish
  have key : X - X' = 0 ∧ (X * Y - 1) / t - (X' * Y' - 1) / t = 0 := by
    by_contra hne
    have hρ : 0 < max ‖X - X'‖ ‖(X * Y - 1) / t - (X' * Y' - 1) / t‖ := by
      by_contra h0
      have h1 : max ‖X - X'‖ ‖(X * Y - 1) / t - (X' * Y' - 1) / t‖ ≤ 0 := not_lt.mp h0
      have hx : ‖X - X'‖ ≤ 0 := (le_max_left _ _).trans h1
      have hs : ‖(X * Y - 1) / t - (X' * Y' - 1) / t‖ ≤ 0 := (le_max_right _ _).trans h1
      exact hne ⟨norm_le_zero_iff.mp hx, norm_le_zero_iff.mp hs⟩
    have L1 := two_lin hi ht0 ht ip iq ig hC hτ iB P P' (hΨ i hmem) (hΨ' i hmem) hρ
      (le_max_left _ _) (le_max_right _ _)
    have L4 := two_lin (j := 4) (Or.inr (Or.inr rfl)) ht0 ht ip iq ig hC hτ iB P P'
      (hΨ 4 (by simp)) (hΨ' 4 (by simp)) hρ (le_max_left _ _) (le_max_right _ _)
    rw [← hW] at L1 L4
    obtain ⟨na, nb⟩ := cramer_lt r3 r6 s3 s6 k5 L1 L4
    exact lt_irrefl _ (max_lt nb na)
  obtain ⟨kX, kσ⟩ := key
  have eX : X = X' := sub_eq_zero.mp kX
  have eσ : (X * Y - 1) / t = (X' * Y' - 1) / t := sub_eq_zero.mp kσ
  refine ⟨eX, ?_⟩
  have h : (X * Y - 1) / t * t = X * Y - 1 := div_mul_cancel₀ _ ht0
  have hσ' : (X' * Y' - 1) / t * t = X' * Y' - 1 := div_mul_cancel₀ _ ht0
  rw [eσ, hσ'] at h
  exact mul_left_cancel₀ (Val7.ne_zero_of_unit P.hX) (by linear_combination -h - Y' * eX)

set_option maxHeartbeats 1000000 in
/-- **Uniqueness at the `108` isolated points of the entry table.** For a pair of directions
with a point, one matrix and one shift, there is at most one place with `Ψ₂ = Ψ₃ = Ψ₄ = 0`,
`X`, `1 + X`, `Y` units and `‖t‖ ≤ ‖D‖ < 1`. -/
theorem entry_unique {α β γ u : ℕ} (hd : (α, β, γ) ∈ dirs57) (hu : u < 7)
    (ho : (pairOut α β γ u).1 = 2) {t p q g B C τ X Y X' Y' : C7} (ht0 : t ≠ 0) (ht : ‖t‖ < 1)
    (hα : ‖p - (α : C7)‖ < 1) (hβ : ‖q - (β : C7)‖ < 1) (hγ : ‖g - (γ : C7)‖ < 1)
    (hC : τ * C = 1) (hτ : ‖τ‖ < 1) (hB : ‖τ * B - (u : C7)‖ < 1) (hX : ‖X‖ = 1)
    (hX1 : ‖1 + X‖ = 1) (hY : ‖Y‖ = 1)
    (hΨ : ∀ j ∈ [2, 3, 4], Psi (t * p) (1 + t * q) (t * g) B C X Y j = 0)
    (hlow : ‖t‖ ≤ ‖hessDet (t * p) (1 + t * q) (t * g) X Y‖)
    (hup : ‖hessDet (t * p) (1 + t * q) (t * g) X Y‖ < 1) (hX' : ‖X'‖ = 1)
    (hX1' : ‖1 + X'‖ = 1) (hY' : ‖Y'‖ = 1)
    (hΨ' : ∀ j ∈ [2, 3, 4], Psi (t * p) (1 + t * q) (t * g) B C X' Y' j = 0)
    (hlow' : ‖t‖ ≤ ‖hessDet (t * p) (1 + t * q) (t * g) X' Y'‖)
    (hup' : ‖hessDet (t * p) (1 + t * q) (t * g) X' Y'‖ < 1) : X = X' ∧ Y = Y' := by
  obtain ⟨T, S, P, cX, cT, cS⟩ :=
    place_point hd hu ho ht0 ht hα hβ hγ hC hτ hB hX hX1 hY hΨ hlow hup
  obtain ⟨T', S', P', cX', cT', cS'⟩ :=
    place_point hd hu ho ht0 ht hα hβ hγ hC hτ hB hX' hX1' hY' hΨ' hlow' hup'
  exact point_unique (jac_ok hd hu ho) ht0 ht hα hβ hγ hC hτ hB P P' hΨ hΨ' cX cT cS cX' cT'
    cS'

end NahmDR.Ent24
