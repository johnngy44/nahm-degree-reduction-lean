import NahmDR.Con24CBase
import NahmDR.Con24R2Data
import NahmDR.Ent24Deep

/-!
# The chart `R2` is empty

"A complete classification of modular Nahm sums of rank two" (arXiv:2611.12868), Lemma 15.4 (gap) and
Proposition 15.5 ("the chart `R2` is empty"). An `R2` place (`PlS`) has `‖t‖ < ‖D‖ < 1`.

* Write `t = Dτ` (`‖τ‖ < 1`). The matrix is `(D(τα), 1 + D(τβ); 1 + D(τβ), D(τγ))` with
  `D = D · 1`, so the leading forms of the conic chart (`conic_lead` with `t := D`, `δ := 1`) give
  `‖h^{3j} Ψⱼ − D^{2j} Hⱼ(h; τα, τβ, τγ; B, C; 1)‖ ≤ ‖D‖^{2j+1}`.
* Modulo `7`, `Hⱼ(h; τα, τβ, τγ; B, C; 1)` is the literal `sHⱼ` at `δ = 1`, `α = β = γ = 0`:
  `Ψ₂ = Ψ₃ = Ψ₄ = 0` give `P₂(h̄) = P₃(h̄) = P₄(h̄) = 0`, the census (`Con24R2Defs.lean`) gives
  `P₁(h̄) ≠ 0`, so `‖Ψ₁‖ = ‖D‖²`, and `Ψ₁ = D³ r` gives `v(D) = −v(r) ∈ ℤ`.
* `v(σ) = v(D)` and one Nahm equation `U = W^{7^K}` (`U = (1 − σ/y)^m`) give `v(U − 1) = v(D)`,
  `0 < v(D) < K`; by the seventh-power ladder `v(U − 1) = 7^j v(W − 1) + K − j` is not an
  integer (`gap`; this uses that the valuation of `W − 1` has a denominator at most `41`).
-/

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option synthInstance.maxHeartbeats 200000

open NahmDR.Strassmann NahmDR.Branch7 NahmDR.Gauss7 NahmDR.Calc NahmDR.QPoly NahmDR.Univ
  NahmDR.Deriv7 NahmDR.Cen22 NahmDR.Cusp24 NahmDR.FPoly NahmDR.Res22

namespace NahmDR.Con24

namespace R2

/-! ## Lemma 15.4: the gap -/

/-- **Lemma 15.4 (gap).** If `W^{7^K} = U` (`K ≥ 1`) for a unit `W`, `U ≠ 1`, `v(U − 1) < K`, and
`n · v(W − 1) ∈ ℤ` for some `1 ≤ n ≤ 41`, then `v(U − 1)` is not an integer. -/
theorem gap {W U : C7} {K : ℕ} (hK : 1 ≤ K) (uW : ‖W‖ = 1) (e : W ^ 7 ^ K = U)
    (hU0 : U - 1 ≠ 0) (hU1 : ‖U - 1‖ < 1) (hUK : Val7.val (U - 1) < (K : ℝ))
    (hden : W - 1 ≠ 0 →
      ∃ n : ℕ, 1 ≤ n ∧ n ≤ 41 ∧ ∃ N : ℤ, (n : ℝ) * Val7.val (W - 1) = (N : ℝ)) (z : ℤ) :
    Val7.val (U - 1) ≠ (z : ℝ) := by
  intro hz
  have h0 : W - 1 ≠ 0 := by
    intro h
    have hW : W = 1 := sub_eq_zero.mp h
    rw [hW, one_pow] at e
    exact hU0 (by rw [← e, sub_self])
  have h1 : ‖W - 1‖ < 1 := Val7.pu_of_pow (le_of_eq uW) K (by rw [e]; exact hU1)
  have hθ : 0 < Val7.val (W - 1) := (Val7.val_pos h0).mpr h1
  obtain ⟨n, hn1, hn41, N, hN⟩ := hden h0
  have hn0 : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by
    have hNpos : (0 : ℝ) < (N : ℝ) := by
      rw [← hN]
      exact mul_pos hn0 hθ
    have h' : (0 : ℤ) < N := by exact_mod_cast hNpos
    have h'' : (1 : ℤ) ≤ N := by omega
    exact_mod_cast h''
  have hn41' : (n : ℝ) ≤ 41 := by exact_mod_cast hn41
  have h41 : (1 : ℝ) ≤ 41 * Val7.val (W - 1) := by
    have := mul_le_mul_of_nonneg_right hn41' hθ.le
    linarith
  by_cases htie : ∃ i : ℕ, (7 : ℝ) ^ i * Val7.val (W - 1) = 1 / 6
  · obtain ⟨i, hi⟩ := htie
    rcases Nat.eq_zero_or_pos i with hi0 | hipos
    · -- `v(W − 1) = 1/6`: then `v(U − 1) ≥ K + 1/6`
      subst hi0
      rw [pow_zero, one_mul] at hi
      obtain ⟨c, rfl⟩ : ∃ c : ℕ, K = c + 1 := ⟨K - 1, by omega⟩
      have ht := Val7.pow7_tie' h0 h1 hi
      have e7 : W ^ 7 ^ (c + 1) = (W ^ 7) ^ 7 ^ c := by rw [pow_succ' 7 c, pow_mul]
      rw [e7] at e
      by_cases hP : W ^ 7 - 1 = 0
      · have h7 : W ^ 7 = 1 := sub_eq_zero.mp hP
        rw [h7, one_pow] at e
        exact hU0 (by rw [← e, sub_self])
      · have hge : 7 / 6 ≤ Val7.val (W ^ 7 - 1) := ht.val_ge hP
        have hl : 1 / 6 < Val7.val (W ^ 7 - 1) := by linarith
        have hs : ‖W ^ 7 - 1‖ < 1 := (Val7.val_pos hP).mp (by linarith)
        obtain ⟨-, -, sv⟩ := Val7.pow7_iter_high hP hs hl c
        rw [e] at sv
        push_cast at hUK
        linarith
    · -- `v(W − 1) = 1/(6 · 7^i)` with `i ≥ 1`: the denominator is at least `42`
      obtain ⟨c, rfl⟩ : ∃ c : ℕ, i = c + 1 := ⟨i - 1, by omega⟩
      have h7 : (1 : ℝ) ≤ (7 : ℝ) ^ c := one_le_pow₀ (by norm_num)
      rw [pow_succ] at hi
      have e' : (n : ℝ) = 6 * ((7 : ℝ) ^ c * 7) * (N : ℝ) := by
        linear_combination (6 * ((7 : ℝ) ^ c * 7)) * hN - (6 * (n : ℝ)) * hi
      have hprod : (1 : ℝ) * 1 ≤ (7 : ℝ) ^ c * (N : ℝ) :=
        mul_le_mul h7 hN1 (by norm_num) (by linarith)
      have hge : (42 : ℝ) ≤ (n : ℝ) := by
        rw [e']
        linarith
      linarith
  · have hnt : ∀ i : ℕ, (7 : ℝ) ^ i * Val7.val (W - 1) ≠ 1 / 6 := fun i h => htie ⟨i, h⟩
    obtain ⟨j, hlow, hhigh⟩ := Val7.exists_cross hθ hnt
    by_cases hjK : j ≤ K
    · obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hjK
      obtain ⟨-, sv⟩ := Val7.pow7_iter h0 h1 j hlow hhigh d
      rw [← hd, e] at sv
      rcases Nat.eq_zero_or_pos j with hj0 | hjpos
      · -- `v(W − 1) > 1/6`: `v(U − 1) = v(W − 1) + K > K`
        subst hj0
        rw [pow_zero, one_mul] at hhigh sv
        have hKd : (K : ℝ) = (d : ℝ) := by
          rw [hd]
          simp
        linarith
      · obtain ⟨c, rfl⟩ : ∃ c : ℕ, j = c + 1 := ⟨j - 1, by omega⟩
        have hc : (7 : ℝ) ^ c * Val7.val (W - 1) < 1 / 6 := hlow c (Nat.lt_succ_self c)
        have e7 : (7 : ℝ) ^ (c + 1) * Val7.val (W - 1) =
            7 * ((7 : ℝ) ^ c * Val7.val (W - 1)) := by ring
        -- `7^{c+1} v(W − 1) = z − d` is an integer in `(1/6, 7/6)`, so it is `1`
        have hint : (7 : ℝ) ^ (c + 1) * Val7.val (W - 1) = ((z - (d : ℤ) : ℤ) : ℝ) := by
          push_cast
          linarith
        have hlt : ((z - (d : ℤ) : ℤ) : ℝ) < 7 / 6 := by
          rw [← hint, e7]
          linarith
        have hgt : (1 / 6 : ℝ) < ((z - (d : ℤ) : ℤ) : ℝ) := by
          rw [← hint]
          exact hhigh
        have hz1 : z - (d : ℤ) = 1 := by
          have a1 : z - (d : ℤ) < 2 := by
            have : ((z - (d : ℤ) : ℤ) : ℝ) < 2 := by linarith
            exact_mod_cast this
          have a2 : 0 < z - (d : ℤ) := by
            have : (0 : ℝ) < ((z - (d : ℤ) : ℤ) : ℝ) := by linarith
            exact_mod_cast this
          omega
        have hint' : (7 : ℝ) ^ (c + 1) * Val7.val (W - 1) = 1 := by
          rw [hint, hz1, Int.cast_one]
        have hvU : Val7.val (U - 1) = 1 + (d : ℝ) := by rw [sv, hint']
        -- `v(U − 1) < K` forces `c ≥ 1`, and then `n = 7^{c+1} N ≥ 49`
        have hc1 : 1 ≤ c := by
          by_contra hc0
          have hc0' : c = 0 := by omega
          have hK' : (K : ℝ) = 1 + (d : ℝ) := by
            rw [hd, hc0']
            simp
          linarith
        have en : (n : ℝ) = (7 : ℝ) ^ (c + 1) * (N : ℝ) := by
          linear_combination (-(n : ℝ)) * hint' + (7 : ℝ) ^ (c + 1) * hN
        have h49 : (49 : ℝ) ≤ (7 : ℝ) ^ (c + 1) := by
          have h2 : (7 : ℝ) ^ 2 ≤ (7 : ℝ) ^ (c + 1) := pow_le_pow_right₀ (by norm_num) (by omega)
          have h3 : (7 : ℝ) ^ 2 = 49 := by norm_num
          linarith
        have hge : (49 : ℝ) ≤ (n : ℝ) := by
          rw [en]
          calc (49 : ℝ) = 49 * 1 := by ring
            _ ≤ (7 : ℝ) ^ (c + 1) * (N : ℝ) :=
              mul_le_mul h49 hN1 (by norm_num) (by positivity)
        linarith
    · -- below the crossing: `v(U − 1) = 7^K v(W − 1) < 1/6`, but `7 v(W − 1) ≥ 7/41`
      have hKj : K < j := not_le.mp hjK
      obtain ⟨-, sv⟩ := Val7.pow7_below h0 h1 j hlow (le_of_lt hKj)
      rw [e] at sv
      have hlowK := hlow K hKj
      have h7K : (7 : ℝ) ≤ (7 : ℝ) ^ K := by
        calc (7 : ℝ) = 7 ^ 1 := (pow_one 7).symm
          _ ≤ 7 ^ K := pow_le_pow_right₀ (by norm_num) hK
      have h7θ : 7 * Val7.val (W - 1) ≤ (7 : ℝ) ^ K * Val7.val (W - 1) :=
        mul_le_mul_of_nonneg_right h7K hθ.le
      linarith

/-! ## Literals -/

section Gen

variable {R S : Type*} [CommRing R] [CommRing S]

theorem map_evN2 (f : R →+* S) (h d a b g B C r : R) : ∀ M : Nest2,
    f (evN2 h d a b g B C r M) = evN2 (f h) (f d) (f a) (f b) (f g) (f B) (f C) (f r) M
  | [] => by simp [evN2]
  | N :: M => by
    simp only [evN2, map_add, map_mul, map_evN f h a b g B C r, map_evN2 f h d a b g B C r M]

end Gen

theorem ev_r2P (ξ : k7) (B C : ZMod 7) : ∀ M : Nest2,
    (toPoly (r2P B C M)).eval₂ φ7 ξ = evN2 ξ 1 0 0 0 (φ7 B) (φ7 C) 0 M
  | [] => by simp [r2P, evN2]
  | N :: M => by
    have e : r2P B C (N :: M) = fadd (fpC B C 0 (dirC 0 0 0 N)) (r2P B C M) := rfl
    rw [e, ev_fadd, ev_fpC, ev_r2P ξ B C M, map_zero]
    simp only [evN2, one_mul]

/-- **The `R2` census.** At a common root `ξ ≠ 0, −1` of `P₂, P₃, P₄` over `k₇`, `P₁(ξ) ≠ 0`. -/
theorem census_r2 {B0 C0 : ℕ} (hB : B0 < 7) (hC : C0 < 7) {ξ : k7} (hξ : ξ ≠ 0)
    (hξ1 : ξ + 1 ≠ 0)
    (z2 : evN2 ξ 1 0 0 0 (φ7 (B0 : ZMod 7)) (φ7 (C0 : ZMod 7)) 0 (parseN2 sH2) = 0)
    (z3 : evN2 ξ 1 0 0 0 (φ7 (B0 : ZMod 7)) (φ7 (C0 : ZMod 7)) 0 (parseN2 sH3) = 0)
    (z4 : evN2 ξ 1 0 0 0 (φ7 (B0 : ZMod 7)) (φ7 (C0 : ZMod 7)) 0 (parseN2 sH4) = 0) :
    evN2 ξ 1 0 0 0 (φ7 (B0 : ZMod 7)) (φ7 (C0 : ZMod 7)) 0 (parseN2 sH1) ≠ 0 := by
  have he : r2Entry (B0 : ZMod 7) (C0 : ZMod 7) = true := by
    have hok := r2OK_ok
    unfold r2OK at hok
    have h1 := List.all_eq_true.mp hok B0 (List.mem_range.mpr hB)
    exact List.all_eq_true.mp h1 C0 (List.mem_range.mpr hC)
  unfold r2Entry at he
  simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at he
  obtain ⟨hc, hb⟩ := he
  have hP : ∀ P ∈ [r2P (B0 : ZMod 7) (C0 : ZMod 7) (parseN2 sH2),
      r2P (B0 : ZMod 7) (C0 : ZMod 7) (parseN2 sH3),
      r2P (B0 : ZMod 7) (C0 : ZMod 7) (parseN2 sH4)], (toPoly P).eval₂ φ7 ξ = 0 := by
    intro P hP
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hP
    rcases hP with hP | hP | hP
    · rw [hP, ev_r2P]
      exact z2
    · rw [hP, ev_r2P]
      exact z3
    · rw [hP, ev_r2P]
      exact z4
  have hL0 : (toPoly [1]).eval₂ φ7 ξ ≠ 0 := by
    rw [ev_const, map_one]
    exact one_ne_zero
  have hroot := cert_root hc hP hξ hξ1 hL0
  rw [← ev_r2P]
  rcases hb with h1 | h2
  · exact absurd hroot (const_ne (cert_ne hc).1 h1 ξ)
  · exact bez_ne h2 hroot

theorem norm_eval_small7 {w : ℕ → C7} (hw : ∀ i, ‖w i‖ ≤ 1) (p : QPoly)
    (hp : smallOK p = true) : ‖eval w p‖ ≤ 7⁻¹ := by
  have h70 : (0 : ℝ) ≤ 7⁻¹ := by norm_num
  refine Top5.norm_eval_le_of_terms (M := 7⁻¹) h70 p fun t ht => ?_
  have h1 : (decide (¬ 7 ∣ t.2.den) && decide ((7 : ℤ) ∣ t.2.num)) = true :=
    List.all_eq_true.mp hp t ht
  rw [Bool.and_eq_true] at h1
  have hc := norm_coeff_le_seventh (of_decide_eq_true h1.1) (of_decide_eq_true h1.2)
  have hm : ‖evalMon w t.1‖ ≤ 1 := norm_evalMonAux_le_one hw t.1 0
  calc ‖algebraMap ℚ C7 t.2‖ * ‖evalMon w t.1‖ ≤ 7⁻¹ * 1 :=
        mul_le_mul hc hm (norm_nonneg _) h70
    _ = 7⁻¹ := mul_one _

theorem eval_ofNest2 (v : ℕ → C7) : ∀ M : Nest2,
    eval v (ofNest2 M) = evN2 (v 0) (v 18) (v 3) (v 4) (v 5) (v 6) (v 7) (v 19) M
  | [] => by simp [ofNest2, evN2]
  | N :: M => by
    simp only [ofNest2, evN2, eval_add, eval_mul, eval_ofNest, zdel, eval_xC', eval_ofNest2 v M]

/-- At `ρ = 0`, `H₁ − ρh³δ³` is `H₁`. -/
theorem eval_hQof {v : ℕ → C7} (h19 : v 19 = 0) (j : ℕ) (H : QPoly) :
    eval v (hQof j H) = eval v H := by
  by_cases hj : j = 1
  · rw [hQof, if_pos hj, eval_sub, eval_mul, eval_xC', h19, zero_mul, sub_zero]
  · rw [hQof, if_neg hj]

theorem ptH6 (h hi α β γ B C δ : C7) : ptH h hi α β γ B C δ 6 = B := by simp [ptH]

theorem ptH7 (h hi α β γ B C δ : C7) : ptH h hi α β γ B C δ 7 = C := by simp [ptH]

theorem ptH19 (h hi α β γ B C δ : C7) : ptH h hi α β γ B C δ 19 = 0 := by simp [ptH]

theorem ptH26 (h hi α β γ B C δ : C7) : ptH h hi α β γ B C δ 26 = hi := by simp [ptH]

/-! ## Places of the chart `R2` -/

/-- An `R2` place: the matrix `(tα, 1 + tβ; 1 + tβ, tγ)` with `‖t‖ < 1`, integral `α, β, γ`,
shifts congruent to `B₀, C₀`, units `X`, `1 + X`, `‖t‖ < ‖D‖ < 1`, and `Ψ₂ = Ψ₃ = Ψ₄ = 0`. -/
structure PlS (B0 C0 : ℕ) (t α β γ B C X Y : C7) : Prop where
  ht0 : t ≠ 0
  ht : ‖t‖ < 1
  iα : ‖α‖ ≤ 1
  iβ : ‖β‖ ≤ 1
  iγ : ‖γ‖ ≤ 1
  cB : ‖B - (B0 : C7)‖ < 1
  cC : ‖C - (C0 : C7)‖ < 1
  hX : ‖X‖ = 1
  hX1 : ‖1 + X‖ = 1
  hD0 : hessDet (t * α) (1 + t * β) (t * γ) X Y ≠ 0
  hDt : ‖t‖ < ‖hessDet (t * α) (1 + t * β) (t * γ) X Y‖
  hD1 : ‖hessDet (t * α) (1 + t * β) (t * γ) X Y‖ < 1
  e2 : Psi (t * α) (1 + t * β) (t * γ) B C X Y 2 = 0
  e3 : Psi (t * α) (1 + t * β) (t * γ) B C X Y 3 = 0
  e4 : Psi (t * α) (1 + t * β) (t * γ) B C X Y 4 = 0

namespace PlS

variable {B0 C0 : ℕ} {t α β γ B C X Y : C7}

theorem iB (P : PlS B0 C0 t α β γ B C X Y) : ‖B‖ ≤ 1 := int_of_cong P.cB

theorem iC (P : PlS B0 C0 t α β γ B C X Y) : ‖C‖ ≤ 1 := int_of_cong P.cC

theorem tα (P : PlS B0 C0 t α β γ B C X Y) : ‖t * α‖ < 1 := by
  rw [mul_comm]
  exact nlt_mul P.iα P.ht

/-- `h = tα + X` is a unit. -/
theorem hh (P : PlS B0 C0 t α β γ B C X Y) : ‖t * α + X‖ = 1 := by
  have e : t * α + X - X = t * α := by ring
  rw [← P.hX]
  exact UCensus.norm_eq_of_sub_lt (by rw [e, P.hX]; exact P.tα)

/-- `h + 1` is a unit. -/
theorem hh1 (P : PlS B0 C0 t α β γ B C X Y) : ‖t * α + X + 1‖ = 1 := by
  have e : t * α + X + 1 - (1 + X) = t * α := by ring
  rw [← P.hX1]
  exact UCensus.norm_eq_of_sub_lt (by rw [e, P.hX1]; exact P.tα)

theorem h0 (P : PlS B0 C0 t α β γ B C X Y) : t * α + X ≠ 0 := by
  intro e
  have h := P.hh
  rw [e, norm_zero] at h
  exact zero_ne_one h

/-- `hY ≡ 1`. -/
theorem hYh (P : PlS B0 C0 t α β γ B C X Y) : ‖(t * α + X) * Y - 1‖ < 1 := by
  have e : (t * α + X) * Y - 1 = hessDet (t * α) (1 + t * β) (t * γ) X Y +
      t * (β + β + t * β ^ 2 - γ * (t * α + X)) := by
    unfold hessDet
    ring
  rw [e]
  have i1 : ‖t * (β + β + t * β ^ 2 - γ * (t * α + X))‖ ≤ ‖t‖ :=
    nmul_r (Cubic22.i_sub (Cubic22.i_add (Cubic22.i_add P.iβ P.iβ)
      (Cubic22.i_mul P.ht.le (Cubic22.i_pow P.iβ 2))) (Cubic22.i_mul P.iγ P.hh.le))
  refine lt_of_le_of_lt (Excl7.ultra_add_le (le_max_left _ ‖t‖) (i1.trans (le_max_right _ _)))
    (max_lt P.hD1 P.ht)

theorem hY (P : PlS B0 C0 t α β γ B C X Y) : ‖Y‖ = 1 := by
  have h1 : ‖(t * α + X) * Y - 1‖ < ‖(1 : C7)‖ := by
    rw [norm_one]
    exact P.hYh
  have h2 := UCensus.norm_eq_of_sub_lt h1
  rw [norm_one, norm_mul, P.hh, one_mul] at h2
  exact h2

theorem hY1 (P : PlS B0 C0 t α β γ B C X Y) : ‖1 + Y‖ = 1 := by
  have e : (t * α + X) * (1 + Y) - (t * α + X + 1) = (t * α + X) * Y - 1 := by ring
  have h1 : ‖(t * α + X) * (1 + Y) - (t * α + X + 1)‖ < ‖t * α + X + 1‖ := by
    rw [e, P.hh1]
    exact P.hYh
  have h2 := UCensus.norm_eq_of_sub_lt h1
  rw [P.hh1, norm_mul, P.hh, one_mul] at h2
  exact h2

/-- `‖XY − 1‖ = ‖D‖` (`v(σ) = v(D)`). -/
theorem hXY (P : PlS B0 C0 t α β γ B C X Y) :
    ‖X * Y - 1‖ = ‖hessDet (t * α) (1 + t * β) (t * γ) X Y‖ := by
  have e : X * Y - 1 - hessDet (t * α) (1 + t * β) (t * γ) X Y =
      -(t * (t * α * γ + α * Y + γ * X - (β + β) - t * β ^ 2)) := by
    unfold hessDet
    ring
  refine UCensus.norm_eq_of_sub_lt ?_
  rw [e, norm_neg]
  have i1 : ‖t * (t * α * γ + α * Y + γ * X - (β + β) - t * β ^ 2)‖ ≤ ‖t‖ :=
    nmul_r (Cubic22.i_sub (Cubic22.i_sub (Cubic22.i_add (Cubic22.i_add
      (Cubic22.i_mul (Cubic22.i_mul P.ht.le P.iα) P.iγ) (Cubic22.i_mul P.iα P.hY.le))
      (Cubic22.i_mul P.iγ P.hX.le)) (Cubic22.i_add P.iβ P.iβ))
      (Cubic22.i_mul P.ht.le (Cubic22.i_pow P.iβ 2)))
  exact lt_of_le_of_lt i1 P.hDt

end PlS

/-! ## Proposition 15.5 -/

/-- **The chart `R2` is empty** (Proposition 15.5). An `R2` place with `λ₁ = r ∈ ℚ`,
`‖t‖ = 7^{-K}` and one Nahm equation `(1 − x)^m = x^{ea} y^{eb}` (`ea = tαm`, `eb = (1 + tβ)m`,
`m` prime to `7`, `X = x/(1 − x)`, `Y = y/(1 − y)`), where the valuations of the units
`x^{N₁} y^{N₂} − 1` have denominators at most `41`, does not exist. The checks of the literals
`sH₁, …, sH₄` are hypotheses; they are proved in `Con24L2D12.lean`, `Con24LD3.lean` and
`Con24LD4.lean`. -/
theorem excluded {B0 C0 : ℕ} {t α β γ B C X Y : C7} (hB0 : B0 < 7) (hC0 : C0 < 7)
    (k1 : chk2With 1 (hP 1) sH1 = true) (k2 : chk2With 2 (hP 2) sH2 = true)
    (k3 : chk2With 3 (hP 3) sH3 = true) (k4 : chk2With 4 (hP 4) sH4 = true)
    (P : PlS B0 C0 t α β γ B C X Y) {r : ℚ}
    (hr : lam (t * α) (1 + t * β) (t * γ) B C X Y 1 = (r : C7)) {K : ℕ}
    (htK : ‖t‖ = (7⁻¹ : ℝ) ^ K) {x y : C7} (hXx : X * (1 - x) = x) (hYy : Y * (1 - y) = y)
    {m : ℕ} (hm : Nat.Coprime 7 m) {ea eb : ℤ} (hea : t * α * (m : C7) = (ea : C7))
    (heb : (1 + t * β) * (m : C7) = (eb : C7)) (E1 : (1 - x) ^ m = x ^ ea * y ^ eb)
    (hden : ∀ N1 N2 : ℤ, x ^ N1 * y ^ N2 - 1 ≠ 0 →
      ∃ n : ℕ, 1 ≤ n ∧ n ≤ 41 ∧ ∃ N : ℤ,
        (n : ℝ) * Val7.val (x ^ N1 * y ^ N2 - 1) = (N : ℝ)) :
    False := by
  -- the determinant and the scale `τ = t/D`
  obtain ⟨D, hDd⟩ : ∃ D : C7, D = hessDet (t * α) (1 + t * β) (t * γ) X Y := ⟨_, rfl⟩
  have hD0 : D ≠ 0 := by
    rw [hDd]
    exact P.hD0
  have hDt : ‖t‖ < ‖D‖ := by
    rw [hDd]
    exact P.hDt
  have hD1 : ‖D‖ < 1 := by
    rw [hDd]
    exact P.hD1
  have nD0 : 0 < ‖D‖ := norm_pos_iff.mpr hD0
  obtain ⟨τ, hτ⟩ : ∃ τ : C7, τ = t / D := ⟨_, rfl⟩
  have eτ : D * τ = t := by
    rw [hτ, mul_comm]
    exact div_mul_cancel₀ t hD0
  have nτ : ‖τ‖ < 1 := by
    rw [hτ, norm_div]
    exact (div_lt_one nD0).mpr hDt
  have eD : ∀ z : C7, D * (τ * z) = t * z := fun z => by rw [← mul_assoc, eτ]
  have nτα : ‖τ * α‖ < 1 := by
    rw [mul_comm]
    exact nlt_mul P.iα nτ
  have nτβ : ‖τ * β‖ < 1 := by
    rw [mul_comm]
    exact nlt_mul P.iβ nτ
  have nτγ : ‖τ * γ‖ < 1 := by
    rw [mul_comm]
    exact nlt_mul P.iγ nτ
  -- the point `h`
  obtain ⟨h, hhd⟩ : ∃ h : C7, h = t * α + X := ⟨_, rfl⟩
  have hh : ‖h‖ = 1 := by
    rw [hhd]
    exact P.hh
  have hh1 : ‖h + 1‖ = 1 := by
    rw [hhd]
    exact P.hh1
  have h0 : h ≠ 0 := by
    rw [hhd]
    exact P.h0
  have nhi : ‖h⁻¹‖ = 1 := by rw [norm_inv, hh, inv_one]
  -- the leading forms
  have lead : ∀ j ∈ [1, 2, 3, 4], ‖h ^ (3 * j) * Psi (t * α) (1 + t * β) (t * γ) B C X Y j -
      D ^ (2 * j) * eval (ptH h h⁻¹ (τ * α) (τ * β) (τ * γ) B C 1) (hP j)‖ ≤
        ‖D‖ ^ (2 * j + 1) := by
    intro j hj
    have hh' : ‖D * (τ * α) + X‖ = 1 := by
      rw [eD α, ← hhd]
      exact hh
    have hDe : hessDet (D * (τ * α)) (1 + D * (τ * β)) (D * (τ * γ)) X Y = D * 1 := by
      rw [eD α, eD β, eD γ, mul_one, hDd]
    have hDe0 : hessDet (D * (τ * α)) (1 + D * (τ * β)) (D * (τ * γ)) X Y ≠ 0 := by
      rw [hDe, mul_one]
      exact hD0
    have L := conic_lead hj hD1.le nτα.le nτβ.le nτγ.le P.iB P.iC hh' (le_of_eq norm_one) hDe
      hDe0
    rw [eD α, eD β, eD γ, ← hhd] at L
    exact L
  -- the literals at the point `(h; τα, τβ, τγ; B, C; 1)`
  have iv : ∀ i, ‖ptH h h⁻¹ (τ * α) (τ * β) (τ * γ) B C 1 i‖ ≤ 1 :=
    ptH_le hh.le nτα.le nτβ.le nτγ.le P.iB P.iC (le_of_eq norm_one) nhi.le
  have hv0 : ptH h h⁻¹ (τ * α) (τ * β) (τ * γ) B C 1 0 *
      ptH h h⁻¹ (τ * α) (τ * β) (τ * γ) B C 1 26 = 1 := by
    rw [ph0, ptH26]
    exact mul_inv_cancel₀ h0
  have litb : ∀ (j : ℕ) (s : String), chk2With j (hP j) s = true →
      ‖eval (ptH h h⁻¹ (τ * α) (τ * β) (τ * γ) B C 1) (hP j) -
        evN2 h 1 (τ * α) (τ * β) (τ * γ) B C 0 (parseN2 s)‖ ≤ 7⁻¹ := by
    intro j s hc
    have h4 := norm_eval_small7 iv _ hc
    rw [eval_normalize, eval_sub, eval_padC, eval_padC, UProd.eval_cancelXW _ hv0,
      eval_hQof (ptH19 h h⁻¹ (τ * α) (τ * β) (τ * γ) B C 1), eval_ofNest2, ph0, ph3, ph4, ph5,
      ptH6, ptH7, ph18, ptH19] at h4
    exact h4
  -- residues of the literals
  have resΛ : ∀ s : String, ∃ z : O7,
      (z : C7) = evN2 h 1 (τ * α) (τ * β) (τ * γ) B C 0 (parseN2 s) ∧
        res z = evN2 (res (oc h hh.le)) 1 0 0 0 (φ7 (B0 : ZMod 7)) (φ7 (C0 : ZMod 7)) 0
          (parseN2 s) := by
    intro s
    refine ⟨evN2 (oc h hh.le) 1 (oc (τ * α) nτα.le) (oc (τ * β) nτβ.le) (oc (τ * γ) nτγ.le)
      (oc B P.iB) (oc C P.iC) 0 (parseN2 s), ?_, ?_⟩
    · have e := map_evN2 O7.subtype (oc h hh.le) 1 (oc (τ * α) nτα.le) (oc (τ * β) nτβ.le)
        (oc (τ * γ) nτγ.le) (oc B P.iB) (oc C P.iC) 0 (parseN2 s)
      simpa only [sub_apply, coe_oc, map_one, map_zero, OneMemClass.coe_one,
        ZeroMemClass.coe_zero] using e
    · rw [map_evN2 res, map_one, map_zero,
        res_small (z := oc (τ * α) nτα.le) (by rw [coe_oc]; exact nτα),
        res_small (z := oc (τ * β) nτβ.le) (by rw [coe_oc]; exact nτβ),
        res_small (z := oc (τ * γ) nτγ.le) (by rw [coe_oc]; exact nτγ),
        res_of_cong (z := oc B P.iB) (by rw [coe_oc]; exact P.cB),
        res_of_cong (z := oc C P.iC) (by rw [coe_oc]; exact P.cC)]
  -- `H̄₂ = H̄₃ = H̄₄ = 0`
  have zj : ∀ j ∈ [2, 3, 4], ∀ s : String, chk2With j (hP j) s = true →
      evN2 (res (oc h hh.le)) 1 0 0 0 (φ7 (B0 : ZMod 7)) (φ7 (C0 : ZMod 7)) 0 (parseN2 s) =
        0 := by
    intro j hj s hc
    have hj' : j ∈ [1, 2, 3, 4] := by
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hj ⊢
      omega
    have L := lead j hj'
    have hPsi : Psi (t * α) (1 + t * β) (t * γ) B C X Y j = 0 := by
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hj
      rcases hj with rfl | rfl | rfl
      · exact P.e2
      · exact P.e3
      · exact P.e4
    rw [hPsi, mul_zero, zero_sub, norm_neg, norm_mul, norm_pow, pow_succ] at L
    have hK : ‖eval (ptH h h⁻¹ (τ * α) (τ * β) (τ * γ) B C 1) (hP j)‖ ≤ ‖D‖ :=
      le_of_mul_le_mul_left L (pow_pos nD0 _)
    have hΛ : ‖evN2 h 1 (τ * α) (τ * β) (τ * γ) B C 0 (parseN2 s)‖ < 1 := by
      have e : evN2 h 1 (τ * α) (τ * β) (τ * γ) B C 0 (parseN2 s) =
          eval (ptH h h⁻¹ (τ * α) (τ * β) (τ * γ) B C 1) (hP j) +
            -(eval (ptH h h⁻¹ (τ * α) (τ * β) (τ * γ) B C 1) (hP j) -
              evN2 h 1 (τ * α) (τ * β) (τ * γ) B C 0 (parseN2 s)) := by ring
      rw [e]
      refine lt_of_le_of_lt (Excl7.ultra_add_le (hK.trans (le_max_left _ (7⁻¹ : ℝ)))
        ?_) (max_lt hD1 (by norm_num))
      rw [norm_neg]
      exact (litb j s hc).trans (le_max_right _ _)
    obtain ⟨z, hz, hrz⟩ := resΛ s
    rw [← hrz]
    exact res_small (by rw [hz]; exact hΛ)
  -- the census: `P₁(h̄) ≠ 0`
  have hξ0 : res (oc h hh.le) ≠ 0 := res_unit hh
  have hξ1 : res (oc h hh.le) + 1 ≠ 0 := by
    have hu := res_unit (z := oc (h + 1) hh1.le) hh1
    have e' : oc (h + 1) hh1.le = oc h hh.le + 1 := oc_ext rfl
    rw [e', map_add, map_one] at hu
    exact hu
  have nz1 := census_r2 hB0 hC0 hξ0 hξ1 (zj 2 (by simp) sH2 k2) (zj 3 (by simp) sH3 k3)
    (zj 4 (by simp) sH4 k4)
  obtain ⟨z1, hz1, hrz1⟩ := resΛ sH1
  have nΛ1 : ‖evN2 h 1 (τ * α) (τ * β) (τ * γ) B C 0 (parseN2 sH1)‖ = 1 := by
    rw [← hz1]
    exact res_ne_zero.mp (by rw [hrz1]; exact nz1)
  have nK1 : ‖eval (ptH h h⁻¹ (τ * α) (τ * β) (τ * γ) B C 1) (hP 1)‖ = 1 := by
    rw [← nΛ1]
    exact UCensus.norm_eq_of_sub_lt (by rw [nΛ1]; exact lt_of_le_of_lt (litb 1 sH1 k1) (by norm_num))
  -- `‖Ψ₁‖ = ‖D‖²`
  have L1 := lead 1 (by simp)
  have nDK : ‖D ^ (2 * 1) * eval (ptH h h⁻¹ (τ * α) (τ * β) (τ * γ) B C 1) (hP 1)‖ =
      ‖D‖ ^ (2 * 1) := by
    rw [norm_mul, norm_pow, nK1, mul_one]
  have hlt3 : ‖D‖ ^ (2 * 1 + 1) < ‖D‖ ^ (2 * 1) :=
    pow_lt_pow_right_of_lt_one₀ nD0 hD1 (by norm_num)
  have nΨ : ‖h ^ (3 * 1) * Psi (t * α) (1 + t * β) (t * γ) B C X Y 1‖ = ‖D‖ ^ (2 * 1) := by
    rw [← nDK]
    exact UCensus.norm_eq_of_sub_lt (by rw [nDK]; exact lt_of_le_of_lt L1 hlt3)
  rw [norm_mul, norm_pow, hh, one_pow, one_mul] at nΨ
  -- `Ψ₁ = D³ r`, so `‖r‖ ‖D‖ = 1`
  have hΨ : Psi (t * α) (1 + t * β) (t * γ) B C X Y 1 = D ^ (3 * 1) * (r : C7) := by
    unfold Psi
    rw [← hDd, hr]
  rw [hΨ, norm_mul, norm_pow] at nΨ
  have hrD : ‖(r : C7)‖ * ‖D‖ = 1 := by
    have e : ‖D‖ ^ 2 * (‖(r : C7)‖ * ‖D‖) = ‖D‖ ^ 2 * 1 := by
      calc ‖D‖ ^ 2 * (‖(r : C7)‖ * ‖D‖) = ‖D‖ ^ (3 * 1) * ‖(r : C7)‖ := by ring
        _ = ‖D‖ ^ (2 * 1) := nΨ
        _ = ‖D‖ ^ 2 * 1 := by ring
    exact mul_left_cancel₀ (pow_pos nD0 2).ne' e
  have hr0 : r ≠ 0 := by
    intro h0'
    rw [h0', Rat.cast_zero, norm_zero, zero_mul] at hrD
    exact zero_ne_one hrD
  have nDr : ‖D‖ = ‖((r : C7))⁻¹‖ := by
    rw [norm_inv]
    exact eq_inv_of_mul_eq_one_right hrD
  -- the Nahm equation: `x, 1 − x, y, 1 − y` are units
  have h1X : (1 + X) * (1 - x) = 1 := by linear_combination hXx
  have h1Y : (1 + Y) * (1 - y) = 1 := by linear_combination hYy
  have u1x : ‖1 - x‖ = 1 := by
    have e := congrArg norm h1X
    rw [norm_mul, P.hX1, one_mul, norm_one] at e
    exact e
  have u1y : ‖1 - y‖ = 1 := by
    have e := congrArg norm h1Y
    rw [norm_mul, P.hY1, one_mul, norm_one] at e
    exact e
  have ux : ‖x‖ = 1 := by
    have e := congrArg norm hXx
    rw [norm_mul, P.hX, u1x, mul_one] at e
    exact e.symm
  have uy : ‖y‖ = 1 := by
    have e := congrArg norm hYy
    rw [norm_mul, P.hY, u1y, mul_one] at e
    exact e.symm
  have hy0 : y ≠ 0 := Val7.ne_zero_of_unit uy
  -- `‖σ‖ = ‖D‖`
  have hsXY : x + y - 1 = (X * Y - 1) * ((1 - x) * (1 - y)) := by
    linear_combination (-(Y * (1 - y))) * hXx - x * hYy
  have u11 : ‖(1 - x) * (1 - y)‖ = 1 := by rw [norm_mul, u1x, u1y, one_mul]
  have nσ : ‖x + y - 1‖ = ‖D‖ := by
    rw [hsXY, norm_mul, u11, mul_one, P.hXY, ← hDd]
  have hσ1 : ‖x + y - 1‖ < 1 := by
    rw [nσ]
    exact hD1
  -- the exponents
  have hK1 : 1 ≤ K := by
    by_contra hK0
    have hK0' : K = 0 := by omega
    rw [hK0', pow_zero] at htK
    have h1 := P.ht
    rw [htK] at h1
    exact lt_irrefl _ h1
  have um : ‖(m : C7)‖ = 1 := C7.norm_natCast_eq_one hm
  have nα : ‖(ea : C7)‖ ≤ (7⁻¹ : ℝ) ^ K := by
    rw [← hea, ← htK]
    exact Frob24.mul_small (Frob24.mul_small le_rfl P.iα) um.le
  obtain ⟨A, hA⟩ := BPDeep.int_div nα
  have hβC : ((eb - (m : ℤ) : ℤ) : C7) = t * β * (m : C7) := by
    rw [Int.cast_sub, Int.cast_natCast, ← heb]
    ring
  have nβ : ‖((eb - (m : ℤ) : ℤ) : C7)‖ ≤ (7⁻¹ : ℝ) ^ K := by
    rw [hβC, ← htK]
    exact Frob24.mul_small (Frob24.mul_small le_rfl P.iβ) um.le
  obtain ⟨Bi, hBi⟩ := BPDeep.int_div nβ
  have e1 := BPDeep.W1_pow hy0 E1 hA hBi
  have hU : ‖(1 - (x + y - 1) / y) ^ m - 1‖ = ‖D‖ := (BPDeep.norm_U hm hσ1 uy).trans nσ
  have uW : ‖x ^ A * y ^ Bi‖ = 1 := by
    rw [norm_mul, Frob24.unit_zpow ux A, Frob24.unit_zpow uy Bi, one_mul]
  -- the gap
  have hU0 : (1 - (x + y - 1) / y) ^ m - 1 ≠ 0 := by
    intro h0'
    rw [h0', norm_zero] at hU
    exact nD0.ne hU
  have hUK : Val7.val ((1 - (x + y - 1) / y) ^ m - 1) < (K : ℝ) := by
    have h7 : (7 : C7) ^ K ≠ 0 := Val7.seven_pow_ne_zero K
    rw [← Val7.val_seven_pow K]
    refine (Val7.val_lt_val hU0 h7).mpr ?_
    rw [hU, Val7.norm_seven_pow, ← htK]
    exact hDt
  have hvz := gap hK1 uW e1 hU0 (by rw [hU]; exact hD1) hUK (hden A Bi)
  -- `v(D) = −v(r)` is an integer
  obtain ⟨n, hn⟩ := Val7.val_rat hr0
  have hvD : Val7.val ((1 - (x + y - 1) / y) ^ m - 1) = ((-n : ℤ) : ℝ) := by
    rw [Val7.val_eq_of_norm_eq (hU.trans nDr), Val7.val_inv, hn, Int.cast_neg]
  exact hvz (-n) hvD

end R2

end NahmDR.Con24
