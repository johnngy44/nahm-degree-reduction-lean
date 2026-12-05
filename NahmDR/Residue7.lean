import NahmDR.FPoly
import NahmDR.QPolyEval

/-!
# Reduction modulo seven

Let `X ∈ ℝ` be an algebraic integer and `P ∈ ℚ[X]` a polynomial with `7`-integral coefficients
and `P(X) = 0`. Then the reduction `μ̄ ∈ 𝔽₇[X]` of the minimal polynomial `μ ∈ ℤ[X]` of `X` divides
the reduction `P̄` (`minpoly_map_dvd`): `μ` is monic, so `μ ∣ P` holds over the ring `ℚ ∩ ℤ₇`
(`S7`), and then modulo seven. Since `[ℚ(X) : ℚ] = deg μ = deg μ̄`, a common divisor bound for the
reductions of the equations bounds the field degree (`finrank_le_of_checkPs`). This is the
elementary form of the count of Section 7.2 of the paper: it needs neither places nor
completions of `K`.

The polynomials are given as `QPoly` term lists in the variables `z₁ z₂ X p₃ p₄ p₅` (the family
parameters are `p₃, p₄, p₅`). `spec f v Q` is the one-variable polynomial obtained by applying
`f` to the coefficients and substituting `v`; `redQ` computes its reduction modulo seven as an
`FP` list.
-/

namespace NahmDR

namespace Residue7

open Polynomial FPoly

/-! ## The ring `ℚ ∩ ℤ₇` and its residue map -/

/-- The `7`-integral rationals. -/
noncomputable def S7 : Subring ℚ := (PadicInt.subring 7).comap (Rat.castHom ℚ_[7])

theorem mem_S7 {q : ℚ} : q ∈ S7 ↔ ‖(q : ℚ_[7])‖ ≤ 1 := Iff.rfl

theorem mem_S7_of_den {q : ℚ} (h : ¬ 7 ∣ q.den) : q ∈ S7 :=
  mem_S7.mpr (Padic.norm_rat_le_one h)

/-- The inclusion `ℚ ∩ ℤ₇ → ℤ₇`. -/
noncomputable def toZ7 : S7 →+* ℤ_[7] where
  toFun q := ⟨((q : ℚ) : ℚ_[7]), mem_S7.mp q.2⟩
  map_one' := PadicInt.ext (by simp)
  map_mul' x y := PadicInt.ext (by simp)
  map_zero' := PadicInt.ext (by simp)
  map_add' x y := PadicInt.ext (by simp)

/-- Reduction `ℚ ∩ ℤ₇ → 𝔽₇`. -/
noncomputable def res7 : S7 →+* ZMod 7 := PadicInt.toZMod.comp toZ7

/-- The computable residue `num · den⁻¹` of a rational. -/
def red (q : ℚ) : ZMod 7 := (q.num : ZMod 7) * (q.den : ZMod 7)⁻¹

theorem res7_mk (q : ℚ) (hq : q ∈ S7) (h7 : ¬ 7 ∣ q.den) : res7 ⟨q, hq⟩ = red q := by
  have hS : (⟨q, hq⟩ : S7) * (q.den : S7) = (q.num : S7) :=
    Subtype.ext (by simp [Rat.mul_den_eq_num])
  have h1 := congrArg res7 hS
  rw [map_mul, map_natCast, map_intCast] at h1
  have hd : (q.den : ZMod 7) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]
    exact h7
  rw [red, eq_mul_inv_iff_mul_eq₀ hd]
  exact h1

open Classical in
/-- A rational as an element of `S7` (`0` if it is not `7`-integral). -/
noncomputable def lift7 (q : ℚ) : S7 := if h : q ∈ S7 then ⟨q, h⟩ else 0

theorem lift7_val {q : ℚ} (h : q ∈ S7) : ((lift7 q : S7) : ℚ) = q := by
  rw [lift7, dif_pos h]

theorem res7_lift7 {q : ℚ} (h7 : ¬ 7 ∣ q.den) : res7 (lift7 q) = red q := by
  rw [lift7, dif_pos (mem_S7_of_den h7)]
  exact res7_mk q _ h7

/-! ## One-variable specializations of term lists -/

section Spec

variable {R S : Type*} [CommRing R] [CommRing S]

/-- `∏ᵢ v(i + k)^{eₖ}` for the exponent list `m = [e₀, e₁, …]`. -/
def monF (v : ℕ → R) : ℕ → Mon → R
  | _, [] => 1
  | i, e :: es => v i ^ e * monF v (i + 1) es

/-- `∑ C (f c) · ∏ v(i)^{mᵢ}` over the terms `(m, c)` of `Q`. -/
noncomputable def spec (f : ℚ → R) (v : ℕ → R[X]) : QPoly → R[X]
  | [] => 0
  | t :: Q => C (f t.2) * monF v 0 t.1 + spec f v Q

/-- The substitution `z₁ = z₂ = 0`, variable `2 ↦ X`, variables `3, 4, 5 ↦ p₃, p₄, p₅`. -/
noncomputable def ptT (p3 p4 p5 : R) (i : ℕ) : R[X] :=
  if i = 2 then X else if i = 3 then C p3 else if i = 4 then C p4 else if i = 5 then C p5 else 0

theorem map_monF (ψ : R →+* S) (v : ℕ → R[X]) (i : ℕ) (m : Mon) :
    (monF v i m).map ψ = monF (fun k => (v k).map ψ) i m := by
  induction m generalizing i with
  | nil => simp [monF]
  | cons e es ih => simp only [monF, Polynomial.map_mul, Polynomial.map_pow, ih]

theorem map_spec (ψ : R →+* S) (f : ℚ → R) (v : ℕ → R[X]) (Q : QPoly) :
    (spec f v Q).map ψ = spec (fun c => ψ (f c)) (fun k => (v k).map ψ) Q := by
  induction Q with
  | nil => simp [spec]
  | cons t Q ih =>
    simp only [spec, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C, map_monF, ih]

theorem map_ptT (ψ : R →+* S) (p3 p4 p5 : R) (k : ℕ) :
    (ptT p3 p4 p5 k).map ψ = ptT (ψ p3) (ψ p4) (ψ p5) k := by
  simp only [ptT]
  split_ifs <;> simp

theorem spec_congr (f g : ℚ → R) (v : ℕ → R[X]) (Q : QPoly) (h : ∀ t ∈ Q, f t.2 = g t.2) :
    spec f v Q = spec g v Q := by
  induction Q with
  | nil => rfl
  | cons t Q ih =>
    simp only [spec]
    rw [h t (List.mem_cons.mpr (Or.inl rfl)),
      ih fun t' ht' => h t' (List.mem_cons.mpr (Or.inr ht'))]

end Spec

theorem aeval_monF (Xv : ℝ) (v : ℕ → ℚ[X]) (i : ℕ) (m : Mon) :
    aeval Xv (monF v i m) = QPoly.evalMonAux (fun k => aeval Xv (v k)) i m := by
  induction m generalizing i with
  | nil => simp [monF, QPoly.evalMonAux]
  | cons e es ih => simp only [monF, QPoly.evalMonAux, map_mul, map_pow, ih]

theorem aeval_spec (Xv : ℝ) (v : ℕ → ℚ[X]) (Q : QPoly) :
    aeval Xv (spec id v Q) = QPoly.eval (fun k => aeval Xv (v k)) Q := by
  induction Q with
  | nil => simp [spec]
  | cons t Q ih =>
    obtain ⟨m, c⟩ := t
    simp only [spec, map_add, map_mul, aeval_C, aeval_monF, ih, QPoly.eval_cons, QPoly.evalMon,
      id]

/-! ## The computable reduction -/

/-- `ptT` over `𝔽₇`, as `FP` lists. -/
def ptFP (p3 p4 p5 : ZMod 7) (i : ℕ) : FP :=
  if i = 2 then [0, 1] else if i = 3 then [p3] else if i = 4 then [p4] else if i = 5 then [p5]
    else []

def monFP (v : ℕ → FP) : ℕ → Mon → FP
  | _, [] => [1]
  | i, e :: es => fmul (fpow (v i) e) (monFP v (i + 1) es)

/-- The reduction modulo seven of `spec id (ptT p₃ p₄ p₅) Q`, for residues `p₃, p₄, p₅`. -/
def redQ (p3 p4 p5 : ZMod 7) : QPoly → FP
  | [] => []
  | t :: Q => fadd (fsmul (red t.2) (monFP (ptFP p3 p4 p5) 0 t.1)) (redQ p3 p4 p5 Q)

theorem toPoly_monFP (v : ℕ → FP) (i : ℕ) (m : Mon) :
    toPoly (monFP v i m) = monF (fun k => toPoly (v k)) i m := by
  induction m generalizing i with
  | nil => simp [monFP, monF]
  | cons e es ih => simp only [monFP, monF, toPoly_fmul, toPoly_fpow, ih]

theorem toPoly_ptFP (p3 p4 p5 : ZMod 7) (k : ℕ) : toPoly (ptFP p3 p4 p5 k) = ptT p3 p4 p5 k := by
  simp only [ptFP, ptT]
  split_ifs <;> simp

theorem toPoly_redQ (p3 p4 p5 : ZMod 7) (Q : QPoly) :
    toPoly (redQ p3 p4 p5 Q) = spec red (ptT p3 p4 p5) Q := by
  induction Q with
  | nil => simp [redQ, spec]
  | cons t Q ih =>
    simp only [redQ, spec, toPoly_fadd, toPoly_fsmul, toPoly_monFP, toPoly_ptFP, ih]

/-! ## The minimal polynomial modulo seven -/

/-- **Reduction of the minimal polynomial.** If `X` is an algebraic integer and a root of
`spec id (ptT p₃ p₄ p₅) Q`, where the coefficients of `Q` and `p₃, p₄, p₅` are `7`-integral, then
`μ̄ ∣ Q̄`. -/
theorem minpoly_map_dvd (Xv : ℝ) (hint : IsIntegral ℤ Xv) (Q : QPoly)
    (hQ : ∀ t ∈ Q, ¬ 7 ∣ t.2.den) (p3 p4 p5 : ℚ) (h3 : ¬ 7 ∣ p3.den) (h4 : ¬ 7 ∣ p4.den)
    (h5 : ¬ 7 ∣ p5.den) (hroot : aeval Xv (spec id (ptT p3 p4 p5) Q) = 0) :
    (minpoly ℤ Xv).map (Int.castRingHom (ZMod 7)) ∣
      toPoly (redQ (red p3) (red p4) (red p5) Q) := by
  have hmon : (minpoly ℤ Xv).Monic := minpoly.monic hint
  let s3 : S7 := ⟨p3, mem_S7_of_den h3⟩
  let s4 : S7 := ⟨p4, mem_S7_of_den h4⟩
  let s5 : S7 := ⟨p5, mem_S7_of_den h5⟩
  have hPS : (spec lift7 (ptT s3 s4 s5) Q).map S7.subtype = spec id (ptT p3 p4 p5) Q := by
    rw [map_spec]
    simp only [map_ptT]
    exact spec_congr _ _ _ Q fun t ht => lift7_val (mem_S7_of_den (hQ t ht))
  have hmin : minpoly ℚ Xv = (minpoly ℤ Xv).map (Int.castRingHom ℚ) := by
    rw [minpoly.isIntegrallyClosed_eq_field_fractions' ℚ hint, algebraMap_int_eq]
  have hdvdS : (minpoly ℤ Xv).map (Int.castRingHom S7) ∣ spec lift7 (ptT s3 s4 s5) Q := by
    rw [← Polynomial.map_dvd_map S7.subtype (fun a b hab => Subtype.ext hab)
        (hmon.map (Int.castRingHom S7)), hPS, Polynomial.map_map,
      RingHom.ext_int (S7.subtype.comp (Int.castRingHom S7)) (Int.castRingHom ℚ), ← hmin]
    exact minpoly.dvd ℚ Xv hroot
  have h7 := Polynomial.map_dvd res7 hdvdS
  rw [Polynomial.map_map, RingHom.ext_int (res7.comp (Int.castRingHom S7))
    (Int.castRingHom (ZMod 7)), map_spec] at h7
  simp only [map_ptT] at h7
  have hr3 : res7 s3 = red p3 := res7_mk p3 _ h3
  have hr4 : res7 s4 = red p4 := res7_mk p4 _ h4
  have hr5 : res7 s5 = red p5 := res7_mk p5 _ h5
  rw [hr3, hr4, hr5] at h7
  rw [toPoly_redQ, spec_congr red (fun c => res7 (lift7 c)) _ Q
    fun t ht => (res7_lift7 (hQ t ht)).symm]
  exact h7

/-! ## The count -/

section Count

theorem isIntegral_of_rel (Xv : ℝ) (k M : ℕ) (hk : 1 ≤ k) (hrel : Xv ^ k * (Xv + 1) ^ M = 1) :
    IsIntegral ℤ Xv ∧ aeval Xv (X ^ k * (X + 1) ^ M - 1 : ℤ[X]) = 0 := by
  have hm1 : (X + 1 : ℤ[X]).Monic := by simpa using monic_X_add_C (1 : ℤ)
  have hd1 : (X + 1 : ℤ[X]).natDegree = 1 := by simpa using natDegree_X_add_C (1 : ℤ)
  have hmon : (X ^ k * (X + 1) ^ M : ℤ[X]).Monic := (monic_X_pow k).mul (hm1.pow M)
  have hdeg : (X ^ k * (X + 1) ^ M : ℤ[X]).natDegree = k + M := by
    rw [(monic_X_pow k).natDegree_mul (hm1.pow M), natDegree_X_pow, hm1.natDegree_pow, hd1,
      mul_one]
  have hmonf : (X ^ k * (X + 1) ^ M - 1 : ℤ[X]).Monic :=
    hmon.sub_of_left (by
      rw [degree_one]
      exact natDegree_pos_iff_degree_pos.mp (by rw [hdeg]; omega))
  have haeval : aeval Xv (X ^ k * (X + 1) ^ M - 1 : ℤ[X]) = 0 := by
    simp [hrel]
  exact ⟨⟨_, hmonf, by rw [← aeval_def]; exact haeval⟩, haeval⟩

/-- `μ̄` is coprime to `X` and `X + 1` when `X^k (X + 1)^M = 1` (`k, M ≥ 1`). -/
theorem coprime_of_rel (Xv : ℝ) (k M : ℕ) (hk : 1 ≤ k) (hM : 1 ≤ M)
    (hrel : Xv ^ k * (Xv + 1) ^ M = 1) :
    IsCoprime ((minpoly ℤ Xv).map (Int.castRingHom (ZMod 7))) X ∧
      IsCoprime ((minpoly ℤ Xv).map (Int.castRingHom (ZMod 7))) (X + 1) := by
  obtain ⟨hint, haeval⟩ := isIntegral_of_rel Xv k M hk hrel
  have hdvd := minpoly.isIntegrallyClosed_dvd hint haeval
  have hdvd7 := Polynomial.map_dvd (Int.castRingHom (ZMod 7)) hdvd
  have hf7 : (X ^ k * (X + 1) ^ M - 1 : ℤ[X]).map (Int.castRingHom (ZMod 7)) =
      X ^ k * (X + 1) ^ M - 1 := by simp
  rw [hf7] at hdvd7
  obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  obtain ⟨M', rfl⟩ : ∃ M', M = M' + 1 := ⟨M - 1, by omega⟩
  have c1 : IsCoprime (X : (ZMod 7)[X]) (X ^ (k' + 1) * (X + 1) ^ (M' + 1) - 1) :=
    ⟨X ^ k' * (X + 1) ^ (M' + 1), -1, by ring⟩
  have c2 : IsCoprime (X + 1 : (ZMod 7)[X]) (X ^ (k' + 1) * (X + 1) ^ (M' + 1) - 1) :=
    ⟨X ^ (k' + 1) * (X + 1) ^ M', -1, by ring⟩
  exact ⟨(c1.of_isCoprime_of_dvd_right hdvd7).symm, (c2.of_isCoprime_of_dvd_right hdvd7).symm⟩

open scoped IntermediateField in
/-- **The count.** If `X^k (X + 1)^M = 1` (`k, M ≥ 1`), the certificate for `Ps` checks with bound
`n`, and `μ̄` divides every member of `Ps`, then `[ℚ(X) : ℚ] ≤ n`. -/
theorem finrank_le_of_checkPs (Xv : ℝ) (k M : ℕ) (hk : 1 ≤ k) (hM : 1 ≤ M)
    (hrel : Xv ^ k * (Xv + 1) ^ M = 1) (Ps : List FP) (n : ℕ) (hc : checkPs Ps n = true)
    (hP : IsIntegral ℤ Xv →
      ∀ P ∈ Ps, (minpoly ℤ Xv).map (Int.castRingHom (ZMod 7)) ∣ toPoly P) :
    FiniteDimensional ℚ ℚ⟮Xv⟯ ∧ Module.finrank ℚ ℚ⟮Xv⟯ ≤ n := by
  have hint := (isIntegral_of_rel Xv k M hk hrel).1
  have hintQ : IsIntegral ℚ Xv := hint.tower_top
  have hcop := coprime_of_rel Xv k M hk hM hrel
  refine ⟨IntermediateField.adjoin.finiteDimensional hintQ, ?_⟩
  rw [IntermediateField.adjoin.finrank hintQ,
    minpoly.isIntegrallyClosed_eq_field_fractions' ℚ hint, (minpoly.monic hint).natDegree_map,
    ← (minpoly.monic hint).natDegree_map (Int.castRingHom (ZMod 7))]
  exact natDegree_le_of_checkPs hc (hP hint) hcop.1 hcop.2

end Count

end Residue7

end NahmDR
