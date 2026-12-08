import NahmDR.Mix14Cen
import NahmDR.Mix14DU
import NahmDR.Mix14Chk
import NahmDR.Mix14F1
import NahmDR.Mix14F2
import NahmDR.Mix14F3

/-!
# The mixed repeated-centre fibres (Proposition 14.15)

"A complete classification of modular Nahm sums of rank two" (arXiv:2611.12868), Section 14.9,
Proposition 14.15. On the repeated-root residue `(a, b, d) ≡ (4, 6, 4)` with the shift residues
`(B, C) ≡ (1, 1), (2, 2), (6, 6)` (the entries `mixEnts`), four places at the rational centre
(with `Ψ₁ = rD³`, `r` integral, and `Ψ₂ = 0`) and one determinant-unit place over the quadratic
census point (with `Ψ₂ = Ψ₃ = Ψ₄ = 0`) cannot coexist.

**Proof.** The determinant-unit place forces the six coordinates of `Ψ₂, Ψ₃, Ψ₄` at the census
lift to vanish modulo `49` at the second digits of `a, b, d, B, C` (`Mix14DU.du_sys`); the four
centre places force the comparison `G₁J₄ − G₅J₀` to vanish modulo `49` at the same digits
(`Mix14Cen.cen_cmp`). The census `finalOK` (`Mix14F1`–`Mix14F3`) shows that no digit vector
satisfies both.
-/

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option maxHeartbeats 800000

open NahmDR.Strassmann NahmDR.Branch7 NahmDR.Gauss7 NahmDR.Mod14 NahmDR.Jet14 NahmDR.Cen14
  NahmDR.Brg14 NahmDR.JetL

namespace NahmDR.Mix14

/-- The three censuses at an entry. -/
theorem mix_checks {M : MixE} (hM : M ∈ mixEnts) :
    cenOK (entC M) = true ∧ duOK M = true ∧ finalOK M = true := by
  have h1 := List.all_eq_true.mp mix_cen M hM
  have h2 := List.all_eq_true.mp mix_du M hM
  refine ⟨h1, h2, ?_⟩
  simp [mixEnts] at hM
  rcases hM with rfl | rfl | rfl
  · exact mix_final1
  · exact mix_final2
  · exact mix_final3

/-- **Proposition 14.15 at the mixed fibres.** -/
theorem mix_false {M : MixE} (hM : M ∈ mixEnts)
    {aQ bQ dQ BQ CQ rQ : ℚ} (ia : Nat.Coprime 7 aQ.den) (ib : Nat.Coprime 7 bQ.den)
    (idd : Nat.Coprime 7 dQ.den) (iB : Nat.Coprime 7 BQ.den) (iC : Nat.Coprime 7 CQ.den)
    (ir : Nat.Coprime 7 rQ.den)
    (da : (qmod 2 aQ).val % 7 = M.a) (db : (qmod 2 bQ).val % 7 = M.b)
    (dd : (qmod 2 dQ).val % 7 = M.d) (dB : (qmod 2 BQ).val % 7 = M.B)
    (dC : (qmod 2 CQ).val % 7 = M.C)
    {m : ℕ} {α β δ : ℤ} (hm : Nat.Coprime 7 m) (ha : (aQ : C7) * m = α)
    (hb : (bQ : C7) * m = β) (hd : (dQ : C7) * m = δ)
    (p : Fin 4 → C7 × C7) (hp : Function.Injective p)
    (hS : ∀ i, (1 - (p i).1) ^ m = (p i).1 ^ α * (p i).2 ^ β ∧
      (1 - (p i).2) ^ m = (p i).1 ^ β * (p i).2 ^ δ ∧
      ‖(p i).1 - xc M.H aQ‖ < 1 ∧ ‖(p i).2 - yc M.H bQ dQ‖ < 1)
    (hDne : ∀ i, hessDet (aQ : C7) bQ dQ ((p i).1 / (1 - (p i).1)) ((p i).2 / (1 - (p i).2)) ≠ 0)
    (hψ1 : ∀ i, Psi (aQ : C7) bQ dQ BQ CQ ((p i).1 / (1 - (p i).1)) ((p i).2 / (1 - (p i).2)) 1 =
      (rQ : C7) * hessDet (aQ : C7) bQ dQ ((p i).1 / (1 - (p i).1)) ((p i).2 / (1 - (p i).2)) ^ 3)
    (hψ2 : ∀ i, Psi (aQ : C7) bQ dQ BQ CQ ((p i).1 / (1 - (p i).1)) ((p i).2 / (1 - (p i).2)) 2 =
      0)
    (θO : O7) (hθ : θO * θO = -(M.h0 : O7) - (M.h1 : O7) * θO)
    {x y : C7} (nx : ‖x‖ = 1) (n1x : ‖1 - x‖ = 1) (ny : ‖y‖ = 1) (n1y : ‖1 - y‖ = 1)
    (E1 : (1 - x) ^ m = x ^ α * y ^ β) (E2 : (1 - y) ^ m = x ^ β * y ^ δ)
    (hD : ‖hessDet (aQ : C7) bQ dQ (x / (1 - x)) (y / (1 - y))‖ = 1)
    (cX : ‖x / (1 - x) - ((M.Xr : C7) + (M.Xi : C7) * (θO : C7))‖ < 1)
    (cY : ‖y / (1 - y) - ((M.Yr : C7) + (M.Yi : C7) * (θO : C7))‖ < 1)
    (h2 : Psi (aQ : C7) bQ dQ BQ CQ (x / (1 - x)) (y / (1 - y)) 2 = 0)
    (h3 : Psi (aQ : C7) bQ dQ BQ CQ (x / (1 - x)) (y / (1 - y)) 3 = 0)
    (h4 : Psi (aQ : C7) bQ dQ BQ CQ (x / (1 - x)) (y / (1 - y)) 4 = 0) : False := by
  obtain ⟨hcen, hdu, hfin⟩ := mix_checks hM
  have hc := cen_cmp (entC M) hcen ia ib idd iB iC ir da db dd dB dC hm ha hb hd p hp hS hDne
    hψ1 hψ2
  obtain ⟨s2, s3, s4⟩ := du_sys M hdu θO hθ ia ib idd iB iC da db dd dB dC hm ha hb hd nx n1x
    ny n1y E1 E2 hD cX cY h2 h3 h4 _ _ _ _ _ rfl rfl rfl rfl rfl
  unfold finalOK finalAux at hfin
  simp only [List.all_eq_true] at hfin
  have h := hfin (dig2 aQ) (List.mem_range.mpr (dig2_lt aQ)) (dig2 bQ)
    (List.mem_range.mpr (dig2_lt bQ)) (dig2 dQ) (List.mem_range.mpr (dig2_lt dQ)) (dig2 BQ)
    (List.mem_range.mpr (dig2_lt BQ)) (dig2 CQ) (List.mem_range.mpr (dig2_lt CQ))
  have hc' : dv 2 (J5.evF ((dig2 aQ : ℕ) : B3) ((dig2 bQ : ℕ) : B3) ((dig2 dQ : ℕ) : B3)
      ((dig2 BQ : ℕ) : B3) ((dig2 CQ : ℕ) : B3) (cmpJ (entC M))) = true := hc
  simp [s2, s3, s4, hc'] at h

end NahmDR.Mix14
