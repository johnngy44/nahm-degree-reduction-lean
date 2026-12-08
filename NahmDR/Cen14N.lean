import NahmDR.Cen14E
import NahmDR.Cen14C
import NahmDR.Cen14JDefs

/-!
# Non-Eisenstein centres and the bridge to the shift census (Section 14)

"A complete classification of modular Nahm sums of rank two" (arXiv:2611.12868), Section 14.
The jet census `Cen14J.mats` flags twelve rational centres as non-Eisenstein, and at some centres
it lists the shift residues killed by the single-point tests `T₂` / `Tr` (`Cen14.ratEnts`,
`Cen14Q.qEnts`).

* `nonEnts`, `nChk`: the twelve flagged centres with a lift `H`, and the check in the jet ring of
  `Cen14` that at `H` the centre conditions hold, `x₀, y₀, 1 - x₀, 1 - y₀` give principal units,
  and the Eisenstein quantity `b(aξₓ + bξᵧ - ξ₁ₓ) - H(bξₓ + dξᵧ - ξ₁ᵧ)` is divisible by `49` at
  every second digit vector (so the centre is not Eisenstein).
* `bridge_ok`: every flag of `mats` is an entry of `nonEnts`, every kill of a rational centre an
  entry of `Cen14.ratEnts` (lift `H ≡ θ`), every kill of a quadratic centre an entry of
  `Cen14Q.qEnts` (the same factor `X² + m₁X + m₀`).
-/

namespace NahmDR.Cen14N

open NahmDR.Jet14 NahmDR.Jet14.J5 NahmDR.Mod14 NahmDR.Cen14 NahmDR.Cen14Q NahmDR.Cen14E
  NahmDR.Cen14C NahmDR.Cen14J

/-! ## The non-Eisenstein centres -/

/-- The twelve flagged rational centres: the matrix residue, `B = C = 0` (unused), the lift
`H = (7 - m₀) % 7` of the root `-m₀` of the factor `X + m₀`. -/
def nonEnts : List Ent :=
  [⟨0, 2, 5, 0, 0, 2⟩, ⟨0, 2, 6, 0, 0, 4⟩, ⟨0, 4, 2, 0, 0, 4⟩, ⟨0, 4, 4, 0, 0, 2⟩,
    ⟨2, 4, 0, 0, 0, 4⟩, ⟨2, 6, 4, 0, 0, 6⟩, ⟨4, 4, 0, 0, 0, 1⟩, ⟨4, 6, 2, 0, 0, 6⟩,
    ⟨5, 2, 0, 0, 0, 2⟩, ⟨5, 4, 6, 0, 0, 2⟩, ⟨6, 2, 0, 0, 0, 1⟩, ⟨6, 4, 5, 0, 0, 1⟩]

/-- **The check at a non-Eisenstein entry.** -/
def nChk (E : Ent) : Bool :=
  ((E.H : B3) * (E.H : B3)⁻¹ == 1) && invOK (1 + X0 E) && invOK (1 + Y0 E) &&
    jdv 1 (ξx E) && jdv 1 (ξy E) && jdv 1 (ξ1x E) && jdv 1 (ξ1y E) && jdv 2 (ejR E) && cChk E

/-- The twelve centres pass. -/
theorem nonEnts_ok : nonEnts.all nChk = true := by
  native_decide

theorem nChk_ok {E : Ent} (hE : E ∈ nonEnts) : nChk E = true :=
  List.all_eq_true.mp nonEnts_ok E hE

theorem nChk_spec {E : Ent} (h : nChk E = true) :
    ((E.H : B3) * (E.H : B3)⁻¹ == 1) = true ∧ invOK (1 + X0 E) = true ∧
      invOK (1 + Y0 E) = true ∧ jdv 1 (ξx E) = true ∧ jdv 1 (ξy E) = true ∧
      jdv 1 (ξ1x E) = true ∧ jdv 1 (ξ1y E) = true ∧ jdv 2 (ejR E) = true ∧ cChk E = true := by
  unfold nChk at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩ := h
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩

/-! ## The bridge -/

/-- A flagged centre is rational and is an entry of `nonEnts`. -/
def nonEOK (a b d : ℕ) (e : CEnt) : Bool :=
  match e.m with
  | [m0] => decide (m0 < 7) && nonEnts.contains ⟨a, b, d, 0, 0, (7 - m0) % 7⟩
  | _ => false

/-- A kill at a rational centre is an entry of `Cen14.ratEnts`, at a quadratic centre one of
`Cen14Q.qEnts`. -/
def killOK (a b d : ℕ) (e : CEnt) (bc : ℕ × ℕ) : Bool :=
  match e.m with
  | [m0] => decide (m0 < 7) && ratEnts.contains ⟨a, b, d, bc.1, bc.2, (7 - m0) % 7⟩
  | [m0, m1] => qEnts.contains ⟨a, b, d, bc.1, bc.2, m0, m1⟩
  | _ => false

def bridgeOK (M : CMat) : Bool :=
  M.ents.all fun e => (!e.nonE || nonEOK M.a M.b M.d e) && e.kill.all (killOK M.a M.b M.d e)

/-- **The bridge**: all flags and kills of the jet census are backed by the entry censuses. -/
theorem bridge_ok : mats.all bridgeOK = true := by
  native_decide

theorem bridge_ent {M : CMat} (hM : M ∈ mats) {e : CEnt} (he : e ∈ M.ents) :
    ((!e.nonE || nonEOK M.a M.b M.d e) && e.kill.all (killOK M.a M.b M.d e)) = true :=
  List.all_eq_true.mp (List.all_eq_true.mp bridge_ok M hM) e he

/-- **A flagged centre.** -/
theorem nonE_bridge {M : CMat} (hM : M ∈ mats) {e : CEnt} (he : e ∈ M.ents)
    (hn : e.nonE = true) :
    ∃ m0 : ℕ, e.m = [m0] ∧ m0 < 7 ∧ (⟨M.a, M.b, M.d, 0, 0, (7 - m0) % 7⟩ : Ent) ∈ nonEnts := by
  have h := bridge_ent hM he
  rw [hn] at h
  simp only [Bool.not_true, Bool.false_or, Bool.and_eq_true] at h
  obtain ⟨h1, -⟩ := h
  rcases hm : e.m with _ | ⟨m0, _ | ⟨m1, rest⟩⟩
  · simp only [nonEOK, hm, Bool.false_eq_true] at h1
  · simp only [nonEOK, hm, Bool.and_eq_true, decide_eq_true_eq] at h1
    exact ⟨m0, (by first | rfl | exact hm), h1.1, List.contains_iff.mp h1.2⟩
  · simp only [nonEOK, hm, Bool.false_eq_true] at h1

/-- **A killed shift residue.** -/
theorem kill_bridge {M : CMat} (hM : M ∈ mats) {e : CEnt} (he : e ∈ M.ents) {B0 C0 : ℕ}
    (hk : (B0, C0) ∈ e.kill) :
    (∃ m0 : ℕ, e.m = [m0] ∧ m0 < 7 ∧
        (⟨M.a, M.b, M.d, B0, C0, (7 - m0) % 7⟩ : Ent) ∈ ratEnts) ∨
      ∃ m0 m1 : ℕ, e.m = [m0, m1] ∧ (⟨M.a, M.b, M.d, B0, C0, m0, m1⟩ : EntQ) ∈ qEnts := by
  have h := bridge_ent hM he
  simp only [Bool.and_eq_true] at h
  have h1 := List.all_eq_true.mp h.2 (B0, C0) hk
  rcases hm : e.m with _ | ⟨m0, _ | ⟨m1, _ | ⟨m2, rest⟩⟩⟩
  · simp only [killOK, hm, Bool.false_eq_true] at h1
  · simp only [killOK, hm, Bool.and_eq_true, decide_eq_true_eq] at h1
    exact Or.inl ⟨m0, (by first | rfl | exact hm), h1.1, List.contains_iff.mp h1.2⟩
  · simp only [killOK, hm] at h1
    exact Or.inr ⟨m0, m1, (by first | rfl | exact hm), List.contains_iff.mp h1⟩
  · simp only [killOK, hm, Bool.false_eq_true] at h1

end NahmDR.Cen14N
