import NahmDR.Con24LDefs
import NahmDR.Con24Lit2

/-!
# Two-variable residues of the leading forms

"A complete classification of modular Nahm sums of rank two" (arXiv:2611.12868), Sections 15 and 17.
For the chart `R1` (`‖XY − 1‖ = ‖t‖`) the residue equations are `Hⱼ(h, δ) ≡ 0` with `δ` free
(at the conic places of `Con24LDefs.lean`, `δ ≡ L(h)`). The two-variable literals
`sH₁, …, sH₄` (`Con24Lit2.lean`) are polynomials in `δ` whose coefficients are nested polynomials
as in `Con24LDefs.lean`; `chk2With` compares them with `H₁ − ρh³δ³` and `Hⱼ` (`j ≥ 2`)
modulo `7`.

`hPs j` is `hP j` with `chartN j` computed once (`hPs_eq`). The checks `chkB j` of
`Con24LD3.lean`, `Con24LD4.lean` evaluate both literals of `j` (`sPⱼ` of `Con24LDefs.chkWith` and
`sHⱼ`) with one computation of `Hⱼ`.
-/

namespace NahmDR

namespace Con24

open Calc QPoly Univ Deriv7 Cen22 Trunc22 Wt22 Cusp24

/-! ## Two-variable nested polynomials -/

/-- `Σₘ δᵐ · Nₘ`. -/
abbrev Nest2 := List Nest

section Ev

variable {R : Type*} [CommRing R]

/-- The value of a two-variable nested polynomial (Horner in `δ`). -/
def evN2 (h d a b g B C r : R) : Nest2 → R
  | [] => 0
  | N :: M => evN h a b g B C r N + d * evN2 h d a b g B C r M

end Ev

/-- `k` powers of `δ` (untrusted reading). -/
def pLev : ℕ → List ℕ → Nest2 × List ℕ
  | 0, ts => ([], ts)
  | k + 1, n :: ts =>
    let a := pRows n ts
    let r := pLev k a.2
    (a.1 :: r.1, r.2)
  | _ + 1, [] => ([], [])

/-- The two-variable nested polynomial of a literal. -/
def parseN2 (s : String) : Nest2 :=
  match toks s with
  | n :: ts => (pLev n ts).1
  | [] => []

/-- `H₁ − ρh³δ³, H₂, H₃, H₄` modulo `7`. -/
def litH : List Nest2 := [parseN2 sH1, parseN2 sH2, parseN2 sH3, parseN2 sH4]

/-- `Σₘ δᵐ · Nₘ`, in the variables `0, 3, 4, 5, 6, 7, 18, 19`. -/
def ofNest2 : Nest2 → QPoly
  | [] => []
  | N :: M => add (ofNest N) (mul zdel (ofNest2 M))

/-! ## The checks -/

/-- The check for the two-variable literal `s` of `Hⱼ`, given `H = Hⱼ`: `H₁ − ρh³δ³`
(`j = 1`) resp. `Hⱼ`, with `h · (1/h) = 1`, agrees with the literal modulo `7`. -/
def chk2With (j : ℕ) (H : QPoly) (s : String) : Bool :=
  smallOK (normalize (sub (padC (cancelXW (hQof j H))) (padC (ofNest2 (parseN2 s)))))

/-- `hTerm j m` with `chartN j = p` given. -/
def hTermP (j m : ℕ) (p : QPoly) : QPoly :=
  mul (pow nvC zdel m) (mul (pow nvC s1P (qExp j m)) (toKT (nN j m) (preK j m p)).1)

/-- `hSum j M` with `chartN j = p` given. -/
def hSumP (j : ℕ) (p : QPoly) : ℕ → QPoly
  | 0 => []
  | M + 1 => add (hSumP j p M) (hTermP j M p)

/-- The leading form `Hⱼ`, with `chartN j` computed once. -/
def hPs (j : ℕ) : QPoly := hSumP j (chartN j) (2 * j + 1)

theorem hSumP_eq (j : ℕ) : ∀ M : ℕ, hSumP j (chartN j) M = hSum j M
  | 0 => rfl
  | M + 1 => by
    simp only [hSumP, hSum, hSumP_eq j M]
    rfl

theorem hPs_eq (j : ℕ) : hPs j = hP j := hSumP_eq j (2 * j + 1)

/-- Both checks for `j`, given `H = Hⱼ`. -/
def chkBothWith (j : ℕ) (H : QPoly) (s s2 : String) : Bool :=
  chkWith j H s && chk2With j H s2

/-- Both checks for `j`, with one computation of `Hⱼ`. -/
def chkB (j : ℕ) (s s2 : String) : Bool := chkBothWith j (hPs j) s s2

theorem chkB_facts {j : ℕ} {s s2 : String} (h : chkB j s s2 = true) :
    chkP j s = true ∧ chk2With j (hP j) s2 = true := by
  unfold chkB chkBothWith at h
  rw [hPs_eq, Bool.and_eq_true] at h
  exact h

end Con24

end NahmDR
