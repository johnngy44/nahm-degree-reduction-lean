# Freeze review: the Lean statement against the paper

Paper: *Classification of symmetric rank-two modular Nahm sums*, arXiv:2611.12868, version of
8 November 2026 (246 pages). Theorem 2.2 is on pp. 10–11 and Section 3 on p. 11.
Lean: `NahmDR/Statement.lean` and `NahmDR/Coefficients.lean` as built on 15 November 2026.

**Result of the comparison:** every item matches. Notes A–F record the formalization choices; none
of them changes the statement. **Signed off by the author on 15 November 2026; the statement is
frozen** (see the end of this file).

## Theorem 2.2 (pp. 10–11) and `Statement.lean`

| # | Paper | Lean (`Statement.lean`, line) | Match |
|---|---|---|---|
| 1 | `A` rational, symmetric, positive definite, `2 × 2` | `a b d : ℚ` with `A = (a b; b d)`; `ha : 0 < a`, `hΔ : 0 < a * d - b ^ 2` (43) | yes: a symmetric `2 × 2` matrix is positive definite exactly when `a > 0` and `det A > 0` |
| 2 | the two linear shifts are rational | `B C : ℚ` (43) | yes |
| 3 | `(x, y) ∈ (0, 1)²` is the distinguished Nahm point, `1 − x = x^a y^b`, `1 − y = x^b y^d` (p. 11) | `hx`, `hy`, `hN₁`, `hN₂` with real powers (44–46) | yes, see note A |
| 4 | `K = ℚ(x, y)` | `jointField x y`, the field `ℚ(x, y)` inside `ℝ` (35) | yes |
| 5 | `[K : ℚ] ≤ 24` | `hfin : FiniteDimensional ℚ K` and `h24 : finrank ≤ 24` (47–48) | yes, see note B |
| 6 | `λ₁ ∈ ℚ` | `hlam₁ : ∃ r : ℚ, λ₁ = r` (49) | yes |
| 7 | `λ₂ = λ₃ = λ₄ = λ₅ = 0` | `hlam : ∀ j ∈ {2, 3, 4, 5}, λ_j = 0` (50) | yes |
| 8 | conclusion `[K : ℚ] ≤ 4` | `finrank ≤ 4` (51) | yes |
| 9 | `λ_j` at `X = x/(1 − x)`, `Y = y/(1 − y)` (p. 11) | `lamAt` casts `a, b, d, B, C` to `ℝ` and uses these `X, Y` (39) | yes |

## Section 3 (p. 11) and `Coefficients.lean`

| # | Paper | Lean (`Coefficients.lean`, line) | Match |
|---|---|---|---|
| 10 | `P₀(u) = u`, `P_{n+1}(u) = u(1 + u)P_n′(u)` | `Pn` (32), integer coefficients | yes |
| 11 | `B₀ = 1`, `B₁ = −1/2` | Mathlib's `bernoulli` (`bernoulli 1 = -1/2`; `bernoulli'` is the other convention and is not used) | yes |
| 12 | `U_n`: sum over `0 ≤ j ≤ ⌊(n+2)/2⌋` of `B_j(−1)^{n−2j+2}/(j!(n−2j+2)!) · P_{n−j}(X_i) z_i^{n−2j+2}`, summed over `i = 1, 2`, with a minus sign in front | `U` (64), sum over `range ((n + 2) / 2 + 1)` | yes, see note C |
| 13 | `− 1_{n=1}(B z₁ + C z₂)` | `- (if n = 1 then C B * X 0 + C C * X 1 else 0)` (64) | yes |
| 14 | covariance `(A + diag(X, Y))⁻¹` | `D⁻¹ (d + Y, −b; −b, a + X)` with `D = (a + X)(d + Y) − b²` (`hessDet`, 99; `Tcoeff`, 104) | yes |
| 15 | Gaussian Wick expectation | `moment` (85): Isserlis count `i! k! / (((i−m)/2)! ((k−m)/2)! m! 2^{(i−m)/2+(k−m)/2})` over the number `m` of mixed pairs; `wick` (95) extends it linearly | yes |
| 16 | `∑ T_j s^{2j} = E exp(∑_{n≥1} U_n(z) sⁿ)` | `expSeq` (75) applied to `f` with `f 0 = 0`, `f n = U_n`; `T_j` takes the coefficient of `s^{2j}` | yes; the truncation `k ≤ n` in `expSeq` is exact because `f 0 = 0` |
| 17 | `∑_{j≥1} λ_j t^j = log ∑_{j≥0} T_j t^j` | `logSeq` (79), the series of `log(1 + u)` with `u₀ = 0`, `u_k = T_k`; `lam` (110) | yes, see note D |
| 18 | `Ψ_j = D^{3j} λ_j` | `Psi` (114) | yes (not used in the statement) |

## Notes

**A. Which solution.** The paper takes the distinguished point; the Lean statement takes any
solution in `(0, 1)²`. For positive-definite `A` the solution in `(0, 1)²` is unique, and that is
the distinguished point, so the two agree. In any case the Lean statement is not weaker: it covers
every solution in `(0, 1)²`. For `x > 0` the real power `x^a` with rational `a` is the paper's
power, and `b` may be negative or zero.

**B. Finite degree.** Lean's `finrank` is `0` for an infinite-dimensional space, so finiteness is a
separate hypothesis. The paper's `[K : ℚ] ≤ 24` presupposes finite degree, so `hfin` adds nothing.
(Without `hfin` the conclusion would hold trivially for infinite `K`, so nothing is lost either
way.)

**C. Natural-number subtraction.** In `U`, the exponents `n + 2 − 2j` and indices `n − j` are
natural numbers. They never truncate in the range used: `U_n` is only used for `n ≥ 1`, and then
`j ≤ ⌊(n+2)/2⌋ ≤ n`. `U₀` never enters, because `f 0 = 0`.

**D. `T₀ = 1`.** The Lean logarithm is `log(1 + ∑_{j≥1} T_j t^j)`; the paper's is
`log ∑_{j≥0} T_j t^j`. They agree because `T₀ = 1`, proved as `Tcoeff_zero` in
`NahmDR/LamOne.lean`.

**E. Inputs kept outside the statement.** Lemma 3.1 (`λ₁ = c₀ + 1/12` and `λ_j = 0` for `j ≥ 2`
under modularity) and Theorem 4.1 (degree at most 24) are not formalized. Theorem 2.2 takes their
conclusions as hypotheses, exactly as in the paper, and `c₀` does not occur.

**F. Completing the square.** Section 4 (p. 12) remarks that an implementation which completes the
square must add `½ γᵀH⁻¹γ` to its first coefficient. The Lean `λ₁` is the Section 3 coefficient,
with the linear term kept inside `U₁`, which is the coefficient Theorem 2.2 refers to. The closed
form in `LamOne.lean` shows the `γ = (B + X/2, C + Y/2)` terms explicitly.

## Evidence beyond reading

- `tools/test_mirror.py`: a line-by-line Python copy of `Coefficients.lean` agrees exactly with the
  code behind the paper's companion for `Ψ₁, …, Ψ₅` at random rational points.
- `NahmDR/LamOne.lean`: Lean proves that `lam … 1` equals the closed form of `λ₁` and checks two
  rational points against the mirror (`187/1600` and `2969/31944`).

## Sign-off

- Checked against the paper by: Cetin Hakimoglu-Brown (author). Comparison prepared by Claude.
- Date: 15 November 2026.
- Changes requested: none.

The status lines in `Statement.lean` and `Coefficients.lean` now read "frozen". Neither file is
edited again without a new review. Fingerprints of the frozen files (SHA-256):

- `NahmDR/Statement.lean`: `ae3380d075fd8818b61eb1b009998e98c7a5a48d325a13059bc5f5195f0ca4f1`
- `NahmDR/Coefficients.lean`: `532a082d56ec9dad060a9fe297281e0a90df1c4ed92aeae3ffd449be983e5a5c`

## Addendum, 4 December 2026: the proof

The two frozen files are unchanged; their fingerprints are the ones above (checked again on the
build machine on 4 December 2026).

- `NahmDR/DegreeReduction.lean` proves `NahmDR.degree_reduction_proved`. Its statement is the
  frozen statement of `degree_reduction`, copied word for word.
- `NahmDR/FreezeCheck.lean` proves `@NahmDR.degree_reduction = @NahmDR.degree_reduction_proved` by
  `rfl`. The equation is well typed only if the two theorems have the same type, so the kernel has
  checked that the proved theorem is the frozen statement (built 4 December 2026, `final2.log`:
  `Build completed successfully (7981 jobs)`).
- `NahmDR/AuditFinal.lean` prints the axioms of `degree_reduction_proved`: `propext`,
  `Classical.choice`, `Quot.sound`, `Lean.ofReduceBool`, `Lean.trustCompiler`. There is no
  `sorryAx`: the proof does not use the unproved `degree_reduction` of `Statement.lean`.

`Statement.lean` therefore still ends with `sorry`, by design: it is the frozen statement, and the
theorem to cite is `degree_reduction_proved`. Replacing the `sorry` by the proof would change the
frozen file (the two definitions `jointField` and `lamAt` would move to a file that the proof can
import) and needs a new sign-off.

## Addendum B, 4 December 2026: the statement file imports the proof

Approved by the author on 4 December 2026. The text of the theorem is unchanged; the file around
it changed as follows (`diff docs/Statement_frozen_2026-11-15.lean.txt NahmDR/Statement.lean`):

- the import line `import NahmDR.Coefficients` became `import NahmDR.DegreeReduction`;
- the two definitions `jointField` and `lamAt` moved, character for character, to the new file
  `NahmDR/StatementDefs.lean`, which imports `NahmDR.Coefficients` (the files of the proof that
  need them import it: `NahmPoint.lean`, `FamilyOne.lean`, `RowE0.lean`);
- `:= by sorry` became `:= degree_reduction_proved a b d B C ha hΔ x y hx hy hN₁ hN₂ hfin h24 hlam₁ hlam`;
- the header comment (title and status paragraph) was updated.

The frozen file is kept as `docs/Statement_frozen_2026-11-15.lean.txt` (its fingerprint is the
one in the sign-off above). `Coefficients.lean` is unchanged.

Fingerprints after the change (SHA-256):

- `NahmDR/Statement.lean`: `ea191bd92de5d13e726f8cd64072b9d35e3c1c4fffe391f5decc199f4fc8c7e8`
- `NahmDR/StatementDefs.lean`: `9f9ee35bac27ec1337273508d217571b2425773e2f422ea2a9700b2f7a679e8e`
- `NahmDR/StatementProp.lean`: `56fd4701673f01e570f79ed64c1b23beea7a0c947af8aa93fff5e2fe6ab726ad`
- `NahmDR/Coefficients.lean`: `532a082d56ec9dad060a9fe297281e0a90df1c4ed92aeae3ffd449be983e5a5c` (unchanged)

Checks:

- Before the change, `FreezeCheck.lean` was built against the frozen file (`final2.log`, see the
  first addendum): the proved theorem has the type of the frozen statement.
- After the change: `final3.log`, `Build completed successfully (7986 jobs)`, no error and no
  `sorry`; `#print axioms NahmDR.degree_reduction` gives `propext`, `Classical.choice`,
  `Quot.sound`, `Lean.ofReduceBool`, `Lean.trustCompiler`, and no `sorryAx`.

**The statement to read.** Since `Statement.lean` now imports the 630 files of the proof, the
statement there is elaborated after them, and something in those files (a notation, an instance, a
declaration whose name clashes with one used in the statement) could in principle change what its
words mean. So that the statement can still be read without trusting the proof files,
`NahmDR/StatementProp.lean` states Theorem 2.2 as the proposition
`NahmDR.DegreeReductionStatement`. It imports only `StatementDefs.lean`, which imports only
`Coefficients.lean`, which imports only Mathlib: about 200 lines in all. Its hypotheses and
conclusion are those of the frozen file, in the same order and with the same text (checked by
script). `NahmDR/StatementCheck.lean` imports both files and proves
`NahmDR.degree_reduction_holds : DegreeReductionStatement` from `degree_reduction`; Lean accepts
it only if the two elaborations agree (`check1.log`). A reviewer of the statement reads
`Coefficients.lean`, `StatementDefs.lean` and `StatementProp.lean`, and checks that
`StatementCheck.lean` builds and prints the axioms above.

In addition, a text scan of all Lean files (`tools/audit/scan_constructs.py`,
`docs/scan_constructs.md`) finds no `sorry`, `admit` or `axiom`; no `implemented_by`, `extern`,
`csimp`, `unsafe`, `opaque` or `partial`; no notation, syntax or elaborator, and no metaprogramming
beyond two tactic abbreviations (`macro`, in `LamOne.lean` and `Lemma223.lean`); no attribute
change; and no declaration named `Set.…`, `Module.…`, `Finset.…`, `Real.…` or another
root name used in the statement. The 43 instances are all on types defined in the project.
