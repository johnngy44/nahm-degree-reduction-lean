# Proof map: Theorem 2.2 in Lean

Paper: *Classification of symmetric rank-two modular Nahm sums*, arXiv:2611.12868 (section and
page numbers refer to the version of 8 November 2026). This file says where each step of the proof
of Theorem 2.2 is in the Lean project. It is a map; the statements are in the files it names.

## 1. The theorem

The statement to read is `NahmDR/StatementProp.lean`. It imports only `NahmDR/StatementDefs.lean`
(`jointField`, `lamAt`), which imports only `NahmDR/Coefficients.lean` (the coefficients `λ_j` of
Section 3), which imports only Mathlib. No file of the proof is imported, so nothing in the proof
can change the meaning of the statement. The three files have about 200 lines.

```lean
def DegreeReductionStatement : Prop :=
  ∀ (a b d B C : ℚ), 0 < a → 0 < a * d - b ^ 2 →
  ∀ (x y : ℝ), x ∈ Set.Ioo (0 : ℝ) 1 → y ∈ Set.Ioo (0 : ℝ) 1 →
    1 - x = x ^ (a : ℝ) * y ^ (b : ℝ) →
    1 - y = x ^ (b : ℝ) * y ^ (d : ℝ) →
    FiniteDimensional ℚ (jointField x y) →
    Module.finrank ℚ (jointField x y) ≤ 24 →
    (∃ r : ℚ, lamAt a b d B C x y 1 = (r : ℝ)) →
    (∀ j ∈ ({2, 3, 4, 5} : Finset ℕ), lamAt a b d B C x y j = 0) →
    Module.finrank ℚ (jointField x y) ≤ 4
```

The hypotheses and the conclusion are those of the statement frozen on 15 November 2026
(`docs/freeze_review.md`), in the same order and with the same text.

`NahmDR/DegreeReduction.lean` proves `NahmDR.degree_reduction_proved`. `NahmDR/Statement.lean`
states the frozen theorem `NahmDR.degree_reduction` and proves it by `degree_reduction_proved`.
`NahmDR/StatementCheck.lean` imports `StatementProp.lean` and `Statement.lean` and proves
`NahmDR.degree_reduction_holds : DegreeReductionStatement`.
@@STATEMENT_STATUS@@

The proof has three steps.

1. `Entry.base_data` (`EntryBase.lean`): the hypotheses give a *datum* over the number field
   `K = ℚ(x, y)` with its inclusion `ρ : K → ℝ`.
2. `Entry.main_abs` (`EntryMain.lean`): every datum of degree at most 24 enters one of the 29 rows
   of Table 6, and every row gives degree at most 4. This is Section 19 followed by Section 25.
3. `Entry.realRows_joint` (`DegreeReduction.lean`): four rows (`E0`, `E1a.E1`, `E1a.T`, `E1a.H`)
   were proved in the real format of the statement, for the subfield `ℚ(x, y)` of `ℝ`. They are
   applied to the transformed point, whose joint field is again `ℚ(x, y)` (`joint_datum`, from
   `joint_eq_of_gen`). The rows use the vector space structure of an intermediate field and the
   entry argument that of a field of characteristic zero; `joint_le_generic` passes from one to
   the other, and `realRow_E0`, `realRow_E1`, `realRow_T`, `realRow_H` are the four rows in the
   second form.

## 2. The datum and the moves (Section 19.1, Proposition 19.1)

`Entry.EData ρ a b d B C r x y` (`EntryData.lean`): a rational matrix `(a b; b d)`, rational
shifts `B, C`, a rational scalar `r`, and a point `(x, y)` generating a field `K` with a real
embedding `ρ`, such that

* `x, y ∉ {0, 1}`;
* the signed Nahm equations hold in logarithmic form at `ρ`:
  `log |1 − x| = a log |x| + b log |y|`, `log |1 − y| = b log |x| + d log |y|`;
* `D ≠ 0`, `λ₁ = r`, `λ₂ = λ₃ = λ₄ = λ₅ = 0`.

The logarithmic form does not depend on a common denominator of the matrix and has no sign
condition on the point, so it is preserved by all moves. `EData.nahm` returns the equations
`(1 − x)^{2m} = x^{2α} y^{2β}`, `(1 − y)^{2m} = x^{2β} y^{2δ}` for any denominator `m`.

| Move | Lean | Matrix | Point | Coefficients |
|---|---|---|---|---|
| `S` | `EData.swap` | `(d, b, a)` | `(y, x)` | `Transport.lean` (`lam_swap`) |
| `J` | `EData.refl` | `(1 − a, −b, 1 − d)` | `(1/x, 1/y)` | `ReflectJ.lean` (`lam_reflect`) |
| `T₁` (`a ≠ 0`) | `EData.t1` | `((a − 1)/a, −b/a, Δ/a)` | `(1/(1 − x), y)` | `T1.lean` (`lam_T1`, orders 1 to 5) |
| `I` (`a ≠ 0`, `Δ ≠ 0`) | `EData.inv` | `(d, −b, a)/Δ` | `(1 − x, 1 − y)` | `InvI.lean` (`lam_I`, orders 1 to 5) |

`Entry.U4 x y`: the four letters `X = x/(1 − x)`, `1 + X`, `Y = y/(1 − y)`, `1 + Y` are global
units; `U4.swap`, `U4.refl`, `U4.t1`, `U4.inv` transport them.

The bridge from the real statement is `EntryBase.lean`: the `ℚ`-vector space structure of a field
of characteristic zero is unique (`module_eq`), so the degree does not depend on the instance used
to state it (`finrank_le_generic`, `finrank_generic_le`); `gen_of_real`, `base_data`, and the real
form of a datum with a positive point (`EData.rpow1`, `EData.rpow2`, `EData.lamAt_one`,
`EData.lamAt_zero`).

## 3. The entry argument (Section 19)

`Entry.main_abs` splits a datum with a positive definite matrix and a positive point by the five
loci of Section 19.2.

**On the loci** (`EntryExc.lean`, `exc_route`). The words of the table below take the datum to
the canonical matrix `(1, −h; −h, τ)`:

| Locus | Word | `h` | `τ` |
|---|---|---|---|
| `E₂ : a = 1, b ≤ 0` | id | `−b` | `d` |
| `E₃ : d = 1, b ≤ 0` | `S` | `−b` | `a` |
| `E₄ : Δ = a, b > 0` | `I, S` | `b/a` | `d/a` |
| `E₅ : Δ = d, b > 0` | `I` | `b/d` | `a/d` |
| `E₁ : (a − 1)(d − 1) = b², b(a − 1) < 0` | `T₁, I, S` | `−b/(a − 1)` | `Δ/(a − 1)` |

On `E₂` (`exc_E2`): `b = 0` is row `E0`, `τ = 1` is row `E1a.T`, `h = 1` is row `E1a.H`. On `E₁`
(`exc_E1`): `h = 1` means that the row sums of the original matrix are one (row `E1a.E1`).
Everything else goes to the canonical route.

**The canonical route** (Section 19.4; `EntryCanA.lean`, `EntryCanB.lean`, `EntryCanU.lean`,
`EntryCanN.lean`, `EntryCanNeg.lean`, `EntryCan.lean`: `can_route`). Write `h = M/N` in lowest
terms.

* `7 ∤ M`, `7 ∤ N` (`can_U`): `τ` with a pole at `7` is row `E1b.u.tpole`; residues
  `(−h, τ) ≡ (6, 1)` are rows `R3.int`, `R3.pole`; otherwise rows `E1b.u.int`, `E1b.u.pole`.
  The local units above `7` come from the norms of the two equations (`can_local_units`).
* `7 ∣ M` (`can_N`): rows `E1b.n.int`, `E1b.n.pole`, and the four rows `E1b.n.tpole.*`.
* `7 ∣ N` (`can_Neg`): after the reciprocity of Section 19.4, rows `E1b.neg->n.int`,
  `E1b.neg->n.pole` and the four rows `E1b.neg->n.tpole.*`.

**Outside the loci** (`EntryVal.lean`: `four_units`; `EntryMain.lean`: `units_off_loci`). The
valuation table of Section 19.2 shows that the four letters are global units. Then
(`EntryNorm.lean`, `gen_all`) the matrix is made `7`-integral in one step (`norm_case`): nothing,
or `I`, or `T₁`, or `S` then `T₁`.

**The residue graph** (Section 19.3; `Graph7.lean`, `Graph7b.lean`, `EntryGen.lean`:
`gen_route`). A `7`-integral matrix has a residue in `𝔽₇³`.

* The 194 covered residues reach one of the 100 regular residues by a word in `S`, `J`, `T₁`
  (`Graph7.reaches3_of_covered`; the inversion is not needed). The datum, its residues and its
  global units are transported along the word (`good_of_reaches`). At a regular residue: rows
  `U0.int` and `U0.spole` (`good_reg`).
* The 149 uncovered residues are treated in place (`uncovered_route`): the two zero-cubic residues
  are rows `R1.int` and `R1.pole`; with integral shifts the three strata are rows `U1.bzero.int`,
  `U1.repeated.int`, `U1.simple.int`; with a shift pole the residue is one of the 147 residues of
  row `R2`.

## 4. The 29 rows of Table 6

Each row is a theorem with conclusion `Module.finrank ℚ K ≤ 4` (or a smaller bound). The table
gives the theorem that the entry argument calls.

| Row | Theorem | File |
|---|---|---|
| `E0` | `row_E0` | `RowE0.lean` |
| `E1a.T` | `QuintT.famT_finrank_le_four` | `QuintT.lean` |
| `E1a.H` | `FamilyH.famH_finrank_le_four` | `FamilyH.lean` |
| `E1a.E1` | `row_E1a_E1` | `RowE1.lean` |
| `E1b.u.int` | `CanU.canon_int_finrank` | `CanI4.lean` |
| `E1b.u.pole` | `CanU.canon_pole_finrank` | `CanU5.lean` |
| `E1b.u.tpole` | `CanT.canon_tpole_finrank` | `CanT2.lean` |
| `E1b.n.int` | `NInt.n_int_finrank` | `NInt.lean` |
| `E1b.n.pole` | `UProd.finrank_le_two_pole_all` | `UProd.lean` |
| `E1b.n.tpole.int`, `E1b.n.tpole.Rpole`, `E1b.n.tpole.JKpole.nonbalanced`, `E1b.n.tpole.JKpole.balanced` | `TPoleRow.tpole_finrank` (from `tpole_int_finrank` and `tpole_pole_finrank`) | `TPoleRowI.lean`, `TPoleRowP.lean` |
| `E1b.neg->n.int` | `RowNeg.finrank_le_four_neg_int` | `RowNegI.lean` |
| `E1b.neg->n.pole` | `RowNeg.finrank_le_two_neg_pole` | `RowNeg.lean` |
| `E1b.neg->n.tpole.int`, `E1b.neg->n.tpole.Rpole`, `E1b.neg->n.tpole.JK.nonbalanced`, `E1b.neg->n.tpole.JK.balanced` | `RowNeg.finrank_le_four_neg_tpole'` | `RowNegT2.lean` (from `RowNegT.lean`, `TPoleRowC.lean`) |
| `R3.int`, `R3.pole` | `Asm24.r3_finrank` | `R3.lean` |
| `U0.int` | `Pole14.finrank_le_four_reg` | `Pole14.lean` |
| `U0.spole` | `Thm221.finrank_le_four` | `Thm221.lean` |
| `U1.simple.int` | `U1S.finrank_le_four_simple76` | `U1SPole.lean` |
| `U1.repeated.int` | `Rep14.finrank_le_four_repeated22` | `Rep14.lean` |
| `U1.bzero.int` | `BZ.finrank_le_four_bzero` | `BZRow.lean` |
| `R1.int` | `Asm24.zero_cubic_int`, `Asm24.zero_cubic_int_J` | `Thm24Int.lean` |
| `R1.pole` | `Asm24.zero_cubic_pole`, `Asm24.zero_cubic_pole_J` | `Thm248.lean` |
| `R2` | `R2b.r2_finrank` | `R2b.lean` (from `Thm231.lean`) |

Two rows were restated for the entry argument. The proofs are those of the original rows with one
hypothesis about the real point replaced:

* `R2b.lean`: Theorem 23.1 was first proved with `xy ≠ 1`, `(1 − x)(1 − y) ≠ 1` and `Δ ≠ −1`, which
  hold at the positive point of a positive definite matrix. After the normalization by `T₁` the
  point is `(1/(1 − x), y)`, and `xy = 1` there means `x + y = 1` at the original point. `R2b`
  keeps only `(1 − x)(1 − y) ≠ 1` and `x + y = 1 → Δ ≠ −1`, and excludes `xy = 1` on the exact sum
  families from the real signed equations and the global units (`sum_excl`).
* `RowNegT2.lean`: on the route of the locus `E₁` the canonical point is `(1 − y, −x/(1 − x))`,
  whose second coordinate is negative. The row is proved with `0 < ρ(x) < 1` only; the exact curve
  `(1 − x)(1 − y) = 1` is excluded from the two real signed equations (`real_dual_false`).

The hypothesis `[K : ℚ] ≤ 24` is used by the rows `R3.int`, `R3.pole`, `R1.int`, `R1.pole` (as
`[K : ℚ] ≤ 41`) and by the rows `E1b.n.tpole.*`, `E1b.neg->n.tpole.*`.

## 5. Finite computations and axioms

@@AXIOMS@@

The finite censuses and polynomial identities are checked by compiled Lean code
(`native_decide`): @@ND_COUNT@@. Each use proves a closed decidable statement, usually
`check = true`, about data stored in the same or an imported file. The programs that produced the
data (Python, in `tools/`) are not trusted; only the Lean checkers are. Smaller checks use
`decide +kernel` (@@DK_COUNT@@), which adds no axiom.

`docs/native_decide.md` lists every statement proved by `native_decide`, with its file and line.
The table lists the files of the proof that use `native_decide`, with the number of uses.

@@ND_TABLE@@

## 6. Size, and files outside the proof

The import closure of `NahmDR/StatementCheck.lean` is @@NFILES@@ files (@@NLINES@@ lines). The
other files in `NahmDR/` are not part of the proof:

@@OUTSIDE@@
