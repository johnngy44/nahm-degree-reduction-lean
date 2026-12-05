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
Lean accepts `degree_reduction_holds` only if every hypothesis and the conclusion of
`degree_reduction`, elaborated after the files of the proof, agree with those of
`DegreeReductionStatement`, elaborated without them (`check1.log`, 4 December 2026).

History. The statement was frozen on 15 November 2026 with `sorry` as its proof. On 4 December
2026 `degree_reduction_proved` was built and `NahmDR/FreezeCheck.lean`
(`@degree_reduction = @degree_reduction_proved := rfl`) was built against the frozen file
(`final2.log`). The same day, with the author's approval, the two definitions moved without change
to `StatementDefs.lean` and `Statement.lean` was changed to import the proof
(`final3.log`: `Build completed successfully (7986 jobs)`); `StatementProp.lean` was added so that
the statement can still be read in a file that imports no proof. `docs/freeze_review.md` records
both steps.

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

`NahmDR/StatementCheck.lean` prints the axioms of `degree_reduction_holds`, and
`NahmDR/AuditFinal.lean` those of `degree_reduction`, `degree_reduction_proved`, `Entry.main_abs`,
`Entry.exc_route`, `Entry.can_route`, `Entry.gen_all` (`check1.log`, `final3.log`,
4 December 2026). Each list is

`propext`, `Classical.choice`, `Quot.sound`, `Lean.ofReduceBool`, `Lean.trustCompiler`.

There is no `sorryAx`. The first three are the standard axioms of Lean and Mathlib. The last two
come from `native_decide`: a statement proved by `native_decide` is true if the Lean compiler and
its runtime evaluate the checker correctly. The kernel does not re-check these computations, and
external checkers (`lean4checker`, `lake comparator` with other kernels) cannot check proofs that
use them.

The finite censuses and polynomial identities are checked by compiled Lean code
(`native_decide`): 415 uses in 245 files. Each use proves a closed decidable statement, usually
`check = true`, about data stored in the same or an imported file. The programs that produced the
data (Python, in `tools/`) are not trusted; only the Lean checkers are. Smaller checks use
`decide +kernel` (32 uses in 3 files), which adds no axiom.

`docs/native_decide.md` lists every statement proved by `native_decide`, with its file and line.
The table lists the files of the proof that use `native_decide`, with the number of uses.

`Asm22` (1), `Asm23a` (1), `Asm23b` (5), `Asm23c` (2), `Asm24` (3), `BP24Census` (1),
`BP24Data` (1), `BP24Data2` (1), `BP24Data3` (1), `BP24Data4` (1), `BP24Der` (1),
`BP24Ent` (1), `BP24EntData` (2), `BP24Lin` (1), `BP24Red` (2), `BP24Res` (1), `BP24Val` (1),
`BPPsiData` (1), `BZC1` (1), `BZC2` (1), `BZC3` (1), `BZC4` (1), `BZChk` (1), `Bdry22Data` (1),
`Brg14Qb` (1), `Brg14a` (1), `Brg14b` (1), `CanI2` (1), `CanI4` (1), `CanTC` (3), `CanU2` (2),
`CanU3` (1), `CanU4` (1), `CanU5` (3), `Cap23Data` (2), `Cen14C` (2), `Cen14E` (2),
`Cen14JR1` (1), `Cen14JR2` (1), `Cen14JR3` (1), `Cen14JR4` (1), `Cen14JR5` (1), `Cen14JR6` (1),
`Cen14N` (2), `Cen14QAll` (1), `Cen14QR1` (1), `Cen14QR10` (1), `Cen14QR11` (1),
`Cen14QR12` (1), `Cen14QR13` (1), `Cen14QR2` (1), `Cen14QR3` (1), `Cen14QR4` (1),
`Cen14QR5` (1), `Cen14QR6` (1), `Cen14QR7` (1), `Cen14QR8` (1), `Cen14QR9` (1), `Cen14R1` (1),
`Cen14R2` (1), `Cen14R3` (1), `Cen22` (1), `Cen22Data` (2), `Cen23Data` (1), `Cfg14` (3),
`Chart14Data` (7), `Con23Data` (1), `Con24CData` (1), `Con24D1` (1), `Con24D2` (1),
`Con24D3` (1), `Con24D4` (1), `Con24Data` (1), `Con24L2D12` (2), `Con24LD12` (3),
`Con24LD3` (1), `Con24LD4` (1), `Con24R2Data` (1), `Con24RData` (1), `Con24UData` (1),
`Cusp24Cls` (1), `Cusp24Data` (1), `Cyc23` (3), `DU14` (4), `DU14K01` (1), `DU14K02` (1),
`DU14K03` (1), `DU14K04` (1), `DU14K05` (1), `DU14K06` (1), `DU14K07` (1), `DU14K08` (1),
`DU14K09` (1), `DU14K10` (1), `DU14K11` (1), `DU14K12` (1), `DU14K13` (1), `DU14K14` (1),
`DU14K15` (1), `DU14K16` (1), `DU14K17` (1), `DU14K18` (1), `DU14K19` (1), `DU14K20` (1),
`DU76Chk` (2), `DU76R1` (1), `DU76R2` (1), `DU76R3` (1), `DU76R4` (1), `DU76R5` (1),
`Deep22Data` (8), `Div14Data` (4), `Div14bC0` (1), `Div14bC1` (1), `Div14bC2` (1),
`Div14bC3` (1), `Div14bC4` (1), `Div14bC5` (1), `Div14bC6` (1), `Div14bData` (3), `Ent14` (1),
`Ent24Deep` (1), `Ent24ElimData` (1), `Ent24ExclData` (1), `Ent24JacData` (3),
`Ent24MidData` (1), `Ent24PairData` (4), `Ent24RedData` (1), `Ent24TwoData` (1),
`Ent24Unit` (1), `FP24Census` (3), `FP24Data0` (1), `FP24Data1` (1), `FP24Data2` (1),
`FP24Data3` (1), `FP24Der` (1), `FP24Red` (5), `FP24Res` (1), `FP24Root` (1), `FamilyHOrb` (7),
`FamilyHOrbTab` (2), `FamilyHQ` (3), `FamilyHTab` (4), `FamilyTInt` (1), `FamilyTQ` (3),
`Flat24Data` (1), `Flat24JData` (1), `Flat24LData` (1), `FoldX23Data` (1), `Iface22Data` (1),
`Int14` (2), `Int24Data` (1), `JetChk14a` (4), `JetChk14b` (1), `Loc14` (2), `M24Data` (2),
`M24IntData` (1), `Mats76` (4), `Mats76Cov` (2), `Mix14Cen` (1), `Mix14Chk` (2), `Mix14DU` (1),
`Mix14F1` (1), `Mix14F2` (1), `Mix14F3` (1), `Mix23P1` (1), `Mix23P2` (1), `Mix23S1` (1),
`NC` (22), `Norm22Data` (3), `Norm22Dual` (1), `Norm22Prod` (1), `Norm22Sum` (1),
`Norm23Data` (1), `Norm23Dual` (1), `Norm23Prod` (1), `Norm23Sum` (1), `Norm24` (1),
`Norm5Data` (2), `Q4C1` (2), `Q4C2` (2), `QuintTTab` (5), `R2Tay` (9), `RecipData` (1),
`Rep14C1` (1), `Rep14C2` (1), `Rep14Chk` (3), `Rep2C1` (2), `Rep2C2` (1), `Sec165` (1),
`Sec16HS0` (1), `Sec16HS3` (1), `Sec16HS3d` (1), `Sec16HS4` (1), `Sec16L3` (1), `Sec16WL1` (1),
`Sec16WL3` (1), `Sec16XL2` (1), `Sec16XL4` (1), `Sec16XZC` (1), `Seg24Data` (2),
`Soft24Data` (2), `Soft24Data4` (1), `Soft24Face` (2), `Soft24Wt` (6), `T1Data4` (1),
`T1Data5a` (1), `T1Data5b` (1), `T1Data5c` (1), `T1Data5d` (1), `T1Data5e` (1), `T1Defs` (2),
`T1Lit5Data` (1), `TData` (3), `TPoleBalData` (4), `TPoleCenC` (1), `TPoleCenNC` (2),
`TPoleCurI3` (1), `TPoleCurI4` (1), `TPoleCurL` (1), `TPoleCurOn` (1), `TPoleData` (1),
`TPoleGamC1` (1), `TPoleGamC2` (1), `TPoleGamC3` (1), `TPoleGamC4` (1), `TPoleGamC5` (1),
`TPoleGamC6` (1), `TPoleGamOn` (1), `TPoleRowP` (1), `TPoleUnitI` (1), `Thm163Chk` (23),
`Thm163Res` (3), `Top5Data` (1), `Top5Defs` (1), `UCen24Data` (1), `UCensusData` (2),
`UData` (4), `UFlat` (1), `UTopData` (2), `Uch24Data` (1), `Univ5Data` (1), `UnivData` (1),
`UnivProdData` (1), `Wt22Data` (2)

In `R2b.lean`, `Thm163.lean` `native_decide` occurs only as the last alternative of a `first | … | native_decide`;
the build log shows that it is never executed there.

## 6. Size, and files outside the proof

The import closure of `NahmDR/StatementCheck.lean` is 632 files (176,384 lines). The
other files in `NahmDR/` are not part of the proof:

* the first skeleton of 15 November 2026 (Table 6 as data and the abstract assembly step; the
  final proof calls the rows directly): `Rows.lean`, `Assembly.lean`.
* axiom audits (`#print axioms`): `Audit.lean`, `AuditFinal.lean`, `AuditH.lean`.
* the kernel comparison with the frozen statement, kept as a record: `FreezeCheck.lean`.
* timing probes and benchmarks: `BP24Probe.lean`, `BP24Probe2.lean`, `Bench14.lean`,
  `Cen14JProbe.lean`, `Cen22Probe.lean`, `Cusp24Probe.lean`, `DU14Probe.lean`,
  `Ent24JacProbe.lean`, `Ent24PairProbe.lean`, `KBenchA.lean`, `KBenchB.lean`, `KBenchC.lean`,
  `KBenchD1.lean`, `KBenchD2.lean`, `KBenchD3.lean`, `KBenchE1.lean`, `KBenchE2.lean`,
  `KBenchE3.lean`, `KBenchE4.lean`, `KBenchE5.lean`, `KBenchF2.lean`, `KBenchF3.lean`,
  `KBenchF4.lean`, `KBenchVariants.lean`, `Mix23Probe.lean`, `Mix23ProbeP1.lean`,
  `Mix23ProbeP2.lean`, `Mix23ProbeS1.lean`, `Norm22Probe.lean`, `QPolyBench.lean`,
  `Sec16HProbeL.lean`, `T1Probe.lean`, `Wt22Probe.lean`.
* first runs of the calculator: `CalcCheck.lean`.
* earlier versions that the proof no longer imports: `DU14C1.lean`, `DU14C2.lean`, `DU14C3.lean`,
  `DU14C4.lean`, `DU14C5.lean`.
