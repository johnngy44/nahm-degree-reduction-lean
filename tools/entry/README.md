# tools/entry: the entry argument (Section 19)

Python scripts used while writing the Lean files of the entry argument (`NahmDR/Entry*.lean`,
`NahmDR/Graph7b.lean`, `NahmDR/R2b.lean`, `NahmDR/RowNegT2.lean`). None of them is trusted: the
generated Lean files are checked by Lean, and the identity checks only test the certificates of
`linear_combination` before a build. The scripts read Lean files as text. They need Python 3; the
`chk_*.py` scripts need `sympy`.

## Generators

Each generator reproduces its Lean file exactly (compare with `cmp`).

| Script | Output | Command |
|---|---|---|
| `mk_graph7b.py`, `graph7b_template.txt` | `NahmDR/Graph7b.lean` | `python3 mk_graph7b.py ../../NahmDR/Graph7.lean ../../NahmDR/Cen23Defs.lean graph7b_template.txt Graph7b.lean` |
| `mk_r2b.py`, `r2b_head.txt`, `r2b_mid1.txt`, `r2b_mid2.txt`, `r2b_tail.txt` | `NahmDR/R2b.lean` | `python3 mk_r2b.py ../../NahmDR/ R2b.lean` |
| `mk_rownegt2.py`, `rownegt2_head.txt` | `NahmDR/RowNegT2.lean` | `python3 mk_rownegt2.py ../../NahmDR/ RowNegT2.lean` |

* `mk_graph7b.py` computes the closure of the 100 regular residues of `𝔽₇³` under the moves `S`,
  `J`, `T₁` (without the inversion), writes the 194 covered residues in an order in which each one
  is regular or has a move into the residues before it (`Graph7.cert3`), and compares the data
  with `Graph7.coveredList` and `Cen23.M23`. Lean checks the certificate itself
  (`Graph7.certOK3_cert3`).
* `mk_r2b.py` copies the proofs of `Pair23.S1_core`, `Pair23.sum_pair23`, `Lemma238.curve_pair`,
  `Lemma238.place_pair23`, `Lemma238.exact_pair`, `Lemma238.det_unit_embeddings_le_one23`,
  `Thm231.embeddings_core23` and `Thm231.finrank_le_four23` and changes the exact case: the sum
  curve records the matrix relation of its family.
* `mk_rownegt2.py` copies the proof of `RowNeg.finrank_le_four_neg_tpole` and replaces the step
  that used `0 < ρ(y) < 1`.

## Checks

| Script | What it checks |
|---|---|
| `graph_sjt.py` | the residue graph with and without the inversion: the same 194 residues are covered |
| `chk_cert3.py` | the order of `Graph7.coveredList` is not a certificate for `S`, `J`, `T₁` alone (four residues fail), so a new order is needed: `python3 chk_cert3.py ../../NahmDR/Graph7.lean` |
| `chk_table.py` | the identities of `EntryVal.lean` (`table_generic`, `table_canon`) |
| `chk_data.py` | the identities of `EntryData.lean` (the moves of a datum and of the four units) |
| `chk_cana.py`, `chk_can.py` | the identities of `EntryCanA.lean` to `EntryCanNeg.lean` |
| `chk_exc.py` | the identities of `EntryExc.lean` |
| `chk_gen.py` | the identities of `EntryGen.lean`, `EntryNorm.lean`, `EntryMain.lean` |

Each `chk_*.py` script prints `OK` for every identity it checks.
