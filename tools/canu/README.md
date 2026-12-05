# tools/canu — canonical shift poles (row `E1b.u.pole`)

Python prototypes for `NahmDR/CanU1.lean` … `NahmDR/CanU5.lean`. Nothing here is trusted by
the Lean proofs: every finite fact is re-checked in Lean (`decide` / `native_decide`).

* `simple.py`: for the 41 canonical residues `(1, b, d)` (`b ≢ 0`, `(b, d) ≢ (6, 1)`) the
  cubic `q(H)` with the inadmissible factors `H (H - 1) (b² - dH) (b² + (1 - d)H)` removed;
  39 residues have simple admissible roots, `(1, 3, 5)` and `(1, 5, 6)` a double root `H = 2`.
* `cert.py`: the Bezout certificates `A q + B q' = F^N` over `𝔽₇` for the 39 simple residues
  (`CanU2.certs`, checked by `CanU2.certs_ok`).
* `words.py`: the moves `S`, `J`, `T₁` on the residue graph; 22 residues reach a regular residue
  in one move (`J`, or `T₁` for `(1, 2, 4)`, `(1, 3, 2)`, `(1, 4, 2)`, `(1, 5, 4)`), the other 19
  lie in the set `M` of Section 23.7 (`CanU3.route3`).
* `cap.py`: the local length four at the critical point `P = (H, X, Y) = (2, 1, 3)` of the
  repeated rows (`Pg 1 = Pg 2 = Pg 3 = 0`, `Pg 4 ≠ 0`; `CanU5.rep_chk`).
