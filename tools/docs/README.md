# tools/docs

`mk_proof_map.py` writes `docs/proof_map.md` from `proof_map_head.md` and the import graph of
`NahmDR/` (read as text): the number of files in the proof, the uses of `native_decide` and of
`decide +kernel`, and the files outside the proof.

```
python3 tools/docs/mk_proof_map.py . tools/docs/proof_map_head.md docs/proof_map.md \
    tools/docs/proof_map_status.txt tools/docs/proof_map_axioms.txt
```

`proof_map_status.txt` and `proof_map_axioms.txt` are the two paragraphs that depend on a build
(the comparison with the frozen statement and the axioms printed by `NahmDR/StatementCheck.lean`
and `NahmDR/AuditFinal.lean`). The proof is the import closure of `NahmDR/StatementCheck.lean`.
