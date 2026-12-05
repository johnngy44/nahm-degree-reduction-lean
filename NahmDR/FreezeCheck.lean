import NahmDR.Statement

/-!
# The proved theorem and the frozen statement

`Statement.lean` was frozen on 15 November 2026 with the proof left open (`docs/freeze_review.md`;
SHA-256 fingerprint `ae3380d075fd8818b61eb1b009998e98c7a5a48d325a13059bc5f5195f0ca4f1`; a copy of
that file is `docs/Statement_frozen_2026-11-15.lean.txt`). `DegreeReduction.lean` proves
`NahmDR.degree_reduction_proved`.

The equation below is well typed only if the two theorems have the same type; it then holds by
proof irrelevance. It was first built on 4 December 2026 against the frozen file (`final2.log`):
that was the machine check that the proved theorem is the frozen statement. Since then
`Statement.lean` imports the proof and `degree_reduction` is `degree_reduction_proved`, with the
statement unchanged, so the check is kept only as a record.
-/

/-- `degree_reduction` and `degree_reduction_proved` are the same statement. -/
theorem NahmDR.freeze_check :
    @NahmDR.degree_reduction = @NahmDR.degree_reduction_proved := rfl
