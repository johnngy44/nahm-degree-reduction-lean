# tools/cusp24

python-flint prototypes for `NahmDR/Cusp24Defs.lean` … `NahmDR/Cusp24Deep.lean` (the deep places over
the rank-one cusp for integral shifts, Section 20.1 of arXiv:2611.12868). They are not used by the
Lean build; the Lean files recompute everything (`Cusp24Data.allChk_ok`).

Order: `taylor.py` (Taylor pieces of `h^{3j} Ψ_j`), `exact.py` (`K̃_{j,m}`), `chartn.py` (the normal
forms `chartN 1`, `chartN 3` of `Wt22Defs.lean`), `kpipe.py` (`K̃_{j,m}` from `chartN j`), `lead.py`,
`univ.py`, `curve.py`, `table.py`, `expect.py`, and `final.py` (the check of all 245 classes
`(H, B̄, C̄)`: `Γ₃ - 385/864` has only terms divisible by 49, or divisible by 7 with positive
weight). The scripts read and write pickles of plain tuples in their own directory and import
`tools/reference_psi_flint.py`; the paths at the top of each file are those of the machine on which
they were written.
