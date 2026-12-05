# Audit scripts

Text scans of the Lean sources. They read the `.lean` files as text (comments and string literals are
removed first), run no Lean code and import nothing from the repository. Python 3, standard library only.

* `scan_constructs.py REPO ROOT OUT.md` — counts, for every file and separately for the import closure of
  the module `ROOT`, the constructs that could change the meaning of a statement or the trust base of a
  proof: `sorry`, `admit`, `axiom`; `implemented_by`, `extern`, `csimp`, `unsafe`, `opaque`, `partial`;
  notation, macros, syntax and elaborators; metaprogramming, `#eval`, file and process access; instances
  and attributes; `native_decide` and `decide +kernel`; `set_option`. It lists every instance and macro,
  and every declaration whose name starts with a root name used in the statement (`Set.`, `Module.`,
  `Finset.`, `Real.`, …). Output: `docs/scan_constructs.md`.
* `native_inventory.py REPO ROOT OUT.md OUT.json` — every use of `native_decide` in the import closure of
  `ROOT`, with its file, line, enclosing declaration and statement. Output: `docs/native_decide.md`.
* `leanscan.py` — shared helpers (comment stripping, import closure).

Commands used for the files in `docs/` (from the repository root):

    python3 -I tools/audit/scan_constructs.py . NahmDR.StatementCheck docs/scan_constructs.md
    python3 -I tools/audit/native_inventory.py . NahmDR.StatementCheck docs/native_decide.md /tmp/native_decide.json
