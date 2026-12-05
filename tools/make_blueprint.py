"""Writes blueprint.json: the dependency graph of the 24 -> 4 reduction (Theorem 2.2), for an agent
harness or a blueprint tool. Paper references are to arXiv:2611.12868, version of 8 November 2026.
Row-to-section links come from Table 6, the overview table on p. 10 and the checker README; confirm
them against Section 25 when each row is started."""
import json, os
OUT = os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "blueprint.json")
N = []
def node(id, kind, ref, deps=(), status="todo", checked_by=(), lean=None, notes=""):
    N.append(dict(id=id, kind=kind, paper=ref, depends_on=list(deps), status=status,
                  separately_checked_by=list(checked_by), lean=lean, notes=notes))

# Layer 0: frozen definitions and the statement
node("def.lam", "definition", "Section 3, pp. 11-12", status="frozen-candidate", lean="NahmDR.lam",
     checked_by=["tools/test_mirror.py (exact agreement with the reference for Psi_1..Psi_5)"],
     notes="Largest misformalization risk: review U_n, the covariance and the log step by hand.")
node("def.jointField", "definition", "Section 3", status="frozen-candidate", lean="NahmDR.jointField")
node("def.rows", "definition", "Table 6, pp. 156-157", status="frozen-candidate", lean="NahmDR.Row",
     notes="Caps, orders and D24 flags; counts checked by decide in Rows.lean.")
node("thm.2.2", "statement", "Theorem 2.2, pp. 10-11", ["def.lam", "def.jointField"], status="frozen-candidate",
     lean="NahmDR.degree_reduction", notes="Proof = assembly instantiated with the entry map and 29 row bounds.")

# Layer 1: assembly and entry
node("asm.abstract", "lemma", "Section 25", ["def.rows"], status="proved-uncompiled", lean="NahmDR.assembly")
node("entry.transport", "lemma", "Prop. 19.1, (19.2), Sec. 19.1",
     checked_by=["transport_S.py", "transport.py", "transport_spec.py", "word_I.py", "transport_aux.py"],
     notes="Legal moves preserve K, D != 0, the signed equations and lambda_1..lambda_5 (up to sign).")
node("entry.canonical", "lemma", "Sec. 19.2, (19.5)", ["entry.transport"], checked_by=["canonical_words.py"])
node("entry.graph7", "computation", "Sec. 19.3", ["entry.transport"], checked_by=["graph7.py", "strata7.py"],
     notes="343 residues: 100 regular, 194 reach them, 147-domain, 2 zero-cubic classes.")
node("entry.casetree", "computation", "Secs. 19.2-19.4", ["entry.graph7", "entry.canonical"], checked_by=["case_tree.py"],
     notes="The decision tree has exactly the 29 rows of Table 6 as leaves. Valuation facts justifying branches (e.g. (19.4)) are written arguments.")
node("deg.count", "lemma", "Section 9, (9.1)", status="library",
     notes="[K:Q] = sum over places above 7 of e_p f_p. Mathlib: Ideal.sum_ramification_inertia (check at the pinned commit).")
node("deg.norms", "lemma", "Section 9", ["deg.count"], notes="Residue-field norm conditions; the four {0,3,6} fibres are a written argument.")

# Library gaps
node("lib.hensel2", "library", "Sections 10-14", notes="Two-variable Hensel / implicit-function argument over a complete DVR.")
node("lib.weierstrass", "library", "Sections 14, 20", notes="Weierstrass preparation in the form used (check what Mathlib has).")
node("lib.newton", "library", "Sections 7, 11, 14", notes="Newton polygons / polytopes and local intersection length of plane curves.")
node("lib.interval", "library", "Section 18", notes="Verified interval or Taylor-model arithmetic for the box search.")

# Shared local inputs
node("loc.canonical", "lemma", "Sections 10-11 (Lemma 11.2, Thm 11.3, Secs. 11.4-11.28)",
     ["entry.casetree", "deg.count", "lib.hensel2", "lib.newton"],
     checked_by=["canon_census.py", "sixfibres.py", "canon_shiftpole.py", "flat_locus.py", "canon_nonunit.py",
                 "canon_identities.py", "weighted_cj.py", "canon_charts.py"],
     notes="Written parts not machine-checked: a_{n,k} table (Prop 11.20), first-normal census (11.6), 400 transverse directions (11.38), flat census (11.42).")
node("loc.r3", "lemma", "Secs. 11.29-11.47, Section 21", ["loc.canonical"], checked_by=["r3_census.py", "r3_more.py"])
node("loc.census13", "lemma", "Section 13", ["deg.count"], checked_by=["cusp_census.py", "branch1.py", "cusp_invariance.py"])
node("loc.cusp14", "lemma", "Section 14 (Lemmas 14.17-14.19, Props 14.15-14.16)", ["loc.census13", "lib.weierstrass", "lib.newton"],
     checked_by=["mixed18.py", "centres146.py"], notes="Lemmas 14.17-14.19 are written arguments.")
node("loc.taylor18", "lemma", "Section 18 (Thm 18.5)", ["lib.interval"], notes="Taylor estimates: written argument, not machine-checked.")
node("loc.box1420", "computation", "Thm 14.20, Table 5", ["loc.taylor18", "loc.cusp14"], checked_by=["boxsearch.py", "qbox.py", "endpoints.py"],
     notes="82 pairs die at depth 2; 32 keep exactly their 64 endpoint boxes.")
node("loc.zerocoupling", "lemma", "Section 12 (Lemmas 12.1, 12.2, 12.4)", ["deg.norms"], checked_by=["zero_coupling.py"],
     notes="Parity and mod-nine arguments for the finite exceptions; lemmas are written arguments.")
node("loc.curves", "lemma", "Sections 16, 21 (P3 argument)", ["deg.count"], checked_by=["dunit_all.py", "dunit_summary.py"],
     notes="The P3 treatment of the 428 curve fibres is a written argument.")
node("loc.z0", "lemma", "Sections 15-17, 20", ["lib.weierstrass", "deg.count"],
     checked_by=["z0_identities.py", "z0_weighted.py", "tensors.py", "run_cert.py", "dunit0.py"],
     notes="R1.int certificate: 12 005 records x 7^6 second-digit vectors = 1 412 376 245 tests; affine in the digits mod 49.")
node("loc.spole22", "lemma", "Section 22", ["deg.norms", "entry.graph7"], notes="Four-unit shift poles; written argument.")
node("loc.r147", "lemma", "Section 23 (Thm 23.1)", ["loc.spole22"], notes="Bound three on the 147-residue domain.")
node("loc.z0pole", "lemma", "Section 24 (Thm 24.8)", ["loc.spole22", "loc.z0"], notes="Uses D24 to exclude 42 | e_p.")
node("loc.families", "lemma", "Sections 6-7 (Prop 6.1, Props 7.5-7.6)", ["lib.newton"], checked_by=["exact_families.py", "exact_cells.py"],
     notes="Digit trees (7.4-7.5) and the sampled cells (Prop 7.4) are written or sampled; see the checker README.")

# The 29 rows
rows = [
 ("E0", 3, 4, False, ["loc.families"], "Section 8 (Prop 8.1): direct proof; uses only lambda_1"),
 ("E1a.T", 4, 4, False, ["loc.families"], "Section 7, Prop 6.1: exact family T"),
 ("E1a.H", 4, 4, False, ["loc.families"], "Section 7, Prop 6.1: exact family H"),
 ("E1a.E1", 1, 4, False, ["loc.families"], "row sums one: the point is rational"),
] + [(f"E1b.{s}", c, 4, dd, ["loc.canonical"], "Sections 10-11: canonical valuation chart") for s, c, dd in [
     ("u.int", 4, False), ("u.pole", 4, False), ("u.tpole", 4, True), ("n.int", 4, True), ("n.pole", 2, False),
     ("n.tpole.int", 4, True), ("n.tpole.Rpole", 4, True), ("n.tpole.JKpole.nonbalanced", 4, True),
     ("n.tpole.JKpole.balanced", 4, True)]
] + [(f"E1b.neg->n.{s}", c, 4, dd, ["loc.canonical", "entry.canonical"], "reciprocity (19.5), then Section 11") for s, c, dd in [
     ("int", 4, True), ("pole", 2, False), ("tpole.int", 4, True), ("tpole.Rpole", 4, True),
     ("tpole.JK.nonbalanced", 4, True), ("tpole.JK.balanced", 4, True)]
] + [
 ("R3.int", 2, 4, True, ["loc.r3"], "canonical matrix-pole entry"),
 ("R3.pole", 2, 4, True, ["loc.r3"], "canonical matrix and shift poles"),
 ("U0.int", 4, 4, False, ["loc.cusp14", "loc.box1420"], "regular integral shifts (Section 14)"),
 ("U0.spole", 4, 5, False, ["loc.spole22"], "regular shift poles (Section 22); needs lambda_5"),
 ("U1.simple.int", 4, 4, False, ["loc.census13", "loc.cusp14", "loc.curves"], "simple determinant centres"),
 ("U1.repeated.int", 4, 4, False, ["loc.census13", "loc.cusp14", "loc.curves"], "repeated determinant centres"),
 ("U1.bzero.int", 4, 4, False, ["loc.zerocoupling"], "zero-coupling residue (Section 12)"),
 ("R1.int", 4, 4, True, ["loc.z0"], "zero-cubic integral shifts (Sections 15-17, 20)"),
 ("R1.pole", 4, 5, True, ["loc.z0pole"], "zero-cubic shift poles (Section 24); needs lambda_5"),
 ("R2", 3, 4, False, ["loc.r147"], "remaining 147 shift-pole residues (Section 23)"),
]
assert len(rows) == 29 and sum(r[3] for r in rows) == 15 and sorted(r[1] for r in rows).count(4) == 22
for name, cap, order, d24, deps, main in rows:
    node(f"row.{name}", "row", "Table 6: " + main, ["entry.casetree", "deg.count"] + deps,
         notes=f"cap {cap}, coefficient order {order}, uses D24: {'yes' if d24 else 'no'}")
node("thm.2.2.proof", "proof", "Section 25", ["thm.2.2", "asm.abstract", "entry.casetree"] + [f"row.{r[0]}" for r in rows])
ids = {n["id"] for n in N}
for n in N:
    for d in n["depends_on"]: assert d in ids, (n["id"], d)
json.dump(dict(paper="arXiv:2611.12868, version of 8 November 2026", target="Theorem 2.2 (24 -> 4)",
               nodes=N), open(OUT, "w"), indent=1, ensure_ascii=False)
print(len(N), "nodes;", sum(n["kind"] == "row" for n in N), "rows")
