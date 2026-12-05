import NahmDR
import NahmDR.LamOne
import NahmDR.Graph7
import NahmDR.RowE0
import NahmDR.ReflectJ
import NahmDR.RowE1
import NahmDR.CalcCorrect
import NahmDR.FamilyOne
import NahmDR.FamilyTInt
import NahmDR.Branch7
import NahmDR.Disc7
import NahmDR.Lemma11
import NahmDR.Depth11
import NahmDR.Chart1
import NahmDR.Thm1114
import NahmDR.Ncap
import NahmDR.Units7
import NahmDR.Excl7
import NahmDR.UPlace
import NahmDR.TPlace
import NahmDR.NUInt
import NahmDR.HPos
import NahmDR.UCap
import NahmDR.UFlat
import NahmDR.UProd
import NahmDR.RowNeg
import NahmDR.Univ5Data
import NahmDR.Univ5Calc
import NahmDR.Top5
import NahmDR.Lead5
import NahmDR.Deriv7
import NahmDR.Cen22Data
import NahmDR.Cen22
import NahmDR.Unit22
import NahmDR.Trunc22
import NahmDR.Norm22Data
import NahmDR.Norm22
import NahmDR.Norm22Fam
import NahmDR.Lemma223
import NahmDR.Thm221
import NahmDR.End24c
import NahmDR.Deep24
import NahmDR.Conic24
import NahmDR.Thm241
import NahmDR.BP24Fld
import NahmDR.BP24Deep
import NahmDR.BP24Ent
import NahmDR.BP24Fin
import NahmDR.Ent24Unit
import NahmDR.Ent24Mid
import NahmDR.Conj24
import NahmDR.Ent24Soft
import NahmDR.Ent24Elim
import NahmDR.Ent24Pair
import NahmDR.Ent24Uniq
import NahmDR.Ent24Excl
import NahmDR.Seg24
import NahmDR.Ent24Deep
import NahmDR.Ent24Rank
import NahmDR.FP24Census
import NahmDR.FP24Data0
import NahmDR.FP24Data1
import NahmDR.FP24Data2
import NahmDR.FP24Data3
import NahmDR.FP24Res
import NahmDR.FP24Fld
import NahmDR.Asm24
import NahmDR.Thm248
import NahmDR.Cusp24Deep
import NahmDR.Int24Thm
import NahmDR.Pos24Thm
import NahmDR.Thm24Int
import NahmDR.Pole14
import NahmDR.InvI
import NahmDR.Thm231
import NahmDR.Thm163
import NahmDR.U1SPole
import NahmDR.Rep14
import NahmDR.R3
import NahmDR.CanU5
import NahmDR.CanI4
import NahmDR.CanT2
import NahmDR.NInt
import NahmDR.QuintT
import NahmDR.FamilyH

/-!
# Axiom audit

Build with `lake build NahmDR.Audit`. Each line prints the axioms a result depends on.
Expected: only Lean's standard axioms (`propext`, `Classical.choice`, `Quot.sound`) or none.
(`degree_reduction` showed `sorryAx` until its proof was added on 4 December 2026; the audit of the
proof is `AuditFinal.lean`.) Results checked by
compiled evaluation (`native_decide`) also show `Lean.ofReduceBool` and `Lean.trustCompiler`:
`famT_Q_check`, `famT_degAll`, `Q_int7`, `famT_table` and everything that uses them
(`famT_int_depth0`), and likewise the `UData` and `TData` checks and the theorems built on them
(`UPlace`, `TPoint`, `TPlace`, `NUInt`, `HPos`), and the `UTopData` and `UCensusData` checks
and the theorems built on them (`UTop`, `UCensus`, `UCapFacts`, `UCap`), and the `UnivData`
check, `UFlat.redChk_ok` and the theorems built on them (`UFlat`), and the `UnivProdData` check and
the theorems built on it (`UProd`), and the `RecipData` check and the theorems built on it
(`Recip.Psi_recip`, `Recip.lam_recip`, `Recip.lam_recip_one`, `RowNeg.finrank_le_two_neg_pole`).
The `Univ5Data` check (`Univ5.univ5Checks_ok`) is also a `native_decide` step.
`Univ.eval_PsiU`, `Univ5.eval_Psi5`, `FlatExtra.flat_extra`, `ProdExtra.prod_extra`, `UProd.eval_cancelXW`,
`Recip.eval_cancel3`, `Recip.hessDet_recip`, `RowNeg.star_E2` and `RowNeg.adjoin_star` use only
the standard axioms. So does the derivation checker (`Deriv7.run_sound`, `Deriv7.run_empty`,
`Deriv7.run_point`). The leading census of Lemma 22.3 (`Cen22.censusAll_ok`, `Cen22.chartChk_ok`)
is a `native_decide` step, and `Cen22.fib_ok`, `Cen22.fibre_point` and `Cen22.leading_point` use it
(`Cen22.chart_small` and `Cen22.leading_point` also use the `Univ5Data` and `Top5Data` checks).
`Unit22.unit_unique`, `Unit22.unit_embeddings_le_one` and the first-order expansion
(`Trunc22.approx_substAllJ`, `Trunc22.approx_subs0`) use only the standard axioms. The normal census
of Lemma 22.3 (`Norm22.famAll_sum`, `Norm22.famAll_prod`, `Norm22.famAll_dual`,
`Norm22.baseChk_ok`, `Norm22.famOfChk_ok`, `Norm22.curveChk_ok`) is a `native_decide` step, and
`Norm22.normal_dir`, `Norm22.phaseA`, the family theorems (`Norm22.sum_point`,
`Norm22.prod_point`, `Norm22.dual_point`) and Lemma 22.3 itself (`Lemma223.place_pair`,
`Lemma223.det_unit_embeddings_le_one`) use it, together with the leading census and the
`Univ5Data` and `Top5Data` checks.
Theorem 22.1 (row `U0.spole`): the checks of the weighted forms (`Wt22.baseW_ok`,
`Wt22.wtChk_all`), of the deep places (`Deep22.tabChk_ok`, `chkT_ok`, `chkW_ok`, `chkI_ok`,
`chkL_ok`, `chkZ_ok`, `chkR3_ok`, `chkR4_ok`), of the interface (`Iface22.ifaceChk_ok`), of the
ramified boundary for `k = 1` (`Bdry22.bdryChk_ok`) and of the norm test (`Norm5.norm5Chk_ok`,
`Norm5.regChk_ok`) are `native_decide` steps, and the theorems built on them use them:
`Wt22.weighted`, `Wt22.err_le`, `Deep22.deep_abs`, `Deep22.deep_chart`, `Bdry22.deep_chart7`,
`Iface22.shallow_chart`, `Iface22.iface_point`, `Iface22.iface_unique`, `Norm5.norm5`,
`Asm22.core_le_four`, `Thm221.embeddings_core` and `Thm221.finrank_le_four` (which also uses
Lemma 22.3). The cubic and its discriminant (`Cubic22.disc_identity`, `Cubic22.simple_root_q`),
the local length at a soft point (`Soft22.soft_eq`, `Soft22.J2`, `Soft22.J3`,
`Soft22.soft_core`), the residue ring (`Res22.res_eq`, `Res22.k7_charP`, `Res22.φ7_injective`),
the counting lemma `Norm5.count5`, and the facts about global units
(`Thm221.norm_le_one_of_isIntegral`, `Thm221.unit_norm_emb`, `Thm221.unit_prod_emb`) use only
the standard axioms.
Row `R1.int`, Section 17 (`‖tr‖ ≤ 1`): the census of the conic supports (`Con24.censusOK_ok`), the
uniqueness data (`Con24.uChk_ok`), the `R1` census (`Con24.r1OK_ok`), the leading literals
(`Con24.chkP1_ok` … `Con24.chkP4_ok`, `Con24.chkQ_ok`, `Con24.chkB3_ok`, `Con24.chkB4_ok`) and the
two-variable literals (`Con24.chk2H1_ok` … `Con24.chk2H4_ok`), the determinant-unit chart
(`Con24.ucChk_ok`) and census (`Con24.UC.uCenOK_ok`), and the flat fibres (`Con24.flatOK_ok`,
`Con24.jacOK_ok`, `Con24.locusOK_ok`) are `native_decide` steps, and the theorems built on them use
them, up to `Asm24.pos_finrank`, `Asm24.int_finrank`, `Asm24.zero_cubic_int` and
`Asm24.zero_cubic_int_J`. The Gauss norm over `k₇`
(`GaussN.gauss`, `GaussN.redP_eq`) uses only the standard axioms.
Row `U0.int`, Section 14 (regular residues, integral shifts): the determinant-unit census
(`DU14.dataOK_ok`, `DU14.census_all`, `DU14.matOK_regular`), the jet census of the 100 regular
matrices (`Cen14J.cen14j_1` … `Cen14J.cen14j_6`, `Int14.mats_all`, `Int14.mats_length`,
`Int14.mats_digits`), the location census (`Loc14.locOK_all`, `Loc14.regsCovered_ok`), the
single-point tests `T₂` and `Tr` (`Cen14.ratEnts_ok`, `Cen14Q.qEnts_ok`, `Cen14E.rat_e`,
`Cen14E.q_e`, `Cen14C.rat_c`, `Cen14C.q_c`), the non-Eisenstein centres and the bridge between the
censuses (`Cen14N.nonEnts_ok`, `Cen14N.bridge_ok`) are `native_decide` steps, and the theorems
built on them use them, up to `Int14.finrank_le_four_int`, `Pole14.finrank_le_four_pole` and
`Pole14.finrank_le_four_reg`.
Proposition 19.1 for `T₁` and `I` (Section 19.1): the checks on the universal `Ψⱼ`
(`T1.seqOK_orig`, `T1.seqOK_star`, `T1.t1Chk_le4`, `T1.t1Chk5_1` … `T1.t1Chk5_5`) and the check of
the literal `Ψ₅` (`T1.psi5Parts_ok`) are `native_decide` steps, and the theorems built on them
use them, up to `T1.lam_T1`, `T1.lam_T1_one`, `InvI.lam_I` and `InvI.lam_I_one`.
Row `R2`, Section 23 (Theorem 23.1): the leading census (`Cen23.census23All_ok`), the normal
censuses (`Norm23.census_sum23`, `Norm23.census_prod23`, `Norm23.census_dual23`,
`Norm23.curveChk23_ok`, `Norm23.famAll_sum23`, `Norm23.famAll_prod23`, `Norm23.famAll_dual23`),
the mixed censuses of the flat fibres (`Mix23.mixAll_p1`, `Mix23.mixAll_p2`, `Mix23.mixAll_s1`),
the checks of Lemmas 23.5 and 23.6 (`Con23.conChk_all`, `Con23.conChk_ok`), of the fold exclusion
(`FoldX23.foldX23_ok`), of the caps (`Cap23.capAll_ok`, `Cap23.sixChk_ok`), of Theorem 23.4
(`R2.crit_low`, `R2.fold_low`, `R2.kst_ok`, `R2.lj_ok`, …), of the norm table
(`Cyc23.nuTwoChk_all`) and the small residue facts of `Asm23a`, `Asm23b`, `Asm23c` are
`native_decide` steps, and the theorems built on them use them, up to
`Lemma238.det_unit_embeddings_le_one23`, `Asm23.core_bunit`, `Asm23.core_bzero` and
`Thm231.finrank_le_four23`.
Theorem 16.3 (the 428 integral curve fibres, Section 16): the first-order censuses on the
charts of the exact loci, the zero centre and the half-shift representatives
(`Sec16.famAllZ_L3`, `Sec16.famAllW_L3`, `Sec16.famAllW_L1`, `Sec16.famAllX_L4`,
`Sec16.famAllX_L2`, `Sec16.famAllX_ZC`, `Sec16.famAllH_HS0`, `Sec16.famAllH_HS4`,
`Sec16.famAllH_HS3`, `Sec16.famAll3_HS3d`), the moves of the 428 fibres
(`Sec16.fibWords_ok`) and the checks at the representatives (`Sec16.T163.chk_onc_ZC` …,
`Sec16.T163.chk_iso_10` …) are `native_decide` steps, and the theorems built on them use them,
up to the card lemmas (`Sec16.card_L1`, `Sec16.card_L2`, `Sec16.card_L3`, `Sec16.card_L4`,
`Sec16.card_ZC`, `Sec16.card_HS`, `Sec16.card_HS3`, `Sec16.card_p0`) and `Sec16.T163.thm163`.
Lemma 16.2 (`Lem162.lemma162`, `Lem162.lemma162_zero`), the first-order expansion with the
`T·W` cancellation (`Trunc16.approx_substAllC`), the moves `S` and `J` of a field datum
(`Sec16.T163.kfacts_swap`, `Sec16.T163.kfacts_refl`) and the exact loci (`Sec16.T163.ex_XY1`,
`Sec16.T163.ex_G`, `Sec16.T163.ex_zero`) use only the standard axioms; the move `T₁`
(`Sec16.T163.kfacts_t1`, `Sec16.T163.kf_word`) uses the coefficient transport of
Proposition 19.1 (`T1.lam_T1`), whose data are `native_decide` steps.
Row `U1.simple.int` (Section 14, the 76 uncovered simple residues): the census of the residues
(`U1S.mats76_length`, `U1S.mats76_cen`, `U1S.mats76_loc`, `U1S.mats76_cover`,
`U1S.mats76_cov`, `U1S.mats76_flags`), the determinant-unit census at the five representatives
(`U1S.cen76_1` … `U1S.cen76_5`), the transport and the five-point fibres (`U1S.transOK_ok`,
`U1S.five32_ok`) are `native_decide` steps, and the theorems built on them use them, up to
`U1S.finrank_le_four_int76`, `U1S.finrank_le_four_pole76` and `U1S.finrank_le_four_simple76`
(which also use Theorem 16.3).
Row `U1.repeated.int` (Section 14, the 22 uncovered residues of the repeated-root stratum): the
census at the two representatives (`Rep14.rep_ok1`, `Rep14.rep_ok2`), the transport and the
centre checks (`Rep14.transOK22_ok`, `Rep14.poleOK22_ok`, `Rep14.rep22_cover`) and the computation
of Proposition 14.15 (`Mix14.mix_cen`, `Mix14.mix_du`, `Mix14.mix_final1` … `Mix14.mix_final3`,
`Mix14.intPsiOK_ok`) are `native_decide` steps, and the theorems built on them use them, up to
`Mix14.mix_false`, `Rep14.rep_card`, `Rep14.finrank_le_four_rep_int`,
`Rep14.finrank_le_four_rep_pole` and `Rep14.finrank_le_four_repeated22`. The moves of a field
datum without determinant units (`Rep14.rfacts_swap`, `Rep14.rfacts_refl`) and the count in `κ₇`
(`Rep14.rep_count`) use only the standard axioms; `Rep14.rfacts_t1` and `Rep14.rf_word` use the
coefficient transport of Proposition 19.1.
Rows `R3.int`, `R3.pole`: the local-unit copies (`LUBP`, `LUEnt`, `LUAsm`, `R3`) use the checks of
Section 24 and of row `R1.int` through the results they copy, up to `Asm24.r3_finrank`.
Row `E1b.u.pole`: `CanU.certs_ok`, `CanU.simpleCOK_ok`, `CanU.route3OK_ok`, `CanU.simpleCneOK_ok`,
`CanU.repChkOK_ok`, `CanU.sq_four`, `CanU.repOrSimpleOK_ok` are `native_decide` steps (with the
censuses of Lemmas 22.3 and 23.8), up to `CanU.canon_pole_finrank`.
Row `E1b.u.int`: the censuses `Rep2.rep2_ok1`, `Rep2.rep2_ok2`, `Rep2.capOK2_ok`, `Q4.q4_ok1` …
`Q4.q4_ok4`, `U1S.canon5OK_ok` and `CanU.int3OK_ok` are `native_decide` steps (with those of rows
`U0.int`, `U1.simple.int`, `U1.repeated.int` and Theorem 16.3), up to `Q4.five_canon` and
`CanU.canon_int_finrank`.
Row `E1b.u.tpole`: the stripped census `CanT.matz100`, `CanT.no5OK_ok` and `CanT.inM100` are
`native_decide` steps (with Theorem 16.3 and Lemma 23.8), up to `CanT.canon_tpole_finrank`;
the move `I` (`CanT.nahm_I`, `CanT.hessDet_I`) uses only the standard axioms.
Row `E1b.n.int`: the stripped census `NInt.matn0` … `NInt.matn6`, the cubic checks `NInt.cubA`,
`NInt.cubB`, `NInt.certA3` … `NInt.certB5`, `NInt.leafA3` … `NInt.leafB5` and `NInt.no5nOK_ok` are
`native_decide` steps (with Theorem 16.3 and the checks behind `HPos`), up to
`NInt.n_int_finrank`; Lemma 12.4 (`Lag3.lag3`, `Mod9.perp_place`, `Mod9.mod9_obstruction`) uses
only the standard axioms.
-/

#print axioms NahmDR.card_rows
#print axioms NahmDR.cap_le_four
#print axioms NahmDR.cap_counts
#print axioms NahmDR.order_five_rows
#print axioms NahmDR.d24_count
#print axioms NahmDR.assembly
#print axioms NahmDR.degree_reduction
#print axioms NahmDR.Tcoeff_zero
#print axioms NahmDR.lam_one
#print axioms NahmDR.lam_one_check₁
#print axioms NahmDR.lam_one_check₂
#print axioms NahmDR.Graph7.reaches_iff
#print axioms NahmDR.Graph7.card_covered
#print axioms NahmDR.Graph7.card_simple
#print axioms NahmDR.Graph7.card_repeated
#print axioms NahmDR.Graph7.zeroCubic_eq
#print axioms NahmDR.Graph7.moveT_inverse
#print axioms NahmDR.row_E0
#print axioms NahmDR.lam_swap
#print axioms NahmDR.map_lam
#print axioms NahmDR.expSeq_add
#print axioms NahmDR.logSeq_mul
#print axioms NahmDR.lam_reflect
#print axioms NahmDR.Psi_reflect
#print axioms NahmDR.nahm_point_unique
#print axioms NahmDR.nahm_point_symm
#print axioms NahmDR.row_E1a_E1
#print axioms NahmDR.Calc.bernTab_eq
#print axioms NahmDR.Calc.PsiL_correct
#print axioms NahmDR.FamilyOne.famT_check
#print axioms NahmDR.FamilyOne.famH_check
#print axioms NahmDR.FamilyOne.famT_first
#print axioms NahmDR.FamilyOne.famH_first
#print axioms NahmDR.FamilyOne.rat_sq_add_sq_ne
#print axioms NahmDR.FamilyOne.FTpoly_ne_zero
#print axioms NahmDR.FamilyOne.FHpoly_ne_zero
#print axioms NahmDR.FamilyOne.famT_finrank_le_five
#print axioms NahmDR.FamilyOne.famH_finrank_le_six
#print axioms NahmDR.FPoly.natDegree_le_of_certOK
#print axioms NahmDR.Residue7.minpoly_map_dvd
#print axioms NahmDR.Residue7.finrank_le_of_checkPs
#print axioms NahmDR.FamilyT.famT_Q_check
#print axioms NahmDR.FamilyT.famT_degAll
#print axioms NahmDR.FamilyT.Q_int7
#print axioms NahmDR.FamilyT.famT_table
#print axioms NahmDR.FamilyT.famT_rel
#print axioms NahmDR.FamilyT.famT_int_depth0
#print axioms NahmDR.Strassmann.card_roots_O7_le
#print axioms NahmDR.StrassmannC.card_zeros_le
#print axioms NahmDR.StrassmannC.card_zeros_le_of_radius
#print axioms NahmDR.Strassmann.card_zeros_C7_le
#print axioms NahmDR.Branch7.eq_of_pow_eq_pow
#print axioms NahmDR.Branch7.br_pow
#print axioms NahmDR.Branch7.eq_br
#print axioms NahmDR.Branch7.coe_eval₂Hom_eq_ev
#print axioms NahmDR.Branch7.card_embeddings
#print axioms NahmDR.Branch7.embedding_ext
#print axioms NahmDR.Branch7.card_filter_le
#print axioms NahmDR.Branch7.finrank_le_card
#print axioms NahmDR.Gauss7.six_mul_padicValNat_le
#print axioms NahmDR.Gauss7.choose_absorb
#print axioms NahmDR.Gauss7.h_mul_uCoeff
#print axioms NahmDR.Gauss7.norm_uCoeff_le
#print axioms NahmDR.Gauss7.norm_uCoeff_mul_lt
#print axioms NahmDR.Gauss7.one_sub_br
#print axioms NahmDR.Gauss7.mem_smallIdeal
#print axioms NahmDR.Gauss7.coe_evO_eq_ev
#print axioms NahmDR.Gauss7.Useries_sub_one_mem
#print axioms NahmDR.Gauss7.coe_evO_Useries
#print axioms NahmDR.Gauss7.card_zeros_le_of_principal
#print axioms NahmDR.Shift11.lamOne_free
#print axioms NahmDR.Shift11.first_eq
#print axioms NahmDR.Gauss7.exists_norm_btwn
#print axioms NahmDR.Gauss7.norm_FB_ge
#print axioms NahmDR.Gauss7.Useries_mem_geomRing
#print axioms NahmDR.Lemma11.eSeq_lt
#print axioms NahmDR.Lemma11.ev_aSeq
#print axioms NahmDR.Lemma11.nonunit_card_le_two
#print axioms NahmDR.Depth11.pow7_val_lt
#print axioms NahmDR.Depth11.pow7_val_gt
#print axioms NahmDR.Depth11.norm_pow_seven_sub_one_lt
#print axioms NahmDR.Depth11.norm_br_sub_one_eq
#print axioms NahmDR.Depth11.depth_cases
#print axioms NahmDR.Chart1.Ecert_ok
#print axioms NahmDR.Chart1.chart1_identity
#print axioms NahmDR.Chart1.chart1_eq
#print axioms NahmDR.Chart1.exponent_gt
#print axioms NahmDR.Chart1.norm_E24_lt
#print axioms NahmDR.Chart1.sum_ne_zero_of_unique
#print axioms NahmDR.Chart1.chart1_absurd
#print axioms NahmDR.Chart2.Gcert_ok
#print axioms NahmDR.Chart2.chart2_identity
#print axioms NahmDR.Chart2.chart2_eq
#print axioms NahmDR.Chart2.exponent2_gt
#print axioms NahmDR.Chart2.norm_G24_lt
#print axioms NahmDR.Chart2.sum4_ne_zero
#print axioms NahmDR.Chart2.chart2_absurd
#print axioms NahmDR.Thm1114.norm_h_eq
#print axioms NahmDR.Thm1114.w_gt_sixth
#print axioms NahmDR.Thm1114.seven_mul_norm_pow_six_lt
#print axioms NahmDR.Ncap.nonunit_embeddings_le_two
#print axioms NahmDR.Units7.log_relation
#print axioms NahmDR.Units7.norm_rel_of_eqs
#print axioms NahmDR.Units7.nonunit_embeddings_le_two'
#print axioms NahmDR.Units7.rel_of_eqs
#print axioms NahmDR.Units7.branch_of_eqs
#print axioms NahmDR.Excl7.pfree_split
#print axioms NahmDR.Excl7.nonunit_point_absurd
#print axioms NahmDR.Excl7.norm_one_add_X_eq
#print axioms NahmDR.Excl7.no_nonunit_of_shift_bounds
#print axioms NahmDR.UData.psi_split
#print axioms NahmDR.UData.top_split
#print axioms NahmDR.UData.lists_ok
#print axioms NahmDR.UData.can_degAll
#print axioms NahmDR.UPlace.norm_eval_le_one
#print axioms NahmDR.UPlace.psi_expand
#print axioms NahmDR.UPlace.upoint_shift
#print axioms NahmDR.UPlace.upoint_psi1_le
#print axioms NahmDR.UPlace.no_nonunit_of_unit_place
#print axioms NahmDR.TData.deg3
#print axioms NahmDR.TData.tid
#print axioms NahmDR.TData.rok
#print axioms NahmDR.TData.psi3_eval
#print axioms NahmDR.TPoint.tpoint_bounds
#print axioms NahmDR.TCount.card_le_two
#print axioms NahmDR.TCount.tcore
#print axioms NahmDR.TPlace.tplace_at
#print axioms NahmDR.TPlace.t_embeddings_le_two
#print axioms NahmDR.TPlace.no_nonunit_of_tplace
#print axioms NahmDR.TPlace.no_unit_of_tplace
#print axioms NahmDR.NUInt.nonunit_point_absurd_int
#print axioms NahmDR.NUInt.no_nonunit_of_int_bounds
#print axioms NahmDR.NUInt.no_nonunit_of_unit_place_int
#print axioms NahmDR.HPos.place_trichotomy
#print axioms NahmDR.HPos.finrank_le_two_of_ucap
#print axioms NahmDR.UCount.ucore
#print axioms NahmDR.UCount.u_embeddings_le_one
#print axioms NahmDR.UTopData.rem12_ok
#print axioms NahmDR.UTopData.rem3_ok
#print axioms NahmDR.UTop.upoint_top
#print axioms NahmDR.UTop.upoint_residue
#print axioms NahmDR.UCensusData.certs_ok
#print axioms NahmDR.UCensusData.LC_int
#print axioms NahmDR.UCensus.census_point
#print axioms NahmDR.UCap.ufacts
#print axioms NahmDR.UCap.u_card_le_one
#print axioms NahmDR.UCap.finrank_le_two_pole
#print axioms NahmDR.Univ.eval_PsiU
#print axioms NahmDR.Univ.eval_substAll
#print axioms NahmDR.Univ.eval_eHomog
#print axioms NahmDR.Univ.norm_flat_lt
#print axioms NahmDR.Univ.allChecks_ok
#print axioms NahmDR.Univ.checks_split
#print axioms NahmDR.FlatExtra.teich_root
#print axioms NahmDR.FlatExtra.frob_root
#print axioms NahmDR.FlatExtra.flat_extra
#print axioms NahmDR.UFlat.redChk_ok
#print axioms NahmDR.UFlat.flat_row
#print axioms NahmDR.UFlat.lin_alg
#print axioms NahmDR.UFlat.flat_point
#print axioms NahmDR.UFlat.flat_place
#print axioms NahmDR.UFlat.u_card_le_one_flat
#print axioms NahmDR.UFlat.u_card_le_one'
#print axioms NahmDR.UFlat.finrank_le_two_pole'
#print axioms NahmDR.ProdExtra.binom_zpow
#print axioms NahmDR.ProdExtra.unram_bound_prod
#print axioms NahmDR.ProdExtra.prod_extra
#print axioms NahmDR.Univ.prodChecks_ok
#print axioms NahmDR.Univ.prodChecks_split
#print axioms NahmDR.UProd.eval_cancelXW
#print axioms NahmDR.UProd.eval_substAll'
#print axioms NahmDR.UProd.eval_Lprod
#print axioms NahmDR.UProd.prod_row
#print axioms NahmDR.UProd.prod_point
#print axioms NahmDR.UProd.prod_place
#print axioms NahmDR.UProd.u_card_le_one_prod
#print axioms NahmDR.UProd.u_card_le_one_all
#print axioms NahmDR.UProd.finrank_le_two_pole_all
#print axioms NahmDR.Univ.recipChecks_ok
#print axioms NahmDR.Univ.recipChecks_split
#print axioms NahmDR.Recip.eval_cancel3
#print axioms NahmDR.Recip.eval_pad
#print axioms NahmDR.Recip.hessDet_recip
#print axioms NahmDR.Recip.Psi_recip
#print axioms NahmDR.Recip.Psi_recip_one
#print axioms NahmDR.Recip.lam_recip
#print axioms NahmDR.Recip.lam_recip_one
#print axioms NahmDR.RowNeg.root_one
#print axioms NahmDR.RowNeg.e1_aux
#print axioms NahmDR.RowNeg.star_E2
#print axioms NahmDR.RowNeg.adjoin_star
#print axioms NahmDR.RowNeg.finrank_le_two_neg_pole
#print axioms NahmDR.Univ5.univ5Checks_ok
#print axioms NahmDR.Univ5.univ5_split
#print axioms NahmDR.Univ5.eval_mulL
#print axioms NahmDR.Univ5.lam_five
#print axioms NahmDR.Univ5.eval_Psi5
#print axioms NahmDR.Top5.eval_scaleBC_sPart
#print axioms NahmDR.Top5.psi_top_le
#print axioms NahmDR.Top5.top5Checks_ok
#print axioms NahmDR.Top5.top5_split
#print axioms NahmDR.Lead5.scaled_expand
#print axioms NahmDR.Lead5.psi_expand5
#print axioms NahmDR.Lead5.tops_sub_le
#print axioms NahmDR.Lead5.top_le_of_psi_zero
#print axioms NahmDR.Lead5.top_one_le
#print axioms NahmDR.Deriv7.step_sound
#print axioms NahmDR.Deriv7.run_sound
#print axioms NahmDR.Deriv7.run_empty
#print axioms NahmDR.Deriv7.run_point
#print axioms NahmDR.Cen22.censusAll_ok
#print axioms NahmDR.Cen22.chartChk_ok
#print axioms NahmDR.Cen22.eval_chartOf
#print axioms NahmDR.Cen22.eval_specF
#print axioms NahmDR.Cen22.fibCheckB_sound
#print axioms NahmDR.Cen22.fib_ok
#print axioms NahmDR.Cen22.fibre_point
#print axioms NahmDR.Cen22.chart_small
#print axioms NahmDR.Cen22.leading_point
#print axioms NahmDR.Unit22.unit_unique
#print axioms NahmDR.Unit22.unit_embeddings_le_one
#print axioms NahmDR.Trunc22.approx_substAllJ
#print axioms NahmDR.Trunc22.approx_subs0
#print axioms NahmDR.Norm22.famAll_sum
#print axioms NahmDR.Norm22.famAll_prod
#print axioms NahmDR.Norm22.famAll_dual
#print axioms NahmDR.Norm22.baseChk_ok
#print axioms NahmDR.Norm22.famOfChk_ok
#print axioms NahmDR.Norm22.curveChk_ok
#print axioms NahmDR.Norm22.fibre_small
#print axioms NahmDR.Norm22.normal_dir
#print axioms NahmDR.Norm22.phaseA
#print axioms NahmDR.Norm22.psi_hyps
#print axioms NahmDR.Norm22.curve_small
#print axioms NahmDR.Norm22.sum_point
#print axioms NahmDR.Norm22.prod_point
#print axioms NahmDR.Norm22.dual_point
#print axioms NahmDR.Lemma223.select_dir
#print axioms NahmDR.Lemma223.rho_int
#print axioms NahmDR.Lemma223.place_pair
#print axioms NahmDR.Lemma223.det_unit_embeddings_le_one
#print axioms NahmDR.Wt22.baseW_ok
#print axioms NahmDR.Wt22.wtChk_all
#print axioms NahmDR.Wt22.eval_nfOf
#print axioms NahmDR.Wt22.weighted
#print axioms NahmDR.Wt22.err_le
#print axioms NahmDR.Deep22.tabChk_ok
#print axioms NahmDR.Deep22.chkT_ok
#print axioms NahmDR.Deep22.chkW_ok
#print axioms NahmDR.Deep22.chkI_ok
#print axioms NahmDR.Deep22.chkL_ok
#print axioms NahmDR.Deep22.chkZ_ok
#print axioms NahmDR.Deep22.chkR3_ok
#print axioms NahmDR.Deep22.chkR4_ok
#print axioms NahmDR.Deep22.ramified
#print axioms NahmDR.Deep22.deep_abs
#print axioms NahmDR.Deep22.weighted_pt
#print axioms NahmDR.Deep22.deep_chart
#print axioms NahmDR.Deep22.deep_chart49
#print axioms NahmDR.Cubic22.disc_identity
#print axioms NahmDR.Cubic22.simple_root_q
#print axioms NahmDR.Soft22.soft_eq
#print axioms NahmDR.Soft22.J2
#print axioms NahmDR.Soft22.J3
#print axioms NahmDR.Soft22.soft_core
#print axioms NahmDR.Iface22.ifaceChk_ok
#print axioms NahmDR.Iface22.shallow_abs
#print axioms NahmDR.Iface22.iface_cubic_abs
#print axioms NahmDR.Iface22.iface_one_abs
#print axioms NahmDR.Iface22.uniq_abs
#print axioms NahmDR.Iface22.shallow_chart
#print axioms NahmDR.Iface22.iface_point
#print axioms NahmDR.Iface22.iface_unique
#print axioms NahmDR.Bdry22.bdryChk_ok
#print axioms NahmDR.Bdry22.bdry_err
#print axioms NahmDR.Bdry22.deep_chart7
#print axioms NahmDR.Res22.res_eq
#print axioms NahmDR.Res22.k7_charP
#print axioms NahmDR.Res22.φ7_injective
#print axioms NahmDR.Norm5.norm5Chk_ok
#print axioms NahmDR.Norm5.regChk_ok
#print axioms NahmDR.Norm5.count5
#print axioms NahmDR.Norm5.norm5
#print axioms NahmDR.Asm22.nonsoft_iface
#print axioms NahmDR.Asm22.unit_excl
#print axioms NahmDR.Asm22.core_le_four
#print axioms NahmDR.Thm221.norm_le_one_of_isIntegral
#print axioms NahmDR.Thm221.unit_norm_emb
#print axioms NahmDR.Thm221.prod_emb_eq_norm
#print axioms NahmDR.Thm221.unit_prod_emb
#print axioms NahmDR.Thm221.embeddings_core
#print axioms NahmDR.Thm221.finrank_le_four
#print axioms NahmDR.Val7.pow7_low
#print axioms NahmDR.Val7.pow7_high
#print axioms NahmDR.Val7.pow7_tie
#print axioms NahmDR.Val7.pow7_iter
#print axioms NahmDR.Val7.pow7_below
#print axioms NahmDR.Val7.exists_cross
#print axioms NahmDR.Val7.zpow_unit
#print axioms NahmDR.Val7.pow_lin
#print axioms NahmDR.Val7.binom_zpow2
#print axioms NahmDR.Val7.pu_of_pow
#print axioms NahmDR.Val7.val_rat
#print axioms NahmDR.Val7.rat_small
#print axioms NahmDR.End24.ints
#print axioms NahmDR.End24.first_id
#print axioms NahmDR.End24.second_id
#print axioms NahmDR.End24.W_pow
#print axioms NahmDR.End24.norm_U
#print axioms NahmDR.End24.norm_W
#print axioms NahmDR.End24.norm_G
#print axioms NahmDR.End24.depth
#print axioms NahmDR.M24.chk1_ok
#print axioms NahmDR.M24.chk2_ok
#print axioms NahmDR.M24.lamOne_Lam
#print axioms NahmDR.M24.Lam_N4c
#print axioms NahmDR.M24.lam_deep
#print axioms NahmDR.M24.eval_N4of
#print axioms NahmDR.M24.rem_lt
#print axioms NahmDR.M24.M4_val
#print axioms NahmDR.M24.M4b_val
#print axioms NahmDR.M24.case1
#print axioms NahmDR.M24.case2
#print axioms NahmDR.M24.eval_split2
#print axioms NahmDR.End24.Ctx.norms
#print axioms NahmDR.End24.Ctx.normQ
#print axioms NahmDR.End24.Ctx.case1
#print axioms NahmDR.End24.Ctx.case2
#print axioms NahmDR.End24.endpoint_gap
#print axioms NahmDR.Deep24.two_mul_padicValNat_le
#print axioms NahmDR.Deep24.norm_bs_wt
#print axioms NahmDR.Deep24.TS.mul
#print axioms NahmDR.Deep24.Bs_succ
#print axioms NahmDR.Deep24.tail_G
#print axioms NahmDR.Deep24.card_le_three_wt
#print axioms NahmDR.Deep24.cubic_deep
#print axioms NahmDR.Deep24.det_deep
#print axioms NahmDR.Deep24.deep_core
#print axioms NahmDR.Deep24.deep_count
#print axioms NahmDR.Conic24.N4c_conic
#print axioms NahmDR.Conic24.conic_eq
#print axioms NahmDR.Conic24.conicPoly_ne_zero
#print axioms NahmDR.Conic24.conic_finrank
#print axioms NahmDR.Soft24.softChk_two
#print axioms NahmDR.Soft24.softChk_three
#print axioms NahmDR.Soft24.softChk_four
#print axioms NahmDR.Soft24.approx_TS1
#print axioms NahmDR.Soft24.ap_hornS
#print axioms NahmDR.Soft24.approx_TS
#print axioms NahmDR.Soft24.gen_lt
#print axioms NahmDR.Soft24.face_false
#print axioms NahmDR.Soft24.face_close
#print axioms NahmDR.Soft24.hs_of
#print axioms NahmDR.Soft24.cases_false
#print axioms NahmDR.Soft24.soft_point_reduction
#print axioms NahmDR.BP.psiLit_ok
#print axioms NahmDR.BP.psiLitChk_ok
#print axioms NahmDR.BP.bpChk_ok
#print axioms NahmDR.BP.shapeChk_ok
#print axioms NahmDR.BP.resChk_ok
#print axioms NahmDR.BP.censusChk_ok
#print axioms NahmDR.BP.simpleChk_ok
#print axioms NahmDR.BP.Place.local_approx
#print axioms NahmDR.BP.wedges_zero
#print axioms NahmDR.BP.census_root
#print axioms NahmDR.BP.normal_dominant
#print axioms NahmDR.BP.residue_root
#print axioms NahmDR.BP.exists_dir
#print axioms NahmDR.BP.two_point
#print axioms NahmDR.BP.jac_zero
#print axioms NahmDR.BP.jac_sh
#print axioms NahmDR.BP.lift_unique
#print axioms NahmDR.BP.Chart.Q_zero
#print axioms NahmDR.BP.bp_core
#print axioms NahmDR.BP.bp_places
#print axioms NahmDR.BP.bp_field
#print axioms NahmDR.BP.bp_field_swap
#print axioms NahmDR.Ram24.ram_alt
#print axioms NahmDR.Ram24.ram_seventh
#print axioms NahmDR.Ram24.val_denom
#print axioms NahmDR.Ram24.val_denom_emb
#print axioms NahmDR.Frob24.fv_iter
#print axioms NahmDR.Frob24.fv_taylor
#print axioms NahmDR.Frob24.pow_top
#print axioms NahmDR.Frob24.part_one
#print axioms NahmDR.Frob24.frob_restriction
#print axioms NahmDR.Frob24.frob_restriction_val
#print axioms NahmDR.Per24.exists_period
#print axioms NahmDR.Per24.period_of_isIntegral
#print axioms NahmDR.Per24.period_emb
#print axioms NahmDR.BPDeep.BDeep.ints
#print axioms NahmDR.BPDeep.BDeep.not_deep
#print axioms NahmDR.BPDeep.deep_emb
#print axioms NahmDR.BP.a0Chk_ok
#print axioms NahmDR.BP.entChk_ok
#print axioms NahmDR.BP.lit_int
#print axioms NahmDR.BP.a0_empty
#print axioms NahmDR.BP.ent_unit
#print axioms NahmDR.BP.ka_facts
#print axioms NahmDR.BP.ka_le
#print axioms NahmDR.BP.ka_scaled
#print axioms NahmDR.BP.model_at
#print axioms NahmDR.BP.s_small
#print axioms NahmDR.BP.unit_L0
#print axioms NahmDR.BP.ent_mid
#print axioms NahmDR.BP.ent_R
#print axioms NahmDR.BP.dir_of
#print axioms NahmDR.BP.tauB_of
#print axioms NahmDR.BP.chart_pt
#print axioms NahmDR.BP.chart_emb
#print axioms NahmDR.BP.bp_closed
#print axioms NahmDR.BP.bp_closed_swap
#print axioms NahmDR.Ent24.a0Chk8_ok
#print axioms NahmDR.Ent24.fibre_empty
#print axioms NahmDR.Ent24.unit_row
#print axioms NahmDR.Ent24.midChk_ok
#print axioms NahmDR.Ent24.mid_facts
#print axioms NahmDR.Ent24.mid_forms
#print axioms NahmDR.Conj24.exists_conj_root
#print axioms NahmDR.Conj24.two_conj
#print axioms NahmDR.Conj24.val_padic
#print axioms NahmDR.Conj24.two_conj_val
#print axioms NahmDR.Ent24.redChk_ok
#print axioms NahmDR.Ent24.soft_excluded
#print axioms NahmDR.Ent24.mid_reduced
#print axioms NahmDR.Ent24.elimChk_ok
#print axioms NahmDR.Ent24.elim_forms
#print axioms NahmDR.Ent24.prChk_ok
#print axioms NahmDR.Ent24.shChk_ok
#print axioms NahmDR.Ent24.freeChk_ok
#print axioms NahmDR.Ent24.prCount_ok
#print axioms NahmDR.Ent24.cong_off
#print axioms NahmDR.Ent24.chkA_sound
#print axioms NahmDR.Ent24.shallow_empty
#print axioms NahmDR.Ent24.pair_unit
#print axioms NahmDR.Ent24.mid_row
#print axioms NahmDR.Ent24.ddChk_ok
#print axioms NahmDR.Ent24.jacChk_ok
#print axioms NahmDR.Ent24.jacCount_ok
#print axioms NahmDR.Ent24.twoChk_ok
#print axioms NahmDR.Ent24.ka_two
#print axioms NahmDR.Ent24.red_two
#print axioms NahmDR.Ent24.dd_eval
#print axioms NahmDR.Ent24.two_lin
#print axioms NahmDR.Ent24.res_spJ
#print axioms NahmDR.Ent24.cramer_lt
#print axioms NahmDR.Ent24.place_point
#print axioms NahmDR.Ent24.point_unique
#print axioms NahmDR.Ent24.entry_unique
#print axioms NahmDR.Conj24.exists_isom_move
#print axioms NahmDR.Conj24.two_conj_isom
#print axioms NahmDR.Conj24.two_conj_isom_val
#print axioms NahmDR.Ent24.sUnitChk_ok
#print axioms NahmDR.Ent24.EqPl.seventh
#print axioms NahmDR.Ent24.iso_excluded
#print axioms NahmDR.Seg24.deepChk_two
#print axioms NahmDR.Seg24.deepChk_three
#print axioms NahmDR.Seg24.approx_TS
#print axioms NahmDR.Seg24.no_common
#print axioms NahmDR.Seg24.seg_bound
#print axioms NahmDR.Seg24.nonsoft_deep
#print axioms NahmDR.Ent24.dirChk_ok
#print axioms NahmDR.Ent24.alg_core
#print axioms NahmDR.Ent24.alg_frob
#print axioms NahmDR.Ent24.alg_cusp
#print axioms NahmDR.Ent24.alg_dir
#print axioms NahmDR.Ent24.deep_cusp
#print axioms NahmDR.Ent24.deep_det
#print axioms NahmDR.Ent24.deep_frob
#print axioms NahmDR.Ent24.deep_row
#print axioms NahmDR.Ent24.deep_row_emb
#print axioms NahmDR.Ent24.rank_norms
#print axioms NahmDR.Ent24.deep_card_le_three
#print axioms NahmDR.FP.fpChk_0
#print axioms NahmDR.FP.fpChk_1
#print axioms NahmDR.FP.fpChk_2
#print axioms NahmDR.FP.fpChk_3
#print axioms NahmDR.FP.censusChkF_ok
#print axioms NahmDR.FP.kerChkF_ok
#print axioms NahmDR.FP.ker_two
#print axioms NahmDR.FP.val_basePF
#print axioms NahmDR.FP.norm_base_subF
#print axioms NahmDR.FP.Place.local_approx
#print axioms NahmDR.FP.census_root
#print axioms NahmDR.FP.colN0_ne
#print axioms NahmDR.FP.row_zero
#print axioms NahmDR.FP.normal_dominant
#print axioms NahmDR.FP.residue_root
#print axioms NahmDR.FP.simpleChkF_ok
#print axioms NahmDR.FP.two_point
#print axioms NahmDR.FP.jac_zero
#print axioms NahmDR.FP.lift_unique
#print axioms NahmDR.FP.rootChkF_ok
#print axioms NahmDR.FP.root_nat
#print axioms NahmDR.FP.ker_cases
#print axioms NahmDR.FP.Chart.eR_le
#print axioms NahmDR.FP.Chart.Q_le
#print axioms NahmDR.FP.Frame.residue
#print axioms NahmDR.FP.Frame.unique
#print axioms NahmDR.FP.Frame.kernel
#print axioms NahmDR.FP.Frame.kernel_unique
#print axioms NahmDR.FP.eqn_of_lam
#print axioms NahmDR.FP.chart_pt
#print axioms NahmDR.FP.flat_card_le_one
#print axioms NahmDR.End24.norm_G_flat
#print axioms NahmDR.End24.padic_pow_six
#print axioms NahmDR.End24.log_step
#print axioms NahmDR.Asm24.flat7Chk_ok
#print axioms NahmDR.Asm24.flat_cases
#print axioms NahmDR.Asm24.conic_closed
#print axioms NahmDR.Asm24.mid_none
#print axioms NahmDR.Asm24.pair_finrank
#print axioms NahmDR.Asm24.scale_tab
#print axioms NahmDR.Asm24.normalize
#print axioms NahmDR.Asm24.centre_false
#print axioms NahmDR.Asm24.nahm_reflect
#print axioms NahmDR.Asm24.zero_cubic_pole
#print axioms NahmDR.Asm24.zero_cubic_pole_J
#print axioms NahmDR.Cusp24.allChk_ok
#print axioms NahmDR.Cusp24.psi1_id
#print axioms NahmDR.Cusp24.psi3_id
#print axioms NahmDR.Cusp24.cls_K
#print axioms NahmDR.Cusp24.cls_core
#print axioms NahmDR.Cusp24.first_eq
#print axioms NahmDR.Cusp24.third_eq
#print axioms NahmDR.Cusp24.cusp_false
#print axioms NahmDR.M24.chk3_ok
#print axioms NahmDR.M24.case3
#print axioms NahmDR.End24.Ctx.case_int
#print axioms NahmDR.End24.endpoint_gap_int
#print axioms NahmDR.Cusp24.deep_int_excl
#print axioms NahmDR.Cusp24.allChk2_ok
#print axioms NahmDR.Cusp24.psi2_id
#print axioms NahmDR.Cusp24.second_eq
#print axioms NahmDR.Cusp24.deep_cusp_int
#print axioms NahmDR.Ent24.deep_row_int
#print axioms NahmDR.Ent24.deep_row_emb_int
#print axioms NahmDR.Ent24.deep_card_le_three_int
#print axioms NahmDR.Cusp24.nondeep_r
#print axioms NahmDR.Asm24.neg_finrank
#print axioms NahmDR.GaussN.gauss
#print axioms NahmDR.GaussN.redP_eq
#print axioms NahmDR.Con24.censusOK_ok
#print axioms NahmDR.Con24.uChk_ok
#print axioms NahmDR.Con24.r1OK_ok
#print axioms NahmDR.Con24.chkP1_ok
#print axioms NahmDR.Con24.chkP2_ok
#print axioms NahmDR.Con24.chkQ_ok
#print axioms NahmDR.Con24.chk2H1_ok
#print axioms NahmDR.Con24.chk2H2_ok
#print axioms NahmDR.Con24.chkB3_ok
#print axioms NahmDR.Con24.chkP3_ok
#print axioms NahmDR.Con24.chk2H3_ok
#print axioms NahmDR.Con24.chkB4_ok
#print axioms NahmDR.Con24.chkP4_ok
#print axioms NahmDR.Con24.chk2H4_ok
#print axioms NahmDR.Con24.ucChk_ok
#print axioms NahmDR.Con24.UC.uCenOK_ok
#print axioms NahmDR.Con24.flatOK_ok
#print axioms NahmDR.Con24.jacOK_ok
#print axioms NahmDR.Con24.locusOK_ok
#print axioms NahmDR.Con24.Pl.gp_root
#print axioms NahmDR.Con24.Pl.unique
#print axioms NahmDR.Con24.conic_unique
#print axioms NahmDR.Con24.R1.census_r1
#print axioms NahmDR.Con24.R1.PlR.excluded
#print axioms NahmDR.Con24.R2.gap
#print axioms NahmDR.Con24.R2.census_r2
#print axioms NahmDR.Con24.R2.excluded
#print axioms NahmDR.Con24.UC.u_chart
#print axioms NahmDR.Con24.UC.fib_point
#print axioms NahmDR.Con24.UC.fib_point_rank
#print axioms NahmDR.Con24.UC.fib_card
#print axioms NahmDR.Con24.Flat.locus
#print axioms NahmDR.Con24.Flat.Fv_near
#print axioms NahmDR.Con24.Flat.line_red
#print axioms NahmDR.Con24.Flat.base_res
#print axioms NahmDR.Con24.Flat.fo_val
#print axioms NahmDR.Con24.Flat.flat_sys
#print axioms NahmDR.Con24.Flat.flat_root
#print axioms NahmDR.Con24.Flat.flat_exact
#print axioms NahmDR.Con24.Flat.exact_XY
#print axioms NahmDR.Con24.Flat.curve_red
#print axioms NahmDR.Con24.Flat.curve_step
#print axioms NahmDR.Con24.Flat.jac_alg
#print axioms NahmDR.Con24.Flat.flat_unique
#print axioms NahmDR.Con24.Pl.flat_Y
#print axioms NahmDR.Con24.Pl.flat_eqs
#print axioms NahmDR.Con24.Flat.flat_dg
#print axioms NahmDR.Con24.Flat.normalize5
#print axioms NahmDR.Con24.Flat.flat_transverse
#print axioms NahmDR.Con24.Flat.flatFib_of
#print axioms NahmDR.Con24.Flat.jacFib_ofZ
#print axioms NahmDR.Con24.Pl.swap
#print axioms NahmDR.Con24.conic_count
#print axioms NahmDR.Con24.Flat.flat_none
#print axioms NahmDR.Con24.Flat.flat_trans_count
#print axioms NahmDR.Con24.Flat.flat_count_all
#print axioms NahmDR.Con24.g1_count
#print axioms NahmDR.Con24.UC.u_lit
#print axioms NahmDR.Con24.UC.PlU.ueq
#print axioms NahmDR.Con24.UC.u_rank
#print axioms NahmDR.Con24.UC.u_int
#print axioms NahmDR.Con24.UC.u_inj
#print axioms NahmDR.Con24.UC.u_rankC
#print axioms NahmDR.Con24.UC.u_count
#print axioms NahmDR.Con24.classify
#print axioms NahmDR.Con24.pos_card
#print axioms NahmDR.Asm24.npt_emb
#print axioms NahmDR.Asm24.pos_finrank
#print axioms NahmDR.Asm24.int_finrank
#print axioms NahmDR.Asm24.int_half
#print axioms NahmDR.Asm24.zero_cubic_int
#print axioms NahmDR.Asm24.zero_cubic_int_J

#print axioms NahmDR.Elim14.solve_sound
#print axioms NahmDR.Elim14.card_le_of_boundOK
#print axioms NahmDR.DU14.dataOK_ok
#print axioms NahmDR.DU14.point_facts
#print axioms NahmDR.DU14.du_card
#print axioms NahmDR.DU14.census_all
#print axioms NahmDR.DU14.matOK_regular
#print axioms NahmDR.Cen14J.cen14j_1
#print axioms NahmDR.Cen14J.cen14j_2
#print axioms NahmDR.Cen14J.cen14j_3
#print axioms NahmDR.Cen14J.cen14j_4
#print axioms NahmDR.Cen14J.cen14j_5
#print axioms NahmDR.Cen14J.cen14j_6
#print axioms NahmDR.Cen14J.jets_rel
#print axioms NahmDR.Cen14J.entRes_mask
#print axioms NahmDR.Int14.mats_all
#print axioms NahmDR.Int14.mats_ok
#print axioms NahmDR.Loc14.locOK_all
#print axioms NahmDR.Loc14.regsCovered_ok
#print axioms NahmDR.Loc14.locate
#print axioms NahmDR.Ent14.disc_adjoin
#print axioms NahmDR.Ent14.cfg_generic
#print axioms NahmDR.Root14.root_near
#print axioms NahmDR.Chart14.chart_pt0
#print axioms NahmDR.Val14.integral
#print axioms NahmDR.Val14.pole
#print axioms NahmDR.Disc14.disc_core
#print axioms NahmDR.Ctr14.tau_cases
#print axioms NahmDR.Int14.no_small_int
#print axioms NahmDR.Int14.finrank_le_four_int
#print axioms NahmDR.Cen14.ratEnts_ok
#print axioms NahmDR.Cen14Q.qEnts_ok
#print axioms NahmDR.Cen14E.rat_e
#print axioms NahmDR.Cen14E.q_e
#print axioms NahmDR.Cen14C.rat_c
#print axioms NahmDR.Cen14C.q_c
#print axioms NahmDR.Brg14.t2_ent
#print axioms NahmDR.Brg14Q.tq_ent
#print axioms NahmDR.SemTr14.tr_core
#print axioms NahmDR.Eis14.centre_ent
#print axioms NahmDR.Eis14.eis_ent
#print axioms NahmDR.Eis14.t2_full
#print axioms NahmDR.Eis14.tq_full
#print axioms NahmDR.Cen14N.nonEnts_ok
#print axioms NahmDR.Cen14N.bridge_ok
#print axioms NahmDR.Eis14N.noneis_eps
#print axioms NahmDR.Eis14N.kill_rat
#print axioms NahmDR.Eis14N.kill_q
#print axioms NahmDR.Pole14.pole_core
#print axioms NahmDR.Pole14.pole_place
#print axioms NahmDR.Pole14.finrank_le_four_pole
#print axioms NahmDR.Pole14.finrank_le_four_reg
#print axioms NahmDR.T1.seqOK_orig
#print axioms NahmDR.T1.seqOK_star
#print axioms NahmDR.T1.psi5Parts_ok
#print axioms NahmDR.T1.t1Chk_le4
#print axioms NahmDR.T1.t1Chk5_1
#print axioms NahmDR.T1.t1Chk5_2
#print axioms NahmDR.T1.t1Chk5_3
#print axioms NahmDR.T1.t1Chk5_4
#print axioms NahmDR.T1.t1Chk5_5
#print axioms NahmDR.T1.eval_substAll_seq
#print axioms NahmDR.T1.seqPt_facts
#print axioms NahmDR.T1.eval_revT
#print axioms NahmDR.T1.hessDet_T1
#print axioms NahmDR.T1.wO_UVal
#print axioms NahmDR.T1.wS_UVal
#print axioms NahmDR.T1.t1_part
#print axioms NahmDR.T1.t1_part1
#print axioms NahmDR.T1.eval_parts
#print axioms NahmDR.T1.Psi_T1
#print axioms NahmDR.T1.Psi_T1_one
#print axioms NahmDR.T1.lam_T1
#print axioms NahmDR.T1.lam_T1_one
#print axioms NahmDR.InvI.lam_I
#print axioms NahmDR.InvI.lam_I_one
#print axioms NahmDR.InvI.lam_I_swap
#print axioms NahmDR.InvI.lam_I_one_swap
#print axioms NahmDR.Cen23.census23All_ok
#print axioms NahmDR.Cen23.leading_point23
#print axioms NahmDR.Norm23.census_sum23
#print axioms NahmDR.Norm23.census_prod23
#print axioms NahmDR.Norm23.census_dual23
#print axioms NahmDR.Mix23.mixAll_p1
#print axioms NahmDR.Mix23.mixAll_p2
#print axioms NahmDR.Mix23.mixAll_s1
#print axioms NahmDR.Pair23.sum_pair23
#print axioms NahmDR.Pair23.prod_pair23
#print axioms NahmDR.Pair23.dual_pair23
#print axioms NahmDR.Lemma238.place_pair23
#print axioms NahmDR.Lemma238.exact_pair
#print axioms NahmDR.Lemma238.det_unit_embeddings_le_one23
#print axioms NahmDR.Con23.fold_point
#print axioms NahmDR.Con23.barrier_point
#print axioms NahmDR.FoldX23.foldX23_ok
#print axioms NahmDR.FoldX23.fold_excl23
#print axioms NahmDR.Cap23.capAll_ok
#print axioms NahmDR.Cap23.sixChk_ok
#print axioms NahmDR.Cap23.soft_cap
#print axioms NahmDR.Cap23.crit_res
#print axioms NahmDR.Cap23.norm_Pg
#print axioms NahmDR.Wst2.count_one
#print axioms NahmDR.Wst2.count_two
#print axioms NahmDR.B0Loc.fold_count
#print axioms NahmDR.B0Loc.rank_zero_count
#print axioms NahmDR.R2.norm_depth
#print axioms NahmDR.Ndc23.depth_compare
#print axioms NahmDR.Cyc23.cyc_removal
#print axioms NahmDR.Cyc23.unit_not_cyc
#print axioms NahmDR.Cyc23.config_le_four
#print axioms NahmDR.Asm23.assemble
#print axioms NahmDR.Asm23.excl_UF
#print axioms NahmDR.Asm23.core_bunit
#print axioms NahmDR.Asm23.core_bzero
#print axioms NahmDR.Thm231.core23
#print axioms NahmDR.Thm231.embeddings_core23
#print axioms NahmDR.Thm231.finrank_le_four23
#print axioms NahmDR.Trunc16.approx_substAllC
#print axioms NahmDR.Lem162.lemma162
#print axioms NahmDR.Lem162.lemma162_zero
#print axioms NahmDR.Lem162.exists_int_poly
#print axioms NahmDR.Sec16.famAllZ_L3
#print axioms NahmDR.Sec16.famAllW_L3
#print axioms NahmDR.Sec16.famAllW_L1
#print axioms NahmDR.Sec16.famAllX_L4
#print axioms NahmDR.Sec16.famAllX_L2
#print axioms NahmDR.Sec16.famAllX_ZC
#print axioms NahmDR.Sec16.famAllH_HS0
#print axioms NahmDR.Sec16.famAllH_HS4
#print axioms NahmDR.Sec16.famAllH_HS3
#print axioms NahmDR.Sec16.famAll3_HS3d
#print axioms NahmDR.Sec16.card_L1
#print axioms NahmDR.Sec16.card_L2
#print axioms NahmDR.Sec16.card_L3
#print axioms NahmDR.Sec16.card_L4
#print axioms NahmDR.Sec16.card_ZC
#print axioms NahmDR.Sec16.card_HS
#print axioms NahmDR.Sec16.none_HS3
#print axioms NahmDR.Sec16.card_HS3
#print axioms NahmDR.Sec16.card_p0
#print axioms NahmDR.Sec16.fibWords_ok
#print axioms NahmDR.Sec16.fibs428_length
#print axioms NahmDR.Sec16.fibs428_nodup
#print axioms NahmDR.Sec16.T163.kfacts_swap
#print axioms NahmDR.Sec16.T163.kfacts_refl
#print axioms NahmDR.Sec16.T163.kfacts_t1
#print axioms NahmDR.Sec16.T163.kf_word
#print axioms NahmDR.Sec16.T163.chk_iso_13
#print axioms NahmDR.Sec16.T163.ex_XY1
#print axioms NahmDR.Sec16.T163.ex_G
#print axioms NahmDR.Sec16.T163.ex_zero
#print axioms NahmDR.Sec16.T163.finrank_le_rat
#print axioms NahmDR.Sec16.T163.card_p0'
#print axioms NahmDR.Sec16.T163.rep_ok
#print axioms NahmDR.Sec16.T163.thm163
#print axioms NahmDR.U1S.mats76_cover
#print axioms NahmDR.U1S.mats76_cov
#print axioms NahmDR.U1S.cen76_1
#print axioms NahmDR.U1S.cen76_5
#print axioms NahmDR.U1S.transOK_ok
#print axioms NahmDR.U1S.five32_ok
#print axioms NahmDR.U1S.five_norm
#print axioms NahmDR.U1S.du_cardx
#print axioms NahmDR.U1S.five_card
#print axioms NahmDR.U1S.kf_census
#print axioms NahmDR.U1S.finrank_le_four_int76
#print axioms NahmDR.U1S.finrank_le_four_pole76
#print axioms NahmDR.U1S.finrank_le_four_simple76
#print axioms NahmDR.Mix14.mix_cen
#print axioms NahmDR.Mix14.mix_du
#print axioms NahmDR.Mix14.mix_final1
#print axioms NahmDR.Mix14.mix_final2
#print axioms NahmDR.Mix14.mix_final3
#print axioms NahmDR.Mix14.cen_cmp
#print axioms NahmDR.Mix14.du_sys
#print axioms NahmDR.Mix14.mix_false
#print axioms NahmDR.Rep14.rep_ok1
#print axioms NahmDR.Rep14.rep_ok2
#print axioms NahmDR.Rep14.transOK22_ok
#print axioms NahmDR.Rep14.poleOK22_ok
#print axioms NahmDR.Rep14.rep22_cover
#print axioms NahmDR.Rep14.mixEnts_lt
#print axioms NahmDR.Rep14.rfacts_swap
#print axioms NahmDR.Rep14.rfacts_refl
#print axioms NahmDR.Rep14.rfacts_t1
#print axioms NahmDR.Rep14.rf_word
#print axioms NahmDR.Rep14.rep_count
#print axioms NahmDR.Rep14.rat_point
#print axioms NahmDR.Rep14.quad_point
#print axioms NahmDR.Rep14.cen_res
#print axioms NahmDR.Rep14.cen_card
#print axioms NahmDR.Rep14.cen_close_mix
#print axioms NahmDR.Rep14.rep_card
#print axioms NahmDR.Rep14.rf_census
#print axioms NahmDR.Rep14.cen_count
#print axioms NahmDR.Rep14.finrank_le_four_rep_int
#print axioms NahmDR.Rep14.finrank_le_four_rep_pole
#print axioms NahmDR.Rep14.finrank_le_four_repeated22
#print axioms NahmDR.BPDeep.deep_embL
#print axioms NahmDR.BP.bp_countL
#print axioms NahmDR.BP.bp_places_countL
#print axioms NahmDR.BP.chart_embL
#print axioms NahmDR.BP.bp_field_count0
#print axioms NahmDR.BP.bp_closed_count0
#print axioms NahmDR.Ent24.deep_row_embL
#print axioms NahmDR.Ent24.deep_row_emb_intL
#print axioms NahmDR.Ent24.deep_card_le_three_intL
#print axioms NahmDR.Asm24.conic_closedL
#print axioms NahmDR.Asm24.bdry_zero_countL
#print axioms NahmDR.Asm24.neg_finrankL
#print axioms NahmDR.Asm24.pair_finrank0L
#print axioms NahmDR.Asm24.pos_finrankL
#print axioms NahmDR.Asm24.int_finrankL
#print axioms NahmDR.Asm24.zero_cubic_le0L
#print axioms NahmDR.Asm24.zero_cubic_int0L
#print axioms NahmDR.Asm24.zero_cubic_pole0L
#print axioms NahmDR.Asm24.r3_finrank
#print axioms NahmDR.CanU.chkS2W_ok
#print axioms NahmDR.CanU.iface_cubic_none
#print axioms NahmDR.CanU.nonsoft_none
#print axioms NahmDR.CanU.certs_ok
#print axioms NahmDR.CanU.cert_root
#print axioms NahmDR.CanU.dq_unit
#print axioms NahmDR.CanU.exact_noneC
#print axioms NahmDR.CanU.ucount_M
#print axioms NahmDR.CanU.ucount_J
#print axioms NahmDR.CanU.ucount_T
#print axioms NahmDR.CanU.route3
#print axioms NahmDR.CanU.ucountC
#print axioms NahmDR.CanU.core_le_fourC
#print axioms NahmDR.CanU.simple_finrank
#print axioms NahmDR.CanU.rep_chk
#print axioms NahmDR.CanU.core_le_fourR
#print axioms NahmDR.CanU.repeated_finrank
#print axioms NahmDR.CanU.canon_pole_finrank
#print axioms NahmDR.Int14.finrank_le_four_intL
#print axioms NahmDR.Pole14.finrank_le_four_poleL
#print axioms NahmDR.Pole14.finrank_le_four_regL
#print axioms NahmDR.U1S.finrank_le_four_pole76L
#print axioms NahmDR.Rep2.rep2_ok1
#print axioms NahmDR.Rep2.rep2_ok2
#print axioms NahmDR.Rep2.capOK2_ok
#print axioms NahmDR.Rep2.rep_count2
#print axioms NahmDR.Rep2.rep_card2
#print axioms NahmDR.Rep2.rep_pole2
#print axioms NahmDR.Q4.q4_ok1
#print axioms NahmDR.Q4.q4_ok2
#print axioms NahmDR.Q4.q4_ok3
#print axioms NahmDR.Q4.q4_ok4
#print axioms NahmDR.Q4.tower_norm_one
#print axioms NahmDR.Q4.sysW_of_zero
#print axioms NahmDR.Q4.close49
#print axioms NahmDR.Q4.q4_close
#print axioms NahmDR.Q4.quartic_false
#print axioms NahmDR.Q4.exists_theta
#print axioms NahmDR.Q4.quartic_place
#print axioms NahmDR.Q4.five_canon
#print axioms NahmDR.U1S.canon5
#print axioms NahmDR.U1S.finrank_le_four_int76C
#print axioms NahmDR.U1S.finrank_le_four_simple76C
#print axioms NahmDR.CanU.finrank_J
#print axioms NahmDR.CanU.finrank_T
#print axioms NahmDR.CanU.int3
#print axioms NahmDR.CanU.repeated_int_finrank
#print axioms NahmDR.CanU.canon_int_finrank
#print axioms NahmDR.CanT.zpow_inj_sq
#print axioms NahmDR.CanT.nahm_I
#print axioms NahmDR.CanT.hessDet_I
#print axioms NahmDR.DUZ.ev2_stripD
#print axioms NahmDR.DUZ.fib_cardz
#print axioms NahmDR.DUZ.kf_censusz
#print axioms NahmDR.CanT.matz100
#print axioms NahmDR.CanT.no5
#print axioms NahmDR.CanT.inM100
#print axioms NahmDR.CanT.hD_norm
#print axioms NahmDR.CanT.adjoin_one_sub
#print axioms NahmDR.CanT.canon_tpole_finrank
#print axioms NahmDR.Lag3.om_minor01
#print axioms NahmDR.Lag3.dep_of_minors
#print axioms NahmDR.Lag3.minors_dep
#print axioms NahmDR.Lag3.om_S
#print axioms NahmDR.Lag3.sv_li
#print axioms NahmDR.Lag3.basis_mod3
#print axioms NahmDR.Lag3.lag3
#print axioms NahmDR.Mod9.umon_pow
#print axioms NahmDR.Mod9.sq_eq_one
#print axioms NahmDR.Mod9.dvd_of_zeta
#print axioms NahmDR.Mod9.perp_place
#print axioms NahmDR.Mod9.mod9_obstruction
#print axioms NahmDR.NInt.matn_all
#print axioms NahmDR.NInt.cubA
#print axioms NahmDR.NInt.cubB
#print axioms NahmDR.NInt.no5n
#print axioms NahmDR.NInt.res_injective
#print axioms NahmDR.NInt.leaf_of_pt
#print axioms NahmDR.NInt.kf_censusN
#print axioms NahmDR.NInt.chars_of_cert
#print axioms NahmDR.NInt.roots161
#print axioms NahmDR.NInt.place_chars
#print axioms NahmDR.NInt.cub_card
#print axioms NahmDR.NInt.cub_census
#print axioms NahmDR.NInt.n_int_finrank
#print axioms NahmDR.QuintT.no_triple
#print axioms NahmDR.QuintT.quint_setup
#print axioms NahmDR.QuintT.caseII
#print axioms NahmDR.QuintT.caseZero
#print axioms NahmDR.QuintT.caseI
#print axioms NahmDR.QuintT.famT_finrank_le_four
#print axioms NahmDR.FamilyH.famH_Q_root
#print axioms NahmDR.FamilyH.exists_root_phi
#print axioms NahmDR.FamilyH.newton
#print axioms NahmDR.FamilyH.e_bound1
#print axioms NahmDR.FamilyH.e_bound2
#print axioms NahmDR.FamilyH.lin_core
#print axioms NahmDR.FamilyH.orbFalse
#print axioms NahmDR.FamilyH.famH_finrank_le_four_of
#print axioms NahmDR.FamilyH.famH_finrank_le_four
