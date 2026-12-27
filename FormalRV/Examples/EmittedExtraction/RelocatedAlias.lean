import FormalRV.Compile.Artifact.ArtifactRenderChunks
import FormalRV.Compile.Artifact.ArtifactSourceText
import FormalRV.Compile.NativePlan.NativePlanArtifact
import FormalRV.QParamQEC.Syntax

/-!
# Compiler artifact `FormalRV.Examples.EmittedExtraction.RelocatedAlias`

Generated from the actual OCaml source and target ASTs.
No compilation rule is replayed here, and loops and calls are not expanded.
The exporter, the source parser and the association of raw text with tree are trusted
boundaries.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

namespace FormalRV.Examples.EmittedExtraction.RelocatedAlias

private noncomputable def sourceProgramData0 : FormalRV.QParamPPM.QParamPPMAST := (.measP [{ qubit := (.var "ctlW"), kind := .z, reg := .q }, { qubit := (.add (.var "addrBase") (.sub (.var "d") (.lit 1))), kind := .z, reg := .q }, { qubit := (.lit 0), kind := .z, reg := .anc }] { idx := (.lit 0), reg := .m })

private noncomputable def sourceProgramData1 : FormalRV.QParamPPM.QParamPPMAST := (.prepMagic .tState (.lit 0))

private noncomputable def sourceProgramData2 : FormalRV.QParamPPM.QParamPPMAST := (.app sourceProgramData1 sourceProgramData0)

private noncomputable def sourceProgramData3 : FormalRV.QParamPPM.QParamPPMAST := (.call "probe" [(.var "input_d"), (.var "input_addrBase"), (.var "input_ctlW")] (.gen (.var "#i")))

private noncomputable def targetProgramData0 : FormalRV.QParamQEC.Syntax.Prog := (.call "probe" [(.var "input_d"), (.var "input_addrBase"), (.var "input_ctlW"), (.lit 0), (.lit 0), (.lit 0), (.lit 0), (.lit 0), (.var "LogicData"), (.var "LogicalAncilla")])

private noncomputable def targetProgramData1 : FormalRV.QParamQEC.Syntax.Prog := (.stmt (.split (some { sblk := "LogicDataMerged0", yields := [{ lfam := "LogicData", patch := (.add (.var "rv_database") (.var "ctlW")), logical := (.lit 0), lkind := .z, boundDepth := 0 }, { lfam := "LogicData", patch := (.add (.var "rv_database") (.add (.var "addrBase") (.sub (.var "d") (.lit 1)))), logical := (.lit 0), lkind := .z, boundDepth := 0 }, { lfam := "LogicalAncilla", patch := (.lit 0), logical := (.lit 0), lkind := .z, boundDepth := 0 }] })))

private noncomputable def targetProgramData2 : FormalRV.QParamQEC.Syntax.Prog := (.stmt (.decode (.lit 3) (some (.cRec, { lo := (.lit 0), hi := (.lit 6) }))))

private noncomputable def targetProgramData3 : FormalRV.QParamQEC.Syntax.Prog := (.stmt (.decode (.lit 3) (some (.cSyn, { lo := (.lit 0), hi := (.mul (.add (.add (.lit 1) (.sub (.lit 1) (.sub (.lit 1) (.add (.sub (.add (.var "addrBase") (.sub (.var "d") (.lit 1))) (.var "ctlW")) (.sub (.var "ctlW") (.add (.var "addrBase") (.sub (.var "d") (.lit 1)))))))) (.lit 1)) (.lit 24)) }))))

private noncomputable def targetProgramData4 : FormalRV.QParamQEC.Syntax.Prog := (.stmt (.extract (.lit 3) (some { eblk := { fam := "LogicDataMerged0", blk := (.lit 0), log := (.lit 0) }, edst := { lo := (.lit 0), hi := (.mul (.add (.add (.lit 1) (.sub (.lit 1) (.sub (.lit 1) (.add (.sub (.add (.var "addrBase") (.sub (.var "d") (.lit 1))) (.var "ctlW")) (.sub (.var "ctlW") (.add (.var "addrBase") (.sub (.var "d") (.lit 1)))))))) (.lit 1)) (.lit 24)) }, eblocks := 3, eanc := (some { lo := (.lit 7), hi := (.add (.lit 7) (.mul (.add (.add (.lit 1) (.sub (.lit 1) (.sub (.lit 1) (.add (.sub (.add (.var "addrBase") (.sub (.var "d") (.lit 1))) (.var "ctlW")) (.sub (.var "ctlW") (.add (.var "addrBase") (.sub (.var "d") (.lit 1)))))))) (.lit 1)) (.lit 24))) }), eparents := (some [{ lfam := "LogicData", patch := (.add (.var "rv_database") (.var "ctlW")), logical := (.lit 0), lkind := .z, boundDepth := 0 }, { lfam := "LogicData", patch := (.add (.var "rv_database") (.add (.var "addrBase") (.sub (.var "d") (.lit 1)))), logical := (.lit 0), lkind := .z, boundDepth := 0 }, { lfam := "LogicalAncilla", patch := (.lit 0), logical := (.lit 0), lkind := .z, boundDepth := 0 }]) })))

private noncomputable def targetProgramData5 : FormalRV.QParamQEC.Syntax.Prog := (.stmt (.mergeOp [{ lfam := "LogicData", patch := (.add (.var "rv_database") (.var "ctlW")), logical := (.lit 0), lkind := .z, boundDepth := 0 }, { lfam := "LogicData", patch := (.add (.var "rv_database") (.add (.var "addrBase") (.sub (.var "d") (.lit 1)))), logical := (.lit 0), lkind := .z, boundDepth := 0 }, { lfam := "LogicalAncilla", patch := (.lit 0), logical := (.lit 0), lkind := .z, boundDepth := 0 }] (some { mty := "merged3", mname := "LogicDataMerged0", manc := { lo := (.lit 0), hi := (.lit 1) }, mcheckAnc := { lo := (.lit 1), hi := (.lit 7) }, mout := { lo := (.lit 0), hi := (.lit 6) }, mcommuting := true })))

private noncomputable def targetProgramData6 : FormalRV.QParamQEC.Syntax.Prog := (.seq targetProgramData5 targetProgramData4)

private noncomputable def targetProgramData7 : FormalRV.QParamQEC.Syntax.Prog := (.seq targetProgramData6 targetProgramData3)

private noncomputable def targetProgramData8 : FormalRV.QParamQEC.Syntax.Prog := (.seq targetProgramData7 targetProgramData2)

private noncomputable def targetProgramData9 : FormalRV.QParamQEC.Syntax.Prog := (.seq targetProgramData8 targetProgramData1)

private noncomputable def targetProgramData10 : FormalRV.QParamQEC.Syntax.Prog := (.stmt (.alloc .phys { lo := (.lit 1), hi := (.lit 7) }))

private noncomputable def targetProgramData11 : FormalRV.QParamQEC.Syntax.Prog := (.stmt (.prepPlus { lo := (.lit 0), hi := (.lit 1) }))

private noncomputable def targetProgramData12 : FormalRV.QParamQEC.Syntax.Prog := (.stmt (.alloc .phys { lo := (.lit 0), hi := (.lit 1) }))

private noncomputable def targetProgramData13 : FormalRV.QParamQEC.Syntax.Prog := (.seq targetProgramData12 targetProgramData11)

private noncomputable def targetProgramData14 : FormalRV.QParamQEC.Syntax.Prog := (.seq targetProgramData13 targetProgramData10)

private noncomputable def targetProgramData15 : FormalRV.QParamQEC.Syntax.Prog := (.seq targetProgramData14 targetProgramData9)

private noncomputable def targetProgramData16 : FormalRV.QParamQEC.Syntax.Prog := (.stmt (.magic .tState (.lit 1) (some { lo := (.lit 0), hi := (.lit 1) })))

private noncomputable def targetProgramData17 : FormalRV.QParamQEC.Syntax.Prog := (.stmt (.alloc .logical { lo := (.lit 0), hi := (.lit 1) }))

private noncomputable def targetProgramData18 : FormalRV.QParamQEC.Syntax.Prog := (.seq targetProgramData17 targetProgramData16)

private noncomputable def targetProgramData19 : FormalRV.QParamQEC.Syntax.Prog := (.seq targetProgramData18 targetProgramData15)

noncomputable def source : FormalRV.QParamQEC.Syntax.SourceFile :=
  { params := ["input_d", "input_addrBase", "input_ctlW"], gadgets := [{ name := "probe", params := ["d", "addrBase", "ctlW"], body := sourceProgramData2 }], progQubits := (some (.add (.add (.add (.var "input_ctlW") (.var "input_addrBase")) (.var "input_d")) (.lit 1))), progBits := (some (.lit 1)), progBody := (some sourceProgramData3), codeDecl := (some ("surface", 3)), witnessDecl := none, codes := [] }

noncomputable def target : FormalRV.QParamQEC.Syntax.File :=
  { params := ["input_d", "input_addrBase", "input_ctlW"], witness := [], codes := [{ name := "Surface", n := 9, k := 1, d := 3, stabs := [(.uniform .x [1, 2]), (.uniform .x [0, 1, 3, 4]), (.uniform .x [4, 5, 7, 8]), (.uniform .x [6, 7]), (.uniform .z [0, 3]), (.uniform .z [1, 2, 4, 5]), (.uniform .z [3, 4, 6, 7]), (.uniform .z [5, 8])], logX := [(.uniform .x [0, 3, 6])], logZ := [(.uniform .z [0, 1, 2])] }], mergedDecls := [("merged3", "Surface", 3)], gadgets := [{ gname := "probe", gformals := [(.idx "d"), (.idx "addrBase"), (.idx "ctlW"), (.idx "rv_database"), (.idx "rv_ancillabase"), (.idx "rv_logicalancillabase"), (.idx "rv_synbase"), (.idx "rv_recbase"), (.fam "Surface" (.add (.add (.add (.var "input_ctlW") (.var "input_addrBase")) (.var "input_d")) (.lit 1)) "LogicData"), (.fam "Surface" (.lit 1) "LogicalAncilla")], gbody := targetProgramData19, gtotals := { tBits := (.lit 72), tAnc := (.lit 79), tQubits := (.add (.add (.add (.var "input_ctlW") (.var "input_addrBase")) (.var "input_d")) (.lit 1)) } }], progFormals := [(.fam "Surface" (.add (.add (.add (.var "input_ctlW") (.var "input_addrBase")) (.var "input_d")) (.lit 1)) "LogicData"), (.fam "Surface" (.lit 1) "LogicalAncilla")], progQ := (some (.add (.add (.add (.var "input_ctlW") (.var "input_addrBase")) (.var "input_d")) (.lit 1))), progC := (some (.lit 72)), progAnc := (some (.lit 79)), body := targetProgramData0, ftotals := { tBits := (.lit 72), tAnc := (.lit 79), tQubits := (.add (.add (.add (.var "input_ctlW") (.var "input_addrBase")) (.var "input_d")) (.lit 1)) } }

artifact_proof_literal_def sourceTextValue := "params input_d, input_addrBase, input_ctlW\ncode surface d=3\ngadget probe(d, addrBase, ctlW):\n  prepare |T> -> ancilla[0]\n  measure Z q[ctlW] Z q[addrBase+(d-1)] Z ancilla[0] -> m[0]\nprogram[q: input_ctlW + input_addrBase + input_d + 1, c: 1]:\n  probe(input_d, input_addrBase, input_ctlW) @ id()\n"

noncomputable def sourceText : Option String := some sourceTextValue

artifact_checked_text qecText := "params  input_d, input_addrBase, input_ctlW\n\ncodes:\n  Surface [[9,1,3]]:\n    stab    X[1]X[2]\n    stab    X[0]X[1]X[3]X[4]\n    stab    X[4]X[5]X[7]X[8]\n    stab    X[6]X[7]\n    stab    Z[0]Z[3]\n    stab    Z[1]Z[2]Z[4]Z[5]\n    stab    Z[3]Z[4]Z[6]Z[7]\n    stab    Z[5]Z[8]\n    logX[0] X[0]X[3]X[6]\n    logZ[0] Z[0]Z[1]Z[2]\n  merged3 = canonical_product base=Surface factors=3 requires=commuting_factors(P) blocks=distinct(family,block) n=sum(n)+1 k=sum(k)-rank(P_mod_base_checks) distance=unclaimed ancillas=1 checks=(base_checks,P*X[a],X[a]) check_signs=decoded_outcomes check_scope=(P*X[a],X[a]) check_prepare=|+> check_read=X split=Z\n\ngadget probe[LogicData: input_ctlW + input_addrBase + input_d + 1, c: 72, ancilla: 79](d, addrBase, ctlW, rv_database, rv_ancillabase, rv_logicalancillabase, rv_synbase, rv_recbase, Surface[input_ctlW + input_addrBase + input_d + 1] LogicData, Surface[1] LogicalAncilla):\n  alloc LogicalAncilla[0,1)\n  1 magic |T> -> LogicalAncilla[0,1)\n  alloc ancilla[0,1)\n  prepare |+> -> ancilla[0,1)\n  alloc ancilla[1,7)\n  merged3 LogicDataMerged0 = merge Z[LogicData[rv_database + ctlW][0]] Z[LogicData[rv_database + addrBase + (d - 1)][0]] Z[LogicalAncilla[0][0]] with ancilla[0,1) checks ancilla[1,7) -> c[0,6) commuting=proved\n  extract LogicDataMerged0[0][0] rounds=3 using ancilla[7,(1 - (1 - (addrBase + (d - 1) - ctlW + (ctlW - (addrBase + (d - 1))))) + 2)*24 + 7) -> syndrome[0,(1 - (1 - (addrBase + (d - 1) - ctlW + (ctlW - (addrBase + (d - 1))))) + 2)*24)\n  decode rounds=3 syndrome[0,(1 - (1 - (addrBase + (d - 1) - ctlW + (ctlW - (addrBase + (d - 1))))) + 2)*24)\n  decode rounds=3 c[0,6)\n  Z[LogicData[rv_database + ctlW][0]] Z[LogicData[rv_database + addrBase + (d - 1)][0]] Z[LogicalAncilla[0][0]] = split LogicDataMerged0\n\nprogram[LogicData: input_ctlW + input_addrBase + input_d + 1, c: 72, ancilla: 79] (Surface[input_ctlW + input_addrBase + input_d + 1] LogicData, Surface[1] LogicalAncilla):\n  probe(input_d, input_addrBase, input_ctlW, 0, 0, 0, 0, 0, LogicData, LogicalAncilla)\n\nresource { merges: 1, extracts: 1, decodes: 2, allocs: 3, magic: 1, frames: 0, ppmrots: 0, log_meas: 0, calls: 1, loops: 0, guards: 0, preps: 0 }\n"

end FormalRV.Examples.EmittedExtraction.RelocatedAlias

namespace FormalRV.Examples.EmittedExtraction.RelocatedAlias

set_option maxRecDepth 100000
set_option maxHeartbeats 8000000
set_option linter.unusedSimpArgs false

open FormalRV.Compile.NativeLoweringPlan

artifact_source_lines_def sourceLines := "params input_d, input_addrBase, input_ctlW\ncode surface d=3\ngadget probe(d, addrBase, ctlW):\n  prepare |T> -> ancilla[0]\n  measure Z q[ctlW] Z q[addrBase+(d-1)] Z ancilla[0] -> m[0]\nprogram[q: input_ctlW + input_addrBase + input_d + 1, c: 1]:\n  probe(input_d, input_addrBase, input_ctlW) @ id()\n"

theorem source_lines_checked : FormalRV.Compile.ArtifactRead.executableLines false
    (FormalRV.Compile.ArtifactRead.lines (sourceText.getD "")) = sourceLines := by
  unfold sourceText sourceTextValue
  simp only [Option.getD_some]
  unfold FormalRV.Compile.ArtifactRead.lines FormalRV.Compile.ArtifactSurface.significantChars
  simp only [String.toList_ofList, String.toList_append,
    FormalRV.Compile.ArtifactSurface.splitLines_eq_splitOn]
  apply (beq_iff_eq).mp
  decide +kernel

#verify_clean source_lines_checked

theorem source_text_checked : FormalRV.Compile.ArtifactRead.source (sourceText.getD "") =
    some source := by
  unfold FormalRV.Compile.ArtifactRead.source
  rw [source_lines_checked]
  apply FormalRV.Compile.SourceFileEquality.source_eq_of_beq
  decide +kernel

#verify_clean source_text_checked

open FormalRV.Compile in
artifact_render_checked target_rows_checked :
  (ArtifactSurface.targetLines target).map String.toList against qecText.rows

open FormalRV.Compile in
theorem target_text_checked : ArtifactSurface.checkTarget qecText target = true :=
  ArtifactRenderChunks.target_checked qecText target qecText.rows
    qecText.checked target_rows_checked

#verify_clean target_text_checked

private noncomputable def normalizedProgramData0 : FormalRV.QParamPPM.QParamPPMAST := (.measP [{ qubit := (.var "ctlW"), kind := .z, reg := .q }, { qubit := (.add (.var "addrBase") (.sub (.var "d") (.lit 1))), kind := .z, reg := .q }, { qubit := (.lit 0), kind := .z, reg := .anc }] { idx := (.lit 0), reg := .m })

private noncomputable def normalizedProgramData1 : FormalRV.QParamPPM.QParamPPMAST := (.prepMagic .tState (.lit 0))

private noncomputable def normalizedProgramData2 : FormalRV.QParamPPM.QParamPPMAST := (.app normalizedProgramData1 normalizedProgramData0)

private noncomputable def normalizedProgramData3 : FormalRV.QParamPPM.QParamPPMAST := (.call "probe" [(.var "input_d"), (.var "input_addrBase"), (.var "input_ctlW")] (.gen (.var "#i")))

noncomputable def normalizedSource : FormalRV.QParamQEC.Syntax.SourceFile := { params := ["input_d", "input_addrBase", "input_ctlW"], gadgets := [{ name := "probe", params := ["d", "addrBase", "ctlW"], body := normalizedProgramData2 }], progQubits := (some (.add (.add (.add (.var "input_ctlW") (.var "input_addrBase")) (.var "input_d")) (.lit 1))), progBits := (some (.lit 1)), progBody := (some normalizedProgramData3), codeDecl := (some ("surface", 3)), witnessDecl := none, codes := [] }

-- Exact source linkage. Binder-renaming cases require a future alpha-equivalence certificate.
theorem normalized_source_checked : normalizedSource = source := by rfl

#verify_clean normalized_source_checked

private noncomputable def nativePlanData0 : Losses := { mixedAxis := 0, axisErased := 0, outcomeSlot := 0, condMerged := 0, condFlattened := 0, magicSiteErased := 0, ancUnprepared := 0, yPrepUnfreed := 0, prepStateErased := 0, rotDetail := 0, frameP := 0, frameC := 0 }

private noncomputable def nativePlanData1 : Resources := { syndrome := (.lit 72), physical := (.lit 79), logical := (.lit 1), records := (.lit 6) }

private noncomputable def nativePlanData2 : (String × FormalRV.QParamQEC.Syntax.CSel) := ("m[0]", (.bits .cRec { lo := (.lit 4), hi := (.lit 6) } 0))

private noncomputable def nativePlanData3 : RecordExport := { source := (.lit 0), register := .m, maybeWritten := false, isOpaque := false, unsupportedEscape := none, binder := none, band := { lo := (.lit 4), hi := (.lit 6) }, depth := 0 }

private noncomputable def nativePlanData4 : PortExport := (.prepared (.lit 0) (.lit 0) 0)

private noncomputable def nativePlanData5 : State := { resources := nativePlanData1, recordSlots := [nativePlanData2], recordExports := [nativePlanData3], ports := [nativePlanData4], binders := [], wireOffset := (.var "rv_database"), depth := 0, blockNext := 1 }

private noncomputable def nativePlanData6 : Resources := { syndrome := (.lit 0), physical := (.lit 0), logical := (.lit 0), records := (.lit 0) }

private noncomputable def nativePlanData7 : State := { resources := nativePlanData6, recordSlots := [], recordExports := [], ports := [], binders := [], wireOffset := (.var "rv_database"), depth := 0, blockNext := 0 }

private noncomputable def nativePlanData8 : FormalRV.QParamQEC.Syntax.Prog := (.stmt (.split (some { sblk := "LogicDataMerged0", yields := [{ lfam := "LogicData", patch := (.add (.var "rv_database") (.var "ctlW")), logical := (.lit 0), lkind := .z, boundDepth := 0 }, { lfam := "LogicData", patch := (.add (.var "rv_database") (.add (.var "addrBase") (.sub (.var "d") (.lit 1)))), logical := (.lit 0), lkind := .z, boundDepth := 0 }, { lfam := "LogicalAncilla", patch := (.lit 0), logical := (.lit 0), lkind := .z, boundDepth := 0 }] })))

private noncomputable def nativePlanData9 : FormalRV.QParamQEC.Syntax.Prog := (.stmt (.decode (.lit 3) (some (.cRec, { lo := (.lit 0), hi := (.lit 6) }))))

private noncomputable def nativePlanData10 : FormalRV.QParamQEC.Syntax.Prog := (.stmt (.decode (.lit 3) (some (.cSyn, { lo := (.lit 0), hi := (.mul (.add (.add (.lit 1) (.sub (.lit 1) (.sub (.lit 1) (.add (.sub (.add (.var "addrBase") (.sub (.var "d") (.lit 1))) (.var "ctlW")) (.sub (.var "ctlW") (.add (.var "addrBase") (.sub (.var "d") (.lit 1)))))))) (.lit 1)) (.lit 24)) }))))

private noncomputable def nativePlanData11 : FormalRV.QParamQEC.Syntax.Prog := (.stmt (.extract (.lit 3) (some { eblk := { fam := "LogicDataMerged0", blk := (.lit 0), log := (.lit 0) }, edst := { lo := (.lit 0), hi := (.mul (.add (.add (.lit 1) (.sub (.lit 1) (.sub (.lit 1) (.add (.sub (.add (.var "addrBase") (.sub (.var "d") (.lit 1))) (.var "ctlW")) (.sub (.var "ctlW") (.add (.var "addrBase") (.sub (.var "d") (.lit 1)))))))) (.lit 1)) (.lit 24)) }, eblocks := 3, eanc := (some { lo := (.lit 7), hi := (.add (.lit 7) (.mul (.add (.add (.lit 1) (.sub (.lit 1) (.sub (.lit 1) (.add (.sub (.add (.var "addrBase") (.sub (.var "d") (.lit 1))) (.var "ctlW")) (.sub (.var "ctlW") (.add (.var "addrBase") (.sub (.var "d") (.lit 1)))))))) (.lit 1)) (.lit 24))) }), eparents := (some [{ lfam := "LogicData", patch := (.add (.var "rv_database") (.var "ctlW")), logical := (.lit 0), lkind := .z, boundDepth := 0 }, { lfam := "LogicData", patch := (.add (.var "rv_database") (.add (.var "addrBase") (.sub (.var "d") (.lit 1)))), logical := (.lit 0), lkind := .z, boundDepth := 0 }, { lfam := "LogicalAncilla", patch := (.lit 0), logical := (.lit 0), lkind := .z, boundDepth := 0 }]) })))

private noncomputable def nativePlanData12 : FormalRV.QParamQEC.Syntax.Prog := (.stmt (.mergeOp [{ lfam := "LogicData", patch := (.add (.var "rv_database") (.var "ctlW")), logical := (.lit 0), lkind := .z, boundDepth := 0 }, { lfam := "LogicData", patch := (.add (.var "rv_database") (.add (.var "addrBase") (.sub (.var "d") (.lit 1)))), logical := (.lit 0), lkind := .z, boundDepth := 0 }, { lfam := "LogicalAncilla", patch := (.lit 0), logical := (.lit 0), lkind := .z, boundDepth := 0 }] (some { mty := "merged3", mname := "LogicDataMerged0", manc := { lo := (.lit 0), hi := (.lit 1) }, mcheckAnc := { lo := (.lit 1), hi := (.lit 7) }, mout := { lo := (.lit 0), hi := (.lit 6) }, mcommuting := true })))

private noncomputable def nativePlanData13 : FormalRV.QParamQEC.Syntax.Prog := (.seq nativePlanData12 nativePlanData11)

private noncomputable def nativePlanData14 : FormalRV.QParamQEC.Syntax.Prog := (.seq nativePlanData13 nativePlanData10)

private noncomputable def nativePlanData15 : FormalRV.QParamQEC.Syntax.Prog := (.seq nativePlanData14 nativePlanData9)

private noncomputable def nativePlanData16 : FormalRV.QParamQEC.Syntax.Prog := (.seq nativePlanData15 nativePlanData8)

private noncomputable def nativePlanData17 : FormalRV.QParamQEC.Syntax.Prog := (.stmt (.alloc .phys { lo := (.lit 1), hi := (.lit 7) }))

private noncomputable def nativePlanData18 : FormalRV.QParamQEC.Syntax.Prog := (.stmt (.prepPlus { lo := (.lit 0), hi := (.lit 1) }))

private noncomputable def nativePlanData19 : FormalRV.QParamQEC.Syntax.Prog := (.stmt (.alloc .phys { lo := (.lit 0), hi := (.lit 1) }))

private noncomputable def nativePlanData20 : FormalRV.QParamQEC.Syntax.Prog := (.seq nativePlanData19 nativePlanData18)

private noncomputable def nativePlanData21 : FormalRV.QParamQEC.Syntax.Prog := (.seq nativePlanData20 nativePlanData17)

private noncomputable def nativePlanData22 : FormalRV.QParamQEC.Syntax.Prog := (.seq nativePlanData21 nativePlanData16)

private noncomputable def nativePlanData23 : FormalRV.QParamQEC.Syntax.Prog := (.stmt (.magic .tState (.lit 1) (some { lo := (.lit 0), hi := (.lit 1) })))

private noncomputable def nativePlanData24 : FormalRV.QParamQEC.Syntax.Prog := (.stmt (.alloc .logical { lo := (.lit 0), hi := (.lit 1) }))

private noncomputable def nativePlanData25 : FormalRV.QParamQEC.Syntax.Prog := (.seq nativePlanData24 nativePlanData23)

private noncomputable def nativePlanData26 : FormalRV.QParamQEC.Syntax.Prog := (.seq nativePlanData25 nativePlanData22)

private noncomputable def nativePlanData27 : FormalRV.QParamPPM.QParamPPMAST := (.measP [{ qubit := (.var "ctlW"), kind := .z, reg := .q }, { qubit := (.add (.var "addrBase") (.sub (.var "d") (.lit 1))), kind := .z, reg := .q }, { qubit := (.lit 0), kind := .z, reg := .anc }] { idx := (.lit 0), reg := .m })

private noncomputable def nativePlanData28 : FormalRV.QParamPPM.QParamPPMAST := (.prepMagic .tState (.lit 0))

private noncomputable def nativePlanData29 : FormalRV.QParamPPM.QParamPPMAST := (.app nativePlanData28 nativePlanData27)

private noncomputable def nativePlanData30 : Resources := { syndrome := (.lit 0), physical := (.lit 0), logical := (.lit 1), records := (.lit 0) }

private noncomputable def nativePlanData31 : State := { resources := nativePlanData30, recordSlots := [], recordExports := [], ports := [nativePlanData4], binders := [], wireOffset := (.var "rv_database"), depth := 0, blockNext := 0 }

private noncomputable def nativePlanData32 : Plan := (.node { source := nativePlanData28, target := nativePlanData25, before := nativePlanData7, after := nativePlanData31, serialBefore := 0, serialAfter := 0, losses := nativePlanData0, loopPitch := none, callee := none } [])

private noncomputable def nativePlanData33 : Plan := (.node { source := nativePlanData27, target := nativePlanData22, before := nativePlanData31, after := nativePlanData5, serialBefore := 0, serialAfter := 0, losses := nativePlanData0, loopPitch := none, callee := none } [])

private noncomputable def nativePlanData34 : Plan := (.node { source := nativePlanData29, target := nativePlanData26, before := nativePlanData7, after := nativePlanData5, serialBefore := 0, serialAfter := 0, losses := nativePlanData0, loopPitch := none, callee := none } [nativePlanData32, nativePlanData33])

private noncomputable def nativePlanData35 : State := { resources := nativePlanData1, recordSlots := [], recordExports := [nativePlanData3], ports := [nativePlanData4], binders := [], wireOffset := (.lit 0), depth := 0, blockNext := 0 }

private noncomputable def nativePlanData36 : State := { resources := nativePlanData6, recordSlots := [], recordExports := [], ports := [], binders := [], wireOffset := (.lit 0), depth := 0, blockNext := 0 }

private noncomputable def nativePlanData37 : FormalRV.QParamQEC.Syntax.Prog := (.call "probe" [(.var "input_d"), (.var "input_addrBase"), (.var "input_ctlW"), (.lit 0), (.lit 0), (.lit 0), (.lit 0), (.lit 0), (.var "LogicData"), (.var "LogicalAncilla")])

private noncomputable def nativePlanData38 : FormalRV.QParamPPM.QParamPPMAST := (.call "probe" [(.var "input_d"), (.var "input_addrBase"), (.var "input_ctlW")] (.gen (.var "#i")))

private noncomputable def nativePlanData39 : Callee := { name := "probe", formals := ["d", "addrBase", "ctlW", "rv_database", "rv_ancillabase", "rv_logicalancillabase", "rv_synbase", "rv_recbase", "LogicData", "LogicalAncilla"], body := nativePlanData26, losses := { mixedAxis := 0, axisErased := 0, outcomeSlot := 0, condMerged := 0, condFlattened := 0, magicSiteErased := 0, ancUnprepared := 0, yPrepUnfreed := 0, prepStateErased := 0, rotDetail := 0, frameP := 0, frameC := 0 }, widths := nativePlanData1, records := [nativePlanData3], ports := [nativePlanData4], selfRank := none, recursion := none }

private noncomputable def nativePlanData40 : Plan := (.node { source := nativePlanData38, target := nativePlanData37, before := nativePlanData36, after := nativePlanData35, serialBefore := 0, serialAfter := 1, losses := nativePlanData0, loopPitch := none, callee := (some nativePlanData39) } [])

noncomputable def plans : List (Option String × Plan) := [((some "probe"), nativePlanData34), (none, nativePlanData40)]

private theorem nativeCoverageChecked :
    FormalRV.Compile.NativePlanCoverage.checkFile normalizedSource target plans = true := by
  decide +kernel

private theorem nativeReservationsChecked :
    FormalRV.Compile.NativePlanReservations.checkFile normalizedSource target plans = true := by
  unfold FormalRV.Compile.NativePlanReservations.checkFile
  rw [nativeCoverageChecked]
  decide +kernel

private theorem nativeMeasurementsChecked :
    FormalRV.Compile.NativePlanMeasurements.checkFile normalizedSource target plans = true := by
  unfold FormalRV.Compile.NativePlanMeasurements.checkFile
  rw [nativeReservationsChecked]
  decide +kernel

private theorem nativeCallsChecked :
    FormalRV.Compile.NativePlanCalls.checkFile normalizedSource target plans = true := by
  unfold FormalRV.Compile.NativePlanCalls.checkFile
  rw [nativeMeasurementsChecked]
  decide +kernel

private theorem nativeHeadersChecked :
    FormalRV.Compile.NativePlanHeaders.checkFile normalizedSource target plans = true := by
  unfold FormalRV.Compile.NativePlanHeaders.checkFile
  rw [nativeCallsChecked]
  decide +kernel

private theorem nativeOperandsChecked :
    FormalRV.Compile.NativePlanOperands.checkFile normalizedSource target plans = true := by
  unfold FormalRV.Compile.NativePlanOperands.checkFile
  rw [nativeHeadersChecked]
  decide +kernel

private theorem nativeRecordsChecked :
    FormalRV.Compile.NativePlanRecords.checkFile normalizedSource target plans = true := by
  unfold FormalRV.Compile.NativePlanRecords.checkFile
  rw [nativeOperandsChecked]
  decide +kernel

private theorem nativeAllocationChecked :
    FormalRV.Compile.NativePlanAllocation.checkFile normalizedSource target plans = true := by
  unfold FormalRV.Compile.NativePlanAllocation.checkFile
  rw [nativeRecordsChecked]
  decide +kernel

private theorem nativePortBoundsChecked :
    FormalRV.Compile.NativePlanPortBounds.checkFile normalizedSource target plans = true := by
  unfold FormalRV.Compile.NativePlanPortBounds.checkFile
  rw [nativeAllocationChecked]
  decide +kernel

theorem port_bounds_checked :
    FormalRV.Compile.NativePlanPortBounds.checkFile normalizedSource target plans = true :=
  nativePortBoundsChecked

#verify_clean port_bounds_checked

theorem source_port_bounds_checked :
    FormalRV.Compile.NativePlanPortBounds.checkFile source target plans = true := by
  rw [← normalized_source_checked]
  exact port_bounds_checked

#verify_clean source_port_bounds_checked

theorem allocation_checked :
    FormalRV.Compile.NativePlanAllocation.checkFile normalizedSource target plans = true := by
  have h := port_bounds_checked
  simp only [FormalRV.Compile.NativePlanPortBounds.checkFile, Bool.and_eq_true] at h
  exact h.1

#verify_clean allocation_checked

theorem source_allocation_checked :
    FormalRV.Compile.NativePlanAllocation.checkFile source target plans = true := by
  rw [← normalized_source_checked]
  exact allocation_checked

#verify_clean source_allocation_checked

theorem records_checked :
    FormalRV.Compile.NativePlanRecords.checkFile normalizedSource target plans = true := by
  have h := allocation_checked
  simp only [FormalRV.Compile.NativePlanAllocation.checkFile, Bool.and_eq_true] at h
  exact h.1

#verify_clean records_checked

theorem source_records_checked :
    FormalRV.Compile.NativePlanRecords.checkFile source target plans = true := by
  rw [← normalized_source_checked]
  exact records_checked

#verify_clean source_records_checked

theorem operands_checked :
    FormalRV.Compile.NativePlanOperands.checkFile normalizedSource target plans = true := by
  have h := records_checked
  simp only [FormalRV.Compile.NativePlanRecords.checkFile, Bool.and_eq_true] at h
  exact h.1

#verify_clean operands_checked

theorem source_checked :
    FormalRV.Compile.NativePlanOperands.checkFile source target plans = true := by
  rw [← normalized_source_checked]
  exact operands_checked

#verify_clean source_checked

theorem headers_checked :
    FormalRV.Compile.NativePlanHeaders.checkFile normalizedSource target plans = true := by
  have h := operands_checked
  simp only [FormalRV.Compile.NativePlanOperands.checkFile, Bool.and_eq_true] at h
  exact h.1

#verify_clean headers_checked

theorem calls_checked :
    FormalRV.Compile.NativePlanCalls.checkFile normalizedSource target plans = true := by
  have h := headers_checked
  simp only [FormalRV.Compile.NativePlanHeaders.checkFile, Bool.and_eq_true] at h
  exact h.1

#verify_clean calls_checked

theorem measurements_checked :
    FormalRV.Compile.NativePlanMeasurements.checkFile normalizedSource target plans = true := by
  have h := calls_checked
  simp only [FormalRV.Compile.NativePlanCalls.checkFile, Bool.and_eq_true] at h
  exact h.1

#verify_clean measurements_checked

theorem reservations_checked :
    FormalRV.Compile.NativePlanReservations.checkFile normalizedSource target plans = true := by
  have h := measurements_checked
  simp only [FormalRV.Compile.NativePlanMeasurements.checkFile, Bool.and_eq_true] at h
  exact h.1

#verify_clean reservations_checked

theorem structure_checked :
    FormalRV.Compile.NativePlanCoverage.checkFile normalizedSource target plans = true := by
  have h := reservations_checked
  simp only [FormalRV.Compile.NativePlanReservations.checkFile, Bool.and_eq_true] at h
  exact h.1

#verify_clean structure_checked

theorem roots_linked : checkRoots normalizedSource target plans = true :=
  (FormalRV.Compile.NativePlanCoverage.file_roots structure_checked).1

#verify_clean roots_linked

theorem artifact_checked : FormalRV.Compile.NativePlanArtifact.Certificate
    (sourceText.getD "") qecText source target plans :=
  ⟨source_text_checked, target_text_checked, source_port_bounds_checked⟩

#verify_clean artifact_checked

theorem code_selection_checked : FormalRV.Compile.CodeSelection.check source target = true := by
  decide +kernel

#verify_clean code_selection_checked

theorem selected_artifact_checked : FormalRV.Compile.NativePlanArtifact.SelectedCertificate
    (sourceText.getD "") qecText source target plans :=
  ⟨artifact_checked, code_selection_checked⟩

#verify_clean selected_artifact_checked

theorem emitted_extraction_checked : FormalRV.Compile.EmittedExtraction.checkFile target = true := by
  decide +kernel

#verify_clean emitted_extraction_checked

theorem extraction_artifact_checked : FormalRV.Compile.NativePlanArtifact.ExtractionCertificate
    (sourceText.getD "") qecText source target plans :=
  ⟨selected_artifact_checked, emitted_extraction_checked⟩

#verify_clean extraction_artifact_checked

theorem recursion_checked : FormalRV.Compile.NativePlanRecursion.checkFile source plans = true := by
  decide +kernel

#verify_clean recursion_checked

theorem recursion_artifact_checked : FormalRV.Compile.NativePlanArtifact.RecursionCertificate
    (sourceText.getD "") qecText source target plans :=
  ⟨extraction_artifact_checked, recursion_checked⟩

#verify_clean recursion_artifact_checked

theorem capacity_checked : FormalRV.Compile.QecGlobalCapacity.checkFile target = true := by
  decide +kernel

#verify_clean capacity_checked

theorem capacity_artifact_checked : FormalRV.Compile.NativePlanArtifact.CapacityCertificate
    (sourceText.getD "") qecText source target plans :=
  ⟨recursion_artifact_checked, capacity_checked⟩

#verify_clean capacity_artifact_checked

theorem data_capacity_checked : FormalRV.Compile.QecDataCapacity.checkFile target = true := by
  decide +kernel

#verify_clean data_capacity_checked

theorem data_artifact_checked : FormalRV.Compile.NativePlanArtifact.DataCertificate
    (sourceText.getD "") qecText source target plans :=
  ⟨capacity_artifact_checked, data_capacity_checked⟩

#verify_clean data_artifact_checked

artifact_proof_text_def actualSource from "compiler/test/fixtures/translation/RelocatedParentAlias.qppm"
artifact_line_text_def actualTarget from "FormalRV/Examples/EmittedExtraction/RelocatedAlias.qec"

theorem source_file_fresh : actualSource = sourceText.getD "" := by rfl

theorem target_file_fresh : actualTarget = qecText := by
  apply String.toList_injective
  unfold actualTarget qecText
  simp only [String.toList_ofList]
  rfl

theorem files_checked : FormalRV.Compile.NativePlanArtifact.Certificate
    actualSource actualTarget source target plans := by
  rw [source_file_fresh, target_file_fresh]
  exact artifact_checked

theorem selected_files_checked : FormalRV.Compile.NativePlanArtifact.SelectedCertificate
    actualSource actualTarget source target plans := by
  rw [source_file_fresh, target_file_fresh]
  exact selected_artifact_checked

#verify_clean selected_files_checked

theorem extraction_files_checked : FormalRV.Compile.NativePlanArtifact.ExtractionCertificate
    actualSource actualTarget source target plans := by
  rw [source_file_fresh, target_file_fresh]
  exact extraction_artifact_checked

#verify_clean extraction_files_checked

theorem recursion_files_checked : FormalRV.Compile.NativePlanArtifact.RecursionCertificate
    actualSource actualTarget source target plans := by
  rw [source_file_fresh, target_file_fresh]
  exact recursion_artifact_checked

#verify_clean recursion_files_checked

theorem capacity_files_checked : FormalRV.Compile.NativePlanArtifact.CapacityCertificate
    actualSource actualTarget source target plans := by
  rw [source_file_fresh, target_file_fresh]
  exact capacity_artifact_checked

#verify_clean capacity_files_checked

theorem data_files_checked : FormalRV.Compile.NativePlanArtifact.DataCertificate
    actualSource actualTarget source target plans := by
  rw [source_file_fresh, target_file_fresh]
  exact data_artifact_checked

#verify_clean data_files_checked

#verify_clean source_file_fresh
#verify_clean target_file_fresh
#verify_clean files_checked

end FormalRV.Examples.EmittedExtraction.RelocatedAlias
