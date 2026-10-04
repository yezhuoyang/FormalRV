import FormalRV.Compile.Artifact.ArtifactRenderChunks
import FormalRV.Compile.Artifact.ArtifactSourceText
import FormalRV.Compile.NativePlan.NativePlanArtifact
import FormalRV.QParamQEC.Syntax

/- Generated from the actual OCaml source and target ASTs.
No compilation rule is replayed here, and loops/calls are not expanded.
The exporter, source parser, and raw-text/tree association are trusted boundaries. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

namespace FormalRV.Examples.ResourceComposition.NestedCalls

private noncomputable def sourceProgramData0 : FormalRV.QParamPPM.QParamPPMAST := (.measP [{ qubit := (.var "a"), kind := .z, reg := .anc }] { idx := (.var "r"), reg := .c })

private noncomputable def sourceProgramData1 : FormalRV.QParamPPM.QParamPPMAST := (.prepMagic .yState (.var "a"))

private noncomputable def sourceProgramData2 : FormalRV.QParamPPM.QParamPPMAST := (.app sourceProgramData1 sourceProgramData0)

private noncomputable def sourceProgramData3 : FormalRV.QParamPPM.QParamPPMAST := (.call "refresh" [(.var "a"), (.var "r")] (.gen (.var "#i")))

private noncomputable def sourceProgramData4 : FormalRV.QParamPPM.QParamPPMAST := (.call "wrapper" [(.add (.var "i") (.lit 1)), (.lit 1)] (.gen (.var "#i")))

private noncomputable def sourceProgramData5 : FormalRV.QParamPPM.QParamPPMAST := (.forRange "j" (.lit 0) (.var "n") sourceProgramData4)

private noncomputable def sourceProgramData6 : FormalRV.QParamPPM.QParamPPMAST := (.measP [{ qubit := (.lit 0), kind := .z, reg := .q }] { idx := (.lit 0), reg := .c })

private noncomputable def sourceProgramData7 : FormalRV.QParamPPM.QParamPPMAST := (.app sourceProgramData6 sourceProgramData5)

private noncomputable def sourceProgramData8 : FormalRV.QParamPPM.QParamPPMAST := (.prepMagic .cczState (.var "i"))

private noncomputable def sourceProgramData9 : FormalRV.QParamPPM.QParamPPMAST := (.app sourceProgramData8 sourceProgramData7)

private noncomputable def targetProgramData0 : FormalRV.QParamQEC.Syntax.Prog := (.call "wrapper" [(.add (.var "i") (.lit 1)), (.lit 1), (.lit 0), (.add (.add (.lit 3) (.mul (.var "j") (.lit 3))) (.lit 0)), (.add (.add (.lit 3) (.var "j")) (.lit 0)), (.add (.lit 0) (.lit 0)), (.add (.add (.lit 2) (.mul (.var "j") (.lit 2))) (.lit 0)), (.var "LogicData"), (.var "LogicalAncilla")])

private noncomputable def targetProgramData1 : FormalRV.QParamQEC.Syntax.Prog := (.forRange "j" (.lit 0) (.var "n") targetProgramData0)

private noncomputable def targetProgramData2 : FormalRV.QParamQEC.Syntax.Prog := (.stmt (.split (some { sblk := "LogicDataMerged0", yields := [{ lfam := "LogicData", patch := (.lit 0), logical := (.lit 0), lkind := .z, boundDepth := 0 }] })))

private noncomputable def targetProgramData3 : FormalRV.QParamQEC.Syntax.Prog := (.stmt (.decode (.lit 1) (some (.cRec, { lo := (.lit 0), hi := (.lit 2) }))))

private noncomputable def targetProgramData4 : FormalRV.QParamQEC.Syntax.Prog := (.stmt (.decode (.lit 1) (some (.cSyn, { lo := (.lit 0), hi := (.lit 0) }))))

private noncomputable def targetProgramData5 : FormalRV.QParamQEC.Syntax.Prog := (.stmt (.extract (.lit 1) (some { eblk := { fam := "LogicDataMerged0", blk := (.lit 0), log := (.lit 0) }, edst := { lo := (.lit 0), hi := (.lit 0) }, eblocks := 1, eanc := (some { lo := (.lit 3), hi := (.lit 3) }), eparents := (some [{ lfam := "LogicData", patch := (.lit 0), logical := (.lit 0), lkind := .z, boundDepth := 0 }]) })))

private noncomputable def targetProgramData6 : FormalRV.QParamQEC.Syntax.Prog := (.stmt (.mergeOp [{ lfam := "LogicData", patch := (.lit 0), logical := (.lit 0), lkind := .z, boundDepth := 0 }] (some { mty := "merged1", mname := "LogicDataMerged0", manc := { lo := (.lit 0), hi := (.lit 1) }, mcheckAnc := { lo := (.lit 1), hi := (.lit 3) }, mout := { lo := (.lit 0), hi := (.lit 2) }, mcommuting := true })))

private noncomputable def targetProgramData7 : FormalRV.QParamQEC.Syntax.Prog := (.seq targetProgramData6 targetProgramData5)

private noncomputable def targetProgramData8 : FormalRV.QParamQEC.Syntax.Prog := (.seq targetProgramData7 targetProgramData4)

private noncomputable def targetProgramData9 : FormalRV.QParamQEC.Syntax.Prog := (.seq targetProgramData8 targetProgramData3)

private noncomputable def targetProgramData10 : FormalRV.QParamQEC.Syntax.Prog := (.seq targetProgramData9 targetProgramData2)

private noncomputable def targetProgramData11 : FormalRV.QParamQEC.Syntax.Prog := (.stmt (.alloc .phys { lo := (.lit 1), hi := (.lit 3) }))

private noncomputable def targetProgramData12 : FormalRV.QParamQEC.Syntax.Prog := (.stmt (.prepPlus { lo := (.lit 0), hi := (.lit 1) }))

private noncomputable def targetProgramData13 : FormalRV.QParamQEC.Syntax.Prog := (.stmt (.alloc .phys { lo := (.lit 0), hi := (.lit 1) }))

private noncomputable def targetProgramData14 : FormalRV.QParamQEC.Syntax.Prog := (.seq targetProgramData13 targetProgramData12)

private noncomputable def targetProgramData15 : FormalRV.QParamQEC.Syntax.Prog := (.seq targetProgramData14 targetProgramData11)

private noncomputable def targetProgramData16 : FormalRV.QParamQEC.Syntax.Prog := (.seq targetProgramData15 targetProgramData10)

private noncomputable def targetProgramData17 : FormalRV.QParamQEC.Syntax.Prog := (.seq targetProgramData16 targetProgramData1)

private noncomputable def targetProgramData18 : FormalRV.QParamQEC.Syntax.Prog := (.stmt (.magic .cczState (.lit 1) (some { lo := (.lit 0), hi := (.lit 3) })))

private noncomputable def targetProgramData19 : FormalRV.QParamQEC.Syntax.Prog := (.stmt (.alloc .logical { lo := (.lit 0), hi := (.lit 3) }))

private noncomputable def targetProgramData20 : FormalRV.QParamQEC.Syntax.Prog := (.seq targetProgramData19 targetProgramData18)

private noncomputable def targetProgramData21 : FormalRV.QParamQEC.Syntax.Prog := (.seq targetProgramData20 targetProgramData17)

private noncomputable def targetProgramData22 : FormalRV.QParamQEC.Syntax.Prog := (.stmt (.split (some { sblk := "LogicDataMerged0", yields := [{ lfam := "LogicalAncilla", patch := (.lit 0), logical := (.lit 0), lkind := .z, boundDepth := 0 }] })))

private noncomputable def targetProgramData23 : FormalRV.QParamQEC.Syntax.Prog := (.stmt (.extract (.lit 1) (some { eblk := { fam := "LogicDataMerged0", blk := (.lit 0), log := (.lit 0) }, edst := { lo := (.lit 0), hi := (.lit 0) }, eblocks := 1, eanc := (some { lo := (.lit 3), hi := (.lit 3) }), eparents := (some [{ lfam := "LogicalAncilla", patch := (.lit 0), logical := (.lit 0), lkind := .z, boundDepth := 0 }]) })))

private noncomputable def targetProgramData24 : FormalRV.QParamQEC.Syntax.Prog := (.stmt (.mergeOp [{ lfam := "LogicalAncilla", patch := (.lit 0), logical := (.lit 0), lkind := .z, boundDepth := 0 }] (some { mty := "merged1", mname := "LogicDataMerged0", manc := { lo := (.lit 0), hi := (.lit 1) }, mcheckAnc := { lo := (.lit 1), hi := (.lit 3) }, mout := { lo := (.lit 0), hi := (.lit 2) }, mcommuting := true })))

private noncomputable def targetProgramData25 : FormalRV.QParamQEC.Syntax.Prog := (.seq targetProgramData24 targetProgramData23)

private noncomputable def targetProgramData26 : FormalRV.QParamQEC.Syntax.Prog := (.seq targetProgramData25 targetProgramData4)

private noncomputable def targetProgramData27 : FormalRV.QParamQEC.Syntax.Prog := (.seq targetProgramData26 targetProgramData3)

private noncomputable def targetProgramData28 : FormalRV.QParamQEC.Syntax.Prog := (.seq targetProgramData27 targetProgramData22)

private noncomputable def targetProgramData29 : FormalRV.QParamQEC.Syntax.Prog := (.seq targetProgramData15 targetProgramData28)

private noncomputable def targetProgramData30 : FormalRV.QParamQEC.Syntax.Prog := (.stmt (.prepState .yPlus { lo := (.lit 0), hi := (.lit 1) }))

private noncomputable def targetProgramData31 : FormalRV.QParamQEC.Syntax.Prog := (.stmt (.alloc .logical { lo := (.lit 0), hi := (.lit 1) }))

private noncomputable def targetProgramData32 : FormalRV.QParamQEC.Syntax.Prog := (.seq targetProgramData31 targetProgramData30)

private noncomputable def targetProgramData33 : FormalRV.QParamQEC.Syntax.Prog := (.seq targetProgramData32 targetProgramData29)

private noncomputable def targetProgramData34 : FormalRV.QParamQEC.Syntax.Prog := (.call "refresh" [(.var "a"), (.var "r"), (.var "rv_database"), (.lit 0), (.lit 0), (.lit 0), (.lit 0), (.var "LogicData"), (.var "LogicalAncilla")])

noncomputable def source : FormalRV.QParamQEC.Syntax.SourceFile :=
  { params := ["i", "n"], gadgets := [{ name := "refresh", params := ["a", "r"], body := sourceProgramData2 }, { name := "wrapper", params := ["a", "r"], body := sourceProgramData3 }], progQubits := (some (.lit 1)), progBits := (some (.lit 3)), progBody := (some sourceProgramData9), codeDecl := (some ("surface", 1)), witnessDecl := (some [("i", 0), ("n", 2)]), codes := [] }

noncomputable def target : FormalRV.QParamQEC.Syntax.File :=
  { params := ["i", "n"], witness := [("i", 0), ("n", 2)], codes := [{ name := "Surface", n := 1, k := 1, d := 1, stabs := [], logX := [(.uniform .x [0])], logZ := [(.uniform .z [0])] }], mergedDecls := [("merged1", "Surface", 1)], gadgets := [{ gname := "refresh", gformals := [(.idx "a"), (.idx "r"), (.idx "rv_database"), (.idx "rv_ancillabase"), (.idx "rv_logicalancillabase"), (.idx "rv_synbase"), (.idx "rv_recbase"), (.fam "Surface" (.lit 1) "LogicData"), (.fam "Surface" (.add (.lit 3) (.var "n")) "LogicalAncilla")], gbody := targetProgramData33, gtotals := { tBits := (.lit 2), tAnc := (.lit 3), tQubits := (.lit 1) } }, { gname := "wrapper", gformals := [(.idx "a"), (.idx "r"), (.idx "rv_database"), (.idx "rv_ancillabase"), (.idx "rv_logicalancillabase"), (.idx "rv_synbase"), (.idx "rv_recbase"), (.fam "Surface" (.lit 1) "LogicData"), (.fam "Surface" (.add (.lit 3) (.var "n")) "LogicalAncilla")], gbody := targetProgramData34, gtotals := { tBits := (.lit 2), tAnc := (.lit 3), tQubits := (.lit 1) } }], progFormals := [(.fam "Surface" (.lit 1) "LogicData"), (.fam "Surface" (.add (.lit 3) (.var "n")) "LogicalAncilla")], progQ := (some (.lit 1)), progC := (some (.add (.lit 3) (.add (.lit 2) (.mul (.var "n") (.lit 2))))), progAnc := (some (.add (.lit 3) (.mul (.var "n") (.lit 3)))), body := targetProgramData21, ftotals := { tBits := (.add (.lit 2) (.mul (.var "n") (.lit 2))), tAnc := (.add (.lit 3) (.mul (.var "n") (.lit 3))), tQubits := (.lit 1) } }

artifact_proof_literal_def sourceTextValue := "params i, n\nwitness i=0, n=2\ncode surface d=1\n\ngadget refresh(a, r):\n  prepare |Y+> -> ancilla[a]\n  measure Z ancilla[a] -> c[r]\n\ngadget wrapper(a, r):\n  refresh(a, r)\n\nprogram[q: 1, c: 3]:\n  prepare |CCZ> -> ancilla[i]\n  measure Z data[0] -> c[0]\n  for 0 <= j < n:\n    wrapper(i+1, 1)\n"

noncomputable def sourceText : Option String := some sourceTextValue

artifact_checked_text qecText := "params  i, n\nwitness i=0, n=2\n\ncodes:\n  Surface [[1,1,1]]:\n    logX[0] X[0]\n    logZ[0] Z[0]\n  merged1 = canonical_product base=Surface factors=1 requires=commuting_factors(P) blocks=distinct(family,block) n=sum(n)+1 k=sum(k)-rank(P_mod_base_checks) distance=unclaimed ancillas=1 checks=(base_checks,P*X[a],X[a]) check_signs=decoded_outcomes check_scope=(P*X[a],X[a]) check_prepare=|+> check_read=X split=Z\n\ngadget refresh[LogicData: 1, c: 2, ancilla: 3](a, r, rv_database, rv_ancillabase, rv_logicalancillabase, rv_synbase, rv_recbase, Surface[1] LogicData, Surface[3 + n] LogicalAncilla):\n  alloc LogicalAncilla[0,1)\n  prepare |Y+> -> LogicalAncilla[0,1)\n  alloc ancilla[0,1)\n  prepare |+> -> ancilla[0,1)\n  alloc ancilla[1,3)\n  merged1 LogicDataMerged0 = merge Z[LogicalAncilla[0][0]] with ancilla[0,1) checks ancilla[1,3) -> c[0,2) commuting=proved\n  extract LogicDataMerged0[0][0] rounds=1 using ancilla[3,3) -> syndrome[0,0)\n  decode rounds=1 syndrome[0,0)\n  decode rounds=1 c[0,2)\n  Z[LogicalAncilla[0][0]] = split LogicDataMerged0\n\ngadget wrapper[LogicData: 1, c: 2, ancilla: 3](a, r, rv_database, rv_ancillabase, rv_logicalancillabase, rv_synbase, rv_recbase, Surface[1] LogicData, Surface[3 + n] LogicalAncilla):\n  refresh(a, r, rv_database, 0, 0, 0, 0, LogicData, LogicalAncilla)\n\nprogram[LogicData: 1, c: n*2 + 5, ancilla: n*3 + 3] (Surface[1] LogicData, Surface[3 + n] LogicalAncilla):\n  alloc LogicalAncilla[0,3)\n  1 magic |CCZ> -> LogicalAncilla[0,3)\n  alloc ancilla[0,1)\n  prepare |+> -> ancilla[0,1)\n  alloc ancilla[1,3)\n  merged1 LogicDataMerged0 = merge Z[LogicData[0][0]] with ancilla[0,1) checks ancilla[1,3) -> c[0,2) commuting=proved\n  extract LogicDataMerged0[0][0] rounds=1 using ancilla[3,3) -> syndrome[0,0)\n  decode rounds=1 syndrome[0,0)\n  decode rounds=1 c[0,2)\n  Z[LogicData[0][0]] = split LogicDataMerged0\n  for 0 <= j < n:\n    wrapper(i + 1, 1, 0, j*3 + 3, j + 3, 0, j*2 + 2, LogicData, LogicalAncilla)\n\nresource { merges: 2, extracts: 2, decodes: 4, allocs: 6, magic: 1, frames: 0, ppmrots: 0, log_meas: 0, calls: 2, loops: 1, guards: 0, preps: 1 }\n"

end FormalRV.Examples.ResourceComposition.NestedCalls

namespace FormalRV.Examples.ResourceComposition.NestedCalls

set_option maxRecDepth 100000
set_option maxHeartbeats 8000000
set_option linter.unusedSimpArgs false

open FormalRV.Compile.NativeLoweringPlan

artifact_source_lines_def sourceLines := "params i, n\nwitness i=0, n=2\ncode surface d=1\n\ngadget refresh(a, r):\n  prepare |Y+> -> ancilla[a]\n  measure Z ancilla[a] -> c[r]\n\ngadget wrapper(a, r):\n  refresh(a, r)\n\nprogram[q: 1, c: 3]:\n  prepare |CCZ> -> ancilla[i]\n  measure Z data[0] -> c[0]\n  for 0 <= j < n:\n    wrapper(i+1, 1)\n"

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

private noncomputable def normalizedProgramData0 : FormalRV.QParamPPM.QParamPPMAST := (.measP [{ qubit := (.var "a"), kind := .z, reg := .anc }] { idx := (.var "r"), reg := .c })

private noncomputable def normalizedProgramData1 : FormalRV.QParamPPM.QParamPPMAST := (.prepMagic .yState (.var "a"))

private noncomputable def normalizedProgramData2 : FormalRV.QParamPPM.QParamPPMAST := (.app normalizedProgramData1 normalizedProgramData0)

private noncomputable def normalizedProgramData3 : FormalRV.QParamPPM.QParamPPMAST := (.call "refresh" [(.var "a"), (.var "r")] (.gen (.var "#i")))

private noncomputable def normalizedProgramData4 : FormalRV.QParamPPM.QParamPPMAST := (.call "wrapper" [(.add (.var "i") (.lit 1)), (.lit 1)] (.gen (.var "#i")))

private noncomputable def normalizedProgramData5 : FormalRV.QParamPPM.QParamPPMAST := (.forRange "j" (.lit 0) (.var "n") normalizedProgramData4)

private noncomputable def normalizedProgramData6 : FormalRV.QParamPPM.QParamPPMAST := (.measP [{ qubit := (.lit 0), kind := .z, reg := .q }] { idx := (.lit 0), reg := .c })

private noncomputable def normalizedProgramData7 : FormalRV.QParamPPM.QParamPPMAST := (.app normalizedProgramData6 normalizedProgramData5)

private noncomputable def normalizedProgramData8 : FormalRV.QParamPPM.QParamPPMAST := (.prepMagic .cczState (.var "i"))

private noncomputable def normalizedProgramData9 : FormalRV.QParamPPM.QParamPPMAST := (.app normalizedProgramData8 normalizedProgramData7)

noncomputable def normalizedSource : FormalRV.QParamQEC.Syntax.SourceFile := { params := ["i", "n"], gadgets := [{ name := "refresh", params := ["a", "r"], body := normalizedProgramData2 }, { name := "wrapper", params := ["a", "r"], body := normalizedProgramData3 }], progQubits := (some (.lit 1)), progBits := (some (.lit 3)), progBody := (some normalizedProgramData9), codeDecl := (some ("surface", 1)), witnessDecl := (some [("i", 0), ("n", 2)]), codes := [] }

-- Exact source linkage. Binder-renaming cases require a future alpha-equivalence certificate.
theorem normalized_source_checked : normalizedSource = source := by rfl

#verify_clean normalized_source_checked

private noncomputable def nativePlanData0 : Losses := { mixedAxis := 0, axisErased := 0, outcomeSlot := 0, condMerged := 0, condFlattened := 0, magicSiteErased := 0, ancUnprepared := 0, yPrepUnfreed := 0, prepStateErased := 0, rotDetail := 0, frameP := 0, frameC := 0 }

private noncomputable def nativePlanData1 : Resources := { syndrome := (.lit 0), physical := (.lit 3), logical := (.lit 1), records := (.lit 2) }

private noncomputable def nativePlanData2 : (String × FormalRV.QParamQEC.Syntax.CSel) := ("c[r]", (.bits .cRec { lo := (.lit 0), hi := (.lit 2) } 0))

private noncomputable def nativePlanData3 : RecordExport := { source := (.var "r"), register := .c, maybeWritten := false, isOpaque := false, unsupportedEscape := none, binder := none, band := { lo := (.lit 0), hi := (.lit 2) }, depth := 0 }

private noncomputable def nativePlanData4 : PortExport := (.prepared (.var "a") (.lit 0) 0)

private noncomputable def nativePlanData5 : State := { resources := nativePlanData1, recordSlots := [nativePlanData2], recordExports := [nativePlanData3], ports := [nativePlanData4], binders := [], wireOffset := (.var "rv_database"), depth := 0, blockNext := 1 }

private noncomputable def nativePlanData6 : Resources := { syndrome := (.lit 0), physical := (.lit 0), logical := (.lit 0), records := (.lit 0) }

private noncomputable def nativePlanData7 : State := { resources := nativePlanData6, recordSlots := [], recordExports := [], ports := [], binders := [], wireOffset := (.var "rv_database"), depth := 0, blockNext := 0 }

private noncomputable def nativePlanData8 : FormalRV.QParamQEC.Syntax.Prog := (.stmt (.split (some { sblk := "LogicDataMerged0", yields := [{ lfam := "LogicalAncilla", patch := (.lit 0), logical := (.lit 0), lkind := .z, boundDepth := 0 }] })))

private noncomputable def nativePlanData9 : FormalRV.QParamQEC.Syntax.Prog := (.stmt (.decode (.lit 1) (some (.cRec, { lo := (.lit 0), hi := (.lit 2) }))))

private noncomputable def nativePlanData10 : FormalRV.QParamQEC.Syntax.Prog := (.stmt (.decode (.lit 1) (some (.cSyn, { lo := (.lit 0), hi := (.lit 0) }))))

private noncomputable def nativePlanData11 : FormalRV.QParamQEC.Syntax.Prog := (.stmt (.extract (.lit 1) (some { eblk := { fam := "LogicDataMerged0", blk := (.lit 0), log := (.lit 0) }, edst := { lo := (.lit 0), hi := (.lit 0) }, eblocks := 1, eanc := (some { lo := (.lit 3), hi := (.lit 3) }), eparents := (some [{ lfam := "LogicalAncilla", patch := (.lit 0), logical := (.lit 0), lkind := .z, boundDepth := 0 }]) })))

private noncomputable def nativePlanData12 : FormalRV.QParamQEC.Syntax.Prog := (.stmt (.mergeOp [{ lfam := "LogicalAncilla", patch := (.lit 0), logical := (.lit 0), lkind := .z, boundDepth := 0 }] (some { mty := "merged1", mname := "LogicDataMerged0", manc := { lo := (.lit 0), hi := (.lit 1) }, mcheckAnc := { lo := (.lit 1), hi := (.lit 3) }, mout := { lo := (.lit 0), hi := (.lit 2) }, mcommuting := true })))

private noncomputable def nativePlanData13 : FormalRV.QParamQEC.Syntax.Prog := (.seq nativePlanData12 nativePlanData11)

private noncomputable def nativePlanData14 : FormalRV.QParamQEC.Syntax.Prog := (.seq nativePlanData13 nativePlanData10)

private noncomputable def nativePlanData15 : FormalRV.QParamQEC.Syntax.Prog := (.seq nativePlanData14 nativePlanData9)

private noncomputable def nativePlanData16 : FormalRV.QParamQEC.Syntax.Prog := (.seq nativePlanData15 nativePlanData8)

private noncomputable def nativePlanData17 : FormalRV.QParamQEC.Syntax.Prog := (.stmt (.alloc .phys { lo := (.lit 1), hi := (.lit 3) }))

private noncomputable def nativePlanData18 : FormalRV.QParamQEC.Syntax.Prog := (.stmt (.prepPlus { lo := (.lit 0), hi := (.lit 1) }))

private noncomputable def nativePlanData19 : FormalRV.QParamQEC.Syntax.Prog := (.stmt (.alloc .phys { lo := (.lit 0), hi := (.lit 1) }))

private noncomputable def nativePlanData20 : FormalRV.QParamQEC.Syntax.Prog := (.seq nativePlanData19 nativePlanData18)

private noncomputable def nativePlanData21 : FormalRV.QParamQEC.Syntax.Prog := (.seq nativePlanData20 nativePlanData17)

private noncomputable def nativePlanData22 : FormalRV.QParamQEC.Syntax.Prog := (.seq nativePlanData21 nativePlanData16)

private noncomputable def nativePlanData23 : FormalRV.QParamQEC.Syntax.Prog := (.stmt (.prepState .yPlus { lo := (.lit 0), hi := (.lit 1) }))

private noncomputable def nativePlanData24 : FormalRV.QParamQEC.Syntax.Prog := (.stmt (.alloc .logical { lo := (.lit 0), hi := (.lit 1) }))

private noncomputable def nativePlanData25 : FormalRV.QParamQEC.Syntax.Prog := (.seq nativePlanData24 nativePlanData23)

private noncomputable def nativePlanData26 : FormalRV.QParamQEC.Syntax.Prog := (.seq nativePlanData25 nativePlanData22)

private noncomputable def nativePlanData27 : FormalRV.QParamPPM.QParamPPMAST := (.measP [{ qubit := (.var "a"), kind := .z, reg := .anc }] { idx := (.var "r"), reg := .c })

private noncomputable def nativePlanData28 : FormalRV.QParamPPM.QParamPPMAST := (.prepMagic .yState (.var "a"))

private noncomputable def nativePlanData29 : FormalRV.QParamPPM.QParamPPMAST := (.app nativePlanData28 nativePlanData27)

private noncomputable def nativePlanData30 : Resources := { syndrome := (.lit 0), physical := (.lit 0), logical := (.lit 1), records := (.lit 0) }

private noncomputable def nativePlanData31 : State := { resources := nativePlanData30, recordSlots := [], recordExports := [], ports := [nativePlanData4], binders := [], wireOffset := (.var "rv_database"), depth := 0, blockNext := 0 }

private noncomputable def nativePlanData32 : Plan := (.node { source := nativePlanData28, target := nativePlanData25, before := nativePlanData7, after := nativePlanData31, serialBefore := 0, serialAfter := 0, losses := nativePlanData0, loopPitch := none, callee := none } [])

private noncomputable def nativePlanData33 : Plan := (.node { source := nativePlanData27, target := nativePlanData22, before := nativePlanData31, after := nativePlanData5, serialBefore := 0, serialAfter := 0, losses := nativePlanData0, loopPitch := none, callee := none } [])

private noncomputable def nativePlanData34 : Plan := (.node { source := nativePlanData29, target := nativePlanData26, before := nativePlanData7, after := nativePlanData5, serialBefore := 0, serialAfter := 0, losses := nativePlanData0, loopPitch := none, callee := none } [nativePlanData32, nativePlanData33])

private noncomputable def nativePlanData35 : State := { resources := nativePlanData1, recordSlots := [], recordExports := [nativePlanData3], ports := [nativePlanData4], binders := [], wireOffset := (.var "rv_database"), depth := 0, blockNext := 0 }

private noncomputable def nativePlanData36 : FormalRV.QParamQEC.Syntax.Prog := (.call "refresh" [(.var "a"), (.var "r"), (.var "rv_database"), (.lit 0), (.lit 0), (.lit 0), (.lit 0), (.var "LogicData"), (.var "LogicalAncilla")])

private noncomputable def nativePlanData37 : FormalRV.QParamPPM.QParamPPMAST := (.call "refresh" [(.var "a"), (.var "r")] (.gen (.var "#i")))

private noncomputable def nativePlanData38 : Callee := { name := "refresh", formals := ["a", "r", "rv_database", "rv_ancillabase", "rv_logicalancillabase", "rv_synbase", "rv_recbase", "LogicData", "LogicalAncilla"], body := nativePlanData26, losses := { mixedAxis := 0, axisErased := 0, outcomeSlot := 0, condMerged := 0, condFlattened := 0, magicSiteErased := 0, ancUnprepared := 0, yPrepUnfreed := 0, prepStateErased := 0, rotDetail := 0, frameP := 0, frameC := 0 }, widths := nativePlanData1, records := [nativePlanData3], ports := [nativePlanData4], selfRank := none, recursion := none }

private noncomputable def nativePlanData39 : Plan := (.node { source := nativePlanData37, target := nativePlanData36, before := nativePlanData7, after := nativePlanData35, serialBefore := 0, serialAfter := 1, losses := nativePlanData0, loopPitch := none, callee := (some nativePlanData38) } [])

private noncomputable def nativePlanData40 : Resources := { syndrome := (.lit 0), physical := (.add (.lit 3) (.mul (.var "n") (.lit 3))), logical := (.add (.lit 3) (.var "n")), records := (.add (.lit 2) (.mul (.var "n") (.lit 2))) }

private noncomputable def nativePlanData41 : (String × FormalRV.QParamQEC.Syntax.CSel) := ("c[0]", (.bits .cRec { lo := (.lit 0), hi := (.lit 2) } 0))

private noncomputable def nativePlanData42 : RecordExport := { source := (.lit 1), register := .c, maybeWritten := false, isOpaque := false, unsupportedEscape := (some "constant or non-affine source slot"), binder := (some ("j", (.lit 0), (.var "n"))), band := { lo := (.add (.lit 2) (.mul (.var "j") (.lit 2))), hi := (.add (.add (.lit 2) (.mul (.var "j") (.lit 2))) (.lit 2)) }, depth := 0 }

private noncomputable def nativePlanData43 : RecordExport := { source := (.lit 0), register := .c, maybeWritten := false, isOpaque := false, unsupportedEscape := none, binder := none, band := { lo := (.lit 0), hi := (.lit 2) }, depth := 0 }

private noncomputable def nativePlanData44 : PortExport := (.uncertain none "escaping loop/branch preparation requires last-iteration or guarded state selection")

private noncomputable def nativePlanData45 : PortExport := (.prepared (.add (.var "i") (.lit 2)) (.lit 2) 0)

private noncomputable def nativePlanData46 : PortExport := (.prepared (.add (.var "i") (.lit 1)) (.lit 1) 0)

private noncomputable def nativePlanData47 : PortExport := (.prepared (.var "i") (.lit 0) 0)

private noncomputable def nativePlanData48 : State := { resources := nativePlanData40, recordSlots := [nativePlanData41], recordExports := [nativePlanData42, nativePlanData43], ports := [nativePlanData44, nativePlanData45, nativePlanData46, nativePlanData47], binders := [], wireOffset := (.lit 0), depth := 0, blockNext := 1 }

private noncomputable def nativePlanData49 : State := { resources := nativePlanData6, recordSlots := [], recordExports := [], ports := [], binders := [], wireOffset := (.lit 0), depth := 0, blockNext := 0 }

private noncomputable def nativePlanData50 : FormalRV.QParamQEC.Syntax.Prog := (.call "wrapper" [(.add (.var "i") (.lit 1)), (.lit 1), (.lit 0), (.add (.add (.lit 3) (.mul (.var "j") (.lit 3))) (.lit 0)), (.add (.add (.lit 3) (.var "j")) (.lit 0)), (.add (.lit 0) (.lit 0)), (.add (.add (.lit 2) (.mul (.var "j") (.lit 2))) (.lit 0)), (.var "LogicData"), (.var "LogicalAncilla")])

private noncomputable def nativePlanData51 : FormalRV.QParamQEC.Syntax.Prog := (.forRange "j" (.lit 0) (.var "n") nativePlanData50)

private noncomputable def nativePlanData52 : FormalRV.QParamQEC.Syntax.Prog := (.stmt (.split (some { sblk := "LogicDataMerged0", yields := [{ lfam := "LogicData", patch := (.lit 0), logical := (.lit 0), lkind := .z, boundDepth := 0 }] })))

private noncomputable def nativePlanData53 : FormalRV.QParamQEC.Syntax.Prog := (.stmt (.extract (.lit 1) (some { eblk := { fam := "LogicDataMerged0", blk := (.lit 0), log := (.lit 0) }, edst := { lo := (.lit 0), hi := (.lit 0) }, eblocks := 1, eanc := (some { lo := (.lit 3), hi := (.lit 3) }), eparents := (some [{ lfam := "LogicData", patch := (.lit 0), logical := (.lit 0), lkind := .z, boundDepth := 0 }]) })))

private noncomputable def nativePlanData54 : FormalRV.QParamQEC.Syntax.Prog := (.stmt (.mergeOp [{ lfam := "LogicData", patch := (.lit 0), logical := (.lit 0), lkind := .z, boundDepth := 0 }] (some { mty := "merged1", mname := "LogicDataMerged0", manc := { lo := (.lit 0), hi := (.lit 1) }, mcheckAnc := { lo := (.lit 1), hi := (.lit 3) }, mout := { lo := (.lit 0), hi := (.lit 2) }, mcommuting := true })))

private noncomputable def nativePlanData55 : FormalRV.QParamQEC.Syntax.Prog := (.seq nativePlanData54 nativePlanData53)

private noncomputable def nativePlanData56 : FormalRV.QParamQEC.Syntax.Prog := (.seq nativePlanData55 nativePlanData10)

private noncomputable def nativePlanData57 : FormalRV.QParamQEC.Syntax.Prog := (.seq nativePlanData56 nativePlanData9)

private noncomputable def nativePlanData58 : FormalRV.QParamQEC.Syntax.Prog := (.seq nativePlanData57 nativePlanData52)

private noncomputable def nativePlanData59 : FormalRV.QParamQEC.Syntax.Prog := (.seq nativePlanData21 nativePlanData58)

private noncomputable def nativePlanData60 : FormalRV.QParamQEC.Syntax.Prog := (.seq nativePlanData59 nativePlanData51)

private noncomputable def nativePlanData61 : FormalRV.QParamQEC.Syntax.Prog := (.stmt (.magic .cczState (.lit 1) (some { lo := (.lit 0), hi := (.lit 3) })))

private noncomputable def nativePlanData62 : FormalRV.QParamQEC.Syntax.Prog := (.stmt (.alloc .logical { lo := (.lit 0), hi := (.lit 3) }))

private noncomputable def nativePlanData63 : FormalRV.QParamQEC.Syntax.Prog := (.seq nativePlanData62 nativePlanData61)

private noncomputable def nativePlanData64 : FormalRV.QParamQEC.Syntax.Prog := (.seq nativePlanData63 nativePlanData60)

private noncomputable def nativePlanData65 : FormalRV.QParamPPM.QParamPPMAST := (.call "wrapper" [(.add (.var "i") (.lit 1)), (.lit 1)] (.gen (.var "#i")))

private noncomputable def nativePlanData66 : FormalRV.QParamPPM.QParamPPMAST := (.forRange "j" (.lit 0) (.var "n") nativePlanData65)

private noncomputable def nativePlanData67 : FormalRV.QParamPPM.QParamPPMAST := (.measP [{ qubit := (.lit 0), kind := .z, reg := .q }] { idx := (.lit 0), reg := .c })

private noncomputable def nativePlanData68 : FormalRV.QParamPPM.QParamPPMAST := (.app nativePlanData67 nativePlanData66)

private noncomputable def nativePlanData69 : FormalRV.QParamPPM.QParamPPMAST := (.prepMagic .cczState (.var "i"))

private noncomputable def nativePlanData70 : FormalRV.QParamPPM.QParamPPMAST := (.app nativePlanData69 nativePlanData68)

private noncomputable def nativePlanData71 : Resources := { syndrome := (.lit 0), physical := (.lit 0), logical := (.lit 3), records := (.lit 0) }

private noncomputable def nativePlanData72 : State := { resources := nativePlanData71, recordSlots := [], recordExports := [], ports := [nativePlanData45, nativePlanData46, nativePlanData47], binders := [], wireOffset := (.lit 0), depth := 0, blockNext := 0 }

private noncomputable def nativePlanData73 : Plan := (.node { source := nativePlanData69, target := nativePlanData63, before := nativePlanData49, after := nativePlanData72, serialBefore := 0, serialAfter := 0, losses := nativePlanData0, loopPitch := none, callee := none } [])

private noncomputable def nativePlanData74 : Resources := { syndrome := (.lit 0), physical := (.lit 3), logical := (.lit 3), records := (.lit 2) }

private noncomputable def nativePlanData75 : State := { resources := nativePlanData74, recordSlots := [nativePlanData41], recordExports := [nativePlanData43], ports := [nativePlanData45, nativePlanData46, nativePlanData47], binders := [], wireOffset := (.lit 0), depth := 0, blockNext := 1 }

private noncomputable def nativePlanData76 : Plan := (.node { source := nativePlanData67, target := nativePlanData59, before := nativePlanData72, after := nativePlanData75, serialBefore := 0, serialAfter := 0, losses := nativePlanData0, loopPitch := none, callee := none } [])

private noncomputable def nativePlanData77 : RecordExport := { source := (.lit 1), register := .c, maybeWritten := false, isOpaque := false, unsupportedEscape := none, binder := none, band := { lo := (.lit 0), hi := (.lit 2) }, depth := 1 }

private noncomputable def nativePlanData78 : RecordExport := { source := (.lit 0), register := .c, maybeWritten := false, isOpaque := false, unsupportedEscape := (some "loop-carried overwrite requires previous-iteration state selection"), binder := none, band := { lo := (.lit 0), hi := (.lit 2) }, depth := 0 }

private noncomputable def nativePlanData79 : PortExport := (.prepared (.add (.var "i") (.lit 1)) (.lit 0) 1)

private noncomputable def nativePlanData80 : PortExport := (.uncertain (some (.add (.var "i") (.lit 2))) "loop-carried overwrite requires previous-iteration state selection")

private noncomputable def nativePlanData81 : PortExport := (.uncertain (some (.add (.var "i") (.lit 1))) "loop-carried overwrite requires previous-iteration state selection")

private noncomputable def nativePlanData82 : PortExport := (.uncertain (some (.var "i")) "loop-carried overwrite requires previous-iteration state selection")

private noncomputable def nativePlanData83 : State := { resources := nativePlanData1, recordSlots := [nativePlanData41], recordExports := [nativePlanData77, nativePlanData78], ports := [nativePlanData79, nativePlanData80, nativePlanData81, nativePlanData82], binders := [("j", (.lit 0), (.var "n"))], wireOffset := (.lit 0), depth := 1, blockNext := 1 }

private noncomputable def nativePlanData84 : State := { resources := nativePlanData6, recordSlots := [nativePlanData41], recordExports := [nativePlanData78], ports := [nativePlanData80, nativePlanData81, nativePlanData82], binders := [("j", (.lit 0), (.var "n"))], wireOffset := (.lit 0), depth := 1, blockNext := 1 }

private noncomputable def nativePlanData85 : FormalRV.QParamQEC.Syntax.Prog := (.call "wrapper" [(.add (.var "i") (.lit 1)), (.lit 1), (.lit 0), (.lit 0), (.lit 0), (.lit 0), (.lit 0), (.var "LogicData"), (.var "LogicalAncilla")])

private noncomputable def nativePlanData86 : Callee := { name := "wrapper", formals := ["a", "r", "rv_database", "rv_ancillabase", "rv_logicalancillabase", "rv_synbase", "rv_recbase", "LogicData", "LogicalAncilla"], body := nativePlanData36, losses := { mixedAxis := 0, axisErased := 0, outcomeSlot := 0, condMerged := 0, condFlattened := 0, magicSiteErased := 0, ancUnprepared := 0, yPrepUnfreed := 0, prepStateErased := 0, rotDetail := 0, frameP := 0, frameC := 0 }, widths := nativePlanData1, records := [nativePlanData3], ports := [nativePlanData4], selfRank := none, recursion := none }

private noncomputable def nativePlanData87 : Plan := (.node { source := nativePlanData65, target := nativePlanData85, before := nativePlanData84, after := nativePlanData83, serialBefore := 0, serialAfter := 1, losses := nativePlanData0, loopPitch := none, callee := (some nativePlanData86) } [])

private noncomputable def nativePlanData88 : Plan := (.node { source := nativePlanData66, target := nativePlanData51, before := nativePlanData75, after := nativePlanData48, serialBefore := 0, serialAfter := 1, losses := nativePlanData0, loopPitch := (some { syndrome := (.lit 0), physical := (.lit 3), logical := (.lit 1), records := (.lit 2) }), callee := none } [nativePlanData87])

private noncomputable def nativePlanData89 : Plan := (.node { source := nativePlanData68, target := nativePlanData60, before := nativePlanData72, after := nativePlanData48, serialBefore := 0, serialAfter := 1, losses := nativePlanData0, loopPitch := none, callee := none } [nativePlanData76, nativePlanData88])

private noncomputable def nativePlanData90 : Plan := (.node { source := nativePlanData70, target := nativePlanData64, before := nativePlanData49, after := nativePlanData48, serialBefore := 0, serialAfter := 1, losses := nativePlanData0, loopPitch := none, callee := none } [nativePlanData73, nativePlanData89])

noncomputable def plans : List (Option String × Plan) := [((some "refresh"), nativePlanData34), ((some "wrapper"), nativePlanData39), (none, nativePlanData90)]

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

artifact_proof_text_def actualSource from "compiler/test/fixtures/translation/NestedCall.qppm"
artifact_line_text_def actualTarget from "FormalRV/Examples/ResourceComposition/NestedCalls.qec"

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

end FormalRV.Examples.ResourceComposition.NestedCalls
