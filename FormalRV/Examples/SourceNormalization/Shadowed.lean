import FormalRV.Compile.ArtifactData
import FormalRV.Compile.ArtifactRenderChunks
import FormalRV.Compile.ArtifactSourceText
import FormalRV.Compile.NativeScopedArtifact
import FormalRV.QParamQEC.Syntax

/- Generated from the actual OCaml source and target ASTs.
No compilation rule is replayed here, and loops/calls are not expanded.
The exporter, source parser, and raw-text/tree association are trusted boundaries. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

namespace FormalRV.Examples.SourceNormalization.Shadowed

artifact_data noncomputable def source : FormalRV.QParamQEC.Syntax.SourceFile :=
  { params := ["n", "qecLoop0"], gadgets := [{ name := "touch", params := ["n"], body := (.forRange "n" (.var "n") (.add (.var "n") (.lit 1)) (.measP [{ qubit := (.var "n"), kind := .z, reg := .q }] { idx := (.lit 0), reg := .c })) }], progQubits := (some (.add (.var "n") (.lit 1))), progBits := (some (.lit 1)), progBody := (some (.forRange "n" (.lit 0) (.lit 1) (.call "touch" [(.var "n")] (.gen (.var "#i"))))), codeDecl := (some ("surface", 1)), witnessDecl := none, codes := [] }

artifact_data noncomputable def target : FormalRV.QParamQEC.Syntax.File :=
  { params := ["n", "qecLoop0"], witness := [], codes := [{ name := "Surface", n := 1, k := 1, d := 1, stabs := [], logX := [(.uniform .x [0])], logZ := [(.uniform .z [0])] }], mergedDecls := [("merged1", "Surface", 1)], gadgets := [{ gname := "touch", gformals := [(.idx "qecParam2"), (.idx "rv_database"), (.idx "rv_ancillabase"), (.idx "rv_logicalancillabase"), (.idx "rv_synbase"), (.idx "rv_recbase"), (.fam "Surface" (.add (.var "n") (.lit 1)) "LogicData"), (.fam "Surface" (.lit 0) "LogicalAncilla")], gbody := (.forRange "qecLoop3" (.var "qecParam2") (.add (.var "qecParam2") (.lit 1)) (.seq (.seq (.seq (.stmt (.alloc .phys { lo := (.add (.mul (.sub (.var "qecLoop3") (.var "qecParam2")) (.lit 3)) (.lit 0)), hi := (.add (.mul (.sub (.var "qecLoop3") (.var "qecParam2")) (.lit 3)) (.lit 1)) })) (.stmt (.prepPlus { lo := (.add (.mul (.sub (.var "qecLoop3") (.var "qecParam2")) (.lit 3)) (.lit 0)), hi := (.add (.mul (.sub (.var "qecLoop3") (.var "qecParam2")) (.lit 3)) (.lit 1)) }))) (.stmt (.alloc .phys { lo := (.add (.mul (.sub (.var "qecLoop3") (.var "qecParam2")) (.lit 3)) (.lit 1)), hi := (.add (.mul (.sub (.var "qecLoop3") (.var "qecParam2")) (.lit 3)) (.lit 3)) }))) (.seq (.seq (.seq (.seq (.stmt (.mergeOp [{ lfam := "LogicData", patch := (.add (.var "rv_database") (.var "qecLoop3")), logical := (.lit 0), lkind := .z, boundDepth := 0 }] (some { mty := "merged1", mname := "LogicDataMerged0", manc := { lo := (.add (.mul (.sub (.var "qecLoop3") (.var "qecParam2")) (.lit 3)) (.lit 0)), hi := (.add (.mul (.sub (.var "qecLoop3") (.var "qecParam2")) (.lit 3)) (.lit 1)) }, mcheckAnc := { lo := (.add (.mul (.sub (.var "qecLoop3") (.var "qecParam2")) (.lit 3)) (.lit 1)), hi := (.add (.mul (.sub (.var "qecLoop3") (.var "qecParam2")) (.lit 3)) (.lit 3)) }, mout := { lo := (.add (.mul (.sub (.var "qecLoop3") (.var "qecParam2")) (.lit 2)) (.lit 0)), hi := (.add (.mul (.sub (.var "qecLoop3") (.var "qecParam2")) (.lit 2)) (.lit 2)) }, mcommuting := true }))) (.stmt (.extract (.lit 1) (some { eblk := { fam := "LogicDataMerged0", blk := (.lit 0), log := (.lit 0) }, edst := { lo := (.add (.lit 0) (.lit 0)), hi := (.add (.lit 0) (.lit 0)) }, eblocks := 1, eanc := (some { lo := (.add (.mul (.sub (.var "qecLoop3") (.var "qecParam2")) (.lit 3)) (.lit 3)), hi := (.add (.mul (.sub (.var "qecLoop3") (.var "qecParam2")) (.lit 3)) (.lit 3)) }), eparents := (some [{ lfam := "LogicData", patch := (.add (.var "rv_database") (.var "qecLoop3")), logical := (.lit 0), lkind := .z, boundDepth := 0 }]) })))) (.stmt (.decode (.lit 1) (some (.cSyn, { lo := (.add (.lit 0) (.lit 0)), hi := (.add (.lit 0) (.lit 0)) }))))) (.stmt (.decode (.lit 1) (some (.cRec, { lo := (.add (.mul (.sub (.var "qecLoop3") (.var "qecParam2")) (.lit 2)) (.lit 0)), hi := (.add (.mul (.sub (.var "qecLoop3") (.var "qecParam2")) (.lit 2)) (.lit 2)) }))))) (.stmt (.split (some { sblk := "LogicDataMerged0", yields := [{ lfam := "LogicData", patch := (.add (.var "rv_database") (.var "qecLoop3")), logical := (.lit 0), lkind := .z, boundDepth := 0 }] })))))), gtotals := { tBits := (.lit 2), tAnc := (.lit 3), tQubits := (.add (.var "n") (.lit 1)) } }], progFormals := [(.fam "Surface" (.add (.var "n") (.lit 1)) "LogicData"), (.fam "Surface" (.lit 0) "LogicalAncilla")], progQ := (some (.add (.var "n") (.lit 1))), progC := (some (.lit 2)), progAnc := (some (.lit 3)), body := (.forRange "qecLoop1" (.lit 0) (.lit 1) (.call "touch" [(.var "qecLoop1"), (.lit 0), (.add (.mul (.var "qecLoop1") (.lit 3)) (.lit 0)), (.add (.lit 0) (.lit 0)), (.add (.lit 0) (.lit 0)), (.add (.mul (.var "qecLoop1") (.lit 2)) (.lit 0)), (.var "LogicData"), (.var "LogicalAncilla")])), ftotals := { tBits := (.lit 2), tAnc := (.lit 3), tQubits := (.add (.var "n") (.lit 1)) } }

artifact_proof_literal_def sourceTextValue := "# Formal, loop and global values must remain distinct. qecLoop0 is deliberately occupied.\nparams n, qecLoop0\ncode surface d=1\ngadget touch(n):\n  for n <= n < n+1:\n    measure Z data[n] -> c[0]\nprogram[q: n+1, c: 1]:\n  for 0 <= n < 1:\n    touch(n)\n"

artifact_data noncomputable def sourceText : Option String := some sourceTextValue

artifact_checked_text qecText := "params  n, qecLoop0\n\ncodes:\n  Surface [[1,1,1]]:\n    logX[0] X[0]\n    logZ[0] Z[0]\n  merged1 = canonical_product base=Surface factors=1 requires=commuting_factors(P) blocks=distinct(family,block) n=sum(n)+1 k=sum(k)-rank(P_mod_base_checks) distance=unclaimed ancillas=1 checks=(base_checks,P*X[a],X[a]) check_signs=decoded_outcomes check_scope=(P*X[a],X[a]) check_prepare=|+> check_read=X split=Z\n\ngadget touch[LogicData: n + 1, c: 2, ancilla: 3](qecParam2, rv_database, rv_ancillabase, rv_logicalancillabase, rv_synbase, rv_recbase, Surface[n + 1] LogicData, Surface[0] LogicalAncilla):\n  for qecParam2 <= qecLoop3 < qecParam2 + 1:\n    alloc ancilla[(qecLoop3 - qecParam2)*3,(qecLoop3 - qecParam2)*3 + 1)\n    prepare |+> -> ancilla[(qecLoop3 - qecParam2)*3,(qecLoop3 - qecParam2)*3 + 1)\n    alloc ancilla[(qecLoop3 - qecParam2)*3 + 1,(qecLoop3 - qecParam2)*3 + 3)\n    merged1 LogicDataMerged0 = merge Z[LogicData[rv_database + qecLoop3][0]] with ancilla[(qecLoop3 - qecParam2)*3,(qecLoop3 - qecParam2)*3 + 1) checks ancilla[(qecLoop3 - qecParam2)*3 + 1,(qecLoop3 - qecParam2)*3 + 3) -> c[(qecLoop3 - qecParam2)*2,(qecLoop3 - qecParam2)*2 + 2) commuting=proved\n    extract LogicDataMerged0[0][0] rounds=1 using ancilla[(qecLoop3 - qecParam2)*3 + 3,(qecLoop3 - qecParam2)*3 + 3) -> syndrome[0,0)\n    decode rounds=1 syndrome[0,0)\n    decode rounds=1 c[(qecLoop3 - qecParam2)*2,(qecLoop3 - qecParam2)*2 + 2)\n    Z[LogicData[rv_database + qecLoop3][0]] = split LogicDataMerged0\n\nprogram[LogicData: n + 1, c: 2, ancilla: 3] (Surface[n + 1] LogicData, Surface[0] LogicalAncilla):\n  for 0 <= qecLoop1 < 1:\n    touch(qecLoop1, 0, qecLoop1*3, 0, 0, qecLoop1*2, LogicData, LogicalAncilla)\n\nresource { merges: 1, extracts: 1, decodes: 2, allocs: 2, magic: 0, frames: 0, ppmrots: 0, log_meas: 0, calls: 1, loops: 2, guards: 0, preps: 0 }\n"

end FormalRV.Examples.SourceNormalization.Shadowed

namespace FormalRV.Examples.SourceNormalization.Shadowed

set_option maxRecDepth 100000
set_option maxHeartbeats 8000000
set_option linter.unusedSimpArgs false

open FormalRV.Compile.NativeLoweringPlan

artifact_source_lines_def sourceLines := "# Formal, loop and global values must remain distinct. qecLoop0 is deliberately occupied.\nparams n, qecLoop0\ncode surface d=1\ngadget touch(n):\n  for n <= n < n+1:\n    measure Z data[n] -> c[0]\nprogram[q: n+1, c: 1]:\n  for 0 <= n < 1:\n    touch(n)\n"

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

artifact_data noncomputable def normalizedSource : FormalRV.QParamQEC.Syntax.SourceFile := { params := ["n", "qecLoop0"], gadgets := [{ name := "touch", params := ["qecParam2"], body := (.forRange "qecLoop3" (.var "qecParam2") (.add (.var "qecParam2") (.lit 1)) (.measP [{ qubit := (.var "qecLoop3"), kind := .z, reg := .q }] { idx := (.lit 0), reg := .c })) }], progQubits := (some (.add (.var "n") (.lit 1))), progBits := (some (.lit 1)), progBody := (some (.forRange "qecLoop1" (.lit 0) (.lit 1) (.call "touch" [(.var "qecLoop1")] (.gen (.var "#i"))))), codeDecl := (some ("surface", 1)), witnessDecl := none, codes := [] }

theorem normalized_source_checked : FormalRV.Compile.SourceNormalization.checkFile source normalizedSource = true := by
  decide +kernel

#verify_clean normalized_source_checked

artifact_data private noncomputable def nativePlanData0 : Losses := { mixedAxis := 0, axisErased := 0, outcomeSlot := 0, condMerged := 0, condFlattened := 0, magicSiteErased := 0, ancUnprepared := 0, yPrepUnfreed := 0, prepStateErased := 0, rotDetail := 0, frameP := 0, frameC := 0 }

artifact_data private noncomputable def nativePlanData1 : State := { resources := { syndrome := (.lit 0), physical := (.lit 3), logical := (.lit 0), records := (.lit 2) }, recordSlots := [], recordExports := [{ source := (.lit 0), register := .c, maybeWritten := false, isOpaque := false, unsupportedEscape := none, binder := none, band := { lo := (.lit 0), hi := (.lit 2) }, depth := 0 }], ports := [], binders := [], wireOffset := (.var "rv_database"), depth := 0, blockNext := 1 }

artifact_data private noncomputable def nativePlanData2 : State := { resources := { syndrome := (.lit 0), physical := (.lit 0), logical := (.lit 0), records := (.lit 0) }, recordSlots := [], recordExports := [], ports := [], binders := [], wireOffset := (.var "rv_database"), depth := 0, blockNext := 0 }

artifact_data private noncomputable def nativePlanData3 : FormalRV.QParamQEC.Syntax.Prog := (.stmt (.split (some { sblk := "LogicDataMerged0", yields := [{ lfam := "LogicData", patch := (.add (.var "rv_database") (.var "qecLoop3")), logical := (.lit 0), lkind := .z, boundDepth := 0 }] })))

artifact_data private noncomputable def nativePlanData4 : FormalRV.QParamQEC.Syntax.Prog := (.stmt (.decode (.lit 1) (some (.cRec, { lo := (.add (.mul (.sub (.var "qecLoop3") (.var "qecParam2")) (.lit 2)) (.lit 0)), hi := (.add (.mul (.sub (.var "qecLoop3") (.var "qecParam2")) (.lit 2)) (.lit 2)) }))))

artifact_data private noncomputable def nativePlanData5 : FormalRV.QParamQEC.Syntax.Prog := (.stmt (.decode (.lit 1) (some (.cSyn, { lo := (.add (.lit 0) (.lit 0)), hi := (.add (.lit 0) (.lit 0)) }))))

artifact_data private noncomputable def nativePlanData6 : FormalRV.QParamQEC.Syntax.Prog := (.stmt (.extract (.lit 1) (some { eblk := { fam := "LogicDataMerged0", blk := (.lit 0), log := (.lit 0) }, edst := { lo := (.add (.lit 0) (.lit 0)), hi := (.add (.lit 0) (.lit 0)) }, eblocks := 1, eanc := (some { lo := (.add (.mul (.sub (.var "qecLoop3") (.var "qecParam2")) (.lit 3)) (.lit 3)), hi := (.add (.mul (.sub (.var "qecLoop3") (.var "qecParam2")) (.lit 3)) (.lit 3)) }), eparents := (some [{ lfam := "LogicData", patch := (.add (.var "rv_database") (.var "qecLoop3")), logical := (.lit 0), lkind := .z, boundDepth := 0 }]) })))

artifact_data private noncomputable def nativePlanData7 : FormalRV.QParamQEC.Syntax.Prog := (.stmt (.mergeOp [{ lfam := "LogicData", patch := (.add (.var "rv_database") (.var "qecLoop3")), logical := (.lit 0), lkind := .z, boundDepth := 0 }] (some { mty := "merged1", mname := "LogicDataMerged0", manc := { lo := (.add (.mul (.sub (.var "qecLoop3") (.var "qecParam2")) (.lit 3)) (.lit 0)), hi := (.add (.mul (.sub (.var "qecLoop3") (.var "qecParam2")) (.lit 3)) (.lit 1)) }, mcheckAnc := { lo := (.add (.mul (.sub (.var "qecLoop3") (.var "qecParam2")) (.lit 3)) (.lit 1)), hi := (.add (.mul (.sub (.var "qecLoop3") (.var "qecParam2")) (.lit 3)) (.lit 3)) }, mout := { lo := (.add (.mul (.sub (.var "qecLoop3") (.var "qecParam2")) (.lit 2)) (.lit 0)), hi := (.add (.mul (.sub (.var "qecLoop3") (.var "qecParam2")) (.lit 2)) (.lit 2)) }, mcommuting := true })))

artifact_data private noncomputable def nativePlanData8 : FormalRV.QParamQEC.Syntax.Prog := (.seq nativePlanData7 nativePlanData6)

artifact_data private noncomputable def nativePlanData9 : FormalRV.QParamQEC.Syntax.Prog := (.seq nativePlanData8 nativePlanData5)

artifact_data private noncomputable def nativePlanData10 : FormalRV.QParamQEC.Syntax.Prog := (.seq nativePlanData9 nativePlanData4)

artifact_data private noncomputable def nativePlanData11 : FormalRV.QParamQEC.Syntax.Prog := (.seq nativePlanData10 nativePlanData3)

artifact_data private noncomputable def nativePlanData12 : FormalRV.QParamQEC.Syntax.Prog := (.stmt (.alloc .phys { lo := (.add (.mul (.sub (.var "qecLoop3") (.var "qecParam2")) (.lit 3)) (.lit 1)), hi := (.add (.mul (.sub (.var "qecLoop3") (.var "qecParam2")) (.lit 3)) (.lit 3)) }))

artifact_data private noncomputable def nativePlanData13 : FormalRV.QParamQEC.Syntax.Prog := (.stmt (.prepPlus { lo := (.add (.mul (.sub (.var "qecLoop3") (.var "qecParam2")) (.lit 3)) (.lit 0)), hi := (.add (.mul (.sub (.var "qecLoop3") (.var "qecParam2")) (.lit 3)) (.lit 1)) }))

artifact_data private noncomputable def nativePlanData14 : FormalRV.QParamQEC.Syntax.Prog := (.stmt (.alloc .phys { lo := (.add (.mul (.sub (.var "qecLoop3") (.var "qecParam2")) (.lit 3)) (.lit 0)), hi := (.add (.mul (.sub (.var "qecLoop3") (.var "qecParam2")) (.lit 3)) (.lit 1)) }))

artifact_data private noncomputable def nativePlanData15 : FormalRV.QParamQEC.Syntax.Prog := (.seq nativePlanData14 nativePlanData13)

artifact_data private noncomputable def nativePlanData16 : FormalRV.QParamQEC.Syntax.Prog := (.seq nativePlanData15 nativePlanData12)

artifact_data private noncomputable def nativePlanData17 : FormalRV.QParamQEC.Syntax.Prog := (.seq nativePlanData16 nativePlanData11)

artifact_data private noncomputable def nativePlanData18 : FormalRV.QParamQEC.Syntax.Prog := (.forRange "qecLoop3" (.var "qecParam2") (.add (.var "qecParam2") (.lit 1)) nativePlanData17)

artifact_data private noncomputable def nativePlanData19 : FormalRV.QParamPPM.QParamPPMAST := (.measP [{ qubit := (.var "qecLoop3"), kind := .z, reg := .q }] { idx := (.lit 0), reg := .c })

artifact_data private noncomputable def nativePlanData20 : FormalRV.QParamPPM.QParamPPMAST := (.forRange "qecLoop3" (.var "qecParam2") (.add (.var "qecParam2") (.lit 1)) nativePlanData19)

artifact_data private noncomputable def nativePlanData21 : State := { resources := { syndrome := (.lit 0), physical := (.lit 3), logical := (.lit 0), records := (.lit 2) }, recordSlots := [("c[0]", (.bits .cRec { lo := (.lit 0), hi := (.lit 2) } 1))], recordExports := [{ source := (.lit 0), register := .c, maybeWritten := false, isOpaque := false, unsupportedEscape := none, binder := none, band := { lo := (.lit 0), hi := (.lit 2) }, depth := 1 }], ports := [], binders := [("qecLoop3", (.var "qecParam2"), (.add (.var "qecParam2") (.lit 1)))], wireOffset := (.var "rv_database"), depth := 1, blockNext := 1 }

artifact_data private noncomputable def nativePlanData22 : State := { resources := { syndrome := (.lit 0), physical := (.lit 0), logical := (.lit 0), records := (.lit 0) }, recordSlots := [], recordExports := [], ports := [], binders := [("qecLoop3", (.var "qecParam2"), (.add (.var "qecParam2") (.lit 1)))], wireOffset := (.var "rv_database"), depth := 1, blockNext := 0 }

artifact_data private noncomputable def nativePlanData23 : FormalRV.QParamQEC.Syntax.Prog := (.stmt (.decode (.lit 1) (some (.cRec, { lo := (.lit 0), hi := (.lit 2) }))))

artifact_data private noncomputable def nativePlanData24 : FormalRV.QParamQEC.Syntax.Prog := (.stmt (.decode (.lit 1) (some (.cSyn, { lo := (.lit 0), hi := (.lit 0) }))))

artifact_data private noncomputable def nativePlanData25 : FormalRV.QParamQEC.Syntax.Prog := (.stmt (.extract (.lit 1) (some { eblk := { fam := "LogicDataMerged0", blk := (.lit 0), log := (.lit 0) }, edst := { lo := (.lit 0), hi := (.lit 0) }, eblocks := 1, eanc := (some { lo := (.lit 3), hi := (.lit 3) }), eparents := (some [{ lfam := "LogicData", patch := (.add (.var "rv_database") (.var "qecLoop3")), logical := (.lit 0), lkind := .z, boundDepth := 0 }]) })))

artifact_data private noncomputable def nativePlanData26 : FormalRV.QParamQEC.Syntax.Prog := (.stmt (.mergeOp [{ lfam := "LogicData", patch := (.add (.var "rv_database") (.var "qecLoop3")), logical := (.lit 0), lkind := .z, boundDepth := 0 }] (some { mty := "merged1", mname := "LogicDataMerged0", manc := { lo := (.lit 0), hi := (.lit 1) }, mcheckAnc := { lo := (.lit 1), hi := (.lit 3) }, mout := { lo := (.lit 0), hi := (.lit 2) }, mcommuting := true })))

artifact_data private noncomputable def nativePlanData27 : FormalRV.QParamQEC.Syntax.Prog := (.seq nativePlanData26 nativePlanData25)

artifact_data private noncomputable def nativePlanData28 : FormalRV.QParamQEC.Syntax.Prog := (.seq nativePlanData27 nativePlanData24)

artifact_data private noncomputable def nativePlanData29 : FormalRV.QParamQEC.Syntax.Prog := (.seq nativePlanData28 nativePlanData23)

artifact_data private noncomputable def nativePlanData30 : FormalRV.QParamQEC.Syntax.Prog := (.seq nativePlanData29 nativePlanData3)

artifact_data private noncomputable def nativePlanData31 : FormalRV.QParamQEC.Syntax.Prog := (.stmt (.alloc .phys { lo := (.lit 1), hi := (.lit 3) }))

artifact_data private noncomputable def nativePlanData32 : FormalRV.QParamQEC.Syntax.Prog := (.stmt (.prepPlus { lo := (.lit 0), hi := (.lit 1) }))

artifact_data private noncomputable def nativePlanData33 : FormalRV.QParamQEC.Syntax.Prog := (.stmt (.alloc .phys { lo := (.lit 0), hi := (.lit 1) }))

artifact_data private noncomputable def nativePlanData34 : FormalRV.QParamQEC.Syntax.Prog := (.seq nativePlanData33 nativePlanData32)

artifact_data private noncomputable def nativePlanData35 : FormalRV.QParamQEC.Syntax.Prog := (.seq nativePlanData34 nativePlanData31)

artifact_data private noncomputable def nativePlanData36 : FormalRV.QParamQEC.Syntax.Prog := (.seq nativePlanData35 nativePlanData30)

artifact_data private noncomputable def nativePlanData37 : Plan := (.node { source := nativePlanData19, target := nativePlanData36, before := nativePlanData22, after := nativePlanData21, serialBefore := 0, serialAfter := 0, losses := nativePlanData0, loopPitch := none, callee := none } [])

artifact_data private noncomputable def nativePlanData38 : Plan := (.node { source := nativePlanData20, target := nativePlanData18, before := nativePlanData2, after := nativePlanData1, serialBefore := 0, serialAfter := 0, losses := nativePlanData0, loopPitch := (some { syndrome := (.lit 0), physical := (.lit 3), logical := (.lit 0), records := (.lit 2) }), callee := none } [nativePlanData37])

artifact_data private noncomputable def nativePlanData39 : State := { resources := { syndrome := (.lit 0), physical := (.lit 3), logical := (.lit 0), records := (.lit 2) }, recordSlots := [], recordExports := [{ source := (.lit 0), register := .c, maybeWritten := false, isOpaque := false, unsupportedEscape := none, binder := none, band := { lo := (.lit 0), hi := (.lit 2) }, depth := 0 }], ports := [], binders := [], wireOffset := (.lit 0), depth := 0, blockNext := 0 }

artifact_data private noncomputable def nativePlanData40 : State := { resources := { syndrome := (.lit 0), physical := (.lit 0), logical := (.lit 0), records := (.lit 0) }, recordSlots := [], recordExports := [], ports := [], binders := [], wireOffset := (.lit 0), depth := 0, blockNext := 0 }

artifact_data private noncomputable def nativePlanData41 : FormalRV.QParamQEC.Syntax.Prog := (.call "touch" [(.var "qecLoop1"), (.lit 0), (.add (.mul (.var "qecLoop1") (.lit 3)) (.lit 0)), (.add (.lit 0) (.lit 0)), (.add (.lit 0) (.lit 0)), (.add (.mul (.var "qecLoop1") (.lit 2)) (.lit 0)), (.var "LogicData"), (.var "LogicalAncilla")])

artifact_data private noncomputable def nativePlanData42 : FormalRV.QParamQEC.Syntax.Prog := (.forRange "qecLoop1" (.lit 0) (.lit 1) nativePlanData41)

artifact_data private noncomputable def nativePlanData43 : FormalRV.QParamPPM.QParamPPMAST := (.call "touch" [(.var "qecLoop1")] (.gen (.var "#i")))

artifact_data private noncomputable def nativePlanData44 : FormalRV.QParamPPM.QParamPPMAST := (.forRange "qecLoop1" (.lit 0) (.lit 1) nativePlanData43)

artifact_data private noncomputable def nativePlanData45 : State := { resources := { syndrome := (.lit 0), physical := (.lit 3), logical := (.lit 0), records := (.lit 2) }, recordSlots := [], recordExports := [{ source := (.lit 0), register := .c, maybeWritten := false, isOpaque := false, unsupportedEscape := none, binder := none, band := { lo := (.lit 0), hi := (.lit 2) }, depth := 1 }], ports := [], binders := [("qecLoop1", (.lit 0), (.lit 1))], wireOffset := (.lit 0), depth := 1, blockNext := 0 }

artifact_data private noncomputable def nativePlanData46 : State := { resources := { syndrome := (.lit 0), physical := (.lit 0), logical := (.lit 0), records := (.lit 0) }, recordSlots := [], recordExports := [], ports := [], binders := [("qecLoop1", (.lit 0), (.lit 1))], wireOffset := (.lit 0), depth := 1, blockNext := 0 }

artifact_data private noncomputable def nativePlanData47 : FormalRV.QParamQEC.Syntax.Prog := (.call "touch" [(.var "qecLoop1"), (.lit 0), (.lit 0), (.lit 0), (.lit 0), (.lit 0), (.var "LogicData"), (.var "LogicalAncilla")])

artifact_data private noncomputable def nativePlanData48 : Callee := { name := "touch", formals := ["qecParam2", "rv_database", "rv_ancillabase", "rv_logicalancillabase", "rv_synbase", "rv_recbase", "LogicData", "LogicalAncilla"], body := (.forRange "qecLoop3" (.var "qecParam2") (.add (.var "qecParam2") (.lit 1)) (.seq (.seq (.seq (.stmt (.alloc .phys { lo := (.add (.mul (.sub (.var "qecLoop3") (.var "qecParam2")) (.lit 3)) (.lit 0)), hi := (.add (.mul (.sub (.var "qecLoop3") (.var "qecParam2")) (.lit 3)) (.lit 1)) })) (.stmt (.prepPlus { lo := (.add (.mul (.sub (.var "qecLoop3") (.var "qecParam2")) (.lit 3)) (.lit 0)), hi := (.add (.mul (.sub (.var "qecLoop3") (.var "qecParam2")) (.lit 3)) (.lit 1)) }))) (.stmt (.alloc .phys { lo := (.add (.mul (.sub (.var "qecLoop3") (.var "qecParam2")) (.lit 3)) (.lit 1)), hi := (.add (.mul (.sub (.var "qecLoop3") (.var "qecParam2")) (.lit 3)) (.lit 3)) }))) (.seq (.seq (.seq (.seq (.stmt (.mergeOp [{ lfam := "LogicData", patch := (.add (.var "rv_database") (.var "qecLoop3")), logical := (.lit 0), lkind := .z, boundDepth := 0 }] (some { mty := "merged1", mname := "LogicDataMerged0", manc := { lo := (.add (.mul (.sub (.var "qecLoop3") (.var "qecParam2")) (.lit 3)) (.lit 0)), hi := (.add (.mul (.sub (.var "qecLoop3") (.var "qecParam2")) (.lit 3)) (.lit 1)) }, mcheckAnc := { lo := (.add (.mul (.sub (.var "qecLoop3") (.var "qecParam2")) (.lit 3)) (.lit 1)), hi := (.add (.mul (.sub (.var "qecLoop3") (.var "qecParam2")) (.lit 3)) (.lit 3)) }, mout := { lo := (.add (.mul (.sub (.var "qecLoop3") (.var "qecParam2")) (.lit 2)) (.lit 0)), hi := (.add (.mul (.sub (.var "qecLoop3") (.var "qecParam2")) (.lit 2)) (.lit 2)) }, mcommuting := true }))) (.stmt (.extract (.lit 1) (some { eblk := { fam := "LogicDataMerged0", blk := (.lit 0), log := (.lit 0) }, edst := { lo := (.add (.lit 0) (.lit 0)), hi := (.add (.lit 0) (.lit 0)) }, eblocks := 1, eanc := (some { lo := (.add (.mul (.sub (.var "qecLoop3") (.var "qecParam2")) (.lit 3)) (.lit 3)), hi := (.add (.mul (.sub (.var "qecLoop3") (.var "qecParam2")) (.lit 3)) (.lit 3)) }), eparents := (some [{ lfam := "LogicData", patch := (.add (.var "rv_database") (.var "qecLoop3")), logical := (.lit 0), lkind := .z, boundDepth := 0 }]) })))) (.stmt (.decode (.lit 1) (some (.cSyn, { lo := (.add (.lit 0) (.lit 0)), hi := (.add (.lit 0) (.lit 0)) }))))) (.stmt (.decode (.lit 1) (some (.cRec, { lo := (.add (.mul (.sub (.var "qecLoop3") (.var "qecParam2")) (.lit 2)) (.lit 0)), hi := (.add (.mul (.sub (.var "qecLoop3") (.var "qecParam2")) (.lit 2)) (.lit 2)) }))))) (.stmt (.split (some { sblk := "LogicDataMerged0", yields := [{ lfam := "LogicData", patch := (.add (.var "rv_database") (.var "qecLoop3")), logical := (.lit 0), lkind := .z, boundDepth := 0 }] })))))), losses := { mixedAxis := 0, axisErased := 0, outcomeSlot := 0, condMerged := 0, condFlattened := 0, magicSiteErased := 0, ancUnprepared := 0, yPrepUnfreed := 0, prepStateErased := 0, rotDetail := 0, frameP := 0, frameC := 0 }, widths := { syndrome := (.lit 0), physical := (.lit 3), logical := (.lit 0), records := (.lit 2) }, records := [{ source := (.lit 0), register := .c, maybeWritten := false, isOpaque := false, unsupportedEscape := none, binder := none, band := { lo := (.lit 0), hi := (.lit 2) }, depth := 0 }], ports := [], selfRank := none, recursion := none }

artifact_data private noncomputable def nativePlanData49 : Plan := (.node { source := nativePlanData43, target := nativePlanData47, before := nativePlanData46, after := nativePlanData45, serialBefore := 0, serialAfter := 1, losses := nativePlanData0, loopPitch := none, callee := (some nativePlanData48) } [])

artifact_data private noncomputable def nativePlanData50 : Plan := (.node { source := nativePlanData44, target := nativePlanData42, before := nativePlanData40, after := nativePlanData39, serialBefore := 0, serialAfter := 1, losses := nativePlanData0, loopPitch := (some { syndrome := (.lit 0), physical := (.lit 3), logical := (.lit 0), records := (.lit 2) }), callee := none } [nativePlanData49])

artifact_data noncomputable def plans : List (Option String × Plan) := [((some "touch"), nativePlanData38), (none, nativePlanData50)]

theorem port_bounds_checked : FormalRV.Compile.NativePlanPortBounds.checkFile normalizedSource target plans = true := by
  decide +kernel

#verify_clean port_bounds_checked

theorem code_selection_checked : FormalRV.Compile.CodeSelection.check source target = true := by
  decide +kernel

#verify_clean code_selection_checked

theorem emitted_extraction_checked : FormalRV.Compile.EmittedExtraction.checkFile target = true := by
  decide +kernel

#verify_clean emitted_extraction_checked

theorem recursion_checked : FormalRV.Compile.NativePlanRecursion.checkFile normalizedSource plans = true := by
  decide +kernel

#verify_clean recursion_checked

theorem capacity_checked : FormalRV.Compile.QecGlobalCapacity.checkFile target = true := by
  decide +kernel

#verify_clean capacity_checked

theorem data_capacity_checked : FormalRV.Compile.QecDataCapacity.checkFile target = true := by
  decide +kernel

#verify_clean data_capacity_checked

theorem scoped_artifact_checked : FormalRV.Compile.NativeScopedArtifact.NormalizedDataCertificate
    (sourceText.getD "") qecText source normalizedSource target plans :=
  ⟨source_text_checked, normalized_source_checked, target_text_checked, port_bounds_checked,
    code_selection_checked, emitted_extraction_checked, recursion_checked, capacity_checked,
    data_capacity_checked⟩

#verify_clean scoped_artifact_checked

artifact_proof_text_def actualSource from "compiler/test/fixtures/translation/NormalizationShadowed.qppm"
artifact_checked_text actualTarget from "FormalRV/Examples/SourceNormalization/Shadowed.qec"

theorem source_file_fresh : actualSource = sourceText.getD "" := by rfl

theorem target_file_fresh : actualTarget = qecText := by rfl

theorem data_files_checked : FormalRV.Compile.NativeScopedArtifact.NormalizedDataCertificate
    actualSource actualTarget source normalizedSource target plans := by
  rw [source_file_fresh, target_file_fresh]
  exact scoped_artifact_checked

#verify_clean source_file_fresh
#verify_clean target_file_fresh
#verify_clean data_files_checked

end FormalRV.Examples.SourceNormalization.Shadowed
