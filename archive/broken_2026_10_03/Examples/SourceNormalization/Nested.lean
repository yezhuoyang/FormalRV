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

namespace FormalRV.Examples.SourceNormalization.Nested

artifact_data noncomputable def source : FormalRV.QParamQEC.Syntax.SourceFile :=
  { params := ["n"], gadgets := [], progQubits := (some (.add (.var "n") (.lit 2))), progBits := (some (.lit 1)), progBody := (some (.forRange "n" (.lit 0) (.lit 2) (.forRangeH "n" (.lit 0) (.add (.var "n") (.lit 1)) (.forRangeDown "n" (.var "n") (.measP [{ qubit := (.var "n"), kind := .z, reg := .q }] { idx := (.lit 0), reg := .c }))))), codeDecl := (some ("surface", 1)), witnessDecl := none, codes := [] }

artifact_data noncomputable def target : FormalRV.QParamQEC.Syntax.File :=
  { params := ["n"], witness := [], codes := [{ name := "Surface", n := 1, k := 1, d := 1, stabs := [], logX := [(.uniform .x [0])], logZ := [(.uniform .z [0])] }], mergedDecls := [("merged1", "Surface", 1)], gadgets := [], progFormals := [(.fam "Surface" (.add (.var "n") (.lit 2)) "LogicData"), (.fam "Surface" (.lit 0) "LogicalAncilla")], progQ := (some (.add (.var "n") (.lit 2))), progC := (some (.lit 8)), progAnc := (some (.lit 12)), body := (.forRange "qecLoop0" (.lit 0) (.lit 2) (.forRange "qecLoop1" (.lit 0) (.add (.var "qecLoop0") (.lit 1)) (.forRange "rv_d0" (.lit 0) (.var "qecLoop1") (.forRange "qecLoop2" (.sub (.sub (.var "qecLoop1") (.lit 1)) (.var "rv_d0")) (.add (.sub (.sub (.var "qecLoop1") (.lit 1)) (.var "rv_d0")) (.lit 1)) (.seq (.seq (.seq (.stmt (.alloc .phys { lo := (.add (.mul (.var "qecLoop0") (.lit 6)) (.add (.mul (.var "qecLoop1") (.mul (.var "qecLoop0") (.lit 3))) (.add (.mul (.var "rv_d0") (.lit 3)) (.lit 0)))), hi := (.add (.mul (.var "qecLoop0") (.lit 6)) (.add (.mul (.var "qecLoop1") (.mul (.var "qecLoop0") (.lit 3))) (.add (.mul (.var "rv_d0") (.lit 3)) (.lit 1)))) })) (.stmt (.prepPlus { lo := (.add (.mul (.var "qecLoop0") (.lit 6)) (.add (.mul (.var "qecLoop1") (.mul (.var "qecLoop0") (.lit 3))) (.add (.mul (.var "rv_d0") (.lit 3)) (.lit 0)))), hi := (.add (.mul (.var "qecLoop0") (.lit 6)) (.add (.mul (.var "qecLoop1") (.mul (.var "qecLoop0") (.lit 3))) (.add (.mul (.var "rv_d0") (.lit 3)) (.lit 1)))) }))) (.stmt (.alloc .phys { lo := (.add (.mul (.var "qecLoop0") (.lit 6)) (.add (.mul (.var "qecLoop1") (.mul (.var "qecLoop0") (.lit 3))) (.add (.mul (.var "rv_d0") (.lit 3)) (.lit 1)))), hi := (.add (.mul (.var "qecLoop0") (.lit 6)) (.add (.mul (.var "qecLoop1") (.mul (.var "qecLoop0") (.lit 3))) (.add (.mul (.var "rv_d0") (.lit 3)) (.lit 3)))) }))) (.seq (.seq (.seq (.seq (.stmt (.mergeOp [{ lfam := "LogicData", patch := (.var "qecLoop2"), logical := (.lit 0), lkind := .z, boundDepth := 0 }] (some { mty := "merged1", mname := "LogicDataMerged0", manc := { lo := (.add (.mul (.var "qecLoop0") (.lit 6)) (.add (.mul (.var "qecLoop1") (.mul (.var "qecLoop0") (.lit 3))) (.add (.mul (.var "rv_d0") (.lit 3)) (.lit 0)))), hi := (.add (.mul (.var "qecLoop0") (.lit 6)) (.add (.mul (.var "qecLoop1") (.mul (.var "qecLoop0") (.lit 3))) (.add (.mul (.var "rv_d0") (.lit 3)) (.lit 1)))) }, mcheckAnc := { lo := (.add (.mul (.var "qecLoop0") (.lit 6)) (.add (.mul (.var "qecLoop1") (.mul (.var "qecLoop0") (.lit 3))) (.add (.mul (.var "rv_d0") (.lit 3)) (.lit 1)))), hi := (.add (.mul (.var "qecLoop0") (.lit 6)) (.add (.mul (.var "qecLoop1") (.mul (.var "qecLoop0") (.lit 3))) (.add (.mul (.var "rv_d0") (.lit 3)) (.lit 3)))) }, mout := { lo := (.add (.mul (.var "qecLoop0") (.lit 4)) (.add (.mul (.var "qecLoop1") (.mul (.var "qecLoop0") (.lit 2))) (.add (.mul (.var "rv_d0") (.lit 2)) (.lit 0)))), hi := (.add (.mul (.var "qecLoop0") (.lit 4)) (.add (.mul (.var "qecLoop1") (.mul (.var "qecLoop0") (.lit 2))) (.add (.mul (.var "rv_d0") (.lit 2)) (.lit 2)))) }, mcommuting := true }))) (.stmt (.extract (.lit 1) (some { eblk := { fam := "LogicDataMerged0", blk := (.lit 0), log := (.lit 0) }, edst := { lo := (.add (.lit 0) (.add (.lit 0) (.add (.lit 0) (.lit 0)))), hi := (.add (.lit 0) (.add (.lit 0) (.add (.lit 0) (.lit 0)))) }, eblocks := 1, eanc := (some { lo := (.add (.mul (.var "qecLoop0") (.lit 6)) (.add (.mul (.var "qecLoop1") (.mul (.var "qecLoop0") (.lit 3))) (.add (.mul (.var "rv_d0") (.lit 3)) (.lit 3)))), hi := (.add (.mul (.var "qecLoop0") (.lit 6)) (.add (.mul (.var "qecLoop1") (.mul (.var "qecLoop0") (.lit 3))) (.add (.mul (.var "rv_d0") (.lit 3)) (.lit 3)))) }), eparents := (some [{ lfam := "LogicData", patch := (.var "qecLoop2"), logical := (.lit 0), lkind := .z, boundDepth := 0 }]) })))) (.stmt (.decode (.lit 1) (some (.cSyn, { lo := (.add (.lit 0) (.add (.lit 0) (.add (.lit 0) (.lit 0)))), hi := (.add (.lit 0) (.add (.lit 0) (.add (.lit 0) (.lit 0)))) }))))) (.stmt (.decode (.lit 1) (some (.cRec, { lo := (.add (.mul (.var "qecLoop0") (.lit 4)) (.add (.mul (.var "qecLoop1") (.mul (.var "qecLoop0") (.lit 2))) (.add (.mul (.var "rv_d0") (.lit 2)) (.lit 0)))), hi := (.add (.mul (.var "qecLoop0") (.lit 4)) (.add (.mul (.var "qecLoop1") (.mul (.var "qecLoop0") (.lit 2))) (.add (.mul (.var "rv_d0") (.lit 2)) (.lit 2)))) }))))) (.stmt (.split (some { sblk := "LogicDataMerged0", yields := [{ lfam := "LogicData", patch := (.var "qecLoop2"), logical := (.lit 0), lkind := .z, boundDepth := 0 }] }))))))))), ftotals := { tBits := (.lit 8), tAnc := (.lit 12), tQubits := (.add (.var "n") (.lit 2)) } }

artifact_proof_literal_def sourceTextValue := "# Bounds use the enclosing binder; bodies use the innermost binder in all loop directions.\nparams n\ncode surface d=1\nprogram[q: n+2, c: 1]:\n  for 0 <= n < 2:\n    for 0 <= n < n+1 headfirst:\n      for n > n >= 0:\n        measure Z data[n] -> c[0]\n"

artifact_data noncomputable def sourceText : Option String := some sourceTextValue

artifact_checked_text qecText := "params  n\n\ncodes:\n  Surface [[1,1,1]]:\n    logX[0] X[0]\n    logZ[0] Z[0]\n  merged1 = canonical_product base=Surface factors=1 requires=commuting_factors(P) blocks=distinct(family,block) n=sum(n)+1 k=sum(k)-rank(P_mod_base_checks) distance=unclaimed ancillas=1 checks=(base_checks,P*X[a],X[a]) check_signs=decoded_outcomes check_scope=(P*X[a],X[a]) check_prepare=|+> check_read=X split=Z\n\nprogram[LogicData: n + 2, c: 8, ancilla: 12] (Surface[n + 2] LogicData, Surface[0] LogicalAncilla):\n  for 0 <= qecLoop0 < 2:\n    for 0 <= qecLoop1 < qecLoop0 + 1:\n      for 0 <= rv_d0 < qecLoop1:\n        for qecLoop1 - 1 - rv_d0 <= qecLoop2 < qecLoop1 - 1 - rv_d0 + 1:\n          alloc ancilla[qecLoop0*6 + qecLoop1*(qecLoop0*3) + rv_d0*3,qecLoop0*6 + qecLoop1*(qecLoop0*3) + rv_d0*3 + 1)\n          prepare |+> -> ancilla[qecLoop0*6 + qecLoop1*(qecLoop0*3) + rv_d0*3,qecLoop0*6 + qecLoop1*(qecLoop0*3) + rv_d0*3 + 1)\n          alloc ancilla[qecLoop0*6 + qecLoop1*(qecLoop0*3) + rv_d0*3 + 1,qecLoop0*6 + qecLoop1*(qecLoop0*3) + rv_d0*3 + 3)\n          merged1 LogicDataMerged0 = merge Z[LogicData[qecLoop2][0]] with ancilla[qecLoop0*6 + qecLoop1*(qecLoop0*3) + rv_d0*3,qecLoop0*6 + qecLoop1*(qecLoop0*3) + rv_d0*3 + 1) checks ancilla[qecLoop0*6 + qecLoop1*(qecLoop0*3) + rv_d0*3 + 1,qecLoop0*6 + qecLoop1*(qecLoop0*3) + rv_d0*3 + 3) -> c[qecLoop0*4 + qecLoop1*(qecLoop0*2) + rv_d0*2,qecLoop0*4 + qecLoop1*(qecLoop0*2) + rv_d0*2 + 2) commuting=proved\n          extract LogicDataMerged0[0][0] rounds=1 using ancilla[qecLoop0*6 + qecLoop1*(qecLoop0*3) + rv_d0*3 + 3,qecLoop0*6 + qecLoop1*(qecLoop0*3) + rv_d0*3 + 3) -> syndrome[0,0)\n          decode rounds=1 syndrome[0,0)\n          decode rounds=1 c[qecLoop0*4 + qecLoop1*(qecLoop0*2) + rv_d0*2,qecLoop0*4 + qecLoop1*(qecLoop0*2) + rv_d0*2 + 2)\n          Z[LogicData[qecLoop2][0]] = split LogicDataMerged0\n\nresource { merges: 1, extracts: 1, decodes: 2, allocs: 2, magic: 0, frames: 0, ppmrots: 0, log_meas: 0, calls: 0, loops: 4, guards: 0, preps: 0 }\n"

end FormalRV.Examples.SourceNormalization.Nested

namespace FormalRV.Examples.SourceNormalization.Nested

set_option maxRecDepth 100000
set_option maxHeartbeats 8000000
set_option linter.unusedSimpArgs false

open FormalRV.Compile.NativeLoweringPlan

artifact_source_lines_def sourceLines := "# Bounds use the enclosing binder; bodies use the innermost binder in all loop directions.\nparams n\ncode surface d=1\nprogram[q: n+2, c: 1]:\n  for 0 <= n < 2:\n    for 0 <= n < n+1 headfirst:\n      for n > n >= 0:\n        measure Z data[n] -> c[0]\n"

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

artifact_data noncomputable def normalizedSource : FormalRV.QParamQEC.Syntax.SourceFile := { params := ["n"], gadgets := [], progQubits := (some (.add (.var "n") (.lit 2))), progBits := (some (.lit 1)), progBody := (some (.forRange "qecLoop0" (.lit 0) (.lit 2) (.forRangeH "qecLoop1" (.lit 0) (.add (.var "qecLoop0") (.lit 1)) (.forRangeDown "qecLoop2" (.var "qecLoop1") (.measP [{ qubit := (.var "qecLoop2"), kind := .z, reg := .q }] { idx := (.lit 0), reg := .c }))))), codeDecl := (some ("surface", 1)), witnessDecl := none, codes := [] }

theorem normalized_source_checked : FormalRV.Compile.SourceNormalization.checkFile source normalizedSource = true := by
  decide +kernel

#verify_clean normalized_source_checked

artifact_data private noncomputable def nativePlanData0 : Losses := { mixedAxis := 0, axisErased := 0, outcomeSlot := 0, condMerged := 0, condFlattened := 0, magicSiteErased := 0, ancUnprepared := 0, yPrepUnfreed := 0, prepStateErased := 0, rotDetail := 0, frameP := 0, frameC := 0 }

artifact_data private noncomputable def nativePlanData1 : State := { resources := { syndrome := (.lit 0), physical := (.lit 12), logical := (.lit 0), records := (.lit 8) }, recordSlots := [], recordExports := [{ source := (.lit 0), register := .c, maybeWritten := false, isOpaque := false, unsupportedEscape := (some "descending-loop last-writer mapping"), binder := (some ("qecLoop2", (.lit 0), (.var "qecLoop1"))), band := { lo := (.add (.mul (.var "qecLoop0") (.lit 4)) (.add (.mul (.var "qecLoop1") (.mul (.var "qecLoop0") (.lit 2))) (.mul (.sub (.sub (.var "qecLoop1") (.lit 1)) (.var "qecLoop2")) (.lit 2)))), hi := (.add (.mul (.var "qecLoop0") (.lit 4)) (.add (.mul (.var "qecLoop1") (.mul (.var "qecLoop0") (.lit 2))) (.add (.mul (.sub (.sub (.var "qecLoop1") (.lit 1)) (.var "qecLoop2")) (.lit 2)) (.lit 2)))) }, depth := 0 }], ports := [], binders := [], wireOffset := (.lit 0), depth := 0, blockNext := 1 }

artifact_data private noncomputable def nativePlanData2 : State := { resources := { syndrome := (.lit 0), physical := (.lit 0), logical := (.lit 0), records := (.lit 0) }, recordSlots := [], recordExports := [], ports := [], binders := [], wireOffset := (.lit 0), depth := 0, blockNext := 0 }

artifact_data private noncomputable def nativePlanData3 : FormalRV.QParamQEC.Syntax.Prog := (.stmt (.split (some { sblk := "LogicDataMerged0", yields := [{ lfam := "LogicData", patch := (.var "qecLoop2"), logical := (.lit 0), lkind := .z, boundDepth := 0 }] })))

artifact_data private noncomputable def nativePlanData4 : FormalRV.QParamQEC.Syntax.Prog := (.stmt (.decode (.lit 1) (some (.cRec, { lo := (.add (.mul (.var "qecLoop0") (.lit 4)) (.add (.mul (.var "qecLoop1") (.mul (.var "qecLoop0") (.lit 2))) (.add (.mul (.var "rv_d0") (.lit 2)) (.lit 0)))), hi := (.add (.mul (.var "qecLoop0") (.lit 4)) (.add (.mul (.var "qecLoop1") (.mul (.var "qecLoop0") (.lit 2))) (.add (.mul (.var "rv_d0") (.lit 2)) (.lit 2)))) }))))

artifact_data private noncomputable def nativePlanData5 : FormalRV.QParamQEC.Syntax.Prog := (.stmt (.decode (.lit 1) (some (.cSyn, { lo := (.add (.lit 0) (.add (.lit 0) (.add (.lit 0) (.lit 0)))), hi := (.add (.lit 0) (.add (.lit 0) (.add (.lit 0) (.lit 0)))) }))))

artifact_data private noncomputable def nativePlanData6 : FormalRV.QParamQEC.Syntax.Prog := (.stmt (.extract (.lit 1) (some { eblk := { fam := "LogicDataMerged0", blk := (.lit 0), log := (.lit 0) }, edst := { lo := (.add (.lit 0) (.add (.lit 0) (.add (.lit 0) (.lit 0)))), hi := (.add (.lit 0) (.add (.lit 0) (.add (.lit 0) (.lit 0)))) }, eblocks := 1, eanc := (some { lo := (.add (.mul (.var "qecLoop0") (.lit 6)) (.add (.mul (.var "qecLoop1") (.mul (.var "qecLoop0") (.lit 3))) (.add (.mul (.var "rv_d0") (.lit 3)) (.lit 3)))), hi := (.add (.mul (.var "qecLoop0") (.lit 6)) (.add (.mul (.var "qecLoop1") (.mul (.var "qecLoop0") (.lit 3))) (.add (.mul (.var "rv_d0") (.lit 3)) (.lit 3)))) }), eparents := (some [{ lfam := "LogicData", patch := (.var "qecLoop2"), logical := (.lit 0), lkind := .z, boundDepth := 0 }]) })))

artifact_data private noncomputable def nativePlanData7 : FormalRV.QParamQEC.Syntax.Prog := (.stmt (.mergeOp [{ lfam := "LogicData", patch := (.var "qecLoop2"), logical := (.lit 0), lkind := .z, boundDepth := 0 }] (some { mty := "merged1", mname := "LogicDataMerged0", manc := { lo := (.add (.mul (.var "qecLoop0") (.lit 6)) (.add (.mul (.var "qecLoop1") (.mul (.var "qecLoop0") (.lit 3))) (.add (.mul (.var "rv_d0") (.lit 3)) (.lit 0)))), hi := (.add (.mul (.var "qecLoop0") (.lit 6)) (.add (.mul (.var "qecLoop1") (.mul (.var "qecLoop0") (.lit 3))) (.add (.mul (.var "rv_d0") (.lit 3)) (.lit 1)))) }, mcheckAnc := { lo := (.add (.mul (.var "qecLoop0") (.lit 6)) (.add (.mul (.var "qecLoop1") (.mul (.var "qecLoop0") (.lit 3))) (.add (.mul (.var "rv_d0") (.lit 3)) (.lit 1)))), hi := (.add (.mul (.var "qecLoop0") (.lit 6)) (.add (.mul (.var "qecLoop1") (.mul (.var "qecLoop0") (.lit 3))) (.add (.mul (.var "rv_d0") (.lit 3)) (.lit 3)))) }, mout := { lo := (.add (.mul (.var "qecLoop0") (.lit 4)) (.add (.mul (.var "qecLoop1") (.mul (.var "qecLoop0") (.lit 2))) (.add (.mul (.var "rv_d0") (.lit 2)) (.lit 0)))), hi := (.add (.mul (.var "qecLoop0") (.lit 4)) (.add (.mul (.var "qecLoop1") (.mul (.var "qecLoop0") (.lit 2))) (.add (.mul (.var "rv_d0") (.lit 2)) (.lit 2)))) }, mcommuting := true })))

artifact_data private noncomputable def nativePlanData8 : FormalRV.QParamQEC.Syntax.Prog := (.seq nativePlanData7 nativePlanData6)

artifact_data private noncomputable def nativePlanData9 : FormalRV.QParamQEC.Syntax.Prog := (.seq nativePlanData8 nativePlanData5)

artifact_data private noncomputable def nativePlanData10 : FormalRV.QParamQEC.Syntax.Prog := (.seq nativePlanData9 nativePlanData4)

artifact_data private noncomputable def nativePlanData11 : FormalRV.QParamQEC.Syntax.Prog := (.seq nativePlanData10 nativePlanData3)

artifact_data private noncomputable def nativePlanData12 : FormalRV.QParamQEC.Syntax.Prog := (.stmt (.alloc .phys { lo := (.add (.mul (.var "qecLoop0") (.lit 6)) (.add (.mul (.var "qecLoop1") (.mul (.var "qecLoop0") (.lit 3))) (.add (.mul (.var "rv_d0") (.lit 3)) (.lit 1)))), hi := (.add (.mul (.var "qecLoop0") (.lit 6)) (.add (.mul (.var "qecLoop1") (.mul (.var "qecLoop0") (.lit 3))) (.add (.mul (.var "rv_d0") (.lit 3)) (.lit 3)))) }))

artifact_data private noncomputable def nativePlanData13 : FormalRV.QParamQEC.Syntax.Prog := (.stmt (.prepPlus { lo := (.add (.mul (.var "qecLoop0") (.lit 6)) (.add (.mul (.var "qecLoop1") (.mul (.var "qecLoop0") (.lit 3))) (.add (.mul (.var "rv_d0") (.lit 3)) (.lit 0)))), hi := (.add (.mul (.var "qecLoop0") (.lit 6)) (.add (.mul (.var "qecLoop1") (.mul (.var "qecLoop0") (.lit 3))) (.add (.mul (.var "rv_d0") (.lit 3)) (.lit 1)))) }))

artifact_data private noncomputable def nativePlanData14 : FormalRV.QParamQEC.Syntax.Prog := (.stmt (.alloc .phys { lo := (.add (.mul (.var "qecLoop0") (.lit 6)) (.add (.mul (.var "qecLoop1") (.mul (.var "qecLoop0") (.lit 3))) (.add (.mul (.var "rv_d0") (.lit 3)) (.lit 0)))), hi := (.add (.mul (.var "qecLoop0") (.lit 6)) (.add (.mul (.var "qecLoop1") (.mul (.var "qecLoop0") (.lit 3))) (.add (.mul (.var "rv_d0") (.lit 3)) (.lit 1)))) }))

artifact_data private noncomputable def nativePlanData15 : FormalRV.QParamQEC.Syntax.Prog := (.seq nativePlanData14 nativePlanData13)

artifact_data private noncomputable def nativePlanData16 : FormalRV.QParamQEC.Syntax.Prog := (.seq nativePlanData15 nativePlanData12)

artifact_data private noncomputable def nativePlanData17 : FormalRV.QParamQEC.Syntax.Prog := (.seq nativePlanData16 nativePlanData11)

artifact_data private noncomputable def nativePlanData18 : FormalRV.QParamQEC.Syntax.Prog := (.forRange "qecLoop2" (.sub (.sub (.var "qecLoop1") (.lit 1)) (.var "rv_d0")) (.add (.sub (.sub (.var "qecLoop1") (.lit 1)) (.var "rv_d0")) (.lit 1)) nativePlanData17)

artifact_data private noncomputable def nativePlanData19 : FormalRV.QParamQEC.Syntax.Prog := (.forRange "rv_d0" (.lit 0) (.var "qecLoop1") nativePlanData18)

artifact_data private noncomputable def nativePlanData20 : FormalRV.QParamQEC.Syntax.Prog := (.forRange "qecLoop1" (.lit 0) (.add (.var "qecLoop0") (.lit 1)) nativePlanData19)

artifact_data private noncomputable def nativePlanData21 : FormalRV.QParamQEC.Syntax.Prog := (.forRange "qecLoop0" (.lit 0) (.lit 2) nativePlanData20)

artifact_data private noncomputable def nativePlanData22 : FormalRV.QParamPPM.QParamPPMAST := (.measP [{ qubit := (.var "qecLoop2"), kind := .z, reg := .q }] { idx := (.lit 0), reg := .c })

artifact_data private noncomputable def nativePlanData23 : FormalRV.QParamPPM.QParamPPMAST := (.forRangeDown "qecLoop2" (.var "qecLoop1") nativePlanData22)

artifact_data private noncomputable def nativePlanData24 : FormalRV.QParamPPM.QParamPPMAST := (.forRangeH "qecLoop1" (.lit 0) (.add (.var "qecLoop0") (.lit 1)) nativePlanData23)

artifact_data private noncomputable def nativePlanData25 : FormalRV.QParamPPM.QParamPPMAST := (.forRange "qecLoop0" (.lit 0) (.lit 2) nativePlanData24)

artifact_data private noncomputable def nativePlanData26 : State := { resources := { syndrome := (.lit 0), physical := (.mul (.add (.var "qecLoop0") (.lit 1)) (.mul (.var "qecLoop0") (.lit 3))), logical := (.lit 0), records := (.mul (.add (.var "qecLoop0") (.lit 1)) (.mul (.var "qecLoop0") (.lit 2))) }, recordSlots := [], recordExports := [{ source := (.lit 0), register := .c, maybeWritten := false, isOpaque := false, unsupportedEscape := (some "descending-loop last-writer mapping"), binder := (some ("qecLoop2", (.lit 0), (.var "qecLoop1"))), band := { lo := (.add (.mul (.var "qecLoop1") (.mul (.var "qecLoop0") (.lit 2))) (.mul (.sub (.sub (.var "qecLoop1") (.lit 1)) (.var "qecLoop2")) (.lit 2))), hi := (.add (.mul (.var "qecLoop1") (.mul (.var "qecLoop0") (.lit 2))) (.add (.mul (.sub (.sub (.var "qecLoop1") (.lit 1)) (.var "qecLoop2")) (.lit 2)) (.lit 2))) }, depth := 1 }], ports := [], binders := [("qecLoop0", (.lit 0), (.lit 2))], wireOffset := (.lit 0), depth := 1, blockNext := 1 }

artifact_data private noncomputable def nativePlanData27 : State := { resources := { syndrome := (.lit 0), physical := (.lit 0), logical := (.lit 0), records := (.lit 0) }, recordSlots := [], recordExports := [], ports := [], binders := [("qecLoop0", (.lit 0), (.lit 2))], wireOffset := (.lit 0), depth := 1, blockNext := 0 }

artifact_data private noncomputable def nativePlanData28 : FormalRV.QParamQEC.Syntax.Prog := (.stmt (.decode (.lit 1) (some (.cRec, { lo := (.add (.mul (.var "qecLoop1") (.mul (.var "qecLoop0") (.lit 2))) (.add (.mul (.var "rv_d0") (.lit 2)) (.lit 0))), hi := (.add (.mul (.var "qecLoop1") (.mul (.var "qecLoop0") (.lit 2))) (.add (.mul (.var "rv_d0") (.lit 2)) (.lit 2))) }))))

artifact_data private noncomputable def nativePlanData29 : FormalRV.QParamQEC.Syntax.Prog := (.stmt (.decode (.lit 1) (some (.cSyn, { lo := (.add (.lit 0) (.add (.lit 0) (.lit 0))), hi := (.add (.lit 0) (.add (.lit 0) (.lit 0))) }))))

artifact_data private noncomputable def nativePlanData30 : FormalRV.QParamQEC.Syntax.Prog := (.stmt (.extract (.lit 1) (some { eblk := { fam := "LogicDataMerged0", blk := (.lit 0), log := (.lit 0) }, edst := { lo := (.add (.lit 0) (.add (.lit 0) (.lit 0))), hi := (.add (.lit 0) (.add (.lit 0) (.lit 0))) }, eblocks := 1, eanc := (some { lo := (.add (.mul (.var "qecLoop1") (.mul (.var "qecLoop0") (.lit 3))) (.add (.mul (.var "rv_d0") (.lit 3)) (.lit 3))), hi := (.add (.mul (.var "qecLoop1") (.mul (.var "qecLoop0") (.lit 3))) (.add (.mul (.var "rv_d0") (.lit 3)) (.lit 3))) }), eparents := (some [{ lfam := "LogicData", patch := (.var "qecLoop2"), logical := (.lit 0), lkind := .z, boundDepth := 0 }]) })))

artifact_data private noncomputable def nativePlanData31 : FormalRV.QParamQEC.Syntax.Prog := (.stmt (.mergeOp [{ lfam := "LogicData", patch := (.var "qecLoop2"), logical := (.lit 0), lkind := .z, boundDepth := 0 }] (some { mty := "merged1", mname := "LogicDataMerged0", manc := { lo := (.add (.mul (.var "qecLoop1") (.mul (.var "qecLoop0") (.lit 3))) (.add (.mul (.var "rv_d0") (.lit 3)) (.lit 0))), hi := (.add (.mul (.var "qecLoop1") (.mul (.var "qecLoop0") (.lit 3))) (.add (.mul (.var "rv_d0") (.lit 3)) (.lit 1))) }, mcheckAnc := { lo := (.add (.mul (.var "qecLoop1") (.mul (.var "qecLoop0") (.lit 3))) (.add (.mul (.var "rv_d0") (.lit 3)) (.lit 1))), hi := (.add (.mul (.var "qecLoop1") (.mul (.var "qecLoop0") (.lit 3))) (.add (.mul (.var "rv_d0") (.lit 3)) (.lit 3))) }, mout := { lo := (.add (.mul (.var "qecLoop1") (.mul (.var "qecLoop0") (.lit 2))) (.add (.mul (.var "rv_d0") (.lit 2)) (.lit 0))), hi := (.add (.mul (.var "qecLoop1") (.mul (.var "qecLoop0") (.lit 2))) (.add (.mul (.var "rv_d0") (.lit 2)) (.lit 2))) }, mcommuting := true })))

artifact_data private noncomputable def nativePlanData32 : FormalRV.QParamQEC.Syntax.Prog := (.seq nativePlanData31 nativePlanData30)

artifact_data private noncomputable def nativePlanData33 : FormalRV.QParamQEC.Syntax.Prog := (.seq nativePlanData32 nativePlanData29)

artifact_data private noncomputable def nativePlanData34 : FormalRV.QParamQEC.Syntax.Prog := (.seq nativePlanData33 nativePlanData28)

artifact_data private noncomputable def nativePlanData35 : FormalRV.QParamQEC.Syntax.Prog := (.seq nativePlanData34 nativePlanData3)

artifact_data private noncomputable def nativePlanData36 : FormalRV.QParamQEC.Syntax.Prog := (.stmt (.alloc .phys { lo := (.add (.mul (.var "qecLoop1") (.mul (.var "qecLoop0") (.lit 3))) (.add (.mul (.var "rv_d0") (.lit 3)) (.lit 1))), hi := (.add (.mul (.var "qecLoop1") (.mul (.var "qecLoop0") (.lit 3))) (.add (.mul (.var "rv_d0") (.lit 3)) (.lit 3))) }))

artifact_data private noncomputable def nativePlanData37 : FormalRV.QParamQEC.Syntax.Prog := (.stmt (.prepPlus { lo := (.add (.mul (.var "qecLoop1") (.mul (.var "qecLoop0") (.lit 3))) (.add (.mul (.var "rv_d0") (.lit 3)) (.lit 0))), hi := (.add (.mul (.var "qecLoop1") (.mul (.var "qecLoop0") (.lit 3))) (.add (.mul (.var "rv_d0") (.lit 3)) (.lit 1))) }))

artifact_data private noncomputable def nativePlanData38 : FormalRV.QParamQEC.Syntax.Prog := (.stmt (.alloc .phys { lo := (.add (.mul (.var "qecLoop1") (.mul (.var "qecLoop0") (.lit 3))) (.add (.mul (.var "rv_d0") (.lit 3)) (.lit 0))), hi := (.add (.mul (.var "qecLoop1") (.mul (.var "qecLoop0") (.lit 3))) (.add (.mul (.var "rv_d0") (.lit 3)) (.lit 1))) }))

artifact_data private noncomputable def nativePlanData39 : FormalRV.QParamQEC.Syntax.Prog := (.seq nativePlanData38 nativePlanData37)

artifact_data private noncomputable def nativePlanData40 : FormalRV.QParamQEC.Syntax.Prog := (.seq nativePlanData39 nativePlanData36)

artifact_data private noncomputable def nativePlanData41 : FormalRV.QParamQEC.Syntax.Prog := (.seq nativePlanData40 nativePlanData35)

artifact_data private noncomputable def nativePlanData42 : FormalRV.QParamQEC.Syntax.Prog := (.forRange "qecLoop2" (.sub (.sub (.var "qecLoop1") (.lit 1)) (.var "rv_d0")) (.add (.sub (.sub (.var "qecLoop1") (.lit 1)) (.var "rv_d0")) (.lit 1)) nativePlanData41)

artifact_data private noncomputable def nativePlanData43 : FormalRV.QParamQEC.Syntax.Prog := (.forRange "rv_d0" (.lit 0) (.var "qecLoop1") nativePlanData42)

artifact_data private noncomputable def nativePlanData44 : FormalRV.QParamQEC.Syntax.Prog := (.forRange "qecLoop1" (.lit 0) (.add (.var "qecLoop0") (.lit 1)) nativePlanData43)

artifact_data private noncomputable def nativePlanData45 : State := { resources := { syndrome := (.lit 0), physical := (.mul (.var "qecLoop1") (.lit 3)), logical := (.lit 0), records := (.mul (.var "qecLoop1") (.lit 2)) }, recordSlots := [], recordExports := [{ source := (.lit 0), register := .c, maybeWritten := false, isOpaque := false, unsupportedEscape := (some "descending-loop last-writer mapping"), binder := (some ("qecLoop2", (.lit 0), (.var "qecLoop1"))), band := { lo := (.mul (.sub (.sub (.var "qecLoop1") (.lit 1)) (.var "qecLoop2")) (.lit 2)), hi := (.add (.mul (.sub (.sub (.var "qecLoop1") (.lit 1)) (.var "qecLoop2")) (.lit 2)) (.lit 2)) }, depth := 2 }], ports := [], binders := [("qecLoop1", (.lit 0), (.add (.var "qecLoop0") (.lit 1))), ("qecLoop0", (.lit 0), (.lit 2))], wireOffset := (.lit 0), depth := 2, blockNext := 1 }

artifact_data private noncomputable def nativePlanData46 : State := { resources := { syndrome := (.lit 0), physical := (.lit 0), logical := (.lit 0), records := (.lit 0) }, recordSlots := [], recordExports := [], ports := [], binders := [("qecLoop1", (.lit 0), (.add (.var "qecLoop0") (.lit 1))), ("qecLoop0", (.lit 0), (.lit 2))], wireOffset := (.lit 0), depth := 2, blockNext := 0 }

artifact_data private noncomputable def nativePlanData47 : FormalRV.QParamQEC.Syntax.Prog := (.stmt (.decode (.lit 1) (some (.cRec, { lo := (.add (.mul (.var "rv_d0") (.lit 2)) (.lit 0)), hi := (.add (.mul (.var "rv_d0") (.lit 2)) (.lit 2)) }))))

artifact_data private noncomputable def nativePlanData48 : FormalRV.QParamQEC.Syntax.Prog := (.stmt (.decode (.lit 1) (some (.cSyn, { lo := (.add (.lit 0) (.lit 0)), hi := (.add (.lit 0) (.lit 0)) }))))

artifact_data private noncomputable def nativePlanData49 : FormalRV.QParamQEC.Syntax.Prog := (.stmt (.extract (.lit 1) (some { eblk := { fam := "LogicDataMerged0", blk := (.lit 0), log := (.lit 0) }, edst := { lo := (.add (.lit 0) (.lit 0)), hi := (.add (.lit 0) (.lit 0)) }, eblocks := 1, eanc := (some { lo := (.add (.mul (.var "rv_d0") (.lit 3)) (.lit 3)), hi := (.add (.mul (.var "rv_d0") (.lit 3)) (.lit 3)) }), eparents := (some [{ lfam := "LogicData", patch := (.var "qecLoop2"), logical := (.lit 0), lkind := .z, boundDepth := 0 }]) })))

artifact_data private noncomputable def nativePlanData50 : FormalRV.QParamQEC.Syntax.Prog := (.stmt (.mergeOp [{ lfam := "LogicData", patch := (.var "qecLoop2"), logical := (.lit 0), lkind := .z, boundDepth := 0 }] (some { mty := "merged1", mname := "LogicDataMerged0", manc := { lo := (.add (.mul (.var "rv_d0") (.lit 3)) (.lit 0)), hi := (.add (.mul (.var "rv_d0") (.lit 3)) (.lit 1)) }, mcheckAnc := { lo := (.add (.mul (.var "rv_d0") (.lit 3)) (.lit 1)), hi := (.add (.mul (.var "rv_d0") (.lit 3)) (.lit 3)) }, mout := { lo := (.add (.mul (.var "rv_d0") (.lit 2)) (.lit 0)), hi := (.add (.mul (.var "rv_d0") (.lit 2)) (.lit 2)) }, mcommuting := true })))

artifact_data private noncomputable def nativePlanData51 : FormalRV.QParamQEC.Syntax.Prog := (.seq nativePlanData50 nativePlanData49)

artifact_data private noncomputable def nativePlanData52 : FormalRV.QParamQEC.Syntax.Prog := (.seq nativePlanData51 nativePlanData48)

artifact_data private noncomputable def nativePlanData53 : FormalRV.QParamQEC.Syntax.Prog := (.seq nativePlanData52 nativePlanData47)

artifact_data private noncomputable def nativePlanData54 : FormalRV.QParamQEC.Syntax.Prog := (.seq nativePlanData53 nativePlanData3)

artifact_data private noncomputable def nativePlanData55 : FormalRV.QParamQEC.Syntax.Prog := (.stmt (.alloc .phys { lo := (.add (.mul (.var "rv_d0") (.lit 3)) (.lit 1)), hi := (.add (.mul (.var "rv_d0") (.lit 3)) (.lit 3)) }))

artifact_data private noncomputable def nativePlanData56 : FormalRV.QParamQEC.Syntax.Prog := (.stmt (.prepPlus { lo := (.add (.mul (.var "rv_d0") (.lit 3)) (.lit 0)), hi := (.add (.mul (.var "rv_d0") (.lit 3)) (.lit 1)) }))

artifact_data private noncomputable def nativePlanData57 : FormalRV.QParamQEC.Syntax.Prog := (.stmt (.alloc .phys { lo := (.add (.mul (.var "rv_d0") (.lit 3)) (.lit 0)), hi := (.add (.mul (.var "rv_d0") (.lit 3)) (.lit 1)) }))

artifact_data private noncomputable def nativePlanData58 : FormalRV.QParamQEC.Syntax.Prog := (.seq nativePlanData57 nativePlanData56)

artifact_data private noncomputable def nativePlanData59 : FormalRV.QParamQEC.Syntax.Prog := (.seq nativePlanData58 nativePlanData55)

artifact_data private noncomputable def nativePlanData60 : FormalRV.QParamQEC.Syntax.Prog := (.seq nativePlanData59 nativePlanData54)

artifact_data private noncomputable def nativePlanData61 : FormalRV.QParamQEC.Syntax.Prog := (.forRange "qecLoop2" (.sub (.sub (.var "qecLoop1") (.lit 1)) (.var "rv_d0")) (.add (.sub (.sub (.var "qecLoop1") (.lit 1)) (.var "rv_d0")) (.lit 1)) nativePlanData60)

artifact_data private noncomputable def nativePlanData62 : FormalRV.QParamQEC.Syntax.Prog := (.forRange "rv_d0" (.lit 0) (.var "qecLoop1") nativePlanData61)

artifact_data private noncomputable def nativePlanData63 : State := { resources := { syndrome := (.lit 0), physical := (.lit 3), logical := (.lit 0), records := (.lit 2) }, recordSlots := [("c[0]", (.bits .cRec { lo := (.lit 0), hi := (.lit 2) } 3))], recordExports := [{ source := (.lit 0), register := .c, maybeWritten := false, isOpaque := false, unsupportedEscape := none, binder := none, band := { lo := (.lit 0), hi := (.lit 2) }, depth := 3 }], ports := [], binders := [("qecLoop2", (.lit 0), (.var "qecLoop1")), ("qecLoop1", (.lit 0), (.add (.var "qecLoop0") (.lit 1))), ("qecLoop0", (.lit 0), (.lit 2))], wireOffset := (.lit 0), depth := 3, blockNext := 1 }

artifact_data private noncomputable def nativePlanData64 : State := { resources := { syndrome := (.lit 0), physical := (.lit 0), logical := (.lit 0), records := (.lit 0) }, recordSlots := [], recordExports := [], ports := [], binders := [("qecLoop2", (.lit 0), (.var "qecLoop1")), ("qecLoop1", (.lit 0), (.add (.var "qecLoop0") (.lit 1))), ("qecLoop0", (.lit 0), (.lit 2))], wireOffset := (.lit 0), depth := 3, blockNext := 0 }

artifact_data private noncomputable def nativePlanData65 : FormalRV.QParamQEC.Syntax.Prog := (.stmt (.decode (.lit 1) (some (.cRec, { lo := (.lit 0), hi := (.lit 2) }))))

artifact_data private noncomputable def nativePlanData66 : FormalRV.QParamQEC.Syntax.Prog := (.stmt (.decode (.lit 1) (some (.cSyn, { lo := (.lit 0), hi := (.lit 0) }))))

artifact_data private noncomputable def nativePlanData67 : FormalRV.QParamQEC.Syntax.Prog := (.stmt (.extract (.lit 1) (some { eblk := { fam := "LogicDataMerged0", blk := (.lit 0), log := (.lit 0) }, edst := { lo := (.lit 0), hi := (.lit 0) }, eblocks := 1, eanc := (some { lo := (.lit 3), hi := (.lit 3) }), eparents := (some [{ lfam := "LogicData", patch := (.var "qecLoop2"), logical := (.lit 0), lkind := .z, boundDepth := 0 }]) })))

artifact_data private noncomputable def nativePlanData68 : FormalRV.QParamQEC.Syntax.Prog := (.stmt (.mergeOp [{ lfam := "LogicData", patch := (.var "qecLoop2"), logical := (.lit 0), lkind := .z, boundDepth := 0 }] (some { mty := "merged1", mname := "LogicDataMerged0", manc := { lo := (.lit 0), hi := (.lit 1) }, mcheckAnc := { lo := (.lit 1), hi := (.lit 3) }, mout := { lo := (.lit 0), hi := (.lit 2) }, mcommuting := true })))

artifact_data private noncomputable def nativePlanData69 : FormalRV.QParamQEC.Syntax.Prog := (.seq nativePlanData68 nativePlanData67)

artifact_data private noncomputable def nativePlanData70 : FormalRV.QParamQEC.Syntax.Prog := (.seq nativePlanData69 nativePlanData66)

artifact_data private noncomputable def nativePlanData71 : FormalRV.QParamQEC.Syntax.Prog := (.seq nativePlanData70 nativePlanData65)

artifact_data private noncomputable def nativePlanData72 : FormalRV.QParamQEC.Syntax.Prog := (.seq nativePlanData71 nativePlanData3)

artifact_data private noncomputable def nativePlanData73 : FormalRV.QParamQEC.Syntax.Prog := (.stmt (.alloc .phys { lo := (.lit 1), hi := (.lit 3) }))

artifact_data private noncomputable def nativePlanData74 : FormalRV.QParamQEC.Syntax.Prog := (.stmt (.prepPlus { lo := (.lit 0), hi := (.lit 1) }))

artifact_data private noncomputable def nativePlanData75 : FormalRV.QParamQEC.Syntax.Prog := (.stmt (.alloc .phys { lo := (.lit 0), hi := (.lit 1) }))

artifact_data private noncomputable def nativePlanData76 : FormalRV.QParamQEC.Syntax.Prog := (.seq nativePlanData75 nativePlanData74)

artifact_data private noncomputable def nativePlanData77 : FormalRV.QParamQEC.Syntax.Prog := (.seq nativePlanData76 nativePlanData73)

artifact_data private noncomputable def nativePlanData78 : FormalRV.QParamQEC.Syntax.Prog := (.seq nativePlanData77 nativePlanData72)

artifact_data private noncomputable def nativePlanData79 : Plan := (.node { source := nativePlanData22, target := nativePlanData78, before := nativePlanData64, after := nativePlanData63, serialBefore := 1, serialAfter := 1, losses := nativePlanData0, loopPitch := none, callee := none } [])

artifact_data private noncomputable def nativePlanData80 : Plan := (.node { source := nativePlanData23, target := nativePlanData62, before := nativePlanData46, after := nativePlanData45, serialBefore := 0, serialAfter := 1, losses := nativePlanData0, loopPitch := (some { syndrome := (.lit 0), physical := (.lit 3), logical := (.lit 0), records := (.lit 2) }), callee := none } [nativePlanData79])

artifact_data private noncomputable def nativePlanData81 : Plan := (.node { source := nativePlanData24, target := nativePlanData44, before := nativePlanData27, after := nativePlanData26, serialBefore := 0, serialAfter := 1, losses := nativePlanData0, loopPitch := (some { syndrome := (.lit 0), physical := (.mul (.var "qecLoop0") (.lit 3)), logical := (.lit 0), records := (.mul (.var "qecLoop0") (.lit 2)) }), callee := none } [nativePlanData80])

artifact_data private noncomputable def nativePlanData82 : Plan := (.node { source := nativePlanData25, target := nativePlanData21, before := nativePlanData2, after := nativePlanData1, serialBefore := 0, serialAfter := 1, losses := nativePlanData0, loopPitch := (some { syndrome := (.lit 0), physical := (.lit 6), logical := (.lit 0), records := (.lit 4) }), callee := none } [nativePlanData81])

artifact_data noncomputable def plans : List (Option String × Plan) := [(none, nativePlanData82)]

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

artifact_proof_text_def actualSource from "compiler/test/fixtures/translation/NormalizationNested.qppm"
artifact_checked_text actualTarget from "FormalRV/Examples/SourceNormalization/Nested.qec"

theorem source_file_fresh : actualSource = sourceText.getD "" := by rfl

theorem target_file_fresh : actualTarget = qecText := by rfl

theorem data_files_checked : FormalRV.Compile.NativeScopedArtifact.NormalizedDataCertificate
    actualSource actualTarget source normalizedSource target plans := by
  rw [source_file_fresh, target_file_fresh]
  exact scoped_artifact_checked

#verify_clean source_file_fresh
#verify_clean target_file_fresh
#verify_clean data_files_checked

end FormalRV.Examples.SourceNormalization.Nested
