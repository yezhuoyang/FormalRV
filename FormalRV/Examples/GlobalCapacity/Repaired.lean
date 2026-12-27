import FormalRV.Compile.Artifact.ArtifactData
import FormalRV.Compile.Artifact.ArtifactRenderChunks
import FormalRV.Compile.Artifact.ArtifactSourceText
import FormalRV.Compile.NativePlan.NativeScopedArtifact
import FormalRV.QParamQEC.Syntax

/-!
# Compiler artifact `FormalRV.Examples.GlobalCapacity.Repaired`

Generated from the actual OCaml source and target ASTs.
No compilation rule is replayed here, and loops and calls are not expanded.
The exporter, the source parser and the association of raw text with tree are trusted
boundaries.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

namespace FormalRV.Examples.GlobalCapacity.Repaired

artifact_data noncomputable def source : FormalRV.QParamQEC.Syntax.SourceFile :=
  { params := ["n"], gadgets := [{ name := "touch", params := ["n"], body := (.measP [{ qubit := (.lit 0), kind := .z, reg := .q }] { idx := (.lit 0), reg := .c }) }], progQubits := (some (.var "n")), progBits := (some (.lit 1)), progBody := (some (.call "touch" [(.lit 0)] (.gen (.var "#i")))), codeDecl := (some ("steane", 3)), witnessDecl := (some [("n", 3)]), codes := [] }

artifact_data noncomputable def target : FormalRV.QParamQEC.Syntax.File :=
  { params := ["n"], witness := [("n", 3)], codes := [{ name := "Steane", n := 7, k := 1, d := 3, stabs := [(.uniform .x [3, 4, 5, 6]), (.uniform .x [1, 2, 5, 6]), (.uniform .x [0, 2, 4, 6]), (.uniform .z [3, 4, 5, 6]), (.uniform .z [1, 2, 5, 6]), (.uniform .z [0, 2, 4, 6])], logX := [(.uniform .x [0, 1, 2])], logZ := [(.uniform .z [0, 1, 2])] }], mergedDecls := [("merged1", "Steane", 1)], gadgets := [{ gname := "touch", gformals := [(.idx "qecParam0"), (.idx "rv_database"), (.idx "rv_ancillabase"), (.idx "rv_logicalancillabase"), (.idx "rv_synbase"), (.idx "rv_recbase"), (.fam "Steane" (.var "n") "LogicData"), (.fam "Steane" (.lit 0) "LogicalAncilla")], gbody := (.seq (.seq (.seq (.stmt (.alloc .phys { lo := (.lit 0), hi := (.lit 1) })) (.stmt (.prepPlus { lo := (.lit 0), hi := (.lit 1) }))) (.stmt (.alloc .phys { lo := (.lit 1), hi := (.lit 7) }))) (.seq (.seq (.seq (.seq (.stmt (.mergeOp [{ lfam := "LogicData", patch := (.var "rv_database"), logical := (.lit 0), lkind := .z, boundDepth := 0 }] (some { mty := "merged1", mname := "LogicDataMerged0", manc := { lo := (.lit 0), hi := (.lit 1) }, mcheckAnc := { lo := (.lit 1), hi := (.lit 7) }, mout := { lo := (.lit 0), hi := (.lit 6) }, mcommuting := true }))) (.stmt (.extract (.lit 3) (some { eblk := { fam := "LogicDataMerged0", blk := (.lit 0), log := (.lit 0) }, edst := { lo := (.lit 0), hi := (.lit 18) }, eblocks := 1, eanc := (some { lo := (.lit 7), hi := (.lit 25) }), eparents := (some [{ lfam := "LogicData", patch := (.var "rv_database"), logical := (.lit 0), lkind := .z, boundDepth := 0 }]) })))) (.stmt (.decode (.lit 3) (some (.cSyn, { lo := (.lit 0), hi := (.lit 18) }))))) (.stmt (.decode (.lit 3) (some (.cRec, { lo := (.lit 0), hi := (.lit 6) }))))) (.stmt (.split (some { sblk := "LogicDataMerged0", yields := [{ lfam := "LogicData", patch := (.var "rv_database"), logical := (.lit 0), lkind := .z, boundDepth := 0 }] }))))), gtotals := { tBits := (.lit 18), tAnc := (.lit 25), tQubits := (.var "n") } }], progFormals := [(.fam "Steane" (.var "n") "LogicData"), (.fam "Steane" (.lit 0) "LogicalAncilla")], progQ := (some (.var "n")), progC := (some (.lit 18)), progAnc := (some (.lit 25)), body := (.call "touch" [(.lit 0), (.lit 0), (.lit 0), (.lit 0), (.lit 0), (.lit 0), (.var "LogicData"), (.var "LogicalAncilla")]), ftotals := { tBits := (.lit 18), tAnc := (.lit 25), tQubits := (.var "n") } }

artifact_proof_literal_def sourceTextValue := "params n\nwitness n=3\ncode steane\n\ngadget touch(n):\n  measure Z data[0] -> c[0]\n\nprogram[q: n, c: 1]:\n  touch(0)\n"

artifact_data noncomputable def sourceText : Option String := some sourceTextValue

artifact_checked_text qecText := "params  n\nwitness n=3\n\ncodes:\n  Steane [[7,1,3]]:\n    stab    X[3]X[4]X[5]X[6]\n    stab    X[1]X[2]X[5]X[6]\n    stab    X[0]X[2]X[4]X[6]\n    stab    Z[3]Z[4]Z[5]Z[6]\n    stab    Z[1]Z[2]Z[5]Z[6]\n    stab    Z[0]Z[2]Z[4]Z[6]\n    logX[0] X[0]X[1]X[2]\n    logZ[0] Z[0]Z[1]Z[2]\n  merged1 = canonical_product base=Steane factors=1 requires=commuting_factors(P) blocks=distinct(family,block) n=sum(n)+1 k=sum(k)-rank(P_mod_base_checks) distance=unclaimed ancillas=1 checks=(base_checks,P*X[a],X[a]) check_signs=decoded_outcomes check_scope=(P*X[a],X[a]) check_prepare=|+> check_read=X split=Z\n\ngadget touch[LogicData: n, c: 18, ancilla: 25](qecParam0, rv_database, rv_ancillabase, rv_logicalancillabase, rv_synbase, rv_recbase, Steane[n] LogicData, Steane[0] LogicalAncilla):\n  alloc ancilla[0,1)\n  prepare |+> -> ancilla[0,1)\n  alloc ancilla[1,7)\n  merged1 LogicDataMerged0 = merge Z[LogicData[rv_database][0]] with ancilla[0,1) checks ancilla[1,7) -> c[0,6) commuting=proved\n  extract LogicDataMerged0[0][0] rounds=3 using ancilla[7,25) -> syndrome[0,18)\n  decode rounds=3 syndrome[0,18)\n  decode rounds=3 c[0,6)\n  Z[LogicData[rv_database][0]] = split LogicDataMerged0\n\nprogram[LogicData: n, c: 18, ancilla: 25] (Steane[n] LogicData, Steane[0] LogicalAncilla):\n  touch(0, 0, 0, 0, 0, 0, LogicData, LogicalAncilla)\n\nresource { merges: 1, extracts: 1, decodes: 2, allocs: 2, magic: 0, frames: 0, ppmrots: 0, log_meas: 0, calls: 1, loops: 0, guards: 0, preps: 0 }\n"

end FormalRV.Examples.GlobalCapacity.Repaired

namespace FormalRV.Examples.GlobalCapacity.Repaired

set_option maxRecDepth 100000
set_option maxHeartbeats 8000000
set_option linter.unusedSimpArgs false

open FormalRV.Compile.NativeLoweringPlan

artifact_source_lines_def sourceLines := "params n\nwitness n=3\ncode steane\n\ngadget touch(n):\n  measure Z data[0] -> c[0]\n\nprogram[q: n, c: 1]:\n  touch(0)\n"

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

artifact_data noncomputable def normalizedSource : FormalRV.QParamQEC.Syntax.SourceFile := { params := ["n"], gadgets := [{ name := "touch", params := ["qecParam0"], body := (.measP [{ qubit := (.lit 0), kind := .z, reg := .q }] { idx := (.lit 0), reg := .c }) }], progQubits := (some (.var "n")), progBits := (some (.lit 1)), progBody := (some (.call "touch" [(.lit 0)] (.gen (.var "#i")))), codeDecl := (some ("steane", 3)), witnessDecl := (some [("n", 3)]), codes := [] }

theorem normalized_source_checked : FormalRV.Compile.SourceFormalRenaming.checkFile source normalizedSource = true := by
  decide +kernel

#verify_clean normalized_source_checked

artifact_data private noncomputable def nativePlanData0 : Losses := { mixedAxis := 0, axisErased := 0, outcomeSlot := 0, condMerged := 0, condFlattened := 0, magicSiteErased := 0, ancUnprepared := 0, yPrepUnfreed := 0, prepStateErased := 0, rotDetail := 0, frameP := 0, frameC := 0 }

artifact_data private noncomputable def nativePlanData1 : State := { resources := { syndrome := (.lit 18), physical := (.lit 25), logical := (.lit 0), records := (.lit 6) }, recordSlots := [("c[0]", (.bits .cRec { lo := (.lit 4), hi := (.lit 6) } 0))], recordExports := [{ source := (.lit 0), register := .c, maybeWritten := false, isOpaque := false, unsupportedEscape := none, binder := none, band := { lo := (.lit 4), hi := (.lit 6) }, depth := 0 }], ports := [], binders := [], wireOffset := (.var "rv_database"), depth := 0, blockNext := 1 }

artifact_data private noncomputable def nativePlanData2 : State := { resources := { syndrome := (.lit 0), physical := (.lit 0), logical := (.lit 0), records := (.lit 0) }, recordSlots := [], recordExports := [], ports := [], binders := [], wireOffset := (.var "rv_database"), depth := 0, blockNext := 0 }

artifact_data private noncomputable def nativePlanData3 : FormalRV.QParamQEC.Syntax.Prog := (.stmt (.split (some { sblk := "LogicDataMerged0", yields := [{ lfam := "LogicData", patch := (.var "rv_database"), logical := (.lit 0), lkind := .z, boundDepth := 0 }] })))

artifact_data private noncomputable def nativePlanData4 : FormalRV.QParamQEC.Syntax.Prog := (.stmt (.decode (.lit 3) (some (.cRec, { lo := (.lit 0), hi := (.lit 6) }))))

artifact_data private noncomputable def nativePlanData5 : FormalRV.QParamQEC.Syntax.Prog := (.stmt (.decode (.lit 3) (some (.cSyn, { lo := (.lit 0), hi := (.lit 18) }))))

artifact_data private noncomputable def nativePlanData6 : FormalRV.QParamQEC.Syntax.Prog := (.stmt (.extract (.lit 3) (some { eblk := { fam := "LogicDataMerged0", blk := (.lit 0), log := (.lit 0) }, edst := { lo := (.lit 0), hi := (.lit 18) }, eblocks := 1, eanc := (some { lo := (.lit 7), hi := (.lit 25) }), eparents := (some [{ lfam := "LogicData", patch := (.var "rv_database"), logical := (.lit 0), lkind := .z, boundDepth := 0 }]) })))

artifact_data private noncomputable def nativePlanData7 : FormalRV.QParamQEC.Syntax.Prog := (.stmt (.mergeOp [{ lfam := "LogicData", patch := (.var "rv_database"), logical := (.lit 0), lkind := .z, boundDepth := 0 }] (some { mty := "merged1", mname := "LogicDataMerged0", manc := { lo := (.lit 0), hi := (.lit 1) }, mcheckAnc := { lo := (.lit 1), hi := (.lit 7) }, mout := { lo := (.lit 0), hi := (.lit 6) }, mcommuting := true })))

artifact_data private noncomputable def nativePlanData8 : FormalRV.QParamQEC.Syntax.Prog := (.seq nativePlanData7 nativePlanData6)

artifact_data private noncomputable def nativePlanData9 : FormalRV.QParamQEC.Syntax.Prog := (.seq nativePlanData8 nativePlanData5)

artifact_data private noncomputable def nativePlanData10 : FormalRV.QParamQEC.Syntax.Prog := (.seq nativePlanData9 nativePlanData4)

artifact_data private noncomputable def nativePlanData11 : FormalRV.QParamQEC.Syntax.Prog := (.seq nativePlanData10 nativePlanData3)

artifact_data private noncomputable def nativePlanData12 : FormalRV.QParamQEC.Syntax.Prog := (.stmt (.alloc .phys { lo := (.lit 1), hi := (.lit 7) }))

artifact_data private noncomputable def nativePlanData13 : FormalRV.QParamQEC.Syntax.Prog := (.stmt (.prepPlus { lo := (.lit 0), hi := (.lit 1) }))

artifact_data private noncomputable def nativePlanData14 : FormalRV.QParamQEC.Syntax.Prog := (.stmt (.alloc .phys { lo := (.lit 0), hi := (.lit 1) }))

artifact_data private noncomputable def nativePlanData15 : FormalRV.QParamQEC.Syntax.Prog := (.seq nativePlanData14 nativePlanData13)

artifact_data private noncomputable def nativePlanData16 : FormalRV.QParamQEC.Syntax.Prog := (.seq nativePlanData15 nativePlanData12)

artifact_data private noncomputable def nativePlanData17 : FormalRV.QParamQEC.Syntax.Prog := (.seq nativePlanData16 nativePlanData11)

artifact_data private noncomputable def nativePlanData18 : FormalRV.QParamPPM.QParamPPMAST := (.measP [{ qubit := (.lit 0), kind := .z, reg := .q }] { idx := (.lit 0), reg := .c })

artifact_data private noncomputable def nativePlanData19 : Plan := (.node { source := nativePlanData18, target := nativePlanData17, before := nativePlanData2, after := nativePlanData1, serialBefore := 0, serialAfter := 0, losses := nativePlanData0, loopPitch := none, callee := none } [])

artifact_data private noncomputable def nativePlanData20 : State := { resources := { syndrome := (.lit 18), physical := (.lit 25), logical := (.lit 0), records := (.lit 6) }, recordSlots := [], recordExports := [{ source := (.lit 0), register := .c, maybeWritten := false, isOpaque := false, unsupportedEscape := none, binder := none, band := { lo := (.lit 4), hi := (.lit 6) }, depth := 0 }], ports := [], binders := [], wireOffset := (.lit 0), depth := 0, blockNext := 0 }

artifact_data private noncomputable def nativePlanData21 : State := { resources := { syndrome := (.lit 0), physical := (.lit 0), logical := (.lit 0), records := (.lit 0) }, recordSlots := [], recordExports := [], ports := [], binders := [], wireOffset := (.lit 0), depth := 0, blockNext := 0 }

artifact_data private noncomputable def nativePlanData22 : FormalRV.QParamQEC.Syntax.Prog := (.call "touch" [(.lit 0), (.lit 0), (.lit 0), (.lit 0), (.lit 0), (.lit 0), (.var "LogicData"), (.var "LogicalAncilla")])

artifact_data private noncomputable def nativePlanData23 : FormalRV.QParamPPM.QParamPPMAST := (.call "touch" [(.lit 0)] (.gen (.var "#i")))

artifact_data private noncomputable def nativePlanData24 : Callee := { name := "touch", formals := ["qecParam0", "rv_database", "rv_ancillabase", "rv_logicalancillabase", "rv_synbase", "rv_recbase", "LogicData", "LogicalAncilla"], body := (.seq (.seq (.seq (.stmt (.alloc .phys { lo := (.lit 0), hi := (.lit 1) })) (.stmt (.prepPlus { lo := (.lit 0), hi := (.lit 1) }))) (.stmt (.alloc .phys { lo := (.lit 1), hi := (.lit 7) }))) (.seq (.seq (.seq (.seq (.stmt (.mergeOp [{ lfam := "LogicData", patch := (.var "rv_database"), logical := (.lit 0), lkind := .z, boundDepth := 0 }] (some { mty := "merged1", mname := "LogicDataMerged0", manc := { lo := (.lit 0), hi := (.lit 1) }, mcheckAnc := { lo := (.lit 1), hi := (.lit 7) }, mout := { lo := (.lit 0), hi := (.lit 6) }, mcommuting := true }))) (.stmt (.extract (.lit 3) (some { eblk := { fam := "LogicDataMerged0", blk := (.lit 0), log := (.lit 0) }, edst := { lo := (.lit 0), hi := (.lit 18) }, eblocks := 1, eanc := (some { lo := (.lit 7), hi := (.lit 25) }), eparents := (some [{ lfam := "LogicData", patch := (.var "rv_database"), logical := (.lit 0), lkind := .z, boundDepth := 0 }]) })))) (.stmt (.decode (.lit 3) (some (.cSyn, { lo := (.lit 0), hi := (.lit 18) }))))) (.stmt (.decode (.lit 3) (some (.cRec, { lo := (.lit 0), hi := (.lit 6) }))))) (.stmt (.split (some { sblk := "LogicDataMerged0", yields := [{ lfam := "LogicData", patch := (.var "rv_database"), logical := (.lit 0), lkind := .z, boundDepth := 0 }] }))))), losses := { mixedAxis := 0, axisErased := 0, outcomeSlot := 0, condMerged := 0, condFlattened := 0, magicSiteErased := 0, ancUnprepared := 0, yPrepUnfreed := 0, prepStateErased := 0, rotDetail := 0, frameP := 0, frameC := 0 }, widths := { syndrome := (.lit 18), physical := (.lit 25), logical := (.lit 0), records := (.lit 6) }, records := [{ source := (.lit 0), register := .c, maybeWritten := false, isOpaque := false, unsupportedEscape := none, binder := none, band := { lo := (.lit 4), hi := (.lit 6) }, depth := 0 }], ports := [], selfRank := none, recursion := none }

artifact_data private noncomputable def nativePlanData25 : Plan := (.node { source := nativePlanData23, target := nativePlanData22, before := nativePlanData21, after := nativePlanData20, serialBefore := 0, serialAfter := 1, losses := nativePlanData0, loopPitch := none, callee := (some nativePlanData24) } [])

artifact_data noncomputable def plans : List (Option String × Plan) := [((some "touch"), nativePlanData19), (none, nativePlanData25)]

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

theorem scoped_artifact_checked : FormalRV.Compile.NativeScopedArtifact.DataCertificate
    (sourceText.getD "") qecText source normalizedSource target plans :=
  ⟨source_text_checked, normalized_source_checked, target_text_checked, port_bounds_checked,
    code_selection_checked, emitted_extraction_checked, recursion_checked, capacity_checked,
    data_capacity_checked⟩

#verify_clean scoped_artifact_checked

artifact_proof_text_def actualSource from "FormalRV/Examples/GlobalCapacity/Captured.qppm"
artifact_checked_text actualTarget from "FormalRV/Examples/GlobalCapacity/Repaired.qec"

theorem source_file_fresh : actualSource = sourceText.getD "" := by rfl

theorem target_file_fresh : actualTarget = qecText := by rfl

theorem data_files_checked : FormalRV.Compile.NativeScopedArtifact.DataCertificate
    actualSource actualTarget source normalizedSource target plans := by
  rw [source_file_fresh, target_file_fresh]
  exact scoped_artifact_checked

#verify_clean source_file_fresh
#verify_clean target_file_fresh
#verify_clean data_files_checked

end FormalRV.Examples.GlobalCapacity.Repaired
