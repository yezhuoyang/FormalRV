import FormalRV.Compile.Artifact.ArtifactRenderChunks
import FormalRV.Compile.Artifact.ArtifactSourceText
import FormalRV.Compile.NativePlan.NativePlanArtifact
import FormalRV.QParamQEC.Syntax

/-!
# Compiler artifact `FormalRV.Examples.ResourceComposition.RepeatedSummary`

Generated from the actual OCaml source and target ASTs.
No compilation rule is replayed here, and loops and calls are not expanded.
The exporter, the source parser and the association of raw text with tree are trusted
boundaries.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

namespace FormalRV.Examples.ResourceComposition.RepeatedSummary

private noncomputable def sourceProgramData0 : FormalRV.QParamPPM.QParamPPMAST := (.prepMagic .tState (.var "i"))

private noncomputable def sourceProgramData1 : FormalRV.QParamPPM.QParamPPMAST := (.forRange "i" (.lit 0) (.var "m") sourceProgramData0)

private noncomputable def sourceProgramData2 : FormalRV.QParamPPM.QParamPPMAST := (.call "reserve" [(.var "m")] (.gen (.var "#i")))

private noncomputable def sourceProgramData3 : FormalRV.QParamPPM.QParamPPMAST := (.prepMagic .tState (.lit 0))

private noncomputable def sourceProgramData4 : FormalRV.QParamPPM.QParamPPMAST := (.app sourceProgramData3 sourceProgramData2)

private noncomputable def sourceProgramData5 : FormalRV.QParamPPM.QParamPPMAST := (.app sourceProgramData2 sourceProgramData4)

private noncomputable def sourceProgramData6 : FormalRV.QParamPPM.QParamPPMAST := (.call "repeat" [(.var "n")] (.gen (.var "#i")))

private noncomputable def targetProgramData0 : FormalRV.QParamQEC.Syntax.Prog := (.call "repeat" [(.var "n"), (.lit 0), (.lit 0), (.lit 0), (.lit 0), (.lit 0), (.var "LogicData"), (.var "LogicalAncilla")])

private noncomputable def targetProgramData1 : FormalRV.QParamQEC.Syntax.Prog := (.stmt (.magic .tState (.lit 1) (some { lo := (.add (.var "i") (.lit 0)), hi := (.add (.var "i") (.lit 1)) })))

private noncomputable def targetProgramData2 : FormalRV.QParamQEC.Syntax.Prog := (.stmt (.alloc .logical { lo := (.add (.var "i") (.lit 0)), hi := (.add (.var "i") (.lit 1)) }))

private noncomputable def targetProgramData3 : FormalRV.QParamQEC.Syntax.Prog := (.seq targetProgramData2 targetProgramData1)

private noncomputable def targetProgramData4 : FormalRV.QParamQEC.Syntax.Prog := (.forRange "i" (.lit 0) (.var "m") targetProgramData3)

private noncomputable def targetProgramData5 : FormalRV.QParamQEC.Syntax.Prog := (.call "reserve" [(.var "m"), (.var "rv_database"), (.lit 0), (.add (.var "m") (.lit 1)), (.lit 0), (.lit 0), (.var "LogicData"), (.var "LogicalAncilla")])

private noncomputable def targetProgramData6 : FormalRV.QParamQEC.Syntax.Prog := (.stmt (.magic .tState (.lit 1) (some { lo := (.var "m"), hi := (.add (.var "m") (.lit 1)) })))

private noncomputable def targetProgramData7 : FormalRV.QParamQEC.Syntax.Prog := (.stmt (.alloc .logical { lo := (.var "m"), hi := (.add (.var "m") (.lit 1)) }))

private noncomputable def targetProgramData8 : FormalRV.QParamQEC.Syntax.Prog := (.seq targetProgramData7 targetProgramData6)

private noncomputable def targetProgramData9 : FormalRV.QParamQEC.Syntax.Prog := (.seq targetProgramData8 targetProgramData5)

private noncomputable def targetProgramData10 : FormalRV.QParamQEC.Syntax.Prog := (.call "reserve" [(.var "m"), (.var "rv_database"), (.lit 0), (.lit 0), (.lit 0), (.lit 0), (.var "LogicData"), (.var "LogicalAncilla")])

private noncomputable def targetProgramData11 : FormalRV.QParamQEC.Syntax.Prog := (.seq targetProgramData10 targetProgramData9)

noncomputable def source : FormalRV.QParamQEC.Syntax.SourceFile :=
  { params := ["n"], gadgets := [{ name := "reserve", params := ["m"], body := sourceProgramData1 }, { name := "repeat", params := ["m"], body := sourceProgramData5 }], progQubits := (some (.lit 1)), progBits := (some (.lit 1)), progBody := (some sourceProgramData6), codeDecl := (some ("surface", 3)), witnessDecl := none, codes := [] }

noncomputable def target : FormalRV.QParamQEC.Syntax.File :=
  { params := ["n"], witness := [], codes := [{ name := "Surface", n := 9, k := 1, d := 3, stabs := [(.uniform .x [1, 2]), (.uniform .x [0, 1, 3, 4]), (.uniform .x [4, 5, 7, 8]), (.uniform .x [6, 7]), (.uniform .z [0, 3]), (.uniform .z [1, 2, 4, 5]), (.uniform .z [3, 4, 6, 7]), (.uniform .z [5, 8])], logX := [(.uniform .x [0, 3, 6])], logZ := [(.uniform .z [0, 1, 2])] }], mergedDecls := [], gadgets := [{ gname := "reserve", gformals := [(.idx "m"), (.idx "rv_database"), (.idx "rv_ancillabase"), (.idx "rv_logicalancillabase"), (.idx "rv_synbase"), (.idx "rv_recbase"), (.fam "Surface" (.lit 1) "LogicData"), (.fam "Surface" (.add (.add (.var "n") (.lit 1)) (.var "n")) "LogicalAncilla")], gbody := targetProgramData4, gtotals := { tBits := (.lit 0), tAnc := (.lit 0), tQubits := (.lit 1) } }, { gname := "repeat", gformals := [(.idx "m"), (.idx "rv_database"), (.idx "rv_ancillabase"), (.idx "rv_logicalancillabase"), (.idx "rv_synbase"), (.idx "rv_recbase"), (.fam "Surface" (.lit 1) "LogicData"), (.fam "Surface" (.add (.add (.var "n") (.lit 1)) (.var "n")) "LogicalAncilla")], gbody := targetProgramData11, gtotals := { tBits := (.lit 0), tAnc := (.lit 0), tQubits := (.lit 1) } }], progFormals := [(.fam "Surface" (.lit 1) "LogicData"), (.fam "Surface" (.add (.add (.var "n") (.lit 1)) (.var "n")) "LogicalAncilla")], progQ := (some (.lit 1)), progC := (some (.lit 1)), progAnc := (some (.lit 0)), body := targetProgramData0, ftotals := { tBits := (.lit 0), tAnc := (.lit 0), tQubits := (.lit 1) } }

artifact_proof_literal_def sourceTextValue := "params n\ncode surface d=3\ngadget reserve(m):\n  for 0 <= i < m:\n    prepare |T> -> ancilla[i]\ngadget repeat(m):\n  reserve(m)\n  prepare |T> -> ancilla[0]\n  reserve(m)\nprogram[q: 1, c: 1]:\n  repeat(n)\n"

noncomputable def sourceText : Option String := some sourceTextValue

artifact_checked_text qecText := "params  n\n\ncodes:\n  Surface [[9,1,3]]:\n    stab    X[1]X[2]\n    stab    X[0]X[1]X[3]X[4]\n    stab    X[4]X[5]X[7]X[8]\n    stab    X[6]X[7]\n    stab    Z[0]Z[3]\n    stab    Z[1]Z[2]Z[4]Z[5]\n    stab    Z[3]Z[4]Z[6]Z[7]\n    stab    Z[5]Z[8]\n    logX[0] X[0]X[3]X[6]\n    logZ[0] Z[0]Z[1]Z[2]\n\ngadget reserve[LogicData: 1, c: 0, ancilla: 0](m, rv_database, rv_ancillabase, rv_logicalancillabase, rv_synbase, rv_recbase, Surface[1] LogicData, Surface[n + 1 + n] LogicalAncilla):\n  for 0 <= i < m:\n    alloc LogicalAncilla[i,i + 1)\n    1 magic |T> -> LogicalAncilla[i,i + 1)\n\ngadget repeat[LogicData: 1, c: 0, ancilla: 0](m, rv_database, rv_ancillabase, rv_logicalancillabase, rv_synbase, rv_recbase, Surface[1] LogicData, Surface[n + 1 + n] LogicalAncilla):\n  reserve(m, rv_database, 0, 0, 0, 0, LogicData, LogicalAncilla)\n  alloc LogicalAncilla[m,m + 1)\n  1 magic |T> -> LogicalAncilla[m,m + 1)\n  reserve(m, rv_database, 0, m + 1, 0, 0, LogicData, LogicalAncilla)\n\nprogram[LogicData: 1, c: 1, ancilla: 0] (Surface[1] LogicData, Surface[n + 1 + n] LogicalAncilla):\n  repeat(n, 0, 0, 0, 0, 0, LogicData, LogicalAncilla)\n\nresource { merges: 0, extracts: 0, decodes: 0, allocs: 2, magic: 2, frames: 0, ppmrots: 0, log_meas: 0, calls: 3, loops: 1, guards: 0, preps: 0 }\n"

end FormalRV.Examples.ResourceComposition.RepeatedSummary

namespace FormalRV.Examples.ResourceComposition.RepeatedSummary

set_option maxRecDepth 100000
set_option maxHeartbeats 8000000
set_option linter.unusedSimpArgs false

open FormalRV.Compile.NativeLoweringPlan

artifact_source_lines_def sourceLines := "params n\ncode surface d=3\ngadget reserve(m):\n  for 0 <= i < m:\n    prepare |T> -> ancilla[i]\ngadget repeat(m):\n  reserve(m)\n  prepare |T> -> ancilla[0]\n  reserve(m)\nprogram[q: 1, c: 1]:\n  repeat(n)\n"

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

private noncomputable def normalizedProgramData0 : FormalRV.QParamPPM.QParamPPMAST := (.prepMagic .tState (.var "i"))

private noncomputable def normalizedProgramData1 : FormalRV.QParamPPM.QParamPPMAST := (.forRange "i" (.lit 0) (.var "m") normalizedProgramData0)

private noncomputable def normalizedProgramData2 : FormalRV.QParamPPM.QParamPPMAST := (.call "reserve" [(.var "m")] (.gen (.var "#i")))

private noncomputable def normalizedProgramData3 : FormalRV.QParamPPM.QParamPPMAST := (.prepMagic .tState (.lit 0))

private noncomputable def normalizedProgramData4 : FormalRV.QParamPPM.QParamPPMAST := (.app normalizedProgramData3 normalizedProgramData2)

private noncomputable def normalizedProgramData5 : FormalRV.QParamPPM.QParamPPMAST := (.app normalizedProgramData2 normalizedProgramData4)

private noncomputable def normalizedProgramData6 : FormalRV.QParamPPM.QParamPPMAST := (.call "repeat" [(.var "n")] (.gen (.var "#i")))

noncomputable def normalizedSource : FormalRV.QParamQEC.Syntax.SourceFile := { params := ["n"], gadgets := [{ name := "reserve", params := ["m"], body := normalizedProgramData1 }, { name := "repeat", params := ["m"], body := normalizedProgramData5 }], progQubits := (some (.lit 1)), progBits := (some (.lit 1)), progBody := (some normalizedProgramData6), codeDecl := (some ("surface", 3)), witnessDecl := none, codes := [] }

-- Exact source linkage. Binder-renaming cases require a future alpha-equivalence certificate.
theorem normalized_source_checked : normalizedSource = source := by rfl

#verify_clean normalized_source_checked

private noncomputable def nativePlanData0 : Losses := { mixedAxis := 0, axisErased := 0, outcomeSlot := 0, condMerged := 0, condFlattened := 0, magicSiteErased := 0, ancUnprepared := 0, yPrepUnfreed := 0, prepStateErased := 0, rotDetail := 0, frameP := 0, frameC := 0 }

private noncomputable def nativePlanData1 : Resources := { syndrome := (.lit 0), physical := (.lit 0), logical := (.var "m"), records := (.lit 0) }

private noncomputable def nativePlanData2 : PortExport := (.uncertain none "escaping loop/branch preparation requires last-iteration or guarded state selection")

private noncomputable def nativePlanData3 : State := { resources := nativePlanData1, recordSlots := [], recordExports := [], ports := [nativePlanData2], binders := [], wireOffset := (.var "rv_database"), depth := 0, blockNext := 0 }

private noncomputable def nativePlanData4 : Resources := { syndrome := (.lit 0), physical := (.lit 0), logical := (.lit 0), records := (.lit 0) }

private noncomputable def nativePlanData5 : State := { resources := nativePlanData4, recordSlots := [], recordExports := [], ports := [], binders := [], wireOffset := (.var "rv_database"), depth := 0, blockNext := 0 }

private noncomputable def nativePlanData6 : FormalRV.QParamQEC.Syntax.Prog := (.stmt (.magic .tState (.lit 1) (some { lo := (.add (.var "i") (.lit 0)), hi := (.add (.var "i") (.lit 1)) })))

private noncomputable def nativePlanData7 : FormalRV.QParamQEC.Syntax.Prog := (.stmt (.alloc .logical { lo := (.add (.var "i") (.lit 0)), hi := (.add (.var "i") (.lit 1)) }))

private noncomputable def nativePlanData8 : FormalRV.QParamQEC.Syntax.Prog := (.seq nativePlanData7 nativePlanData6)

private noncomputable def nativePlanData9 : FormalRV.QParamQEC.Syntax.Prog := (.forRange "i" (.lit 0) (.var "m") nativePlanData8)

private noncomputable def nativePlanData10 : FormalRV.QParamPPM.QParamPPMAST := (.prepMagic .tState (.var "i"))

private noncomputable def nativePlanData11 : FormalRV.QParamPPM.QParamPPMAST := (.forRange "i" (.lit 0) (.var "m") nativePlanData10)

private noncomputable def nativePlanData12 : Resources := { syndrome := (.lit 0), physical := (.lit 0), logical := (.lit 1), records := (.lit 0) }

private noncomputable def nativePlanData13 : PortExport := (.prepared (.var "i") (.lit 0) 1)

private noncomputable def nativePlanData14 : State := { resources := nativePlanData12, recordSlots := [], recordExports := [], ports := [nativePlanData13], binders := [("i", (.lit 0), (.var "m"))], wireOffset := (.var "rv_database"), depth := 1, blockNext := 0 }

private noncomputable def nativePlanData15 : State := { resources := nativePlanData4, recordSlots := [], recordExports := [], ports := [], binders := [("i", (.lit 0), (.var "m"))], wireOffset := (.var "rv_database"), depth := 1, blockNext := 0 }

private noncomputable def nativePlanData16 : FormalRV.QParamQEC.Syntax.Prog := (.stmt (.magic .tState (.lit 1) (some { lo := (.lit 0), hi := (.lit 1) })))

private noncomputable def nativePlanData17 : FormalRV.QParamQEC.Syntax.Prog := (.stmt (.alloc .logical { lo := (.lit 0), hi := (.lit 1) }))

private noncomputable def nativePlanData18 : FormalRV.QParamQEC.Syntax.Prog := (.seq nativePlanData17 nativePlanData16)

private noncomputable def nativePlanData19 : Plan := (.node { source := nativePlanData10, target := nativePlanData18, before := nativePlanData15, after := nativePlanData14, serialBefore := 0, serialAfter := 0, losses := nativePlanData0, loopPitch := none, callee := none } [])

private noncomputable def nativePlanData20 : Plan := (.node { source := nativePlanData11, target := nativePlanData9, before := nativePlanData5, after := nativePlanData3, serialBefore := 0, serialAfter := 0, losses := nativePlanData0, loopPitch := (some { syndrome := (.lit 0), physical := (.lit 0), logical := (.lit 1), records := (.lit 0) }), callee := none } [nativePlanData19])

private noncomputable def nativePlanData21 : Resources := { syndrome := (.lit 0), physical := (.lit 0), logical := (.add (.add (.var "m") (.lit 1)) (.var "m")), records := (.lit 0) }

private noncomputable def nativePlanData22 : PortExport := (.prepared (.lit 0) (.var "m") 0)

private noncomputable def nativePlanData23 : State := { resources := nativePlanData21, recordSlots := [], recordExports := [], ports := [nativePlanData2, nativePlanData22, nativePlanData2], binders := [], wireOffset := (.var "rv_database"), depth := 0, blockNext := 0 }

private noncomputable def nativePlanData24 : FormalRV.QParamQEC.Syntax.Prog := (.call "reserve" [(.var "m"), (.var "rv_database"), (.lit 0), (.add (.var "m") (.lit 1)), (.lit 0), (.lit 0), (.var "LogicData"), (.var "LogicalAncilla")])

private noncomputable def nativePlanData25 : FormalRV.QParamQEC.Syntax.Prog := (.stmt (.magic .tState (.lit 1) (some { lo := (.var "m"), hi := (.add (.var "m") (.lit 1)) })))

private noncomputable def nativePlanData26 : FormalRV.QParamQEC.Syntax.Prog := (.stmt (.alloc .logical { lo := (.var "m"), hi := (.add (.var "m") (.lit 1)) }))

private noncomputable def nativePlanData27 : FormalRV.QParamQEC.Syntax.Prog := (.seq nativePlanData26 nativePlanData25)

private noncomputable def nativePlanData28 : FormalRV.QParamQEC.Syntax.Prog := (.seq nativePlanData27 nativePlanData24)

private noncomputable def nativePlanData29 : FormalRV.QParamQEC.Syntax.Prog := (.call "reserve" [(.var "m"), (.var "rv_database"), (.lit 0), (.lit 0), (.lit 0), (.lit 0), (.var "LogicData"), (.var "LogicalAncilla")])

private noncomputable def nativePlanData30 : FormalRV.QParamQEC.Syntax.Prog := (.seq nativePlanData29 nativePlanData28)

private noncomputable def nativePlanData31 : FormalRV.QParamPPM.QParamPPMAST := (.call "reserve" [(.var "m")] (.gen (.var "#i")))

private noncomputable def nativePlanData32 : FormalRV.QParamPPM.QParamPPMAST := (.prepMagic .tState (.lit 0))

private noncomputable def nativePlanData33 : FormalRV.QParamPPM.QParamPPMAST := (.app nativePlanData32 nativePlanData31)

private noncomputable def nativePlanData34 : FormalRV.QParamPPM.QParamPPMAST := (.app nativePlanData31 nativePlanData33)

private noncomputable def nativePlanData35 : Callee := { name := "reserve", formals := ["m", "rv_database", "rv_ancillabase", "rv_logicalancillabase", "rv_synbase", "rv_recbase", "LogicData", "LogicalAncilla"], body := nativePlanData9, losses := { mixedAxis := 0, axisErased := 0, outcomeSlot := 0, condMerged := 0, condFlattened := 0, magicSiteErased := 0, ancUnprepared := 0, yPrepUnfreed := 0, prepStateErased := 0, rotDetail := 0, frameP := 0, frameC := 0 }, widths := nativePlanData1, records := [], ports := [nativePlanData2], selfRank := none, recursion := none }

private noncomputable def nativePlanData36 : Plan := (.node { source := nativePlanData31, target := nativePlanData29, before := nativePlanData5, after := nativePlanData3, serialBefore := 0, serialAfter := 1, losses := nativePlanData0, loopPitch := none, callee := (some nativePlanData35) } [])

private noncomputable def nativePlanData37 : Resources := { syndrome := (.lit 0), physical := (.lit 0), logical := (.add (.var "m") (.lit 1)), records := (.lit 0) }

private noncomputable def nativePlanData38 : State := { resources := nativePlanData37, recordSlots := [], recordExports := [], ports := [nativePlanData22, nativePlanData2], binders := [], wireOffset := (.var "rv_database"), depth := 0, blockNext := 0 }

private noncomputable def nativePlanData39 : Plan := (.node { source := nativePlanData32, target := nativePlanData27, before := nativePlanData3, after := nativePlanData38, serialBefore := 1, serialAfter := 1, losses := nativePlanData0, loopPitch := none, callee := none } [])

private noncomputable def nativePlanData40 : Plan := (.node { source := nativePlanData31, target := nativePlanData24, before := nativePlanData38, after := nativePlanData23, serialBefore := 1, serialAfter := 2, losses := nativePlanData0, loopPitch := none, callee := (some nativePlanData35) } [])

private noncomputable def nativePlanData41 : Plan := (.node { source := nativePlanData33, target := nativePlanData28, before := nativePlanData3, after := nativePlanData23, serialBefore := 1, serialAfter := 2, losses := nativePlanData0, loopPitch := none, callee := none } [nativePlanData39, nativePlanData40])

private noncomputable def nativePlanData42 : Plan := (.node { source := nativePlanData34, target := nativePlanData30, before := nativePlanData5, after := nativePlanData23, serialBefore := 0, serialAfter := 2, losses := nativePlanData0, loopPitch := none, callee := none } [nativePlanData36, nativePlanData41])

private noncomputable def nativePlanData43 : Resources := { syndrome := (.lit 0), physical := (.lit 0), logical := (.add (.add (.var "n") (.lit 1)) (.var "n")), records := (.lit 0) }

private noncomputable def nativePlanData44 : PortExport := (.prepared (.lit 0) (.var "n") 0)

private noncomputable def nativePlanData45 : State := { resources := nativePlanData43, recordSlots := [], recordExports := [], ports := [nativePlanData2, nativePlanData44, nativePlanData2], binders := [], wireOffset := (.lit 0), depth := 0, blockNext := 0 }

private noncomputable def nativePlanData46 : State := { resources := nativePlanData4, recordSlots := [], recordExports := [], ports := [], binders := [], wireOffset := (.lit 0), depth := 0, blockNext := 0 }

private noncomputable def nativePlanData47 : FormalRV.QParamQEC.Syntax.Prog := (.call "repeat" [(.var "n"), (.lit 0), (.lit 0), (.lit 0), (.lit 0), (.lit 0), (.var "LogicData"), (.var "LogicalAncilla")])

private noncomputable def nativePlanData48 : FormalRV.QParamPPM.QParamPPMAST := (.call "repeat" [(.var "n")] (.gen (.var "#i")))

private noncomputable def nativePlanData49 : Callee := { name := "repeat", formals := ["m", "rv_database", "rv_ancillabase", "rv_logicalancillabase", "rv_synbase", "rv_recbase", "LogicData", "LogicalAncilla"], body := nativePlanData30, losses := { mixedAxis := 0, axisErased := 0, outcomeSlot := 0, condMerged := 0, condFlattened := 0, magicSiteErased := 0, ancUnprepared := 0, yPrepUnfreed := 0, prepStateErased := 0, rotDetail := 0, frameP := 0, frameC := 0 }, widths := nativePlanData21, records := [], ports := [nativePlanData2, nativePlanData22, nativePlanData2], selfRank := none, recursion := none }

private noncomputable def nativePlanData50 : Plan := (.node { source := nativePlanData48, target := nativePlanData47, before := nativePlanData46, after := nativePlanData45, serialBefore := 0, serialAfter := 1, losses := nativePlanData0, loopPitch := none, callee := (some nativePlanData49) } [])

noncomputable def plans : List (Option String × Plan) := [((some "reserve"), nativePlanData20), ((some "repeat"), nativePlanData42), (none, nativePlanData50)]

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

artifact_proof_text_def actualSource from "compiler/test/fixtures/translation/RepeatedSummaryBounds.qppm"
artifact_line_text_def actualTarget from "FormalRV/Examples/ResourceComposition/RepeatedSummary.qec"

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

end FormalRV.Examples.ResourceComposition.RepeatedSummary
