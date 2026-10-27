import FormalRV.Compile.NativePlan.QecCallRecords
import FormalRV.Compile.Artifact.ArtifactText

/-!
# Exported QEC target of the call-records example

This module holds, as data, the QEC `target` file of the call-records example (a merged measurement
whose record the gadget `futureRead` reads later) and its `scratchIndices`, as exported by
`compiler/test/r2_record_reservation.ml`.
-/

namespace FormalRV.Examples.CallRecords

def target : FormalRV.QParamQEC.Syntax.File :=
  { params := [], witness := [], codes := [{ name := "RecordProbe", n := 1, k := 1, d := 1, stabs := [], logX := [(.uniform .x [0])], logZ := [(.uniform .z [0])] }], mergedDecls := [("merged1", "RecordProbe", 1)], gadgets := [{ gname := "futureRead", gformals := [(.fam "RecordProbe" (.lit 1) "LogicData")], gbody := (.stmt (.condFrame [(.bits .cRec { lo := (.lit 2), hi := (.lit 3) } 0)] [{ lfam := "LogicData", patch := (.lit 0), logical := (.lit 0), lkind := .z, boundDepth := 0 }])), gtotals := { tBits := (.lit 3), tAnc := (.lit 0), tQubits := (.lit 1) } }], progFormals := [(.fam "RecordProbe" (.lit 1) "LogicData"), (.fam "RecordProbe" (.lit 0) "LogicalAncilla")], progQ := (some (.lit 1)), progC := (some (.lit 3)), progAnc := (some (.lit 3)), body := (.seq (.seq (.seq (.seq (.stmt (.alloc .phys { lo := (.lit 0), hi := (.lit 1) })) (.stmt (.prepPlus { lo := (.lit 0), hi := (.lit 1) }))) (.stmt (.alloc .phys { lo := (.lit 1), hi := (.lit 3) }))) (.seq (.seq (.seq (.seq (.stmt (.mergeOp [{ lfam := "LogicData", patch := (.lit 0), logical := (.lit 0), lkind := .z, boundDepth := 0 }] (some { mty := "merged1", mname := "LogicDataMerged0", manc := { lo := (.lit 0), hi := (.lit 1) }, mcheckAnc := { lo := (.lit 1), hi := (.lit 3) }, mout := { lo := (.lit 0), hi := (.lit 2) }, mcommuting := true }))) (.stmt (.extract (.lit 1) (some { eblk := { fam := "LogicDataMerged0", blk := (.lit 0), log := (.lit 0) }, edst := { lo := (.lit 0), hi := (.lit 0) }, eblocks := 1, eanc := (some { lo := (.lit 3), hi := (.lit 3) }), eparents := (some [{ lfam := "LogicData", patch := (.lit 0), logical := (.lit 0), lkind := .z, boundDepth := 0 }]) })))) (.stmt (.decode (.lit 1) (some (.cSyn, { lo := (.lit 0), hi := (.lit 0) }))))) (.stmt (.decode (.lit 1) (some (.cRec, { lo := (.lit 0), hi := (.lit 2) }))))) (.stmt (.split (some { sblk := "LogicDataMerged0", yields := [{ lfam := "LogicData", patch := (.lit 0), logical := (.lit 0), lkind := .z, boundDepth := 0 }] }))))) (.call "futureRead" [(.var "LogicData")])), ftotals := { tBits := (.lit 2), tAnc := (.lit 3), tQubits := (.lit 1) } }

def scratchIndices : List Nat := [3]

end FormalRV.Examples.CallRecords
