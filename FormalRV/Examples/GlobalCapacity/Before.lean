import FormalRV.Compile.Admission.QecGlobalCapacity

/-!
# QEC file with a captured scalar formal

This module holds, as data, the QEC file `captured` exported by `compiler/test/export/global_capacity.ml`, in
which the R1 capture bug changes only the unused scalar formal; all other fields coincide.
-/

namespace FormalRV.Examples.GlobalCapacity.Before

-- The actual R1 bug changes only the unused scalar formal; all other fields coincide.
def captured : FormalRV.QParamQEC.Syntax.File :=
  { params := ["n"], witness := [("n", 3)], codes := [{ name := "Steane", n := 7, k := 1, d := 3, stabs := [(.uniform .x [3, 4, 5, 6]), (.uniform .x [1, 2, 5, 6]), (.uniform .x [0, 2, 4, 6]), (.uniform .z [3, 4, 5, 6]), (.uniform .z [1, 2, 5, 6]), (.uniform .z [0, 2, 4, 6])], logX := [(.uniform .x [0, 1, 2])], logZ := [(.uniform .z [0, 1, 2])] }], mergedDecls := [("merged1", "Steane", 1)], gadgets := [{ gname := "touch", gformals := [(.idx "n"), (.idx "rv_database"), (.idx "rv_ancillabase"), (.idx "rv_logicalancillabase"), (.idx "rv_synbase"), (.idx "rv_recbase"), (.fam "Steane" (.var "n") "LogicData"), (.fam "Steane" (.lit 0) "LogicalAncilla")], gbody := (.seq (.seq (.seq (.stmt (.alloc .phys { lo := (.lit 0), hi := (.lit 1) })) (.stmt (.prepPlus { lo := (.lit 0), hi := (.lit 1) }))) (.stmt (.alloc .phys { lo := (.lit 1), hi := (.lit 7) }))) (.seq (.seq (.seq (.seq (.stmt (.mergeOp [{ lfam := "LogicData", patch := (.var "rv_database"), logical := (.lit 0), lkind := .z, boundDepth := 0 }] (some { mty := "merged1", mname := "LogicDataMerged0", manc := { lo := (.lit 0), hi := (.lit 1) }, mcheckAnc := { lo := (.lit 1), hi := (.lit 7) }, mout := { lo := (.lit 0), hi := (.lit 6) }, mcommuting := true }))) (.stmt (.extract (.lit 3) (some { eblk := { fam := "LogicDataMerged0", blk := (.lit 0), log := (.lit 0) }, edst := { lo := (.lit 0), hi := (.lit 18) }, eblocks := 1, eanc := (some { lo := (.lit 7), hi := (.lit 25) }), eparents := (some [{ lfam := "LogicData", patch := (.var "rv_database"), logical := (.lit 0), lkind := .z, boundDepth := 0 }]) })))) (.stmt (.decode (.lit 3) (some (.cSyn, { lo := (.lit 0), hi := (.lit 18) }))))) (.stmt (.decode (.lit 3) (some (.cRec, { lo := (.lit 0), hi := (.lit 6) }))))) (.stmt (.split (some { sblk := "LogicDataMerged0", yields := [{ lfam := "LogicData", patch := (.var "rv_database"), logical := (.lit 0), lkind := .z, boundDepth := 0 }] }))))), gtotals := { tBits := (.lit 18), tAnc := (.lit 25), tQubits := (.var "n") } }], progFormals := [(.fam "Steane" (.var "n") "LogicData"), (.fam "Steane" (.lit 0) "LogicalAncilla")], progQ := (some (.var "n")), progC := (some (.lit 18)), progAnc := (some (.lit 25)), body := (.call "touch" [(.lit 0), (.lit 0), (.lit 0), (.lit 0), (.lit 0), (.lit 0), (.var "LogicData"), (.var "LogicalAncilla")]), ftotals := { tBits := (.lit 18), tAnc := (.lit 25), tQubits := (.var "n") } }

end FormalRV.Examples.GlobalCapacity.Before
