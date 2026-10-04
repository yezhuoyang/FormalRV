import FormalRV.Compile.NativePlanArtifact
import FormalRV.QParamQEC.Syntax

/- Generated from the actual OCaml source and target ASTs.
No compilation rule is replayed here, and loops/calls are not expanded.
The exporter, source parser, and raw-text/tree association are trusted boundaries. -/

namespace FormalRV.Examples.GlobalCapacity.Renamed

def source : FormalRV.QParamQEC.Syntax.SourceFile :=
  { params := ["n"], gadgets := [{ name := "touch", params := ["d"], body := (.measP [{ qubit := (.lit 0), kind := .z, reg := .q }] { idx := (.lit 0), reg := .c }) }], progQubits := (some (.var "n")), progBits := (some (.lit 1)), progBody := (some (.call "touch" [(.lit 0)] (.gen (.var "#i")))), codeDecl := (some ("steane", 3)), witnessDecl := (some [("n", 3)]), codes := [] }

def target : FormalRV.QParamQEC.Syntax.File :=
  { params := ["n"], witness := [("n", 3)], codes := [{ name := "Steane", n := 7, k := 1, d := 3, stabs := [(.uniform .x [3, 4, 5, 6]), (.uniform .x [1, 2, 5, 6]), (.uniform .x [0, 2, 4, 6]), (.uniform .z [3, 4, 5, 6]), (.uniform .z [1, 2, 5, 6]), (.uniform .z [0, 2, 4, 6])], logX := [(.uniform .x [0, 1, 2])], logZ := [(.uniform .z [0, 1, 2])] }], mergedDecls := [("merged1", "Steane", 1)], gadgets := [{ gname := "touch", gformals := [(.idx "d"), (.idx "rv_database"), (.idx "rv_ancillabase"), (.idx "rv_logicalancillabase"), (.idx "rv_synbase"), (.idx "rv_recbase"), (.fam "Steane" (.var "n") "LogicData"), (.fam "Steane" (.lit 0) "LogicalAncilla")], gbody := (.seq (.seq (.seq (.stmt (.alloc .phys { lo := (.lit 0), hi := (.lit 1) })) (.stmt (.prepPlus { lo := (.lit 0), hi := (.lit 1) }))) (.stmt (.alloc .phys { lo := (.lit 1), hi := (.lit 7) }))) (.seq (.seq (.seq (.seq (.stmt (.mergeOp [{ lfam := "LogicData", patch := (.var "rv_database"), logical := (.lit 0), lkind := .z, boundDepth := 0 }] (some { mty := "merged1", mname := "LogicDataMerged0", manc := { lo := (.lit 0), hi := (.lit 1) }, mcheckAnc := { lo := (.lit 1), hi := (.lit 7) }, mout := { lo := (.lit 0), hi := (.lit 6) }, mcommuting := true }))) (.stmt (.extract (.lit 3) (some { eblk := { fam := "LogicDataMerged0", blk := (.lit 0), log := (.lit 0) }, edst := { lo := (.lit 0), hi := (.lit 18) }, eblocks := 1, eanc := (some { lo := (.lit 7), hi := (.lit 25) }), eparents := (some [{ lfam := "LogicData", patch := (.var "rv_database"), logical := (.lit 0), lkind := .z, boundDepth := 0 }]) })))) (.stmt (.decode (.lit 3) (some (.cSyn, { lo := (.lit 0), hi := (.lit 18) }))))) (.stmt (.decode (.lit 3) (some (.cRec, { lo := (.lit 0), hi := (.lit 6) }))))) (.stmt (.split (some { sblk := "LogicDataMerged0", yields := [{ lfam := "LogicData", patch := (.var "rv_database"), logical := (.lit 0), lkind := .z, boundDepth := 0 }] }))))), gtotals := { tBits := (.lit 18), tAnc := (.lit 25), tQubits := (.var "n") } }], progFormals := [(.fam "Steane" (.var "n") "LogicData"), (.fam "Steane" (.lit 0) "LogicalAncilla")], progQ := (some (.var "n")), progC := (some (.lit 18)), progAnc := (some (.lit 25)), body := (.call "touch" [(.lit 0), (.lit 0), (.lit 0), (.lit 0), (.lit 0), (.lit 0), (.var "LogicData"), (.var "LogicalAncilla")]), ftotals := { tBits := (.lit 18), tAnc := (.lit 25), tQubits := (.var "n") } }

def sourceText : Option String :=
  (some (String.ofList [Char.ofNat 112, Char.ofNat 97, Char.ofNat 114, Char.ofNat 97, Char.ofNat 109, Char.ofNat 115, Char.ofNat 32, Char.ofNat 110, Char.ofNat 10, Char.ofNat 119, Char.ofNat 105, Char.ofNat 116, Char.ofNat 110, Char.ofNat 101, Char.ofNat 115, Char.ofNat 115, Char.ofNat 32, Char.ofNat 110, Char.ofNat 61, Char.ofNat 51, Char.ofNat 10, Char.ofNat 99, Char.ofNat 111, Char.ofNat 100, Char.ofNat 101, Char.ofNat 32, Char.ofNat 115, Char.ofNat 116, Char.ofNat 101, Char.ofNat 97, Char.ofNat 110, Char.ofNat 101, Char.ofNat 10, Char.ofNat 10, Char.ofNat 103, Char.ofNat 97, Char.ofNat 100, Char.ofNat 103, Char.ofNat 101, Char.ofNat 116, Char.ofNat 32, Char.ofNat 116, Char.ofNat 111, Char.ofNat 117, Char.ofNat 99, Char.ofNat 104, Char.ofNat 40, Char.ofNat 100, Char.ofNat 41, Char.ofNat 58, Char.ofNat 10, Char.ofNat 32, Char.ofNat 32, Char.ofNat 109, Char.ofNat 101, Char.ofNat 97, Char.ofNat 115, Char.ofNat 117, Char.ofNat 114, Char.ofNat 101, Char.ofNat 32, Char.ofNat 90, Char.ofNat 32, Char.ofNat 100, Char.ofNat 97, Char.ofNat 116, Char.ofNat 97, Char.ofNat 91, Char.ofNat 48, Char.ofNat 93, Char.ofNat 32, Char.ofNat 45, Char.ofNat 62, Char.ofNat 32, Char.ofNat 99, Char.ofNat 91, Char.ofNat 48, Char.ofNat 93, Char.ofNat 10, Char.ofNat 10, Char.ofNat 112, Char.ofNat 114, Char.ofNat 111, Char.ofNat 103, Char.ofNat 114, Char.ofNat 97, Char.ofNat 109, Char.ofNat 91, Char.ofNat 113, Char.ofNat 58, Char.ofNat 32, Char.ofNat 110, Char.ofNat 44, Char.ofNat 32, Char.ofNat 99, Char.ofNat 58, Char.ofNat 32, Char.ofNat 49, Char.ofNat 93, Char.ofNat 58, Char.ofNat 10, Char.ofNat 32, Char.ofNat 32, Char.ofNat 116, Char.ofNat 111, Char.ofNat 117, Char.ofNat 99, Char.ofNat 104, Char.ofNat 40, Char.ofNat 48, Char.ofNat 41, Char.ofNat 10]))

def qecText : String :=
  (String.ofList [Char.ofNat 112, Char.ofNat 97, Char.ofNat 114, Char.ofNat 97, Char.ofNat 109, Char.ofNat 115, Char.ofNat 32, Char.ofNat 32, Char.ofNat 110, Char.ofNat 10, Char.ofNat 119, Char.ofNat 105, Char.ofNat 116, Char.ofNat 110, Char.ofNat 101, Char.ofNat 115, Char.ofNat 115, Char.ofNat 32, Char.ofNat 110, Char.ofNat 61, Char.ofNat 51, Char.ofNat 10, Char.ofNat 10, Char.ofNat 99, Char.ofNat 111, Char.ofNat 100, Char.ofNat 101, Char.ofNat 115, Char.ofNat 58, Char.ofNat 10, Char.ofNat 32, Char.ofNat 32, Char.ofNat 83, Char.ofNat 116, Char.ofNat 101, Char.ofNat 97, Char.ofNat 110, Char.ofNat 101, Char.ofNat 32, Char.ofNat 91, Char.ofNat 91, Char.ofNat 55, Char.ofNat 44, Char.ofNat 49, Char.ofNat 44, Char.ofNat 51, Char.ofNat 93, Char.ofNat 93, Char.ofNat 58, Char.ofNat 10, Char.ofNat 32, Char.ofNat 32, Char.ofNat 32, Char.ofNat 32, Char.ofNat 115, Char.ofNat 116, Char.ofNat 97, Char.ofNat 98, Char.ofNat 32, Char.ofNat 32, Char.ofNat 32, Char.ofNat 32, Char.ofNat 88, Char.ofNat 91, Char.ofNat 51, Char.ofNat 93, Char.ofNat 88, Char.ofNat 91, Char.ofNat 52, Char.ofNat 93, Char.ofNat 88, Char.ofNat 91, Char.ofNat 53, Char.ofNat 93, Char.ofNat 88, Char.ofNat 91, Char.ofNat 54, Char.ofNat 93, Char.ofNat 10, Char.ofNat 32, Char.ofNat 32, Char.ofNat 32, Char.ofNat 32, Char.ofNat 115, Char.ofNat 116, Char.ofNat 97, Char.ofNat 98, Char.ofNat 32, Char.ofNat 32, Char.ofNat 32, Char.ofNat 32, Char.ofNat 88, Char.ofNat 91, Char.ofNat 49, Char.ofNat 93, Char.ofNat 88, Char.ofNat 91, Char.ofNat 50, Char.ofNat 93, Char.ofNat 88, Char.ofNat 91, Char.ofNat 53, Char.ofNat 93, Char.ofNat 88, Char.ofNat 91, Char.ofNat 54, Char.ofNat 93, Char.ofNat 10, Char.ofNat 32, Char.ofNat 32, Char.ofNat 32, Char.ofNat 32, Char.ofNat 115, Char.ofNat 116, Char.ofNat 97, Char.ofNat 98, Char.ofNat 32, Char.ofNat 32, Char.ofNat 32, Char.ofNat 32, Char.ofNat 88, Char.ofNat 91, Char.ofNat 48, Char.ofNat 93, Char.ofNat 88, Char.ofNat 91, Char.ofNat 50, Char.ofNat 93, Char.ofNat 88, Char.ofNat 91, Char.ofNat 52, Char.ofNat 93, Char.ofNat 88, Char.ofNat 91, Char.ofNat 54, Char.ofNat 93, Char.ofNat 10, Char.ofNat 32, Char.ofNat 32, Char.ofNat 32, Char.ofNat 32, Char.ofNat 115, Char.ofNat 116, Char.ofNat 97, Char.ofNat 98, Char.ofNat 32, Char.ofNat 32, Char.ofNat 32, Char.ofNat 32, Char.ofNat 90, Char.ofNat 91, Char.ofNat 51, Char.ofNat 93, Char.ofNat 90, Char.ofNat 91, Char.ofNat 52, Char.ofNat 93, Char.ofNat 90, Char.ofNat 91, Char.ofNat 53, Char.ofNat 93, Char.ofNat 90, Char.ofNat 91, Char.ofNat 54, Char.ofNat 93, Char.ofNat 10, Char.ofNat 32, Char.ofNat 32, Char.ofNat 32, Char.ofNat 32, Char.ofNat 115, Char.ofNat 116, Char.ofNat 97, Char.ofNat 98, Char.ofNat 32, Char.ofNat 32, Char.ofNat 32, Char.ofNat 32, Char.ofNat 90, Char.ofNat 91, Char.ofNat 49, Char.ofNat 93, Char.ofNat 90, Char.ofNat 91, Char.ofNat 50, Char.ofNat 93, Char.ofNat 90, Char.ofNat 91, Char.ofNat 53, Char.ofNat 93, Char.ofNat 90, Char.ofNat 91, Char.ofNat 54, Char.ofNat 93, Char.ofNat 10, Char.ofNat 32, Char.ofNat 32, Char.ofNat 32, Char.ofNat 32, Char.ofNat 115, Char.ofNat 116, Char.ofNat 97, Char.ofNat 98, Char.ofNat 32, Char.ofNat 32, Char.ofNat 32, Char.ofNat 32, Char.ofNat 90, Char.ofNat 91, Char.ofNat 48, Char.ofNat 93, Char.ofNat 90, Char.ofNat 91, Char.ofNat 50, Char.ofNat 93, Char.ofNat 90, Char.ofNat 91, Char.ofNat 52, Char.ofNat 93, Char.ofNat 90, Char.ofNat 91, Char.ofNat 54, Char.ofNat 93, Char.ofNat 10, Char.ofNat 32, Char.ofNat 32, Char.ofNat 32, Char.ofNat 32, Char.ofNat 108, Char.ofNat 111, Char.ofNat 103, Char.ofNat 88, Char.ofNat 91, Char.ofNat 48, Char.ofNat 93, Char.ofNat 32, Char.ofNat 88, Char.ofNat 91, Char.ofNat 48, Char.ofNat 93, Char.ofNat 88, Char.ofNat 91, Char.ofNat 49, Char.ofNat 93, Char.ofNat 88, Char.ofNat 91, Char.ofNat 50, Char.ofNat 93, Char.ofNat 10, Char.ofNat 32, Char.ofNat 32, Char.ofNat 32, Char.ofNat 32, Char.ofNat 108, Char.ofNat 111, Char.ofNat 103, Char.ofNat 90, Char.ofNat 91, Char.ofNat 48, Char.ofNat 93, Char.ofNat 32, Char.ofNat 90, Char.ofNat 91, Char.ofNat 48, Char.ofNat 93, Char.ofNat 90, Char.ofNat 91, Char.ofNat 49, Char.ofNat 93, Char.ofNat 90, Char.ofNat 91, Char.ofNat 50, Char.ofNat 93, Char.ofNat 10, Char.ofNat 32, Char.ofNat 32, Char.ofNat 109, Char.ofNat 101, Char.ofNat 114, Char.ofNat 103, Char.ofNat 101, Char.ofNat 100, Char.ofNat 49, Char.ofNat 32, Char.ofNat 61, Char.ofNat 32, Char.ofNat 99, Char.ofNat 97, Char.ofNat 110, Char.ofNat 111, Char.ofNat 110, Char.ofNat 105, Char.ofNat 99, Char.ofNat 97, Char.ofNat 108, Char.ofNat 95, Char.ofNat 112, Char.ofNat 114, Char.ofNat 111, Char.ofNat 100, Char.ofNat 117, Char.ofNat 99, Char.ofNat 116, Char.ofNat 32, Char.ofNat 98, Char.ofNat 97, Char.ofNat 115, Char.ofNat 101, Char.ofNat 61, Char.ofNat 83, Char.ofNat 116, Char.ofNat 101, Char.ofNat 97, Char.ofNat 110, Char.ofNat 101, Char.ofNat 32, Char.ofNat 102, Char.ofNat 97, Char.ofNat 99, Char.ofNat 116, Char.ofNat 111, Char.ofNat 114, Char.ofNat 115, Char.ofNat 61, Char.ofNat 49, Char.ofNat 32, Char.ofNat 114, Char.ofNat 101, Char.ofNat 113, Char.ofNat 117, Char.ofNat 105, Char.ofNat 114, Char.ofNat 101, Char.ofNat 115, Char.ofNat 61, Char.ofNat 99, Char.ofNat 111, Char.ofNat 109, Char.ofNat 109, Char.ofNat 117, Char.ofNat 116, Char.ofNat 105, Char.ofNat 110, Char.ofNat 103, Char.ofNat 95, Char.ofNat 102, Char.ofNat 97, Char.ofNat 99, Char.ofNat 116, Char.ofNat 111, Char.ofNat 114, Char.ofNat 115, Char.ofNat 40, Char.ofNat 80, Char.ofNat 41, Char.ofNat 32, Char.ofNat 98, Char.ofNat 108, Char.ofNat 111, Char.ofNat 99, Char.ofNat 107, Char.ofNat 115, Char.ofNat 61, Char.ofNat 100, Char.ofNat 105, Char.ofNat 115, Char.ofNat 116, Char.ofNat 105, Char.ofNat 110, Char.ofNat 99, Char.ofNat 116, Char.ofNat 40, Char.ofNat 102, Char.ofNat 97, Char.ofNat 109, Char.ofNat 105, Char.ofNat 108, Char.ofNat 121, Char.ofNat 44, Char.ofNat 98, Char.ofNat 108, Char.ofNat 111, Char.ofNat 99, Char.ofNat 107, Char.ofNat 41, Char.ofNat 32, Char.ofNat 110, Char.ofNat 61, Char.ofNat 115, Char.ofNat 117, Char.ofNat 109, Char.ofNat 40, Char.ofNat 110, Char.ofNat 41, Char.ofNat 43, Char.ofNat 49, Char.ofNat 32, Char.ofNat 107, Char.ofNat 61, Char.ofNat 115, Char.ofNat 117, Char.ofNat 109, Char.ofNat 40, Char.ofNat 107, Char.ofNat 41, Char.ofNat 45, Char.ofNat 114, Char.ofNat 97, Char.ofNat 110, Char.ofNat 107, Char.ofNat 40, Char.ofNat 80, Char.ofNat 95, Char.ofNat 109, Char.ofNat 111, Char.ofNat 100, Char.ofNat 95, Char.ofNat 98, Char.ofNat 97, Char.ofNat 115, Char.ofNat 101, Char.ofNat 95, Char.ofNat 99, Char.ofNat 104, Char.ofNat 101, Char.ofNat 99, Char.ofNat 107, Char.ofNat 115, Char.ofNat 41, Char.ofNat 32, Char.ofNat 100, Char.ofNat 105, Char.ofNat 115, Char.ofNat 116, Char.ofNat 97, Char.ofNat 110, Char.ofNat 99, Char.ofNat 101, Char.ofNat 61, Char.ofNat 117, Char.ofNat 110, Char.ofNat 99, Char.ofNat 108, Char.ofNat 97, Char.ofNat 105, Char.ofNat 109, Char.ofNat 101, Char.ofNat 100, Char.ofNat 32, Char.ofNat 97, Char.ofNat 110, Char.ofNat 99, Char.ofNat 105, Char.ofNat 108, Char.ofNat 108, Char.ofNat 97, Char.ofNat 115, Char.ofNat 61, Char.ofNat 49, Char.ofNat 32, Char.ofNat 99, Char.ofNat 104, Char.ofNat 101, Char.ofNat 99, Char.ofNat 107, Char.ofNat 115, Char.ofNat 61, Char.ofNat 40, Char.ofNat 98, Char.ofNat 97, Char.ofNat 115, Char.ofNat 101, Char.ofNat 95, Char.ofNat 99, Char.ofNat 104, Char.ofNat 101, Char.ofNat 99, Char.ofNat 107, Char.ofNat 115, Char.ofNat 44, Char.ofNat 80, Char.ofNat 42, Char.ofNat 88, Char.ofNat 91, Char.ofNat 97, Char.ofNat 93, Char.ofNat 44, Char.ofNat 88, Char.ofNat 91, Char.ofNat 97, Char.ofNat 93, Char.ofNat 41, Char.ofNat 32, Char.ofNat 99, Char.ofNat 104, Char.ofNat 101, Char.ofNat 99, Char.ofNat 107, Char.ofNat 95, Char.ofNat 115, Char.ofNat 105, Char.ofNat 103, Char.ofNat 110, Char.ofNat 115, Char.ofNat 61, Char.ofNat 100, Char.ofNat 101, Char.ofNat 99, Char.ofNat 111, Char.ofNat 100, Char.ofNat 101, Char.ofNat 100, Char.ofNat 95, Char.ofNat 111, Char.ofNat 117, Char.ofNat 116, Char.ofNat 99, Char.ofNat 111, Char.ofNat 109, Char.ofNat 101, Char.ofNat 115, Char.ofNat 32, Char.ofNat 99, Char.ofNat 104, Char.ofNat 101, Char.ofNat 99, Char.ofNat 107, Char.ofNat 95, Char.ofNat 115, Char.ofNat 99, Char.ofNat 111, Char.ofNat 112, Char.ofNat 101, Char.ofNat 61, Char.ofNat 40, Char.ofNat 80, Char.ofNat 42, Char.ofNat 88, Char.ofNat 91, Char.ofNat 97, Char.ofNat 93, Char.ofNat 44, Char.ofNat 88, Char.ofNat 91, Char.ofNat 97, Char.ofNat 93, Char.ofNat 41, Char.ofNat 32, Char.ofNat 99, Char.ofNat 104, Char.ofNat 101, Char.ofNat 99, Char.ofNat 107, Char.ofNat 95, Char.ofNat 112, Char.ofNat 114, Char.ofNat 101, Char.ofNat 112, Char.ofNat 97, Char.ofNat 114, Char.ofNat 101, Char.ofNat 61, Char.ofNat 124, Char.ofNat 43, Char.ofNat 62, Char.ofNat 32, Char.ofNat 99, Char.ofNat 104, Char.ofNat 101, Char.ofNat 99, Char.ofNat 107, Char.ofNat 95, Char.ofNat 114, Char.ofNat 101, Char.ofNat 97, Char.ofNat 100, Char.ofNat 61, Char.ofNat 88, Char.ofNat 32, Char.ofNat 115, Char.ofNat 112, Char.ofNat 108, Char.ofNat 105, Char.ofNat 116, Char.ofNat 61, Char.ofNat 90, Char.ofNat 10, Char.ofNat 10, Char.ofNat 103, Char.ofNat 97, Char.ofNat 100, Char.ofNat 103, Char.ofNat 101, Char.ofNat 116, Char.ofNat 32, Char.ofNat 116, Char.ofNat 111, Char.ofNat 117, Char.ofNat 99, Char.ofNat 104, Char.ofNat 91, Char.ofNat 76, Char.ofNat 111, Char.ofNat 103, Char.ofNat 105, Char.ofNat 99, Char.ofNat 68, Char.ofNat 97, Char.ofNat 116, Char.ofNat 97, Char.ofNat 58, Char.ofNat 32, Char.ofNat 110, Char.ofNat 44, Char.ofNat 32, Char.ofNat 99, Char.ofNat 58, Char.ofNat 32, Char.ofNat 49, Char.ofNat 56, Char.ofNat 44, Char.ofNat 32, Char.ofNat 97, Char.ofNat 110, Char.ofNat 99, Char.ofNat 105, Char.ofNat 108, Char.ofNat 108, Char.ofNat 97, Char.ofNat 58, Char.ofNat 32, Char.ofNat 50, Char.ofNat 53, Char.ofNat 93, Char.ofNat 40, Char.ofNat 100, Char.ofNat 44, Char.ofNat 32, Char.ofNat 114, Char.ofNat 118, Char.ofNat 95, Char.ofNat 100, Char.ofNat 97, Char.ofNat 116, Char.ofNat 97, Char.ofNat 98, Char.ofNat 97, Char.ofNat 115, Char.ofNat 101, Char.ofNat 44, Char.ofNat 32, Char.ofNat 114, Char.ofNat 118, Char.ofNat 95, Char.ofNat 97, Char.ofNat 110, Char.ofNat 99, Char.ofNat 105, Char.ofNat 108, Char.ofNat 108, Char.ofNat 97, Char.ofNat 98, Char.ofNat 97, Char.ofNat 115, Char.ofNat 101, Char.ofNat 44, Char.ofNat 32, Char.ofNat 114, Char.ofNat 118, Char.ofNat 95, Char.ofNat 108, Char.ofNat 111, Char.ofNat 103, Char.ofNat 105, Char.ofNat 99, Char.ofNat 97, Char.ofNat 108, Char.ofNat 97, Char.ofNat 110, Char.ofNat 99, Char.ofNat 105, Char.ofNat 108, Char.ofNat 108, Char.ofNat 97, Char.ofNat 98, Char.ofNat 97, Char.ofNat 115, Char.ofNat 101, Char.ofNat 44, Char.ofNat 32, Char.ofNat 114, Char.ofNat 118, Char.ofNat 95, Char.ofNat 115, Char.ofNat 121, Char.ofNat 110, Char.ofNat 98, Char.ofNat 97, Char.ofNat 115, Char.ofNat 101, Char.ofNat 44, Char.ofNat 32, Char.ofNat 114, Char.ofNat 118, Char.ofNat 95, Char.ofNat 114, Char.ofNat 101, Char.ofNat 99, Char.ofNat 98, Char.ofNat 97, Char.ofNat 115, Char.ofNat 101, Char.ofNat 44, Char.ofNat 32, Char.ofNat 83, Char.ofNat 116, Char.ofNat 101, Char.ofNat 97, Char.ofNat 110, Char.ofNat 101, Char.ofNat 91, Char.ofNat 110, Char.ofNat 93, Char.ofNat 32, Char.ofNat 76, Char.ofNat 111, Char.ofNat 103, Char.ofNat 105, Char.ofNat 99, Char.ofNat 68, Char.ofNat 97, Char.ofNat 116, Char.ofNat 97, Char.ofNat 44, Char.ofNat 32, Char.ofNat 83, Char.ofNat 116, Char.ofNat 101, Char.ofNat 97, Char.ofNat 110, Char.ofNat 101, Char.ofNat 91, Char.ofNat 48, Char.ofNat 93, Char.ofNat 32, Char.ofNat 76, Char.ofNat 111, Char.ofNat 103, Char.ofNat 105, Char.ofNat 99, Char.ofNat 97, Char.ofNat 108, Char.ofNat 65, Char.ofNat 110, Char.ofNat 99, Char.ofNat 105, Char.ofNat 108, Char.ofNat 108, Char.ofNat 97, Char.ofNat 41, Char.ofNat 58, Char.ofNat 10, Char.ofNat 32, Char.ofNat 32, Char.ofNat 97, Char.ofNat 108, Char.ofNat 108, Char.ofNat 111, Char.ofNat 99, Char.ofNat 32, Char.ofNat 97, Char.ofNat 110, Char.ofNat 99, Char.ofNat 105, Char.ofNat 108, Char.ofNat 108, Char.ofNat 97, Char.ofNat 91, Char.ofNat 48, Char.ofNat 44, Char.ofNat 49, Char.ofNat 41, Char.ofNat 10, Char.ofNat 32, Char.ofNat 32, Char.ofNat 112, Char.ofNat 114, Char.ofNat 101, Char.ofNat 112, Char.ofNat 97, Char.ofNat 114, Char.ofNat 101, Char.ofNat 32, Char.ofNat 124, Char.ofNat 43, Char.ofNat 62, Char.ofNat 32, Char.ofNat 45, Char.ofNat 62, Char.ofNat 32, Char.ofNat 97, Char.ofNat 110, Char.ofNat 99, Char.ofNat 105, Char.ofNat 108, Char.ofNat 108, Char.ofNat 97, Char.ofNat 91, Char.ofNat 48, Char.ofNat 44, Char.ofNat 49, Char.ofNat 41, Char.ofNat 10, Char.ofNat 32, Char.ofNat 32, Char.ofNat 97, Char.ofNat 108, Char.ofNat 108, Char.ofNat 111, Char.ofNat 99, Char.ofNat 32, Char.ofNat 97, Char.ofNat 110, Char.ofNat 99, Char.ofNat 105, Char.ofNat 108, Char.ofNat 108, Char.ofNat 97, Char.ofNat 91, Char.ofNat 49, Char.ofNat 44, Char.ofNat 55, Char.ofNat 41, Char.ofNat 10, Char.ofNat 32, Char.ofNat 32, Char.ofNat 109, Char.ofNat 101, Char.ofNat 114, Char.ofNat 103, Char.ofNat 101, Char.ofNat 100, Char.ofNat 49, Char.ofNat 32, Char.ofNat 76, Char.ofNat 111, Char.ofNat 103, Char.ofNat 105, Char.ofNat 99, Char.ofNat 68, Char.ofNat 97, Char.ofNat 116, Char.ofNat 97, Char.ofNat 77, Char.ofNat 101, Char.ofNat 114, Char.ofNat 103, Char.ofNat 101, Char.ofNat 100, Char.ofNat 48, Char.ofNat 32, Char.ofNat 61, Char.ofNat 32, Char.ofNat 109, Char.ofNat 101, Char.ofNat 114, Char.ofNat 103, Char.ofNat 101, Char.ofNat 32, Char.ofNat 90, Char.ofNat 91, Char.ofNat 76, Char.ofNat 111, Char.ofNat 103, Char.ofNat 105, Char.ofNat 99, Char.ofNat 68, Char.ofNat 97, Char.ofNat 116, Char.ofNat 97, Char.ofNat 91, Char.ofNat 114, Char.ofNat 118, Char.ofNat 95, Char.ofNat 100, Char.ofNat 97, Char.ofNat 116, Char.ofNat 97, Char.ofNat 98, Char.ofNat 97, Char.ofNat 115, Char.ofNat 101, Char.ofNat 93, Char.ofNat 91, Char.ofNat 48, Char.ofNat 93, Char.ofNat 93, Char.ofNat 32, Char.ofNat 119, Char.ofNat 105, Char.ofNat 116, Char.ofNat 104, Char.ofNat 32, Char.ofNat 97, Char.ofNat 110, Char.ofNat 99, Char.ofNat 105, Char.ofNat 108, Char.ofNat 108, Char.ofNat 97, Char.ofNat 91, Char.ofNat 48, Char.ofNat 44, Char.ofNat 49, Char.ofNat 41, Char.ofNat 32, Char.ofNat 99, Char.ofNat 104, Char.ofNat 101, Char.ofNat 99, Char.ofNat 107, Char.ofNat 115, Char.ofNat 32, Char.ofNat 97, Char.ofNat 110, Char.ofNat 99, Char.ofNat 105, Char.ofNat 108, Char.ofNat 108, Char.ofNat 97, Char.ofNat 91, Char.ofNat 49, Char.ofNat 44, Char.ofNat 55, Char.ofNat 41, Char.ofNat 32, Char.ofNat 45, Char.ofNat 62, Char.ofNat 32, Char.ofNat 99, Char.ofNat 91, Char.ofNat 48, Char.ofNat 44, Char.ofNat 54, Char.ofNat 41, Char.ofNat 32, Char.ofNat 99, Char.ofNat 111, Char.ofNat 109, Char.ofNat 109, Char.ofNat 117, Char.ofNat 116, Char.ofNat 105, Char.ofNat 110, Char.ofNat 103, Char.ofNat 61, Char.ofNat 112, Char.ofNat 114, Char.ofNat 111, Char.ofNat 118, Char.ofNat 101, Char.ofNat 100, Char.ofNat 10, Char.ofNat 32, Char.ofNat 32, Char.ofNat 101, Char.ofNat 120, Char.ofNat 116, Char.ofNat 114, Char.ofNat 97, Char.ofNat 99, Char.ofNat 116, Char.ofNat 32, Char.ofNat 76, Char.ofNat 111, Char.ofNat 103, Char.ofNat 105, Char.ofNat 99, Char.ofNat 68, Char.ofNat 97, Char.ofNat 116, Char.ofNat 97, Char.ofNat 77, Char.ofNat 101, Char.ofNat 114, Char.ofNat 103, Char.ofNat 101, Char.ofNat 100, Char.ofNat 48, Char.ofNat 91, Char.ofNat 48, Char.ofNat 93, Char.ofNat 91, Char.ofNat 48, Char.ofNat 93, Char.ofNat 32, Char.ofNat 114, Char.ofNat 111, Char.ofNat 117, Char.ofNat 110, Char.ofNat 100, Char.ofNat 115, Char.ofNat 61, Char.ofNat 51, Char.ofNat 32, Char.ofNat 117, Char.ofNat 115, Char.ofNat 105, Char.ofNat 110, Char.ofNat 103, Char.ofNat 32, Char.ofNat 97, Char.ofNat 110, Char.ofNat 99, Char.ofNat 105, Char.ofNat 108, Char.ofNat 108, Char.ofNat 97, Char.ofNat 91, Char.ofNat 55, Char.ofNat 44, Char.ofNat 50, Char.ofNat 53, Char.ofNat 41, Char.ofNat 32, Char.ofNat 45, Char.ofNat 62, Char.ofNat 32, Char.ofNat 115, Char.ofNat 121, Char.ofNat 110, Char.ofNat 100, Char.ofNat 114, Char.ofNat 111, Char.ofNat 109, Char.ofNat 101, Char.ofNat 91, Char.ofNat 48, Char.ofNat 44, Char.ofNat 49, Char.ofNat 56, Char.ofNat 41, Char.ofNat 10, Char.ofNat 32, Char.ofNat 32, Char.ofNat 100, Char.ofNat 101, Char.ofNat 99, Char.ofNat 111, Char.ofNat 100, Char.ofNat 101, Char.ofNat 32, Char.ofNat 114, Char.ofNat 111, Char.ofNat 117, Char.ofNat 110, Char.ofNat 100, Char.ofNat 115, Char.ofNat 61, Char.ofNat 51, Char.ofNat 32, Char.ofNat 115, Char.ofNat 121, Char.ofNat 110, Char.ofNat 100, Char.ofNat 114, Char.ofNat 111, Char.ofNat 109, Char.ofNat 101, Char.ofNat 91, Char.ofNat 48, Char.ofNat 44, Char.ofNat 49, Char.ofNat 56, Char.ofNat 41, Char.ofNat 10, Char.ofNat 32, Char.ofNat 32, Char.ofNat 100, Char.ofNat 101, Char.ofNat 99, Char.ofNat 111, Char.ofNat 100, Char.ofNat 101, Char.ofNat 32, Char.ofNat 114, Char.ofNat 111, Char.ofNat 117, Char.ofNat 110, Char.ofNat 100, Char.ofNat 115, Char.ofNat 61, Char.ofNat 51, Char.ofNat 32, Char.ofNat 99, Char.ofNat 91, Char.ofNat 48, Char.ofNat 44, Char.ofNat 54, Char.ofNat 41, Char.ofNat 10, Char.ofNat 32, Char.ofNat 32, Char.ofNat 90, Char.ofNat 91, Char.ofNat 76, Char.ofNat 111, Char.ofNat 103, Char.ofNat 105, Char.ofNat 99, Char.ofNat 68, Char.ofNat 97, Char.ofNat 116, Char.ofNat 97, Char.ofNat 91, Char.ofNat 114, Char.ofNat 118, Char.ofNat 95, Char.ofNat 100, Char.ofNat 97, Char.ofNat 116, Char.ofNat 97, Char.ofNat 98, Char.ofNat 97, Char.ofNat 115, Char.ofNat 101, Char.ofNat 93, Char.ofNat 91, Char.ofNat 48, Char.ofNat 93, Char.ofNat 93, Char.ofNat 32, Char.ofNat 61, Char.ofNat 32, Char.ofNat 115, Char.ofNat 112, Char.ofNat 108, Char.ofNat 105, Char.ofNat 116, Char.ofNat 32, Char.ofNat 76, Char.ofNat 111, Char.ofNat 103, Char.ofNat 105, Char.ofNat 99, Char.ofNat 68, Char.ofNat 97, Char.ofNat 116, Char.ofNat 97, Char.ofNat 77, Char.ofNat 101, Char.ofNat 114, Char.ofNat 103, Char.ofNat 101, Char.ofNat 100, Char.ofNat 48, Char.ofNat 10, Char.ofNat 10, Char.ofNat 112, Char.ofNat 114, Char.ofNat 111, Char.ofNat 103, Char.ofNat 114, Char.ofNat 97, Char.ofNat 109, Char.ofNat 91, Char.ofNat 76, Char.ofNat 111, Char.ofNat 103, Char.ofNat 105, Char.ofNat 99, Char.ofNat 68, Char.ofNat 97, Char.ofNat 116, Char.ofNat 97, Char.ofNat 58, Char.ofNat 32, Char.ofNat 110, Char.ofNat 44, Char.ofNat 32, Char.ofNat 99, Char.ofNat 58, Char.ofNat 32, Char.ofNat 49, Char.ofNat 56, Char.ofNat 44, Char.ofNat 32, Char.ofNat 97, Char.ofNat 110, Char.ofNat 99, Char.ofNat 105, Char.ofNat 108, Char.ofNat 108, Char.ofNat 97, Char.ofNat 58, Char.ofNat 32, Char.ofNat 50, Char.ofNat 53, Char.ofNat 93, Char.ofNat 32, Char.ofNat 40, Char.ofNat 83, Char.ofNat 116, Char.ofNat 101, Char.ofNat 97, Char.ofNat 110, Char.ofNat 101, Char.ofNat 91, Char.ofNat 110, Char.ofNat 93, Char.ofNat 32, Char.ofNat 76, Char.ofNat 111, Char.ofNat 103, Char.ofNat 105, Char.ofNat 99, Char.ofNat 68, Char.ofNat 97, Char.ofNat 116, Char.ofNat 97, Char.ofNat 44, Char.ofNat 32, Char.ofNat 83, Char.ofNat 116, Char.ofNat 101, Char.ofNat 97, Char.ofNat 110, Char.ofNat 101, Char.ofNat 91, Char.ofNat 48, Char.ofNat 93, Char.ofNat 32, Char.ofNat 76, Char.ofNat 111, Char.ofNat 103, Char.ofNat 105, Char.ofNat 99, Char.ofNat 97, Char.ofNat 108, Char.ofNat 65, Char.ofNat 110, Char.ofNat 99, Char.ofNat 105, Char.ofNat 108, Char.ofNat 108, Char.ofNat 97, Char.ofNat 41, Char.ofNat 58, Char.ofNat 10, Char.ofNat 32, Char.ofNat 32, Char.ofNat 116, Char.ofNat 111, Char.ofNat 117, Char.ofNat 99, Char.ofNat 104, Char.ofNat 40, Char.ofNat 48, Char.ofNat 44, Char.ofNat 32, Char.ofNat 48, Char.ofNat 44, Char.ofNat 32, Char.ofNat 48, Char.ofNat 44, Char.ofNat 32, Char.ofNat 48, Char.ofNat 44, Char.ofNat 32, Char.ofNat 48, Char.ofNat 44, Char.ofNat 32, Char.ofNat 48, Char.ofNat 44, Char.ofNat 32, Char.ofNat 76, Char.ofNat 111, Char.ofNat 103, Char.ofNat 105, Char.ofNat 99, Char.ofNat 68, Char.ofNat 97, Char.ofNat 116, Char.ofNat 97, Char.ofNat 44, Char.ofNat 32, Char.ofNat 76, Char.ofNat 111, Char.ofNat 103, Char.ofNat 105, Char.ofNat 99, Char.ofNat 97, Char.ofNat 108, Char.ofNat 65, Char.ofNat 110, Char.ofNat 99, Char.ofNat 105, Char.ofNat 108, Char.ofNat 108, Char.ofNat 97, Char.ofNat 41, Char.ofNat 10, Char.ofNat 10, Char.ofNat 114, Char.ofNat 101, Char.ofNat 115, Char.ofNat 111, Char.ofNat 117, Char.ofNat 114, Char.ofNat 99, Char.ofNat 101, Char.ofNat 32, Char.ofNat 123, Char.ofNat 32, Char.ofNat 109, Char.ofNat 101, Char.ofNat 114, Char.ofNat 103, Char.ofNat 101, Char.ofNat 115, Char.ofNat 58, Char.ofNat 32, Char.ofNat 49, Char.ofNat 44, Char.ofNat 32, Char.ofNat 101, Char.ofNat 120, Char.ofNat 116, Char.ofNat 114, Char.ofNat 97, Char.ofNat 99, Char.ofNat 116, Char.ofNat 115, Char.ofNat 58, Char.ofNat 32, Char.ofNat 49, Char.ofNat 44, Char.ofNat 32, Char.ofNat 100, Char.ofNat 101, Char.ofNat 99, Char.ofNat 111, Char.ofNat 100, Char.ofNat 101, Char.ofNat 115, Char.ofNat 58, Char.ofNat 32, Char.ofNat 50, Char.ofNat 44, Char.ofNat 32, Char.ofNat 97, Char.ofNat 108, Char.ofNat 108, Char.ofNat 111, Char.ofNat 99, Char.ofNat 115, Char.ofNat 58, Char.ofNat 32, Char.ofNat 50, Char.ofNat 44, Char.ofNat 32, Char.ofNat 109, Char.ofNat 97, Char.ofNat 103, Char.ofNat 105, Char.ofNat 99, Char.ofNat 58, Char.ofNat 32, Char.ofNat 48, Char.ofNat 44, Char.ofNat 32, Char.ofNat 102, Char.ofNat 114, Char.ofNat 97, Char.ofNat 109, Char.ofNat 101, Char.ofNat 115, Char.ofNat 58, Char.ofNat 32, Char.ofNat 48, Char.ofNat 44, Char.ofNat 32, Char.ofNat 112, Char.ofNat 112, Char.ofNat 109, Char.ofNat 114, Char.ofNat 111, Char.ofNat 116, Char.ofNat 115, Char.ofNat 58, Char.ofNat 32, Char.ofNat 48, Char.ofNat 44, Char.ofNat 32, Char.ofNat 108, Char.ofNat 111, Char.ofNat 103, Char.ofNat 95, Char.ofNat 109, Char.ofNat 101, Char.ofNat 97, Char.ofNat 115, Char.ofNat 58, Char.ofNat 32, Char.ofNat 48, Char.ofNat 44, Char.ofNat 32, Char.ofNat 99, Char.ofNat 97, Char.ofNat 108, Char.ofNat 108, Char.ofNat 115, Char.ofNat 58, Char.ofNat 32, Char.ofNat 49, Char.ofNat 44, Char.ofNat 32, Char.ofNat 108, Char.ofNat 111, Char.ofNat 111, Char.ofNat 112, Char.ofNat 115, Char.ofNat 58, Char.ofNat 32, Char.ofNat 48, Char.ofNat 44, Char.ofNat 32, Char.ofNat 103, Char.ofNat 117, Char.ofNat 97, Char.ofNat 114, Char.ofNat 100, Char.ofNat 115, Char.ofNat 58, Char.ofNat 32, Char.ofNat 48, Char.ofNat 44, Char.ofNat 32, Char.ofNat 112, Char.ofNat 114, Char.ofNat 101, Char.ofNat 112, Char.ofNat 115, Char.ofNat 58, Char.ofNat 32, Char.ofNat 48, Char.ofNat 32, Char.ofNat 125, Char.ofNat 10])

end FormalRV.Examples.GlobalCapacity.Renamed

namespace FormalRV.Examples.GlobalCapacity.Renamed

set_option maxRecDepth 100000
set_option maxHeartbeats 8000000
set_option linter.unusedSimpArgs false

open FormalRV.Compile.NativeLoweringPlan

theorem source_text_checked : FormalRV.Compile.ArtifactRead.source (sourceText.getD "") =
    some source := by
  unfold sourceText
  simp only [Option.getD_some]
  unfold FormalRV.Compile.ArtifactRead.source FormalRV.Compile.ArtifactRead.lines
    FormalRV.Compile.ArtifactSurface.significantChars
  simp only [String.toList_ofList]
  rfl

#verify_clean source_text_checked

open FormalRV.Compile in
theorem target_text_checked : ArtifactSurface.checkTarget qecText target = true := by
  unfold ArtifactSurface.checkTarget ArtifactSurface.significantChars qecText
  simp only [String.toList_ofList, String.toList_append]
  simp [ArtifactSurface.targetLines, ArtifactSurface.codeLines, ArtifactSurface.mergedLine,
    ArtifactSurface.program, ArtifactSurface.statement, ArtifactSurface.codeOperator,
    ArtifactSurface.band, ArtifactSurface.target, ArtifactSurface.factor, ArtifactSurface.indent,
    ArtifactSurface.formal, ArtifactSurface.index, ArtifactSurface.foldIndex,
    ArtifactSurface.resourceLine, ArtifactSurface.comma, ArtifactSurface.count,
    ArtifactSurface.countStatement, ArtifactSurface.address, ArtifactSurface.proven,
    ArtifactSurface.selectors, ArtifactSurface.selector, ArtifactSurface.creg,
    ArtifactSurface.kind, ArtifactSurface.gadgetLines, String.join, String.intercalate,
    List.foldl, String.toList_append, target]
  all_goals decide +kernel

#verify_clean target_text_checked

def normalizedSource : FormalRV.QParamQEC.Syntax.SourceFile := { params := ["n"], gadgets := [{ name := "touch", params := ["d"], body := (.measP [{ qubit := (.lit 0), kind := .z, reg := .q }] { idx := (.lit 0), reg := .c }) }], progQubits := (some (.var "n")), progBits := (some (.lit 1)), progBody := (some (.call "touch" [(.lit 0)] (.gen (.var "#i")))), codeDecl := (some ("steane", 3)), witnessDecl := (some [("n", 3)]), codes := [] }

-- Exact source linkage. Binder-renaming cases require a future alpha-equivalence certificate.
theorem normalized_source_checked : normalizedSource = source := by rfl

#verify_clean normalized_source_checked

def plans : List (Option String × Plan) := [((some "touch"), (.node { source := (.measP [{ qubit := (.lit 0), kind := .z, reg := .q }] { idx := (.lit 0), reg := .c }), target := (.seq (.seq (.seq (.stmt (.alloc .phys { lo := (.lit 0), hi := (.lit 1) })) (.stmt (.prepPlus { lo := (.lit 0), hi := (.lit 1) }))) (.stmt (.alloc .phys { lo := (.lit 1), hi := (.lit 7) }))) (.seq (.seq (.seq (.seq (.stmt (.mergeOp [{ lfam := "LogicData", patch := (.var "rv_database"), logical := (.lit 0), lkind := .z, boundDepth := 0 }] (some { mty := "merged1", mname := "LogicDataMerged0", manc := { lo := (.lit 0), hi := (.lit 1) }, mcheckAnc := { lo := (.lit 1), hi := (.lit 7) }, mout := { lo := (.lit 0), hi := (.lit 6) }, mcommuting := true }))) (.stmt (.extract (.lit 3) (some { eblk := { fam := "LogicDataMerged0", blk := (.lit 0), log := (.lit 0) }, edst := { lo := (.lit 0), hi := (.lit 18) }, eblocks := 1, eanc := (some { lo := (.lit 7), hi := (.lit 25) }), eparents := (some [{ lfam := "LogicData", patch := (.var "rv_database"), logical := (.lit 0), lkind := .z, boundDepth := 0 }]) })))) (.stmt (.decode (.lit 3) (some (.cSyn, { lo := (.lit 0), hi := (.lit 18) }))))) (.stmt (.decode (.lit 3) (some (.cRec, { lo := (.lit 0), hi := (.lit 6) }))))) (.stmt (.split (some { sblk := "LogicDataMerged0", yields := [{ lfam := "LogicData", patch := (.var "rv_database"), logical := (.lit 0), lkind := .z, boundDepth := 0 }] }))))), before := { resources := { syndrome := (.lit 0), physical := (.lit 0), logical := (.lit 0), records := (.lit 0) }, recordSlots := [], recordExports := [], ports := [], binders := [], wireOffset := (.var "rv_database"), depth := 0, blockNext := 0 }, after := { resources := { syndrome := (.lit 18), physical := (.lit 25), logical := (.lit 0), records := (.lit 6) }, recordSlots := [("c[0]", (.bits .cRec { lo := (.lit 4), hi := (.lit 6) } 0))], recordExports := [{ source := (.lit 0), register := .c, maybeWritten := false, isOpaque := false, unsupportedEscape := none, binder := none, band := { lo := (.lit 4), hi := (.lit 6) }, depth := 0 }], ports := [], binders := [], wireOffset := (.var "rv_database"), depth := 0, blockNext := 1 }, serialBefore := 0, serialAfter := 0, losses := { mixedAxis := 0, axisErased := 0, outcomeSlot := 0, condMerged := 0, condFlattened := 0, magicSiteErased := 0, ancUnprepared := 0, yPrepUnfreed := 0, prepStateErased := 0, rotDetail := 0, frameP := 0, frameC := 0 }, loopPitch := none, callee := none } [])), (none, (.node { source := (.call "touch" [(.lit 0)] (.gen (.var "#i"))), target := (.call "touch" [(.lit 0), (.lit 0), (.lit 0), (.lit 0), (.lit 0), (.lit 0), (.var "LogicData"), (.var "LogicalAncilla")]), before := { resources := { syndrome := (.lit 0), physical := (.lit 0), logical := (.lit 0), records := (.lit 0) }, recordSlots := [], recordExports := [], ports := [], binders := [], wireOffset := (.lit 0), depth := 0, blockNext := 0 }, after := { resources := { syndrome := (.lit 18), physical := (.lit 25), logical := (.lit 0), records := (.lit 6) }, recordSlots := [], recordExports := [{ source := (.lit 0), register := .c, maybeWritten := false, isOpaque := false, unsupportedEscape := none, binder := none, band := { lo := (.lit 4), hi := (.lit 6) }, depth := 0 }], ports := [], binders := [], wireOffset := (.lit 0), depth := 0, blockNext := 0 }, serialBefore := 0, serialAfter := 1, losses := { mixedAxis := 0, axisErased := 0, outcomeSlot := 0, condMerged := 0, condFlattened := 0, magicSiteErased := 0, ancUnprepared := 0, yPrepUnfreed := 0, prepStateErased := 0, rotDetail := 0, frameP := 0, frameC := 0 }, loopPitch := none, callee := (some { name := "touch", formals := ["d", "rv_database", "rv_ancillabase", "rv_logicalancillabase", "rv_synbase", "rv_recbase", "LogicData", "LogicalAncilla"], body := (.seq (.seq (.seq (.stmt (.alloc .phys { lo := (.lit 0), hi := (.lit 1) })) (.stmt (.prepPlus { lo := (.lit 0), hi := (.lit 1) }))) (.stmt (.alloc .phys { lo := (.lit 1), hi := (.lit 7) }))) (.seq (.seq (.seq (.seq (.stmt (.mergeOp [{ lfam := "LogicData", patch := (.var "rv_database"), logical := (.lit 0), lkind := .z, boundDepth := 0 }] (some { mty := "merged1", mname := "LogicDataMerged0", manc := { lo := (.lit 0), hi := (.lit 1) }, mcheckAnc := { lo := (.lit 1), hi := (.lit 7) }, mout := { lo := (.lit 0), hi := (.lit 6) }, mcommuting := true }))) (.stmt (.extract (.lit 3) (some { eblk := { fam := "LogicDataMerged0", blk := (.lit 0), log := (.lit 0) }, edst := { lo := (.lit 0), hi := (.lit 18) }, eblocks := 1, eanc := (some { lo := (.lit 7), hi := (.lit 25) }), eparents := (some [{ lfam := "LogicData", patch := (.var "rv_database"), logical := (.lit 0), lkind := .z, boundDepth := 0 }]) })))) (.stmt (.decode (.lit 3) (some (.cSyn, { lo := (.lit 0), hi := (.lit 18) }))))) (.stmt (.decode (.lit 3) (some (.cRec, { lo := (.lit 0), hi := (.lit 6) }))))) (.stmt (.split (some { sblk := "LogicDataMerged0", yields := [{ lfam := "LogicData", patch := (.var "rv_database"), logical := (.lit 0), lkind := .z, boundDepth := 0 }] }))))), losses := { mixedAxis := 0, axisErased := 0, outcomeSlot := 0, condMerged := 0, condFlattened := 0, magicSiteErased := 0, ancUnprepared := 0, yPrepUnfreed := 0, prepStateErased := 0, rotDetail := 0, frameP := 0, frameC := 0 }, widths := { syndrome := (.lit 18), physical := (.lit 25), logical := (.lit 0), records := (.lit 6) }, records := [{ source := (.lit 0), register := .c, maybeWritten := false, isOpaque := false, unsupportedEscape := none, binder := none, band := { lo := (.lit 4), hi := (.lit 6) }, depth := 0 }], ports := [], selfRank := none, recursion := none }) } []))]

-- One kernel decision checks the combined gates; earlier interfaces are projections.
theorem port_bounds_checked :
    FormalRV.Compile.NativePlanPortBounds.checkFile normalizedSource target plans = true := by
  decide +kernel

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

artifact_text_def actualSource from "FormalRV/Examples/GlobalCapacity/Renamed.qppm"
artifact_text_def actualTarget from "FormalRV/Examples/GlobalCapacity/Renamed.qec"

theorem source_file_fresh : actualSource = sourceText.getD "" := by
  have same : actualSource.toList = (sourceText.getD "").toList := by
    unfold actualSource sourceText
    simp only [Option.getD_some, String.toList_ofList]
    all_goals decide +kernel
  simpa only [String.ofList_toList] using congrArg String.ofList same

theorem target_file_fresh : actualTarget = qecText := by
  have same : actualTarget.toList = qecText.toList := by
    unfold actualTarget qecText
    simp only [String.toList_ofList]
    all_goals decide +kernel
  simpa only [String.ofList_toList] using congrArg String.ofList same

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

end FormalRV.Examples.GlobalCapacity.Renamed
