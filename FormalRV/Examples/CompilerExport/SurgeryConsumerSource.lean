import FormalRV.QParamQEC.Syntax

/-!
# Compiler artifact `FormalRV.Examples.CompilerExport.SurgeryConsumerSource`

Generated from the actual OCaml source and target ASTs.
No compilation rule is replayed here, and loops and calls are not expanded.
The exporter, the source parser and the association of raw text with tree are trusted
boundaries.
-/

namespace FormalRV.Examples.CompilerExport.SurgeryConsumerSource

def source : FormalRV.QParamQEC.Syntax.SourceFile :=
  { params := [], gadgets := [], progQubits := (some (.lit 1)), progBits := (some (.lit 1)), progBody := (some (.app (.measP [{ qubit := (.lit 0), kind := .y, reg := .q }] { idx := (.lit 0), reg := .c }) (.cond { idx := (.lit 0), reg := .c } (.frameP [{ qubit := (.lit 0), kind := .x, reg := .q }])))), codeDecl := (some ("steane", 3)), witnessDecl := none, codes := [] }

def target : FormalRV.QParamQEC.Syntax.File :=
  { params := [], witness := [], codes := [{ name := "Steane", n := 7, k := 1, d := 3, stabs := [(FormalRV.QParamQEC.Syntax.CodeOper.uniform .x [3, 4, 5, 6]), (FormalRV.QParamQEC.Syntax.CodeOper.uniform .x [1, 2, 5, 6]), (FormalRV.QParamQEC.Syntax.CodeOper.uniform .x [0, 2, 4, 6]), (FormalRV.QParamQEC.Syntax.CodeOper.uniform .z [3, 4, 5, 6]), (FormalRV.QParamQEC.Syntax.CodeOper.uniform .z [1, 2, 5, 6]), (FormalRV.QParamQEC.Syntax.CodeOper.uniform .z [0, 2, 4, 6])], logX := [(FormalRV.QParamQEC.Syntax.CodeOper.uniform .x [0, 1, 2])], logZ := [(FormalRV.QParamQEC.Syntax.CodeOper.uniform .z [0, 1, 2])] }], mergedDecls := [("merged1", "Steane", 1)], gadgets := [], progFormals := [(.fam "Steane" (.lit 1) "LogicData"), (.fam "Steane" (.lit 0) "LogicalAncilla")], progQ := (some (.lit 1)), progC := (some (.lit 18)), progAnc := (some (.lit 25)), body := (.seq (.seq (.seq (.seq (.stmt (.alloc .phys { lo := (.lit 0), hi := (.lit 1) })) (.stmt (.prepPlus { lo := (.lit 0), hi := (.lit 1) }))) (.stmt (.alloc .phys { lo := (.lit 1), hi := (.lit 7) }))) (.seq (.seq (.seq (.seq (.stmt (.mergeOp [{ lfam := "LogicData", patch := (.lit 0), logical := (.lit 0), lkind := .y, boundDepth := 0 }] (some { mty := "merged1", mname := "LogicDataMerged0", manc := { lo := (.lit 0), hi := (.lit 1) }, mcheckAnc := { lo := (.lit 1), hi := (.lit 7) }, mout := { lo := (.lit 0), hi := (.lit 6) }, mcommuting := true }))) (.stmt (.extract (.lit 3) (some { eblk := { fam := "LogicDataMerged0", blk := (.lit 0), log := (.lit 0) }, edst := { lo := (.lit 0), hi := (.lit 18) }, eblocks := 1, eanc := (some { lo := (.lit 7), hi := (.lit 25) }), eparents := (some [{ lfam := "LogicData", patch := (.lit 0), logical := (.lit 0), lkind := .y, boundDepth := 0 }]) })))) (.stmt (.decode (.lit 3) (some (.cSyn, { lo := (.lit 0), hi := (.lit 18) }))))) (.stmt (.decode (.lit 3) (some (.cRec, { lo := (.lit 0), hi := (.lit 6) }))))) (.stmt (.split (some { sblk := "LogicDataMerged0", yields := [{ lfam := "LogicData", patch := (.lit 0), logical := (.lit 0), lkind := .y, boundDepth := 0 }] }))))) (.stmt (.condFrame [(.bits .cRec { lo := (.lit 4), hi := (.lit 6) } 0)] [{ lfam := "LogicData", patch := (.lit 0), logical := (.lit 0), lkind := .x, boundDepth := 0 }]))), ftotals := { tBits := (.lit 18), tAnc := (.lit 25), tQubits := (.lit 1) } }

def sourceText : Option String :=
  none

def qecText : String :=
  "\ncodes:\n  Steane [[7,1,3]]:\n    stab    X[3]X[4]X[5]X[6]\n    stab    X[1]X[2]X[5]X[6]\n    stab    X[0]X[2]X[4]X[6]\n    stab    Z[3]Z[4]Z[5]Z[6]\n    stab    Z[1]Z[2]Z[5]Z[6]\n    stab    Z[0]Z[2]Z[4]Z[6]\n    logX[0] X[0]X[1]X[2]\n    logZ[0] Z[0]Z[1]Z[2]\n  merged1 = canonical_product base=Steane factors=1 requires=commuting_factors(P) blocks=distinct(family,block) n=sum(n)+1 k=sum(k)-rank(P_mod_base_checks) distance=unclaimed ancillas=1 checks=(base_checks,P*X[a],X[a]) check_signs=decoded_outcomes check_scope=(P*X[a],X[a]) check_prepare=|+> check_read=X split=Z\n\nprogram[LogicData: 1, c: 18, ancilla: 25] (Steane[1] LogicData, Steane[0] LogicalAncilla):\n  alloc ancilla[0,1)\n  prepare |+> -> ancilla[0,1)\n  alloc ancilla[1,7)\n  merged1 LogicDataMerged0 = merge Y[LogicData[0][0]] with ancilla[0,1) checks ancilla[1,7) -> c[0,6) commuting=proved\n  extract LogicDataMerged0[0][0] rounds=3 using ancilla[7,25) -> syndrome[0,18)\n  decode rounds=3 syndrome[0,18)\n  decode rounds=3 c[0,6)\n  Y[LogicData[0][0]] = split LogicDataMerged0\n  frame on c[4,6) X[LogicData[0][0]]\n"

def sourceCode : FormalRV.QParamQEC.Syntax.CodeBlock :=
  { name := "Steane", n := 7, k := 1, d := 3, stabs := [(FormalRV.QParamQEC.Syntax.CodeOper.uniform .x [3, 4, 5, 6]), (FormalRV.QParamQEC.Syntax.CodeOper.uniform .x [1, 2, 5, 6]), (FormalRV.QParamQEC.Syntax.CodeOper.uniform .x [0, 2, 4, 6]), (FormalRV.QParamQEC.Syntax.CodeOper.uniform .z [3, 4, 5, 6]), (FormalRV.QParamQEC.Syntax.CodeOper.uniform .z [1, 2, 5, 6]), (FormalRV.QParamQEC.Syntax.CodeOper.uniform .z [0, 2, 4, 6])], logX := [(FormalRV.QParamQEC.Syntax.CodeOper.uniform .x [0, 1, 2])], logZ := [(FormalRV.QParamQEC.Syntax.CodeOper.uniform .z [0, 1, 2])] }

end FormalRV.Examples.CompilerExport.SurgeryConsumerSource
