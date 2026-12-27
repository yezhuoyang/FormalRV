import FormalRV.QParamQEC.Syntax

/-!
# Compiler artifact `FormalRV.CompilerExportTests.LoopCarrySnapshot`

Generated from the actual OCaml source and target ASTs.
No compilation rule is replayed here, and loops and calls are not expanded.
The exporter, the source parser and the association of raw text with tree are trusted
boundaries.
-/

namespace FormalRV.CompilerExportTests.LoopCarrySnapshot

def source : FormalRV.QParamQEC.Syntax.SourceFile :=
  { params := [], gadgets := [], progQubits := (some (.lit 1)), progBits := (some (.lit 1)), progBody := (some (.app (.prepMagic .tState (.lit 0)) (.forRange "i" (.lit 0) (.lit 2) (.app (.measP [{ qubit := (.lit 0), kind := .z, reg := .anc }] { idx := (.lit 0), reg := .c }) (.prepMagic .yState (.lit 0)))))), codeDecl := (some ("surface", 1)), witnessDecl := none, codes := [] }

def target : FormalRV.QParamQEC.Syntax.File :=
  { params := [], witness := [], codes := [{ name := "Surface", n := 1, k := 1, d := 1, stabs := [], logX := [(.uniform .x [0])], logZ := [(.uniform .z [0])] }], mergedDecls := [("merged1", "Surface", 1)], gadgets := [], progFormals := [(.fam "Surface" (.lit 1) "LogicData"), (.fam "Surface" (.lit 3) "LogicalAncilla")], progQ := (some (.lit 1)), progC := (some (.lit 4)), progAnc := (some (.lit 6)), body := (.seq (.seq (.stmt (.alloc .logical { lo := (.lit 0), hi := (.lit 1) })) (.stmt (.magic .tState (.lit 1) (some { lo := (.lit 0), hi := (.lit 1) })))) (.forRange "i" (.lit 0) (.lit 2) (.seq (.seq (.seq (.seq (.stmt (.alloc .phys { lo := (.add (.mul (.var "i") (.lit 3)) (.lit 0)), hi := (.add (.mul (.var "i") (.lit 3)) (.lit 1)) })) (.stmt (.prepPlus { lo := (.add (.mul (.var "i") (.lit 3)) (.lit 0)), hi := (.add (.mul (.var "i") (.lit 3)) (.lit 1)) }))) (.stmt (.alloc .phys { lo := (.add (.mul (.var "i") (.lit 3)) (.lit 1)), hi := (.add (.mul (.var "i") (.lit 3)) (.lit 3)) }))) (.seq (.seq (.seq (.seq (.stmt (.mergeOp [{ lfam := "LogicalAncilla", patch := (.lit 0), logical := (.lit 0), lkind := .z, boundDepth := 0 }] (some { mty := "merged1", mname := "LogicDataMerged0", manc := { lo := (.add (.mul (.var "i") (.lit 3)) (.lit 0)), hi := (.add (.mul (.var "i") (.lit 3)) (.lit 1)) }, mcheckAnc := { lo := (.add (.mul (.var "i") (.lit 3)) (.lit 1)), hi := (.add (.mul (.var "i") (.lit 3)) (.lit 3)) }, mout := { lo := (.add (.mul (.var "i") (.lit 2)) (.lit 0)), hi := (.add (.mul (.var "i") (.lit 2)) (.lit 2)) }, mcommuting := true }))) (.stmt (.extract (.lit 1) (some { eblk := { fam := "LogicDataMerged0", blk := (.lit 0), log := (.lit 0) }, edst := { lo := (.add (.lit 0) (.lit 0)), hi := (.add (.lit 0) (.lit 0)) }, eblocks := 1, eanc := (some { lo := (.add (.mul (.var "i") (.lit 3)) (.lit 3)), hi := (.add (.mul (.var "i") (.lit 3)) (.lit 3)) }), eparents := (some [{ lfam := "LogicalAncilla", patch := (.lit 0), logical := (.lit 0), lkind := .z, boundDepth := 0 }]) })))) (.stmt (.decode (.lit 1) (some (.cSyn, { lo := (.add (.lit 0) (.lit 0)), hi := (.add (.lit 0) (.lit 0)) }))))) (.stmt (.decode (.lit 1) (some (.cRec, { lo := (.add (.mul (.var "i") (.lit 2)) (.lit 0)), hi := (.add (.mul (.var "i") (.lit 2)) (.lit 2)) }))))) (.stmt (.split (some { sblk := "LogicDataMerged0", yields := [{ lfam := "LogicalAncilla", patch := (.lit 0), logical := (.lit 0), lkind := .z, boundDepth := 0 }] }))))) (.seq (.stmt (.alloc .logical { lo := (.add (.add (.lit 1) (.var "i")) (.lit 0)), hi := (.add (.add (.lit 1) (.var "i")) (.lit 1)) })) (.stmt (.prepState .yPlus { lo := (.add (.add (.lit 1) (.var "i")) (.lit 0)), hi := (.add (.add (.lit 1) (.var "i")) (.lit 1)) })))))), ftotals := { tBits := (.lit 4), tAnc := (.lit 6), tQubits := (.lit 1) } }

def sourceText : Option String :=
  (some "code surface d=1\nprogram[q: 1, c: 1]:\n  prepare |T> -> ancilla[0]\n  for 0 <= i < 2:\n    measure Z ancilla[0] -> c[0]\n    prepare |Y+> -> ancilla[0]\n")

def qecText : String :=
  "\ncodes:\n  Surface [[1,1,1]]:\n    logX[0] X[0]\n    logZ[0] Z[0]\n  merged1 = canonical_product base=Surface factors=1 requires=commuting_factors(P) blocks=distinct(family,block) n=sum(n)+1 k=sum(k)-rank(P_mod_base_checks) distance=unclaimed ancillas=1 checks=(base_checks,P*X[a],X[a]) check_signs=decoded_outcomes check_scope=(P*X[a],X[a]) check_prepare=|+> check_read=X split=Z\n\nprogram[LogicData: 1, c: 4, ancilla: 6] (Surface[1] LogicData, Surface[3] LogicalAncilla):\n  alloc LogicalAncilla[0,1)\n  1 magic |T> -> LogicalAncilla[0,1)\n  for 0 <= i < 2:\n    alloc ancilla[i*3,i*3 + 1)\n    prepare |+> -> ancilla[i*3,i*3 + 1)\n    alloc ancilla[i*3 + 1,i*3 + 3)\n    merged1 LogicDataMerged0 = merge Z[LogicalAncilla[0][0]] with ancilla[i*3,i*3 + 1) checks ancilla[i*3 + 1,i*3 + 3) -> c[i*2,i*2 + 2) commuting=proved\n    extract LogicDataMerged0[0][0] rounds=1 using ancilla[i*3 + 3,i*3 + 3) -> syndrome[0,0)\n    decode rounds=1 syndrome[0,0)\n    decode rounds=1 c[i*2,i*2 + 2)\n    Z[LogicalAncilla[0][0]] = split LogicDataMerged0\n    alloc LogicalAncilla[i + 1,i + 2)\n    prepare |Y+> -> LogicalAncilla[i + 1,i + 2)\n"

end FormalRV.CompilerExportTests.LoopCarrySnapshot
