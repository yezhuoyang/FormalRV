import FormalRV.QParamQEC.Syntax

/-!
# Compiler artifact `FormalRV.CompilerExportTests.PowerAssociativityFixture`

Generated from the actual OCaml source and target ASTs.
No compilation rule is replayed here, and loops and calls are not expanded.
The exporter, the source parser and the association of raw text with tree are trusted
boundaries.
-/

namespace FormalRV.CompilerExportTests.PowerAssociativityFixture

def source : FormalRV.QParamQEC.Syntax.SourceFile :=
  { params := [], gadgets := [], progQubits := (some (.lit 1)), progBits := (some (.lit 512)), progBody := (some (.forRange "i" (.lit 0) (.pow (.lit 2) (.pow (.lit 3) (.lit 2))) (.measP [{ qubit := (.lit 0), kind := .z, reg := .q }] { idx := (.var "i"), reg := .c }))), codeDecl := (some ("surface", 1)), witnessDecl := none, codes := [] }

def target : FormalRV.QParamQEC.Syntax.File :=
  { params := [], witness := [], codes := [{ name := "Surface", n := 1, k := 1, d := 1, stabs := [], logX := [(.uniform .x [0])], logZ := [(.uniform .z [0])] }], mergedDecls := [("merged1", "Surface", 1)], gadgets := [], progFormals := [(.fam "Surface" (.lit 1) "LogicData"), (.fam "Surface" (.lit 0) "LogicalAncilla")], progQ := (some (.lit 1)), progC := (some (.lit 1024)), progAnc := (some (.lit 1536)), body := (.forRange "i" (.lit 0) (.pow (.lit 2) (.pow (.lit 3) (.lit 2))) (.seq (.seq (.seq (.stmt (.alloc .phys { lo := (.add (.mul (.var "i") (.lit 3)) (.lit 0)), hi := (.add (.mul (.var "i") (.lit 3)) (.lit 1)) })) (.stmt (.prepPlus { lo := (.add (.mul (.var "i") (.lit 3)) (.lit 0)), hi := (.add (.mul (.var "i") (.lit 3)) (.lit 1)) }))) (.stmt (.alloc .phys { lo := (.add (.mul (.var "i") (.lit 3)) (.lit 1)), hi := (.add (.mul (.var "i") (.lit 3)) (.lit 3)) }))) (.seq (.seq (.seq (.seq (.stmt (.mergeOp [{ lfam := "LogicData", patch := (.lit 0), logical := (.lit 0), lkind := .z, boundDepth := 0 }] (some { mty := "merged1", mname := "LogicDataMerged0", manc := { lo := (.add (.mul (.var "i") (.lit 3)) (.lit 0)), hi := (.add (.mul (.var "i") (.lit 3)) (.lit 1)) }, mcheckAnc := { lo := (.add (.mul (.var "i") (.lit 3)) (.lit 1)), hi := (.add (.mul (.var "i") (.lit 3)) (.lit 3)) }, mout := { lo := (.add (.mul (.var "i") (.lit 2)) (.lit 0)), hi := (.add (.mul (.var "i") (.lit 2)) (.lit 2)) }, mcommuting := true }))) (.stmt (.extract (.lit 1) (some { eblk := { fam := "LogicDataMerged0", blk := (.lit 0), log := (.lit 0) }, edst := { lo := (.add (.lit 0) (.lit 0)), hi := (.add (.lit 0) (.lit 0)) }, eblocks := 1, eanc := (some { lo := (.add (.mul (.var "i") (.lit 3)) (.lit 3)), hi := (.add (.mul (.var "i") (.lit 3)) (.lit 3)) }), eparents := (some [{ lfam := "LogicData", patch := (.lit 0), logical := (.lit 0), lkind := .z, boundDepth := 0 }]) })))) (.stmt (.decode (.lit 1) (some (.cSyn, { lo := (.add (.lit 0) (.lit 0)), hi := (.add (.lit 0) (.lit 0)) }))))) (.stmt (.decode (.lit 1) (some (.cRec, { lo := (.add (.mul (.var "i") (.lit 2)) (.lit 0)), hi := (.add (.mul (.var "i") (.lit 2)) (.lit 2)) }))))) (.stmt (.split (some { sblk := "LogicDataMerged0", yields := [{ lfam := "LogicData", patch := (.lit 0), logical := (.lit 0), lkind := .z, boundDepth := 0 }] })))))), ftotals := { tBits := (.lit 1024), tAnc := (.lit 1536), tQubits := (.lit 1) } }

def sourceText : Option String :=
  (some "code surface d=1\nprogram[q: 1, c: 512]:\n  for 0 <= i < 2^3^2:\n    measure Z data[0] -> c[i]\n")

def qecText : String :=
  "\ncodes:\n  Surface [[1,1,1]]:\n    logX[0] X[0]\n    logZ[0] Z[0]\n  merged1 = canonical_product base=Surface factors=1 requires=commuting_factors(P) blocks=distinct(family,block) n=sum(n)+1 k=sum(k)-rank(P_mod_base_checks) distance=unclaimed ancillas=1 checks=(base_checks,P*X[a],X[a]) check_signs=decoded_outcomes check_scope=(P*X[a],X[a]) check_prepare=|+> check_read=X split=Z\n\nprogram[LogicData: 1, c: 1024, ancilla: 1536] (Surface[1] LogicData, Surface[0] LogicalAncilla):\n  for 0 <= i < 512:\n    alloc ancilla[i*3,i*3 + 1)\n    prepare |+> -> ancilla[i*3,i*3 + 1)\n    alloc ancilla[i*3 + 1,i*3 + 3)\n    merged1 LogicDataMerged0 = merge Z[LogicData[0][0]] with ancilla[i*3,i*3 + 1) checks ancilla[i*3 + 1,i*3 + 3) -> c[i*2,i*2 + 2) commuting=proved\n    extract LogicDataMerged0[0][0] rounds=1 using ancilla[i*3 + 3,i*3 + 3) -> syndrome[0,0)\n    decode rounds=1 syndrome[0,0)\n    decode rounds=1 c[i*2,i*2 + 2)\n    Z[LogicData[0][0]] = split LogicDataMerged0\n\nresource { merges: 1, extracts: 1, decodes: 2, allocs: 2, magic: 0, frames: 0, ppmrots: 0, log_meas: 0, calls: 0, loops: 1, guards: 0, preps: 0 }\n"

end FormalRV.CompilerExportTests.PowerAssociativityFixture
