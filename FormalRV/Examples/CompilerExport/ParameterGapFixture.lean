import FormalRV.QParamQEC.Syntax

/-!
# Compiler artifact `FormalRV.CompilerExportTests.ParameterGapFixture`

Generated from the actual OCaml source and target ASTs.
No compilation rule is replayed here, and loops and calls are not expanded.
The exporter, the source parser and the association of raw text with tree are trusted
boundaries.
-/

namespace FormalRV.CompilerExportTests.ParameterGapFixture

def source : FormalRV.QParamQEC.Syntax.SourceFile :=
  { params := ["n"], gadgets := [], progQubits := (some (.lit 0)), progBits := (some (.lit 1)), progBody := (some (.app (.ite (.isZero (.var "n")) (.prepMagic .tState (.lit 0)) (.prepMagic .yState (.lit 0))) (.app (.prepMagic .tState (.lit 1)) (.measP [{ qubit := (.lit 1), kind := .z, reg := .anc }] { idx := (.lit 0), reg := .c })))), codeDecl := (some ("surface", 1)), witnessDecl := none, codes := [] }

def target : FormalRV.QParamQEC.Syntax.File :=
  { params := ["n"], witness := [], codes := [{ name := "Surface", n := 1, k := 1, d := 1, stabs := [], logX := [(.uniform .x [0])], logZ := [(.uniform .z [0])] }], mergedDecls := [("merged1", "Surface", 1)], gadgets := [], progFormals := [(.fam "Surface" (.lit 0) "LogicData"), (.fam "Surface" (.lit 3) "LogicalAncilla")], progQ := (some (.lit 0)), progC := (some (.lit 2)), progAnc := (some (.lit 3)), body := (.seq (.seq (.forRange "rv_g0" (.lit 0) (.sub (.lit 1) (.sub (.lit 1) (.sub (.lit 1) (.var "n")))) (.seq (.stmt (.alloc .logical { lo := (.lit 0), hi := (.lit 1) })) (.stmt (.magic .tState (.lit 1) (some { lo := (.lit 0), hi := (.lit 1) }))))) (.forRange "rv_e0" (.lit 0) (.sub (.lit 1) (.sub (.lit 1) (.sub (.lit 1) (.sub (.lit 1) (.var "n"))))) (.seq (.stmt (.alloc .logical { lo := (.lit 1), hi := (.lit 2) })) (.stmt (.prepState .yPlus { lo := (.lit 1), hi := (.lit 2) }))))) (.seq (.seq (.stmt (.alloc .logical { lo := (.lit 2), hi := (.lit 3) })) (.stmt (.magic .tState (.lit 1) (some { lo := (.lit 2), hi := (.lit 3) })))) (.seq (.seq (.seq (.stmt (.alloc .phys { lo := (.lit 0), hi := (.lit 1) })) (.stmt (.prepPlus { lo := (.lit 0), hi := (.lit 1) }))) (.stmt (.alloc .phys { lo := (.lit 1), hi := (.lit 3) }))) (.seq (.seq (.seq (.seq (.stmt (.mergeOp [{ lfam := "LogicalAncilla", patch := (.lit 2), logical := (.lit 0), lkind := .z, boundDepth := 0 }] (some { mty := "merged1", mname := "LogicDataMerged0", manc := { lo := (.lit 0), hi := (.lit 1) }, mcheckAnc := { lo := (.lit 1), hi := (.lit 3) }, mout := { lo := (.lit 0), hi := (.lit 2) }, mcommuting := true }))) (.stmt (.extract (.lit 1) (some { eblk := { fam := "LogicDataMerged0", blk := (.lit 0), log := (.lit 0) }, edst := { lo := (.lit 0), hi := (.lit 0) }, eblocks := 1, eanc := (some { lo := (.lit 3), hi := (.lit 3) }), eparents := (some [{ lfam := "LogicalAncilla", patch := (.lit 2), logical := (.lit 0), lkind := .z, boundDepth := 0 }]) })))) (.stmt (.decode (.lit 1) (some (.cSyn, { lo := (.lit 0), hi := (.lit 0) }))))) (.stmt (.decode (.lit 1) (some (.cRec, { lo := (.lit 0), hi := (.lit 2) }))))) (.stmt (.split (some { sblk := "LogicDataMerged0", yields := [{ lfam := "LogicalAncilla", patch := (.lit 2), logical := (.lit 0), lkind := .z, boundDepth := 0 }] }))))))), ftotals := { tBits := (.lit 2), tAnc := (.lit 3), tQubits := (.lit 1) } }

def sourceText : Option String :=
  (some "params n\ncode surface d=1\nprogram[q: 0, c: 1]:\n  if n = 0:\n    prepare |T> -> ancilla[0]\n  else:\n    prepare |Y+> -> ancilla[0]\n  prepare |T> -> ancilla[1]\n  measure Z ancilla[1] -> c[0]\r\n")

def qecText : String :=
  "params  n\n\ncodes:\n  Surface [[1,1,1]]:\n    logX[0] X[0]\n    logZ[0] Z[0]\n  merged1 = canonical_product base=Surface factors=1 requires=commuting_factors(P) blocks=distinct(family,block) n=sum(n)+1 k=sum(k)-rank(P_mod_base_checks) distance=unclaimed ancillas=1 checks=(base_checks,P*X[a],X[a]) check_signs=decoded_outcomes check_scope=(P*X[a],X[a]) check_prepare=|+> check_read=X split=Z\n\nprogram[LogicData: 0, c: 2, ancilla: 3] (Surface[0] LogicData, Surface[3] LogicalAncilla):\n  for 0 <= rv_g0 < 1 - (1 - (1 - n)):\n    alloc LogicalAncilla[0,1)\n    1 magic |T> -> LogicalAncilla[0,1)\n  for 0 <= rv_e0 < 1 - (1 - n):\n    alloc LogicalAncilla[1,2)\n    prepare |Y+> -> LogicalAncilla[1,2)\n  alloc LogicalAncilla[2,3)\n  1 magic |T> -> LogicalAncilla[2,3)\n  alloc ancilla[0,1)\n  prepare |+> -> ancilla[0,1)\n  alloc ancilla[1,3)\n  merged1 LogicDataMerged0 = merge Z[LogicalAncilla[2][0]] with ancilla[0,1) checks ancilla[1,3) -> c[0,2) commuting=proved\n  extract LogicDataMerged0[0][0] rounds=1 using ancilla[3,3) -> syndrome[0,0)\n  decode rounds=1 syndrome[0,0)\n  decode rounds=1 c[0,2)\n  Z[LogicalAncilla[2][0]] = split LogicDataMerged0\n\nresource { merges: 1, extracts: 1, decodes: 2, allocs: 5, magic: 2, frames: 0, ppmrots: 0, log_meas: 0, calls: 0, loops: 2, guards: 0, preps: 1 }\n"

end FormalRV.CompilerExportTests.ParameterGapFixture
