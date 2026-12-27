import FormalRV.QParamQEC.Syntax


/-!
# Compiler artifact `FormalRV.CompilerArtifactTests.Measurement`

Generated from the actual OCaml source and target ASTs.
No compilation rule is replayed here, and loops and calls are not expanded.
The exporter, the source parser and the association of raw text with tree are trusted
boundaries.
-/

namespace FormalRV.CompilerArtifactTests.Measurement

def source : FormalRV.QParamQEC.Syntax.SourceFile :=
  { params := [], gadgets := [], progQubits := (some (.lit 3)), progBits := (some (.lit 1)), progBody := (some (.app (.measP [{ qubit := (.lit 0), kind := .x, reg := .q }, { qubit := (.lit 1), kind := .y, reg := .q }, { qubit := (.lit 2), kind := .z, reg := .q }] { idx := (.lit 0), reg := .c }) (.cond { idx := (.lit 0), reg := .c } (.frameP [{ qubit := (.lit 0), kind := .z, reg := .q }])))), codeDecl := (some ("surface", 3)), witnessDecl := none, codes := [] }

def target : FormalRV.QParamQEC.Syntax.File :=
  { params := [], witness := [], codes := [{ name := "Surface", n := 9, k := 1, d := 3, stabs := [(.uniform .x [1, 2]), (.uniform .x [0, 1, 3, 4]), (.uniform .x [4, 5, 7, 8]), (.uniform .x [6, 7]), (.uniform .z [0, 3]), (.uniform .z [1, 2, 4, 5]), (.uniform .z [3, 4, 6, 7]), (.uniform .z [5, 8])], logX := [(.uniform .x [0, 3, 6])], logZ := [(.uniform .z [0, 1, 2])] }], mergedDecls := [("merged3", "Surface", 3)], gadgets := [], progFormals := [(.fam "Surface" (.lit 3) "LogicData"), (.fam "Surface" (.lit 0) "LogicalAncilla")], progQ := (some (.lit 3)), progC := (some (.lit 72)), progAnc := (some (.lit 79)), body := (.seq (.seq (.seq (.seq (.stmt (.alloc .phys { lo := (.lit 0), hi := (.lit 1) })) (.stmt (.prepPlus { lo := (.lit 0), hi := (.lit 1) }))) (.stmt (.alloc .phys { lo := (.lit 1), hi := (.lit 7) }))) (.seq (.seq (.seq (.seq (.stmt (.mergeOp [{ lfam := "LogicData", patch := (.lit 0), logical := (.lit 0), lkind := .x, boundDepth := 0 }, { lfam := "LogicData", patch := (.lit 1), logical := (.lit 0), lkind := .y, boundDepth := 0 }, { lfam := "LogicData", patch := (.lit 2), logical := (.lit 0), lkind := .z, boundDepth := 0 }] (some { mty := "merged3", mname := "LogicDataMerged0", manc := { lo := (.lit 0), hi := (.lit 1) }, mcheckAnc := { lo := (.lit 1), hi := (.lit 7) }, mout := { lo := (.lit 0), hi := (.lit 6) }, mcommuting := true }))) (.stmt (.extract (.lit 3) (some { eblk := { fam := "LogicDataMerged0", blk := (.lit 0), log := (.lit 0) }, edst := { lo := (.lit 0), hi := (.lit 72) }, eblocks := 3, eanc := (some { lo := (.lit 7), hi := (.lit 79) }), eparents := (some [{ lfam := "LogicData", patch := (.lit 0), logical := (.lit 0), lkind := .x, boundDepth := 0 }, { lfam := "LogicData", patch := (.lit 1), logical := (.lit 0), lkind := .y, boundDepth := 0 }, { lfam := "LogicData", patch := (.lit 2), logical := (.lit 0), lkind := .z, boundDepth := 0 }]) })))) (.stmt (.decode (.lit 3) (some (.cSyn, { lo := (.lit 0), hi := (.lit 72) }))))) (.stmt (.decode (.lit 3) (some (.cRec, { lo := (.lit 0), hi := (.lit 6) }))))) (.stmt (.split (some { sblk := "LogicDataMerged0", yields := [{ lfam := "LogicData", patch := (.lit 0), logical := (.lit 0), lkind := .x, boundDepth := 0 }, { lfam := "LogicData", patch := (.lit 1), logical := (.lit 0), lkind := .y, boundDepth := 0 }, { lfam := "LogicData", patch := (.lit 2), logical := (.lit 0), lkind := .z, boundDepth := 0 }] }))))) (.stmt (.condFrame [(.bits .cRec { lo := (.lit 4), hi := (.lit 6) } 0)] [{ lfam := "LogicData", patch := (.lit 0), logical := (.lit 0), lkind := .z, boundDepth := 0 }]))), ftotals := { tBits := (.lit 72), tAnc := (.lit 79), tQubits := (.lit 3) } }

def sourceText : Option String :=
  (some "code surface d=3\n\nprogram[q: 3, c: 1]:\n  measure X data[0] Y data[1] Z data[2] -> c[0]\n  when c[0]:\n    frame Z data[0]\n")

def qecText : String :=
  "\ncodes:\n  Surface [[9,1,3]]:\n    stab    X[1]X[2]\n    stab    X[0]X[1]X[3]X[4]\n    stab    X[4]X[5]X[7]X[8]\n    stab    X[6]X[7]\n    stab    Z[0]Z[3]\n    stab    Z[1]Z[2]Z[4]Z[5]\n    stab    Z[3]Z[4]Z[6]Z[7]\n    stab    Z[5]Z[8]\n    logX[0] X[0]X[3]X[6]\n    logZ[0] Z[0]Z[1]Z[2]\n  merged3 = canonical_product base=Surface factors=3 requires=commuting_factors(P) blocks=distinct(family,block) n=sum(n)+1 k=sum(k)-rank(P_mod_base_checks) distance=unclaimed ancillas=1 checks=(base_checks,P*X[a],X[a]) check_signs=decoded_outcomes check_scope=(P*X[a],X[a]) check_prepare=|+> check_read=X split=Z\n\nprogram[LogicData: 3, c: 72, ancilla: 79] (Surface[3] LogicData, Surface[0] LogicalAncilla):\n  alloc ancilla[0,1)\n  prepare |+> -> ancilla[0,1)\n  alloc ancilla[1,7)\n  merged3 LogicDataMerged0 = merge X[LogicData[0][0]] Y[LogicData[1][0]] Z[LogicData[2][0]] with ancilla[0,1) checks ancilla[1,7) -> c[0,6) commuting=proved\n  extract LogicDataMerged0[0][0] rounds=3 using ancilla[7,79) -> syndrome[0,72)\n  decode rounds=3 syndrome[0,72)\n  decode rounds=3 c[0,6)\n  X[LogicData[0][0]] Y[LogicData[1][0]] Z[LogicData[2][0]] = split LogicDataMerged0\n  frame on c[4,6) Z[LogicData[0][0]]\n\nresource { merges: 1, extracts: 1, decodes: 2, allocs: 2, magic: 0, frames: 1, ppmrots: 0, log_meas: 0, calls: 0, loops: 0, guards: 0, preps: 0 }\n"

end FormalRV.CompilerArtifactTests.Measurement


/-!
# Compiler artifact `FormalRV.CompilerArtifactTests.Loop`

Generated from the actual OCaml source and target ASTs.
No compilation rule is replayed here, and loops and calls are not expanded.
The exporter, the source parser and the association of raw text with tree are trusted
boundaries.
-/

namespace FormalRV.CompilerArtifactTests.Loop

def source : FormalRV.QParamQEC.Syntax.SourceFile :=
  { params := ["n"], gadgets := [], progQubits := (some (.var "n")), progBits := (some (.var "n")), progBody := (some (.forRange "i" (.lit 0) (.var "n") (.app (.measP [{ qubit := (.var "i"), kind := .z, reg := .q }] { idx := (.var "i"), reg := .c }) (.cond { idx := (.var "i"), reg := .c } (.frameP [{ qubit := (.var "i"), kind := .x, reg := .q }]))))), codeDecl := (some ("surface", 3)), witnessDecl := (some [("n", 3)]), codes := [] }

def target : FormalRV.QParamQEC.Syntax.File :=
  { params := ["n"], witness := [("n", 3)], codes := [{ name := "Surface", n := 9, k := 1, d := 3, stabs := [(.uniform .x [1, 2]), (.uniform .x [0, 1, 3, 4]), (.uniform .x [4, 5, 7, 8]), (.uniform .x [6, 7]), (.uniform .z [0, 3]), (.uniform .z [1, 2, 4, 5]), (.uniform .z [3, 4, 6, 7]), (.uniform .z [5, 8])], logX := [(.uniform .x [0, 3, 6])], logZ := [(.uniform .z [0, 1, 2])] }], mergedDecls := [("merged1", "Surface", 1)], gadgets := [], progFormals := [(.fam "Surface" (.var "n") "LogicData"), (.fam "Surface" (.lit 0) "LogicalAncilla")], progQ := (some (.var "n")), progC := (some (.add (.var "n") (.add (.mul (.var "n") (.lit 24)) (.mul (.var "n") (.lit 6))))), progAnc := (some (.mul (.var "n") (.lit 31))), body := (.forRange "i" (.lit 0) (.var "n") (.seq (.seq (.seq (.seq (.stmt (.alloc .phys { lo := (.add (.mul (.var "i") (.lit 31)) (.lit 0)), hi := (.add (.mul (.var "i") (.lit 31)) (.lit 1)) })) (.stmt (.prepPlus { lo := (.add (.mul (.var "i") (.lit 31)) (.lit 0)), hi := (.add (.mul (.var "i") (.lit 31)) (.lit 1)) }))) (.stmt (.alloc .phys { lo := (.add (.mul (.var "i") (.lit 31)) (.lit 1)), hi := (.add (.mul (.var "i") (.lit 31)) (.lit 7)) }))) (.seq (.seq (.seq (.seq (.stmt (.mergeOp [{ lfam := "LogicData", patch := (.var "i"), logical := (.lit 0), lkind := .z, boundDepth := 0 }] (some { mty := "merged1", mname := "LogicDataMerged0", manc := { lo := (.add (.mul (.var "i") (.lit 31)) (.lit 0)), hi := (.add (.mul (.var "i") (.lit 31)) (.lit 1)) }, mcheckAnc := { lo := (.add (.mul (.var "i") (.lit 31)) (.lit 1)), hi := (.add (.mul (.var "i") (.lit 31)) (.lit 7)) }, mout := { lo := (.add (.mul (.var "i") (.lit 6)) (.lit 0)), hi := (.add (.mul (.var "i") (.lit 6)) (.lit 6)) }, mcommuting := true }))) (.stmt (.extract (.lit 3) (some { eblk := { fam := "LogicDataMerged0", blk := (.lit 0), log := (.lit 0) }, edst := { lo := (.add (.mul (.var "i") (.lit 24)) (.lit 0)), hi := (.add (.mul (.var "i") (.lit 24)) (.lit 24)) }, eblocks := 1, eanc := (some { lo := (.add (.mul (.var "i") (.lit 31)) (.lit 7)), hi := (.add (.mul (.var "i") (.lit 31)) (.lit 31)) }), eparents := (some [{ lfam := "LogicData", patch := (.var "i"), logical := (.lit 0), lkind := .z, boundDepth := 0 }]) })))) (.stmt (.decode (.lit 3) (some (.cSyn, { lo := (.add (.mul (.var "i") (.lit 24)) (.lit 0)), hi := (.add (.mul (.var "i") (.lit 24)) (.lit 24)) }))))) (.stmt (.decode (.lit 3) (some (.cRec, { lo := (.add (.mul (.var "i") (.lit 6)) (.lit 0)), hi := (.add (.mul (.var "i") (.lit 6)) (.lit 6)) }))))) (.stmt (.split (some { sblk := "LogicDataMerged0", yields := [{ lfam := "LogicData", patch := (.var "i"), logical := (.lit 0), lkind := .z, boundDepth := 0 }] }))))) (.stmt (.condFrame [(.bits .cRec { lo := (.add (.mul (.var "i") (.lit 6)) (.lit 4)), hi := (.add (.mul (.var "i") (.lit 6)) (.lit 6)) } 1)] [{ lfam := "LogicData", patch := (.var "i"), logical := (.lit 0), lkind := .x, boundDepth := 0 }])))), ftotals := { tBits := (.add (.mul (.var "n") (.lit 24)) (.mul (.var "n") (.lit 6))), tAnc := (.mul (.var "n") (.lit 31)), tQubits := (.var "n") } }

def sourceText : Option String :=
  (some "code surface d=3\nparams n\nwitness n=3\n\nprogram[q: n, c: n]:\n  for 0 <= i < n:\n    measure Z data[i] -> c[i]\n    when c[i]:\n      frame X data[i]\n")

def qecText : String :=
  "params  n\nwitness n=3\n\ncodes:\n  Surface [[9,1,3]]:\n    stab    X[1]X[2]\n    stab    X[0]X[1]X[3]X[4]\n    stab    X[4]X[5]X[7]X[8]\n    stab    X[6]X[7]\n    stab    Z[0]Z[3]\n    stab    Z[1]Z[2]Z[4]Z[5]\n    stab    Z[3]Z[4]Z[6]Z[7]\n    stab    Z[5]Z[8]\n    logX[0] X[0]X[3]X[6]\n    logZ[0] Z[0]Z[1]Z[2]\n  merged1 = canonical_product base=Surface factors=1 requires=commuting_factors(P) blocks=distinct(family,block) n=sum(n)+1 k=sum(k)-rank(P_mod_base_checks) distance=unclaimed ancillas=1 checks=(base_checks,P*X[a],X[a]) check_signs=decoded_outcomes check_scope=(P*X[a],X[a]) check_prepare=|+> check_read=X split=Z\n\nprogram[LogicData: n, c: n*31, ancilla: n*31] (Surface[n] LogicData, Surface[0] LogicalAncilla):\n  for 0 <= i < n:\n    alloc ancilla[i*31,i*31 + 1)\n    prepare |+> -> ancilla[i*31,i*31 + 1)\n    alloc ancilla[i*31 + 1,i*31 + 7)\n    merged1 LogicDataMerged0 = merge Z[LogicData[i][0]] with ancilla[i*31,i*31 + 1) checks ancilla[i*31 + 1,i*31 + 7) -> c[i*6,i*6 + 6) commuting=proved\n    extract LogicDataMerged0[0][0] rounds=3 using ancilla[i*31 + 7,i*31 + 31) -> syndrome[i*24,i*24 + 24)\n    decode rounds=3 syndrome[i*24,i*24 + 24)\n    decode rounds=3 c[i*6,i*6 + 6)\n    Z[LogicData[i][0]] = split LogicDataMerged0\n    frame on c[i*6 + 4,i*6 + 6) X[LogicData[i][0]]\n\nresource { merges: 1, extracts: 1, decodes: 2, allocs: 2, magic: 0, frames: 1, ppmrots: 0, log_meas: 0, calls: 0, loops: 1, guards: 0, preps: 0 }\n"

end FormalRV.CompilerArtifactTests.Loop


/-!
# Compiler artifact `FormalRV.CompilerArtifactTests.Encoded`

Generated from the actual OCaml source and target ASTs.
No compilation rule is replayed here, and loops and calls are not expanded.
The exporter, the source parser and the association of raw text with tree are trusted
boundaries.
-/

namespace FormalRV.CompilerArtifactTests.Encoded

def source : FormalRV.QParamQEC.Syntax.SourceFile :=
  { params := ["n"], gadgets := [], progQubits := (some (.lit 1)), progBits := (some (.var "n")), progBody := (some (.forRange "i" (.lit 0) (.var "n") (.app (.measP [{ qubit := (.lit 0), kind := .z, reg := .q }] { idx := (.var "i"), reg := .c }) (.cond { idx := (.var "i"), reg := .c } (.frameP [{ qubit := (.lit 0), kind := .x, reg := .q }]))))), codeDecl := (some ("surface", 1)), witnessDecl := (some [("n", 2)]), codes := [] }

def target : FormalRV.QParamQEC.Syntax.File :=
  { params := ["n"], witness := [("n", 2)], codes := [{ name := "Surface", n := 1, k := 1, d := 1, stabs := [], logX := [(.uniform .x [0])], logZ := [(.uniform .z [0])] }], mergedDecls := [("merged1", "Surface", 1)], gadgets := [], progFormals := [(.fam "Surface" (.lit 1) "LogicData"), (.fam "Surface" (.lit 0) "LogicalAncilla")], progQ := (some (.lit 1)), progC := (some (.add (.var "n") (.mul (.var "n") (.lit 2)))), progAnc := (some (.mul (.var "n") (.lit 3))), body := (.forRange "i" (.lit 0) (.var "n") (.seq (.seq (.seq (.seq (.stmt (.alloc .phys { lo := (.add (.mul (.var "i") (.lit 3)) (.lit 0)), hi := (.add (.mul (.var "i") (.lit 3)) (.lit 1)) })) (.stmt (.prepPlus { lo := (.add (.mul (.var "i") (.lit 3)) (.lit 0)), hi := (.add (.mul (.var "i") (.lit 3)) (.lit 1)) }))) (.stmt (.alloc .phys { lo := (.add (.mul (.var "i") (.lit 3)) (.lit 1)), hi := (.add (.mul (.var "i") (.lit 3)) (.lit 3)) }))) (.seq (.seq (.seq (.seq (.stmt (.mergeOp [{ lfam := "LogicData", patch := (.lit 0), logical := (.lit 0), lkind := .z, boundDepth := 0 }] (some { mty := "merged1", mname := "LogicDataMerged0", manc := { lo := (.add (.mul (.var "i") (.lit 3)) (.lit 0)), hi := (.add (.mul (.var "i") (.lit 3)) (.lit 1)) }, mcheckAnc := { lo := (.add (.mul (.var "i") (.lit 3)) (.lit 1)), hi := (.add (.mul (.var "i") (.lit 3)) (.lit 3)) }, mout := { lo := (.add (.mul (.var "i") (.lit 2)) (.lit 0)), hi := (.add (.mul (.var "i") (.lit 2)) (.lit 2)) }, mcommuting := true }))) (.stmt (.extract (.lit 1) (some { eblk := { fam := "LogicDataMerged0", blk := (.lit 0), log := (.lit 0) }, edst := { lo := (.add (.lit 0) (.lit 0)), hi := (.add (.lit 0) (.lit 0)) }, eblocks := 1, eanc := (some { lo := (.add (.mul (.var "i") (.lit 3)) (.lit 3)), hi := (.add (.mul (.var "i") (.lit 3)) (.lit 3)) }), eparents := (some [{ lfam := "LogicData", patch := (.lit 0), logical := (.lit 0), lkind := .z, boundDepth := 0 }]) })))) (.stmt (.decode (.lit 1) (some (.cSyn, { lo := (.add (.lit 0) (.lit 0)), hi := (.add (.lit 0) (.lit 0)) }))))) (.stmt (.decode (.lit 1) (some (.cRec, { lo := (.add (.mul (.var "i") (.lit 2)) (.lit 0)), hi := (.add (.mul (.var "i") (.lit 2)) (.lit 2)) }))))) (.stmt (.split (some { sblk := "LogicDataMerged0", yields := [{ lfam := "LogicData", patch := (.lit 0), logical := (.lit 0), lkind := .z, boundDepth := 0 }] }))))) (.stmt (.condFrame [(.bits .cRec { lo := (.add (.mul (.var "i") (.lit 2)) (.lit 0)), hi := (.add (.mul (.var "i") (.lit 2)) (.lit 2)) } 1)] [{ lfam := "LogicData", patch := (.lit 0), logical := (.lit 0), lkind := .x, boundDepth := 0 }])))), ftotals := { tBits := (.mul (.var "n") (.lit 2)), tAnc := (.mul (.var "n") (.lit 3)), tQubits := (.lit 1) } }

def sourceText : Option String :=
  (some "code surface d=1\nparams n\nwitness n=2\n\nprogram[q: 1, c: n]:\n  for 0 <= i < n:\n    measure Z data[0] -> c[i]\n    when c[i]:\n      frame X data[0]\n")

def qecText : String :=
  "params  n\nwitness n=2\n\ncodes:\n  Surface [[1,1,1]]:\n    logX[0] X[0]\n    logZ[0] Z[0]\n  merged1 = canonical_product base=Surface factors=1 requires=commuting_factors(P) blocks=distinct(family,block) n=sum(n)+1 k=sum(k)-rank(P_mod_base_checks) distance=unclaimed ancillas=1 checks=(base_checks,P*X[a],X[a]) check_signs=decoded_outcomes check_scope=(P*X[a],X[a]) check_prepare=|+> check_read=X split=Z\n\nprogram[LogicData: 1, c: n*3, ancilla: n*3] (Surface[1] LogicData, Surface[0] LogicalAncilla):\n  for 0 <= i < n:\n    alloc ancilla[i*3,i*3 + 1)\n    prepare |+> -> ancilla[i*3,i*3 + 1)\n    alloc ancilla[i*3 + 1,i*3 + 3)\n    merged1 LogicDataMerged0 = merge Z[LogicData[0][0]] with ancilla[i*3,i*3 + 1) checks ancilla[i*3 + 1,i*3 + 3) -> c[i*2,i*2 + 2) commuting=proved\n    extract LogicDataMerged0[0][0] rounds=1 using ancilla[i*3 + 3,i*3 + 3) -> syndrome[0,0)\n    decode rounds=1 syndrome[0,0)\n    decode rounds=1 c[i*2,i*2 + 2)\n    Z[LogicData[0][0]] = split LogicDataMerged0\n    frame on c[i*2,i*2 + 2) X[LogicData[0][0]]\n\nresource { merges: 1, extracts: 1, decodes: 2, allocs: 2, magic: 0, frames: 1, ppmrots: 0, log_meas: 0, calls: 0, loops: 1, guards: 0, preps: 0 }\n"

end FormalRV.CompilerArtifactTests.Encoded


/-!
# Compiler artifact `FormalRV.CompilerArtifactTests.RepeatPreparation`

Generated from the actual OCaml source and target ASTs.
No compilation rule is replayed here, and loops and calls are not expanded.
The exporter, the source parser and the association of raw text with tree are trusted
boundaries.
-/

namespace FormalRV.CompilerArtifactTests.RepeatPreparation

def source : FormalRV.QParamQEC.Syntax.SourceFile :=
  { params := [], gadgets := [], progQubits := (some (.lit 0)), progBits := (some (.lit 1)), progBody := (some (.app (.prepMagic .tState (.lit 0)) (.app (.prepMagic .yState (.lit 0)) (.measP [{ qubit := (.lit 0), kind := .z, reg := .anc }] { idx := (.lit 0), reg := .c })))), codeDecl := (some ("surface", 1)), witnessDecl := none, codes := [] }

def target : FormalRV.QParamQEC.Syntax.File :=
  { params := [], witness := [], codes := [{ name := "Surface", n := 1, k := 1, d := 1, stabs := [], logX := [(.uniform .x [0])], logZ := [(.uniform .z [0])] }], mergedDecls := [("merged1", "Surface", 1)], gadgets := [], progFormals := [(.fam "Surface" (.lit 0) "LogicData"), (.fam "Surface" (.lit 2) "LogicalAncilla")], progQ := (some (.lit 0)), progC := (some (.lit 2)), progAnc := (some (.lit 3)), body := (.seq (.seq (.stmt (.alloc .logical { lo := (.lit 0), hi := (.lit 1) })) (.stmt (.magic .tState (.lit 1) (some { lo := (.lit 0), hi := (.lit 1) })))) (.seq (.seq (.stmt (.alloc .logical { lo := (.lit 1), hi := (.lit 2) })) (.stmt (.prepState .yPlus { lo := (.lit 1), hi := (.lit 2) }))) (.seq (.seq (.seq (.stmt (.alloc .phys { lo := (.lit 0), hi := (.lit 1) })) (.stmt (.prepPlus { lo := (.lit 0), hi := (.lit 1) }))) (.stmt (.alloc .phys { lo := (.lit 1), hi := (.lit 3) }))) (.seq (.seq (.seq (.seq (.stmt (.mergeOp [{ lfam := "LogicalAncilla", patch := (.lit 1), logical := (.lit 0), lkind := .z, boundDepth := 0 }] (some { mty := "merged1", mname := "LogicDataMerged0", manc := { lo := (.lit 0), hi := (.lit 1) }, mcheckAnc := { lo := (.lit 1), hi := (.lit 3) }, mout := { lo := (.lit 0), hi := (.lit 2) }, mcommuting := true }))) (.stmt (.extract (.lit 1) (some { eblk := { fam := "LogicDataMerged0", blk := (.lit 0), log := (.lit 0) }, edst := { lo := (.lit 0), hi := (.lit 0) }, eblocks := 1, eanc := (some { lo := (.lit 3), hi := (.lit 3) }), eparents := (some [{ lfam := "LogicalAncilla", patch := (.lit 1), logical := (.lit 0), lkind := .z, boundDepth := 0 }]) })))) (.stmt (.decode (.lit 1) (some (.cSyn, { lo := (.lit 0), hi := (.lit 0) }))))) (.stmt (.decode (.lit 1) (some (.cRec, { lo := (.lit 0), hi := (.lit 2) }))))) (.stmt (.split (some { sblk := "LogicDataMerged0", yields := [{ lfam := "LogicalAncilla", patch := (.lit 1), logical := (.lit 0), lkind := .z, boundDepth := 0 }] }))))))), ftotals := { tBits := (.lit 2), tAnc := (.lit 3), tQubits := (.lit 0) } }

def sourceText : Option String :=
  (some "code surface d=1\n\nprogram[q: 0, c: 1]:\n  prepare |T> -> ancilla[0]\n  prepare |Y+> -> ancilla[0]\n  measure Z ancilla[0] -> c[0]\n")

def qecText : String :=
  "\ncodes:\n  Surface [[1,1,1]]:\n    logX[0] X[0]\n    logZ[0] Z[0]\n  merged1 = canonical_product base=Surface factors=1 requires=commuting_factors(P) blocks=distinct(family,block) n=sum(n)+1 k=sum(k)-rank(P_mod_base_checks) distance=unclaimed ancillas=1 checks=(base_checks,P*X[a],X[a]) check_signs=decoded_outcomes check_scope=(P*X[a],X[a]) check_prepare=|+> check_read=X split=Z\n\nprogram[LogicData: 0, c: 2, ancilla: 3] (Surface[0] LogicData, Surface[2] LogicalAncilla):\n  alloc LogicalAncilla[0,1)\n  1 magic |T> -> LogicalAncilla[0,1)\n  alloc LogicalAncilla[1,2)\n  prepare |Y+> -> LogicalAncilla[1,2)\n  alloc ancilla[0,1)\n  prepare |+> -> ancilla[0,1)\n  alloc ancilla[1,3)\n  merged1 LogicDataMerged0 = merge Z[LogicalAncilla[1][0]] with ancilla[0,1) checks ancilla[1,3) -> c[0,2) commuting=proved\n  extract LogicDataMerged0[0][0] rounds=1 using ancilla[3,3) -> syndrome[0,0)\n  decode rounds=1 syndrome[0,0)\n  decode rounds=1 c[0,2)\n  Z[LogicalAncilla[1][0]] = split LogicDataMerged0\n\nresource { merges: 1, extracts: 1, decodes: 2, allocs: 4, magic: 1, frames: 0, ppmrots: 0, log_meas: 0, calls: 0, loops: 0, guards: 0, preps: 1 }\n"

end FormalRV.CompilerArtifactTests.RepeatPreparation


/-!
# Compiler artifact `FormalRV.CompilerArtifactTests.GuardedPreparation`

Generated from the actual OCaml source and target ASTs.
No compilation rule is replayed here, and loops and calls are not expanded.
The exporter, the source parser and the association of raw text with tree are trusted
boundaries.
-/

namespace FormalRV.CompilerArtifactTests.GuardedPreparation

def source : FormalRV.QParamQEC.Syntax.SourceFile :=
  { params := [], gadgets := [], progQubits := (some (.lit 1)), progBits := (some (.lit 2)), progBody := (some (.app (.measP [{ qubit := (.lit 0), kind := .z, reg := .q }] { idx := (.lit 0), reg := .c }) (.app (.cond { idx := (.lit 0), reg := .c } (.prepMagic .yState (.lit 0))) (.app (.prepMagic .tState (.lit 1)) (.measP [{ qubit := (.lit 1), kind := .z, reg := .anc }] { idx := (.lit 1), reg := .c }))))), codeDecl := (some ("surface", 1)), witnessDecl := none, codes := [] }

def target : FormalRV.QParamQEC.Syntax.File :=
  { params := [], witness := [], codes := [{ name := "Surface", n := 1, k := 1, d := 1, stabs := [], logX := [(.uniform .x [0])], logZ := [(.uniform .z [0])] }], mergedDecls := [("merged1", "Surface", 1)], gadgets := [], progFormals := [(.fam "Surface" (.lit 1) "LogicData"), (.fam "Surface" (.lit 2) "LogicalAncilla")], progQ := (some (.lit 1)), progC := (some (.lit 4)), progAnc := (some (.lit 6)), body := (.seq (.seq (.seq (.seq (.stmt (.alloc .phys { lo := (.lit 0), hi := (.lit 1) })) (.stmt (.prepPlus { lo := (.lit 0), hi := (.lit 1) }))) (.stmt (.alloc .phys { lo := (.lit 1), hi := (.lit 3) }))) (.seq (.seq (.seq (.seq (.stmt (.mergeOp [{ lfam := "LogicData", patch := (.lit 0), logical := (.lit 0), lkind := .z, boundDepth := 0 }] (some { mty := "merged1", mname := "LogicDataMerged0", manc := { lo := (.lit 0), hi := (.lit 1) }, mcheckAnc := { lo := (.lit 1), hi := (.lit 3) }, mout := { lo := (.lit 0), hi := (.lit 2) }, mcommuting := true }))) (.stmt (.extract (.lit 1) (some { eblk := { fam := "LogicDataMerged0", blk := (.lit 0), log := (.lit 0) }, edst := { lo := (.lit 0), hi := (.lit 0) }, eblocks := 1, eanc := (some { lo := (.lit 3), hi := (.lit 3) }), eparents := (some [{ lfam := "LogicData", patch := (.lit 0), logical := (.lit 0), lkind := .z, boundDepth := 0 }]) })))) (.stmt (.decode (.lit 1) (some (.cSyn, { lo := (.lit 0), hi := (.lit 0) }))))) (.stmt (.decode (.lit 1) (some (.cRec, { lo := (.lit 0), hi := (.lit 2) }))))) (.stmt (.split (some { sblk := "LogicDataMerged0", yields := [{ lfam := "LogicData", patch := (.lit 0), logical := (.lit 0), lkind := .z, boundDepth := 0 }] }))))) (.seq (.guard [(.bits .cRec { lo := (.lit 0), hi := (.lit 2) } 0)] (.seq (.stmt (.alloc .logical { lo := (.lit 0), hi := (.lit 1) })) (.stmt (.prepState .yPlus { lo := (.lit 0), hi := (.lit 1) })))) (.seq (.seq (.stmt (.alloc .logical { lo := (.lit 1), hi := (.lit 2) })) (.stmt (.magic .tState (.lit 1) (some { lo := (.lit 1), hi := (.lit 2) })))) (.seq (.seq (.seq (.stmt (.alloc .phys { lo := (.lit 3), hi := (.lit 4) })) (.stmt (.prepPlus { lo := (.lit 3), hi := (.lit 4) }))) (.stmt (.alloc .phys { lo := (.lit 4), hi := (.lit 6) }))) (.seq (.seq (.seq (.seq (.stmt (.mergeOp [{ lfam := "LogicalAncilla", patch := (.lit 1), logical := (.lit 0), lkind := .z, boundDepth := 0 }] (some { mty := "merged1", mname := "LogicDataMerged1", manc := { lo := (.lit 3), hi := (.lit 4) }, mcheckAnc := { lo := (.lit 4), hi := (.lit 6) }, mout := { lo := (.lit 2), hi := (.lit 4) }, mcommuting := true }))) (.stmt (.extract (.lit 1) (some { eblk := { fam := "LogicDataMerged1", blk := (.lit 0), log := (.lit 0) }, edst := { lo := (.lit 0), hi := (.lit 0) }, eblocks := 1, eanc := (some { lo := (.lit 6), hi := (.lit 6) }), eparents := (some [{ lfam := "LogicalAncilla", patch := (.lit 1), logical := (.lit 0), lkind := .z, boundDepth := 0 }]) })))) (.stmt (.decode (.lit 1) (some (.cSyn, { lo := (.lit 0), hi := (.lit 0) }))))) (.stmt (.decode (.lit 1) (some (.cRec, { lo := (.lit 2), hi := (.lit 4) }))))) (.stmt (.split (some { sblk := "LogicDataMerged1", yields := [{ lfam := "LogicalAncilla", patch := (.lit 1), logical := (.lit 0), lkind := .z, boundDepth := 0 }] })))))))), ftotals := { tBits := (.lit 4), tAnc := (.lit 6), tQubits := (.lit 1) } }

def sourceText : Option String :=
  (some "code surface d=1\nprogram[q: 1, c: 2]:\n  measure Z data[0] -> c[0]\n  when c[0]:\n    prepare |Y+> -> ancilla[0]\n  prepare |T> -> ancilla[1]\n  measure Z ancilla[1] -> c[1]\n")

def qecText : String :=
  "\ncodes:\n  Surface [[1,1,1]]:\n    logX[0] X[0]\n    logZ[0] Z[0]\n  merged1 = canonical_product base=Surface factors=1 requires=commuting_factors(P) blocks=distinct(family,block) n=sum(n)+1 k=sum(k)-rank(P_mod_base_checks) distance=unclaimed ancillas=1 checks=(base_checks,P*X[a],X[a]) check_signs=decoded_outcomes check_scope=(P*X[a],X[a]) check_prepare=|+> check_read=X split=Z\n\nprogram[LogicData: 1, c: 4, ancilla: 6] (Surface[1] LogicData, Surface[2] LogicalAncilla):\n  alloc ancilla[0,1)\n  prepare |+> -> ancilla[0,1)\n  alloc ancilla[1,3)\n  merged1 LogicDataMerged0 = merge Z[LogicData[0][0]] with ancilla[0,1) checks ancilla[1,3) -> c[0,2) commuting=proved\n  extract LogicDataMerged0[0][0] rounds=1 using ancilla[3,3) -> syndrome[0,0)\n  decode rounds=1 syndrome[0,0)\n  decode rounds=1 c[0,2)\n  Z[LogicData[0][0]] = split LogicDataMerged0\n  when c[0,2):\n    alloc LogicalAncilla[0,1)\n    prepare |Y+> -> LogicalAncilla[0,1)\n  alloc LogicalAncilla[1,2)\n  1 magic |T> -> LogicalAncilla[1,2)\n  alloc ancilla[3,4)\n  prepare |+> -> ancilla[3,4)\n  alloc ancilla[4,6)\n  merged1 LogicDataMerged1 = merge Z[LogicalAncilla[1][0]] with ancilla[3,4) checks ancilla[4,6) -> c[2,4) commuting=proved\n  extract LogicDataMerged1[0][0] rounds=1 using ancilla[6,6) -> syndrome[0,0)\n  decode rounds=1 syndrome[0,0)\n  decode rounds=1 c[2,4)\n  Z[LogicalAncilla[1][0]] = split LogicDataMerged1\n\nresource { merges: 2, extracts: 2, decodes: 4, allocs: 6, magic: 1, frames: 0, ppmrots: 0, log_meas: 0, calls: 0, loops: 0, guards: 1, preps: 1 }\n"

end FormalRV.CompilerArtifactTests.GuardedPreparation


/-!
# Compiler artifact `FormalRV.CompilerArtifactTests.GuardedOverwrite`

Generated from the actual OCaml source and target ASTs.
No compilation rule is replayed here, and loops and calls are not expanded.
The exporter, the source parser and the association of raw text with tree are trusted
boundaries.
-/

namespace FormalRV.CompilerArtifactTests.GuardedOverwrite

def source : FormalRV.QParamQEC.Syntax.SourceFile :=
  { params := [], gadgets := [], progQubits := (some (.lit 0)), progBits := (some (.lit 1)), progBody := (some (.app (.prepMagic .tState (.lit 0)) (.app (.measP [{ qubit := (.lit 0), kind := .z, reg := .anc }] { idx := (.lit 0), reg := .c }) (.cond { idx := (.lit 0), reg := .c } (.prepMagic .yState (.lit 0)))))), codeDecl := (some ("surface", 1)), witnessDecl := none, codes := [] }

def target : FormalRV.QParamQEC.Syntax.File :=
  { params := [], witness := [], codes := [{ name := "Surface", n := 1, k := 1, d := 1, stabs := [], logX := [(.uniform .x [0])], logZ := [(.uniform .z [0])] }], mergedDecls := [("merged1", "Surface", 1)], gadgets := [], progFormals := [(.fam "Surface" (.lit 0) "LogicData"), (.fam "Surface" (.lit 2) "LogicalAncilla")], progQ := (some (.lit 0)), progC := (some (.lit 2)), progAnc := (some (.lit 3)), body := (.seq (.seq (.stmt (.alloc .logical { lo := (.lit 0), hi := (.lit 1) })) (.stmt (.magic .tState (.lit 1) (some { lo := (.lit 0), hi := (.lit 1) })))) (.seq (.seq (.seq (.seq (.stmt (.alloc .phys { lo := (.lit 0), hi := (.lit 1) })) (.stmt (.prepPlus { lo := (.lit 0), hi := (.lit 1) }))) (.stmt (.alloc .phys { lo := (.lit 1), hi := (.lit 3) }))) (.seq (.seq (.seq (.seq (.stmt (.mergeOp [{ lfam := "LogicalAncilla", patch := (.lit 0), logical := (.lit 0), lkind := .z, boundDepth := 0 }] (some { mty := "merged1", mname := "LogicDataMerged0", manc := { lo := (.lit 0), hi := (.lit 1) }, mcheckAnc := { lo := (.lit 1), hi := (.lit 3) }, mout := { lo := (.lit 0), hi := (.lit 2) }, mcommuting := true }))) (.stmt (.extract (.lit 1) (some { eblk := { fam := "LogicDataMerged0", blk := (.lit 0), log := (.lit 0) }, edst := { lo := (.lit 0), hi := (.lit 0) }, eblocks := 1, eanc := (some { lo := (.lit 3), hi := (.lit 3) }), eparents := (some [{ lfam := "LogicalAncilla", patch := (.lit 0), logical := (.lit 0), lkind := .z, boundDepth := 0 }]) })))) (.stmt (.decode (.lit 1) (some (.cSyn, { lo := (.lit 0), hi := (.lit 0) }))))) (.stmt (.decode (.lit 1) (some (.cRec, { lo := (.lit 0), hi := (.lit 2) }))))) (.stmt (.split (some { sblk := "LogicDataMerged0", yields := [{ lfam := "LogicalAncilla", patch := (.lit 0), logical := (.lit 0), lkind := .z, boundDepth := 0 }] }))))) (.guard [(.bits .cRec { lo := (.lit 0), hi := (.lit 2) } 0)] (.seq (.stmt (.alloc .logical { lo := (.lit 1), hi := (.lit 2) })) (.stmt (.prepState .yPlus { lo := (.lit 1), hi := (.lit 2) })))))), ftotals := { tBits := (.lit 2), tAnc := (.lit 3), tQubits := (.lit 0) } }

def sourceText : Option String :=
  (some "code surface d=1\nprogram[q: 0, c: 1]:\n  prepare |T> -> ancilla[0]\n  measure Z ancilla[0] -> c[0]\n  when c[0]:\n    prepare |Y+> -> ancilla[0]\n")

def qecText : String :=
  "\ncodes:\n  Surface [[1,1,1]]:\n    logX[0] X[0]\n    logZ[0] Z[0]\n  merged1 = canonical_product base=Surface factors=1 requires=commuting_factors(P) blocks=distinct(family,block) n=sum(n)+1 k=sum(k)-rank(P_mod_base_checks) distance=unclaimed ancillas=1 checks=(base_checks,P*X[a],X[a]) check_signs=decoded_outcomes check_scope=(P*X[a],X[a]) check_prepare=|+> check_read=X split=Z\n\nprogram[LogicData: 0, c: 2, ancilla: 3] (Surface[0] LogicData, Surface[2] LogicalAncilla):\n  alloc LogicalAncilla[0,1)\n  1 magic |T> -> LogicalAncilla[0,1)\n  alloc ancilla[0,1)\n  prepare |+> -> ancilla[0,1)\n  alloc ancilla[1,3)\n  merged1 LogicDataMerged0 = merge Z[LogicalAncilla[0][0]] with ancilla[0,1) checks ancilla[1,3) -> c[0,2) commuting=proved\n  extract LogicDataMerged0[0][0] rounds=1 using ancilla[3,3) -> syndrome[0,0)\n  decode rounds=1 syndrome[0,0)\n  decode rounds=1 c[0,2)\n  Z[LogicalAncilla[0][0]] = split LogicDataMerged0\n  when c[0,2):\n    alloc LogicalAncilla[1,2)\n    prepare |Y+> -> LogicalAncilla[1,2)\n\nresource { merges: 1, extracts: 1, decodes: 2, allocs: 4, magic: 1, frames: 0, ppmrots: 0, log_meas: 0, calls: 0, loops: 0, guards: 1, preps: 1 }\n"

end FormalRV.CompilerArtifactTests.GuardedOverwrite


/-!
# Compiler artifact `FormalRV.CompilerArtifactTests.GeneralCode`

Generated from the actual OCaml source and target ASTs.
No compilation rule is replayed here, and loops and calls are not expanded.
The exporter, the source parser and the association of raw text with tree are trusted
boundaries.
-/

namespace FormalRV.CompilerArtifactTests.GeneralCode

def source : FormalRV.QParamQEC.Syntax.SourceFile :=
  { params := [], gadgets := [], progQubits := (some (.lit 1)), progBits := (some (.lit 1)), progBody := (some (.app (.measP [{ qubit := (.lit 0), kind := .z, reg := .q }] { idx := (.lit 0), reg := .c }) (.cond { idx := (.lit 0), reg := .c } (.frameP [{ qubit := (.lit 0), kind := .x, reg := .q }])))), codeDecl := (some ("FiveQubit", 3)), witnessDecl := none, codes := [{ name := "FiveQubit", n := 5, k := 1, d := 3, stabs := [{ negative := false, sites := [(0, .x), (1, .z), (2, .z), (3, .x)] }, { negative := false, sites := [(1, .x), (2, .z), (3, .z), (4, .x)] }, { negative := false, sites := [(0, .x), (2, .x), (3, .z), (4, .z)] }, { negative := false, sites := [(0, .z), (1, .x), (3, .x), (4, .z)] }], logX := [(.uniform .x [0, 1, 2, 3, 4])], logZ := [(.uniform .z [0, 1, 2, 3, 4])] }] }

def target : FormalRV.QParamQEC.Syntax.File :=
  { params := [], witness := [], codes := [{ name := "FiveQubit", n := 5, k := 1, d := 3, stabs := [{ negative := false, sites := [(0, .x), (1, .z), (2, .z), (3, .x)] }, { negative := false, sites := [(1, .x), (2, .z), (3, .z), (4, .x)] }, { negative := false, sites := [(0, .x), (2, .x), (3, .z), (4, .z)] }, { negative := false, sites := [(0, .z), (1, .x), (3, .x), (4, .z)] }], logX := [(.uniform .x [0, 1, 2, 3, 4])], logZ := [(.uniform .z [0, 1, 2, 3, 4])] }], mergedDecls := [("merged1", "FiveQubit", 1)], gadgets := [], progFormals := [(.fam "FiveQubit" (.lit 1) "LogicData"), (.fam "FiveQubit" (.lit 0) "LogicalAncilla")], progQ := (some (.lit 1)), progC := (some (.lit 12)), progAnc := (some (.lit 19)), body := (.seq (.seq (.seq (.seq (.stmt (.alloc .phys { lo := (.lit 0), hi := (.lit 1) })) (.stmt (.prepPlus { lo := (.lit 0), hi := (.lit 1) }))) (.stmt (.alloc .phys { lo := (.lit 1), hi := (.lit 7) }))) (.seq (.seq (.seq (.seq (.stmt (.mergeOp [{ lfam := "LogicData", patch := (.lit 0), logical := (.lit 0), lkind := .z, boundDepth := 0 }] (some { mty := "merged1", mname := "LogicDataMerged0", manc := { lo := (.lit 0), hi := (.lit 1) }, mcheckAnc := { lo := (.lit 1), hi := (.lit 7) }, mout := { lo := (.lit 0), hi := (.lit 6) }, mcommuting := true }))) (.stmt (.extract (.lit 3) (some { eblk := { fam := "LogicDataMerged0", blk := (.lit 0), log := (.lit 0) }, edst := { lo := (.lit 0), hi := (.lit 12) }, eblocks := 1, eanc := (some { lo := (.lit 7), hi := (.lit 19) }), eparents := (some [{ lfam := "LogicData", patch := (.lit 0), logical := (.lit 0), lkind := .z, boundDepth := 0 }]) })))) (.stmt (.decode (.lit 3) (some (.cSyn, { lo := (.lit 0), hi := (.lit 12) }))))) (.stmt (.decode (.lit 3) (some (.cRec, { lo := (.lit 0), hi := (.lit 6) }))))) (.stmt (.split (some { sblk := "LogicDataMerged0", yields := [{ lfam := "LogicData", patch := (.lit 0), logical := (.lit 0), lkind := .z, boundDepth := 0 }] }))))) (.stmt (.condFrame [(.bits .cRec { lo := (.lit 4), hi := (.lit 6) } 0)] [{ lfam := "LogicData", patch := (.lit 0), logical := (.lit 0), lkind := .x, boundDepth := 0 }]))), ftotals := { tBits := (.lit 12), tAnc := (.lit 19), tQubits := (.lit 1) } }

def sourceText : Option String :=
  (some "code FiveQubit d=3\ncodes:\n  FiveQubit [[5,1,3]]:\n    stab    X[0]Z[1]Z[2]X[3]\n    stab    X[1]Z[2]Z[3]X[4]\n    stab    X[0]X[2]Z[3]Z[4]\n    stab    Z[0]X[1]X[3]Z[4]\n    logX[0] X[0]X[1]X[2]X[3]X[4]\n    logZ[0] Z[0]Z[1]Z[2]Z[3]Z[4]\n\nprogram[q: 1, c: 1]:\n  measure Z data[0] -> c[0]\n  when c[0]:\n    frame X data[0]\n")

def qecText : String :=
  "\ncodes:\n  FiveQubit [[5,1,3]]:\n    stab    X[0]Z[1]Z[2]X[3]\n    stab    X[1]Z[2]Z[3]X[4]\n    stab    X[0]X[2]Z[3]Z[4]\n    stab    Z[0]X[1]X[3]Z[4]\n    logX[0] X[0]X[1]X[2]X[3]X[4]\n    logZ[0] Z[0]Z[1]Z[2]Z[3]Z[4]\n  merged1 = canonical_product base=FiveQubit factors=1 requires=commuting_factors(P) blocks=distinct(family,block) n=sum(n)+1 k=sum(k)-rank(P_mod_base_checks) distance=unclaimed ancillas=1 checks=(base_checks,P*X[a],X[a]) check_signs=decoded_outcomes check_scope=(P*X[a],X[a]) check_prepare=|+> check_read=X split=Z\n\nprogram[LogicData: 1, c: 12, ancilla: 19] (FiveQubit[1] LogicData, FiveQubit[0] LogicalAncilla):\n  alloc ancilla[0,1)\n  prepare |+> -> ancilla[0,1)\n  alloc ancilla[1,7)\n  merged1 LogicDataMerged0 = merge Z[LogicData[0][0]] with ancilla[0,1) checks ancilla[1,7) -> c[0,6) commuting=proved\n  extract LogicDataMerged0[0][0] rounds=3 using ancilla[7,19) -> syndrome[0,12)\n  decode rounds=3 syndrome[0,12)\n  decode rounds=3 c[0,6)\n  Z[LogicData[0][0]] = split LogicDataMerged0\n  frame on c[4,6) X[LogicData[0][0]]\n\nresource { merges: 1, extracts: 1, decodes: 2, allocs: 2, magic: 0, frames: 1, ppmrots: 0, log_meas: 0, calls: 0, loops: 0, guards: 0, preps: 0 }\n"

end FormalRV.CompilerArtifactTests.GeneralCode
