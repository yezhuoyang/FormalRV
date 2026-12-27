import FormalRV.QParamQEC.Syntax

/-!
# Compiler artifact `FormalRV.CompilerExportTests.RotationPositive`

Generated from the actual OCaml source and target ASTs.
No compilation rule is replayed here, and loops and calls are not expanded.
The exporter, the source parser and the association of raw text with tree are trusted
boundaries.
-/

namespace FormalRV.CompilerExportTests.RotationPositive

def source : FormalRV.QParamQEC.Syntax.SourceFile :=
  { params := ["e"], gadgets := [], progQubits := (some (.lit 3)), progBits := (some (.lit 8)), progBody := (some (.ppmRot false [{ qubit := (.lit 0), kind := .x, reg := .q }, { qubit := (.lit 1), kind := .y, reg := .q }, { qubit := (.lit 2), kind := .z, reg := .q }] (.var "e") (.lit 5) (.lit 0) (.lit 2) (.lit 0) (.lit 4))), codeDecl := (some ("surface", 3)), witnessDecl := none, codes := [] }

def target : FormalRV.QParamQEC.Syntax.File :=
  { params := ["e"], witness := [], codes := [{ name := "Surface", n := 9, k := 1, d := 3, stabs := [(.uniform .x [1, 2]), (.uniform .x [0, 1, 3, 4]), (.uniform .x [4, 5, 7, 8]), (.uniform .x [6, 7]), (.uniform .z [0, 3]), (.uniform .z [1, 2, 4, 5]), (.uniform .z [3, 4, 6, 7]), (.uniform .z [5, 8])], logX := [(.uniform .x [0, 3, 6])], logZ := [(.uniform .z [0, 1, 2])] }], mergedDecls := [], gadgets := [], progFormals := [(.fam "Surface" (.lit 3) "LogicData"), (.fam "Surface" (.lit 0) "LogicalAncilla")], progQ := (some (.lit 3)), progC := (some (.lit 8)), progAnc := (some (.lit 2)), body := (.stmt (.ppmRot { rneg := false, raxis := [{ lfam := "LogicData", patch := (.lit 0), logical := (.lit 0), lkind := .x, boundDepth := 0 }, { lfam := "LogicData", patch := (.lit 1), logical := (.lit 0), lkind := .y, boundDepth := 0 }, { lfam := "LogicData", patch := (.lit 2), logical := (.lit 0), lkind := .z, boundDepth := 0 }], rcommuting := true, rexp := (.var "e"), rmagic := (.lit 5), ranc := { lo := (.lit 0), hi := (.lit 2) }, rbits := { lo := (.lit 0), hi := (.lit 4) }, rrounds := (.lit 3) })), ftotals := { tBits := (.lit 4), tAnc := (.lit 2), tQubits := (.lit 3) } }

def sourceText : Option String :=
  none

def qecText : String :=
  "params  e\n\ncodes:\n  Surface [[9,1,3]]:\n    stab    X[1]X[2]\n    stab    X[0]X[1]X[3]X[4]\n    stab    X[4]X[5]X[7]X[8]\n    stab    X[6]X[7]\n    stab    Z[0]Z[3]\n    stab    Z[1]Z[2]Z[4]Z[5]\n    stab    Z[3]Z[4]Z[6]Z[7]\n    stab    Z[5]Z[8]\n    logX[0] X[0]X[3]X[6]\n    logZ[0] Z[0]Z[1]Z[2]\n\nprogram[LogicData: 3, c: 8, ancilla: 2] (Surface[3] LogicData, Surface[0] LogicalAncilla):\n  ppmrot(pi/2^e) X[LogicData[0][0]] Y[LogicData[1][0]] Z[LogicData[2][0]] with 5 magic states rounds=3 ancilla[0,2) c[0,4) requires=commuting_factors(P) commuting=proved\n\nresource { merges: 0, extracts: 0, decodes: 0, allocs: 0, magic: 0, frames: 0, ppmrots: 1, log_meas: 0, calls: 0, loops: 0, guards: 0, preps: 0 }\n"

end FormalRV.CompilerExportTests.RotationPositive


/-!
# Compiler artifact `FormalRV.CompilerExportTests.RotationNegative`

Generated from the actual OCaml source and target ASTs.
No compilation rule is replayed here, and loops and calls are not expanded.
The exporter, the source parser and the association of raw text with tree are trusted
boundaries.
-/

namespace FormalRV.CompilerExportTests.RotationNegative

def source : FormalRV.QParamQEC.Syntax.SourceFile :=
  { params := ["e"], gadgets := [], progQubits := (some (.lit 3)), progBits := (some (.lit 8)), progBody := (some (.ppmRot true [{ qubit := (.lit 0), kind := .x, reg := .q }, { qubit := (.lit 1), kind := .y, reg := .q }, { qubit := (.lit 2), kind := .z, reg := .q }] (.var "e") (.lit 5) (.lit 0) (.lit 2) (.lit 0) (.lit 4))), codeDecl := (some ("surface", 3)), witnessDecl := none, codes := [] }

def target : FormalRV.QParamQEC.Syntax.File :=
  { params := ["e"], witness := [], codes := [{ name := "Surface", n := 9, k := 1, d := 3, stabs := [(.uniform .x [1, 2]), (.uniform .x [0, 1, 3, 4]), (.uniform .x [4, 5, 7, 8]), (.uniform .x [6, 7]), (.uniform .z [0, 3]), (.uniform .z [1, 2, 4, 5]), (.uniform .z [3, 4, 6, 7]), (.uniform .z [5, 8])], logX := [(.uniform .x [0, 3, 6])], logZ := [(.uniform .z [0, 1, 2])] }], mergedDecls := [], gadgets := [], progFormals := [(.fam "Surface" (.lit 3) "LogicData"), (.fam "Surface" (.lit 0) "LogicalAncilla")], progQ := (some (.lit 3)), progC := (some (.lit 8)), progAnc := (some (.lit 2)), body := (.stmt (.ppmRot { rneg := true, raxis := [{ lfam := "LogicData", patch := (.lit 0), logical := (.lit 0), lkind := .x, boundDepth := 0 }, { lfam := "LogicData", patch := (.lit 1), logical := (.lit 0), lkind := .y, boundDepth := 0 }, { lfam := "LogicData", patch := (.lit 2), logical := (.lit 0), lkind := .z, boundDepth := 0 }], rcommuting := true, rexp := (.var "e"), rmagic := (.lit 5), ranc := { lo := (.lit 0), hi := (.lit 2) }, rbits := { lo := (.lit 0), hi := (.lit 4) }, rrounds := (.lit 3) })), ftotals := { tBits := (.lit 4), tAnc := (.lit 2), tQubits := (.lit 3) } }

def sourceText : Option String :=
  none

def qecText : String :=
  "params  e\n\ncodes:\n  Surface [[9,1,3]]:\n    stab    X[1]X[2]\n    stab    X[0]X[1]X[3]X[4]\n    stab    X[4]X[5]X[7]X[8]\n    stab    X[6]X[7]\n    stab    Z[0]Z[3]\n    stab    Z[1]Z[2]Z[4]Z[5]\n    stab    Z[3]Z[4]Z[6]Z[7]\n    stab    Z[5]Z[8]\n    logX[0] X[0]X[3]X[6]\n    logZ[0] Z[0]Z[1]Z[2]\n\nprogram[LogicData: 3, c: 8, ancilla: 2] (Surface[3] LogicData, Surface[0] LogicalAncilla):\n  ppmrot(-pi/2^e) X[LogicData[0][0]] Y[LogicData[1][0]] Z[LogicData[2][0]] with 5 magic states rounds=3 ancilla[0,2) c[0,4) requires=commuting_factors(P) commuting=proved\n\nresource { merges: 0, extracts: 0, decodes: 0, allocs: 0, magic: 0, frames: 0, ppmrots: 1, log_meas: 0, calls: 0, loops: 0, guards: 0, preps: 0 }\n"

end FormalRV.CompilerExportTests.RotationNegative


/-!
# Compiler artifact `FormalRV.CompilerExportTests.RotationIdentity`

Generated from the actual OCaml source and target ASTs.
No compilation rule is replayed here, and loops and calls are not expanded.
The exporter, the source parser and the association of raw text with tree are trusted
boundaries.
-/

namespace FormalRV.CompilerExportTests.RotationIdentity

def source : FormalRV.QParamQEC.Syntax.SourceFile :=
  { params := ["e"], gadgets := [], progQubits := (some (.lit 3)), progBits := (some (.lit 8)), progBody := (some (.ppmRot false [{ qubit := (.lit 0), kind := .y, reg := .q }, { qubit := (.lit 0), kind := .y, reg := .q }] (.var "e") (.lit 5) (.lit 0) (.lit 2) (.lit 0) (.lit 4))), codeDecl := (some ("surface", 3)), witnessDecl := none, codes := [] }

def target : FormalRV.QParamQEC.Syntax.File :=
  { params := ["e"], witness := [], codes := [{ name := "Surface", n := 9, k := 1, d := 3, stabs := [(.uniform .x [1, 2]), (.uniform .x [0, 1, 3, 4]), (.uniform .x [4, 5, 7, 8]), (.uniform .x [6, 7]), (.uniform .z [0, 3]), (.uniform .z [1, 2, 4, 5]), (.uniform .z [3, 4, 6, 7]), (.uniform .z [5, 8])], logX := [(.uniform .x [0, 3, 6])], logZ := [(.uniform .z [0, 1, 2])] }], mergedDecls := [], gadgets := [], progFormals := [(.fam "Surface" (.lit 3) "LogicData"), (.fam "Surface" (.lit 0) "LogicalAncilla")], progQ := (some (.lit 3)), progC := (some (.lit 8)), progAnc := (some (.lit 2)), body := (.stmt (.ppmRot { rneg := false, raxis := [{ lfam := "LogicData", patch := (.lit 0), logical := (.lit 0), lkind := .y, boundDepth := 0 }, { lfam := "LogicData", patch := (.lit 0), logical := (.lit 0), lkind := .y, boundDepth := 0 }], rcommuting := true, rexp := (.var "e"), rmagic := (.lit 5), ranc := { lo := (.lit 0), hi := (.lit 2) }, rbits := { lo := (.lit 0), hi := (.lit 4) }, rrounds := (.lit 3) })), ftotals := { tBits := (.lit 4), tAnc := (.lit 2), tQubits := (.lit 1) } }

def sourceText : Option String :=
  none

def qecText : String :=
  "params  e\n\ncodes:\n  Surface [[9,1,3]]:\n    stab    X[1]X[2]\n    stab    X[0]X[1]X[3]X[4]\n    stab    X[4]X[5]X[7]X[8]\n    stab    X[6]X[7]\n    stab    Z[0]Z[3]\n    stab    Z[1]Z[2]Z[4]Z[5]\n    stab    Z[3]Z[4]Z[6]Z[7]\n    stab    Z[5]Z[8]\n    logX[0] X[0]X[3]X[6]\n    logZ[0] Z[0]Z[1]Z[2]\n\nprogram[LogicData: 3, c: 8, ancilla: 2] (Surface[3] LogicData, Surface[0] LogicalAncilla):\n  ppmrot(pi/2^e) Y[LogicData[0][0]] Y[LogicData[0][0]] with 5 magic states rounds=3 ancilla[0,2) c[0,4) requires=commuting_factors(P) commuting=proved\n\nresource { merges: 0, extracts: 0, decodes: 0, allocs: 0, magic: 0, frames: 0, ppmrots: 1, log_meas: 0, calls: 0, loops: 0, guards: 0, preps: 0 }\n"

end FormalRV.CompilerExportTests.RotationIdentity


/-!
# Compiler artifact `FormalRV.CompilerExportTests.RotationNegativeIdentity`

Generated from the actual OCaml source and target ASTs.
No compilation rule is replayed here, and loops and calls are not expanded.
The exporter, the source parser and the association of raw text with tree are trusted
boundaries.
-/

namespace FormalRV.CompilerExportTests.RotationNegativeIdentity

def source : FormalRV.QParamQEC.Syntax.SourceFile :=
  { params := ["e"], gadgets := [], progQubits := (some (.lit 3)), progBits := (some (.lit 8)), progBody := (some (.ppmRot true [{ qubit := (.lit 0), kind := .y, reg := .q }, { qubit := (.lit 0), kind := .y, reg := .q }] (.var "e") (.lit 5) (.lit 0) (.lit 2) (.lit 0) (.lit 4))), codeDecl := (some ("surface", 3)), witnessDecl := none, codes := [] }

def target : FormalRV.QParamQEC.Syntax.File :=
  { params := ["e"], witness := [], codes := [{ name := "Surface", n := 9, k := 1, d := 3, stabs := [(.uniform .x [1, 2]), (.uniform .x [0, 1, 3, 4]), (.uniform .x [4, 5, 7, 8]), (.uniform .x [6, 7]), (.uniform .z [0, 3]), (.uniform .z [1, 2, 4, 5]), (.uniform .z [3, 4, 6, 7]), (.uniform .z [5, 8])], logX := [(.uniform .x [0, 3, 6])], logZ := [(.uniform .z [0, 1, 2])] }], mergedDecls := [], gadgets := [], progFormals := [(.fam "Surface" (.lit 3) "LogicData"), (.fam "Surface" (.lit 0) "LogicalAncilla")], progQ := (some (.lit 3)), progC := (some (.lit 8)), progAnc := (some (.lit 2)), body := (.stmt (.ppmRot { rneg := true, raxis := [{ lfam := "LogicData", patch := (.lit 0), logical := (.lit 0), lkind := .y, boundDepth := 0 }, { lfam := "LogicData", patch := (.lit 0), logical := (.lit 0), lkind := .y, boundDepth := 0 }], rcommuting := true, rexp := (.var "e"), rmagic := (.lit 5), ranc := { lo := (.lit 0), hi := (.lit 2) }, rbits := { lo := (.lit 0), hi := (.lit 4) }, rrounds := (.lit 3) })), ftotals := { tBits := (.lit 4), tAnc := (.lit 2), tQubits := (.lit 1) } }

def sourceText : Option String :=
  none

def qecText : String :=
  "params  e\n\ncodes:\n  Surface [[9,1,3]]:\n    stab    X[1]X[2]\n    stab    X[0]X[1]X[3]X[4]\n    stab    X[4]X[5]X[7]X[8]\n    stab    X[6]X[7]\n    stab    Z[0]Z[3]\n    stab    Z[1]Z[2]Z[4]Z[5]\n    stab    Z[3]Z[4]Z[6]Z[7]\n    stab    Z[5]Z[8]\n    logX[0] X[0]X[3]X[6]\n    logZ[0] Z[0]Z[1]Z[2]\n\nprogram[LogicData: 3, c: 8, ancilla: 2] (Surface[3] LogicData, Surface[0] LogicalAncilla):\n  ppmrot(-pi/2^e) Y[LogicData[0][0]] Y[LogicData[0][0]] with 5 magic states rounds=3 ancilla[0,2) c[0,4) requires=commuting_factors(P) commuting=proved\n\nresource { merges: 0, extracts: 0, decodes: 0, allocs: 0, magic: 0, frames: 0, ppmrots: 1, log_meas: 0, calls: 0, loops: 0, guards: 0, preps: 0 }\n"

end FormalRV.CompilerExportTests.RotationNegativeIdentity


/-!
# Compiler artifact `FormalRV.CompilerExportTests.RotationSymbolicAlias`

Generated from the actual OCaml source and target ASTs.
No compilation rule is replayed here, and loops and calls are not expanded.
The exporter, the source parser and the association of raw text with tree are trusted
boundaries.
-/

namespace FormalRV.CompilerExportTests.RotationSymbolicAlias

def source : FormalRV.QParamQEC.Syntax.SourceFile :=
  { params := ["e", "a", "b"], gadgets := [], progQubits := (some (.lit 3)), progBits := (some (.lit 8)), progBody := (some (.ppmRot false [{ qubit := (.var "a"), kind := .x, reg := .q }, { qubit := (.var "b"), kind := .z, reg := .q }] (.var "e") (.lit 5) (.lit 0) (.lit 2) (.lit 0) (.lit 4))), codeDecl := (some ("surface", 3)), witnessDecl := none, codes := [] }

def target : FormalRV.QParamQEC.Syntax.File :=
  { params := ["e", "a", "b"], witness := [], codes := [{ name := "Surface", n := 9, k := 1, d := 3, stabs := [(.uniform .x [1, 2]), (.uniform .x [0, 1, 3, 4]), (.uniform .x [4, 5, 7, 8]), (.uniform .x [6, 7]), (.uniform .z [0, 3]), (.uniform .z [1, 2, 4, 5]), (.uniform .z [3, 4, 6, 7]), (.uniform .z [5, 8])], logX := [(.uniform .x [0, 3, 6])], logZ := [(.uniform .z [0, 1, 2])] }], mergedDecls := [], gadgets := [], progFormals := [(.fam "Surface" (.lit 3) "LogicData"), (.fam "Surface" (.lit 0) "LogicalAncilla")], progQ := (some (.lit 3)), progC := (some (.lit 8)), progAnc := (some (.lit 2)), body := (.stmt (.ppmRot { rneg := false, raxis := [{ lfam := "LogicData", patch := (.var "a"), logical := (.lit 0), lkind := .x, boundDepth := 0 }, { lfam := "LogicData", patch := (.var "b"), logical := (.lit 0), lkind := .z, boundDepth := 0 }], rcommuting := false, rexp := (.var "e"), rmagic := (.lit 5), ranc := { lo := (.lit 0), hi := (.lit 2) }, rbits := { lo := (.lit 0), hi := (.lit 4) }, rrounds := (.lit 3) })), ftotals := { tBits := (.lit 4), tAnc := (.lit 2), tQubits := (.lit 2) } }

def sourceText : Option String :=
  none

def qecText : String :=
  "params  e, a, b\n\ncodes:\n  Surface [[9,1,3]]:\n    stab    X[1]X[2]\n    stab    X[0]X[1]X[3]X[4]\n    stab    X[4]X[5]X[7]X[8]\n    stab    X[6]X[7]\n    stab    Z[0]Z[3]\n    stab    Z[1]Z[2]Z[4]Z[5]\n    stab    Z[3]Z[4]Z[6]Z[7]\n    stab    Z[5]Z[8]\n    logX[0] X[0]X[3]X[6]\n    logZ[0] Z[0]Z[1]Z[2]\n\nprogram[LogicData: 3, c: 8, ancilla: 2] (Surface[3] LogicData, Surface[0] LogicalAncilla):\n  ppmrot(pi/2^e) X[LogicData[a][0]] Z[LogicData[b][0]] with 5 magic states rounds=3 ancilla[0,2) c[0,4) requires=commuting_factors(P) commuting=required\n\nresource { merges: 0, extracts: 0, decodes: 0, allocs: 0, magic: 0, frames: 0, ppmrots: 1, log_meas: 0, calls: 0, loops: 0, guards: 0, preps: 0 }\n"

end FormalRV.CompilerExportTests.RotationSymbolicAlias


/-!
# Compiler artifact `FormalRV.CompilerExportTests.RotationLogicalPorts`

Generated from the actual OCaml source and target ASTs.
No compilation rule is replayed here, and loops and calls are not expanded.
The exporter, the source parser and the association of raw text with tree are trusted
boundaries.
-/

namespace FormalRV.CompilerExportTests.RotationLogicalPorts

def source : FormalRV.QParamQEC.Syntax.SourceFile :=
  { params := ["e"], gadgets := [], progQubits := (some (.lit 3)), progBits := (some (.lit 8)), progBody := (some (.ppmRot false [{ qubit := (.lit 0), kind := .x, reg := .q }, { qubit := (.lit 1), kind := .y, reg := .q }, { qubit := (.lit 2), kind := .z, reg := .q }] (.var "e") (.lit 5) (.lit 0) (.lit 2) (.lit 0) (.lit 4))), codeDecl := (some ("lp2", 3)), witnessDecl := none, codes := [] }

def target : FormalRV.QParamQEC.Syntax.File :=
  { params := ["e"], witness := [], codes := [{ name := "LP2", n := 6, k := 2, d := 2, stabs := [(.uniform .x [0, 1, 2, 3]), (.uniform .x [2, 3, 4, 5]), (.uniform .z [0, 1, 2, 3]), (.uniform .z [2, 3, 4, 5])], logX := [(.uniform .x [0, 1]), (.uniform .x [1, 2, 4])], logZ := [(.uniform .z [0, 2, 4]), (.uniform .z [0, 1])] }], mergedDecls := [], gadgets := [], progFormals := [(.fam "LP2" (.lit 2) "LogicData"), (.fam "LP2" (.lit 0) "LogicalAncilla")], progQ := (some (.lit 2)), progC := (some (.lit 8)), progAnc := (some (.lit 2)), body := (.stmt (.ppmRot { rneg := false, raxis := [{ lfam := "LogicData", patch := (.lit 0), logical := (.lit 0), lkind := .x, boundDepth := 0 }, { lfam := "LogicData", patch := (.lit 0), logical := (.lit 1), lkind := .y, boundDepth := 0 }, { lfam := "LogicData", patch := (.lit 1), logical := (.lit 0), lkind := .z, boundDepth := 0 }], rcommuting := true, rexp := (.var "e"), rmagic := (.lit 5), ranc := { lo := (.lit 0), hi := (.lit 2) }, rbits := { lo := (.lit 0), hi := (.lit 4) }, rrounds := (.lit 2) })), ftotals := { tBits := (.lit 4), tAnc := (.lit 2), tQubits := (.lit 2) } }

def sourceText : Option String :=
  none

def qecText : String :=
  "params  e\n\ncodes:\n  LP2 [[6,2,2]]:\n    stab    X[0]X[1]X[2]X[3]\n    stab    X[2]X[3]X[4]X[5]\n    stab    Z[0]Z[1]Z[2]Z[3]\n    stab    Z[2]Z[3]Z[4]Z[5]\n    logX[0] X[0]X[1]\n    logX[1] X[1]X[2]X[4]\n    logZ[0] Z[0]Z[2]Z[4]\n    logZ[1] Z[0]Z[1]\n\nprogram[LogicData: 2, c: 8, ancilla: 2] (LP2[2] LogicData, LP2[0] LogicalAncilla):\n  ppmrot(pi/2^e) X[LogicData[0][0]] Y[LogicData[0][1]] Z[LogicData[1][0]] with 5 magic states rounds=2 ancilla[0,2) c[0,4) requires=commuting_factors(P) commuting=proved\n\nresource { merges: 0, extracts: 0, decodes: 0, allocs: 0, magic: 0, frames: 0, ppmrots: 1, log_meas: 0, calls: 0, loops: 0, guards: 0, preps: 0 }\n"

end FormalRV.CompilerExportTests.RotationLogicalPorts


/-!
# Compiler artifact `FormalRV.CompilerExportTests.RotationWrongSign`

Generated from the actual OCaml source and target ASTs.
No compilation rule is replayed here, and loops and calls are not expanded.
The exporter, the source parser and the association of raw text with tree are trusted
boundaries.
-/

namespace FormalRV.CompilerExportTests.RotationWrongSign

def source : FormalRV.QParamQEC.Syntax.SourceFile :=
  { params := ["e"], gadgets := [], progQubits := (some (.lit 3)), progBits := (some (.lit 8)), progBody := (some (.ppmRot true [{ qubit := (.lit 0), kind := .x, reg := .q }, { qubit := (.lit 1), kind := .y, reg := .q }, { qubit := (.lit 2), kind := .z, reg := .q }] (.var "e") (.lit 5) (.lit 0) (.lit 2) (.lit 0) (.lit 4))), codeDecl := (some ("surface", 3)), witnessDecl := none, codes := [] }

def target : FormalRV.QParamQEC.Syntax.File :=
  { params := ["e"], witness := [], codes := [{ name := "Surface", n := 9, k := 1, d := 3, stabs := [(.uniform .x [1, 2]), (.uniform .x [0, 1, 3, 4]), (.uniform .x [4, 5, 7, 8]), (.uniform .x [6, 7]), (.uniform .z [0, 3]), (.uniform .z [1, 2, 4, 5]), (.uniform .z [3, 4, 6, 7]), (.uniform .z [5, 8])], logX := [(.uniform .x [0, 3, 6])], logZ := [(.uniform .z [0, 1, 2])] }], mergedDecls := [], gadgets := [], progFormals := [(.fam "Surface" (.lit 3) "LogicData"), (.fam "Surface" (.lit 0) "LogicalAncilla")], progQ := (some (.lit 3)), progC := (some (.lit 8)), progAnc := (some (.lit 2)), body := (.stmt (.ppmRot { rneg := false, raxis := [{ lfam := "LogicData", patch := (.lit 0), logical := (.lit 0), lkind := .x, boundDepth := 0 }, { lfam := "LogicData", patch := (.lit 1), logical := (.lit 0), lkind := .y, boundDepth := 0 }, { lfam := "LogicData", patch := (.lit 2), logical := (.lit 0), lkind := .z, boundDepth := 0 }], rcommuting := true, rexp := (.var "e"), rmagic := (.lit 5), ranc := { lo := (.lit 0), hi := (.lit 2) }, rbits := { lo := (.lit 0), hi := (.lit 4) }, rrounds := (.lit 3) })), ftotals := { tBits := (.lit 4), tAnc := (.lit 2), tQubits := (.lit 3) } }

def sourceText : Option String :=
  none

def qecText : String :=
  "params  e\n\ncodes:\n  Surface [[9,1,3]]:\n    stab    X[1]X[2]\n    stab    X[0]X[1]X[3]X[4]\n    stab    X[4]X[5]X[7]X[8]\n    stab    X[6]X[7]\n    stab    Z[0]Z[3]\n    stab    Z[1]Z[2]Z[4]Z[5]\n    stab    Z[3]Z[4]Z[6]Z[7]\n    stab    Z[5]Z[8]\n    logX[0] X[0]X[3]X[6]\n    logZ[0] Z[0]Z[1]Z[2]\n\nprogram[LogicData: 3, c: 8, ancilla: 2] (Surface[3] LogicData, Surface[0] LogicalAncilla):\n  ppmrot(pi/2^e) X[LogicData[0][0]] Y[LogicData[1][0]] Z[LogicData[2][0]] with 5 magic states rounds=3 ancilla[0,2) c[0,4) requires=commuting_factors(P) commuting=proved\n\nresource { merges: 0, extracts: 0, decodes: 0, allocs: 0, magic: 0, frames: 0, ppmrots: 1, log_meas: 0, calls: 0, loops: 0, guards: 0, preps: 0 }\n"

end FormalRV.CompilerExportTests.RotationWrongSign


/-!
# Compiler artifact `FormalRV.CompilerExportTests.RotationWrongExponent`

Generated from the actual OCaml source and target ASTs.
No compilation rule is replayed here, and loops and calls are not expanded.
The exporter, the source parser and the association of raw text with tree are trusted
boundaries.
-/

namespace FormalRV.CompilerExportTests.RotationWrongExponent

def source : FormalRV.QParamQEC.Syntax.SourceFile :=
  { params := ["e"], gadgets := [], progQubits := (some (.lit 3)), progBits := (some (.lit 8)), progBody := (some (.ppmRot true [{ qubit := (.lit 0), kind := .x, reg := .q }, { qubit := (.lit 1), kind := .y, reg := .q }, { qubit := (.lit 2), kind := .z, reg := .q }] (.var "e") (.lit 5) (.lit 0) (.lit 2) (.lit 0) (.lit 4))), codeDecl := (some ("surface", 3)), witnessDecl := none, codes := [] }

def target : FormalRV.QParamQEC.Syntax.File :=
  { params := ["e"], witness := [], codes := [{ name := "Surface", n := 9, k := 1, d := 3, stabs := [(.uniform .x [1, 2]), (.uniform .x [0, 1, 3, 4]), (.uniform .x [4, 5, 7, 8]), (.uniform .x [6, 7]), (.uniform .z [0, 3]), (.uniform .z [1, 2, 4, 5]), (.uniform .z [3, 4, 6, 7]), (.uniform .z [5, 8])], logX := [(.uniform .x [0, 3, 6])], logZ := [(.uniform .z [0, 1, 2])] }], mergedDecls := [], gadgets := [], progFormals := [(.fam "Surface" (.lit 3) "LogicData"), (.fam "Surface" (.lit 0) "LogicalAncilla")], progQ := (some (.lit 3)), progC := (some (.lit 8)), progAnc := (some (.lit 2)), body := (.stmt (.ppmRot { rneg := true, raxis := [{ lfam := "LogicData", patch := (.lit 0), logical := (.lit 0), lkind := .x, boundDepth := 0 }, { lfam := "LogicData", patch := (.lit 1), logical := (.lit 0), lkind := .y, boundDepth := 0 }, { lfam := "LogicData", patch := (.lit 2), logical := (.lit 0), lkind := .z, boundDepth := 0 }], rcommuting := true, rexp := (.add (.var "e") (.lit 1)), rmagic := (.lit 5), ranc := { lo := (.lit 0), hi := (.lit 2) }, rbits := { lo := (.lit 0), hi := (.lit 4) }, rrounds := (.lit 3) })), ftotals := { tBits := (.lit 4), tAnc := (.lit 2), tQubits := (.lit 3) } }

def sourceText : Option String :=
  none

def qecText : String :=
  "params  e\n\ncodes:\n  Surface [[9,1,3]]:\n    stab    X[1]X[2]\n    stab    X[0]X[1]X[3]X[4]\n    stab    X[4]X[5]X[7]X[8]\n    stab    X[6]X[7]\n    stab    Z[0]Z[3]\n    stab    Z[1]Z[2]Z[4]Z[5]\n    stab    Z[3]Z[4]Z[6]Z[7]\n    stab    Z[5]Z[8]\n    logX[0] X[0]X[3]X[6]\n    logZ[0] Z[0]Z[1]Z[2]\n\nprogram[LogicData: 3, c: 8, ancilla: 2] (Surface[3] LogicData, Surface[0] LogicalAncilla):\n  ppmrot(-pi/2^e + 1) X[LogicData[0][0]] Y[LogicData[1][0]] Z[LogicData[2][0]] with 5 magic states rounds=3 ancilla[0,2) c[0,4) requires=commuting_factors(P) commuting=proved\n\nresource { merges: 0, extracts: 0, decodes: 0, allocs: 0, magic: 0, frames: 0, ppmrots: 1, log_meas: 0, calls: 0, loops: 0, guards: 0, preps: 0 }\n"

end FormalRV.CompilerExportTests.RotationWrongExponent


/-!
# Compiler artifact `FormalRV.CompilerExportTests.RotationWrongMagic`

Generated from the actual OCaml source and target ASTs.
No compilation rule is replayed here, and loops and calls are not expanded.
The exporter, the source parser and the association of raw text with tree are trusted
boundaries.
-/

namespace FormalRV.CompilerExportTests.RotationWrongMagic

def source : FormalRV.QParamQEC.Syntax.SourceFile :=
  { params := ["e"], gadgets := [], progQubits := (some (.lit 3)), progBits := (some (.lit 8)), progBody := (some (.ppmRot true [{ qubit := (.lit 0), kind := .x, reg := .q }, { qubit := (.lit 1), kind := .y, reg := .q }, { qubit := (.lit 2), kind := .z, reg := .q }] (.var "e") (.lit 5) (.lit 0) (.lit 2) (.lit 0) (.lit 4))), codeDecl := (some ("surface", 3)), witnessDecl := none, codes := [] }

def target : FormalRV.QParamQEC.Syntax.File :=
  { params := ["e"], witness := [], codes := [{ name := "Surface", n := 9, k := 1, d := 3, stabs := [(.uniform .x [1, 2]), (.uniform .x [0, 1, 3, 4]), (.uniform .x [4, 5, 7, 8]), (.uniform .x [6, 7]), (.uniform .z [0, 3]), (.uniform .z [1, 2, 4, 5]), (.uniform .z [3, 4, 6, 7]), (.uniform .z [5, 8])], logX := [(.uniform .x [0, 3, 6])], logZ := [(.uniform .z [0, 1, 2])] }], mergedDecls := [], gadgets := [], progFormals := [(.fam "Surface" (.lit 3) "LogicData"), (.fam "Surface" (.lit 0) "LogicalAncilla")], progQ := (some (.lit 3)), progC := (some (.lit 8)), progAnc := (some (.lit 2)), body := (.stmt (.ppmRot { rneg := true, raxis := [{ lfam := "LogicData", patch := (.lit 0), logical := (.lit 0), lkind := .x, boundDepth := 0 }, { lfam := "LogicData", patch := (.lit 1), logical := (.lit 0), lkind := .y, boundDepth := 0 }, { lfam := "LogicData", patch := (.lit 2), logical := (.lit 0), lkind := .z, boundDepth := 0 }], rcommuting := true, rexp := (.var "e"), rmagic := (.lit 6), ranc := { lo := (.lit 0), hi := (.lit 2) }, rbits := { lo := (.lit 0), hi := (.lit 4) }, rrounds := (.lit 3) })), ftotals := { tBits := (.lit 4), tAnc := (.lit 2), tQubits := (.lit 3) } }

def sourceText : Option String :=
  none

def qecText : String :=
  "params  e\n\ncodes:\n  Surface [[9,1,3]]:\n    stab    X[1]X[2]\n    stab    X[0]X[1]X[3]X[4]\n    stab    X[4]X[5]X[7]X[8]\n    stab    X[6]X[7]\n    stab    Z[0]Z[3]\n    stab    Z[1]Z[2]Z[4]Z[5]\n    stab    Z[3]Z[4]Z[6]Z[7]\n    stab    Z[5]Z[8]\n    logX[0] X[0]X[3]X[6]\n    logZ[0] Z[0]Z[1]Z[2]\n\nprogram[LogicData: 3, c: 8, ancilla: 2] (Surface[3] LogicData, Surface[0] LogicalAncilla):\n  ppmrot(-pi/2^e) X[LogicData[0][0]] Y[LogicData[1][0]] Z[LogicData[2][0]] with 6 magic states rounds=3 ancilla[0,2) c[0,4) requires=commuting_factors(P) commuting=proved\n\nresource { merges: 0, extracts: 0, decodes: 0, allocs: 0, magic: 0, frames: 0, ppmrots: 1, log_meas: 0, calls: 0, loops: 0, guards: 0, preps: 0 }\n"

end FormalRV.CompilerExportTests.RotationWrongMagic


/-!
# Compiler artifact `FormalRV.CompilerExportTests.RotationWrongAncilla`

Generated from the actual OCaml source and target ASTs.
No compilation rule is replayed here, and loops and calls are not expanded.
The exporter, the source parser and the association of raw text with tree are trusted
boundaries.
-/

namespace FormalRV.CompilerExportTests.RotationWrongAncilla

def source : FormalRV.QParamQEC.Syntax.SourceFile :=
  { params := ["e"], gadgets := [], progQubits := (some (.lit 3)), progBits := (some (.lit 8)), progBody := (some (.ppmRot true [{ qubit := (.lit 0), kind := .x, reg := .q }, { qubit := (.lit 1), kind := .y, reg := .q }, { qubit := (.lit 2), kind := .z, reg := .q }] (.var "e") (.lit 5) (.lit 0) (.lit 2) (.lit 0) (.lit 4))), codeDecl := (some ("surface", 3)), witnessDecl := none, codes := [] }

def target : FormalRV.QParamQEC.Syntax.File :=
  { params := ["e"], witness := [], codes := [{ name := "Surface", n := 9, k := 1, d := 3, stabs := [(.uniform .x [1, 2]), (.uniform .x [0, 1, 3, 4]), (.uniform .x [4, 5, 7, 8]), (.uniform .x [6, 7]), (.uniform .z [0, 3]), (.uniform .z [1, 2, 4, 5]), (.uniform .z [3, 4, 6, 7]), (.uniform .z [5, 8])], logX := [(.uniform .x [0, 3, 6])], logZ := [(.uniform .z [0, 1, 2])] }], mergedDecls := [], gadgets := [], progFormals := [(.fam "Surface" (.lit 3) "LogicData"), (.fam "Surface" (.lit 0) "LogicalAncilla")], progQ := (some (.lit 3)), progC := (some (.lit 8)), progAnc := (some (.lit 2)), body := (.stmt (.ppmRot { rneg := true, raxis := [{ lfam := "LogicData", patch := (.lit 0), logical := (.lit 0), lkind := .x, boundDepth := 0 }, { lfam := "LogicData", patch := (.lit 1), logical := (.lit 0), lkind := .y, boundDepth := 0 }, { lfam := "LogicData", patch := (.lit 2), logical := (.lit 0), lkind := .z, boundDepth := 0 }], rcommuting := true, rexp := (.var "e"), rmagic := (.lit 5), ranc := { lo := (.lit 1), hi := (.lit 3) }, rbits := { lo := (.lit 0), hi := (.lit 4) }, rrounds := (.lit 3) })), ftotals := { tBits := (.lit 4), tAnc := (.lit 2), tQubits := (.lit 3) } }

def sourceText : Option String :=
  none

def qecText : String :=
  "params  e\n\ncodes:\n  Surface [[9,1,3]]:\n    stab    X[1]X[2]\n    stab    X[0]X[1]X[3]X[4]\n    stab    X[4]X[5]X[7]X[8]\n    stab    X[6]X[7]\n    stab    Z[0]Z[3]\n    stab    Z[1]Z[2]Z[4]Z[5]\n    stab    Z[3]Z[4]Z[6]Z[7]\n    stab    Z[5]Z[8]\n    logX[0] X[0]X[3]X[6]\n    logZ[0] Z[0]Z[1]Z[2]\n\nprogram[LogicData: 3, c: 8, ancilla: 2] (Surface[3] LogicData, Surface[0] LogicalAncilla):\n  ppmrot(-pi/2^e) X[LogicData[0][0]] Y[LogicData[1][0]] Z[LogicData[2][0]] with 5 magic states rounds=3 ancilla[1,3) c[0,4) requires=commuting_factors(P) commuting=proved\n\nresource { merges: 0, extracts: 0, decodes: 0, allocs: 0, magic: 0, frames: 0, ppmrots: 1, log_meas: 0, calls: 0, loops: 0, guards: 0, preps: 0 }\n"

end FormalRV.CompilerExportTests.RotationWrongAncilla


/-!
# Compiler artifact `FormalRV.CompilerExportTests.RotationWrongRecords`

Generated from the actual OCaml source and target ASTs.
No compilation rule is replayed here, and loops and calls are not expanded.
The exporter, the source parser and the association of raw text with tree are trusted
boundaries.
-/

namespace FormalRV.CompilerExportTests.RotationWrongRecords

def source : FormalRV.QParamQEC.Syntax.SourceFile :=
  { params := ["e"], gadgets := [], progQubits := (some (.lit 3)), progBits := (some (.lit 8)), progBody := (some (.ppmRot true [{ qubit := (.lit 0), kind := .x, reg := .q }, { qubit := (.lit 1), kind := .y, reg := .q }, { qubit := (.lit 2), kind := .z, reg := .q }] (.var "e") (.lit 5) (.lit 0) (.lit 2) (.lit 0) (.lit 4))), codeDecl := (some ("surface", 3)), witnessDecl := none, codes := [] }

def target : FormalRV.QParamQEC.Syntax.File :=
  { params := ["e"], witness := [], codes := [{ name := "Surface", n := 9, k := 1, d := 3, stabs := [(.uniform .x [1, 2]), (.uniform .x [0, 1, 3, 4]), (.uniform .x [4, 5, 7, 8]), (.uniform .x [6, 7]), (.uniform .z [0, 3]), (.uniform .z [1, 2, 4, 5]), (.uniform .z [3, 4, 6, 7]), (.uniform .z [5, 8])], logX := [(.uniform .x [0, 3, 6])], logZ := [(.uniform .z [0, 1, 2])] }], mergedDecls := [], gadgets := [], progFormals := [(.fam "Surface" (.lit 3) "LogicData"), (.fam "Surface" (.lit 0) "LogicalAncilla")], progQ := (some (.lit 3)), progC := (some (.lit 8)), progAnc := (some (.lit 2)), body := (.stmt (.ppmRot { rneg := true, raxis := [{ lfam := "LogicData", patch := (.lit 0), logical := (.lit 0), lkind := .x, boundDepth := 0 }, { lfam := "LogicData", patch := (.lit 1), logical := (.lit 0), lkind := .y, boundDepth := 0 }, { lfam := "LogicData", patch := (.lit 2), logical := (.lit 0), lkind := .z, boundDepth := 0 }], rcommuting := true, rexp := (.var "e"), rmagic := (.lit 5), ranc := { lo := (.lit 0), hi := (.lit 2) }, rbits := { lo := (.lit 1), hi := (.lit 6) }, rrounds := (.lit 3) })), ftotals := { tBits := (.lit 4), tAnc := (.lit 2), tQubits := (.lit 3) } }

def sourceText : Option String :=
  none

def qecText : String :=
  "params  e\n\ncodes:\n  Surface [[9,1,3]]:\n    stab    X[1]X[2]\n    stab    X[0]X[1]X[3]X[4]\n    stab    X[4]X[5]X[7]X[8]\n    stab    X[6]X[7]\n    stab    Z[0]Z[3]\n    stab    Z[1]Z[2]Z[4]Z[5]\n    stab    Z[3]Z[4]Z[6]Z[7]\n    stab    Z[5]Z[8]\n    logX[0] X[0]X[3]X[6]\n    logZ[0] Z[0]Z[1]Z[2]\n\nprogram[LogicData: 3, c: 8, ancilla: 2] (Surface[3] LogicData, Surface[0] LogicalAncilla):\n  ppmrot(-pi/2^e) X[LogicData[0][0]] Y[LogicData[1][0]] Z[LogicData[2][0]] with 5 magic states rounds=3 ancilla[0,2) c[1,6) requires=commuting_factors(P) commuting=proved\n\nresource { merges: 0, extracts: 0, decodes: 0, allocs: 0, magic: 0, frames: 0, ppmrots: 1, log_meas: 0, calls: 0, loops: 0, guards: 0, preps: 0 }\n"

end FormalRV.CompilerExportTests.RotationWrongRecords


/-!
# Compiler artifact `FormalRV.CompilerExportTests.RotationWrongRounds`

Generated from the actual OCaml source and target ASTs.
No compilation rule is replayed here, and loops and calls are not expanded.
The exporter, the source parser and the association of raw text with tree are trusted
boundaries.
-/

namespace FormalRV.CompilerExportTests.RotationWrongRounds

def source : FormalRV.QParamQEC.Syntax.SourceFile :=
  { params := ["e"], gadgets := [], progQubits := (some (.lit 3)), progBits := (some (.lit 8)), progBody := (some (.ppmRot true [{ qubit := (.lit 0), kind := .x, reg := .q }, { qubit := (.lit 1), kind := .y, reg := .q }, { qubit := (.lit 2), kind := .z, reg := .q }] (.var "e") (.lit 5) (.lit 0) (.lit 2) (.lit 0) (.lit 4))), codeDecl := (some ("surface", 3)), witnessDecl := none, codes := [] }

def target : FormalRV.QParamQEC.Syntax.File :=
  { params := ["e"], witness := [], codes := [{ name := "Surface", n := 9, k := 1, d := 3, stabs := [(.uniform .x [1, 2]), (.uniform .x [0, 1, 3, 4]), (.uniform .x [4, 5, 7, 8]), (.uniform .x [6, 7]), (.uniform .z [0, 3]), (.uniform .z [1, 2, 4, 5]), (.uniform .z [3, 4, 6, 7]), (.uniform .z [5, 8])], logX := [(.uniform .x [0, 3, 6])], logZ := [(.uniform .z [0, 1, 2])] }], mergedDecls := [], gadgets := [], progFormals := [(.fam "Surface" (.lit 3) "LogicData"), (.fam "Surface" (.lit 0) "LogicalAncilla")], progQ := (some (.lit 3)), progC := (some (.lit 8)), progAnc := (some (.lit 2)), body := (.stmt (.ppmRot { rneg := true, raxis := [{ lfam := "LogicData", patch := (.lit 0), logical := (.lit 0), lkind := .x, boundDepth := 0 }, { lfam := "LogicData", patch := (.lit 1), logical := (.lit 0), lkind := .y, boundDepth := 0 }, { lfam := "LogicData", patch := (.lit 2), logical := (.lit 0), lkind := .z, boundDepth := 0 }], rcommuting := true, rexp := (.var "e"), rmagic := (.lit 5), ranc := { lo := (.lit 0), hi := (.lit 2) }, rbits := { lo := (.lit 0), hi := (.lit 4) }, rrounds := (.lit 1) })), ftotals := { tBits := (.lit 4), tAnc := (.lit 2), tQubits := (.lit 3) } }

def sourceText : Option String :=
  none

def qecText : String :=
  "params  e\n\ncodes:\n  Surface [[9,1,3]]:\n    stab    X[1]X[2]\n    stab    X[0]X[1]X[3]X[4]\n    stab    X[4]X[5]X[7]X[8]\n    stab    X[6]X[7]\n    stab    Z[0]Z[3]\n    stab    Z[1]Z[2]Z[4]Z[5]\n    stab    Z[3]Z[4]Z[6]Z[7]\n    stab    Z[5]Z[8]\n    logX[0] X[0]X[3]X[6]\n    logZ[0] Z[0]Z[1]Z[2]\n\nprogram[LogicData: 3, c: 8, ancilla: 2] (Surface[3] LogicData, Surface[0] LogicalAncilla):\n  ppmrot(-pi/2^e) X[LogicData[0][0]] Y[LogicData[1][0]] Z[LogicData[2][0]] with 5 magic states rounds=1 ancilla[0,2) c[0,4) requires=commuting_factors(P) commuting=proved\n\nresource { merges: 0, extracts: 0, decodes: 0, allocs: 0, magic: 0, frames: 0, ppmrots: 1, log_meas: 0, calls: 0, loops: 0, guards: 0, preps: 0 }\n"

end FormalRV.CompilerExportTests.RotationWrongRounds


/-!
# Compiler artifact `FormalRV.CompilerExportTests.RotationWrongAxis`

Generated from the actual OCaml source and target ASTs.
No compilation rule is replayed here, and loops and calls are not expanded.
The exporter, the source parser and the association of raw text with tree are trusted
boundaries.
-/

namespace FormalRV.CompilerExportTests.RotationWrongAxis

def source : FormalRV.QParamQEC.Syntax.SourceFile :=
  { params := ["e"], gadgets := [], progQubits := (some (.lit 3)), progBits := (some (.lit 8)), progBody := (some (.ppmRot true [{ qubit := (.lit 0), kind := .x, reg := .q }, { qubit := (.lit 1), kind := .y, reg := .q }, { qubit := (.lit 2), kind := .z, reg := .q }] (.var "e") (.lit 5) (.lit 0) (.lit 2) (.lit 0) (.lit 4))), codeDecl := (some ("surface", 3)), witnessDecl := none, codes := [] }

def target : FormalRV.QParamQEC.Syntax.File :=
  { params := ["e"], witness := [], codes := [{ name := "Surface", n := 9, k := 1, d := 3, stabs := [(.uniform .x [1, 2]), (.uniform .x [0, 1, 3, 4]), (.uniform .x [4, 5, 7, 8]), (.uniform .x [6, 7]), (.uniform .z [0, 3]), (.uniform .z [1, 2, 4, 5]), (.uniform .z [3, 4, 6, 7]), (.uniform .z [5, 8])], logX := [(.uniform .x [0, 3, 6])], logZ := [(.uniform .z [0, 1, 2])] }], mergedDecls := [], gadgets := [], progFormals := [(.fam "Surface" (.lit 3) "LogicData"), (.fam "Surface" (.lit 0) "LogicalAncilla")], progQ := (some (.lit 3)), progC := (some (.lit 8)), progAnc := (some (.lit 2)), body := (.stmt (.ppmRot { rneg := true, raxis := [{ lfam := "LogicData", patch := (.lit 0), logical := (.lit 0), lkind := .z, boundDepth := 0 }, { lfam := "LogicData", patch := (.lit 1), logical := (.lit 0), lkind := .z, boundDepth := 0 }, { lfam := "LogicData", patch := (.lit 2), logical := (.lit 0), lkind := .z, boundDepth := 0 }], rcommuting := true, rexp := (.var "e"), rmagic := (.lit 5), ranc := { lo := (.lit 0), hi := (.lit 2) }, rbits := { lo := (.lit 0), hi := (.lit 4) }, rrounds := (.lit 3) })), ftotals := { tBits := (.lit 4), tAnc := (.lit 2), tQubits := (.lit 3) } }

def sourceText : Option String :=
  none

def qecText : String :=
  "params  e\n\ncodes:\n  Surface [[9,1,3]]:\n    stab    X[1]X[2]\n    stab    X[0]X[1]X[3]X[4]\n    stab    X[4]X[5]X[7]X[8]\n    stab    X[6]X[7]\n    stab    Z[0]Z[3]\n    stab    Z[1]Z[2]Z[4]Z[5]\n    stab    Z[3]Z[4]Z[6]Z[7]\n    stab    Z[5]Z[8]\n    logX[0] X[0]X[3]X[6]\n    logZ[0] Z[0]Z[1]Z[2]\n\nprogram[LogicData: 3, c: 8, ancilla: 2] (Surface[3] LogicData, Surface[0] LogicalAncilla):\n  ppmrot(-pi/2^e) Z[LogicData[0][0]] Z[LogicData[1][0]] Z[LogicData[2][0]] with 5 magic states rounds=3 ancilla[0,2) c[0,4) requires=commuting_factors(P) commuting=proved\n\nresource { merges: 0, extracts: 0, decodes: 0, allocs: 0, magic: 0, frames: 0, ppmrots: 1, log_meas: 0, calls: 0, loops: 0, guards: 0, preps: 0 }\n"

end FormalRV.CompilerExportTests.RotationWrongAxis


/-!
# Compiler artifact `FormalRV.CompilerExportTests.RotationWrongLogical`

Generated from the actual OCaml source and target ASTs.
No compilation rule is replayed here, and loops and calls are not expanded.
The exporter, the source parser and the association of raw text with tree are trusted
boundaries.
-/

namespace FormalRV.CompilerExportTests.RotationWrongLogical

def source : FormalRV.QParamQEC.Syntax.SourceFile :=
  { params := ["e"], gadgets := [], progQubits := (some (.lit 3)), progBits := (some (.lit 8)), progBody := (some (.ppmRot true [{ qubit := (.lit 0), kind := .x, reg := .q }, { qubit := (.lit 1), kind := .y, reg := .q }, { qubit := (.lit 2), kind := .z, reg := .q }] (.var "e") (.lit 5) (.lit 0) (.lit 2) (.lit 0) (.lit 4))), codeDecl := (some ("surface", 3)), witnessDecl := none, codes := [] }

def target : FormalRV.QParamQEC.Syntax.File :=
  { params := ["e"], witness := [], codes := [{ name := "Surface", n := 9, k := 1, d := 3, stabs := [(.uniform .x [1, 2]), (.uniform .x [0, 1, 3, 4]), (.uniform .x [4, 5, 7, 8]), (.uniform .x [6, 7]), (.uniform .z [0, 3]), (.uniform .z [1, 2, 4, 5]), (.uniform .z [3, 4, 6, 7]), (.uniform .z [5, 8])], logX := [(.uniform .x [0, 3, 6])], logZ := [(.uniform .z [0, 1, 2])] }], mergedDecls := [], gadgets := [], progFormals := [(.fam "Surface" (.lit 3) "LogicData"), (.fam "Surface" (.lit 0) "LogicalAncilla")], progQ := (some (.lit 3)), progC := (some (.lit 8)), progAnc := (some (.lit 2)), body := (.stmt (.ppmRot { rneg := true, raxis := [{ lfam := "LogicData", patch := (.lit 0), logical := (.lit 1), lkind := .x, boundDepth := 0 }, { lfam := "LogicData", patch := (.lit 1), logical := (.lit 1), lkind := .y, boundDepth := 0 }, { lfam := "LogicData", patch := (.lit 2), logical := (.lit 1), lkind := .z, boundDepth := 0 }], rcommuting := true, rexp := (.var "e"), rmagic := (.lit 5), ranc := { lo := (.lit 0), hi := (.lit 2) }, rbits := { lo := (.lit 0), hi := (.lit 4) }, rrounds := (.lit 3) })), ftotals := { tBits := (.lit 4), tAnc := (.lit 2), tQubits := (.lit 3) } }

def sourceText : Option String :=
  none

def qecText : String :=
  "params  e\n\ncodes:\n  Surface [[9,1,3]]:\n    stab    X[1]X[2]\n    stab    X[0]X[1]X[3]X[4]\n    stab    X[4]X[5]X[7]X[8]\n    stab    X[6]X[7]\n    stab    Z[0]Z[3]\n    stab    Z[1]Z[2]Z[4]Z[5]\n    stab    Z[3]Z[4]Z[6]Z[7]\n    stab    Z[5]Z[8]\n    logX[0] X[0]X[3]X[6]\n    logZ[0] Z[0]Z[1]Z[2]\n\nprogram[LogicData: 3, c: 8, ancilla: 2] (Surface[3] LogicData, Surface[0] LogicalAncilla):\n  ppmrot(-pi/2^e) X[LogicData[0][1]] Y[LogicData[1][1]] Z[LogicData[2][1]] with 5 magic states rounds=3 ancilla[0,2) c[0,4) requires=commuting_factors(P) commuting=proved\n\nresource { merges: 0, extracts: 0, decodes: 0, allocs: 0, magic: 0, frames: 0, ppmrots: 1, log_meas: 0, calls: 0, loops: 0, guards: 0, preps: 0 }\n"

end FormalRV.CompilerExportTests.RotationWrongLogical


/-!
# Compiler artifact `FormalRV.CompilerExportTests.RotationLostOperation`

Generated from the actual OCaml source and target ASTs.
No compilation rule is replayed here, and loops and calls are not expanded.
The exporter, the source parser and the association of raw text with tree are trusted
boundaries.
-/

namespace FormalRV.CompilerExportTests.RotationLostOperation

def source : FormalRV.QParamQEC.Syntax.SourceFile :=
  { params := ["e"], gadgets := [], progQubits := (some (.lit 3)), progBits := (some (.lit 8)), progBody := (some (.ppmRot true [{ qubit := (.lit 0), kind := .x, reg := .q }, { qubit := (.lit 1), kind := .y, reg := .q }, { qubit := (.lit 2), kind := .z, reg := .q }] (.var "e") (.lit 5) (.lit 0) (.lit 2) (.lit 0) (.lit 4))), codeDecl := (some ("surface", 3)), witnessDecl := none, codes := [] }

def target : FormalRV.QParamQEC.Syntax.File :=
  { params := ["e"], witness := [], codes := [{ name := "Surface", n := 9, k := 1, d := 3, stabs := [(.uniform .x [1, 2]), (.uniform .x [0, 1, 3, 4]), (.uniform .x [4, 5, 7, 8]), (.uniform .x [6, 7]), (.uniform .z [0, 3]), (.uniform .z [1, 2, 4, 5]), (.uniform .z [3, 4, 6, 7]), (.uniform .z [5, 8])], logX := [(.uniform .x [0, 3, 6])], logZ := [(.uniform .z [0, 1, 2])] }], mergedDecls := [], gadgets := [], progFormals := [(.fam "Surface" (.lit 3) "LogicData"), (.fam "Surface" (.lit 0) "LogicalAncilla")], progQ := (some (.lit 3)), progC := (some (.lit 8)), progAnc := (some (.lit 2)), body := .skip, ftotals := { tBits := (.lit 4), tAnc := (.lit 2), tQubits := (.lit 3) } }

def sourceText : Option String :=
  none

def qecText : String :=
  "params  e\n\ncodes:\n  Surface [[9,1,3]]:\n    stab    X[1]X[2]\n    stab    X[0]X[1]X[3]X[4]\n    stab    X[4]X[5]X[7]X[8]\n    stab    X[6]X[7]\n    stab    Z[0]Z[3]\n    stab    Z[1]Z[2]Z[4]Z[5]\n    stab    Z[3]Z[4]Z[6]Z[7]\n    stab    Z[5]Z[8]\n    logX[0] X[0]X[3]X[6]\n    logZ[0] Z[0]Z[1]Z[2]\n\nprogram[LogicData: 3, c: 8, ancilla: 2] (Surface[3] LogicData, Surface[0] LogicalAncilla):\n  skip\n\nresource { merges: 0, extracts: 0, decodes: 0, allocs: 0, magic: 0, frames: 0, ppmrots: 0, log_meas: 0, calls: 0, loops: 0, guards: 0, preps: 0 }\n"

end FormalRV.CompilerExportTests.RotationLostOperation

