import FormalRV.Compile.NativePlanArtifact
import FormalRV.QParamQEC.Syntax

/- Generated from the actual OCaml source and target ASTs.
No compilation rule is replayed here, and loops/calls are not expanded.
The exporter, source parser, and raw-text/tree association are trusted boundaries. -/

namespace FormalRV.Examples.ResourceComposition.Table

def source : FormalRV.QParamQEC.Syntax.SourceFile :=
  { params := ["n"], gadgets := [], progQubits := (some (.lit 1)), progBits := (some (.lit 0)), progBody := (some (.forRange "i" (.lit 0) (.var "n") (.ppmRot false [{ qubit := (.lit 0), kind := .z, reg := .q }] (.var "i") (.idx "tSynth" (.var "i")) (.lit 0) (.idx "synthAnc" (.var "i")) (.lit 0) (.idx "synthBits" (.var "i"))))), codeDecl := (some ("surface", 3)), witnessDecl := none, codes := [] }

def target : FormalRV.QParamQEC.Syntax.File :=
  { params := ["n"], witness := [], codes := [{ name := "Surface", n := 9, k := 1, d := 3, stabs := [(.uniform .x [1, 2]), (.uniform .x [0, 1, 3, 4]), (.uniform .x [4, 5, 7, 8]), (.uniform .x [6, 7]), (.uniform .z [0, 3]), (.uniform .z [1, 2, 4, 5]), (.uniform .z [3, 4, 6, 7]), (.uniform .z [5, 8])], logX := [(.uniform .x [0, 3, 6])], logZ := [(.uniform .z [0, 1, 2])] }], mergedDecls := [], gadgets := [], progFormals := [(.fam "Surface" (.lit 1) "LogicData"), (.fam "Surface" (.lit 0) "LogicalAncilla")], progQ := (some (.lit 1)), progC := (some (.mul (.var "n") (.tableMax "synthBits" (.add (.sub (.var "n") (.lit 1)) (.lit 1))))), progAnc := (some (.mul (.var "n") (.tableMax "synthAnc" (.add (.sub (.var "n") (.lit 1)) (.lit 1))))), body := (.forRange "i" (.lit 0) (.var "n") (.stmt (.ppmRot { rneg := false, raxis := [{ lfam := "LogicData", patch := (.lit 0), logical := (.lit 0), lkind := .z, boundDepth := 0 }], rcommuting := true, rexp := (.var "i"), rmagic := (.arr "tSynth" (.var "i")), ranc := { lo := (.add (.mul (.var "i") (.tableMax "synthAnc" (.add (.sub (.var "n") (.lit 1)) (.lit 1)))) (.lit 0)), hi := (.add (.mul (.var "i") (.tableMax "synthAnc" (.add (.sub (.var "n") (.lit 1)) (.lit 1)))) (.arr "synthAnc" (.var "i"))) }, rbits := { lo := (.add (.mul (.var "i") (.tableMax "synthBits" (.add (.sub (.var "n") (.lit 1)) (.lit 1)))) (.lit 0)), hi := (.add (.mul (.var "i") (.tableMax "synthBits" (.add (.sub (.var "n") (.lit 1)) (.lit 1)))) (.arr "synthBits" (.var "i"))) }, rrounds := (.lit 3) }))), ftotals := { tBits := (.mul (.var "n") (.tableMax "synthBits" (.add (.sub (.var "n") (.lit 1)) (.lit 1)))), tAnc := (.mul (.var "n") (.tableMax "synthAnc" (.add (.sub (.var "n") (.lit 1)) (.lit 1)))), tQubits := (.lit 1) } }

def sourceText : Option String :=
  (some (String.ofList [Char.ofNat 112, Char.ofNat 97, Char.ofNat 114, Char.ofNat 97, Char.ofNat 109, Char.ofNat 115, Char.ofNat 32, Char.ofNat 110, Char.ofNat 10, Char.ofNat 99, Char.ofNat 111, Char.ofNat 100, Char.ofNat 101, Char.ofNat 32, Char.ofNat 115, Char.ofNat 117, Char.ofNat 114, Char.ofNat 102, Char.ofNat 97, Char.ofNat 99, Char.ofNat 101, Char.ofNat 32, Char.ofNat 100, Char.ofNat 61, Char.ofNat 51, Char.ofNat 10, Char.ofNat 112, Char.ofNat 114, Char.ofNat 111, Char.ofNat 103, Char.ofNat 114, Char.ofNat 97, Char.ofNat 109, Char.ofNat 91, Char.ofNat 113, Char.ofNat 58, Char.ofNat 32, Char.ofNat 49, Char.ofNat 44, Char.ofNat 32, Char.ofNat 99, Char.ofNat 58, Char.ofNat 32, Char.ofNat 48, Char.ofNat 93, Char.ofNat 58, Char.ofNat 10, Char.ofNat 32, Char.ofNat 32, Char.ofNat 102, Char.ofNat 111, Char.ofNat 114, Char.ofNat 32, Char.ofNat 48, Char.ofNat 32, Char.ofNat 60, Char.ofNat 61, Char.ofNat 32, Char.ofNat 105, Char.ofNat 32, Char.ofNat 60, Char.ofNat 32, Char.ofNat 110, Char.ofNat 58, Char.ofNat 10, Char.ofNat 32, Char.ofNat 32, Char.ofNat 32, Char.ofNat 32, Char.ofNat 112, Char.ofNat 112, Char.ofNat 109, Char.ofNat 114, Char.ofNat 111, Char.ofNat 116, Char.ofNat 40, Char.ofNat 112, Char.ofNat 105, Char.ofNat 47, Char.ofNat 50, Char.ofNat 94, Char.ofNat 105, Char.ofNat 41, Char.ofNat 32, Char.ofNat 90, Char.ofNat 32, Char.ofNat 100, Char.ofNat 97, Char.ofNat 116, Char.ofNat 97, Char.ofNat 91, Char.ofNat 48, Char.ofNat 93, Char.ofNat 32, Char.ofNat 119, Char.ofNat 105, Char.ofNat 116, Char.ofNat 104, Char.ofNat 32, Char.ofNat 116, Char.ofNat 83, Char.ofNat 121, Char.ofNat 110, Char.ofNat 116, Char.ofNat 104, Char.ofNat 91, Char.ofNat 105, Char.ofNat 93, Char.ofNat 32, Char.ofNat 109, Char.ofNat 97, Char.ofNat 103, Char.ofNat 105, Char.ofNat 99, Char.ofNat 32, Char.ofNat 115, Char.ofNat 116, Char.ofNat 97, Char.ofNat 116, Char.ofNat 101, Char.ofNat 115, Char.ofNat 32, Char.ofNat 97, Char.ofNat 110, Char.ofNat 99, Char.ofNat 91, Char.ofNat 48, Char.ofNat 44, Char.ofNat 115, Char.ofNat 121, Char.ofNat 110, Char.ofNat 116, Char.ofNat 104, Char.ofNat 65, Char.ofNat 110, Char.ofNat 99, Char.ofNat 91, Char.ofNat 105, Char.ofNat 93, Char.ofNat 41, Char.ofNat 32, Char.ofNat 99, Char.ofNat 91, Char.ofNat 48, Char.ofNat 44, Char.ofNat 115, Char.ofNat 121, Char.ofNat 110, Char.ofNat 116, Char.ofNat 104, Char.ofNat 66, Char.ofNat 105, Char.ofNat 116, Char.ofNat 115, Char.ofNat 91, Char.ofNat 105, Char.ofNat 93, Char.ofNat 41, Char.ofNat 10]))

def qecText : String :=
  (String.ofList [Char.ofNat 112, Char.ofNat 97, Char.ofNat 114, Char.ofNat 97, Char.ofNat 109, Char.ofNat 115, Char.ofNat 32, Char.ofNat 32, Char.ofNat 110, Char.ofNat 10, Char.ofNat 10, Char.ofNat 99, Char.ofNat 111, Char.ofNat 100, Char.ofNat 101, Char.ofNat 115, Char.ofNat 58, Char.ofNat 10, Char.ofNat 32, Char.ofNat 32, Char.ofNat 83, Char.ofNat 117, Char.ofNat 114, Char.ofNat 102, Char.ofNat 97, Char.ofNat 99, Char.ofNat 101, Char.ofNat 32, Char.ofNat 91, Char.ofNat 91, Char.ofNat 57, Char.ofNat 44, Char.ofNat 49, Char.ofNat 44, Char.ofNat 51, Char.ofNat 93, Char.ofNat 93, Char.ofNat 58, Char.ofNat 10, Char.ofNat 32, Char.ofNat 32, Char.ofNat 32, Char.ofNat 32, Char.ofNat 115, Char.ofNat 116, Char.ofNat 97, Char.ofNat 98, Char.ofNat 32, Char.ofNat 32, Char.ofNat 32, Char.ofNat 32, Char.ofNat 88, Char.ofNat 91, Char.ofNat 49, Char.ofNat 93, Char.ofNat 88, Char.ofNat 91, Char.ofNat 50, Char.ofNat 93, Char.ofNat 10, Char.ofNat 32, Char.ofNat 32, Char.ofNat 32, Char.ofNat 32, Char.ofNat 115, Char.ofNat 116, Char.ofNat 97, Char.ofNat 98, Char.ofNat 32, Char.ofNat 32, Char.ofNat 32, Char.ofNat 32, Char.ofNat 88, Char.ofNat 91, Char.ofNat 48, Char.ofNat 93, Char.ofNat 88, Char.ofNat 91, Char.ofNat 49, Char.ofNat 93, Char.ofNat 88, Char.ofNat 91, Char.ofNat 51, Char.ofNat 93, Char.ofNat 88, Char.ofNat 91, Char.ofNat 52, Char.ofNat 93, Char.ofNat 10, Char.ofNat 32, Char.ofNat 32, Char.ofNat 32, Char.ofNat 32, Char.ofNat 115, Char.ofNat 116, Char.ofNat 97, Char.ofNat 98, Char.ofNat 32, Char.ofNat 32, Char.ofNat 32, Char.ofNat 32, Char.ofNat 88, Char.ofNat 91, Char.ofNat 52, Char.ofNat 93, Char.ofNat 88, Char.ofNat 91, Char.ofNat 53, Char.ofNat 93, Char.ofNat 88, Char.ofNat 91, Char.ofNat 55, Char.ofNat 93, Char.ofNat 88, Char.ofNat 91, Char.ofNat 56, Char.ofNat 93, Char.ofNat 10, Char.ofNat 32, Char.ofNat 32, Char.ofNat 32, Char.ofNat 32, Char.ofNat 115, Char.ofNat 116, Char.ofNat 97, Char.ofNat 98, Char.ofNat 32, Char.ofNat 32, Char.ofNat 32, Char.ofNat 32, Char.ofNat 88, Char.ofNat 91, Char.ofNat 54, Char.ofNat 93, Char.ofNat 88, Char.ofNat 91, Char.ofNat 55, Char.ofNat 93, Char.ofNat 10, Char.ofNat 32, Char.ofNat 32, Char.ofNat 32, Char.ofNat 32, Char.ofNat 115, Char.ofNat 116, Char.ofNat 97, Char.ofNat 98, Char.ofNat 32, Char.ofNat 32, Char.ofNat 32, Char.ofNat 32, Char.ofNat 90, Char.ofNat 91, Char.ofNat 48, Char.ofNat 93, Char.ofNat 90, Char.ofNat 91, Char.ofNat 51, Char.ofNat 93, Char.ofNat 10, Char.ofNat 32, Char.ofNat 32, Char.ofNat 32, Char.ofNat 32, Char.ofNat 115, Char.ofNat 116, Char.ofNat 97, Char.ofNat 98, Char.ofNat 32, Char.ofNat 32, Char.ofNat 32, Char.ofNat 32, Char.ofNat 90, Char.ofNat 91, Char.ofNat 49, Char.ofNat 93, Char.ofNat 90, Char.ofNat 91, Char.ofNat 50, Char.ofNat 93, Char.ofNat 90, Char.ofNat 91, Char.ofNat 52, Char.ofNat 93, Char.ofNat 90, Char.ofNat 91, Char.ofNat 53, Char.ofNat 93, Char.ofNat 10, Char.ofNat 32, Char.ofNat 32, Char.ofNat 32, Char.ofNat 32, Char.ofNat 115, Char.ofNat 116, Char.ofNat 97, Char.ofNat 98, Char.ofNat 32, Char.ofNat 32, Char.ofNat 32, Char.ofNat 32, Char.ofNat 90, Char.ofNat 91, Char.ofNat 51, Char.ofNat 93, Char.ofNat 90, Char.ofNat 91, Char.ofNat 52, Char.ofNat 93, Char.ofNat 90, Char.ofNat 91, Char.ofNat 54, Char.ofNat 93, Char.ofNat 90, Char.ofNat 91, Char.ofNat 55, Char.ofNat 93, Char.ofNat 10, Char.ofNat 32, Char.ofNat 32, Char.ofNat 32, Char.ofNat 32, Char.ofNat 115, Char.ofNat 116, Char.ofNat 97, Char.ofNat 98, Char.ofNat 32, Char.ofNat 32, Char.ofNat 32, Char.ofNat 32, Char.ofNat 90, Char.ofNat 91, Char.ofNat 53, Char.ofNat 93, Char.ofNat 90, Char.ofNat 91, Char.ofNat 56, Char.ofNat 93, Char.ofNat 10, Char.ofNat 32, Char.ofNat 32, Char.ofNat 32, Char.ofNat 32, Char.ofNat 108, Char.ofNat 111, Char.ofNat 103, Char.ofNat 88, Char.ofNat 91, Char.ofNat 48, Char.ofNat 93, Char.ofNat 32, Char.ofNat 88, Char.ofNat 91, Char.ofNat 48, Char.ofNat 93, Char.ofNat 88, Char.ofNat 91, Char.ofNat 51, Char.ofNat 93, Char.ofNat 88, Char.ofNat 91, Char.ofNat 54, Char.ofNat 93, Char.ofNat 10, Char.ofNat 32, Char.ofNat 32, Char.ofNat 32, Char.ofNat 32, Char.ofNat 108, Char.ofNat 111, Char.ofNat 103, Char.ofNat 90, Char.ofNat 91, Char.ofNat 48, Char.ofNat 93, Char.ofNat 32, Char.ofNat 90, Char.ofNat 91, Char.ofNat 48, Char.ofNat 93, Char.ofNat 90, Char.ofNat 91, Char.ofNat 49, Char.ofNat 93, Char.ofNat 90, Char.ofNat 91, Char.ofNat 50, Char.ofNat 93, Char.ofNat 10, Char.ofNat 10, Char.ofNat 112, Char.ofNat 114, Char.ofNat 111, Char.ofNat 103, Char.ofNat 114, Char.ofNat 97, Char.ofNat 109, Char.ofNat 91, Char.ofNat 76, Char.ofNat 111, Char.ofNat 103, Char.ofNat 105, Char.ofNat 99, Char.ofNat 68, Char.ofNat 97, Char.ofNat 116, Char.ofNat 97, Char.ofNat 58, Char.ofNat 32, Char.ofNat 49, Char.ofNat 44, Char.ofNat 32, Char.ofNat 99, Char.ofNat 58, Char.ofNat 32, Char.ofNat 110, Char.ofNat 42, Char.ofNat 116, Char.ofNat 97, Char.ofNat 98, Char.ofNat 108, Char.ofNat 101, Char.ofNat 109, Char.ofNat 97, Char.ofNat 120, Char.ofNat 40, Char.ofNat 115, Char.ofNat 121, Char.ofNat 110, Char.ofNat 116, Char.ofNat 104, Char.ofNat 66, Char.ofNat 105, Char.ofNat 116, Char.ofNat 115, Char.ofNat 44, Char.ofNat 32, Char.ofNat 110, Char.ofNat 32, Char.ofNat 45, Char.ofNat 32, Char.ofNat 49, Char.ofNat 32, Char.ofNat 43, Char.ofNat 32, Char.ofNat 49, Char.ofNat 41, Char.ofNat 44, Char.ofNat 32, Char.ofNat 97, Char.ofNat 110, Char.ofNat 99, Char.ofNat 105, Char.ofNat 108, Char.ofNat 108, Char.ofNat 97, Char.ofNat 58, Char.ofNat 32, Char.ofNat 110, Char.ofNat 42, Char.ofNat 116, Char.ofNat 97, Char.ofNat 98, Char.ofNat 108, Char.ofNat 101, Char.ofNat 109, Char.ofNat 97, Char.ofNat 120, Char.ofNat 40, Char.ofNat 115, Char.ofNat 121, Char.ofNat 110, Char.ofNat 116, Char.ofNat 104, Char.ofNat 65, Char.ofNat 110, Char.ofNat 99, Char.ofNat 44, Char.ofNat 32, Char.ofNat 110, Char.ofNat 32, Char.ofNat 45, Char.ofNat 32, Char.ofNat 49, Char.ofNat 32, Char.ofNat 43, Char.ofNat 32, Char.ofNat 49, Char.ofNat 41, Char.ofNat 93, Char.ofNat 32, Char.ofNat 40, Char.ofNat 83, Char.ofNat 117, Char.ofNat 114, Char.ofNat 102, Char.ofNat 97, Char.ofNat 99, Char.ofNat 101, Char.ofNat 91, Char.ofNat 49, Char.ofNat 93, Char.ofNat 32, Char.ofNat 76, Char.ofNat 111, Char.ofNat 103, Char.ofNat 105, Char.ofNat 99, Char.ofNat 68, Char.ofNat 97, Char.ofNat 116, Char.ofNat 97, Char.ofNat 44, Char.ofNat 32, Char.ofNat 83, Char.ofNat 117, Char.ofNat 114, Char.ofNat 102, Char.ofNat 97, Char.ofNat 99, Char.ofNat 101, Char.ofNat 91, Char.ofNat 48, Char.ofNat 93, Char.ofNat 32, Char.ofNat 76, Char.ofNat 111, Char.ofNat 103, Char.ofNat 105, Char.ofNat 99, Char.ofNat 97, Char.ofNat 108, Char.ofNat 65, Char.ofNat 110, Char.ofNat 99, Char.ofNat 105, Char.ofNat 108, Char.ofNat 108, Char.ofNat 97, Char.ofNat 41, Char.ofNat 58, Char.ofNat 10, Char.ofNat 32, Char.ofNat 32, Char.ofNat 102, Char.ofNat 111, Char.ofNat 114, Char.ofNat 32, Char.ofNat 48, Char.ofNat 32, Char.ofNat 60, Char.ofNat 61, Char.ofNat 32, Char.ofNat 105, Char.ofNat 32, Char.ofNat 60, Char.ofNat 32, Char.ofNat 110, Char.ofNat 58, Char.ofNat 10, Char.ofNat 32, Char.ofNat 32, Char.ofNat 32, Char.ofNat 32, Char.ofNat 112, Char.ofNat 112, Char.ofNat 109, Char.ofNat 114, Char.ofNat 111, Char.ofNat 116, Char.ofNat 40, Char.ofNat 112, Char.ofNat 105, Char.ofNat 47, Char.ofNat 50, Char.ofNat 94, Char.ofNat 105, Char.ofNat 41, Char.ofNat 32, Char.ofNat 90, Char.ofNat 91, Char.ofNat 76, Char.ofNat 111, Char.ofNat 103, Char.ofNat 105, Char.ofNat 99, Char.ofNat 68, Char.ofNat 97, Char.ofNat 116, Char.ofNat 97, Char.ofNat 91, Char.ofNat 48, Char.ofNat 93, Char.ofNat 91, Char.ofNat 48, Char.ofNat 93, Char.ofNat 93, Char.ofNat 32, Char.ofNat 119, Char.ofNat 105, Char.ofNat 116, Char.ofNat 104, Char.ofNat 32, Char.ofNat 116, Char.ofNat 83, Char.ofNat 121, Char.ofNat 110, Char.ofNat 116, Char.ofNat 104, Char.ofNat 91, Char.ofNat 105, Char.ofNat 93, Char.ofNat 32, Char.ofNat 109, Char.ofNat 97, Char.ofNat 103, Char.ofNat 105, Char.ofNat 99, Char.ofNat 32, Char.ofNat 115, Char.ofNat 116, Char.ofNat 97, Char.ofNat 116, Char.ofNat 101, Char.ofNat 115, Char.ofNat 32, Char.ofNat 114, Char.ofNat 111, Char.ofNat 117, Char.ofNat 110, Char.ofNat 100, Char.ofNat 115, Char.ofNat 61, Char.ofNat 51, Char.ofNat 32, Char.ofNat 97, Char.ofNat 110, Char.ofNat 99, Char.ofNat 105, Char.ofNat 108, Char.ofNat 108, Char.ofNat 97, Char.ofNat 91, Char.ofNat 105, Char.ofNat 42, Char.ofNat 116, Char.ofNat 97, Char.ofNat 98, Char.ofNat 108, Char.ofNat 101, Char.ofNat 109, Char.ofNat 97, Char.ofNat 120, Char.ofNat 40, Char.ofNat 115, Char.ofNat 121, Char.ofNat 110, Char.ofNat 116, Char.ofNat 104, Char.ofNat 65, Char.ofNat 110, Char.ofNat 99, Char.ofNat 44, Char.ofNat 32, Char.ofNat 110, Char.ofNat 32, Char.ofNat 45, Char.ofNat 32, Char.ofNat 49, Char.ofNat 32, Char.ofNat 43, Char.ofNat 32, Char.ofNat 49, Char.ofNat 41, Char.ofNat 44, Char.ofNat 105, Char.ofNat 42, Char.ofNat 116, Char.ofNat 97, Char.ofNat 98, Char.ofNat 108, Char.ofNat 101, Char.ofNat 109, Char.ofNat 97, Char.ofNat 120, Char.ofNat 40, Char.ofNat 115, Char.ofNat 121, Char.ofNat 110, Char.ofNat 116, Char.ofNat 104, Char.ofNat 65, Char.ofNat 110, Char.ofNat 99, Char.ofNat 44, Char.ofNat 32, Char.ofNat 110, Char.ofNat 32, Char.ofNat 45, Char.ofNat 32, Char.ofNat 49, Char.ofNat 32, Char.ofNat 43, Char.ofNat 32, Char.ofNat 49, Char.ofNat 41, Char.ofNat 32, Char.ofNat 43, Char.ofNat 32, Char.ofNat 115, Char.ofNat 121, Char.ofNat 110, Char.ofNat 116, Char.ofNat 104, Char.ofNat 65, Char.ofNat 110, Char.ofNat 99, Char.ofNat 91, Char.ofNat 105, Char.ofNat 93, Char.ofNat 41, Char.ofNat 32, Char.ofNat 99, Char.ofNat 91, Char.ofNat 105, Char.ofNat 42, Char.ofNat 116, Char.ofNat 97, Char.ofNat 98, Char.ofNat 108, Char.ofNat 101, Char.ofNat 109, Char.ofNat 97, Char.ofNat 120, Char.ofNat 40, Char.ofNat 115, Char.ofNat 121, Char.ofNat 110, Char.ofNat 116, Char.ofNat 104, Char.ofNat 66, Char.ofNat 105, Char.ofNat 116, Char.ofNat 115, Char.ofNat 44, Char.ofNat 32, Char.ofNat 110, Char.ofNat 32, Char.ofNat 45, Char.ofNat 32, Char.ofNat 49, Char.ofNat 32, Char.ofNat 43, Char.ofNat 32, Char.ofNat 49, Char.ofNat 41, Char.ofNat 44, Char.ofNat 105, Char.ofNat 42, Char.ofNat 116, Char.ofNat 97, Char.ofNat 98, Char.ofNat 108, Char.ofNat 101, Char.ofNat 109, Char.ofNat 97, Char.ofNat 120, Char.ofNat 40, Char.ofNat 115, Char.ofNat 121, Char.ofNat 110, Char.ofNat 116, Char.ofNat 104, Char.ofNat 66, Char.ofNat 105, Char.ofNat 116, Char.ofNat 115, Char.ofNat 44, Char.ofNat 32, Char.ofNat 110, Char.ofNat 32, Char.ofNat 45, Char.ofNat 32, Char.ofNat 49, Char.ofNat 32, Char.ofNat 43, Char.ofNat 32, Char.ofNat 49, Char.ofNat 41, Char.ofNat 32, Char.ofNat 43, Char.ofNat 32, Char.ofNat 115, Char.ofNat 121, Char.ofNat 110, Char.ofNat 116, Char.ofNat 104, Char.ofNat 66, Char.ofNat 105, Char.ofNat 116, Char.ofNat 115, Char.ofNat 91, Char.ofNat 105, Char.ofNat 93, Char.ofNat 41, Char.ofNat 32, Char.ofNat 114, Char.ofNat 101, Char.ofNat 113, Char.ofNat 117, Char.ofNat 105, Char.ofNat 114, Char.ofNat 101, Char.ofNat 115, Char.ofNat 61, Char.ofNat 99, Char.ofNat 111, Char.ofNat 109, Char.ofNat 109, Char.ofNat 117, Char.ofNat 116, Char.ofNat 105, Char.ofNat 110, Char.ofNat 103, Char.ofNat 95, Char.ofNat 102, Char.ofNat 97, Char.ofNat 99, Char.ofNat 116, Char.ofNat 111, Char.ofNat 114, Char.ofNat 115, Char.ofNat 40, Char.ofNat 80, Char.ofNat 41, Char.ofNat 32, Char.ofNat 99, Char.ofNat 111, Char.ofNat 109, Char.ofNat 109, Char.ofNat 117, Char.ofNat 116, Char.ofNat 105, Char.ofNat 110, Char.ofNat 103, Char.ofNat 61, Char.ofNat 112, Char.ofNat 114, Char.ofNat 111, Char.ofNat 118, Char.ofNat 101, Char.ofNat 100, Char.ofNat 10, Char.ofNat 10, Char.ofNat 114, Char.ofNat 101, Char.ofNat 115, Char.ofNat 111, Char.ofNat 117, Char.ofNat 114, Char.ofNat 99, Char.ofNat 101, Char.ofNat 32, Char.ofNat 123, Char.ofNat 32, Char.ofNat 109, Char.ofNat 101, Char.ofNat 114, Char.ofNat 103, Char.ofNat 101, Char.ofNat 115, Char.ofNat 58, Char.ofNat 32, Char.ofNat 48, Char.ofNat 44, Char.ofNat 32, Char.ofNat 101, Char.ofNat 120, Char.ofNat 116, Char.ofNat 114, Char.ofNat 97, Char.ofNat 99, Char.ofNat 116, Char.ofNat 115, Char.ofNat 58, Char.ofNat 32, Char.ofNat 48, Char.ofNat 44, Char.ofNat 32, Char.ofNat 100, Char.ofNat 101, Char.ofNat 99, Char.ofNat 111, Char.ofNat 100, Char.ofNat 101, Char.ofNat 115, Char.ofNat 58, Char.ofNat 32, Char.ofNat 48, Char.ofNat 44, Char.ofNat 32, Char.ofNat 97, Char.ofNat 108, Char.ofNat 108, Char.ofNat 111, Char.ofNat 99, Char.ofNat 115, Char.ofNat 58, Char.ofNat 32, Char.ofNat 48, Char.ofNat 44, Char.ofNat 32, Char.ofNat 109, Char.ofNat 97, Char.ofNat 103, Char.ofNat 105, Char.ofNat 99, Char.ofNat 58, Char.ofNat 32, Char.ofNat 48, Char.ofNat 44, Char.ofNat 32, Char.ofNat 102, Char.ofNat 114, Char.ofNat 97, Char.ofNat 109, Char.ofNat 101, Char.ofNat 115, Char.ofNat 58, Char.ofNat 32, Char.ofNat 48, Char.ofNat 44, Char.ofNat 32, Char.ofNat 112, Char.ofNat 112, Char.ofNat 109, Char.ofNat 114, Char.ofNat 111, Char.ofNat 116, Char.ofNat 115, Char.ofNat 58, Char.ofNat 32, Char.ofNat 49, Char.ofNat 44, Char.ofNat 32, Char.ofNat 108, Char.ofNat 111, Char.ofNat 103, Char.ofNat 95, Char.ofNat 109, Char.ofNat 101, Char.ofNat 97, Char.ofNat 115, Char.ofNat 58, Char.ofNat 32, Char.ofNat 48, Char.ofNat 44, Char.ofNat 32, Char.ofNat 99, Char.ofNat 97, Char.ofNat 108, Char.ofNat 108, Char.ofNat 115, Char.ofNat 58, Char.ofNat 32, Char.ofNat 48, Char.ofNat 44, Char.ofNat 32, Char.ofNat 108, Char.ofNat 111, Char.ofNat 111, Char.ofNat 112, Char.ofNat 115, Char.ofNat 58, Char.ofNat 32, Char.ofNat 49, Char.ofNat 44, Char.ofNat 32, Char.ofNat 103, Char.ofNat 117, Char.ofNat 97, Char.ofNat 114, Char.ofNat 100, Char.ofNat 115, Char.ofNat 58, Char.ofNat 32, Char.ofNat 48, Char.ofNat 44, Char.ofNat 32, Char.ofNat 112, Char.ofNat 114, Char.ofNat 101, Char.ofNat 112, Char.ofNat 115, Char.ofNat 58, Char.ofNat 32, Char.ofNat 48, Char.ofNat 32, Char.ofNat 125, Char.ofNat 10])

end FormalRV.Examples.ResourceComposition.Table

namespace FormalRV.Examples.ResourceComposition.Table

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

def normalizedSource : FormalRV.QParamQEC.Syntax.SourceFile := { params := ["n"], gadgets := [], progQubits := (some (.lit 1)), progBits := (some (.lit 0)), progBody := (some (.forRange "i" (.lit 0) (.var "n") (.ppmRot false [{ qubit := (.lit 0), kind := .z, reg := .q }] (.var "i") (.idx "tSynth" (.var "i")) (.lit 0) (.idx "synthAnc" (.var "i")) (.lit 0) (.idx "synthBits" (.var "i"))))), codeDecl := (some ("surface", 3)), witnessDecl := none, codes := [] }

-- Exact source linkage. Binder-renaming cases require a future alpha-equivalence certificate.
theorem normalized_source_checked : normalizedSource = source := by rfl

#verify_clean normalized_source_checked

def plans : List (Option String × Plan) := [(none, (.node { source := (.forRange "i" (.lit 0) (.var "n") (.ppmRot false [{ qubit := (.lit 0), kind := .z, reg := .q }] (.var "i") (.idx "tSynth" (.var "i")) (.lit 0) (.idx "synthAnc" (.var "i")) (.lit 0) (.idx "synthBits" (.var "i")))), target := (.forRange "i" (.lit 0) (.var "n") (.stmt (.ppmRot { rneg := false, raxis := [{ lfam := "LogicData", patch := (.lit 0), logical := (.lit 0), lkind := .z, boundDepth := 0 }], rcommuting := true, rexp := (.var "i"), rmagic := (.arr "tSynth" (.var "i")), ranc := { lo := (.add (.mul (.var "i") (.tableMax "synthAnc" (.add (.sub (.var "n") (.lit 1)) (.lit 1)))) (.lit 0)), hi := (.add (.mul (.var "i") (.tableMax "synthAnc" (.add (.sub (.var "n") (.lit 1)) (.lit 1)))) (.arr "synthAnc" (.var "i"))) }, rbits := { lo := (.add (.mul (.var "i") (.tableMax "synthBits" (.add (.sub (.var "n") (.lit 1)) (.lit 1)))) (.lit 0)), hi := (.add (.mul (.var "i") (.tableMax "synthBits" (.add (.sub (.var "n") (.lit 1)) (.lit 1)))) (.arr "synthBits" (.var "i"))) }, rrounds := (.lit 3) }))), before := { resources := { syndrome := (.lit 0), physical := (.lit 0), logical := (.lit 0), records := (.lit 0) }, recordSlots := [], recordExports := [], ports := [], binders := [], wireOffset := (.lit 0), depth := 0, blockNext := 0 }, after := { resources := { syndrome := (.lit 0), physical := (.mul (.var "n") (.tableMax "synthAnc" (.add (.sub (.var "n") (.lit 1)) (.lit 1)))), logical := (.lit 0), records := (.mul (.var "n") (.tableMax "synthBits" (.add (.sub (.var "n") (.lit 1)) (.lit 1)))) }, recordSlots := [], recordExports := [], ports := [], binders := [], wireOffset := (.lit 0), depth := 0, blockNext := 0 }, serialBefore := 0, serialAfter := 0, losses := { mixedAxis := 0, axisErased := 0, outcomeSlot := 0, condMerged := 0, condFlattened := 0, magicSiteErased := 0, ancUnprepared := 0, yPrepUnfreed := 0, prepStateErased := 0, rotDetail := 0, frameP := 0, frameC := 0 }, loopPitch := (some { syndrome := (.lit 0), physical := (.tableMax "synthAnc" (.add (.sub (.var "n") (.lit 1)) (.lit 1))), logical := (.lit 0), records := (.tableMax "synthBits" (.add (.sub (.var "n") (.lit 1)) (.lit 1))) }), callee := none } [(.node { source := (.ppmRot false [{ qubit := (.lit 0), kind := .z, reg := .q }] (.var "i") (.idx "tSynth" (.var "i")) (.lit 0) (.idx "synthAnc" (.var "i")) (.lit 0) (.idx "synthBits" (.var "i"))), target := (.stmt (.ppmRot { rneg := false, raxis := [{ lfam := "LogicData", patch := (.lit 0), logical := (.lit 0), lkind := .z, boundDepth := 0 }], rcommuting := true, rexp := (.var "i"), rmagic := (.arr "tSynth" (.var "i")), ranc := { lo := (.lit 0), hi := (.arr "synthAnc" (.var "i")) }, rbits := { lo := (.lit 0), hi := (.arr "synthBits" (.var "i")) }, rrounds := (.lit 3) })), before := { resources := { syndrome := (.lit 0), physical := (.lit 0), logical := (.lit 0), records := (.lit 0) }, recordSlots := [], recordExports := [], ports := [], binders := [("i", (.lit 0), (.var "n"))], wireOffset := (.lit 0), depth := 1, blockNext := 0 }, after := { resources := { syndrome := (.lit 0), physical := (.arr "synthAnc" (.var "i")), logical := (.lit 0), records := (.arr "synthBits" (.var "i")) }, recordSlots := [], recordExports := [], ports := [], binders := [("i", (.lit 0), (.var "n"))], wireOffset := (.lit 0), depth := 1, blockNext := 0 }, serialBefore := 0, serialAfter := 0, losses := { mixedAxis := 0, axisErased := 0, outcomeSlot := 0, condMerged := 0, condFlattened := 0, magicSiteErased := 0, ancUnprepared := 0, yPrepUnfreed := 0, prepStateErased := 0, rotDetail := 0, frameP := 0, frameC := 0 }, loopPitch := none, callee := none } [])]))]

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

artifact_text_def actualSource from "FormalRV/Examples/ResourceComposition/Table.qppm"
artifact_text_def actualTarget from "FormalRV/Examples/ResourceComposition/Table.qec"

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

end FormalRV.Examples.ResourceComposition.Table
