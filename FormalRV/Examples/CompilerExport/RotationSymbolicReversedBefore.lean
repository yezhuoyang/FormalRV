import FormalRV.Compile.NativePlan.NativePlanRecords
import FormalRV.QParamQEC.Syntax

/-!
# Compiler artifact `FormalRV.CompilerExportTests.RotationSymbolicReversedBefore`

Generated from the actual OCaml source and target ASTs.
No compilation rule is replayed here, and loops and calls are not expanded.
The exporter, the source parser and the association of raw text with tree are trusted
boundaries.
-/

namespace FormalRV.CompilerExportTests.RotationSymbolicReversedBefore

def source : FormalRV.QParamQEC.Syntax.SourceFile :=
  { params := ["n", "e"], gadgets := [], progQubits := (some (.lit 1)), progBits := (some (.lit 1)), progBody := (some (.ppmRot false [{ qubit := (.lit 0), kind := .z, reg := .q }] (.var "e") (.lit 1) (.add (.var "n") (.lit 1)) (.var "n") (.lit 0) (.lit 1))), codeDecl := (some ("surface", 1)), witnessDecl := none, codes := [] }

def target : FormalRV.QParamQEC.Syntax.File :=
  { params := ["n", "e"], witness := [], codes := [{ name := "Surface", n := 1, k := 1, d := 1, stabs := [], logX := [(.uniform .x [0])], logZ := [(.uniform .z [0])] }], mergedDecls := [], gadgets := [], progFormals := [(.fam "Surface" (.lit 1) "LogicData"), (.fam "Surface" (.lit 0) "LogicalAncilla")], progQ := (some (.lit 1)), progC := (some (.lit 1)), progAnc := (some (.var "n")), body := (.stmt (.ppmRot { rneg := false, raxis := [{ lfam := "LogicData", patch := (.lit 0), logical := (.lit 0), lkind := .z, boundDepth := 0 }], rcommuting := true, rexp := (.var "e"), rmagic := (.lit 1), ranc := { lo := (.add (.var "n") (.lit 1)), hi := (.var "n") }, rbits := { lo := (.lit 0), hi := (.lit 1) }, rrounds := (.lit 1) })), ftotals := { tBits := (.lit 1), tAnc := (.var "n"), tQubits := (.lit 1) } }

def sourceText : Option String :=
  (some "params n, e\ncode surface d=1\nprogram[q: 1, c: 1]:\n  ppmrot(pi/2^e) Z data[0] with 1 magic states anc[n+1,n) c[0,1)\n")

def qecText : String :=
  (String.ofList [Char.ofNat 112, Char.ofNat 97, Char.ofNat 114, Char.ofNat 97, Char.ofNat 109, Char.ofNat 115, Char.ofNat 32, Char.ofNat 32, Char.ofNat 110, Char.ofNat 44, Char.ofNat 32, Char.ofNat 101, Char.ofNat 10, Char.ofNat 10, Char.ofNat 99, Char.ofNat 111, Char.ofNat 100, Char.ofNat 101, Char.ofNat 115, Char.ofNat 58, Char.ofNat 10, Char.ofNat 32, Char.ofNat 32, Char.ofNat 83, Char.ofNat 117, Char.ofNat 114, Char.ofNat 102, Char.ofNat 97, Char.ofNat 99, Char.ofNat 101, Char.ofNat 32, Char.ofNat 91, Char.ofNat 91, Char.ofNat 49, Char.ofNat 44, Char.ofNat 49, Char.ofNat 44, Char.ofNat 49, Char.ofNat 93, Char.ofNat 93, Char.ofNat 58, Char.ofNat 10, Char.ofNat 32, Char.ofNat 32, Char.ofNat 32, Char.ofNat 32, Char.ofNat 108, Char.ofNat 111, Char.ofNat 103, Char.ofNat 88, Char.ofNat 91, Char.ofNat 48, Char.ofNat 93, Char.ofNat 32, Char.ofNat 88, Char.ofNat 91, Char.ofNat 48, Char.ofNat 93, Char.ofNat 10, Char.ofNat 32, Char.ofNat 32, Char.ofNat 32, Char.ofNat 32, Char.ofNat 108, Char.ofNat 111, Char.ofNat 103, Char.ofNat 90, Char.ofNat 91, Char.ofNat 48, Char.ofNat 93, Char.ofNat 32, Char.ofNat 90, Char.ofNat 91, Char.ofNat 48, Char.ofNat 93, Char.ofNat 10, Char.ofNat 10, Char.ofNat 112, Char.ofNat 114, Char.ofNat 111, Char.ofNat 103, Char.ofNat 114, Char.ofNat 97, Char.ofNat 109, Char.ofNat 91, Char.ofNat 76, Char.ofNat 111, Char.ofNat 103, Char.ofNat 105, Char.ofNat 99, Char.ofNat 68, Char.ofNat 97, Char.ofNat 116, Char.ofNat 97, Char.ofNat 58, Char.ofNat 32, Char.ofNat 49, Char.ofNat 44, Char.ofNat 32, Char.ofNat 99, Char.ofNat 58, Char.ofNat 32, Char.ofNat 49, Char.ofNat 44, Char.ofNat 32, Char.ofNat 97, Char.ofNat 110, Char.ofNat 99, Char.ofNat 105, Char.ofNat 108, Char.ofNat 108, Char.ofNat 97, Char.ofNat 58, Char.ofNat 32, Char.ofNat 110, Char.ofNat 93, Char.ofNat 32, Char.ofNat 40, Char.ofNat 83, Char.ofNat 117, Char.ofNat 114, Char.ofNat 102, Char.ofNat 97, Char.ofNat 99, Char.ofNat 101, Char.ofNat 91, Char.ofNat 49, Char.ofNat 93, Char.ofNat 32, Char.ofNat 76, Char.ofNat 111, Char.ofNat 103, Char.ofNat 105, Char.ofNat 99, Char.ofNat 68, Char.ofNat 97, Char.ofNat 116, Char.ofNat 97, Char.ofNat 44, Char.ofNat 32, Char.ofNat 83, Char.ofNat 117, Char.ofNat 114, Char.ofNat 102, Char.ofNat 97, Char.ofNat 99, Char.ofNat 101, Char.ofNat 91, Char.ofNat 48, Char.ofNat 93, Char.ofNat 32, Char.ofNat 76, Char.ofNat 111, Char.ofNat 103, Char.ofNat 105, Char.ofNat 99, Char.ofNat 97, Char.ofNat 108, Char.ofNat 65, Char.ofNat 110, Char.ofNat 99, Char.ofNat 105, Char.ofNat 108, Char.ofNat 108, Char.ofNat 97, Char.ofNat 41, Char.ofNat 58, Char.ofNat 10, Char.ofNat 32, Char.ofNat 32, Char.ofNat 112, Char.ofNat 112, Char.ofNat 109, Char.ofNat 114, Char.ofNat 111, Char.ofNat 116, Char.ofNat 40, Char.ofNat 112, Char.ofNat 105, Char.ofNat 47, Char.ofNat 50, Char.ofNat 94, Char.ofNat 101, Char.ofNat 41, Char.ofNat 32, Char.ofNat 90, Char.ofNat 91, Char.ofNat 76, Char.ofNat 111, Char.ofNat 103, Char.ofNat 105, Char.ofNat 99, Char.ofNat 68, Char.ofNat 97, Char.ofNat 116, Char.ofNat 97, Char.ofNat 91, Char.ofNat 48, Char.ofNat 93, Char.ofNat 91, Char.ofNat 48, Char.ofNat 93, Char.ofNat 93, Char.ofNat 32, Char.ofNat 119, Char.ofNat 105, Char.ofNat 116, Char.ofNat 104, Char.ofNat 32, Char.ofNat 49, Char.ofNat 32, Char.ofNat 109, Char.ofNat 97, Char.ofNat 103, Char.ofNat 105, Char.ofNat 99, Char.ofNat 32, Char.ofNat 115, Char.ofNat 116, Char.ofNat 97, Char.ofNat 116, Char.ofNat 101, Char.ofNat 115, Char.ofNat 32, Char.ofNat 114, Char.ofNat 111, Char.ofNat 117, Char.ofNat 110, Char.ofNat 100, Char.ofNat 115, Char.ofNat 61, Char.ofNat 49, Char.ofNat 32, Char.ofNat 97, Char.ofNat 110, Char.ofNat 99, Char.ofNat 105, Char.ofNat 108, Char.ofNat 108, Char.ofNat 97, Char.ofNat 91, Char.ofNat 110, Char.ofNat 32, Char.ofNat 43, Char.ofNat 32, Char.ofNat 49, Char.ofNat 44, Char.ofNat 110, Char.ofNat 41, Char.ofNat 32, Char.ofNat 99, Char.ofNat 91, Char.ofNat 48, Char.ofNat 44, Char.ofNat 49, Char.ofNat 41, Char.ofNat 32, Char.ofNat 114, Char.ofNat 101, Char.ofNat 113, Char.ofNat 117, Char.ofNat 105, Char.ofNat 114, Char.ofNat 101, Char.ofNat 115, Char.ofNat 61, Char.ofNat 99, Char.ofNat 111, Char.ofNat 109, Char.ofNat 109, Char.ofNat 117, Char.ofNat 116, Char.ofNat 105, Char.ofNat 110, Char.ofNat 103, Char.ofNat 95, Char.ofNat 102, Char.ofNat 97, Char.ofNat 99, Char.ofNat 116, Char.ofNat 111, Char.ofNat 114, Char.ofNat 115, Char.ofNat 40, Char.ofNat 80, Char.ofNat 41, Char.ofNat 32, Char.ofNat 99, Char.ofNat 111, Char.ofNat 109, Char.ofNat 109, Char.ofNat 117, Char.ofNat 116, Char.ofNat 105, Char.ofNat 110, Char.ofNat 103, Char.ofNat 61, Char.ofNat 112, Char.ofNat 114, Char.ofNat 111, Char.ofNat 118, Char.ofNat 101, Char.ofNat 100, Char.ofNat 10, Char.ofNat 10, Char.ofNat 114, Char.ofNat 101, Char.ofNat 115, Char.ofNat 111, Char.ofNat 117, Char.ofNat 114, Char.ofNat 99, Char.ofNat 101, Char.ofNat 32, Char.ofNat 123, Char.ofNat 32, Char.ofNat 109, Char.ofNat 101, Char.ofNat 114, Char.ofNat 103, Char.ofNat 101, Char.ofNat 115, Char.ofNat 58, Char.ofNat 32, Char.ofNat 48, Char.ofNat 44, Char.ofNat 32, Char.ofNat 101, Char.ofNat 120, Char.ofNat 116, Char.ofNat 114, Char.ofNat 97, Char.ofNat 99, Char.ofNat 116, Char.ofNat 115, Char.ofNat 58, Char.ofNat 32, Char.ofNat 48, Char.ofNat 44, Char.ofNat 32, Char.ofNat 100, Char.ofNat 101, Char.ofNat 99, Char.ofNat 111, Char.ofNat 100, Char.ofNat 101, Char.ofNat 115, Char.ofNat 58, Char.ofNat 32, Char.ofNat 48, Char.ofNat 44, Char.ofNat 32, Char.ofNat 97, Char.ofNat 108, Char.ofNat 108, Char.ofNat 111, Char.ofNat 99, Char.ofNat 115, Char.ofNat 58, Char.ofNat 32, Char.ofNat 48, Char.ofNat 44, Char.ofNat 32, Char.ofNat 109, Char.ofNat 97, Char.ofNat 103, Char.ofNat 105, Char.ofNat 99, Char.ofNat 58, Char.ofNat 32, Char.ofNat 48, Char.ofNat 44, Char.ofNat 32, Char.ofNat 102, Char.ofNat 114, Char.ofNat 97, Char.ofNat 109, Char.ofNat 101, Char.ofNat 115, Char.ofNat 58, Char.ofNat 32, Char.ofNat 48, Char.ofNat 44, Char.ofNat 32, Char.ofNat 112, Char.ofNat 112, Char.ofNat 109, Char.ofNat 114, Char.ofNat 111, Char.ofNat 116, Char.ofNat 115, Char.ofNat 58, Char.ofNat 32, Char.ofNat 49, Char.ofNat 44, Char.ofNat 32, Char.ofNat 108, Char.ofNat 111, Char.ofNat 103, Char.ofNat 95, Char.ofNat 109, Char.ofNat 101, Char.ofNat 97, Char.ofNat 115, Char.ofNat 58, Char.ofNat 32, Char.ofNat 48, Char.ofNat 44, Char.ofNat 32, Char.ofNat 99, Char.ofNat 97, Char.ofNat 108, Char.ofNat 108, Char.ofNat 115, Char.ofNat 58, Char.ofNat 32, Char.ofNat 48, Char.ofNat 44, Char.ofNat 32, Char.ofNat 108, Char.ofNat 111, Char.ofNat 111, Char.ofNat 112, Char.ofNat 115, Char.ofNat 58, Char.ofNat 32, Char.ofNat 48, Char.ofNat 44, Char.ofNat 32, Char.ofNat 103, Char.ofNat 117, Char.ofNat 97, Char.ofNat 114, Char.ofNat 100, Char.ofNat 115, Char.ofNat 58, Char.ofNat 32, Char.ofNat 48, Char.ofNat 44, Char.ofNat 32, Char.ofNat 112, Char.ofNat 114, Char.ofNat 101, Char.ofNat 112, Char.ofNat 115, Char.ofNat 58, Char.ofNat 32, Char.ofNat 48, Char.ofNat 32, Char.ofNat 125, Char.ofNat 10])

end FormalRV.CompilerExportTests.RotationSymbolicReversedBefore

namespace FormalRV.CompilerExportTests.RotationSymbolicReversedBefore

open FormalRV.Compile.NativeLoweringPlan

def normalizedSource : FormalRV.QParamQEC.Syntax.SourceFile := { params := ["n", "e"], gadgets := [], progQubits := (some (.lit 1)), progBits := (some (.lit 1)), progBody := (some (.ppmRot false [{ qubit := (.lit 0), kind := .z, reg := .q }] (.var "e") (.lit 1) (.add (.var "n") (.lit 1)) (.var "n") (.lit 0) (.lit 1))), codeDecl := (some ("surface", 1)), witnessDecl := none, codes := [] }

-- Exact source linkage. Binder-renaming cases require a future alpha-equivalence certificate.
theorem normalized_source_checked : normalizedSource = source := by rfl

#verify_clean normalized_source_checked

def plans : List (Option String × Plan) := [(none, (.node { source := (.ppmRot false [{ qubit := (.lit 0), kind := .z, reg := .q }] (.var "e") (.lit 1) (.add (.var "n") (.lit 1)) (.var "n") (.lit 0) (.lit 1)), target := (.stmt (.ppmRot { rneg := false, raxis := [{ lfam := "LogicData", patch := (.lit 0), logical := (.lit 0), lkind := .z, boundDepth := 0 }], rcommuting := true, rexp := (.var "e"), rmagic := (.lit 1), ranc := { lo := (.add (.var "n") (.lit 1)), hi := (.var "n") }, rbits := { lo := (.lit 0), hi := (.lit 1) }, rrounds := (.lit 1) })), before := { resources := { syndrome := (.lit 0), physical := (.lit 0), logical := (.lit 0), records := (.lit 0) }, recordSlots := [], recordExports := [], ports := [], binders := [], wireOffset := (.lit 0), depth := 0, blockNext := 0 }, after := { resources := { syndrome := (.lit 0), physical := (.var "n"), logical := (.lit 0), records := (.lit 1) }, recordSlots := [], recordExports := [], ports := [], binders := [], wireOffset := (.lit 0), depth := 0, blockNext := 0 }, serialBefore := 0, serialAfter := 0, losses := { mixedAxis := 0, axisErased := 0, outcomeSlot := 0, condMerged := 0, condFlattened := 0, magicSiteErased := 0, ancUnprepared := 0, yPrepUnfreed := 0, prepStateErased := 0, rotDetail := 0, frameP := 0, frameC := 0 }, loopPitch := none, callee := none } []))]

-- One kernel decision checks the combined gates; earlier interfaces are projections.
theorem records_checked :
    FormalRV.Compile.NativePlanRecords.checkFile normalizedSource target plans = true := by
  decide +kernel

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

end FormalRV.CompilerExportTests.RotationSymbolicReversedBefore
