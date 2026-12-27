import FormalRV.QParamQEC.Syntax
import FormalRV.Compile.Validation.TranslationValidation
import FormalRV.Compile.Validation.ValidationTraversal
import FormalRV.Compile.Validation.ValidatedAdaptive
import FormalRV.Compile.Validation.ValidatedSequence

/-!
# Compiler artifact `FormalRV.CompilerExportTests.JointZZ`

Generated from the actual OCaml source and target ASTs.
No compilation rule is replayed here, and loops and calls are not expanded.
The exporter, the source parser and the association of raw text with tree are trusted
boundaries.
-/

namespace FormalRV.CompilerExportTests.JointZZ

def source : FormalRV.QParamQEC.Syntax.SourceFile :=
  { params := [], gadgets := [], progQubits := (some (.lit 3)), progBits := (some (.lit 8)), progBody := (some (.app (.measP [{ qubit := (.lit 0), kind := .z, reg := .q }, { qubit := (.lit 1), kind := .z, reg := .q }] { idx := (.lit 0), reg := .c }) (.cond { idx := (.lit 0), reg := .c } (.frameP [{ qubit := (.lit 0), kind := .x, reg := .q }])))), codeDecl := (some ("surface", 3)), witnessDecl := none, codes := [] }

def target : FormalRV.QParamQEC.Syntax.File :=
  { params := [], witness := [], codes := [{ name := "Surface", n := 9, k := 1, d := 3, stabs := [(.uniform .x [1, 2]), (.uniform .x [0, 1, 3, 4]), (.uniform .x [4, 5, 7, 8]), (.uniform .x [6, 7]), (.uniform .z [0, 3]), (.uniform .z [1, 2, 4, 5]), (.uniform .z [3, 4, 6, 7]), (.uniform .z [5, 8])], logX := [(.uniform .x [0, 3, 6])], logZ := [(.uniform .z [0, 1, 2])] }], mergedDecls := [("merged2", "Surface", 2)], gadgets := [], progFormals := [(.fam "Surface" (.lit 3) "LogicData"), (.fam "Surface" (.lit 0) "LogicalAncilla")], progQ := (some (.lit 3)), progC := (some (.lit 48)), progAnc := (some (.lit 55)), body := (.seq (.seq (.seq (.seq (.stmt (.alloc .phys { lo := (.lit 0), hi := (.lit 1) })) (.stmt (.prepPlus { lo := (.lit 0), hi := (.lit 1) }))) (.stmt (.alloc .phys { lo := (.lit 1), hi := (.lit 7) }))) (.seq (.seq (.seq (.seq (.stmt (.mergeOp [{ lfam := "LogicData", patch := (.lit 0), logical := (.lit 0), lkind := .z, boundDepth := 0 }, { lfam := "LogicData", patch := (.lit 1), logical := (.lit 0), lkind := .z, boundDepth := 0 }] (some { mty := "merged2", mname := "LogicDataMerged0", manc := { lo := (.lit 0), hi := (.lit 1) }, mcheckAnc := { lo := (.lit 1), hi := (.lit 7) }, mout := { lo := (.lit 0), hi := (.lit 6) }, mcommuting := true }))) (.stmt (.extract (.lit 3) (some { eblk := { fam := "LogicDataMerged0", blk := (.lit 0), log := (.lit 0) }, edst := { lo := (.lit 0), hi := (.lit 48) }, eblocks := 2, eanc := (some { lo := (.lit 7), hi := (.lit 55) }), eparents := (some [{ lfam := "LogicData", patch := (.lit 0), logical := (.lit 0), lkind := .z, boundDepth := 0 }, { lfam := "LogicData", patch := (.lit 1), logical := (.lit 0), lkind := .z, boundDepth := 0 }]) })))) (.stmt (.decode (.lit 3) (some (.cSyn, { lo := (.lit 0), hi := (.lit 48) }))))) (.stmt (.decode (.lit 3) (some (.cRec, { lo := (.lit 0), hi := (.lit 6) }))))) (.stmt (.split (some { sblk := "LogicDataMerged0", yields := [{ lfam := "LogicData", patch := (.lit 0), logical := (.lit 0), lkind := .z, boundDepth := 0 }, { lfam := "LogicData", patch := (.lit 1), logical := (.lit 0), lkind := .z, boundDepth := 0 }] }))))) (.stmt (.condFrame [(.bits .cRec { lo := (.lit 4), hi := (.lit 6) } 0)] [{ lfam := "LogicData", patch := (.lit 0), logical := (.lit 0), lkind := .x, boundDepth := 0 }]))), ftotals := { tBits := (.lit 48), tAnc := (.lit 55), tQubits := (.lit 2) } }

def sourceText : Option String :=
  none

def qecText : String :=
  "\ncodes:\n  Surface [[9,1,3]]:\n    stab    X[1]X[2]\n    stab    X[0]X[1]X[3]X[4]\n    stab    X[4]X[5]X[7]X[8]\n    stab    X[6]X[7]\n    stab    Z[0]Z[3]\n    stab    Z[1]Z[2]Z[4]Z[5]\n    stab    Z[3]Z[4]Z[6]Z[7]\n    stab    Z[5]Z[8]\n    logX[0] X[0]X[3]X[6]\n    logZ[0] Z[0]Z[1]Z[2]\n  merged2 = canonical_product base=Surface factors=2 requires=commuting_factors(P) blocks=distinct(family,block) n=sum(n)+1 k=sum(k)-rank(P_mod_base_checks) distance=unclaimed ancillas=1 checks=(base_checks,P*X[a],X[a]) check_signs=decoded_outcomes check_scope=(P*X[a],X[a]) check_prepare=|+> check_read=X split=Z\n\nprogram[LogicData: 3, c: 48, ancilla: 55] (Surface[3] LogicData, Surface[0] LogicalAncilla):\n  alloc ancilla[0,1)\n  prepare |+> -> ancilla[0,1)\n  alloc ancilla[1,7)\n  merged2 LogicDataMerged0 = merge Z[LogicData[0][0]] Z[LogicData[1][0]] with ancilla[0,1) checks ancilla[1,7) -> c[0,6) commuting=proved\n  extract LogicDataMerged0[0][0] rounds=3 using ancilla[7,55) -> syndrome[0,48)\n  decode rounds=3 syndrome[0,48)\n  decode rounds=3 c[0,6)\n  Z[LogicData[0][0]] Z[LogicData[1][0]] = split LogicDataMerged0\n  frame on c[4,6) X[LogicData[0][0]]\n\nresource { merges: 1, extracts: 1, decodes: 2, allocs: 2, magic: 0, frames: 1, ppmrots: 0, log_meas: 0, calls: 0, loops: 0, guards: 0, preps: 0 }\n"

end FormalRV.CompilerExportTests.JointZZ

namespace FormalRV.CompilerExportTests.JointZZ

open FormalRV.QParamQEC.Syntax
open FormalRV.QParamPPM
open FormalRV.Compile.TranslationValidation

private def firstMeasurement : QParamPPMAST → List PFactorS
  | .meas q _ => [⟨q, .z, .q⟩]
  | .measP fs _ => fs
  | .app a b => match firstMeasurement a with
      | [] => firstMeasurement b
      | fs => fs
  | _ => []

private def checkLocal (src : QParamPPMAST) (prog : Prog) (e : Environment) : Bool :=
  match target.codes with
  | [] => false
  | code :: _ => checkMeasurement code target.mergedDecls e (firstMeasurement src)
      (prog.spine.take 8 |>.foldr Prog.seq .skip)

private def checkBodyLocal (offset : Nat := 0) (e : Environment := {}) : Bool :=
  match source.progBody with
  | none => false
  | some src => checkLocal src (target.body.spine.drop offset |>.foldr Prog.seq .skip) e

private def checkOutcomeSelector : Bool :=
  match readPrefix target.body.spine with
  | some (p, [.stmt (.condFrame [s] _)]) => p.checkSelector {} s
  | _ => false

private def checkSecondWithHistory : Bool :=
  match target.codes, readPrefix target.body.spine with
  | code :: _, some (first, rest) =>
    match readPrefix rest with
    | some (second, _) =>
      let e : Environment := {
        usedAncilla := [first.allocatedData.at {}, first.allocatedChecks.at {}] ++
          first.extraction.eanc.toList.map (fun b ↦ b.at {})
        usedRecord := [first.merged.mout.at {}]
        usedSyndrome := [first.extraction.edst.at {}] }
      second.check code target.mergedDecls e
    | _ => false
  | _, _ => false

theorem local_check : checkBodyLocal = true := by decide
#verify_clean local_check
theorem selector_check : checkOutcomeSelector = true := by decide
#verify_clean selector_check

theorem complete_traversal_check :
  FormalRV.Compile.ValidationTraversal.checkFile source target {} = true := by decide
#verify_clean complete_traversal_check


private def adaptiveCode : CodeBlock := target.codes.get ⟨0, by decide⟩
private def adaptiveSource : QParamPPMAST := source.progBody.getD .nop
open FormalRV.Compile.ValidatedAdaptive
theorem adaptive_check :
  checkAdaptive adaptiveCode target.mergedDecls {} adaptiveSource target.body = true := by decide
#verify_clean adaptive_check

theorem adaptive_quantum_correct {d : Type*} [Fintype d] [DecidableEq d]
    (model : OperatorModel d)
    (s : FormalRV.QParamPPM.Instrument.State (Matrix d d ℂ)) (b : Bool)
    (hvalid : ∀ tgt, readTarget target.body = some tgt →
      (tgt.protocol.plan model adaptiveCode {}).ValidFor s.quantum) :
    denoteTarget model adaptiveCode {} adaptiveSource target.body s b =
      denoteSource model adaptiveCode {} adaptiveSource s b := by
  exact checked_adaptive_correct model adaptiveCode target.mergedDecls {} adaptiveSource
    target.body s b adaptive_check hvalid

theorem adaptive_record_preserved {d : Type*} [Fintype d] [DecidableEq d]
    (model : OperatorModel d)
    (s out : FormalRV.QParamPPM.Instrument.State (Matrix d d ℂ)) (b : Bool)
    (src : SourceUnit) (hs : readSource adaptiveSource = some src)
    (hout : denoteTarget model adaptiveCode {} adaptiveSource target.body s b = some out) :
    out.records src.destination.reg (recordIndex {} src.destination) = b := by
  exact checked_adaptive_record model adaptiveCode target.mergedDecls {} adaptiveSource
    target.body s out b src hs adaptive_check hout

#verify_clean adaptive_quantum_correct
#verify_clean adaptive_record_preserved


end FormalRV.CompilerExportTests.JointZZ


/-!
# Compiler artifact `FormalRV.CompilerExportTests.OrdinaryMeas`

Generated from the actual OCaml source and target ASTs.
No compilation rule is replayed here, and loops and calls are not expanded.
The exporter, the source parser and the association of raw text with tree are trusted
boundaries.
-/

namespace FormalRV.CompilerExportTests.OrdinaryMeas

def source : FormalRV.QParamQEC.Syntax.SourceFile :=
  { params := [], gadgets := [], progQubits := (some (.lit 3)), progBits := (some (.lit 8)), progBody := (some (.app (.meas (.lit 1) (.lit 7)) (.cond { idx := (.lit 7), reg := .c } (.frameP [{ qubit := (.lit 1), kind := .x, reg := .q }])))), codeDecl := (some ("surface", 3)), witnessDecl := none, codes := [] }

def target : FormalRV.QParamQEC.Syntax.File :=
  { params := [], witness := [], codes := [{ name := "Surface", n := 9, k := 1, d := 3, stabs := [(.uniform .x [1, 2]), (.uniform .x [0, 1, 3, 4]), (.uniform .x [4, 5, 7, 8]), (.uniform .x [6, 7]), (.uniform .z [0, 3]), (.uniform .z [1, 2, 4, 5]), (.uniform .z [3, 4, 6, 7]), (.uniform .z [5, 8])], logX := [(.uniform .x [0, 3, 6])], logZ := [(.uniform .z [0, 1, 2])] }], mergedDecls := [("merged1", "Surface", 1)], gadgets := [], progFormals := [(.fam "Surface" (.lit 3) "LogicData"), (.fam "Surface" (.lit 0) "LogicalAncilla")], progQ := (some (.lit 3)), progC := (some (.lit 24)), progAnc := (some (.lit 31)), body := (.seq (.seq (.seq (.seq (.stmt (.alloc .phys { lo := (.lit 0), hi := (.lit 1) })) (.stmt (.prepPlus { lo := (.lit 0), hi := (.lit 1) }))) (.stmt (.alloc .phys { lo := (.lit 1), hi := (.lit 7) }))) (.seq (.seq (.seq (.seq (.stmt (.mergeOp [{ lfam := "LogicData", patch := (.lit 1), logical := (.lit 0), lkind := .z, boundDepth := 0 }] (some { mty := "merged1", mname := "LogicDataMerged0", manc := { lo := (.lit 0), hi := (.lit 1) }, mcheckAnc := { lo := (.lit 1), hi := (.lit 7) }, mout := { lo := (.lit 0), hi := (.lit 6) }, mcommuting := true }))) (.stmt (.extract (.lit 3) (some { eblk := { fam := "LogicDataMerged0", blk := (.lit 0), log := (.lit 0) }, edst := { lo := (.lit 0), hi := (.lit 24) }, eblocks := 1, eanc := (some { lo := (.lit 7), hi := (.lit 31) }), eparents := (some [{ lfam := "LogicData", patch := (.lit 1), logical := (.lit 0), lkind := .z, boundDepth := 0 }]) })))) (.stmt (.decode (.lit 3) (some (.cSyn, { lo := (.lit 0), hi := (.lit 24) }))))) (.stmt (.decode (.lit 3) (some (.cRec, { lo := (.lit 0), hi := (.lit 6) }))))) (.stmt (.split (some { sblk := "LogicDataMerged0", yields := [{ lfam := "LogicData", patch := (.lit 1), logical := (.lit 0), lkind := .z, boundDepth := 0 }] }))))) (.stmt (.condFrame [(.bits .cRec { lo := (.lit 4), hi := (.lit 6) } 0)] [{ lfam := "LogicData", patch := (.lit 1), logical := (.lit 0), lkind := .x, boundDepth := 0 }]))), ftotals := { tBits := (.lit 24), tAnc := (.lit 31), tQubits := (.lit 1) } }

def sourceText : Option String :=
  none

def qecText : String :=
  "\ncodes:\n  Surface [[9,1,3]]:\n    stab    X[1]X[2]\n    stab    X[0]X[1]X[3]X[4]\n    stab    X[4]X[5]X[7]X[8]\n    stab    X[6]X[7]\n    stab    Z[0]Z[3]\n    stab    Z[1]Z[2]Z[4]Z[5]\n    stab    Z[3]Z[4]Z[6]Z[7]\n    stab    Z[5]Z[8]\n    logX[0] X[0]X[3]X[6]\n    logZ[0] Z[0]Z[1]Z[2]\n  merged1 = canonical_product base=Surface factors=1 requires=commuting_factors(P) blocks=distinct(family,block) n=sum(n)+1 k=sum(k)-rank(P_mod_base_checks) distance=unclaimed ancillas=1 checks=(base_checks,P*X[a],X[a]) check_signs=decoded_outcomes check_scope=(P*X[a],X[a]) check_prepare=|+> check_read=X split=Z\n\nprogram[LogicData: 3, c: 24, ancilla: 31] (Surface[3] LogicData, Surface[0] LogicalAncilla):\n  alloc ancilla[0,1)\n  prepare |+> -> ancilla[0,1)\n  alloc ancilla[1,7)\n  merged1 LogicDataMerged0 = merge Z[LogicData[1][0]] with ancilla[0,1) checks ancilla[1,7) -> c[0,6) commuting=proved\n  extract LogicDataMerged0[0][0] rounds=3 using ancilla[7,31) -> syndrome[0,24)\n  decode rounds=3 syndrome[0,24)\n  decode rounds=3 c[0,6)\n  Z[LogicData[1][0]] = split LogicDataMerged0\n  frame on c[4,6) X[LogicData[1][0]]\n\nresource { merges: 1, extracts: 1, decodes: 2, allocs: 2, magic: 0, frames: 1, ppmrots: 0, log_meas: 0, calls: 0, loops: 0, guards: 0, preps: 0 }\n"

end FormalRV.CompilerExportTests.OrdinaryMeas

namespace FormalRV.CompilerExportTests.OrdinaryMeas

open FormalRV.QParamQEC.Syntax
open FormalRV.QParamPPM
open FormalRV.Compile.TranslationValidation

private def firstMeasurement : QParamPPMAST → List PFactorS
  | .meas q _ => [⟨q, .z, .q⟩]
  | .measP fs _ => fs
  | .app a b => match firstMeasurement a with
      | [] => firstMeasurement b
      | fs => fs
  | _ => []

private def checkLocal (src : QParamPPMAST) (prog : Prog) (e : Environment) : Bool :=
  match target.codes with
  | [] => false
  | code :: _ => checkMeasurement code target.mergedDecls e (firstMeasurement src)
      (prog.spine.take 8 |>.foldr Prog.seq .skip)

private def checkBodyLocal (offset : Nat := 0) (e : Environment := {}) : Bool :=
  match source.progBody with
  | none => false
  | some src => checkLocal src (target.body.spine.drop offset |>.foldr Prog.seq .skip) e

private def checkOutcomeSelector : Bool :=
  match readPrefix target.body.spine with
  | some (p, [.stmt (.condFrame [s] _)]) => p.checkSelector {} s
  | _ => false

private def checkSecondWithHistory : Bool :=
  match target.codes, readPrefix target.body.spine with
  | code :: _, some (first, rest) =>
    match readPrefix rest with
    | some (second, _) =>
      let e : Environment := {
        usedAncilla := [first.allocatedData.at {}, first.allocatedChecks.at {}] ++
          first.extraction.eanc.toList.map (fun b ↦ b.at {})
        usedRecord := [first.merged.mout.at {}]
        usedSyndrome := [first.extraction.edst.at {}] }
      second.check code target.mergedDecls e
    | _ => false
  | _, _ => false

theorem local_check : checkBodyLocal = true := by decide
#verify_clean local_check

theorem complete_traversal_check :
  FormalRV.Compile.ValidationTraversal.checkFile source target {} = true := by decide
#verify_clean complete_traversal_check


private def adaptiveCode : CodeBlock := target.codes.get ⟨0, by decide⟩
private def adaptiveSource : QParamPPMAST := source.progBody.getD .nop
open FormalRV.Compile.ValidatedAdaptive
theorem adaptive_check :
  checkAdaptive adaptiveCode target.mergedDecls {} adaptiveSource target.body = true := by decide
#verify_clean adaptive_check

theorem adaptive_quantum_correct {d : Type*} [Fintype d] [DecidableEq d]
    (model : OperatorModel d)
    (s : FormalRV.QParamPPM.Instrument.State (Matrix d d ℂ)) (b : Bool)
    (hvalid : ∀ tgt, readTarget target.body = some tgt →
      (tgt.protocol.plan model adaptiveCode {}).ValidFor s.quantum) :
    denoteTarget model adaptiveCode {} adaptiveSource target.body s b =
      denoteSource model adaptiveCode {} adaptiveSource s b := by
  exact checked_adaptive_correct model adaptiveCode target.mergedDecls {} adaptiveSource
    target.body s b adaptive_check hvalid

theorem adaptive_record_preserved {d : Type*} [Fintype d] [DecidableEq d]
    (model : OperatorModel d)
    (s out : FormalRV.QParamPPM.Instrument.State (Matrix d d ℂ)) (b : Bool)
    (src : SourceUnit) (hs : readSource adaptiveSource = some src)
    (hout : denoteTarget model adaptiveCode {} adaptiveSource target.body s b = some out) :
    out.records src.destination.reg (recordIndex {} src.destination) = b := by
  exact checked_adaptive_record model adaptiveCode target.mergedDecls {} adaptiveSource
    target.body s out b src hs adaptive_check hout

#verify_clean adaptive_quantum_correct
#verify_clean adaptive_record_preserved


end FormalRV.CompilerExportTests.OrdinaryMeas


/-!
# Compiler artifact `FormalRV.CompilerExportTests.MixedXYZ`

Generated from the actual OCaml source and target ASTs.
No compilation rule is replayed here, and loops and calls are not expanded.
The exporter, the source parser and the association of raw text with tree are trusted
boundaries.
-/

namespace FormalRV.CompilerExportTests.MixedXYZ

def source : FormalRV.QParamQEC.Syntax.SourceFile :=
  { params := [], gadgets := [], progQubits := (some (.lit 3)), progBits := (some (.lit 8)), progBody := (some (.measP [{ qubit := (.lit 0), kind := .x, reg := .q }, { qubit := (.lit 1), kind := .y, reg := .q }, { qubit := (.lit 2), kind := .z, reg := .q }] { idx := (.lit 0), reg := .m })), codeDecl := (some ("surface", 3)), witnessDecl := none, codes := [] }

def target : FormalRV.QParamQEC.Syntax.File :=
  { params := [], witness := [], codes := [{ name := "Surface", n := 9, k := 1, d := 3, stabs := [(.uniform .x [1, 2]), (.uniform .x [0, 1, 3, 4]), (.uniform .x [4, 5, 7, 8]), (.uniform .x [6, 7]), (.uniform .z [0, 3]), (.uniform .z [1, 2, 4, 5]), (.uniform .z [3, 4, 6, 7]), (.uniform .z [5, 8])], logX := [(.uniform .x [0, 3, 6])], logZ := [(.uniform .z [0, 1, 2])] }], mergedDecls := [("merged3", "Surface", 3)], gadgets := [], progFormals := [(.fam "Surface" (.lit 3) "LogicData"), (.fam "Surface" (.lit 0) "LogicalAncilla")], progQ := (some (.lit 3)), progC := (some (.lit 72)), progAnc := (some (.lit 79)), body := (.seq (.seq (.seq (.stmt (.alloc .phys { lo := (.lit 0), hi := (.lit 1) })) (.stmt (.prepPlus { lo := (.lit 0), hi := (.lit 1) }))) (.stmt (.alloc .phys { lo := (.lit 1), hi := (.lit 7) }))) (.seq (.seq (.seq (.seq (.stmt (.mergeOp [{ lfam := "LogicData", patch := (.lit 0), logical := (.lit 0), lkind := .x, boundDepth := 0 }, { lfam := "LogicData", patch := (.lit 1), logical := (.lit 0), lkind := .y, boundDepth := 0 }, { lfam := "LogicData", patch := (.lit 2), logical := (.lit 0), lkind := .z, boundDepth := 0 }] (some { mty := "merged3", mname := "LogicDataMerged0", manc := { lo := (.lit 0), hi := (.lit 1) }, mcheckAnc := { lo := (.lit 1), hi := (.lit 7) }, mout := { lo := (.lit 0), hi := (.lit 6) }, mcommuting := true }))) (.stmt (.extract (.lit 3) (some { eblk := { fam := "LogicDataMerged0", blk := (.lit 0), log := (.lit 0) }, edst := { lo := (.lit 0), hi := (.lit 72) }, eblocks := 3, eanc := (some { lo := (.lit 7), hi := (.lit 79) }), eparents := (some [{ lfam := "LogicData", patch := (.lit 0), logical := (.lit 0), lkind := .x, boundDepth := 0 }, { lfam := "LogicData", patch := (.lit 1), logical := (.lit 0), lkind := .y, boundDepth := 0 }, { lfam := "LogicData", patch := (.lit 2), logical := (.lit 0), lkind := .z, boundDepth := 0 }]) })))) (.stmt (.decode (.lit 3) (some (.cSyn, { lo := (.lit 0), hi := (.lit 72) }))))) (.stmt (.decode (.lit 3) (some (.cRec, { lo := (.lit 0), hi := (.lit 6) }))))) (.stmt (.split (some { sblk := "LogicDataMerged0", yields := [{ lfam := "LogicData", patch := (.lit 0), logical := (.lit 0), lkind := .x, boundDepth := 0 }, { lfam := "LogicData", patch := (.lit 1), logical := (.lit 0), lkind := .y, boundDepth := 0 }, { lfam := "LogicData", patch := (.lit 2), logical := (.lit 0), lkind := .z, boundDepth := 0 }] }))))), ftotals := { tBits := (.lit 72), tAnc := (.lit 79), tQubits := (.lit 3) } }

def sourceText : Option String :=
  none

def qecText : String :=
  "\ncodes:\n  Surface [[9,1,3]]:\n    stab    X[1]X[2]\n    stab    X[0]X[1]X[3]X[4]\n    stab    X[4]X[5]X[7]X[8]\n    stab    X[6]X[7]\n    stab    Z[0]Z[3]\n    stab    Z[1]Z[2]Z[4]Z[5]\n    stab    Z[3]Z[4]Z[6]Z[7]\n    stab    Z[5]Z[8]\n    logX[0] X[0]X[3]X[6]\n    logZ[0] Z[0]Z[1]Z[2]\n  merged3 = canonical_product base=Surface factors=3 requires=commuting_factors(P) blocks=distinct(family,block) n=sum(n)+1 k=sum(k)-rank(P_mod_base_checks) distance=unclaimed ancillas=1 checks=(base_checks,P*X[a],X[a]) check_signs=decoded_outcomes check_scope=(P*X[a],X[a]) check_prepare=|+> check_read=X split=Z\n\nprogram[LogicData: 3, c: 72, ancilla: 79] (Surface[3] LogicData, Surface[0] LogicalAncilla):\n  alloc ancilla[0,1)\n  prepare |+> -> ancilla[0,1)\n  alloc ancilla[1,7)\n  merged3 LogicDataMerged0 = merge X[LogicData[0][0]] Y[LogicData[1][0]] Z[LogicData[2][0]] with ancilla[0,1) checks ancilla[1,7) -> c[0,6) commuting=proved\n  extract LogicDataMerged0[0][0] rounds=3 using ancilla[7,79) -> syndrome[0,72)\n  decode rounds=3 syndrome[0,72)\n  decode rounds=3 c[0,6)\n  X[LogicData[0][0]] Y[LogicData[1][0]] Z[LogicData[2][0]] = split LogicDataMerged0\n\nresource { merges: 1, extracts: 1, decodes: 2, allocs: 2, magic: 0, frames: 0, ppmrots: 0, log_meas: 0, calls: 0, loops: 0, guards: 0, preps: 0 }\n"

end FormalRV.CompilerExportTests.MixedXYZ

namespace FormalRV.CompilerExportTests.MixedXYZ

open FormalRV.QParamQEC.Syntax
open FormalRV.QParamPPM
open FormalRV.Compile.TranslationValidation

private def firstMeasurement : QParamPPMAST → List PFactorS
  | .meas q _ => [⟨q, .z, .q⟩]
  | .measP fs _ => fs
  | .app a b => match firstMeasurement a with
      | [] => firstMeasurement b
      | fs => fs
  | _ => []

private def checkLocal (src : QParamPPMAST) (prog : Prog) (e : Environment) : Bool :=
  match target.codes with
  | [] => false
  | code :: _ => checkMeasurement code target.mergedDecls e (firstMeasurement src)
      (prog.spine.take 8 |>.foldr Prog.seq .skip)

private def checkBodyLocal (offset : Nat := 0) (e : Environment := {}) : Bool :=
  match source.progBody with
  | none => false
  | some src => checkLocal src (target.body.spine.drop offset |>.foldr Prog.seq .skip) e

private def checkOutcomeSelector : Bool :=
  match readPrefix target.body.spine with
  | some (p, [.stmt (.condFrame [s] _)]) => p.checkSelector {} s
  | _ => false

private def checkSecondWithHistory : Bool :=
  match target.codes, readPrefix target.body.spine with
  | code :: _, some (first, rest) =>
    match readPrefix rest with
    | some (second, _) =>
      let e : Environment := {
        usedAncilla := [first.allocatedData.at {}, first.allocatedChecks.at {}] ++
          first.extraction.eanc.toList.map (fun b ↦ b.at {})
        usedRecord := [first.merged.mout.at {}]
        usedSyndrome := [first.extraction.edst.at {}] }
      second.check code target.mergedDecls e
    | _ => false
  | _, _ => false

theorem local_check : checkBodyLocal = true := by decide
#verify_clean local_check

theorem complete_traversal_check :
  FormalRV.Compile.ValidationTraversal.checkFile source target {} = true := by decide
#verify_clean complete_traversal_check



end FormalRV.CompilerExportTests.MixedXYZ


/-!
# Compiler artifact `FormalRV.CompilerExportTests.DuplicateIdentity`

Generated from the actual OCaml source and target ASTs.
No compilation rule is replayed here, and loops and calls are not expanded.
The exporter, the source parser and the association of raw text with tree are trusted
boundaries.
-/

namespace FormalRV.CompilerExportTests.DuplicateIdentity

def source : FormalRV.QParamQEC.Syntax.SourceFile :=
  { params := [], gadgets := [], progQubits := (some (.lit 3)), progBits := (some (.lit 8)), progBody := (some (.measP [{ qubit := (.lit 0), kind := .z, reg := .q }, { qubit := (.lit 0), kind := .z, reg := .q }] { idx := (.lit 0), reg := .c })), codeDecl := (some ("surface", 3)), witnessDecl := none, codes := [] }

def target : FormalRV.QParamQEC.Syntax.File :=
  { params := [], witness := [], codes := [{ name := "Surface", n := 9, k := 1, d := 3, stabs := [(.uniform .x [1, 2]), (.uniform .x [0, 1, 3, 4]), (.uniform .x [4, 5, 7, 8]), (.uniform .x [6, 7]), (.uniform .z [0, 3]), (.uniform .z [1, 2, 4, 5]), (.uniform .z [3, 4, 6, 7]), (.uniform .z [5, 8])], logX := [(.uniform .x [0, 3, 6])], logZ := [(.uniform .z [0, 1, 2])] }], mergedDecls := [("merged2", "Surface", 2)], gadgets := [], progFormals := [(.fam "Surface" (.lit 3) "LogicData"), (.fam "Surface" (.lit 0) "LogicalAncilla")], progQ := (some (.lit 3)), progC := (some (.lit 24)), progAnc := (some (.lit 31)), body := (.seq (.seq (.seq (.stmt (.alloc .phys { lo := (.lit 0), hi := (.lit 1) })) (.stmt (.prepPlus { lo := (.lit 0), hi := (.lit 1) }))) (.stmt (.alloc .phys { lo := (.lit 1), hi := (.lit 7) }))) (.seq (.seq (.seq (.seq (.stmt (.mergeOp [{ lfam := "LogicData", patch := (.lit 0), logical := (.lit 0), lkind := .z, boundDepth := 0 }, { lfam := "LogicData", patch := (.lit 0), logical := (.lit 0), lkind := .z, boundDepth := 0 }] (some { mty := "merged2", mname := "LogicDataMerged0", manc := { lo := (.lit 0), hi := (.lit 1) }, mcheckAnc := { lo := (.lit 1), hi := (.lit 7) }, mout := { lo := (.lit 0), hi := (.lit 6) }, mcommuting := true }))) (.stmt (.extract (.lit 3) (some { eblk := { fam := "LogicDataMerged0", blk := (.lit 0), log := (.lit 0) }, edst := { lo := (.lit 0), hi := (.lit 24) }, eblocks := 2, eanc := (some { lo := (.lit 7), hi := (.lit 31) }), eparents := (some [{ lfam := "LogicData", patch := (.lit 0), logical := (.lit 0), lkind := .z, boundDepth := 0 }, { lfam := "LogicData", patch := (.lit 0), logical := (.lit 0), lkind := .z, boundDepth := 0 }]) })))) (.stmt (.decode (.lit 3) (some (.cSyn, { lo := (.lit 0), hi := (.lit 24) }))))) (.stmt (.decode (.lit 3) (some (.cRec, { lo := (.lit 0), hi := (.lit 6) }))))) (.stmt (.split (some { sblk := "LogicDataMerged0", yields := [{ lfam := "LogicData", patch := (.lit 0), logical := (.lit 0), lkind := .z, boundDepth := 0 }, { lfam := "LogicData", patch := (.lit 0), logical := (.lit 0), lkind := .z, boundDepth := 0 }] }))))), ftotals := { tBits := (.lit 24), tAnc := (.lit 31), tQubits := (.lit 1) } }

def sourceText : Option String :=
  none

def qecText : String :=
  "\ncodes:\n  Surface [[9,1,3]]:\n    stab    X[1]X[2]\n    stab    X[0]X[1]X[3]X[4]\n    stab    X[4]X[5]X[7]X[8]\n    stab    X[6]X[7]\n    stab    Z[0]Z[3]\n    stab    Z[1]Z[2]Z[4]Z[5]\n    stab    Z[3]Z[4]Z[6]Z[7]\n    stab    Z[5]Z[8]\n    logX[0] X[0]X[3]X[6]\n    logZ[0] Z[0]Z[1]Z[2]\n  merged2 = canonical_product base=Surface factors=2 requires=commuting_factors(P) blocks=distinct(family,block) n=sum(n)+1 k=sum(k)-rank(P_mod_base_checks) distance=unclaimed ancillas=1 checks=(base_checks,P*X[a],X[a]) check_signs=decoded_outcomes check_scope=(P*X[a],X[a]) check_prepare=|+> check_read=X split=Z\n\nprogram[LogicData: 3, c: 24, ancilla: 31] (Surface[3] LogicData, Surface[0] LogicalAncilla):\n  alloc ancilla[0,1)\n  prepare |+> -> ancilla[0,1)\n  alloc ancilla[1,7)\n  merged2 LogicDataMerged0 = merge Z[LogicData[0][0]] Z[LogicData[0][0]] with ancilla[0,1) checks ancilla[1,7) -> c[0,6) commuting=proved\n  extract LogicDataMerged0[0][0] rounds=3 using ancilla[7,31) -> syndrome[0,24)\n  decode rounds=3 syndrome[0,24)\n  decode rounds=3 c[0,6)\n  Z[LogicData[0][0]] Z[LogicData[0][0]] = split LogicDataMerged0\n\nresource { merges: 1, extracts: 1, decodes: 2, allocs: 2, magic: 0, frames: 0, ppmrots: 0, log_meas: 0, calls: 0, loops: 0, guards: 0, preps: 0 }\n"

end FormalRV.CompilerExportTests.DuplicateIdentity

namespace FormalRV.CompilerExportTests.DuplicateIdentity

open FormalRV.QParamQEC.Syntax
open FormalRV.QParamPPM
open FormalRV.Compile.TranslationValidation

private def firstMeasurement : QParamPPMAST → List PFactorS
  | .meas q _ => [⟨q, .z, .q⟩]
  | .measP fs _ => fs
  | .app a b => match firstMeasurement a with
      | [] => firstMeasurement b
      | fs => fs
  | _ => []

private def checkLocal (src : QParamPPMAST) (prog : Prog) (e : Environment) : Bool :=
  match target.codes with
  | [] => false
  | code :: _ => checkMeasurement code target.mergedDecls e (firstMeasurement src)
      (prog.spine.take 8 |>.foldr Prog.seq .skip)

private def checkBodyLocal (offset : Nat := 0) (e : Environment := {}) : Bool :=
  match source.progBody with
  | none => false
  | some src => checkLocal src (target.body.spine.drop offset |>.foldr Prog.seq .skip) e

private def checkOutcomeSelector : Bool :=
  match readPrefix target.body.spine with
  | some (p, [.stmt (.condFrame [s] _)]) => p.checkSelector {} s
  | _ => false

private def checkSecondWithHistory : Bool :=
  match target.codes, readPrefix target.body.spine with
  | code :: _, some (first, rest) =>
    match readPrefix rest with
    | some (second, _) =>
      let e : Environment := {
        usedAncilla := [first.allocatedData.at {}, first.allocatedChecks.at {}] ++
          first.extraction.eanc.toList.map (fun b ↦ b.at {})
        usedRecord := [first.merged.mout.at {}]
        usedSyndrome := [first.extraction.edst.at {}] }
      second.check code target.mergedDecls e
    | _ => false
  | _, _ => false

theorem local_check : checkBodyLocal = true := by decide
#verify_clean local_check

theorem complete_traversal_check :
  FormalRV.Compile.ValidationTraversal.checkFile source target {} = true := by decide
#verify_clean complete_traversal_check



end FormalRV.CompilerExportTests.DuplicateIdentity


/-!
# Compiler artifact `FormalRV.CompilerExportTests.TwoSurgeries`

Generated from the actual OCaml source and target ASTs.
No compilation rule is replayed here, and loops and calls are not expanded.
The exporter, the source parser and the association of raw text with tree are trusted
boundaries.
-/

namespace FormalRV.CompilerExportTests.TwoSurgeries

def source : FormalRV.QParamQEC.Syntax.SourceFile :=
  { params := [], gadgets := [], progQubits := (some (.lit 3)), progBits := (some (.lit 8)), progBody := (some (.app (.measP [{ qubit := (.lit 0), kind := .z, reg := .q }, { qubit := (.lit 1), kind := .z, reg := .q }] { idx := (.lit 0), reg := .c }) (.app (.measP [{ qubit := (.lit 1), kind := .z, reg := .q }, { qubit := (.lit 2), kind := .z, reg := .q }] { idx := (.lit 1), reg := .c }) (.cond { idx := (.lit 1), reg := .c } (.frameP [{ qubit := (.lit 2), kind := .x, reg := .q }]))))), codeDecl := (some ("surface", 3)), witnessDecl := none, codes := [] }

def target : FormalRV.QParamQEC.Syntax.File :=
  { params := [], witness := [], codes := [{ name := "Surface", n := 9, k := 1, d := 3, stabs := [(.uniform .x [1, 2]), (.uniform .x [0, 1, 3, 4]), (.uniform .x [4, 5, 7, 8]), (.uniform .x [6, 7]), (.uniform .z [0, 3]), (.uniform .z [1, 2, 4, 5]), (.uniform .z [3, 4, 6, 7]), (.uniform .z [5, 8])], logX := [(.uniform .x [0, 3, 6])], logZ := [(.uniform .z [0, 1, 2])] }], mergedDecls := [("merged2", "Surface", 2)], gadgets := [], progFormals := [(.fam "Surface" (.lit 3) "LogicData"), (.fam "Surface" (.lit 0) "LogicalAncilla")], progQ := (some (.lit 3)), progC := (some (.lit 96)), progAnc := (some (.lit 110)), body := (.seq (.seq (.seq (.seq (.stmt (.alloc .phys { lo := (.lit 0), hi := (.lit 1) })) (.stmt (.prepPlus { lo := (.lit 0), hi := (.lit 1) }))) (.stmt (.alloc .phys { lo := (.lit 1), hi := (.lit 7) }))) (.seq (.seq (.seq (.seq (.stmt (.mergeOp [{ lfam := "LogicData", patch := (.lit 0), logical := (.lit 0), lkind := .z, boundDepth := 0 }, { lfam := "LogicData", patch := (.lit 1), logical := (.lit 0), lkind := .z, boundDepth := 0 }] (some { mty := "merged2", mname := "LogicDataMerged0", manc := { lo := (.lit 0), hi := (.lit 1) }, mcheckAnc := { lo := (.lit 1), hi := (.lit 7) }, mout := { lo := (.lit 0), hi := (.lit 6) }, mcommuting := true }))) (.stmt (.extract (.lit 3) (some { eblk := { fam := "LogicDataMerged0", blk := (.lit 0), log := (.lit 0) }, edst := { lo := (.lit 0), hi := (.lit 48) }, eblocks := 2, eanc := (some { lo := (.lit 7), hi := (.lit 55) }), eparents := (some [{ lfam := "LogicData", patch := (.lit 0), logical := (.lit 0), lkind := .z, boundDepth := 0 }, { lfam := "LogicData", patch := (.lit 1), logical := (.lit 0), lkind := .z, boundDepth := 0 }]) })))) (.stmt (.decode (.lit 3) (some (.cSyn, { lo := (.lit 0), hi := (.lit 48) }))))) (.stmt (.decode (.lit 3) (some (.cRec, { lo := (.lit 0), hi := (.lit 6) }))))) (.stmt (.split (some { sblk := "LogicDataMerged0", yields := [{ lfam := "LogicData", patch := (.lit 0), logical := (.lit 0), lkind := .z, boundDepth := 0 }, { lfam := "LogicData", patch := (.lit 1), logical := (.lit 0), lkind := .z, boundDepth := 0 }] }))))) (.seq (.seq (.seq (.seq (.stmt (.alloc .phys { lo := (.lit 55), hi := (.lit 56) })) (.stmt (.prepPlus { lo := (.lit 55), hi := (.lit 56) }))) (.stmt (.alloc .phys { lo := (.lit 56), hi := (.lit 62) }))) (.seq (.seq (.seq (.seq (.stmt (.mergeOp [{ lfam := "LogicData", patch := (.lit 1), logical := (.lit 0), lkind := .z, boundDepth := 0 }, { lfam := "LogicData", patch := (.lit 2), logical := (.lit 0), lkind := .z, boundDepth := 0 }] (some { mty := "merged2", mname := "LogicDataMerged1", manc := { lo := (.lit 55), hi := (.lit 56) }, mcheckAnc := { lo := (.lit 56), hi := (.lit 62) }, mout := { lo := (.lit 6), hi := (.lit 12) }, mcommuting := true }))) (.stmt (.extract (.lit 3) (some { eblk := { fam := "LogicDataMerged1", blk := (.lit 0), log := (.lit 0) }, edst := { lo := (.lit 48), hi := (.lit 96) }, eblocks := 2, eanc := (some { lo := (.lit 62), hi := (.lit 110) }), eparents := (some [{ lfam := "LogicData", patch := (.lit 1), logical := (.lit 0), lkind := .z, boundDepth := 0 }, { lfam := "LogicData", patch := (.lit 2), logical := (.lit 0), lkind := .z, boundDepth := 0 }]) })))) (.stmt (.decode (.lit 3) (some (.cSyn, { lo := (.lit 48), hi := (.lit 96) }))))) (.stmt (.decode (.lit 3) (some (.cRec, { lo := (.lit 6), hi := (.lit 12) }))))) (.stmt (.split (some { sblk := "LogicDataMerged1", yields := [{ lfam := "LogicData", patch := (.lit 1), logical := (.lit 0), lkind := .z, boundDepth := 0 }, { lfam := "LogicData", patch := (.lit 2), logical := (.lit 0), lkind := .z, boundDepth := 0 }] }))))) (.stmt (.condFrame [(.bits .cRec { lo := (.lit 10), hi := (.lit 12) } 0)] [{ lfam := "LogicData", patch := (.lit 2), logical := (.lit 0), lkind := .x, boundDepth := 0 }])))), ftotals := { tBits := (.lit 96), tAnc := (.lit 110), tQubits := (.lit 3) } }

def sourceText : Option String :=
  none

def qecText : String :=
  "\ncodes:\n  Surface [[9,1,3]]:\n    stab    X[1]X[2]\n    stab    X[0]X[1]X[3]X[4]\n    stab    X[4]X[5]X[7]X[8]\n    stab    X[6]X[7]\n    stab    Z[0]Z[3]\n    stab    Z[1]Z[2]Z[4]Z[5]\n    stab    Z[3]Z[4]Z[6]Z[7]\n    stab    Z[5]Z[8]\n    logX[0] X[0]X[3]X[6]\n    logZ[0] Z[0]Z[1]Z[2]\n  merged2 = canonical_product base=Surface factors=2 requires=commuting_factors(P) blocks=distinct(family,block) n=sum(n)+1 k=sum(k)-rank(P_mod_base_checks) distance=unclaimed ancillas=1 checks=(base_checks,P*X[a],X[a]) check_signs=decoded_outcomes check_scope=(P*X[a],X[a]) check_prepare=|+> check_read=X split=Z\n\nprogram[LogicData: 3, c: 96, ancilla: 110] (Surface[3] LogicData, Surface[0] LogicalAncilla):\n  alloc ancilla[0,1)\n  prepare |+> -> ancilla[0,1)\n  alloc ancilla[1,7)\n  merged2 LogicDataMerged0 = merge Z[LogicData[0][0]] Z[LogicData[1][0]] with ancilla[0,1) checks ancilla[1,7) -> c[0,6) commuting=proved\n  extract LogicDataMerged0[0][0] rounds=3 using ancilla[7,55) -> syndrome[0,48)\n  decode rounds=3 syndrome[0,48)\n  decode rounds=3 c[0,6)\n  Z[LogicData[0][0]] Z[LogicData[1][0]] = split LogicDataMerged0\n  alloc ancilla[55,56)\n  prepare |+> -> ancilla[55,56)\n  alloc ancilla[56,62)\n  merged2 LogicDataMerged1 = merge Z[LogicData[1][0]] Z[LogicData[2][0]] with ancilla[55,56) checks ancilla[56,62) -> c[6,12) commuting=proved\n  extract LogicDataMerged1[0][0] rounds=3 using ancilla[62,110) -> syndrome[48,96)\n  decode rounds=3 syndrome[48,96)\n  decode rounds=3 c[6,12)\n  Z[LogicData[1][0]] Z[LogicData[2][0]] = split LogicDataMerged1\n  frame on c[10,12) X[LogicData[2][0]]\n\nresource { merges: 2, extracts: 2, decodes: 4, allocs: 4, magic: 0, frames: 1, ppmrots: 0, log_meas: 0, calls: 0, loops: 0, guards: 0, preps: 0 }\n"

end FormalRV.CompilerExportTests.TwoSurgeries

namespace FormalRV.CompilerExportTests.TwoSurgeries

open FormalRV.QParamQEC.Syntax
open FormalRV.QParamPPM
open FormalRV.Compile.TranslationValidation

private def firstMeasurement : QParamPPMAST → List PFactorS
  | .meas q _ => [⟨q, .z, .q⟩]
  | .measP fs _ => fs
  | .app a b => match firstMeasurement a with
      | [] => firstMeasurement b
      | fs => fs
  | _ => []

private def checkLocal (src : QParamPPMAST) (prog : Prog) (e : Environment) : Bool :=
  match target.codes with
  | [] => false
  | code :: _ => checkMeasurement code target.mergedDecls e (firstMeasurement src)
      (prog.spine.take 8 |>.foldr Prog.seq .skip)

private def checkBodyLocal (offset : Nat := 0) (e : Environment := {}) : Bool :=
  match source.progBody with
  | none => false
  | some src => checkLocal src (target.body.spine.drop offset |>.foldr Prog.seq .skip) e

private def checkOutcomeSelector : Bool :=
  match readPrefix target.body.spine with
  | some (p, [.stmt (.condFrame [s] _)]) => p.checkSelector {} s
  | _ => false

private def checkSecondWithHistory : Bool :=
  match target.codes, readPrefix target.body.spine with
  | code :: _, some (first, rest) =>
    match readPrefix rest with
    | some (second, _) =>
      let e : Environment := {
        usedAncilla := [first.allocatedData.at {}, first.allocatedChecks.at {}] ++
          first.extraction.eanc.toList.map (fun b ↦ b.at {})
        usedRecord := [first.merged.mout.at {}]
        usedSyndrome := [first.extraction.edst.at {}] }
      second.check code target.mergedDecls e
    | _ => false
  | _, _ => false

theorem local_check : checkBodyLocal = true := by decide
#verify_clean local_check
theorem freshness_check : checkSecondWithHistory = true := by decide
#verify_clean freshness_check

theorem complete_traversal_check :
  FormalRV.Compile.ValidationTraversal.checkFile source target {} = true := by decide
#verify_clean complete_traversal_check



end FormalRV.CompilerExportTests.TwoSurgeries


/-!
# Compiler artifact `FormalRV.CompilerExportTests.ParametricLoopCall`

Generated from the actual OCaml source and target ASTs.
No compilation rule is replayed here, and loops and calls are not expanded.
The exporter, the source parser and the association of raw text with tree are trusted
boundaries.
-/

namespace FormalRV.CompilerExportTests.ParametricLoopCall

def source : FormalRV.QParamQEC.Syntax.SourceFile :=
  { params := ["n"], gadgets := [{ name := "resetWire", params := ["wire", "record"], body := (.app (.meas (.var "wire") (.var "record")) (.cond { idx := (.var "record"), reg := .c } (.frameP [{ qubit := (.var "wire"), kind := .x, reg := .q }]))) }], progQubits := (some (.var "n")), progBits := (some (.var "n")), progBody := (some (.forRange "i" (.lit 0) (.var "n") (.call "resetWire" [(.var "i"), (.var "i")] (.gen (.var "#i"))))), codeDecl := (some ("surface", 3)), witnessDecl := none, codes := [] }

def target : FormalRV.QParamQEC.Syntax.File :=
  { params := ["n"], witness := [], codes := [{ name := "Surface", n := 9, k := 1, d := 3, stabs := [(.uniform .x [1, 2]), (.uniform .x [0, 1, 3, 4]), (.uniform .x [4, 5, 7, 8]), (.uniform .x [6, 7]), (.uniform .z [0, 3]), (.uniform .z [1, 2, 4, 5]), (.uniform .z [3, 4, 6, 7]), (.uniform .z [5, 8])], logX := [(.uniform .x [0, 3, 6])], logZ := [(.uniform .z [0, 1, 2])] }], mergedDecls := [("merged1", "Surface", 1)], gadgets := [{ gname := "resetWire", gformals := [(.idx "wire"), (.idx "record"), (.idx "rv_database"), (.idx "rv_ancillabase"), (.idx "rv_logicalancillabase"), (.idx "rv_synbase"), (.idx "rv_recbase"), (.fam "Surface" (.var "n") "LogicData"), (.fam "Surface" (.lit 0) "LogicalAncilla")], gbody := (.seq (.seq (.seq (.seq (.stmt (.alloc .phys { lo := (.lit 0), hi := (.lit 1) })) (.stmt (.prepPlus { lo := (.lit 0), hi := (.lit 1) }))) (.stmt (.alloc .phys { lo := (.lit 1), hi := (.lit 7) }))) (.seq (.seq (.seq (.seq (.stmt (.mergeOp [{ lfam := "LogicData", patch := (.add (.var "rv_database") (.var "wire")), logical := (.lit 0), lkind := .z, boundDepth := 0 }] (some { mty := "merged1", mname := "LogicDataMerged0", manc := { lo := (.lit 0), hi := (.lit 1) }, mcheckAnc := { lo := (.lit 1), hi := (.lit 7) }, mout := { lo := (.lit 0), hi := (.lit 6) }, mcommuting := true }))) (.stmt (.extract (.lit 3) (some { eblk := { fam := "LogicDataMerged0", blk := (.lit 0), log := (.lit 0) }, edst := { lo := (.lit 0), hi := (.lit 24) }, eblocks := 1, eanc := (some { lo := (.lit 7), hi := (.lit 31) }), eparents := (some [{ lfam := "LogicData", patch := (.add (.var "rv_database") (.var "wire")), logical := (.lit 0), lkind := .z, boundDepth := 0 }]) })))) (.stmt (.decode (.lit 3) (some (.cSyn, { lo := (.lit 0), hi := (.lit 24) }))))) (.stmt (.decode (.lit 3) (some (.cRec, { lo := (.lit 0), hi := (.lit 6) }))))) (.stmt (.split (some { sblk := "LogicDataMerged0", yields := [{ lfam := "LogicData", patch := (.add (.var "rv_database") (.var "wire")), logical := (.lit 0), lkind := .z, boundDepth := 0 }] }))))) (.stmt (.condFrame [(.bits .cRec { lo := (.lit 4), hi := (.lit 6) } 0)] [{ lfam := "LogicData", patch := (.add (.var "rv_database") (.var "wire")), logical := (.lit 0), lkind := .x, boundDepth := 0 }]))), gtotals := { tBits := (.lit 24), tAnc := (.lit 31), tQubits := (.lit 1) } }], progFormals := [(.fam "Surface" (.var "n") "LogicData"), (.fam "Surface" (.lit 0) "LogicalAncilla")], progQ := (some (.var "n")), progC := (some (.add (.var "n") (.add (.mul (.var "n") (.lit 24)) (.mul (.var "n") (.lit 6))))), progAnc := (some (.mul (.var "n") (.lit 31))), body := (.forRange "i" (.lit 0) (.var "n") (.call "resetWire" [(.var "i"), (.var "i"), (.lit 0), (.add (.mul (.var "i") (.lit 31)) (.lit 0)), (.add (.lit 0) (.lit 0)), (.add (.mul (.var "i") (.lit 24)) (.lit 0)), (.add (.mul (.var "i") (.lit 6)) (.lit 0)), (.var "LogicData"), (.var "LogicalAncilla")])), ftotals := { tBits := (.add (.mul (.var "n") (.lit 24)) (.mul (.var "n") (.lit 6))), tAnc := (.mul (.var "n") (.lit 31)), tQubits := (.lit 1) } }

def sourceText : Option String :=
  none

def qecText : String :=
  "params  n\n\ncodes:\n  Surface [[9,1,3]]:\n    stab    X[1]X[2]\n    stab    X[0]X[1]X[3]X[4]\n    stab    X[4]X[5]X[7]X[8]\n    stab    X[6]X[7]\n    stab    Z[0]Z[3]\n    stab    Z[1]Z[2]Z[4]Z[5]\n    stab    Z[3]Z[4]Z[6]Z[7]\n    stab    Z[5]Z[8]\n    logX[0] X[0]X[3]X[6]\n    logZ[0] Z[0]Z[1]Z[2]\n  merged1 = canonical_product base=Surface factors=1 requires=commuting_factors(P) blocks=distinct(family,block) n=sum(n)+1 k=sum(k)-rank(P_mod_base_checks) distance=unclaimed ancillas=1 checks=(base_checks,P*X[a],X[a]) check_signs=decoded_outcomes check_scope=(P*X[a],X[a]) check_prepare=|+> check_read=X split=Z\n\ngadget resetWire[LogicData: 1, c: 24, ancilla: 31](wire, record, rv_database, rv_ancillabase, rv_logicalancillabase, rv_synbase, rv_recbase, Surface[n] LogicData, Surface[0] LogicalAncilla):\n  alloc ancilla[0,1)\n  prepare |+> -> ancilla[0,1)\n  alloc ancilla[1,7)\n  merged1 LogicDataMerged0 = merge Z[LogicData[rv_database + wire][0]] with ancilla[0,1) checks ancilla[1,7) -> c[0,6) commuting=proved\n  extract LogicDataMerged0[0][0] rounds=3 using ancilla[7,31) -> syndrome[0,24)\n  decode rounds=3 syndrome[0,24)\n  decode rounds=3 c[0,6)\n  Z[LogicData[rv_database + wire][0]] = split LogicDataMerged0\n  frame on c[4,6) X[LogicData[rv_database + wire][0]]\n\nprogram[LogicData: n, c: n*31, ancilla: n*31] (Surface[n] LogicData, Surface[0] LogicalAncilla):\n  for 0 <= i < n:\n    resetWire(i, i, 0, i*31, 0, i*24, i*6, LogicData, LogicalAncilla)\n\nresource { merges: 1, extracts: 1, decodes: 2, allocs: 2, magic: 0, frames: 1, ppmrots: 0, log_meas: 0, calls: 1, loops: 1, guards: 0, preps: 0 }\n"

end FormalRV.CompilerExportTests.ParametricLoopCall

namespace FormalRV.CompilerExportTests.ParametricLoopCall

open FormalRV.QParamQEC.Syntax
open FormalRV.QParamPPM
open FormalRV.Compile.TranslationValidation

private def firstMeasurement : QParamPPMAST → List PFactorS
  | .meas q _ => [⟨q, .z, .q⟩]
  | .measP fs _ => fs
  | .app a b => match firstMeasurement a with
      | [] => firstMeasurement b
      | fs => fs
  | _ => []

private def checkLocal (src : QParamPPMAST) (prog : Prog) (e : Environment) : Bool :=
  match target.codes with
  | [] => false
  | code :: _ => checkMeasurement code target.mergedDecls e (firstMeasurement src)
      (prog.spine.take 8 |>.foldr Prog.seq .skip)

private def checkBodyLocal (offset : Nat := 0) (e : Environment := {}) : Bool :=
  match source.progBody with
  | none => false
  | some src => checkLocal src (target.body.spine.drop offset |>.foldr Prog.seq .skip) e

private def checkOutcomeSelector : Bool :=
  match readPrefix target.body.spine with
  | some (p, [.stmt (.condFrame [s] _)]) => p.checkSelector {} s
  | _ => false

private def checkSecondWithHistory : Bool :=
  match target.codes, readPrefix target.body.spine with
  | code :: _, some (first, rest) =>
    match readPrefix rest with
    | some (second, _) =>
      let e : Environment := {
        usedAncilla := [first.allocatedData.at {}, first.allocatedChecks.at {}] ++
          first.extraction.eanc.toList.map (fun b ↦ b.at {})
        usedRecord := [first.merged.mout.at {}]
        usedSyndrome := [first.extraction.edst.at {}] }
      second.check code target.mergedDecls e
    | _ => false
  | _, _ => false

theorem local_gadget_measurement :
  (match source.gadgets, target.gadgets with
   | sg :: _, tg :: _ => checkLocal sg.body tg.gbody {}
   | _, _ => false) = true := by decide
#verify_clean local_gadget_measurement

theorem complete_traversal_check :
  FormalRV.Compile.ValidationTraversal.checkFile source target { vars := [("n", 2)] } = true := by decide
#verify_clean complete_traversal_check
theorem insufficient_call_fuel_rejected :
  FormalRV.Compile.ValidationTraversal.checkFile source target { vars := [("n", 2)] } 1000 0 = false := by decide
#verify_clean insufficient_call_fuel_rejected



end FormalRV.CompilerExportTests.ParametricLoopCall


/-!
# Compiler artifact `FormalRV.CompilerExportTests.DirectLoop`

Generated from the actual OCaml source and target ASTs.
No compilation rule is replayed here, and loops and calls are not expanded.
The exporter, the source parser and the association of raw text with tree are trusted
boundaries.
-/

namespace FormalRV.CompilerExportTests.DirectLoop

def source : FormalRV.QParamQEC.Syntax.SourceFile :=
  { params := ["n"], gadgets := [], progQubits := (some (.var "n")), progBits := (some (.var "n")), progBody := (some (.forRange "i" (.lit 0) (.var "n") (.app (.meas (.var "i") (.var "i")) (.cond { idx := (.var "i"), reg := .c } (.frameP [{ qubit := (.var "i"), kind := .x, reg := .q }]))))), codeDecl := (some ("surface", 3)), witnessDecl := none, codes := [] }

def target : FormalRV.QParamQEC.Syntax.File :=
  { params := ["n"], witness := [], codes := [{ name := "Surface", n := 9, k := 1, d := 3, stabs := [(.uniform .x [1, 2]), (.uniform .x [0, 1, 3, 4]), (.uniform .x [4, 5, 7, 8]), (.uniform .x [6, 7]), (.uniform .z [0, 3]), (.uniform .z [1, 2, 4, 5]), (.uniform .z [3, 4, 6, 7]), (.uniform .z [5, 8])], logX := [(.uniform .x [0, 3, 6])], logZ := [(.uniform .z [0, 1, 2])] }], mergedDecls := [("merged1", "Surface", 1)], gadgets := [], progFormals := [(.fam "Surface" (.var "n") "LogicData"), (.fam "Surface" (.lit 0) "LogicalAncilla")], progQ := (some (.var "n")), progC := (some (.add (.var "n") (.add (.mul (.var "n") (.lit 24)) (.mul (.var "n") (.lit 6))))), progAnc := (some (.mul (.var "n") (.lit 31))), body := (.forRange "i" (.lit 0) (.var "n") (.seq (.seq (.seq (.seq (.stmt (.alloc .phys { lo := (.add (.mul (.var "i") (.lit 31)) (.lit 0)), hi := (.add (.mul (.var "i") (.lit 31)) (.lit 1)) })) (.stmt (.prepPlus { lo := (.add (.mul (.var "i") (.lit 31)) (.lit 0)), hi := (.add (.mul (.var "i") (.lit 31)) (.lit 1)) }))) (.stmt (.alloc .phys { lo := (.add (.mul (.var "i") (.lit 31)) (.lit 1)), hi := (.add (.mul (.var "i") (.lit 31)) (.lit 7)) }))) (.seq (.seq (.seq (.seq (.stmt (.mergeOp [{ lfam := "LogicData", patch := (.var "i"), logical := (.lit 0), lkind := .z, boundDepth := 0 }] (some { mty := "merged1", mname := "LogicDataMerged0", manc := { lo := (.add (.mul (.var "i") (.lit 31)) (.lit 0)), hi := (.add (.mul (.var "i") (.lit 31)) (.lit 1)) }, mcheckAnc := { lo := (.add (.mul (.var "i") (.lit 31)) (.lit 1)), hi := (.add (.mul (.var "i") (.lit 31)) (.lit 7)) }, mout := { lo := (.add (.mul (.var "i") (.lit 6)) (.lit 0)), hi := (.add (.mul (.var "i") (.lit 6)) (.lit 6)) }, mcommuting := true }))) (.stmt (.extract (.lit 3) (some { eblk := { fam := "LogicDataMerged0", blk := (.lit 0), log := (.lit 0) }, edst := { lo := (.add (.mul (.var "i") (.lit 24)) (.lit 0)), hi := (.add (.mul (.var "i") (.lit 24)) (.lit 24)) }, eblocks := 1, eanc := (some { lo := (.add (.mul (.var "i") (.lit 31)) (.lit 7)), hi := (.add (.mul (.var "i") (.lit 31)) (.lit 31)) }), eparents := (some [{ lfam := "LogicData", patch := (.var "i"), logical := (.lit 0), lkind := .z, boundDepth := 0 }]) })))) (.stmt (.decode (.lit 3) (some (.cSyn, { lo := (.add (.mul (.var "i") (.lit 24)) (.lit 0)), hi := (.add (.mul (.var "i") (.lit 24)) (.lit 24)) }))))) (.stmt (.decode (.lit 3) (some (.cRec, { lo := (.add (.mul (.var "i") (.lit 6)) (.lit 0)), hi := (.add (.mul (.var "i") (.lit 6)) (.lit 6)) }))))) (.stmt (.split (some { sblk := "LogicDataMerged0", yields := [{ lfam := "LogicData", patch := (.var "i"), logical := (.lit 0), lkind := .z, boundDepth := 0 }] }))))) (.stmt (.condFrame [(.bits .cRec { lo := (.add (.mul (.var "i") (.lit 6)) (.lit 4)), hi := (.add (.mul (.var "i") (.lit 6)) (.lit 6)) } 1)] [{ lfam := "LogicData", patch := (.var "i"), logical := (.lit 0), lkind := .x, boundDepth := 0 }])))), ftotals := { tBits := (.add (.mul (.var "n") (.lit 24)) (.mul (.var "n") (.lit 6))), tAnc := (.mul (.var "n") (.lit 31)), tQubits := (.lit 1) } }

def sourceText : Option String :=
  none

def qecText : String :=
  "params  n\n\ncodes:\n  Surface [[9,1,3]]:\n    stab    X[1]X[2]\n    stab    X[0]X[1]X[3]X[4]\n    stab    X[4]X[5]X[7]X[8]\n    stab    X[6]X[7]\n    stab    Z[0]Z[3]\n    stab    Z[1]Z[2]Z[4]Z[5]\n    stab    Z[3]Z[4]Z[6]Z[7]\n    stab    Z[5]Z[8]\n    logX[0] X[0]X[3]X[6]\n    logZ[0] Z[0]Z[1]Z[2]\n  merged1 = canonical_product base=Surface factors=1 requires=commuting_factors(P) blocks=distinct(family,block) n=sum(n)+1 k=sum(k)-rank(P_mod_base_checks) distance=unclaimed ancillas=1 checks=(base_checks,P*X[a],X[a]) check_signs=decoded_outcomes check_scope=(P*X[a],X[a]) check_prepare=|+> check_read=X split=Z\n\nprogram[LogicData: n, c: n*31, ancilla: n*31] (Surface[n] LogicData, Surface[0] LogicalAncilla):\n  for 0 <= i < n:\n    alloc ancilla[i*31,i*31 + 1)\n    prepare |+> -> ancilla[i*31,i*31 + 1)\n    alloc ancilla[i*31 + 1,i*31 + 7)\n    merged1 LogicDataMerged0 = merge Z[LogicData[i][0]] with ancilla[i*31,i*31 + 1) checks ancilla[i*31 + 1,i*31 + 7) -> c[i*6,i*6 + 6) commuting=proved\n    extract LogicDataMerged0[0][0] rounds=3 using ancilla[i*31 + 7,i*31 + 31) -> syndrome[i*24,i*24 + 24)\n    decode rounds=3 syndrome[i*24,i*24 + 24)\n    decode rounds=3 c[i*6,i*6 + 6)\n    Z[LogicData[i][0]] = split LogicDataMerged0\n    frame on c[i*6 + 4,i*6 + 6) X[LogicData[i][0]]\n\nresource { merges: 1, extracts: 1, decodes: 2, allocs: 2, magic: 0, frames: 1, ppmrots: 0, log_meas: 0, calls: 0, loops: 1, guards: 0, preps: 0 }\n"

end FormalRV.CompilerExportTests.DirectLoop

namespace FormalRV.CompilerExportTests.DirectLoop

open FormalRV.QParamQEC.Syntax
open FormalRV.QParamPPM
open FormalRV.Compile.TranslationValidation

private def firstMeasurement : QParamPPMAST → List PFactorS
  | .meas q _ => [⟨q, .z, .q⟩]
  | .measP fs _ => fs
  | .app a b => match firstMeasurement a with
      | [] => firstMeasurement b
      | fs => fs
  | _ => []

private def checkLocal (src : QParamPPMAST) (prog : Prog) (e : Environment) : Bool :=
  match target.codes with
  | [] => false
  | code :: _ => checkMeasurement code target.mergedDecls e (firstMeasurement src)
      (prog.spine.take 8 |>.foldr Prog.seq .skip)

private def checkBodyLocal (offset : Nat := 0) (e : Environment := {}) : Bool :=
  match source.progBody with
  | none => false
  | some src => checkLocal src (target.body.spine.drop offset |>.foldr Prog.seq .skip) e

private def checkOutcomeSelector : Bool :=
  match readPrefix target.body.spine with
  | some (p, [.stmt (.condFrame [s] _)]) => p.checkSelector {} s
  | _ => false

private def checkSecondWithHistory : Bool :=
  match target.codes, readPrefix target.body.spine with
  | code :: _, some (first, rest) =>
    match readPrefix rest with
    | some (second, _) =>
      let e : Environment := {
        usedAncilla := [first.allocatedData.at {}, first.allocatedChecks.at {}] ++
          first.extraction.eanc.toList.map (fun b ↦ b.at {})
        usedRecord := [first.merged.mout.at {}]
        usedSyndrome := [first.extraction.edst.at {}] }
      second.check code target.mergedDecls e
    | _ => false
  | _, _ => false

-- Serialization coverage only: the current local measurement checker does not certify this change.

theorem complete_traversal_check :
  FormalRV.Compile.ValidationTraversal.checkFile source target { vars := [("n", 2)] } = true := by decide
#verify_clean complete_traversal_check
theorem missing_loop_parameter_rejected :
  FormalRV.Compile.ValidationTraversal.checkFile source target {} = false := by decide
#verify_clean missing_loop_parameter_rejected
theorem insufficient_loop_budget_rejected :
  FormalRV.Compile.ValidationTraversal.checkFile source target { vars := [("n", 2)] } 0 = false := by decide
#verify_clean insufficient_loop_budget_rejected



end FormalRV.CompilerExportTests.DirectLoop


/-!
# Compiler artifact `FormalRV.CompilerExportTests.DescendingLoop`

Generated from the actual OCaml source and target ASTs.
No compilation rule is replayed here, and loops and calls are not expanded.
The exporter, the source parser and the association of raw text with tree are trusted
boundaries.
-/

namespace FormalRV.CompilerExportTests.DescendingLoop

def source : FormalRV.QParamQEC.Syntax.SourceFile :=
  { params := ["n"], gadgets := [], progQubits := (some (.var "n")), progBits := (some (.var "n")), progBody := (some (.forRangeDown "i" (.var "n") (.app (.meas (.var "i") (.var "i")) (.cond { idx := (.var "i"), reg := .c } (.frameP [{ qubit := (.var "i"), kind := .x, reg := .q }]))))), codeDecl := (some ("surface", 3)), witnessDecl := none, codes := [] }

def target : FormalRV.QParamQEC.Syntax.File :=
  { params := ["n"], witness := [], codes := [{ name := "Surface", n := 9, k := 1, d := 3, stabs := [(.uniform .x [1, 2]), (.uniform .x [0, 1, 3, 4]), (.uniform .x [4, 5, 7, 8]), (.uniform .x [6, 7]), (.uniform .z [0, 3]), (.uniform .z [1, 2, 4, 5]), (.uniform .z [3, 4, 6, 7]), (.uniform .z [5, 8])], logX := [(.uniform .x [0, 3, 6])], logZ := [(.uniform .z [0, 1, 2])] }], mergedDecls := [("merged1", "Surface", 1)], gadgets := [], progFormals := [(.fam "Surface" (.var "n") "LogicData"), (.fam "Surface" (.lit 0) "LogicalAncilla")], progQ := (some (.var "n")), progC := (some (.add (.var "n") (.add (.mul (.var "n") (.lit 24)) (.mul (.var "n") (.lit 6))))), progAnc := (some (.mul (.var "n") (.lit 31))), body := (.forRange "rv_d0" (.lit 0) (.var "n") (.forRange "i" (.sub (.sub (.var "n") (.lit 1)) (.var "rv_d0")) (.add (.sub (.sub (.var "n") (.lit 1)) (.var "rv_d0")) (.lit 1)) (.seq (.seq (.seq (.seq (.stmt (.alloc .phys { lo := (.add (.mul (.var "rv_d0") (.lit 31)) (.lit 0)), hi := (.add (.mul (.var "rv_d0") (.lit 31)) (.lit 1)) })) (.stmt (.prepPlus { lo := (.add (.mul (.var "rv_d0") (.lit 31)) (.lit 0)), hi := (.add (.mul (.var "rv_d0") (.lit 31)) (.lit 1)) }))) (.stmt (.alloc .phys { lo := (.add (.mul (.var "rv_d0") (.lit 31)) (.lit 1)), hi := (.add (.mul (.var "rv_d0") (.lit 31)) (.lit 7)) }))) (.seq (.seq (.seq (.seq (.stmt (.mergeOp [{ lfam := "LogicData", patch := (.var "i"), logical := (.lit 0), lkind := .z, boundDepth := 0 }] (some { mty := "merged1", mname := "LogicDataMerged0", manc := { lo := (.add (.mul (.var "rv_d0") (.lit 31)) (.lit 0)), hi := (.add (.mul (.var "rv_d0") (.lit 31)) (.lit 1)) }, mcheckAnc := { lo := (.add (.mul (.var "rv_d0") (.lit 31)) (.lit 1)), hi := (.add (.mul (.var "rv_d0") (.lit 31)) (.lit 7)) }, mout := { lo := (.add (.mul (.var "rv_d0") (.lit 6)) (.lit 0)), hi := (.add (.mul (.var "rv_d0") (.lit 6)) (.lit 6)) }, mcommuting := true }))) (.stmt (.extract (.lit 3) (some { eblk := { fam := "LogicDataMerged0", blk := (.lit 0), log := (.lit 0) }, edst := { lo := (.add (.mul (.var "rv_d0") (.lit 24)) (.lit 0)), hi := (.add (.mul (.var "rv_d0") (.lit 24)) (.lit 24)) }, eblocks := 1, eanc := (some { lo := (.add (.mul (.var "rv_d0") (.lit 31)) (.lit 7)), hi := (.add (.mul (.var "rv_d0") (.lit 31)) (.lit 31)) }), eparents := (some [{ lfam := "LogicData", patch := (.var "i"), logical := (.lit 0), lkind := .z, boundDepth := 0 }]) })))) (.stmt (.decode (.lit 3) (some (.cSyn, { lo := (.add (.mul (.var "rv_d0") (.lit 24)) (.lit 0)), hi := (.add (.mul (.var "rv_d0") (.lit 24)) (.lit 24)) }))))) (.stmt (.decode (.lit 3) (some (.cRec, { lo := (.add (.mul (.var "rv_d0") (.lit 6)) (.lit 0)), hi := (.add (.mul (.var "rv_d0") (.lit 6)) (.lit 6)) }))))) (.stmt (.split (some { sblk := "LogicDataMerged0", yields := [{ lfam := "LogicData", patch := (.var "i"), logical := (.lit 0), lkind := .z, boundDepth := 0 }] }))))) (.stmt (.condFrame [(.bits .cRec { lo := (.add (.mul (.var "rv_d0") (.lit 6)) (.lit 4)), hi := (.add (.mul (.var "rv_d0") (.lit 6)) (.lit 6)) } 1)] [{ lfam := "LogicData", patch := (.var "i"), logical := (.lit 0), lkind := .x, boundDepth := 0 }]))))), ftotals := { tBits := (.add (.mul (.var "n") (.lit 24)) (.mul (.var "n") (.lit 6))), tAnc := (.mul (.var "n") (.lit 31)), tQubits := (.lit 1) } }

def sourceText : Option String :=
  none

def qecText : String :=
  "params  n\n\ncodes:\n  Surface [[9,1,3]]:\n    stab    X[1]X[2]\n    stab    X[0]X[1]X[3]X[4]\n    stab    X[4]X[5]X[7]X[8]\n    stab    X[6]X[7]\n    stab    Z[0]Z[3]\n    stab    Z[1]Z[2]Z[4]Z[5]\n    stab    Z[3]Z[4]Z[6]Z[7]\n    stab    Z[5]Z[8]\n    logX[0] X[0]X[3]X[6]\n    logZ[0] Z[0]Z[1]Z[2]\n  merged1 = canonical_product base=Surface factors=1 requires=commuting_factors(P) blocks=distinct(family,block) n=sum(n)+1 k=sum(k)-rank(P_mod_base_checks) distance=unclaimed ancillas=1 checks=(base_checks,P*X[a],X[a]) check_signs=decoded_outcomes check_scope=(P*X[a],X[a]) check_prepare=|+> check_read=X split=Z\n\nprogram[LogicData: n, c: n*31, ancilla: n*31] (Surface[n] LogicData, Surface[0] LogicalAncilla):\n  for 0 <= rv_d0 < n:\n    for n - 1 - rv_d0 <= i < n - 1 - rv_d0 + 1:\n      alloc ancilla[rv_d0*31,rv_d0*31 + 1)\n      prepare |+> -> ancilla[rv_d0*31,rv_d0*31 + 1)\n      alloc ancilla[rv_d0*31 + 1,rv_d0*31 + 7)\n      merged1 LogicDataMerged0 = merge Z[LogicData[i][0]] with ancilla[rv_d0*31,rv_d0*31 + 1) checks ancilla[rv_d0*31 + 1,rv_d0*31 + 7) -> c[rv_d0*6,rv_d0*6 + 6) commuting=proved\n      extract LogicDataMerged0[0][0] rounds=3 using ancilla[rv_d0*31 + 7,rv_d0*31 + 31) -> syndrome[rv_d0*24,rv_d0*24 + 24)\n      decode rounds=3 syndrome[rv_d0*24,rv_d0*24 + 24)\n      decode rounds=3 c[rv_d0*6,rv_d0*6 + 6)\n      Z[LogicData[i][0]] = split LogicDataMerged0\n      frame on c[rv_d0*6 + 4,rv_d0*6 + 6) X[LogicData[i][0]]\n\nresource { merges: 1, extracts: 1, decodes: 2, allocs: 2, magic: 0, frames: 1, ppmrots: 0, log_meas: 0, calls: 0, loops: 2, guards: 0, preps: 0 }\n"

end FormalRV.CompilerExportTests.DescendingLoop

namespace FormalRV.CompilerExportTests.DescendingLoop

open FormalRV.QParamQEC.Syntax
open FormalRV.QParamPPM
open FormalRV.Compile.TranslationValidation

private def firstMeasurement : QParamPPMAST → List PFactorS
  | .meas q _ => [⟨q, .z, .q⟩]
  | .measP fs _ => fs
  | .app a b => match firstMeasurement a with
      | [] => firstMeasurement b
      | fs => fs
  | _ => []

private def checkLocal (src : QParamPPMAST) (prog : Prog) (e : Environment) : Bool :=
  match target.codes with
  | [] => false
  | code :: _ => checkMeasurement code target.mergedDecls e (firstMeasurement src)
      (prog.spine.take 8 |>.foldr Prog.seq .skip)

private def checkBodyLocal (offset : Nat := 0) (e : Environment := {}) : Bool :=
  match source.progBody with
  | none => false
  | some src => checkLocal src (target.body.spine.drop offset |>.foldr Prog.seq .skip) e

private def checkOutcomeSelector : Bool :=
  match readPrefix target.body.spine with
  | some (p, [.stmt (.condFrame [s] _)]) => p.checkSelector {} s
  | _ => false

private def checkSecondWithHistory : Bool :=
  match target.codes, readPrefix target.body.spine with
  | code :: _, some (first, rest) =>
    match readPrefix rest with
    | some (second, _) =>
      let e : Environment := {
        usedAncilla := [first.allocatedData.at {}, first.allocatedChecks.at {}] ++
          first.extraction.eanc.toList.map (fun b ↦ b.at {})
        usedRecord := [first.merged.mout.at {}]
        usedSyndrome := [first.extraction.edst.at {}] }
      second.check code target.mergedDecls e
    | _ => false
  | _, _ => false

-- Serialization coverage only: the current local measurement checker does not certify this change.

theorem complete_traversal_check :
  FormalRV.Compile.ValidationTraversal.checkFile source target { vars := [("n", 2)] } = true := by decide
#verify_clean complete_traversal_check
theorem missing_loop_parameter_rejected :
  FormalRV.Compile.ValidationTraversal.checkFile source target {} = false := by decide
#verify_clean missing_loop_parameter_rejected
theorem insufficient_loop_budget_rejected :
  FormalRV.Compile.ValidationTraversal.checkFile source target { vars := [("n", 2)] } 0 = false := by decide
#verify_clean insufficient_loop_budget_rejected



end FormalRV.CompilerExportTests.DescendingLoop


/-!
# Compiler artifact `FormalRV.CompilerExportTests.ParameterBranch`

Generated from the actual OCaml source and target ASTs.
No compilation rule is replayed here, and loops and calls are not expanded.
The exporter, the source parser and the association of raw text with tree are trusted
boundaries.
-/

namespace FormalRV.CompilerExportTests.ParameterBranch

def source : FormalRV.QParamQEC.Syntax.SourceFile :=
  { params := ["n"], gadgets := [], progQubits := (some (.lit 2)), progBits := (some (.lit 1)), progBody := (some (.ite (.nonzero (.var "n")) (.app (.meas (.lit 0) (.lit 0)) (.cond { idx := (.lit 0), reg := .c } (.frameP [{ qubit := (.lit 0), kind := .x, reg := .q }]))) (.app (.measP [{ qubit := (.lit 1), kind := .x, reg := .q }] { idx := (.lit 0), reg := .c }) (.cond { idx := (.lit 0), reg := .c } (.frameP [{ qubit := (.lit 1), kind := .x, reg := .q }]))))), codeDecl := (some ("surface", 3)), witnessDecl := none, codes := [] }

def target : FormalRV.QParamQEC.Syntax.File :=
  { params := ["n"], witness := [], codes := [{ name := "Surface", n := 9, k := 1, d := 3, stabs := [(.uniform .x [1, 2]), (.uniform .x [0, 1, 3, 4]), (.uniform .x [4, 5, 7, 8]), (.uniform .x [6, 7]), (.uniform .z [0, 3]), (.uniform .z [1, 2, 4, 5]), (.uniform .z [3, 4, 6, 7]), (.uniform .z [5, 8])], logX := [(.uniform .x [0, 3, 6])], logZ := [(.uniform .z [0, 1, 2])] }], mergedDecls := [("merged1", "Surface", 1)], gadgets := [], progFormals := [(.fam "Surface" (.lit 2) "LogicData"), (.fam "Surface" (.lit 0) "LogicalAncilla")], progQ := (some (.lit 2)), progC := (some (.lit 48)), progAnc := (some (.lit 62)), body := (.seq (.forRange "rv_g0" (.lit 0) (.sub (.lit 1) (.sub (.lit 1) (.var "n"))) (.seq (.seq (.seq (.seq (.stmt (.alloc .phys { lo := (.lit 0), hi := (.lit 1) })) (.stmt (.prepPlus { lo := (.lit 0), hi := (.lit 1) }))) (.stmt (.alloc .phys { lo := (.lit 1), hi := (.lit 7) }))) (.seq (.seq (.seq (.seq (.stmt (.mergeOp [{ lfam := "LogicData", patch := (.lit 0), logical := (.lit 0), lkind := .z, boundDepth := 0 }] (some { mty := "merged1", mname := "LogicDataMerged0", manc := { lo := (.lit 0), hi := (.lit 1) }, mcheckAnc := { lo := (.lit 1), hi := (.lit 7) }, mout := { lo := (.lit 0), hi := (.lit 6) }, mcommuting := true }))) (.stmt (.extract (.lit 3) (some { eblk := { fam := "LogicDataMerged0", blk := (.lit 0), log := (.lit 0) }, edst := { lo := (.lit 0), hi := (.lit 24) }, eblocks := 1, eanc := (some { lo := (.lit 7), hi := (.lit 31) }), eparents := (some [{ lfam := "LogicData", patch := (.lit 0), logical := (.lit 0), lkind := .z, boundDepth := 0 }]) })))) (.stmt (.decode (.lit 3) (some (.cSyn, { lo := (.lit 0), hi := (.lit 24) }))))) (.stmt (.decode (.lit 3) (some (.cRec, { lo := (.lit 0), hi := (.lit 6) }))))) (.stmt (.split (some { sblk := "LogicDataMerged0", yields := [{ lfam := "LogicData", patch := (.lit 0), logical := (.lit 0), lkind := .z, boundDepth := 0 }] }))))) (.stmt (.condFrame [(.bits .cRec { lo := (.lit 4), hi := (.lit 6) } 0)] [{ lfam := "LogicData", patch := (.lit 0), logical := (.lit 0), lkind := .x, boundDepth := 0 }])))) (.forRange "rv_e0" (.lit 0) (.sub (.lit 1) (.sub (.lit 1) (.sub (.lit 1) (.var "n")))) (.seq (.seq (.seq (.seq (.stmt (.alloc .phys { lo := (.lit 31), hi := (.lit 32) })) (.stmt (.prepPlus { lo := (.lit 31), hi := (.lit 32) }))) (.stmt (.alloc .phys { lo := (.lit 32), hi := (.lit 38) }))) (.seq (.seq (.seq (.seq (.stmt (.mergeOp [{ lfam := "LogicData", patch := (.lit 1), logical := (.lit 0), lkind := .x, boundDepth := 0 }] (some { mty := "merged1", mname := "LogicDataMerged1", manc := { lo := (.lit 31), hi := (.lit 32) }, mcheckAnc := { lo := (.lit 32), hi := (.lit 38) }, mout := { lo := (.lit 6), hi := (.lit 12) }, mcommuting := true }))) (.stmt (.extract (.lit 3) (some { eblk := { fam := "LogicDataMerged1", blk := (.lit 0), log := (.lit 0) }, edst := { lo := (.lit 24), hi := (.lit 48) }, eblocks := 1, eanc := (some { lo := (.lit 38), hi := (.lit 62) }), eparents := (some [{ lfam := "LogicData", patch := (.lit 1), logical := (.lit 0), lkind := .x, boundDepth := 0 }]) })))) (.stmt (.decode (.lit 3) (some (.cSyn, { lo := (.lit 24), hi := (.lit 48) }))))) (.stmt (.decode (.lit 3) (some (.cRec, { lo := (.lit 6), hi := (.lit 12) }))))) (.stmt (.split (some { sblk := "LogicDataMerged1", yields := [{ lfam := "LogicData", patch := (.lit 1), logical := (.lit 0), lkind := .x, boundDepth := 0 }] }))))) (.stmt (.condFrame [(.bits .cRec { lo := (.lit 10), hi := (.lit 12) } 0)] [{ lfam := "LogicData", patch := (.lit 1), logical := (.lit 0), lkind := .x, boundDepth := 0 }]))))), ftotals := { tBits := (.lit 48), tAnc := (.lit 62), tQubits := (.lit 2) } }

def sourceText : Option String :=
  none

def qecText : String :=
  "params  n\n\ncodes:\n  Surface [[9,1,3]]:\n    stab    X[1]X[2]\n    stab    X[0]X[1]X[3]X[4]\n    stab    X[4]X[5]X[7]X[8]\n    stab    X[6]X[7]\n    stab    Z[0]Z[3]\n    stab    Z[1]Z[2]Z[4]Z[5]\n    stab    Z[3]Z[4]Z[6]Z[7]\n    stab    Z[5]Z[8]\n    logX[0] X[0]X[3]X[6]\n    logZ[0] Z[0]Z[1]Z[2]\n  merged1 = canonical_product base=Surface factors=1 requires=commuting_factors(P) blocks=distinct(family,block) n=sum(n)+1 k=sum(k)-rank(P_mod_base_checks) distance=unclaimed ancillas=1 checks=(base_checks,P*X[a],X[a]) check_signs=decoded_outcomes check_scope=(P*X[a],X[a]) check_prepare=|+> check_read=X split=Z\n\nprogram[LogicData: 2, c: 48, ancilla: 62] (Surface[2] LogicData, Surface[0] LogicalAncilla):\n  for 0 <= rv_g0 < 1 - (1 - n):\n    alloc ancilla[0,1)\n    prepare |+> -> ancilla[0,1)\n    alloc ancilla[1,7)\n    merged1 LogicDataMerged0 = merge Z[LogicData[0][0]] with ancilla[0,1) checks ancilla[1,7) -> c[0,6) commuting=proved\n    extract LogicDataMerged0[0][0] rounds=3 using ancilla[7,31) -> syndrome[0,24)\n    decode rounds=3 syndrome[0,24)\n    decode rounds=3 c[0,6)\n    Z[LogicData[0][0]] = split LogicDataMerged0\n    frame on c[4,6) X[LogicData[0][0]]\n  for 0 <= rv_e0 < 1 - (1 - (1 - n)):\n    alloc ancilla[31,32)\n    prepare |+> -> ancilla[31,32)\n    alloc ancilla[32,38)\n    merged1 LogicDataMerged1 = merge X[LogicData[1][0]] with ancilla[31,32) checks ancilla[32,38) -> c[6,12) commuting=proved\n    extract LogicDataMerged1[0][0] rounds=3 using ancilla[38,62) -> syndrome[24,48)\n    decode rounds=3 syndrome[24,48)\n    decode rounds=3 c[6,12)\n    X[LogicData[1][0]] = split LogicDataMerged1\n    frame on c[10,12) X[LogicData[1][0]]\n\nresource { merges: 2, extracts: 2, decodes: 4, allocs: 4, magic: 0, frames: 2, ppmrots: 0, log_meas: 0, calls: 0, loops: 2, guards: 0, preps: 0 }\n"

end FormalRV.CompilerExportTests.ParameterBranch

namespace FormalRV.CompilerExportTests.ParameterBranch

open FormalRV.QParamQEC.Syntax
open FormalRV.QParamPPM
open FormalRV.Compile.TranslationValidation

private def firstMeasurement : QParamPPMAST → List PFactorS
  | .meas q _ => [⟨q, .z, .q⟩]
  | .measP fs _ => fs
  | .app a b => match firstMeasurement a with
      | [] => firstMeasurement b
      | fs => fs
  | _ => []

private def checkLocal (src : QParamPPMAST) (prog : Prog) (e : Environment) : Bool :=
  match target.codes with
  | [] => false
  | code :: _ => checkMeasurement code target.mergedDecls e (firstMeasurement src)
      (prog.spine.take 8 |>.foldr Prog.seq .skip)

private def checkBodyLocal (offset : Nat := 0) (e : Environment := {}) : Bool :=
  match source.progBody with
  | none => false
  | some src => checkLocal src (target.body.spine.drop offset |>.foldr Prog.seq .skip) e

private def checkOutcomeSelector : Bool :=
  match readPrefix target.body.spine with
  | some (p, [.stmt (.condFrame [s] _)]) => p.checkSelector {} s
  | _ => false

private def checkSecondWithHistory : Bool :=
  match target.codes, readPrefix target.body.spine with
  | code :: _, some (first, rest) =>
    match readPrefix rest with
    | some (second, _) =>
      let e : Environment := {
        usedAncilla := [first.allocatedData.at {}, first.allocatedChecks.at {}] ++
          first.extraction.eanc.toList.map (fun b ↦ b.at {})
        usedRecord := [first.merged.mout.at {}]
        usedSyndrome := [first.extraction.edst.at {}] }
      second.check code target.mergedDecls e
    | _ => false
  | _, _ => false

-- Serialization coverage only: the current local measurement checker does not certify this change.

theorem complete_traversal_check :
  FormalRV.Compile.ValidationTraversal.checkFile source target { vars := [("n", 2)] } = true := by decide
#verify_clean complete_traversal_check
theorem zero_parameter_traversal_check :
  FormalRV.Compile.ValidationTraversal.checkFile source target { vars := [("n", 0)] } = true := by decide
#verify_clean zero_parameter_traversal_check



end FormalRV.CompilerExportTests.ParameterBranch


/-!
# Compiler artifact `FormalRV.CompilerExportTests.ConstantTrueBranch`

Generated from the actual OCaml source and target ASTs.
No compilation rule is replayed here, and loops and calls are not expanded.
The exporter, the source parser and the association of raw text with tree are trusted
boundaries.
-/

namespace FormalRV.CompilerExportTests.ConstantTrueBranch

def source : FormalRV.QParamQEC.Syntax.SourceFile :=
  { params := ["n"], gadgets := [], progQubits := (some (.lit 2)), progBits := (some (.lit 1)), progBody := (some (.ite (.nonzero (.lit 3)) (.app (.meas (.lit 0) (.lit 0)) (.cond { idx := (.lit 0), reg := .c } (.frameP [{ qubit := (.lit 0), kind := .x, reg := .q }]))) (.app (.measP [{ qubit := (.lit 1), kind := .x, reg := .q }] { idx := (.lit 0), reg := .c }) (.cond { idx := (.lit 0), reg := .c } (.frameP [{ qubit := (.lit 1), kind := .x, reg := .q }]))))), codeDecl := (some ("surface", 3)), witnessDecl := none, codes := [] }

def target : FormalRV.QParamQEC.Syntax.File :=
  { params := ["n"], witness := [], codes := [{ name := "Surface", n := 9, k := 1, d := 3, stabs := [(.uniform .x [1, 2]), (.uniform .x [0, 1, 3, 4]), (.uniform .x [4, 5, 7, 8]), (.uniform .x [6, 7]), (.uniform .z [0, 3]), (.uniform .z [1, 2, 4, 5]), (.uniform .z [3, 4, 6, 7]), (.uniform .z [5, 8])], logX := [(.uniform .x [0, 3, 6])], logZ := [(.uniform .z [0, 1, 2])] }], mergedDecls := [("merged1", "Surface", 1)], gadgets := [], progFormals := [(.fam "Surface" (.lit 2) "LogicData"), (.fam "Surface" (.lit 0) "LogicalAncilla")], progQ := (some (.lit 2)), progC := (some (.lit 24)), progAnc := (some (.lit 31)), body := (.seq (.seq (.seq (.seq (.stmt (.alloc .phys { lo := (.lit 0), hi := (.lit 1) })) (.stmt (.prepPlus { lo := (.lit 0), hi := (.lit 1) }))) (.stmt (.alloc .phys { lo := (.lit 1), hi := (.lit 7) }))) (.seq (.seq (.seq (.seq (.stmt (.mergeOp [{ lfam := "LogicData", patch := (.lit 0), logical := (.lit 0), lkind := .z, boundDepth := 0 }] (some { mty := "merged1", mname := "LogicDataMerged0", manc := { lo := (.lit 0), hi := (.lit 1) }, mcheckAnc := { lo := (.lit 1), hi := (.lit 7) }, mout := { lo := (.lit 0), hi := (.lit 6) }, mcommuting := true }))) (.stmt (.extract (.lit 3) (some { eblk := { fam := "LogicDataMerged0", blk := (.lit 0), log := (.lit 0) }, edst := { lo := (.lit 0), hi := (.lit 24) }, eblocks := 1, eanc := (some { lo := (.lit 7), hi := (.lit 31) }), eparents := (some [{ lfam := "LogicData", patch := (.lit 0), logical := (.lit 0), lkind := .z, boundDepth := 0 }]) })))) (.stmt (.decode (.lit 3) (some (.cSyn, { lo := (.lit 0), hi := (.lit 24) }))))) (.stmt (.decode (.lit 3) (some (.cRec, { lo := (.lit 0), hi := (.lit 6) }))))) (.stmt (.split (some { sblk := "LogicDataMerged0", yields := [{ lfam := "LogicData", patch := (.lit 0), logical := (.lit 0), lkind := .z, boundDepth := 0 }] }))))) (.stmt (.condFrame [(.bits .cRec { lo := (.lit 4), hi := (.lit 6) } 0)] [{ lfam := "LogicData", patch := (.lit 0), logical := (.lit 0), lkind := .x, boundDepth := 0 }]))), ftotals := { tBits := (.lit 24), tAnc := (.lit 31), tQubits := (.lit 1) } }

def sourceText : Option String :=
  none

def qecText : String :=
  "params  n\n\ncodes:\n  Surface [[9,1,3]]:\n    stab    X[1]X[2]\n    stab    X[0]X[1]X[3]X[4]\n    stab    X[4]X[5]X[7]X[8]\n    stab    X[6]X[7]\n    stab    Z[0]Z[3]\n    stab    Z[1]Z[2]Z[4]Z[5]\n    stab    Z[3]Z[4]Z[6]Z[7]\n    stab    Z[5]Z[8]\n    logX[0] X[0]X[3]X[6]\n    logZ[0] Z[0]Z[1]Z[2]\n  merged1 = canonical_product base=Surface factors=1 requires=commuting_factors(P) blocks=distinct(family,block) n=sum(n)+1 k=sum(k)-rank(P_mod_base_checks) distance=unclaimed ancillas=1 checks=(base_checks,P*X[a],X[a]) check_signs=decoded_outcomes check_scope=(P*X[a],X[a]) check_prepare=|+> check_read=X split=Z\n\nprogram[LogicData: 2, c: 24, ancilla: 31] (Surface[2] LogicData, Surface[0] LogicalAncilla):\n  alloc ancilla[0,1)\n  prepare |+> -> ancilla[0,1)\n  alloc ancilla[1,7)\n  merged1 LogicDataMerged0 = merge Z[LogicData[0][0]] with ancilla[0,1) checks ancilla[1,7) -> c[0,6) commuting=proved\n  extract LogicDataMerged0[0][0] rounds=3 using ancilla[7,31) -> syndrome[0,24)\n  decode rounds=3 syndrome[0,24)\n  decode rounds=3 c[0,6)\n  Z[LogicData[0][0]] = split LogicDataMerged0\n  frame on c[4,6) X[LogicData[0][0]]\n\nresource { merges: 1, extracts: 1, decodes: 2, allocs: 2, magic: 0, frames: 1, ppmrots: 0, log_meas: 0, calls: 0, loops: 0, guards: 0, preps: 0 }\n"

end FormalRV.CompilerExportTests.ConstantTrueBranch

namespace FormalRV.CompilerExportTests.ConstantTrueBranch

open FormalRV.QParamQEC.Syntax
open FormalRV.QParamPPM
open FormalRV.Compile.TranslationValidation

private def firstMeasurement : QParamPPMAST → List PFactorS
  | .meas q _ => [⟨q, .z, .q⟩]
  | .measP fs _ => fs
  | .app a b => match firstMeasurement a with
      | [] => firstMeasurement b
      | fs => fs
  | _ => []

private def checkLocal (src : QParamPPMAST) (prog : Prog) (e : Environment) : Bool :=
  match target.codes with
  | [] => false
  | code :: _ => checkMeasurement code target.mergedDecls e (firstMeasurement src)
      (prog.spine.take 8 |>.foldr Prog.seq .skip)

private def checkBodyLocal (offset : Nat := 0) (e : Environment := {}) : Bool :=
  match source.progBody with
  | none => false
  | some src => checkLocal src (target.body.spine.drop offset |>.foldr Prog.seq .skip) e

private def checkOutcomeSelector : Bool :=
  match readPrefix target.body.spine with
  | some (p, [.stmt (.condFrame [s] _)]) => p.checkSelector {} s
  | _ => false

private def checkSecondWithHistory : Bool :=
  match target.codes, readPrefix target.body.spine with
  | code :: _, some (first, rest) =>
    match readPrefix rest with
    | some (second, _) =>
      let e : Environment := {
        usedAncilla := [first.allocatedData.at {}, first.allocatedChecks.at {}] ++
          first.extraction.eanc.toList.map (fun b ↦ b.at {})
        usedRecord := [first.merged.mout.at {}]
        usedSyndrome := [first.extraction.edst.at {}] }
      second.check code target.mergedDecls e
    | _ => false
  | _, _ => false

-- Serialization coverage only: the current local measurement checker does not certify this change.

theorem complete_traversal_check :
  FormalRV.Compile.ValidationTraversal.checkFile source target { vars := [("n", 2)] } = true := by decide
#verify_clean complete_traversal_check
theorem zero_parameter_traversal_check :
  FormalRV.Compile.ValidationTraversal.checkFile source target { vars := [("n", 0)] } = true := by decide
#verify_clean zero_parameter_traversal_check



end FormalRV.CompilerExportTests.ConstantTrueBranch


/-!
# Compiler artifact `FormalRV.CompilerExportTests.ConstantFalseBranch`

Generated from the actual OCaml source and target ASTs.
No compilation rule is replayed here, and loops and calls are not expanded.
The exporter, the source parser and the association of raw text with tree are trusted
boundaries.
-/

namespace FormalRV.CompilerExportTests.ConstantFalseBranch

def source : FormalRV.QParamQEC.Syntax.SourceFile :=
  { params := ["n"], gadgets := [], progQubits := (some (.lit 2)), progBits := (some (.lit 1)), progBody := (some (.ite (.nonzero (.lit 0)) (.app (.meas (.lit 0) (.lit 0)) (.cond { idx := (.lit 0), reg := .c } (.frameP [{ qubit := (.lit 0), kind := .x, reg := .q }]))) (.app (.measP [{ qubit := (.lit 1), kind := .x, reg := .q }] { idx := (.lit 0), reg := .c }) (.cond { idx := (.lit 0), reg := .c } (.frameP [{ qubit := (.lit 1), kind := .x, reg := .q }]))))), codeDecl := (some ("surface", 3)), witnessDecl := none, codes := [] }

def target : FormalRV.QParamQEC.Syntax.File :=
  { params := ["n"], witness := [], codes := [{ name := "Surface", n := 9, k := 1, d := 3, stabs := [(.uniform .x [1, 2]), (.uniform .x [0, 1, 3, 4]), (.uniform .x [4, 5, 7, 8]), (.uniform .x [6, 7]), (.uniform .z [0, 3]), (.uniform .z [1, 2, 4, 5]), (.uniform .z [3, 4, 6, 7]), (.uniform .z [5, 8])], logX := [(.uniform .x [0, 3, 6])], logZ := [(.uniform .z [0, 1, 2])] }], mergedDecls := [("merged1", "Surface", 1)], gadgets := [], progFormals := [(.fam "Surface" (.lit 2) "LogicData"), (.fam "Surface" (.lit 0) "LogicalAncilla")], progQ := (some (.lit 2)), progC := (some (.lit 24)), progAnc := (some (.lit 31)), body := (.seq (.seq (.seq (.seq (.stmt (.alloc .phys { lo := (.lit 0), hi := (.lit 1) })) (.stmt (.prepPlus { lo := (.lit 0), hi := (.lit 1) }))) (.stmt (.alloc .phys { lo := (.lit 1), hi := (.lit 7) }))) (.seq (.seq (.seq (.seq (.stmt (.mergeOp [{ lfam := "LogicData", patch := (.lit 1), logical := (.lit 0), lkind := .x, boundDepth := 0 }] (some { mty := "merged1", mname := "LogicDataMerged0", manc := { lo := (.lit 0), hi := (.lit 1) }, mcheckAnc := { lo := (.lit 1), hi := (.lit 7) }, mout := { lo := (.lit 0), hi := (.lit 6) }, mcommuting := true }))) (.stmt (.extract (.lit 3) (some { eblk := { fam := "LogicDataMerged0", blk := (.lit 0), log := (.lit 0) }, edst := { lo := (.lit 0), hi := (.lit 24) }, eblocks := 1, eanc := (some { lo := (.lit 7), hi := (.lit 31) }), eparents := (some [{ lfam := "LogicData", patch := (.lit 1), logical := (.lit 0), lkind := .x, boundDepth := 0 }]) })))) (.stmt (.decode (.lit 3) (some (.cSyn, { lo := (.lit 0), hi := (.lit 24) }))))) (.stmt (.decode (.lit 3) (some (.cRec, { lo := (.lit 0), hi := (.lit 6) }))))) (.stmt (.split (some { sblk := "LogicDataMerged0", yields := [{ lfam := "LogicData", patch := (.lit 1), logical := (.lit 0), lkind := .x, boundDepth := 0 }] }))))) (.stmt (.condFrame [(.bits .cRec { lo := (.lit 4), hi := (.lit 6) } 0)] [{ lfam := "LogicData", patch := (.lit 1), logical := (.lit 0), lkind := .x, boundDepth := 0 }]))), ftotals := { tBits := (.lit 24), tAnc := (.lit 31), tQubits := (.lit 1) } }

def sourceText : Option String :=
  none

def qecText : String :=
  "params  n\n\ncodes:\n  Surface [[9,1,3]]:\n    stab    X[1]X[2]\n    stab    X[0]X[1]X[3]X[4]\n    stab    X[4]X[5]X[7]X[8]\n    stab    X[6]X[7]\n    stab    Z[0]Z[3]\n    stab    Z[1]Z[2]Z[4]Z[5]\n    stab    Z[3]Z[4]Z[6]Z[7]\n    stab    Z[5]Z[8]\n    logX[0] X[0]X[3]X[6]\n    logZ[0] Z[0]Z[1]Z[2]\n  merged1 = canonical_product base=Surface factors=1 requires=commuting_factors(P) blocks=distinct(family,block) n=sum(n)+1 k=sum(k)-rank(P_mod_base_checks) distance=unclaimed ancillas=1 checks=(base_checks,P*X[a],X[a]) check_signs=decoded_outcomes check_scope=(P*X[a],X[a]) check_prepare=|+> check_read=X split=Z\n\nprogram[LogicData: 2, c: 24, ancilla: 31] (Surface[2] LogicData, Surface[0] LogicalAncilla):\n  alloc ancilla[0,1)\n  prepare |+> -> ancilla[0,1)\n  alloc ancilla[1,7)\n  merged1 LogicDataMerged0 = merge X[LogicData[1][0]] with ancilla[0,1) checks ancilla[1,7) -> c[0,6) commuting=proved\n  extract LogicDataMerged0[0][0] rounds=3 using ancilla[7,31) -> syndrome[0,24)\n  decode rounds=3 syndrome[0,24)\n  decode rounds=3 c[0,6)\n  X[LogicData[1][0]] = split LogicDataMerged0\n  frame on c[4,6) X[LogicData[1][0]]\n\nresource { merges: 1, extracts: 1, decodes: 2, allocs: 2, magic: 0, frames: 1, ppmrots: 0, log_meas: 0, calls: 0, loops: 0, guards: 0, preps: 0 }\n"

end FormalRV.CompilerExportTests.ConstantFalseBranch

namespace FormalRV.CompilerExportTests.ConstantFalseBranch

open FormalRV.QParamQEC.Syntax
open FormalRV.QParamPPM
open FormalRV.Compile.TranslationValidation

private def firstMeasurement : QParamPPMAST → List PFactorS
  | .meas q _ => [⟨q, .z, .q⟩]
  | .measP fs _ => fs
  | .app a b => match firstMeasurement a with
      | [] => firstMeasurement b
      | fs => fs
  | _ => []

private def checkLocal (src : QParamPPMAST) (prog : Prog) (e : Environment) : Bool :=
  match target.codes with
  | [] => false
  | code :: _ => checkMeasurement code target.mergedDecls e (firstMeasurement src)
      (prog.spine.take 8 |>.foldr Prog.seq .skip)

private def checkBodyLocal (offset : Nat := 0) (e : Environment := {}) : Bool :=
  match source.progBody with
  | none => false
  | some src => checkLocal src (target.body.spine.drop offset |>.foldr Prog.seq .skip) e

private def checkOutcomeSelector : Bool :=
  match readPrefix target.body.spine with
  | some (p, [.stmt (.condFrame [s] _)]) => p.checkSelector {} s
  | _ => false

private def checkSecondWithHistory : Bool :=
  match target.codes, readPrefix target.body.spine with
  | code :: _, some (first, rest) =>
    match readPrefix rest with
    | some (second, _) =>
      let e : Environment := {
        usedAncilla := [first.allocatedData.at {}, first.allocatedChecks.at {}] ++
          first.extraction.eanc.toList.map (fun b ↦ b.at {})
        usedRecord := [first.merged.mout.at {}]
        usedSyndrome := [first.extraction.edst.at {}] }
      second.check code target.mergedDecls e
    | _ => false
  | _, _ => false

-- Serialization coverage only: the current local measurement checker does not certify this change.

theorem complete_traversal_check :
  FormalRV.Compile.ValidationTraversal.checkFile source target { vars := [("n", 2)] } = true := by decide
#verify_clean complete_traversal_check
theorem zero_parameter_traversal_check :
  FormalRV.Compile.ValidationTraversal.checkFile source target { vars := [("n", 0)] } = true := by decide
#verify_clean zero_parameter_traversal_check



end FormalRV.CompilerExportTests.ConstantFalseBranch


/-!
# Compiler artifact `FormalRV.CompilerExportTests.TwoAdaptiveUnits`

Generated from the actual OCaml source and target ASTs.
No compilation rule is replayed here, and loops and calls are not expanded.
The exporter, the source parser and the association of raw text with tree are trusted
boundaries.
-/

namespace FormalRV.CompilerExportTests.TwoAdaptiveUnits

def source : FormalRV.QParamQEC.Syntax.SourceFile :=
  { params := [], gadgets := [], progQubits := (some (.lit 3)), progBits := (some (.lit 1)), progBody := (some (.app (.measP [{ qubit := (.lit 0), kind := .z, reg := .q }, { qubit := (.lit 1), kind := .z, reg := .q }] { idx := (.lit 0), reg := .c }) (.app (.cond { idx := (.lit 0), reg := .c } (.frameP [{ qubit := (.lit 0), kind := .x, reg := .q }])) (.app (.measP [{ qubit := (.lit 1), kind := .z, reg := .q }, { qubit := (.lit 2), kind := .z, reg := .q }] { idx := (.lit 0), reg := .c }) (.cond { idx := (.lit 0), reg := .c } (.frameP [{ qubit := (.lit 2), kind := .x, reg := .q }])))))), codeDecl := (some ("surface", 3)), witnessDecl := none, codes := [] }

def target : FormalRV.QParamQEC.Syntax.File :=
  { params := [], witness := [], codes := [{ name := "Surface", n := 9, k := 1, d := 3, stabs := [(.uniform .x [1, 2]), (.uniform .x [0, 1, 3, 4]), (.uniform .x [4, 5, 7, 8]), (.uniform .x [6, 7]), (.uniform .z [0, 3]), (.uniform .z [1, 2, 4, 5]), (.uniform .z [3, 4, 6, 7]), (.uniform .z [5, 8])], logX := [(.uniform .x [0, 3, 6])], logZ := [(.uniform .z [0, 1, 2])] }], mergedDecls := [("merged2", "Surface", 2)], gadgets := [], progFormals := [(.fam "Surface" (.lit 3) "LogicData"), (.fam "Surface" (.lit 0) "LogicalAncilla")], progQ := (some (.lit 3)), progC := (some (.lit 96)), progAnc := (some (.lit 110)), body := (.seq (.seq (.seq (.seq (.stmt (.alloc .phys { lo := (.lit 0), hi := (.lit 1) })) (.stmt (.prepPlus { lo := (.lit 0), hi := (.lit 1) }))) (.stmt (.alloc .phys { lo := (.lit 1), hi := (.lit 7) }))) (.seq (.seq (.seq (.seq (.stmt (.mergeOp [{ lfam := "LogicData", patch := (.lit 0), logical := (.lit 0), lkind := .z, boundDepth := 0 }, { lfam := "LogicData", patch := (.lit 1), logical := (.lit 0), lkind := .z, boundDepth := 0 }] (some { mty := "merged2", mname := "LogicDataMerged0", manc := { lo := (.lit 0), hi := (.lit 1) }, mcheckAnc := { lo := (.lit 1), hi := (.lit 7) }, mout := { lo := (.lit 0), hi := (.lit 6) }, mcommuting := true }))) (.stmt (.extract (.lit 3) (some { eblk := { fam := "LogicDataMerged0", blk := (.lit 0), log := (.lit 0) }, edst := { lo := (.lit 0), hi := (.lit 48) }, eblocks := 2, eanc := (some { lo := (.lit 7), hi := (.lit 55) }), eparents := (some [{ lfam := "LogicData", patch := (.lit 0), logical := (.lit 0), lkind := .z, boundDepth := 0 }, { lfam := "LogicData", patch := (.lit 1), logical := (.lit 0), lkind := .z, boundDepth := 0 }]) })))) (.stmt (.decode (.lit 3) (some (.cSyn, { lo := (.lit 0), hi := (.lit 48) }))))) (.stmt (.decode (.lit 3) (some (.cRec, { lo := (.lit 0), hi := (.lit 6) }))))) (.stmt (.split (some { sblk := "LogicDataMerged0", yields := [{ lfam := "LogicData", patch := (.lit 0), logical := (.lit 0), lkind := .z, boundDepth := 0 }, { lfam := "LogicData", patch := (.lit 1), logical := (.lit 0), lkind := .z, boundDepth := 0 }] }))))) (.seq (.stmt (.condFrame [(.bits .cRec { lo := (.lit 4), hi := (.lit 6) } 0)] [{ lfam := "LogicData", patch := (.lit 0), logical := (.lit 0), lkind := .x, boundDepth := 0 }])) (.seq (.seq (.seq (.seq (.stmt (.alloc .phys { lo := (.lit 55), hi := (.lit 56) })) (.stmt (.prepPlus { lo := (.lit 55), hi := (.lit 56) }))) (.stmt (.alloc .phys { lo := (.lit 56), hi := (.lit 62) }))) (.seq (.seq (.seq (.seq (.stmt (.mergeOp [{ lfam := "LogicData", patch := (.lit 1), logical := (.lit 0), lkind := .z, boundDepth := 0 }, { lfam := "LogicData", patch := (.lit 2), logical := (.lit 0), lkind := .z, boundDepth := 0 }] (some { mty := "merged2", mname := "LogicDataMerged1", manc := { lo := (.lit 55), hi := (.lit 56) }, mcheckAnc := { lo := (.lit 56), hi := (.lit 62) }, mout := { lo := (.lit 6), hi := (.lit 12) }, mcommuting := true }))) (.stmt (.extract (.lit 3) (some { eblk := { fam := "LogicDataMerged1", blk := (.lit 0), log := (.lit 0) }, edst := { lo := (.lit 48), hi := (.lit 96) }, eblocks := 2, eanc := (some { lo := (.lit 62), hi := (.lit 110) }), eparents := (some [{ lfam := "LogicData", patch := (.lit 1), logical := (.lit 0), lkind := .z, boundDepth := 0 }, { lfam := "LogicData", patch := (.lit 2), logical := (.lit 0), lkind := .z, boundDepth := 0 }]) })))) (.stmt (.decode (.lit 3) (some (.cSyn, { lo := (.lit 48), hi := (.lit 96) }))))) (.stmt (.decode (.lit 3) (some (.cRec, { lo := (.lit 6), hi := (.lit 12) }))))) (.stmt (.split (some { sblk := "LogicDataMerged1", yields := [{ lfam := "LogicData", patch := (.lit 1), logical := (.lit 0), lkind := .z, boundDepth := 0 }, { lfam := "LogicData", patch := (.lit 2), logical := (.lit 0), lkind := .z, boundDepth := 0 }] }))))) (.stmt (.condFrame [(.bits .cRec { lo := (.lit 10), hi := (.lit 12) } 0)] [{ lfam := "LogicData", patch := (.lit 2), logical := (.lit 0), lkind := .x, boundDepth := 0 }]))))), ftotals := { tBits := (.lit 96), tAnc := (.lit 110), tQubits := (.lit 3) } }

def sourceText : Option String :=
  none

def qecText : String :=
  "\ncodes:\n  Surface [[9,1,3]]:\n    stab    X[1]X[2]\n    stab    X[0]X[1]X[3]X[4]\n    stab    X[4]X[5]X[7]X[8]\n    stab    X[6]X[7]\n    stab    Z[0]Z[3]\n    stab    Z[1]Z[2]Z[4]Z[5]\n    stab    Z[3]Z[4]Z[6]Z[7]\n    stab    Z[5]Z[8]\n    logX[0] X[0]X[3]X[6]\n    logZ[0] Z[0]Z[1]Z[2]\n  merged2 = canonical_product base=Surface factors=2 requires=commuting_factors(P) blocks=distinct(family,block) n=sum(n)+1 k=sum(k)-rank(P_mod_base_checks) distance=unclaimed ancillas=1 checks=(base_checks,P*X[a],X[a]) check_signs=decoded_outcomes check_scope=(P*X[a],X[a]) check_prepare=|+> check_read=X split=Z\n\nprogram[LogicData: 3, c: 96, ancilla: 110] (Surface[3] LogicData, Surface[0] LogicalAncilla):\n  alloc ancilla[0,1)\n  prepare |+> -> ancilla[0,1)\n  alloc ancilla[1,7)\n  merged2 LogicDataMerged0 = merge Z[LogicData[0][0]] Z[LogicData[1][0]] with ancilla[0,1) checks ancilla[1,7) -> c[0,6) commuting=proved\n  extract LogicDataMerged0[0][0] rounds=3 using ancilla[7,55) -> syndrome[0,48)\n  decode rounds=3 syndrome[0,48)\n  decode rounds=3 c[0,6)\n  Z[LogicData[0][0]] Z[LogicData[1][0]] = split LogicDataMerged0\n  frame on c[4,6) X[LogicData[0][0]]\n  alloc ancilla[55,56)\n  prepare |+> -> ancilla[55,56)\n  alloc ancilla[56,62)\n  merged2 LogicDataMerged1 = merge Z[LogicData[1][0]] Z[LogicData[2][0]] with ancilla[55,56) checks ancilla[56,62) -> c[6,12) commuting=proved\n  extract LogicDataMerged1[0][0] rounds=3 using ancilla[62,110) -> syndrome[48,96)\n  decode rounds=3 syndrome[48,96)\n  decode rounds=3 c[6,12)\n  Z[LogicData[1][0]] Z[LogicData[2][0]] = split LogicDataMerged1\n  frame on c[10,12) X[LogicData[2][0]]\n\nresource { merges: 2, extracts: 2, decodes: 4, allocs: 4, magic: 0, frames: 2, ppmrots: 0, log_meas: 0, calls: 0, loops: 0, guards: 0, preps: 0 }\n"

end FormalRV.CompilerExportTests.TwoAdaptiveUnits

namespace FormalRV.CompilerExportTests.TwoAdaptiveUnits

open FormalRV.QParamQEC.Syntax
open FormalRV.QParamPPM
open FormalRV.Compile.TranslationValidation

private def firstMeasurement : QParamPPMAST → List PFactorS
  | .meas q _ => [⟨q, .z, .q⟩]
  | .measP fs _ => fs
  | .app a b => match firstMeasurement a with
      | [] => firstMeasurement b
      | fs => fs
  | _ => []

private def checkLocal (src : QParamPPMAST) (prog : Prog) (e : Environment) : Bool :=
  match target.codes with
  | [] => false
  | code :: _ => checkMeasurement code target.mergedDecls e (firstMeasurement src)
      (prog.spine.take 8 |>.foldr Prog.seq .skip)

private def checkBodyLocal (offset : Nat := 0) (e : Environment := {}) : Bool :=
  match source.progBody with
  | none => false
  | some src => checkLocal src (target.body.spine.drop offset |>.foldr Prog.seq .skip) e

private def checkOutcomeSelector : Bool :=
  match readPrefix target.body.spine with
  | some (p, [.stmt (.condFrame [s] _)]) => p.checkSelector {} s
  | _ => false

private def checkSecondWithHistory : Bool :=
  match target.codes, readPrefix target.body.spine with
  | code :: _, some (first, rest) =>
    match readPrefix rest with
    | some (second, _) =>
      let e : Environment := {
        usedAncilla := [first.allocatedData.at {}, first.allocatedChecks.at {}] ++
          first.extraction.eanc.toList.map (fun b ↦ b.at {})
        usedRecord := [first.merged.mout.at {}]
        usedSyndrome := [first.extraction.edst.at {}] }
      second.check code target.mergedDecls e
    | _ => false
  | _, _ => false

theorem local_check : checkBodyLocal = true := by decide
#verify_clean local_check

theorem complete_traversal_check :
  FormalRV.Compile.ValidationTraversal.checkFile source target {} = true := by decide
#verify_clean complete_traversal_check



open FormalRV.Compile.ValidatedSequence

private def sequenceCode : CodeBlock := target.codes.get ⟨0, by decide⟩
private def sequenceSource : QParamPPMAST := source.progBody.getD .nop
private def sequenceSegments : List Segment := [0, 1].map fun i ↦ {
  source := (FormalRV.Compile.ValidatedAdaptive.sourceSpine sequenceSource).drop (i * 2)
    |>.take 2 |>.foldr QParamPPMAST.app .nop
  target := target.body.spine.drop (i * 9) |>.take 9 |>.foldr Prog.seq .skip }
theorem sequence_check :
  check sequenceCode target.mergedDecls {} sequenceSource target.body sequenceSegments = true := by decide
#verify_clean sequence_check

theorem missing_segment_rejected :
    check sequenceCode target.mergedDecls {} sequenceSource target.body
      (sequenceSegments.take 1) = false := by decide

theorem duplicated_segment_rejected :
    check sequenceCode target.mergedDecls {} sequenceSource target.body
      (sequenceSegments ++ sequenceSegments) = false := by decide

theorem sequence_quantum_and_records_correct {d : Type*} [Fintype d] [DecidableEq d]
    (model : OperatorModel d)
    (s : FormalRV.QParamPPM.Instrument.State (Matrix d d ℂ)) (outcomes : List Bool)
    (hready : Ready model sequenceCode {} sequenceSegments s) :
    denoteTarget model sequenceCode {} target.body sequenceSegments s outcomes =
      denoteSource model sequenceCode {} sequenceSource
        (sequenceSegments.map Segment.source) s outcomes := by
  exact checked_sequence_correct model sequenceCode target.mergedDecls {} sequenceSource
    target.body sequenceSegments s outcomes sequence_check hready

theorem sequence_correct_from_initial_codespace {d : Type*} [Fintype d] [DecidableEq d]
    (model : OperatorModel d) (checks : List (Matrix d d ℂ))
    (s : FormalRV.QParamPPM.Instrument.State (Matrix d d ℂ)) (outcomes : List Bool)
    (hlaws : ∀ part ∈ sequenceSegments, OperatorLaws model sequenceCode {} checks part)
    (hs : FormalRV.QParamPPM.Instrument.CodeSpace checks s) :
    denoteTarget model sequenceCode {} target.body sequenceSegments s outcomes =
      denoteSource model sequenceCode {} sequenceSource
        (sequenceSegments.map Segment.source) s outcomes := by
  exact checked_sequence_correct_of_codespace model sequenceCode target.mergedDecls {}
    sequenceSource target.body sequenceSegments checks s outcomes sequence_check hlaws hs

#verify_clean missing_segment_rejected
#verify_clean duplicated_segment_rejected
#verify_clean sequence_quantum_and_records_correct
#verify_clean sequence_correct_from_initial_codespace

end FormalRV.CompilerExportTests.TwoAdaptiveUnits


/-!
# Compiler artifact `FormalRV.CompilerExportTests.TwoCalls`

Generated from the actual OCaml source and target ASTs.
No compilation rule is replayed here, and loops and calls are not expanded.
The exporter, the source parser and the association of raw text with tree are trusted
boundaries.
-/

namespace FormalRV.CompilerExportTests.TwoCalls

def source : FormalRV.QParamQEC.Syntax.SourceFile :=
  { params := [], gadgets := [{ name := "jointZZ", params := ["a", "b"], body := (.measP [{ qubit := (.var "a"), kind := .z, reg := .q }, { qubit := (.var "b"), kind := .z, reg := .q }] { idx := (.lit 0), reg := .c }) }], progQubits := (some (.lit 3)), progBits := (some (.lit 1)), progBody := (some (.app (.call "jointZZ" [(.lit 0), (.lit 1)] (.gen (.var "#i"))) (.app (.call "jointZZ" [(.lit 1), (.lit 2)] (.gen (.var "#i"))) (.cond { idx := (.lit 0), reg := .c } (.frameP [{ qubit := (.lit 2), kind := .x, reg := .q }]))))), codeDecl := (some ("surface", 3)), witnessDecl := none, codes := [] }

def target : FormalRV.QParamQEC.Syntax.File :=
  { params := [], witness := [], codes := [{ name := "Surface", n := 9, k := 1, d := 3, stabs := [(.uniform .x [1, 2]), (.uniform .x [0, 1, 3, 4]), (.uniform .x [4, 5, 7, 8]), (.uniform .x [6, 7]), (.uniform .z [0, 3]), (.uniform .z [1, 2, 4, 5]), (.uniform .z [3, 4, 6, 7]), (.uniform .z [5, 8])], logX := [(.uniform .x [0, 3, 6])], logZ := [(.uniform .z [0, 1, 2])] }], mergedDecls := [("merged2", "Surface", 2)], gadgets := [{ gname := "jointZZ", gformals := [(.idx "a"), (.idx "b"), (.idx "rv_database"), (.idx "rv_ancillabase"), (.idx "rv_logicalancillabase"), (.idx "rv_synbase"), (.idx "rv_recbase"), (.fam "Surface" (.lit 3) "LogicData"), (.fam "Surface" (.lit 0) "LogicalAncilla")], gbody := (.seq (.seq (.seq (.stmt (.alloc .phys { lo := (.lit 0), hi := (.lit 1) })) (.stmt (.prepPlus { lo := (.lit 0), hi := (.lit 1) }))) (.stmt (.alloc .phys { lo := (.lit 1), hi := (.lit 7) }))) (.seq (.seq (.seq (.seq (.stmt (.mergeOp [{ lfam := "LogicData", patch := (.add (.var "rv_database") (.var "a")), logical := (.lit 0), lkind := .z, boundDepth := 0 }, { lfam := "LogicData", patch := (.add (.var "rv_database") (.var "b")), logical := (.lit 0), lkind := .z, boundDepth := 0 }] (some { mty := "merged2", mname := "LogicDataMerged0", manc := { lo := (.lit 0), hi := (.lit 1) }, mcheckAnc := { lo := (.lit 1), hi := (.lit 7) }, mout := { lo := (.lit 0), hi := (.lit 6) }, mcommuting := true }))) (.stmt (.extract (.lit 3) (some { eblk := { fam := "LogicDataMerged0", blk := (.lit 0), log := (.lit 0) }, edst := { lo := (.lit 0), hi := (.mul (.add (.lit 1) (.sub (.lit 1) (.sub (.lit 1) (.add (.sub (.var "b") (.var "a")) (.sub (.var "a") (.var "b")))))) (.lit 24)) }, eblocks := 2, eanc := (some { lo := (.lit 7), hi := (.add (.lit 7) (.mul (.add (.lit 1) (.sub (.lit 1) (.sub (.lit 1) (.add (.sub (.var "b") (.var "a")) (.sub (.var "a") (.var "b")))))) (.lit 24))) }), eparents := (some [{ lfam := "LogicData", patch := (.add (.var "rv_database") (.var "a")), logical := (.lit 0), lkind := .z, boundDepth := 0 }, { lfam := "LogicData", patch := (.add (.var "rv_database") (.var "b")), logical := (.lit 0), lkind := .z, boundDepth := 0 }]) })))) (.stmt (.decode (.lit 3) (some (.cSyn, { lo := (.lit 0), hi := (.mul (.add (.lit 1) (.sub (.lit 1) (.sub (.lit 1) (.add (.sub (.var "b") (.var "a")) (.sub (.var "a") (.var "b")))))) (.lit 24)) }))))) (.stmt (.decode (.lit 3) (some (.cRec, { lo := (.lit 0), hi := (.lit 6) }))))) (.stmt (.split (some { sblk := "LogicDataMerged0", yields := [{ lfam := "LogicData", patch := (.add (.var "rv_database") (.var "a")), logical := (.lit 0), lkind := .z, boundDepth := 0 }, { lfam := "LogicData", patch := (.add (.var "rv_database") (.var "b")), logical := (.lit 0), lkind := .z, boundDepth := 0 }] }))))), gtotals := { tBits := (.lit 48), tAnc := (.lit 55), tQubits := (.lit 2) } }], progFormals := [(.fam "Surface" (.lit 3) "LogicData"), (.fam "Surface" (.lit 0) "LogicalAncilla")], progQ := (some (.lit 3)), progC := (some (.lit 96)), progAnc := (some (.lit 110)), body := (.seq (.call "jointZZ" [(.lit 0), (.lit 1), (.lit 0), (.lit 0), (.lit 0), (.lit 0), (.lit 0), (.var "LogicData"), (.var "LogicalAncilla")]) (.seq (.call "jointZZ" [(.lit 1), (.lit 2), (.lit 0), (.lit 55), (.lit 0), (.lit 48), (.lit 6), (.var "LogicData"), (.var "LogicalAncilla")]) (.stmt (.condFrame [(.bits .cRec { lo := (.lit 10), hi := (.lit 12) } 0)] [{ lfam := "LogicData", patch := (.lit 2), logical := (.lit 0), lkind := .x, boundDepth := 0 }])))), ftotals := { tBits := (.lit 96), tAnc := (.lit 110), tQubits := (.lit 3) } }

def sourceText : Option String :=
  none

def qecText : String :=
  "\ncodes:\n  Surface [[9,1,3]]:\n    stab    X[1]X[2]\n    stab    X[0]X[1]X[3]X[4]\n    stab    X[4]X[5]X[7]X[8]\n    stab    X[6]X[7]\n    stab    Z[0]Z[3]\n    stab    Z[1]Z[2]Z[4]Z[5]\n    stab    Z[3]Z[4]Z[6]Z[7]\n    stab    Z[5]Z[8]\n    logX[0] X[0]X[3]X[6]\n    logZ[0] Z[0]Z[1]Z[2]\n  merged2 = canonical_product base=Surface factors=2 requires=commuting_factors(P) blocks=distinct(family,block) n=sum(n)+1 k=sum(k)-rank(P_mod_base_checks) distance=unclaimed ancillas=1 checks=(base_checks,P*X[a],X[a]) check_signs=decoded_outcomes check_scope=(P*X[a],X[a]) check_prepare=|+> check_read=X split=Z\n\ngadget jointZZ[LogicData: 2, c: 48, ancilla: 55](a, b, rv_database, rv_ancillabase, rv_logicalancillabase, rv_synbase, rv_recbase, Surface[3] LogicData, Surface[0] LogicalAncilla):\n  alloc ancilla[0,1)\n  prepare |+> -> ancilla[0,1)\n  alloc ancilla[1,7)\n  merged2 LogicDataMerged0 = merge Z[LogicData[rv_database + a][0]] Z[LogicData[rv_database + b][0]] with ancilla[0,1) checks ancilla[1,7) -> c[0,6) commuting=proved\n  extract LogicDataMerged0[0][0] rounds=3 using ancilla[7,(1 - (1 - (b - a + (a - b))) + 1)*24 + 7) -> syndrome[0,(1 - (1 - (b - a + (a - b))) + 1)*24)\n  decode rounds=3 syndrome[0,(1 - (1 - (b - a + (a - b))) + 1)*24)\n  decode rounds=3 c[0,6)\n  Z[LogicData[rv_database + a][0]] Z[LogicData[rv_database + b][0]] = split LogicDataMerged0\n\nprogram[LogicData: 3, c: 96, ancilla: 110] (Surface[3] LogicData, Surface[0] LogicalAncilla):\n  jointZZ(0, 1, 0, 0, 0, 0, 0, LogicData, LogicalAncilla)\n  jointZZ(1, 2, 0, 55, 0, 48, 6, LogicData, LogicalAncilla)\n  frame on c[10,12) X[LogicData[2][0]]\n\nresource { merges: 1, extracts: 1, decodes: 2, allocs: 2, magic: 0, frames: 1, ppmrots: 0, log_meas: 0, calls: 2, loops: 0, guards: 0, preps: 0 }\n"

end FormalRV.CompilerExportTests.TwoCalls

namespace FormalRV.CompilerExportTests.TwoCalls

open FormalRV.QParamQEC.Syntax
open FormalRV.QParamPPM
open FormalRV.Compile.TranslationValidation

private def firstMeasurement : QParamPPMAST → List PFactorS
  | .meas q _ => [⟨q, .z, .q⟩]
  | .measP fs _ => fs
  | .app a b => match firstMeasurement a with
      | [] => firstMeasurement b
      | fs => fs
  | _ => []

private def checkLocal (src : QParamPPMAST) (prog : Prog) (e : Environment) : Bool :=
  match target.codes with
  | [] => false
  | code :: _ => checkMeasurement code target.mergedDecls e (firstMeasurement src)
      (prog.spine.take 8 |>.foldr Prog.seq .skip)

private def checkBodyLocal (offset : Nat := 0) (e : Environment := {}) : Bool :=
  match source.progBody with
  | none => false
  | some src => checkLocal src (target.body.spine.drop offset |>.foldr Prog.seq .skip) e

private def checkOutcomeSelector : Bool :=
  match readPrefix target.body.spine with
  | some (p, [.stmt (.condFrame [s] _)]) => p.checkSelector {} s
  | _ => false

private def checkSecondWithHistory : Bool :=
  match target.codes, readPrefix target.body.spine with
  | code :: _, some (first, rest) =>
    match readPrefix rest with
    | some (second, _) =>
      let e : Environment := {
        usedAncilla := [first.allocatedData.at {}, first.allocatedChecks.at {}] ++
          first.extraction.eanc.toList.map (fun b ↦ b.at {})
        usedRecord := [first.merged.mout.at {}]
        usedSyndrome := [first.extraction.edst.at {}] }
      second.check code target.mergedDecls e
    | _ => false
  | _, _ => false

-- Serialization coverage only: the current local measurement checker does not certify this change.

theorem complete_traversal_check :
  FormalRV.Compile.ValidationTraversal.checkFile source target {} = true := by decide
#verify_clean complete_traversal_check



end FormalRV.CompilerExportTests.TwoCalls


/-!
# Compiler artifact `FormalRV.CompilerExportTests.MaterializedReverseCall`

Generated from the actual OCaml source and target ASTs.
No compilation rule is replayed here, and loops and calls are not expanded.
The exporter, the source parser and the association of raw text with tree are trusted
boundaries.
-/

namespace FormalRV.CompilerExportTests.MaterializedReverseCall

def source : FormalRV.QParamQEC.Syntax.SourceFile :=
  { params := [], gadgets := [{ name := "leaf", params := [], body := (.meas (.lit 0) (.lit 0)) }, { name := "!rev!leaf", params := [], body := (.app (.meas (.lit 1) (.lit 2)) (.meas (.lit 2) (.lit 3))) }], progQubits := (some (.lit 3)), progBits := (some (.lit 8)), progBody := (some (.app (.call "!rev!leaf" [] (.gen (.var "#i"))) (.cond { idx := (.lit 3), reg := .c } (.frameP [{ qubit := (.lit 2), kind := .x, reg := .q }])))), codeDecl := (some ("surface", 3)), witnessDecl := none, codes := [] }

def target : FormalRV.QParamQEC.Syntax.File :=
  { params := [], witness := [], codes := [{ name := "Surface", n := 9, k := 1, d := 3, stabs := [(.uniform .x [1, 2]), (.uniform .x [0, 1, 3, 4]), (.uniform .x [4, 5, 7, 8]), (.uniform .x [6, 7]), (.uniform .z [0, 3]), (.uniform .z [1, 2, 4, 5]), (.uniform .z [3, 4, 6, 7]), (.uniform .z [5, 8])], logX := [(.uniform .x [0, 3, 6])], logZ := [(.uniform .z [0, 1, 2])] }], mergedDecls := [("merged1", "Surface", 1)], gadgets := [{ gname := "leaf", gformals := [(.idx "rv_database"), (.idx "rv_ancillabase"), (.idx "rv_logicalancillabase"), (.idx "rv_synbase"), (.idx "rv_recbase"), (.fam "Surface" (.lit 3) "LogicData"), (.fam "Surface" (.lit 0) "LogicalAncilla")], gbody := (.seq (.seq (.seq (.stmt (.alloc .phys { lo := (.lit 0), hi := (.lit 1) })) (.stmt (.prepPlus { lo := (.lit 0), hi := (.lit 1) }))) (.stmt (.alloc .phys { lo := (.lit 1), hi := (.lit 7) }))) (.seq (.seq (.seq (.seq (.stmt (.mergeOp [{ lfam := "LogicData", patch := (.var "rv_database"), logical := (.lit 0), lkind := .z, boundDepth := 0 }] (some { mty := "merged1", mname := "LogicDataMerged0", manc := { lo := (.lit 0), hi := (.lit 1) }, mcheckAnc := { lo := (.lit 1), hi := (.lit 7) }, mout := { lo := (.lit 0), hi := (.lit 6) }, mcommuting := true }))) (.stmt (.extract (.lit 3) (some { eblk := { fam := "LogicDataMerged0", blk := (.lit 0), log := (.lit 0) }, edst := { lo := (.lit 0), hi := (.lit 24) }, eblocks := 1, eanc := (some { lo := (.lit 7), hi := (.lit 31) }), eparents := (some [{ lfam := "LogicData", patch := (.var "rv_database"), logical := (.lit 0), lkind := .z, boundDepth := 0 }]) })))) (.stmt (.decode (.lit 3) (some (.cSyn, { lo := (.lit 0), hi := (.lit 24) }))))) (.stmt (.decode (.lit 3) (some (.cRec, { lo := (.lit 0), hi := (.lit 6) }))))) (.stmt (.split (some { sblk := "LogicDataMerged0", yields := [{ lfam := "LogicData", patch := (.var "rv_database"), logical := (.lit 0), lkind := .z, boundDepth := 0 }] }))))), gtotals := { tBits := (.lit 24), tAnc := (.lit 31), tQubits := (.lit 1) } }, { gname := "!rev!leaf", gformals := [(.idx "rv_database"), (.idx "rv_ancillabase"), (.idx "rv_logicalancillabase"), (.idx "rv_synbase"), (.idx "rv_recbase"), (.fam "Surface" (.lit 3) "LogicData"), (.fam "Surface" (.lit 0) "LogicalAncilla")], gbody := (.seq (.seq (.seq (.seq (.stmt (.alloc .phys { lo := (.lit 0), hi := (.lit 1) })) (.stmt (.prepPlus { lo := (.lit 0), hi := (.lit 1) }))) (.stmt (.alloc .phys { lo := (.lit 1), hi := (.lit 7) }))) (.seq (.seq (.seq (.seq (.stmt (.mergeOp [{ lfam := "LogicData", patch := (.add (.var "rv_database") (.lit 1)), logical := (.lit 0), lkind := .z, boundDepth := 0 }] (some { mty := "merged1", mname := "LogicDataMerged0", manc := { lo := (.lit 0), hi := (.lit 1) }, mcheckAnc := { lo := (.lit 1), hi := (.lit 7) }, mout := { lo := (.lit 0), hi := (.lit 6) }, mcommuting := true }))) (.stmt (.extract (.lit 3) (some { eblk := { fam := "LogicDataMerged0", blk := (.lit 0), log := (.lit 0) }, edst := { lo := (.lit 0), hi := (.lit 24) }, eblocks := 1, eanc := (some { lo := (.lit 7), hi := (.lit 31) }), eparents := (some [{ lfam := "LogicData", patch := (.add (.var "rv_database") (.lit 1)), logical := (.lit 0), lkind := .z, boundDepth := 0 }]) })))) (.stmt (.decode (.lit 3) (some (.cSyn, { lo := (.lit 0), hi := (.lit 24) }))))) (.stmt (.decode (.lit 3) (some (.cRec, { lo := (.lit 0), hi := (.lit 6) }))))) (.stmt (.split (some { sblk := "LogicDataMerged0", yields := [{ lfam := "LogicData", patch := (.add (.var "rv_database") (.lit 1)), logical := (.lit 0), lkind := .z, boundDepth := 0 }] }))))) (.seq (.seq (.seq (.stmt (.alloc .phys { lo := (.lit 31), hi := (.lit 32) })) (.stmt (.prepPlus { lo := (.lit 31), hi := (.lit 32) }))) (.stmt (.alloc .phys { lo := (.lit 32), hi := (.lit 38) }))) (.seq (.seq (.seq (.seq (.stmt (.mergeOp [{ lfam := "LogicData", patch := (.add (.var "rv_database") (.lit 2)), logical := (.lit 0), lkind := .z, boundDepth := 0 }] (some { mty := "merged1", mname := "LogicDataMerged1", manc := { lo := (.lit 31), hi := (.lit 32) }, mcheckAnc := { lo := (.lit 32), hi := (.lit 38) }, mout := { lo := (.lit 6), hi := (.lit 12) }, mcommuting := true }))) (.stmt (.extract (.lit 3) (some { eblk := { fam := "LogicDataMerged1", blk := (.lit 0), log := (.lit 0) }, edst := { lo := (.lit 24), hi := (.lit 48) }, eblocks := 1, eanc := (some { lo := (.lit 38), hi := (.lit 62) }), eparents := (some [{ lfam := "LogicData", patch := (.add (.var "rv_database") (.lit 2)), logical := (.lit 0), lkind := .z, boundDepth := 0 }]) })))) (.stmt (.decode (.lit 3) (some (.cSyn, { lo := (.lit 24), hi := (.lit 48) }))))) (.stmt (.decode (.lit 3) (some (.cRec, { lo := (.lit 6), hi := (.lit 12) }))))) (.stmt (.split (some { sblk := "LogicDataMerged1", yields := [{ lfam := "LogicData", patch := (.add (.var "rv_database") (.lit 2)), logical := (.lit 0), lkind := .z, boundDepth := 0 }] })))))), gtotals := { tBits := (.lit 48), tAnc := (.lit 62), tQubits := (.lit 2) } }], progFormals := [(.fam "Surface" (.lit 3) "LogicData"), (.fam "Surface" (.lit 0) "LogicalAncilla")], progQ := (some (.lit 3)), progC := (some (.lit 48)), progAnc := (some (.lit 62)), body := (.seq (.call "!rev!leaf" [(.lit 0), (.lit 0), (.lit 0), (.lit 0), (.lit 0), (.var "LogicData"), (.var "LogicalAncilla")]) (.stmt (.condFrame [(.bits .cRec { lo := (.lit 10), hi := (.lit 12) } 0)] [{ lfam := "LogicData", patch := (.lit 2), logical := (.lit 0), lkind := .x, boundDepth := 0 }]))), ftotals := { tBits := (.lit 48), tAnc := (.lit 62), tQubits := (.lit 3) } }

def sourceText : Option String :=
  none

def qecText : String :=
  "\ncodes:\n  Surface [[9,1,3]]:\n    stab    X[1]X[2]\n    stab    X[0]X[1]X[3]X[4]\n    stab    X[4]X[5]X[7]X[8]\n    stab    X[6]X[7]\n    stab    Z[0]Z[3]\n    stab    Z[1]Z[2]Z[4]Z[5]\n    stab    Z[3]Z[4]Z[6]Z[7]\n    stab    Z[5]Z[8]\n    logX[0] X[0]X[3]X[6]\n    logZ[0] Z[0]Z[1]Z[2]\n  merged1 = canonical_product base=Surface factors=1 requires=commuting_factors(P) blocks=distinct(family,block) n=sum(n)+1 k=sum(k)-rank(P_mod_base_checks) distance=unclaimed ancillas=1 checks=(base_checks,P*X[a],X[a]) check_signs=decoded_outcomes check_scope=(P*X[a],X[a]) check_prepare=|+> check_read=X split=Z\n\ngadget leaf[LogicData: 1, c: 24, ancilla: 31](rv_database, rv_ancillabase, rv_logicalancillabase, rv_synbase, rv_recbase, Surface[3] LogicData, Surface[0] LogicalAncilla):\n  alloc ancilla[0,1)\n  prepare |+> -> ancilla[0,1)\n  alloc ancilla[1,7)\n  merged1 LogicDataMerged0 = merge Z[LogicData[rv_database][0]] with ancilla[0,1) checks ancilla[1,7) -> c[0,6) commuting=proved\n  extract LogicDataMerged0[0][0] rounds=3 using ancilla[7,31) -> syndrome[0,24)\n  decode rounds=3 syndrome[0,24)\n  decode rounds=3 c[0,6)\n  Z[LogicData[rv_database][0]] = split LogicDataMerged0\n\ngadget !rev!leaf[LogicData: 2, c: 48, ancilla: 62](rv_database, rv_ancillabase, rv_logicalancillabase, rv_synbase, rv_recbase, Surface[3] LogicData, Surface[0] LogicalAncilla):\n  alloc ancilla[0,1)\n  prepare |+> -> ancilla[0,1)\n  alloc ancilla[1,7)\n  merged1 LogicDataMerged0 = merge Z[LogicData[rv_database + 1][0]] with ancilla[0,1) checks ancilla[1,7) -> c[0,6) commuting=proved\n  extract LogicDataMerged0[0][0] rounds=3 using ancilla[7,31) -> syndrome[0,24)\n  decode rounds=3 syndrome[0,24)\n  decode rounds=3 c[0,6)\n  Z[LogicData[rv_database + 1][0]] = split LogicDataMerged0\n  alloc ancilla[31,32)\n  prepare |+> -> ancilla[31,32)\n  alloc ancilla[32,38)\n  merged1 LogicDataMerged1 = merge Z[LogicData[rv_database + 2][0]] with ancilla[31,32) checks ancilla[32,38) -> c[6,12) commuting=proved\n  extract LogicDataMerged1[0][0] rounds=3 using ancilla[38,62) -> syndrome[24,48)\n  decode rounds=3 syndrome[24,48)\n  decode rounds=3 c[6,12)\n  Z[LogicData[rv_database + 2][0]] = split LogicDataMerged1\n\nprogram[LogicData: 3, c: 48, ancilla: 62] (Surface[3] LogicData, Surface[0] LogicalAncilla):\n  uncompute leaf(0, 0, 0, 0, 0, LogicData, LogicalAncilla)\n  frame on c[10,12) X[LogicData[2][0]]\n\nresource { merges: 3, extracts: 3, decodes: 6, allocs: 6, magic: 0, frames: 1, ppmrots: 0, log_meas: 0, calls: 1, loops: 0, guards: 0, preps: 0 }\n"

end FormalRV.CompilerExportTests.MaterializedReverseCall

namespace FormalRV.CompilerExportTests.MaterializedReverseCall

open FormalRV.QParamQEC.Syntax
open FormalRV.QParamPPM
open FormalRV.Compile.TranslationValidation

private def firstMeasurement : QParamPPMAST → List PFactorS
  | .meas q _ => [⟨q, .z, .q⟩]
  | .measP fs _ => fs
  | .app a b => match firstMeasurement a with
      | [] => firstMeasurement b
      | fs => fs
  | _ => []

private def checkLocal (src : QParamPPMAST) (prog : Prog) (e : Environment) : Bool :=
  match target.codes with
  | [] => false
  | code :: _ => checkMeasurement code target.mergedDecls e (firstMeasurement src)
      (prog.spine.take 8 |>.foldr Prog.seq .skip)

private def checkBodyLocal (offset : Nat := 0) (e : Environment := {}) : Bool :=
  match source.progBody with
  | none => false
  | some src => checkLocal src (target.body.spine.drop offset |>.foldr Prog.seq .skip) e

private def checkOutcomeSelector : Bool :=
  match readPrefix target.body.spine with
  | some (p, [.stmt (.condFrame [s] _)]) => p.checkSelector {} s
  | _ => false

private def checkSecondWithHistory : Bool :=
  match target.codes, readPrefix target.body.spine with
  | code :: _, some (first, rest) =>
    match readPrefix rest with
    | some (second, _) =>
      let e : Environment := {
        usedAncilla := [first.allocatedData.at {}, first.allocatedChecks.at {}] ++
          first.extraction.eanc.toList.map (fun b ↦ b.at {})
        usedRecord := [first.merged.mout.at {}]
        usedSyndrome := [first.extraction.edst.at {}] }
      second.check code target.mergedDecls e
    | _ => false
  | _, _ => false

-- Serialization coverage only: the current local measurement checker does not certify this change.

theorem complete_traversal_check :
  FormalRV.Compile.ValidationTraversal.checkFile source target {} = true := by decide
#verify_clean complete_traversal_check



end FormalRV.CompilerExportTests.MaterializedReverseCall


/-!
# Compiler artifact `FormalRV.CompilerExportTests.NestedLoopCall`

Generated from the actual OCaml source and target ASTs.
No compilation rule is replayed here, and loops and calls are not expanded.
The exporter, the source parser and the association of raw text with tree are trusted
boundaries.
-/

namespace FormalRV.CompilerExportTests.NestedLoopCall

def source : FormalRV.QParamQEC.Syntax.SourceFile :=
  { params := ["n", "m"], gadgets := [{ name := "resetWire", params := ["wire", "record"], body := (.app (.meas (.var "wire") (.var "record")) (.cond { idx := (.var "record"), reg := .c } (.frameP [{ qubit := (.var "wire"), kind := .x, reg := .q }]))) }], progQubits := (some (.mul (.var "n") (.var "m"))), progBits := (some (.mul (.var "n") (.var "m"))), progBody := (some (.forRange "i" (.lit 0) (.var "n") (.forRange "j" (.lit 0) (.var "m") (.call "resetWire" [(.add (.mul (.var "m") (.var "i")) (.var "j")), (.add (.mul (.var "m") (.var "i")) (.var "j"))] (.gen (.var "#i")))))), codeDecl := (some ("surface", 3)), witnessDecl := none, codes := [] }

def target : FormalRV.QParamQEC.Syntax.File :=
  { params := ["n", "m"], witness := [], codes := [{ name := "Surface", n := 9, k := 1, d := 3, stabs := [(.uniform .x [1, 2]), (.uniform .x [0, 1, 3, 4]), (.uniform .x [4, 5, 7, 8]), (.uniform .x [6, 7]), (.uniform .z [0, 3]), (.uniform .z [1, 2, 4, 5]), (.uniform .z [3, 4, 6, 7]), (.uniform .z [5, 8])], logX := [(.uniform .x [0, 3, 6])], logZ := [(.uniform .z [0, 1, 2])] }], mergedDecls := [("merged1", "Surface", 1)], gadgets := [{ gname := "resetWire", gformals := [(.idx "wire"), (.idx "record"), (.idx "rv_database"), (.idx "rv_ancillabase"), (.idx "rv_logicalancillabase"), (.idx "rv_synbase"), (.idx "rv_recbase"), (.fam "Surface" (.mul (.var "n") (.var "m")) "LogicData"), (.fam "Surface" (.lit 0) "LogicalAncilla")], gbody := (.seq (.seq (.seq (.seq (.stmt (.alloc .phys { lo := (.lit 0), hi := (.lit 1) })) (.stmt (.prepPlus { lo := (.lit 0), hi := (.lit 1) }))) (.stmt (.alloc .phys { lo := (.lit 1), hi := (.lit 7) }))) (.seq (.seq (.seq (.seq (.stmt (.mergeOp [{ lfam := "LogicData", patch := (.add (.var "rv_database") (.var "wire")), logical := (.lit 0), lkind := .z, boundDepth := 0 }] (some { mty := "merged1", mname := "LogicDataMerged0", manc := { lo := (.lit 0), hi := (.lit 1) }, mcheckAnc := { lo := (.lit 1), hi := (.lit 7) }, mout := { lo := (.lit 0), hi := (.lit 6) }, mcommuting := true }))) (.stmt (.extract (.lit 3) (some { eblk := { fam := "LogicDataMerged0", blk := (.lit 0), log := (.lit 0) }, edst := { lo := (.lit 0), hi := (.lit 24) }, eblocks := 1, eanc := (some { lo := (.lit 7), hi := (.lit 31) }), eparents := (some [{ lfam := "LogicData", patch := (.add (.var "rv_database") (.var "wire")), logical := (.lit 0), lkind := .z, boundDepth := 0 }]) })))) (.stmt (.decode (.lit 3) (some (.cSyn, { lo := (.lit 0), hi := (.lit 24) }))))) (.stmt (.decode (.lit 3) (some (.cRec, { lo := (.lit 0), hi := (.lit 6) }))))) (.stmt (.split (some { sblk := "LogicDataMerged0", yields := [{ lfam := "LogicData", patch := (.add (.var "rv_database") (.var "wire")), logical := (.lit 0), lkind := .z, boundDepth := 0 }] }))))) (.stmt (.condFrame [(.bits .cRec { lo := (.lit 4), hi := (.lit 6) } 0)] [{ lfam := "LogicData", patch := (.add (.var "rv_database") (.var "wire")), logical := (.lit 0), lkind := .x, boundDepth := 0 }]))), gtotals := { tBits := (.lit 24), tAnc := (.lit 31), tQubits := (.lit 1) } }], progFormals := [(.fam "Surface" (.mul (.var "n") (.var "m")) "LogicData"), (.fam "Surface" (.lit 0) "LogicalAncilla")], progQ := (some (.mul (.var "n") (.var "m"))), progC := (some (.add (.mul (.var "n") (.var "m")) (.add (.mul (.var "n") (.mul (.var "m") (.lit 24))) (.mul (.var "n") (.mul (.var "m") (.lit 6)))))), progAnc := (some (.mul (.var "n") (.mul (.var "m") (.lit 31)))), body := (.forRange "i" (.lit 0) (.var "n") (.forRange "j" (.lit 0) (.var "m") (.call "resetWire" [(.add (.mul (.var "m") (.var "i")) (.var "j")), (.add (.mul (.var "m") (.var "i")) (.var "j")), (.lit 0), (.add (.mul (.var "i") (.mul (.var "m") (.lit 31))) (.add (.mul (.var "j") (.lit 31)) (.lit 0))), (.add (.lit 0) (.add (.lit 0) (.lit 0))), (.add (.mul (.var "i") (.mul (.var "m") (.lit 24))) (.add (.mul (.var "j") (.lit 24)) (.lit 0))), (.add (.mul (.var "i") (.mul (.var "m") (.lit 6))) (.add (.mul (.var "j") (.lit 6)) (.lit 0))), (.var "LogicData"), (.var "LogicalAncilla")]))), ftotals := { tBits := (.add (.mul (.var "n") (.mul (.var "m") (.lit 24))) (.mul (.var "n") (.mul (.var "m") (.lit 6)))), tAnc := (.mul (.var "n") (.mul (.var "m") (.lit 31))), tQubits := (.lit 1) } }

def sourceText : Option String :=
  none

def qecText : String :=
  "params  n, m\n\ncodes:\n  Surface [[9,1,3]]:\n    stab    X[1]X[2]\n    stab    X[0]X[1]X[3]X[4]\n    stab    X[4]X[5]X[7]X[8]\n    stab    X[6]X[7]\n    stab    Z[0]Z[3]\n    stab    Z[1]Z[2]Z[4]Z[5]\n    stab    Z[3]Z[4]Z[6]Z[7]\n    stab    Z[5]Z[8]\n    logX[0] X[0]X[3]X[6]\n    logZ[0] Z[0]Z[1]Z[2]\n  merged1 = canonical_product base=Surface factors=1 requires=commuting_factors(P) blocks=distinct(family,block) n=sum(n)+1 k=sum(k)-rank(P_mod_base_checks) distance=unclaimed ancillas=1 checks=(base_checks,P*X[a],X[a]) check_signs=decoded_outcomes check_scope=(P*X[a],X[a]) check_prepare=|+> check_read=X split=Z\n\ngadget resetWire[LogicData: 1, c: 24, ancilla: 31](wire, record, rv_database, rv_ancillabase, rv_logicalancillabase, rv_synbase, rv_recbase, Surface[n*m] LogicData, Surface[0] LogicalAncilla):\n  alloc ancilla[0,1)\n  prepare |+> -> ancilla[0,1)\n  alloc ancilla[1,7)\n  merged1 LogicDataMerged0 = merge Z[LogicData[rv_database + wire][0]] with ancilla[0,1) checks ancilla[1,7) -> c[0,6) commuting=proved\n  extract LogicDataMerged0[0][0] rounds=3 using ancilla[7,31) -> syndrome[0,24)\n  decode rounds=3 syndrome[0,24)\n  decode rounds=3 c[0,6)\n  Z[LogicData[rv_database + wire][0]] = split LogicDataMerged0\n  frame on c[4,6) X[LogicData[rv_database + wire][0]]\n\nprogram[LogicData: n*m, c: n*m + n*(m*24) + n*(m*6), ancilla: n*(m*31)] (Surface[n*m] LogicData, Surface[0] LogicalAncilla):\n  for 0 <= i < n:\n    for 0 <= j < m:\n      resetWire(m*i + j, m*i + j, 0, i*(m*31) + j*31, 0, i*(m*24) + j*24, i*(m*6) + j*6, LogicData, LogicalAncilla)\n\nresource { merges: 1, extracts: 1, decodes: 2, allocs: 2, magic: 0, frames: 1, ppmrots: 0, log_meas: 0, calls: 1, loops: 2, guards: 0, preps: 0 }\n"

end FormalRV.CompilerExportTests.NestedLoopCall

namespace FormalRV.CompilerExportTests.NestedLoopCall

open FormalRV.QParamQEC.Syntax
open FormalRV.QParamPPM
open FormalRV.Compile.TranslationValidation

private def firstMeasurement : QParamPPMAST → List PFactorS
  | .meas q _ => [⟨q, .z, .q⟩]
  | .measP fs _ => fs
  | .app a b => match firstMeasurement a with
      | [] => firstMeasurement b
      | fs => fs
  | _ => []

private def checkLocal (src : QParamPPMAST) (prog : Prog) (e : Environment) : Bool :=
  match target.codes with
  | [] => false
  | code :: _ => checkMeasurement code target.mergedDecls e (firstMeasurement src)
      (prog.spine.take 8 |>.foldr Prog.seq .skip)

private def checkBodyLocal (offset : Nat := 0) (e : Environment := {}) : Bool :=
  match source.progBody with
  | none => false
  | some src => checkLocal src (target.body.spine.drop offset |>.foldr Prog.seq .skip) e

private def checkOutcomeSelector : Bool :=
  match readPrefix target.body.spine with
  | some (p, [.stmt (.condFrame [s] _)]) => p.checkSelector {} s
  | _ => false

private def checkSecondWithHistory : Bool :=
  match target.codes, readPrefix target.body.spine with
  | code :: _, some (first, rest) =>
    match readPrefix rest with
    | some (second, _) =>
      let e : Environment := {
        usedAncilla := [first.allocatedData.at {}, first.allocatedChecks.at {}] ++
          first.extraction.eanc.toList.map (fun b ↦ b.at {})
        usedRecord := [first.merged.mout.at {}]
        usedSyndrome := [first.extraction.edst.at {}] }
      second.check code target.mergedDecls e
    | _ => false
  | _, _ => false

-- Serialization coverage only: the current local measurement checker does not certify this change.

theorem complete_traversal_check :
  FormalRV.Compile.ValidationTraversal.checkFile source target { vars := [("n", 2), ("m", 2)] } = true := by decide
#verify_clean complete_traversal_check
theorem missing_inner_loop_parameter_rejected :
  FormalRV.Compile.ValidationTraversal.checkFile source target { vars := [("n", 2)] } = false := by decide
#verify_clean missing_inner_loop_parameter_rejected



end FormalRV.CompilerExportTests.NestedLoopCall


/-!
# Compiler artifact `FormalRV.CompilerExportTests.SourceRegisters`

Generated from the actual OCaml source and target ASTs.
No compilation rule is replayed here, and loops and calls are not expanded.
The exporter, the source parser and the association of raw text with tree are trusted
boundaries.
-/

namespace FormalRV.CompilerExportTests.SourceRegisters

def source : FormalRV.QParamQEC.Syntax.SourceFile :=
  { params := [], gadgets := [{ name := "writeC", params := [], body := (.meas (.lit 0) (.lit 0)) }], progQubits := (some (.lit 3)), progBits := (some (.lit 8)), progBody := (some (.app (.meas (.lit 1) (.lit 0)) (.app (.measP [{ qubit := (.lit 1), kind := .z, reg := .q }] { idx := (.lit 0), reg := .m }) (.app (.call "writeC" [] (.gen (.var "#i"))) (.app (.cond { idx := (.lit 0), reg := .c } (.frameP [{ qubit := (.lit 0), kind := .x, reg := .q }])) (.cond { idx := (.lit 0), reg := .m } (.frameP [{ qubit := (.lit 1), kind := .x, reg := .q }]))))))), codeDecl := (some ("surface", 3)), witnessDecl := none, codes := [] }

def target : FormalRV.QParamQEC.Syntax.File :=
  { params := [], witness := [], codes := [{ name := "Surface", n := 9, k := 1, d := 3, stabs := [(.uniform .x [1, 2]), (.uniform .x [0, 1, 3, 4]), (.uniform .x [4, 5, 7, 8]), (.uniform .x [6, 7]), (.uniform .z [0, 3]), (.uniform .z [1, 2, 4, 5]), (.uniform .z [3, 4, 6, 7]), (.uniform .z [5, 8])], logX := [(.uniform .x [0, 3, 6])], logZ := [(.uniform .z [0, 1, 2])] }], mergedDecls := [("merged1", "Surface", 1)], gadgets := [{ gname := "writeC", gformals := [(.idx "rv_database"), (.idx "rv_ancillabase"), (.idx "rv_logicalancillabase"), (.idx "rv_synbase"), (.idx "rv_recbase"), (.fam "Surface" (.lit 3) "LogicData"), (.fam "Surface" (.lit 0) "LogicalAncilla")], gbody := (.seq (.seq (.seq (.stmt (.alloc .phys { lo := (.lit 0), hi := (.lit 1) })) (.stmt (.prepPlus { lo := (.lit 0), hi := (.lit 1) }))) (.stmt (.alloc .phys { lo := (.lit 1), hi := (.lit 7) }))) (.seq (.seq (.seq (.seq (.stmt (.mergeOp [{ lfam := "LogicData", patch := (.var "rv_database"), logical := (.lit 0), lkind := .z, boundDepth := 0 }] (some { mty := "merged1", mname := "LogicDataMerged0", manc := { lo := (.lit 0), hi := (.lit 1) }, mcheckAnc := { lo := (.lit 1), hi := (.lit 7) }, mout := { lo := (.lit 0), hi := (.lit 6) }, mcommuting := true }))) (.stmt (.extract (.lit 3) (some { eblk := { fam := "LogicDataMerged0", blk := (.lit 0), log := (.lit 0) }, edst := { lo := (.lit 0), hi := (.lit 24) }, eblocks := 1, eanc := (some { lo := (.lit 7), hi := (.lit 31) }), eparents := (some [{ lfam := "LogicData", patch := (.var "rv_database"), logical := (.lit 0), lkind := .z, boundDepth := 0 }]) })))) (.stmt (.decode (.lit 3) (some (.cSyn, { lo := (.lit 0), hi := (.lit 24) }))))) (.stmt (.decode (.lit 3) (some (.cRec, { lo := (.lit 0), hi := (.lit 6) }))))) (.stmt (.split (some { sblk := "LogicDataMerged0", yields := [{ lfam := "LogicData", patch := (.var "rv_database"), logical := (.lit 0), lkind := .z, boundDepth := 0 }] }))))), gtotals := { tBits := (.lit 24), tAnc := (.lit 31), tQubits := (.lit 1) } }], progFormals := [(.fam "Surface" (.lit 3) "LogicData"), (.fam "Surface" (.lit 0) "LogicalAncilla")], progQ := (some (.lit 3)), progC := (some (.lit 72)), progAnc := (some (.lit 93)), body := (.seq (.seq (.seq (.seq (.stmt (.alloc .phys { lo := (.lit 0), hi := (.lit 1) })) (.stmt (.prepPlus { lo := (.lit 0), hi := (.lit 1) }))) (.stmt (.alloc .phys { lo := (.lit 1), hi := (.lit 7) }))) (.seq (.seq (.seq (.seq (.stmt (.mergeOp [{ lfam := "LogicData", patch := (.lit 1), logical := (.lit 0), lkind := .z, boundDepth := 0 }] (some { mty := "merged1", mname := "LogicDataMerged0", manc := { lo := (.lit 0), hi := (.lit 1) }, mcheckAnc := { lo := (.lit 1), hi := (.lit 7) }, mout := { lo := (.lit 0), hi := (.lit 6) }, mcommuting := true }))) (.stmt (.extract (.lit 3) (some { eblk := { fam := "LogicDataMerged0", blk := (.lit 0), log := (.lit 0) }, edst := { lo := (.lit 0), hi := (.lit 24) }, eblocks := 1, eanc := (some { lo := (.lit 7), hi := (.lit 31) }), eparents := (some [{ lfam := "LogicData", patch := (.lit 1), logical := (.lit 0), lkind := .z, boundDepth := 0 }]) })))) (.stmt (.decode (.lit 3) (some (.cSyn, { lo := (.lit 0), hi := (.lit 24) }))))) (.stmt (.decode (.lit 3) (some (.cRec, { lo := (.lit 0), hi := (.lit 6) }))))) (.stmt (.split (some { sblk := "LogicDataMerged0", yields := [{ lfam := "LogicData", patch := (.lit 1), logical := (.lit 0), lkind := .z, boundDepth := 0 }] }))))) (.seq (.seq (.seq (.seq (.stmt (.alloc .phys { lo := (.lit 31), hi := (.lit 32) })) (.stmt (.prepPlus { lo := (.lit 31), hi := (.lit 32) }))) (.stmt (.alloc .phys { lo := (.lit 32), hi := (.lit 38) }))) (.seq (.seq (.seq (.seq (.stmt (.mergeOp [{ lfam := "LogicData", patch := (.lit 1), logical := (.lit 0), lkind := .z, boundDepth := 0 }] (some { mty := "merged1", mname := "LogicDataMerged1", manc := { lo := (.lit 31), hi := (.lit 32) }, mcheckAnc := { lo := (.lit 32), hi := (.lit 38) }, mout := { lo := (.lit 6), hi := (.lit 12) }, mcommuting := true }))) (.stmt (.extract (.lit 3) (some { eblk := { fam := "LogicDataMerged1", blk := (.lit 0), log := (.lit 0) }, edst := { lo := (.lit 24), hi := (.lit 48) }, eblocks := 1, eanc := (some { lo := (.lit 38), hi := (.lit 62) }), eparents := (some [{ lfam := "LogicData", patch := (.lit 1), logical := (.lit 0), lkind := .z, boundDepth := 0 }]) })))) (.stmt (.decode (.lit 3) (some (.cSyn, { lo := (.lit 24), hi := (.lit 48) }))))) (.stmt (.decode (.lit 3) (some (.cRec, { lo := (.lit 6), hi := (.lit 12) }))))) (.stmt (.split (some { sblk := "LogicDataMerged1", yields := [{ lfam := "LogicData", patch := (.lit 1), logical := (.lit 0), lkind := .z, boundDepth := 0 }] }))))) (.seq (.call "writeC" [(.lit 0), (.lit 62), (.lit 0), (.lit 48), (.lit 12), (.var "LogicData"), (.var "LogicalAncilla")]) (.seq (.stmt (.condFrame [(.bits .cRec { lo := (.lit 16), hi := (.lit 18) } 0)] [{ lfam := "LogicData", patch := (.lit 0), logical := (.lit 0), lkind := .x, boundDepth := 0 }])) (.stmt (.condFrame [(.bits .cRec { lo := (.lit 10), hi := (.lit 12) } 0)] [{ lfam := "LogicData", patch := (.lit 1), logical := (.lit 0), lkind := .x, boundDepth := 0 }])))))), ftotals := { tBits := (.lit 72), tAnc := (.lit 93), tQubits := (.lit 3) } }

def sourceText : Option String :=
  none

def qecText : String :=
  "\ncodes:\n  Surface [[9,1,3]]:\n    stab    X[1]X[2]\n    stab    X[0]X[1]X[3]X[4]\n    stab    X[4]X[5]X[7]X[8]\n    stab    X[6]X[7]\n    stab    Z[0]Z[3]\n    stab    Z[1]Z[2]Z[4]Z[5]\n    stab    Z[3]Z[4]Z[6]Z[7]\n    stab    Z[5]Z[8]\n    logX[0] X[0]X[3]X[6]\n    logZ[0] Z[0]Z[1]Z[2]\n  merged1 = canonical_product base=Surface factors=1 requires=commuting_factors(P) blocks=distinct(family,block) n=sum(n)+1 k=sum(k)-rank(P_mod_base_checks) distance=unclaimed ancillas=1 checks=(base_checks,P*X[a],X[a]) check_signs=decoded_outcomes check_scope=(P*X[a],X[a]) check_prepare=|+> check_read=X split=Z\n\ngadget writeC[LogicData: 1, c: 24, ancilla: 31](rv_database, rv_ancillabase, rv_logicalancillabase, rv_synbase, rv_recbase, Surface[3] LogicData, Surface[0] LogicalAncilla):\n  alloc ancilla[0,1)\n  prepare |+> -> ancilla[0,1)\n  alloc ancilla[1,7)\n  merged1 LogicDataMerged0 = merge Z[LogicData[rv_database][0]] with ancilla[0,1) checks ancilla[1,7) -> c[0,6) commuting=proved\n  extract LogicDataMerged0[0][0] rounds=3 using ancilla[7,31) -> syndrome[0,24)\n  decode rounds=3 syndrome[0,24)\n  decode rounds=3 c[0,6)\n  Z[LogicData[rv_database][0]] = split LogicDataMerged0\n\nprogram[LogicData: 3, c: 72, ancilla: 93] (Surface[3] LogicData, Surface[0] LogicalAncilla):\n  alloc ancilla[0,1)\n  prepare |+> -> ancilla[0,1)\n  alloc ancilla[1,7)\n  merged1 LogicDataMerged0 = merge Z[LogicData[1][0]] with ancilla[0,1) checks ancilla[1,7) -> c[0,6) commuting=proved\n  extract LogicDataMerged0[0][0] rounds=3 using ancilla[7,31) -> syndrome[0,24)\n  decode rounds=3 syndrome[0,24)\n  decode rounds=3 c[0,6)\n  Z[LogicData[1][0]] = split LogicDataMerged0\n  alloc ancilla[31,32)\n  prepare |+> -> ancilla[31,32)\n  alloc ancilla[32,38)\n  merged1 LogicDataMerged1 = merge Z[LogicData[1][0]] with ancilla[31,32) checks ancilla[32,38) -> c[6,12) commuting=proved\n  extract LogicDataMerged1[0][0] rounds=3 using ancilla[38,62) -> syndrome[24,48)\n  decode rounds=3 syndrome[24,48)\n  decode rounds=3 c[6,12)\n  Z[LogicData[1][0]] = split LogicDataMerged1\n  writeC(0, 62, 0, 48, 12, LogicData, LogicalAncilla)\n  frame on c[16,18) X[LogicData[0][0]]\n  frame on c[10,12) X[LogicData[1][0]]\n\nresource { merges: 3, extracts: 3, decodes: 6, allocs: 6, magic: 0, frames: 2, ppmrots: 0, log_meas: 0, calls: 1, loops: 0, guards: 0, preps: 0 }\n"

end FormalRV.CompilerExportTests.SourceRegisters

namespace FormalRV.CompilerExportTests.SourceRegisters

open FormalRV.QParamQEC.Syntax
open FormalRV.QParamPPM
open FormalRV.Compile.TranslationValidation

private def firstMeasurement : QParamPPMAST → List PFactorS
  | .meas q _ => [⟨q, .z, .q⟩]
  | .measP fs _ => fs
  | .app a b => match firstMeasurement a with
      | [] => firstMeasurement b
      | fs => fs
  | _ => []

private def checkLocal (src : QParamPPMAST) (prog : Prog) (e : Environment) : Bool :=
  match target.codes with
  | [] => false
  | code :: _ => checkMeasurement code target.mergedDecls e (firstMeasurement src)
      (prog.spine.take 8 |>.foldr Prog.seq .skip)

private def checkBodyLocal (offset : Nat := 0) (e : Environment := {}) : Bool :=
  match source.progBody with
  | none => false
  | some src => checkLocal src (target.body.spine.drop offset |>.foldr Prog.seq .skip) e

private def checkOutcomeSelector : Bool :=
  match readPrefix target.body.spine with
  | some (p, [.stmt (.condFrame [s] _)]) => p.checkSelector {} s
  | _ => false

private def checkSecondWithHistory : Bool :=
  match target.codes, readPrefix target.body.spine with
  | code :: _, some (first, rest) =>
    match readPrefix rest with
    | some (second, _) =>
      let e : Environment := {
        usedAncilla := [first.allocatedData.at {}, first.allocatedChecks.at {}] ++
          first.extraction.eanc.toList.map (fun b ↦ b.at {})
        usedRecord := [first.merged.mout.at {}]
        usedSyndrome := [first.extraction.edst.at {}] }
      second.check code target.mergedDecls e
    | _ => false
  | _, _ => false

theorem local_check : checkBodyLocal = true := by decide
#verify_clean local_check

theorem complete_traversal_check :
  FormalRV.Compile.ValidationTraversal.checkFile source target {} = true := by decide
#verify_clean complete_traversal_check



end FormalRV.CompilerExportTests.SourceRegisters


/-!
# Compiler artifact `FormalRV.CompilerExportTests.TInjection`

Generated from the actual OCaml source and target ASTs.
No compilation rule is replayed here, and loops and calls are not expanded.
The exporter, the source parser and the association of raw text with tree are trusted
boundaries.
-/

namespace FormalRV.CompilerExportTests.TInjection

def source : FormalRV.QParamQEC.Syntax.SourceFile :=
  { params := [], gadgets := [], progQubits := (some (.lit 3)), progBits := (some (.lit 8)), progBody := (some (.app (.prepMagic .tState (.lit 0)) (.app (.measP [{ qubit := (.lit 0), kind := .z, reg := .q }, { qubit := (.lit 0), kind := .z, reg := .anc }] { idx := (.lit 0), reg := .m }) (.app (.measP [{ qubit := (.lit 0), kind := .x, reg := .anc }] { idx := (.lit 1), reg := .m }) (.app (.cond { idx := (.lit 1), reg := .m } (.frameP [{ qubit := (.lit 0), kind := .z, reg := .q }])) (.cond { idx := (.lit 0), reg := .m } (.app (.prepMagic .yState (.lit 1)) (.app (.measP [{ qubit := (.lit 0), kind := .z, reg := .q }, { qubit := (.lit 1), kind := .z, reg := .anc }] { idx := (.lit 2), reg := .m }) (.app (.measP [{ qubit := (.lit 1), kind := .x, reg := .anc }] { idx := (.lit 3), reg := .m }) (.app (.cond { idx := (.lit 2), reg := .m } (.frameP [{ qubit := (.lit 0), kind := .z, reg := .q }])) (.cond { idx := (.lit 3), reg := .m } (.frameP [{ qubit := (.lit 0), kind := .z, reg := .q }])))))))))))), codeDecl := (some ("surface", 3)), witnessDecl := none, codes := [] }

def target : FormalRV.QParamQEC.Syntax.File :=
  { params := [], witness := [], codes := [{ name := "Surface", n := 9, k := 1, d := 3, stabs := [(.uniform .x [1, 2]), (.uniform .x [0, 1, 3, 4]), (.uniform .x [4, 5, 7, 8]), (.uniform .x [6, 7]), (.uniform .z [0, 3]), (.uniform .z [1, 2, 4, 5]), (.uniform .z [3, 4, 6, 7]), (.uniform .z [5, 8])], logX := [(.uniform .x [0, 3, 6])], logZ := [(.uniform .z [0, 1, 2])] }], mergedDecls := [("merged1", "Surface", 1), ("merged2", "Surface", 2)], gadgets := [], progFormals := [(.fam "Surface" (.lit 3) "LogicData"), (.fam "Surface" (.lit 2) "LogicalAncilla")], progQ := (some (.lit 3)), progC := (some (.lit 144)), progAnc := (some (.lit 172)), body := (.seq (.seq (.stmt (.alloc .logical { lo := (.lit 0), hi := (.lit 1) })) (.stmt (.magic .tState (.lit 1) (some { lo := (.lit 0), hi := (.lit 1) })))) (.seq (.seq (.seq (.seq (.stmt (.alloc .phys { lo := (.lit 0), hi := (.lit 1) })) (.stmt (.prepPlus { lo := (.lit 0), hi := (.lit 1) }))) (.stmt (.alloc .phys { lo := (.lit 1), hi := (.lit 7) }))) (.seq (.seq (.seq (.seq (.stmt (.mergeOp [{ lfam := "LogicData", patch := (.lit 0), logical := (.lit 0), lkind := .z, boundDepth := 0 }, { lfam := "LogicalAncilla", patch := (.lit 0), logical := (.lit 0), lkind := .z, boundDepth := 0 }] (some { mty := "merged2", mname := "LogicDataMerged0", manc := { lo := (.lit 0), hi := (.lit 1) }, mcheckAnc := { lo := (.lit 1), hi := (.lit 7) }, mout := { lo := (.lit 0), hi := (.lit 6) }, mcommuting := true }))) (.stmt (.extract (.lit 3) (some { eblk := { fam := "LogicDataMerged0", blk := (.lit 0), log := (.lit 0) }, edst := { lo := (.lit 0), hi := (.lit 48) }, eblocks := 2, eanc := (some { lo := (.lit 7), hi := (.lit 55) }), eparents := (some [{ lfam := "LogicData", patch := (.lit 0), logical := (.lit 0), lkind := .z, boundDepth := 0 }, { lfam := "LogicalAncilla", patch := (.lit 0), logical := (.lit 0), lkind := .z, boundDepth := 0 }]) })))) (.stmt (.decode (.lit 3) (some (.cSyn, { lo := (.lit 0), hi := (.lit 48) }))))) (.stmt (.decode (.lit 3) (some (.cRec, { lo := (.lit 0), hi := (.lit 6) }))))) (.stmt (.split (some { sblk := "LogicDataMerged0", yields := [{ lfam := "LogicData", patch := (.lit 0), logical := (.lit 0), lkind := .z, boundDepth := 0 }, { lfam := "LogicalAncilla", patch := (.lit 0), logical := (.lit 0), lkind := .z, boundDepth := 0 }] }))))) (.seq (.seq (.seq (.seq (.stmt (.alloc .phys { lo := (.lit 55), hi := (.lit 56) })) (.stmt (.prepPlus { lo := (.lit 55), hi := (.lit 56) }))) (.stmt (.alloc .phys { lo := (.lit 56), hi := (.lit 62) }))) (.seq (.seq (.seq (.seq (.stmt (.mergeOp [{ lfam := "LogicalAncilla", patch := (.lit 0), logical := (.lit 0), lkind := .x, boundDepth := 0 }] (some { mty := "merged1", mname := "LogicDataMerged1", manc := { lo := (.lit 55), hi := (.lit 56) }, mcheckAnc := { lo := (.lit 56), hi := (.lit 62) }, mout := { lo := (.lit 6), hi := (.lit 12) }, mcommuting := true }))) (.stmt (.extract (.lit 3) (some { eblk := { fam := "LogicDataMerged1", blk := (.lit 0), log := (.lit 0) }, edst := { lo := (.lit 48), hi := (.lit 72) }, eblocks := 1, eanc := (some { lo := (.lit 62), hi := (.lit 86) }), eparents := (some [{ lfam := "LogicalAncilla", patch := (.lit 0), logical := (.lit 0), lkind := .x, boundDepth := 0 }]) })))) (.stmt (.decode (.lit 3) (some (.cSyn, { lo := (.lit 48), hi := (.lit 72) }))))) (.stmt (.decode (.lit 3) (some (.cRec, { lo := (.lit 6), hi := (.lit 12) }))))) (.stmt (.split (some { sblk := "LogicDataMerged1", yields := [{ lfam := "LogicalAncilla", patch := (.lit 0), logical := (.lit 0), lkind := .x, boundDepth := 0 }] }))))) (.seq (.stmt (.condFrame [(.bits .cRec { lo := (.lit 10), hi := (.lit 12) } 0)] [{ lfam := "LogicData", patch := (.lit 0), logical := (.lit 0), lkind := .z, boundDepth := 0 }])) (.guard [(.bits .cRec { lo := (.lit 4), hi := (.lit 6) } 0)] (.seq (.seq (.stmt (.alloc .logical { lo := (.lit 1), hi := (.lit 2) })) (.stmt (.prepState .yPlus { lo := (.lit 1), hi := (.lit 2) }))) (.seq (.seq (.seq (.seq (.stmt (.alloc .phys { lo := (.lit 86), hi := (.lit 87) })) (.stmt (.prepPlus { lo := (.lit 86), hi := (.lit 87) }))) (.stmt (.alloc .phys { lo := (.lit 87), hi := (.lit 93) }))) (.seq (.seq (.seq (.seq (.stmt (.mergeOp [{ lfam := "LogicData", patch := (.lit 0), logical := (.lit 0), lkind := .z, boundDepth := 0 }, { lfam := "LogicalAncilla", patch := (.lit 1), logical := (.lit 0), lkind := .z, boundDepth := 0 }] (some { mty := "merged2", mname := "LogicDataMerged2", manc := { lo := (.lit 86), hi := (.lit 87) }, mcheckAnc := { lo := (.lit 87), hi := (.lit 93) }, mout := { lo := (.lit 12), hi := (.lit 18) }, mcommuting := true }))) (.stmt (.extract (.lit 3) (some { eblk := { fam := "LogicDataMerged2", blk := (.lit 0), log := (.lit 0) }, edst := { lo := (.lit 72), hi := (.lit 120) }, eblocks := 2, eanc := (some { lo := (.lit 93), hi := (.lit 141) }), eparents := (some [{ lfam := "LogicData", patch := (.lit 0), logical := (.lit 0), lkind := .z, boundDepth := 0 }, { lfam := "LogicalAncilla", patch := (.lit 1), logical := (.lit 0), lkind := .z, boundDepth := 0 }]) })))) (.stmt (.decode (.lit 3) (some (.cSyn, { lo := (.lit 72), hi := (.lit 120) }))))) (.stmt (.decode (.lit 3) (some (.cRec, { lo := (.lit 12), hi := (.lit 18) }))))) (.stmt (.split (some { sblk := "LogicDataMerged2", yields := [{ lfam := "LogicData", patch := (.lit 0), logical := (.lit 0), lkind := .z, boundDepth := 0 }, { lfam := "LogicalAncilla", patch := (.lit 1), logical := (.lit 0), lkind := .z, boundDepth := 0 }] }))))) (.seq (.seq (.seq (.seq (.stmt (.alloc .phys { lo := (.lit 141), hi := (.lit 142) })) (.stmt (.prepPlus { lo := (.lit 141), hi := (.lit 142) }))) (.stmt (.alloc .phys { lo := (.lit 142), hi := (.lit 148) }))) (.seq (.seq (.seq (.seq (.stmt (.mergeOp [{ lfam := "LogicalAncilla", patch := (.lit 1), logical := (.lit 0), lkind := .x, boundDepth := 0 }] (some { mty := "merged1", mname := "LogicDataMerged3", manc := { lo := (.lit 141), hi := (.lit 142) }, mcheckAnc := { lo := (.lit 142), hi := (.lit 148) }, mout := { lo := (.lit 18), hi := (.lit 24) }, mcommuting := true }))) (.stmt (.extract (.lit 3) (some { eblk := { fam := "LogicDataMerged3", blk := (.lit 0), log := (.lit 0) }, edst := { lo := (.lit 120), hi := (.lit 144) }, eblocks := 1, eanc := (some { lo := (.lit 148), hi := (.lit 172) }), eparents := (some [{ lfam := "LogicalAncilla", patch := (.lit 1), logical := (.lit 0), lkind := .x, boundDepth := 0 }]) })))) (.stmt (.decode (.lit 3) (some (.cSyn, { lo := (.lit 120), hi := (.lit 144) }))))) (.stmt (.decode (.lit 3) (some (.cRec, { lo := (.lit 18), hi := (.lit 24) }))))) (.stmt (.split (some { sblk := "LogicDataMerged3", yields := [{ lfam := "LogicalAncilla", patch := (.lit 1), logical := (.lit 0), lkind := .x, boundDepth := 0 }] }))))) (.seq (.stmt (.condFrame [(.bits .cRec { lo := (.lit 16), hi := (.lit 18) } 0)] [{ lfam := "LogicData", patch := (.lit 0), logical := (.lit 0), lkind := .z, boundDepth := 0 }])) (.stmt (.condFrame [(.bits .cRec { lo := (.lit 22), hi := (.lit 24) } 0)] [{ lfam := "LogicData", patch := (.lit 0), logical := (.lit 0), lkind := .z, boundDepth := 0 }]))))))))))), ftotals := { tBits := (.lit 144), tAnc := (.lit 172), tQubits := (.lit 3) } }

def sourceText : Option String :=
  none

def qecText : String :=
  "\ncodes:\n  Surface [[9,1,3]]:\n    stab    X[1]X[2]\n    stab    X[0]X[1]X[3]X[4]\n    stab    X[4]X[5]X[7]X[8]\n    stab    X[6]X[7]\n    stab    Z[0]Z[3]\n    stab    Z[1]Z[2]Z[4]Z[5]\n    stab    Z[3]Z[4]Z[6]Z[7]\n    stab    Z[5]Z[8]\n    logX[0] X[0]X[3]X[6]\n    logZ[0] Z[0]Z[1]Z[2]\n  merged1 = canonical_product base=Surface factors=1 requires=commuting_factors(P) blocks=distinct(family,block) n=sum(n)+1 k=sum(k)-rank(P_mod_base_checks) distance=unclaimed ancillas=1 checks=(base_checks,P*X[a],X[a]) check_signs=decoded_outcomes check_scope=(P*X[a],X[a]) check_prepare=|+> check_read=X split=Z\n  merged2 = canonical_product base=Surface factors=2 requires=commuting_factors(P) blocks=distinct(family,block) n=sum(n)+1 k=sum(k)-rank(P_mod_base_checks) distance=unclaimed ancillas=1 checks=(base_checks,P*X[a],X[a]) check_signs=decoded_outcomes check_scope=(P*X[a],X[a]) check_prepare=|+> check_read=X split=Z\n\nprogram[LogicData: 3, c: 144, ancilla: 172] (Surface[3] LogicData, Surface[2] LogicalAncilla):\n  alloc LogicalAncilla[0,1)\n  1 magic |T> -> LogicalAncilla[0,1)\n  alloc ancilla[0,1)\n  prepare |+> -> ancilla[0,1)\n  alloc ancilla[1,7)\n  merged2 LogicDataMerged0 = merge Z[LogicData[0][0]] Z[LogicalAncilla[0][0]] with ancilla[0,1) checks ancilla[1,7) -> c[0,6) commuting=proved\n  extract LogicDataMerged0[0][0] rounds=3 using ancilla[7,55) -> syndrome[0,48)\n  decode rounds=3 syndrome[0,48)\n  decode rounds=3 c[0,6)\n  Z[LogicData[0][0]] Z[LogicalAncilla[0][0]] = split LogicDataMerged0\n  alloc ancilla[55,56)\n  prepare |+> -> ancilla[55,56)\n  alloc ancilla[56,62)\n  merged1 LogicDataMerged1 = merge X[LogicalAncilla[0][0]] with ancilla[55,56) checks ancilla[56,62) -> c[6,12) commuting=proved\n  extract LogicDataMerged1[0][0] rounds=3 using ancilla[62,86) -> syndrome[48,72)\n  decode rounds=3 syndrome[48,72)\n  decode rounds=3 c[6,12)\n  X[LogicalAncilla[0][0]] = split LogicDataMerged1\n  frame on c[10,12) Z[LogicData[0][0]]\n  when c[4,6):\n    alloc LogicalAncilla[1,2)\n    prepare |Y+> -> LogicalAncilla[1,2)\n    alloc ancilla[86,87)\n    prepare |+> -> ancilla[86,87)\n    alloc ancilla[87,93)\n    merged2 LogicDataMerged2 = merge Z[LogicData[0][0]] Z[LogicalAncilla[1][0]] with ancilla[86,87) checks ancilla[87,93) -> c[12,18) commuting=proved\n    extract LogicDataMerged2[0][0] rounds=3 using ancilla[93,141) -> syndrome[72,120)\n    decode rounds=3 syndrome[72,120)\n    decode rounds=3 c[12,18)\n    Z[LogicData[0][0]] Z[LogicalAncilla[1][0]] = split LogicDataMerged2\n    alloc ancilla[141,142)\n    prepare |+> -> ancilla[141,142)\n    alloc ancilla[142,148)\n    merged1 LogicDataMerged3 = merge X[LogicalAncilla[1][0]] with ancilla[141,142) checks ancilla[142,148) -> c[18,24) commuting=proved\n    extract LogicDataMerged3[0][0] rounds=3 using ancilla[148,172) -> syndrome[120,144)\n    decode rounds=3 syndrome[120,144)\n    decode rounds=3 c[18,24)\n    X[LogicalAncilla[1][0]] = split LogicDataMerged3\n    frame on c[16,18) Z[LogicData[0][0]]\n    frame on c[22,24) Z[LogicData[0][0]]\n\nresource { merges: 4, extracts: 4, decodes: 8, allocs: 10, magic: 1, frames: 3, ppmrots: 0, log_meas: 0, calls: 0, loops: 0, guards: 1, preps: 1 }\n"

end FormalRV.CompilerExportTests.TInjection

namespace FormalRV.CompilerExportTests.TInjection

open FormalRV.QParamQEC.Syntax
open FormalRV.QParamPPM
open FormalRV.Compile.TranslationValidation

private def firstMeasurement : QParamPPMAST → List PFactorS
  | .meas q _ => [⟨q, .z, .q⟩]
  | .measP fs _ => fs
  | .app a b => match firstMeasurement a with
      | [] => firstMeasurement b
      | fs => fs
  | _ => []

private def checkLocal (src : QParamPPMAST) (prog : Prog) (e : Environment) : Bool :=
  match target.codes with
  | [] => false
  | code :: _ => checkMeasurement code target.mergedDecls e (firstMeasurement src)
      (prog.spine.take 8 |>.foldr Prog.seq .skip)

private def checkBodyLocal (offset : Nat := 0) (e : Environment := {}) : Bool :=
  match source.progBody with
  | none => false
  | some src => checkLocal src (target.body.spine.drop offset |>.foldr Prog.seq .skip) e

private def checkOutcomeSelector : Bool :=
  match readPrefix target.body.spine with
  | some (p, [.stmt (.condFrame [s] _)]) => p.checkSelector {} s
  | _ => false

private def checkSecondWithHistory : Bool :=
  match target.codes, readPrefix target.body.spine with
  | code :: _, some (first, rest) =>
    match readPrefix rest with
    | some (second, _) =>
      let e : Environment := {
        usedAncilla := [first.allocatedData.at {}, first.allocatedChecks.at {}] ++
          first.extraction.eanc.toList.map (fun b ↦ b.at {})
        usedRecord := [first.merged.mout.at {}]
        usedSyndrome := [first.extraction.edst.at {}] }
      second.check code target.mergedDecls e
    | _ => false
  | _, _ => false

theorem first_injection_measurement : checkBodyLocal 2
  { ancilla := fun i ↦ if i = 0 then some ("LogicalAncilla", 0, 0) else none } = true := by decide
#verify_clean first_injection_measurement

-- Compound adaptive injections and symbolic synthesis are not accepted by this traversal.



end FormalRV.CompilerExportTests.TInjection


/-!
# Compiler artifact `FormalRV.CompilerExportTests.TdgInjection`

Generated from the actual OCaml source and target ASTs.
No compilation rule is replayed here, and loops and calls are not expanded.
The exporter, the source parser and the association of raw text with tree are trusted
boundaries.
-/

namespace FormalRV.CompilerExportTests.TdgInjection

def source : FormalRV.QParamQEC.Syntax.SourceFile :=
  { params := [], gadgets := [], progQubits := (some (.lit 3)), progBits := (some (.lit 8)), progBody := (some (.app (.prepMagic .tState (.lit 0)) (.app (.measP [{ qubit := (.lit 0), kind := .z, reg := .q }, { qubit := (.lit 0), kind := .z, reg := .anc }] { idx := (.lit 0), reg := .m }) (.app (.measP [{ qubit := (.lit 0), kind := .x, reg := .anc }] { idx := (.lit 1), reg := .m }) (.app (.cond { idx := (.lit 1), reg := .m } (.frameP [{ qubit := (.lit 0), kind := .z, reg := .q }])) (.app (.cond { idx := (.lit 0), reg := .m } (.app (.prepMagic .yState (.lit 1)) (.app (.measP [{ qubit := (.lit 0), kind := .z, reg := .q }, { qubit := (.lit 1), kind := .z, reg := .anc }] { idx := (.lit 2), reg := .m }) (.app (.measP [{ qubit := (.lit 1), kind := .x, reg := .anc }] { idx := (.lit 3), reg := .m }) (.app (.cond { idx := (.lit 2), reg := .m } (.frameP [{ qubit := (.lit 0), kind := .z, reg := .q }])) (.cond { idx := (.lit 3), reg := .m } (.frameP [{ qubit := (.lit 0), kind := .z, reg := .q }]))))))) (.app (.prepMagic .yState (.lit 2)) (.app (.measP [{ qubit := (.lit 0), kind := .z, reg := .q }, { qubit := (.lit 2), kind := .z, reg := .anc }] { idx := (.lit 4), reg := .m }) (.app (.measP [{ qubit := (.lit 2), kind := .x, reg := .anc }] { idx := (.lit 5), reg := .m }) (.app (.cond { idx := (.lit 4), reg := .m } (.frameP [{ qubit := (.lit 0), kind := .z, reg := .q }])) (.app (.cond { idx := (.lit 5), reg := .m } (.frameP [{ qubit := (.lit 0), kind := .z, reg := .q }])) (.frameP [{ qubit := (.lit 0), kind := .z, reg := .q }])))))))))))), codeDecl := (some ("surface", 3)), witnessDecl := none, codes := [] }

def target : FormalRV.QParamQEC.Syntax.File :=
  { params := [], witness := [], codes := [{ name := "Surface", n := 9, k := 1, d := 3, stabs := [(.uniform .x [1, 2]), (.uniform .x [0, 1, 3, 4]), (.uniform .x [4, 5, 7, 8]), (.uniform .x [6, 7]), (.uniform .z [0, 3]), (.uniform .z [1, 2, 4, 5]), (.uniform .z [3, 4, 6, 7]), (.uniform .z [5, 8])], logX := [(.uniform .x [0, 3, 6])], logZ := [(.uniform .z [0, 1, 2])] }], mergedDecls := [("merged1", "Surface", 1), ("merged2", "Surface", 2)], gadgets := [], progFormals := [(.fam "Surface" (.lit 3) "LogicData"), (.fam "Surface" (.lit 3) "LogicalAncilla")], progQ := (some (.lit 3)), progC := (some (.lit 216)), progAnc := (some (.lit 258)), body := (.seq (.seq (.stmt (.alloc .logical { lo := (.lit 0), hi := (.lit 1) })) (.stmt (.magic .tState (.lit 1) (some { lo := (.lit 0), hi := (.lit 1) })))) (.seq (.seq (.seq (.seq (.stmt (.alloc .phys { lo := (.lit 0), hi := (.lit 1) })) (.stmt (.prepPlus { lo := (.lit 0), hi := (.lit 1) }))) (.stmt (.alloc .phys { lo := (.lit 1), hi := (.lit 7) }))) (.seq (.seq (.seq (.seq (.stmt (.mergeOp [{ lfam := "LogicData", patch := (.lit 0), logical := (.lit 0), lkind := .z, boundDepth := 0 }, { lfam := "LogicalAncilla", patch := (.lit 0), logical := (.lit 0), lkind := .z, boundDepth := 0 }] (some { mty := "merged2", mname := "LogicDataMerged0", manc := { lo := (.lit 0), hi := (.lit 1) }, mcheckAnc := { lo := (.lit 1), hi := (.lit 7) }, mout := { lo := (.lit 0), hi := (.lit 6) }, mcommuting := true }))) (.stmt (.extract (.lit 3) (some { eblk := { fam := "LogicDataMerged0", blk := (.lit 0), log := (.lit 0) }, edst := { lo := (.lit 0), hi := (.lit 48) }, eblocks := 2, eanc := (some { lo := (.lit 7), hi := (.lit 55) }), eparents := (some [{ lfam := "LogicData", patch := (.lit 0), logical := (.lit 0), lkind := .z, boundDepth := 0 }, { lfam := "LogicalAncilla", patch := (.lit 0), logical := (.lit 0), lkind := .z, boundDepth := 0 }]) })))) (.stmt (.decode (.lit 3) (some (.cSyn, { lo := (.lit 0), hi := (.lit 48) }))))) (.stmt (.decode (.lit 3) (some (.cRec, { lo := (.lit 0), hi := (.lit 6) }))))) (.stmt (.split (some { sblk := "LogicDataMerged0", yields := [{ lfam := "LogicData", patch := (.lit 0), logical := (.lit 0), lkind := .z, boundDepth := 0 }, { lfam := "LogicalAncilla", patch := (.lit 0), logical := (.lit 0), lkind := .z, boundDepth := 0 }] }))))) (.seq (.seq (.seq (.seq (.stmt (.alloc .phys { lo := (.lit 55), hi := (.lit 56) })) (.stmt (.prepPlus { lo := (.lit 55), hi := (.lit 56) }))) (.stmt (.alloc .phys { lo := (.lit 56), hi := (.lit 62) }))) (.seq (.seq (.seq (.seq (.stmt (.mergeOp [{ lfam := "LogicalAncilla", patch := (.lit 0), logical := (.lit 0), lkind := .x, boundDepth := 0 }] (some { mty := "merged1", mname := "LogicDataMerged1", manc := { lo := (.lit 55), hi := (.lit 56) }, mcheckAnc := { lo := (.lit 56), hi := (.lit 62) }, mout := { lo := (.lit 6), hi := (.lit 12) }, mcommuting := true }))) (.stmt (.extract (.lit 3) (some { eblk := { fam := "LogicDataMerged1", blk := (.lit 0), log := (.lit 0) }, edst := { lo := (.lit 48), hi := (.lit 72) }, eblocks := 1, eanc := (some { lo := (.lit 62), hi := (.lit 86) }), eparents := (some [{ lfam := "LogicalAncilla", patch := (.lit 0), logical := (.lit 0), lkind := .x, boundDepth := 0 }]) })))) (.stmt (.decode (.lit 3) (some (.cSyn, { lo := (.lit 48), hi := (.lit 72) }))))) (.stmt (.decode (.lit 3) (some (.cRec, { lo := (.lit 6), hi := (.lit 12) }))))) (.stmt (.split (some { sblk := "LogicDataMerged1", yields := [{ lfam := "LogicalAncilla", patch := (.lit 0), logical := (.lit 0), lkind := .x, boundDepth := 0 }] }))))) (.seq (.stmt (.condFrame [(.bits .cRec { lo := (.lit 10), hi := (.lit 12) } 0)] [{ lfam := "LogicData", patch := (.lit 0), logical := (.lit 0), lkind := .z, boundDepth := 0 }])) (.seq (.guard [(.bits .cRec { lo := (.lit 4), hi := (.lit 6) } 0)] (.seq (.seq (.stmt (.alloc .logical { lo := (.lit 1), hi := (.lit 2) })) (.stmt (.prepState .yPlus { lo := (.lit 1), hi := (.lit 2) }))) (.seq (.seq (.seq (.seq (.stmt (.alloc .phys { lo := (.lit 86), hi := (.lit 87) })) (.stmt (.prepPlus { lo := (.lit 86), hi := (.lit 87) }))) (.stmt (.alloc .phys { lo := (.lit 87), hi := (.lit 93) }))) (.seq (.seq (.seq (.seq (.stmt (.mergeOp [{ lfam := "LogicData", patch := (.lit 0), logical := (.lit 0), lkind := .z, boundDepth := 0 }, { lfam := "LogicalAncilla", patch := (.lit 1), logical := (.lit 0), lkind := .z, boundDepth := 0 }] (some { mty := "merged2", mname := "LogicDataMerged2", manc := { lo := (.lit 86), hi := (.lit 87) }, mcheckAnc := { lo := (.lit 87), hi := (.lit 93) }, mout := { lo := (.lit 12), hi := (.lit 18) }, mcommuting := true }))) (.stmt (.extract (.lit 3) (some { eblk := { fam := "LogicDataMerged2", blk := (.lit 0), log := (.lit 0) }, edst := { lo := (.lit 72), hi := (.lit 120) }, eblocks := 2, eanc := (some { lo := (.lit 93), hi := (.lit 141) }), eparents := (some [{ lfam := "LogicData", patch := (.lit 0), logical := (.lit 0), lkind := .z, boundDepth := 0 }, { lfam := "LogicalAncilla", patch := (.lit 1), logical := (.lit 0), lkind := .z, boundDepth := 0 }]) })))) (.stmt (.decode (.lit 3) (some (.cSyn, { lo := (.lit 72), hi := (.lit 120) }))))) (.stmt (.decode (.lit 3) (some (.cRec, { lo := (.lit 12), hi := (.lit 18) }))))) (.stmt (.split (some { sblk := "LogicDataMerged2", yields := [{ lfam := "LogicData", patch := (.lit 0), logical := (.lit 0), lkind := .z, boundDepth := 0 }, { lfam := "LogicalAncilla", patch := (.lit 1), logical := (.lit 0), lkind := .z, boundDepth := 0 }] }))))) (.seq (.seq (.seq (.seq (.stmt (.alloc .phys { lo := (.lit 141), hi := (.lit 142) })) (.stmt (.prepPlus { lo := (.lit 141), hi := (.lit 142) }))) (.stmt (.alloc .phys { lo := (.lit 142), hi := (.lit 148) }))) (.seq (.seq (.seq (.seq (.stmt (.mergeOp [{ lfam := "LogicalAncilla", patch := (.lit 1), logical := (.lit 0), lkind := .x, boundDepth := 0 }] (some { mty := "merged1", mname := "LogicDataMerged3", manc := { lo := (.lit 141), hi := (.lit 142) }, mcheckAnc := { lo := (.lit 142), hi := (.lit 148) }, mout := { lo := (.lit 18), hi := (.lit 24) }, mcommuting := true }))) (.stmt (.extract (.lit 3) (some { eblk := { fam := "LogicDataMerged3", blk := (.lit 0), log := (.lit 0) }, edst := { lo := (.lit 120), hi := (.lit 144) }, eblocks := 1, eanc := (some { lo := (.lit 148), hi := (.lit 172) }), eparents := (some [{ lfam := "LogicalAncilla", patch := (.lit 1), logical := (.lit 0), lkind := .x, boundDepth := 0 }]) })))) (.stmt (.decode (.lit 3) (some (.cSyn, { lo := (.lit 120), hi := (.lit 144) }))))) (.stmt (.decode (.lit 3) (some (.cRec, { lo := (.lit 18), hi := (.lit 24) }))))) (.stmt (.split (some { sblk := "LogicDataMerged3", yields := [{ lfam := "LogicalAncilla", patch := (.lit 1), logical := (.lit 0), lkind := .x, boundDepth := 0 }] }))))) (.seq (.stmt (.condFrame [(.bits .cRec { lo := (.lit 16), hi := (.lit 18) } 0)] [{ lfam := "LogicData", patch := (.lit 0), logical := (.lit 0), lkind := .z, boundDepth := 0 }])) (.stmt (.condFrame [(.bits .cRec { lo := (.lit 22), hi := (.lit 24) } 0)] [{ lfam := "LogicData", patch := (.lit 0), logical := (.lit 0), lkind := .z, boundDepth := 0 }]))))))) (.seq (.seq (.stmt (.alloc .logical { lo := (.lit 2), hi := (.lit 3) })) (.stmt (.prepState .yPlus { lo := (.lit 2), hi := (.lit 3) }))) (.seq (.seq (.seq (.seq (.stmt (.alloc .phys { lo := (.lit 172), hi := (.lit 173) })) (.stmt (.prepPlus { lo := (.lit 172), hi := (.lit 173) }))) (.stmt (.alloc .phys { lo := (.lit 173), hi := (.lit 179) }))) (.seq (.seq (.seq (.seq (.stmt (.mergeOp [{ lfam := "LogicData", patch := (.lit 0), logical := (.lit 0), lkind := .z, boundDepth := 0 }, { lfam := "LogicalAncilla", patch := (.lit 2), logical := (.lit 0), lkind := .z, boundDepth := 0 }] (some { mty := "merged2", mname := "LogicDataMerged4", manc := { lo := (.lit 172), hi := (.lit 173) }, mcheckAnc := { lo := (.lit 173), hi := (.lit 179) }, mout := { lo := (.lit 24), hi := (.lit 30) }, mcommuting := true }))) (.stmt (.extract (.lit 3) (some { eblk := { fam := "LogicDataMerged4", blk := (.lit 0), log := (.lit 0) }, edst := { lo := (.lit 144), hi := (.lit 192) }, eblocks := 2, eanc := (some { lo := (.lit 179), hi := (.lit 227) }), eparents := (some [{ lfam := "LogicData", patch := (.lit 0), logical := (.lit 0), lkind := .z, boundDepth := 0 }, { lfam := "LogicalAncilla", patch := (.lit 2), logical := (.lit 0), lkind := .z, boundDepth := 0 }]) })))) (.stmt (.decode (.lit 3) (some (.cSyn, { lo := (.lit 144), hi := (.lit 192) }))))) (.stmt (.decode (.lit 3) (some (.cRec, { lo := (.lit 24), hi := (.lit 30) }))))) (.stmt (.split (some { sblk := "LogicDataMerged4", yields := [{ lfam := "LogicData", patch := (.lit 0), logical := (.lit 0), lkind := .z, boundDepth := 0 }, { lfam := "LogicalAncilla", patch := (.lit 2), logical := (.lit 0), lkind := .z, boundDepth := 0 }] }))))) (.seq (.seq (.seq (.seq (.stmt (.alloc .phys { lo := (.lit 227), hi := (.lit 228) })) (.stmt (.prepPlus { lo := (.lit 227), hi := (.lit 228) }))) (.stmt (.alloc .phys { lo := (.lit 228), hi := (.lit 234) }))) (.seq (.seq (.seq (.seq (.stmt (.mergeOp [{ lfam := "LogicalAncilla", patch := (.lit 2), logical := (.lit 0), lkind := .x, boundDepth := 0 }] (some { mty := "merged1", mname := "LogicDataMerged5", manc := { lo := (.lit 227), hi := (.lit 228) }, mcheckAnc := { lo := (.lit 228), hi := (.lit 234) }, mout := { lo := (.lit 30), hi := (.lit 36) }, mcommuting := true }))) (.stmt (.extract (.lit 3) (some { eblk := { fam := "LogicDataMerged5", blk := (.lit 0), log := (.lit 0) }, edst := { lo := (.lit 192), hi := (.lit 216) }, eblocks := 1, eanc := (some { lo := (.lit 234), hi := (.lit 258) }), eparents := (some [{ lfam := "LogicalAncilla", patch := (.lit 2), logical := (.lit 0), lkind := .x, boundDepth := 0 }]) })))) (.stmt (.decode (.lit 3) (some (.cSyn, { lo := (.lit 192), hi := (.lit 216) }))))) (.stmt (.decode (.lit 3) (some (.cRec, { lo := (.lit 30), hi := (.lit 36) }))))) (.stmt (.split (some { sblk := "LogicDataMerged5", yields := [{ lfam := "LogicalAncilla", patch := (.lit 2), logical := (.lit 0), lkind := .x, boundDepth := 0 }] }))))) (.seq (.stmt (.condFrame [(.bits .cRec { lo := (.lit 28), hi := (.lit 30) } 0)] [{ lfam := "LogicData", patch := (.lit 0), logical := (.lit 0), lkind := .z, boundDepth := 0 }])) (.seq (.stmt (.condFrame [(.bits .cRec { lo := (.lit 34), hi := (.lit 36) } 0)] [{ lfam := "LogicData", patch := (.lit 0), logical := (.lit 0), lkind := .z, boundDepth := 0 }])) (.stmt (.frame [{ lfam := "LogicData", patch := (.lit 0), logical := (.lit 0), lkind := .z, boundDepth := 0 }])))))))))))), ftotals := { tBits := (.lit 216), tAnc := (.lit 258), tQubits := (.lit 4) } }

def sourceText : Option String :=
  none

def qecText : String :=
  "\ncodes:\n  Surface [[9,1,3]]:\n    stab    X[1]X[2]\n    stab    X[0]X[1]X[3]X[4]\n    stab    X[4]X[5]X[7]X[8]\n    stab    X[6]X[7]\n    stab    Z[0]Z[3]\n    stab    Z[1]Z[2]Z[4]Z[5]\n    stab    Z[3]Z[4]Z[6]Z[7]\n    stab    Z[5]Z[8]\n    logX[0] X[0]X[3]X[6]\n    logZ[0] Z[0]Z[1]Z[2]\n  merged1 = canonical_product base=Surface factors=1 requires=commuting_factors(P) blocks=distinct(family,block) n=sum(n)+1 k=sum(k)-rank(P_mod_base_checks) distance=unclaimed ancillas=1 checks=(base_checks,P*X[a],X[a]) check_signs=decoded_outcomes check_scope=(P*X[a],X[a]) check_prepare=|+> check_read=X split=Z\n  merged2 = canonical_product base=Surface factors=2 requires=commuting_factors(P) blocks=distinct(family,block) n=sum(n)+1 k=sum(k)-rank(P_mod_base_checks) distance=unclaimed ancillas=1 checks=(base_checks,P*X[a],X[a]) check_signs=decoded_outcomes check_scope=(P*X[a],X[a]) check_prepare=|+> check_read=X split=Z\n\nprogram[LogicData: 3, c: 216, ancilla: 258] (Surface[3] LogicData, Surface[3] LogicalAncilla):\n  alloc LogicalAncilla[0,1)\n  1 magic |T> -> LogicalAncilla[0,1)\n  alloc ancilla[0,1)\n  prepare |+> -> ancilla[0,1)\n  alloc ancilla[1,7)\n  merged2 LogicDataMerged0 = merge Z[LogicData[0][0]] Z[LogicalAncilla[0][0]] with ancilla[0,1) checks ancilla[1,7) -> c[0,6) commuting=proved\n  extract LogicDataMerged0[0][0] rounds=3 using ancilla[7,55) -> syndrome[0,48)\n  decode rounds=3 syndrome[0,48)\n  decode rounds=3 c[0,6)\n  Z[LogicData[0][0]] Z[LogicalAncilla[0][0]] = split LogicDataMerged0\n  alloc ancilla[55,56)\n  prepare |+> -> ancilla[55,56)\n  alloc ancilla[56,62)\n  merged1 LogicDataMerged1 = merge X[LogicalAncilla[0][0]] with ancilla[55,56) checks ancilla[56,62) -> c[6,12) commuting=proved\n  extract LogicDataMerged1[0][0] rounds=3 using ancilla[62,86) -> syndrome[48,72)\n  decode rounds=3 syndrome[48,72)\n  decode rounds=3 c[6,12)\n  X[LogicalAncilla[0][0]] = split LogicDataMerged1\n  frame on c[10,12) Z[LogicData[0][0]]\n  when c[4,6):\n    alloc LogicalAncilla[1,2)\n    prepare |Y+> -> LogicalAncilla[1,2)\n    alloc ancilla[86,87)\n    prepare |+> -> ancilla[86,87)\n    alloc ancilla[87,93)\n    merged2 LogicDataMerged2 = merge Z[LogicData[0][0]] Z[LogicalAncilla[1][0]] with ancilla[86,87) checks ancilla[87,93) -> c[12,18) commuting=proved\n    extract LogicDataMerged2[0][0] rounds=3 using ancilla[93,141) -> syndrome[72,120)\n    decode rounds=3 syndrome[72,120)\n    decode rounds=3 c[12,18)\n    Z[LogicData[0][0]] Z[LogicalAncilla[1][0]] = split LogicDataMerged2\n    alloc ancilla[141,142)\n    prepare |+> -> ancilla[141,142)\n    alloc ancilla[142,148)\n    merged1 LogicDataMerged3 = merge X[LogicalAncilla[1][0]] with ancilla[141,142) checks ancilla[142,148) -> c[18,24) commuting=proved\n    extract LogicDataMerged3[0][0] rounds=3 using ancilla[148,172) -> syndrome[120,144)\n    decode rounds=3 syndrome[120,144)\n    decode rounds=3 c[18,24)\n    X[LogicalAncilla[1][0]] = split LogicDataMerged3\n    frame on c[16,18) Z[LogicData[0][0]]\n    frame on c[22,24) Z[LogicData[0][0]]\n  alloc LogicalAncilla[2,3)\n  prepare |Y+> -> LogicalAncilla[2,3)\n  alloc ancilla[172,173)\n  prepare |+> -> ancilla[172,173)\n  alloc ancilla[173,179)\n  merged2 LogicDataMerged4 = merge Z[LogicData[0][0]] Z[LogicalAncilla[2][0]] with ancilla[172,173) checks ancilla[173,179) -> c[24,30) commuting=proved\n  extract LogicDataMerged4[0][0] rounds=3 using ancilla[179,227) -> syndrome[144,192)\n  decode rounds=3 syndrome[144,192)\n  decode rounds=3 c[24,30)\n  Z[LogicData[0][0]] Z[LogicalAncilla[2][0]] = split LogicDataMerged4\n  alloc ancilla[227,228)\n  prepare |+> -> ancilla[227,228)\n  alloc ancilla[228,234)\n  merged1 LogicDataMerged5 = merge X[LogicalAncilla[2][0]] with ancilla[227,228) checks ancilla[228,234) -> c[30,36) commuting=proved\n  extract LogicDataMerged5[0][0] rounds=3 using ancilla[234,258) -> syndrome[192,216)\n  decode rounds=3 syndrome[192,216)\n  decode rounds=3 c[30,36)\n  X[LogicalAncilla[2][0]] = split LogicDataMerged5\n  frame on c[28,30) Z[LogicData[0][0]]\n  frame on c[34,36) Z[LogicData[0][0]]\n  frame Z[LogicData[0][0]]\n\nresource { merges: 6, extracts: 6, decodes: 12, allocs: 15, magic: 1, frames: 6, ppmrots: 0, log_meas: 0, calls: 0, loops: 0, guards: 1, preps: 2 }\n"

end FormalRV.CompilerExportTests.TdgInjection

namespace FormalRV.CompilerExportTests.TdgInjection

open FormalRV.QParamQEC.Syntax
open FormalRV.QParamPPM
open FormalRV.Compile.TranslationValidation

private def firstMeasurement : QParamPPMAST → List PFactorS
  | .meas q _ => [⟨q, .z, .q⟩]
  | .measP fs _ => fs
  | .app a b => match firstMeasurement a with
      | [] => firstMeasurement b
      | fs => fs
  | _ => []

private def checkLocal (src : QParamPPMAST) (prog : Prog) (e : Environment) : Bool :=
  match target.codes with
  | [] => false
  | code :: _ => checkMeasurement code target.mergedDecls e (firstMeasurement src)
      (prog.spine.take 8 |>.foldr Prog.seq .skip)

private def checkBodyLocal (offset : Nat := 0) (e : Environment := {}) : Bool :=
  match source.progBody with
  | none => false
  | some src => checkLocal src (target.body.spine.drop offset |>.foldr Prog.seq .skip) e

private def checkOutcomeSelector : Bool :=
  match readPrefix target.body.spine with
  | some (p, [.stmt (.condFrame [s] _)]) => p.checkSelector {} s
  | _ => false

private def checkSecondWithHistory : Bool :=
  match target.codes, readPrefix target.body.spine with
  | code :: _, some (first, rest) =>
    match readPrefix rest with
    | some (second, _) =>
      let e : Environment := {
        usedAncilla := [first.allocatedData.at {}, first.allocatedChecks.at {}] ++
          first.extraction.eanc.toList.map (fun b ↦ b.at {})
        usedRecord := [first.merged.mout.at {}]
        usedSyndrome := [first.extraction.edst.at {}] }
      second.check code target.mergedDecls e
    | _ => false
  | _, _ => false

theorem first_injection_measurement : checkBodyLocal 2
  { ancilla := fun i ↦ if i = 0 then some ("LogicalAncilla", 0, 0) else none } = true := by decide
#verify_clean first_injection_measurement

-- Compound adaptive injections and symbolic synthesis are not accepted by this traversal.



end FormalRV.CompilerExportTests.TdgInjection


/-!
# Compiler artifact `FormalRV.CompilerExportTests.EncodedY`

Generated from the actual OCaml source and target ASTs.
No compilation rule is replayed here, and loops and calls are not expanded.
The exporter, the source parser and the association of raw text with tree are trusted
boundaries.
-/

namespace FormalRV.CompilerExportTests.EncodedY

def source : FormalRV.QParamQEC.Syntax.SourceFile :=
  { params := [], gadgets := [], progQubits := (some (.lit 3)), progBits := (some (.lit 8)), progBody := (some (.app (.prepMagic .yState (.lit 7)) (.measP [{ qubit := (.lit 0), kind := .z, reg := .q }, { qubit := (.lit 7), kind := .z, reg := .anc }] { idx := (.lit 0), reg := .c }))), codeDecl := (some ("surface", 3)), witnessDecl := none, codes := [] }

def target : FormalRV.QParamQEC.Syntax.File :=
  { params := [], witness := [], codes := [{ name := "Surface", n := 9, k := 1, d := 3, stabs := [(.uniform .x [1, 2]), (.uniform .x [0, 1, 3, 4]), (.uniform .x [4, 5, 7, 8]), (.uniform .x [6, 7]), (.uniform .z [0, 3]), (.uniform .z [1, 2, 4, 5]), (.uniform .z [3, 4, 6, 7]), (.uniform .z [5, 8])], logX := [(.uniform .x [0, 3, 6])], logZ := [(.uniform .z [0, 1, 2])] }], mergedDecls := [("merged2", "Surface", 2)], gadgets := [], progFormals := [(.fam "Surface" (.lit 3) "LogicData"), (.fam "Surface" (.lit 1) "LogicalAncilla")], progQ := (some (.lit 3)), progC := (some (.lit 48)), progAnc := (some (.lit 55)), body := (.seq (.seq (.stmt (.alloc .logical { lo := (.lit 0), hi := (.lit 1) })) (.stmt (.prepState .yPlus { lo := (.lit 0), hi := (.lit 1) }))) (.seq (.seq (.seq (.stmt (.alloc .phys { lo := (.lit 0), hi := (.lit 1) })) (.stmt (.prepPlus { lo := (.lit 0), hi := (.lit 1) }))) (.stmt (.alloc .phys { lo := (.lit 1), hi := (.lit 7) }))) (.seq (.seq (.seq (.seq (.stmt (.mergeOp [{ lfam := "LogicData", patch := (.lit 0), logical := (.lit 0), lkind := .z, boundDepth := 0 }, { lfam := "LogicalAncilla", patch := (.lit 0), logical := (.lit 0), lkind := .z, boundDepth := 0 }] (some { mty := "merged2", mname := "LogicDataMerged0", manc := { lo := (.lit 0), hi := (.lit 1) }, mcheckAnc := { lo := (.lit 1), hi := (.lit 7) }, mout := { lo := (.lit 0), hi := (.lit 6) }, mcommuting := true }))) (.stmt (.extract (.lit 3) (some { eblk := { fam := "LogicDataMerged0", blk := (.lit 0), log := (.lit 0) }, edst := { lo := (.lit 0), hi := (.lit 48) }, eblocks := 2, eanc := (some { lo := (.lit 7), hi := (.lit 55) }), eparents := (some [{ lfam := "LogicData", patch := (.lit 0), logical := (.lit 0), lkind := .z, boundDepth := 0 }, { lfam := "LogicalAncilla", patch := (.lit 0), logical := (.lit 0), lkind := .z, boundDepth := 0 }]) })))) (.stmt (.decode (.lit 3) (some (.cSyn, { lo := (.lit 0), hi := (.lit 48) }))))) (.stmt (.decode (.lit 3) (some (.cRec, { lo := (.lit 0), hi := (.lit 6) }))))) (.stmt (.split (some { sblk := "LogicDataMerged0", yields := [{ lfam := "LogicData", patch := (.lit 0), logical := (.lit 0), lkind := .z, boundDepth := 0 }, { lfam := "LogicalAncilla", patch := (.lit 0), logical := (.lit 0), lkind := .z, boundDepth := 0 }] })))))), ftotals := { tBits := (.lit 48), tAnc := (.lit 55), tQubits := (.lit 2) } }

def sourceText : Option String :=
  none

def qecText : String :=
  "\ncodes:\n  Surface [[9,1,3]]:\n    stab    X[1]X[2]\n    stab    X[0]X[1]X[3]X[4]\n    stab    X[4]X[5]X[7]X[8]\n    stab    X[6]X[7]\n    stab    Z[0]Z[3]\n    stab    Z[1]Z[2]Z[4]Z[5]\n    stab    Z[3]Z[4]Z[6]Z[7]\n    stab    Z[5]Z[8]\n    logX[0] X[0]X[3]X[6]\n    logZ[0] Z[0]Z[1]Z[2]\n  merged2 = canonical_product base=Surface factors=2 requires=commuting_factors(P) blocks=distinct(family,block) n=sum(n)+1 k=sum(k)-rank(P_mod_base_checks) distance=unclaimed ancillas=1 checks=(base_checks,P*X[a],X[a]) check_signs=decoded_outcomes check_scope=(P*X[a],X[a]) check_prepare=|+> check_read=X split=Z\n\nprogram[LogicData: 3, c: 48, ancilla: 55] (Surface[3] LogicData, Surface[1] LogicalAncilla):\n  alloc LogicalAncilla[0,1)\n  prepare |Y+> -> LogicalAncilla[0,1)\n  alloc ancilla[0,1)\n  prepare |+> -> ancilla[0,1)\n  alloc ancilla[1,7)\n  merged2 LogicDataMerged0 = merge Z[LogicData[0][0]] Z[LogicalAncilla[0][0]] with ancilla[0,1) checks ancilla[1,7) -> c[0,6) commuting=proved\n  extract LogicDataMerged0[0][0] rounds=3 using ancilla[7,55) -> syndrome[0,48)\n  decode rounds=3 syndrome[0,48)\n  decode rounds=3 c[0,6)\n  Z[LogicData[0][0]] Z[LogicalAncilla[0][0]] = split LogicDataMerged0\n\nresource { merges: 1, extracts: 1, decodes: 2, allocs: 3, magic: 0, frames: 0, ppmrots: 0, log_meas: 0, calls: 0, loops: 0, guards: 0, preps: 1 }\n"

end FormalRV.CompilerExportTests.EncodedY

namespace FormalRV.CompilerExportTests.EncodedY

open FormalRV.QParamQEC.Syntax
open FormalRV.QParamPPM
open FormalRV.Compile.TranslationValidation

private def firstMeasurement : QParamPPMAST → List PFactorS
  | .meas q _ => [⟨q, .z, .q⟩]
  | .measP fs _ => fs
  | .app a b => match firstMeasurement a with
      | [] => firstMeasurement b
      | fs => fs
  | _ => []

private def checkLocal (src : QParamPPMAST) (prog : Prog) (e : Environment) : Bool :=
  match target.codes with
  | [] => false
  | code :: _ => checkMeasurement code target.mergedDecls e (firstMeasurement src)
      (prog.spine.take 8 |>.foldr Prog.seq .skip)

private def checkBodyLocal (offset : Nat := 0) (e : Environment := {}) : Bool :=
  match source.progBody with
  | none => false
  | some src => checkLocal src (target.body.spine.drop offset |>.foldr Prog.seq .skip) e

private def checkOutcomeSelector : Bool :=
  match readPrefix target.body.spine with
  | some (p, [.stmt (.condFrame [s] _)]) => p.checkSelector {} s
  | _ => false

private def checkSecondWithHistory : Bool :=
  match target.codes, readPrefix target.body.spine with
  | code :: _, some (first, rest) =>
    match readPrefix rest with
    | some (second, _) =>
      let e : Environment := {
        usedAncilla := [first.allocatedData.at {}, first.allocatedChecks.at {}] ++
          first.extraction.eanc.toList.map (fun b ↦ b.at {})
        usedRecord := [first.merged.mout.at {}]
        usedSyndrome := [first.extraction.edst.at {}] }
      second.check code target.mergedDecls e
    | _ => false
  | _, _ => false

theorem first_prepared_port_measurement : checkBodyLocal 2
  { ancilla := fun i ↦ if i = 7 then some ("LogicalAncilla", 0, 0) else none } = true := by decide
#verify_clean first_prepared_port_measurement

theorem complete_traversal_check :
  FormalRV.Compile.ValidationTraversal.checkFile source target {} = true := by decide
#verify_clean complete_traversal_check



end FormalRV.CompilerExportTests.EncodedY


/-!
# Compiler artifact `FormalRV.CompilerExportTests.MagicPort`

Generated from the actual OCaml source and target ASTs.
No compilation rule is replayed here, and loops and calls are not expanded.
The exporter, the source parser and the association of raw text with tree are trusted
boundaries.
-/

namespace FormalRV.CompilerExportTests.MagicPort

def source : FormalRV.QParamQEC.Syntax.SourceFile :=
  { params := [], gadgets := [], progQubits := (some (.lit 3)), progBits := (some (.lit 8)), progBody := (some (.app (.prepMagic .tState (.lit 7)) (.app (.measP [{ qubit := (.lit 0), kind := .z, reg := .q }, { qubit := (.lit 7), kind := .z, reg := .anc }] { idx := (.lit 0), reg := .c }) (.cond { idx := (.lit 0), reg := .c } (.frameP [{ qubit := (.lit 0), kind := .x, reg := .q }]))))), codeDecl := (some ("surface", 3)), witnessDecl := none, codes := [] }

def target : FormalRV.QParamQEC.Syntax.File :=
  { params := [], witness := [], codes := [{ name := "Surface", n := 9, k := 1, d := 3, stabs := [(.uniform .x [1, 2]), (.uniform .x [0, 1, 3, 4]), (.uniform .x [4, 5, 7, 8]), (.uniform .x [6, 7]), (.uniform .z [0, 3]), (.uniform .z [1, 2, 4, 5]), (.uniform .z [3, 4, 6, 7]), (.uniform .z [5, 8])], logX := [(.uniform .x [0, 3, 6])], logZ := [(.uniform .z [0, 1, 2])] }], mergedDecls := [("merged2", "Surface", 2)], gadgets := [], progFormals := [(.fam "Surface" (.lit 3) "LogicData"), (.fam "Surface" (.lit 1) "LogicalAncilla")], progQ := (some (.lit 3)), progC := (some (.lit 48)), progAnc := (some (.lit 55)), body := (.seq (.seq (.stmt (.alloc .logical { lo := (.lit 0), hi := (.lit 1) })) (.stmt (.magic .tState (.lit 1) (some { lo := (.lit 0), hi := (.lit 1) })))) (.seq (.seq (.seq (.seq (.stmt (.alloc .phys { lo := (.lit 0), hi := (.lit 1) })) (.stmt (.prepPlus { lo := (.lit 0), hi := (.lit 1) }))) (.stmt (.alloc .phys { lo := (.lit 1), hi := (.lit 7) }))) (.seq (.seq (.seq (.seq (.stmt (.mergeOp [{ lfam := "LogicData", patch := (.lit 0), logical := (.lit 0), lkind := .z, boundDepth := 0 }, { lfam := "LogicalAncilla", patch := (.lit 0), logical := (.lit 0), lkind := .z, boundDepth := 0 }] (some { mty := "merged2", mname := "LogicDataMerged0", manc := { lo := (.lit 0), hi := (.lit 1) }, mcheckAnc := { lo := (.lit 1), hi := (.lit 7) }, mout := { lo := (.lit 0), hi := (.lit 6) }, mcommuting := true }))) (.stmt (.extract (.lit 3) (some { eblk := { fam := "LogicDataMerged0", blk := (.lit 0), log := (.lit 0) }, edst := { lo := (.lit 0), hi := (.lit 48) }, eblocks := 2, eanc := (some { lo := (.lit 7), hi := (.lit 55) }), eparents := (some [{ lfam := "LogicData", patch := (.lit 0), logical := (.lit 0), lkind := .z, boundDepth := 0 }, { lfam := "LogicalAncilla", patch := (.lit 0), logical := (.lit 0), lkind := .z, boundDepth := 0 }]) })))) (.stmt (.decode (.lit 3) (some (.cSyn, { lo := (.lit 0), hi := (.lit 48) }))))) (.stmt (.decode (.lit 3) (some (.cRec, { lo := (.lit 0), hi := (.lit 6) }))))) (.stmt (.split (some { sblk := "LogicDataMerged0", yields := [{ lfam := "LogicData", patch := (.lit 0), logical := (.lit 0), lkind := .z, boundDepth := 0 }, { lfam := "LogicalAncilla", patch := (.lit 0), logical := (.lit 0), lkind := .z, boundDepth := 0 }] }))))) (.stmt (.condFrame [(.bits .cRec { lo := (.lit 4), hi := (.lit 6) } 0)] [{ lfam := "LogicData", patch := (.lit 0), logical := (.lit 0), lkind := .x, boundDepth := 0 }])))), ftotals := { tBits := (.lit 48), tAnc := (.lit 55), tQubits := (.lit 2) } }

def sourceText : Option String :=
  none

def qecText : String :=
  "\ncodes:\n  Surface [[9,1,3]]:\n    stab    X[1]X[2]\n    stab    X[0]X[1]X[3]X[4]\n    stab    X[4]X[5]X[7]X[8]\n    stab    X[6]X[7]\n    stab    Z[0]Z[3]\n    stab    Z[1]Z[2]Z[4]Z[5]\n    stab    Z[3]Z[4]Z[6]Z[7]\n    stab    Z[5]Z[8]\n    logX[0] X[0]X[3]X[6]\n    logZ[0] Z[0]Z[1]Z[2]\n  merged2 = canonical_product base=Surface factors=2 requires=commuting_factors(P) blocks=distinct(family,block) n=sum(n)+1 k=sum(k)-rank(P_mod_base_checks) distance=unclaimed ancillas=1 checks=(base_checks,P*X[a],X[a]) check_signs=decoded_outcomes check_scope=(P*X[a],X[a]) check_prepare=|+> check_read=X split=Z\n\nprogram[LogicData: 3, c: 48, ancilla: 55] (Surface[3] LogicData, Surface[1] LogicalAncilla):\n  alloc LogicalAncilla[0,1)\n  1 magic |T> -> LogicalAncilla[0,1)\n  alloc ancilla[0,1)\n  prepare |+> -> ancilla[0,1)\n  alloc ancilla[1,7)\n  merged2 LogicDataMerged0 = merge Z[LogicData[0][0]] Z[LogicalAncilla[0][0]] with ancilla[0,1) checks ancilla[1,7) -> c[0,6) commuting=proved\n  extract LogicDataMerged0[0][0] rounds=3 using ancilla[7,55) -> syndrome[0,48)\n  decode rounds=3 syndrome[0,48)\n  decode rounds=3 c[0,6)\n  Z[LogicData[0][0]] Z[LogicalAncilla[0][0]] = split LogicDataMerged0\n  frame on c[4,6) X[LogicData[0][0]]\n\nresource { merges: 1, extracts: 1, decodes: 2, allocs: 3, magic: 1, frames: 1, ppmrots: 0, log_meas: 0, calls: 0, loops: 0, guards: 0, preps: 0 }\n"

end FormalRV.CompilerExportTests.MagicPort

namespace FormalRV.CompilerExportTests.MagicPort

open FormalRV.QParamQEC.Syntax
open FormalRV.QParamPPM
open FormalRV.Compile.TranslationValidation

private def firstMeasurement : QParamPPMAST → List PFactorS
  | .meas q _ => [⟨q, .z, .q⟩]
  | .measP fs _ => fs
  | .app a b => match firstMeasurement a with
      | [] => firstMeasurement b
      | fs => fs
  | _ => []

private def checkLocal (src : QParamPPMAST) (prog : Prog) (e : Environment) : Bool :=
  match target.codes with
  | [] => false
  | code :: _ => checkMeasurement code target.mergedDecls e (firstMeasurement src)
      (prog.spine.take 8 |>.foldr Prog.seq .skip)

private def checkBodyLocal (offset : Nat := 0) (e : Environment := {}) : Bool :=
  match source.progBody with
  | none => false
  | some src => checkLocal src (target.body.spine.drop offset |>.foldr Prog.seq .skip) e

private def checkOutcomeSelector : Bool :=
  match readPrefix target.body.spine with
  | some (p, [.stmt (.condFrame [s] _)]) => p.checkSelector {} s
  | _ => false

private def checkSecondWithHistory : Bool :=
  match target.codes, readPrefix target.body.spine with
  | code :: _, some (first, rest) =>
    match readPrefix rest with
    | some (second, _) =>
      let e : Environment := {
        usedAncilla := [first.allocatedData.at {}, first.allocatedChecks.at {}] ++
          first.extraction.eanc.toList.map (fun b ↦ b.at {})
        usedRecord := [first.merged.mout.at {}]
        usedSyndrome := [first.extraction.edst.at {}] }
      second.check code target.mergedDecls e
    | _ => false
  | _, _ => false

theorem first_prepared_port_measurement : checkBodyLocal 2
  { ancilla := fun i ↦ if i = 7 then some ("LogicalAncilla", 0, 0) else none } = true := by decide
#verify_clean first_prepared_port_measurement

theorem complete_traversal_check :
  FormalRV.Compile.ValidationTraversal.checkFile source target {} = true := by decide
#verify_clean complete_traversal_check



end FormalRV.CompilerExportTests.MagicPort


/-!
# Compiler artifact `FormalRV.CompilerExportTests.LP2SameBlock`

Generated from the actual OCaml source and target ASTs.
No compilation rule is replayed here, and loops and calls are not expanded.
The exporter, the source parser and the association of raw text with tree are trusted
boundaries.
-/

namespace FormalRV.CompilerExportTests.LP2SameBlock

def source : FormalRV.QParamQEC.Syntax.SourceFile :=
  { params := [], gadgets := [], progQubits := (some (.lit 3)), progBits := (some (.lit 8)), progBody := (some (.app (.measP [{ qubit := (.lit 0), kind := .x, reg := .q }, { qubit := (.lit 1), kind := .x, reg := .q }] { idx := (.lit 0), reg := .c }) (.cond { idx := (.lit 0), reg := .c } (.frameP [{ qubit := (.lit 0), kind := .x, reg := .q }])))), codeDecl := (some ("lp2", 3)), witnessDecl := none, codes := [] }

def target : FormalRV.QParamQEC.Syntax.File :=
  { params := [], witness := [], codes := [{ name := "LP2", n := 6, k := 2, d := 2, stabs := [(.uniform .x [0, 1, 2, 3]), (.uniform .x [2, 3, 4, 5]), (.uniform .z [0, 1, 2, 3]), (.uniform .z [2, 3, 4, 5])], logX := [(.uniform .x [0, 1]), (.uniform .x [1, 2, 4])], logZ := [(.uniform .z [0, 2, 4]), (.uniform .z [0, 1])] }], mergedDecls := [("merged2", "LP2", 2)], gadgets := [], progFormals := [(.fam "LP2" (.lit 2) "LogicData"), (.fam "LP2" (.lit 0) "LogicalAncilla")], progQ := (some (.lit 2)), progC := (some (.lit 8)), progAnc := (some (.lit 13)), body := (.seq (.seq (.seq (.seq (.stmt (.alloc .phys { lo := (.lit 0), hi := (.lit 1) })) (.stmt (.prepPlus { lo := (.lit 0), hi := (.lit 1) }))) (.stmt (.alloc .phys { lo := (.lit 1), hi := (.lit 5) }))) (.seq (.seq (.seq (.seq (.stmt (.mergeOp [{ lfam := "LogicData", patch := (.lit 0), logical := (.lit 0), lkind := .x, boundDepth := 0 }, { lfam := "LogicData", patch := (.lit 0), logical := (.lit 1), lkind := .x, boundDepth := 0 }] (some { mty := "merged2", mname := "LogicDataMerged0", manc := { lo := (.lit 0), hi := (.lit 1) }, mcheckAnc := { lo := (.lit 1), hi := (.lit 5) }, mout := { lo := (.lit 0), hi := (.lit 4) }, mcommuting := true }))) (.stmt (.extract (.lit 2) (some { eblk := { fam := "LogicDataMerged0", blk := (.lit 0), log := (.lit 0) }, edst := { lo := (.lit 0), hi := (.lit 8) }, eblocks := 2, eanc := (some { lo := (.lit 5), hi := (.lit 13) }), eparents := (some [{ lfam := "LogicData", patch := (.lit 0), logical := (.lit 0), lkind := .x, boundDepth := 0 }, { lfam := "LogicData", patch := (.lit 0), logical := (.lit 1), lkind := .x, boundDepth := 0 }]) })))) (.stmt (.decode (.lit 2) (some (.cSyn, { lo := (.lit 0), hi := (.lit 8) }))))) (.stmt (.decode (.lit 2) (some (.cRec, { lo := (.lit 0), hi := (.lit 4) }))))) (.stmt (.split (some { sblk := "LogicDataMerged0", yields := [{ lfam := "LogicData", patch := (.lit 0), logical := (.lit 0), lkind := .x, boundDepth := 0 }, { lfam := "LogicData", patch := (.lit 0), logical := (.lit 1), lkind := .x, boundDepth := 0 }] }))))) (.stmt (.condFrame [(.bits .cRec { lo := (.lit 2), hi := (.lit 4) } 0)] [{ lfam := "LogicData", patch := (.lit 0), logical := (.lit 0), lkind := .x, boundDepth := 0 }]))), ftotals := { tBits := (.lit 8), tAnc := (.lit 13), tQubits := (.lit 1) } }

def sourceText : Option String :=
  none

def qecText : String :=
  "\ncodes:\n  LP2 [[6,2,2]]:\n    stab    X[0]X[1]X[2]X[3]\n    stab    X[2]X[3]X[4]X[5]\n    stab    Z[0]Z[1]Z[2]Z[3]\n    stab    Z[2]Z[3]Z[4]Z[5]\n    logX[0] X[0]X[1]\n    logX[1] X[1]X[2]X[4]\n    logZ[0] Z[0]Z[2]Z[4]\n    logZ[1] Z[0]Z[1]\n  merged2 = canonical_product base=LP2 factors=2 requires=commuting_factors(P) blocks=distinct(family,block) n=sum(n)+1 k=sum(k)-rank(P_mod_base_checks) distance=unclaimed ancillas=1 checks=(base_checks,P*X[a],X[a]) check_signs=decoded_outcomes check_scope=(P*X[a],X[a]) check_prepare=|+> check_read=X split=Z\n\nprogram[LogicData: 2, c: 8, ancilla: 13] (LP2[2] LogicData, LP2[0] LogicalAncilla):\n  alloc ancilla[0,1)\n  prepare |+> -> ancilla[0,1)\n  alloc ancilla[1,5)\n  merged2 LogicDataMerged0 = merge X[LogicData[0][0]] X[LogicData[0][1]] with ancilla[0,1) checks ancilla[1,5) -> c[0,4) commuting=proved\n  extract LogicDataMerged0[0][0] rounds=2 using ancilla[5,13) -> syndrome[0,8)\n  decode rounds=2 syndrome[0,8)\n  decode rounds=2 c[0,4)\n  X[LogicData[0][0]] X[LogicData[0][1]] = split LogicDataMerged0\n  frame on c[2,4) X[LogicData[0][0]]\n\nresource { merges: 1, extracts: 1, decodes: 2, allocs: 2, magic: 0, frames: 1, ppmrots: 0, log_meas: 0, calls: 0, loops: 0, guards: 0, preps: 0 }\n"

end FormalRV.CompilerExportTests.LP2SameBlock

namespace FormalRV.CompilerExportTests.LP2SameBlock

open FormalRV.QParamQEC.Syntax
open FormalRV.QParamPPM
open FormalRV.Compile.TranslationValidation

private def firstMeasurement : QParamPPMAST → List PFactorS
  | .meas q _ => [⟨q, .z, .q⟩]
  | .measP fs _ => fs
  | .app a b => match firstMeasurement a with
      | [] => firstMeasurement b
      | fs => fs
  | _ => []

private def checkLocal (src : QParamPPMAST) (prog : Prog) (e : Environment) : Bool :=
  match target.codes with
  | [] => false
  | code :: _ => checkMeasurement code target.mergedDecls e (firstMeasurement src)
      (prog.spine.take 8 |>.foldr Prog.seq .skip)

private def checkBodyLocal (offset : Nat := 0) (e : Environment := {}) : Bool :=
  match source.progBody with
  | none => false
  | some src => checkLocal src (target.body.spine.drop offset |>.foldr Prog.seq .skip) e

private def checkOutcomeSelector : Bool :=
  match readPrefix target.body.spine with
  | some (p, [.stmt (.condFrame [s] _)]) => p.checkSelector {} s
  | _ => false

private def checkSecondWithHistory : Bool :=
  match target.codes, readPrefix target.body.spine with
  | code :: _, some (first, rest) =>
    match readPrefix rest with
    | some (second, _) =>
      let e : Environment := {
        usedAncilla := [first.allocatedData.at {}, first.allocatedChecks.at {}] ++
          first.extraction.eanc.toList.map (fun b ↦ b.at {})
        usedRecord := [first.merged.mout.at {}]
        usedSyndrome := [first.extraction.edst.at {}] }
      second.check code target.mergedDecls e
    | _ => false
  | _, _ => false

theorem local_check : checkBodyLocal = true := by decide
#verify_clean local_check

theorem complete_traversal_check :
  FormalRV.Compile.ValidationTraversal.checkFile source target {} = true := by decide
#verify_clean complete_traversal_check



end FormalRV.CompilerExportTests.LP2SameBlock


/-!
# Compiler artifact `FormalRV.CompilerExportTests.CCZPort`

Generated from the actual OCaml source and target ASTs.
No compilation rule is replayed here, and loops and calls are not expanded.
The exporter, the source parser and the association of raw text with tree are trusted
boundaries.
-/

namespace FormalRV.CompilerExportTests.CCZPort

def source : FormalRV.QParamQEC.Syntax.SourceFile :=
  { params := [], gadgets := [], progQubits := (some (.lit 3)), progBits := (some (.lit 8)), progBody := (some (.app (.prepMagic .cczState (.lit 7)) (.measP [{ qubit := (.lit 0), kind := .z, reg := .q }, { qubit := (.lit 9), kind := .z, reg := .anc }] { idx := (.lit 0), reg := .c }))), codeDecl := (some ("surface", 3)), witnessDecl := none, codes := [] }

def target : FormalRV.QParamQEC.Syntax.File :=
  { params := [], witness := [], codes := [{ name := "Surface", n := 9, k := 1, d := 3, stabs := [(.uniform .x [1, 2]), (.uniform .x [0, 1, 3, 4]), (.uniform .x [4, 5, 7, 8]), (.uniform .x [6, 7]), (.uniform .z [0, 3]), (.uniform .z [1, 2, 4, 5]), (.uniform .z [3, 4, 6, 7]), (.uniform .z [5, 8])], logX := [(.uniform .x [0, 3, 6])], logZ := [(.uniform .z [0, 1, 2])] }], mergedDecls := [("merged2", "Surface", 2)], gadgets := [], progFormals := [(.fam "Surface" (.lit 3) "LogicData"), (.fam "Surface" (.lit 3) "LogicalAncilla")], progQ := (some (.lit 3)), progC := (some (.lit 48)), progAnc := (some (.lit 55)), body := (.seq (.seq (.stmt (.alloc .logical { lo := (.lit 0), hi := (.lit 3) })) (.stmt (.magic .cczState (.lit 1) (some { lo := (.lit 0), hi := (.lit 3) })))) (.seq (.seq (.seq (.stmt (.alloc .phys { lo := (.lit 0), hi := (.lit 1) })) (.stmt (.prepPlus { lo := (.lit 0), hi := (.lit 1) }))) (.stmt (.alloc .phys { lo := (.lit 1), hi := (.lit 7) }))) (.seq (.seq (.seq (.seq (.stmt (.mergeOp [{ lfam := "LogicData", patch := (.lit 0), logical := (.lit 0), lkind := .z, boundDepth := 0 }, { lfam := "LogicalAncilla", patch := (.lit 2), logical := (.lit 0), lkind := .z, boundDepth := 0 }] (some { mty := "merged2", mname := "LogicDataMerged0", manc := { lo := (.lit 0), hi := (.lit 1) }, mcheckAnc := { lo := (.lit 1), hi := (.lit 7) }, mout := { lo := (.lit 0), hi := (.lit 6) }, mcommuting := true }))) (.stmt (.extract (.lit 3) (some { eblk := { fam := "LogicDataMerged0", blk := (.lit 0), log := (.lit 0) }, edst := { lo := (.lit 0), hi := (.lit 48) }, eblocks := 2, eanc := (some { lo := (.lit 7), hi := (.lit 55) }), eparents := (some [{ lfam := "LogicData", patch := (.lit 0), logical := (.lit 0), lkind := .z, boundDepth := 0 }, { lfam := "LogicalAncilla", patch := (.lit 2), logical := (.lit 0), lkind := .z, boundDepth := 0 }]) })))) (.stmt (.decode (.lit 3) (some (.cSyn, { lo := (.lit 0), hi := (.lit 48) }))))) (.stmt (.decode (.lit 3) (some (.cRec, { lo := (.lit 0), hi := (.lit 6) }))))) (.stmt (.split (some { sblk := "LogicDataMerged0", yields := [{ lfam := "LogicData", patch := (.lit 0), logical := (.lit 0), lkind := .z, boundDepth := 0 }, { lfam := "LogicalAncilla", patch := (.lit 2), logical := (.lit 0), lkind := .z, boundDepth := 0 }] })))))), ftotals := { tBits := (.lit 48), tAnc := (.lit 55), tQubits := (.lit 2) } }

def sourceText : Option String :=
  none

def qecText : String :=
  "\ncodes:\n  Surface [[9,1,3]]:\n    stab    X[1]X[2]\n    stab    X[0]X[1]X[3]X[4]\n    stab    X[4]X[5]X[7]X[8]\n    stab    X[6]X[7]\n    stab    Z[0]Z[3]\n    stab    Z[1]Z[2]Z[4]Z[5]\n    stab    Z[3]Z[4]Z[6]Z[7]\n    stab    Z[5]Z[8]\n    logX[0] X[0]X[3]X[6]\n    logZ[0] Z[0]Z[1]Z[2]\n  merged2 = canonical_product base=Surface factors=2 requires=commuting_factors(P) blocks=distinct(family,block) n=sum(n)+1 k=sum(k)-rank(P_mod_base_checks) distance=unclaimed ancillas=1 checks=(base_checks,P*X[a],X[a]) check_signs=decoded_outcomes check_scope=(P*X[a],X[a]) check_prepare=|+> check_read=X split=Z\n\nprogram[LogicData: 3, c: 48, ancilla: 55] (Surface[3] LogicData, Surface[3] LogicalAncilla):\n  alloc LogicalAncilla[0,3)\n  1 magic |CCZ> -> LogicalAncilla[0,3)\n  alloc ancilla[0,1)\n  prepare |+> -> ancilla[0,1)\n  alloc ancilla[1,7)\n  merged2 LogicDataMerged0 = merge Z[LogicData[0][0]] Z[LogicalAncilla[2][0]] with ancilla[0,1) checks ancilla[1,7) -> c[0,6) commuting=proved\n  extract LogicDataMerged0[0][0] rounds=3 using ancilla[7,55) -> syndrome[0,48)\n  decode rounds=3 syndrome[0,48)\n  decode rounds=3 c[0,6)\n  Z[LogicData[0][0]] Z[LogicalAncilla[2][0]] = split LogicDataMerged0\n\nresource { merges: 1, extracts: 1, decodes: 2, allocs: 3, magic: 1, frames: 0, ppmrots: 0, log_meas: 0, calls: 0, loops: 0, guards: 0, preps: 0 }\n"

end FormalRV.CompilerExportTests.CCZPort

namespace FormalRV.CompilerExportTests.CCZPort

open FormalRV.QParamQEC.Syntax
open FormalRV.QParamPPM
open FormalRV.Compile.TranslationValidation

private def firstMeasurement : QParamPPMAST → List PFactorS
  | .meas q _ => [⟨q, .z, .q⟩]
  | .measP fs _ => fs
  | .app a b => match firstMeasurement a with
      | [] => firstMeasurement b
      | fs => fs
  | _ => []

private def checkLocal (src : QParamPPMAST) (prog : Prog) (e : Environment) : Bool :=
  match target.codes with
  | [] => false
  | code :: _ => checkMeasurement code target.mergedDecls e (firstMeasurement src)
      (prog.spine.take 8 |>.foldr Prog.seq .skip)

private def checkBodyLocal (offset : Nat := 0) (e : Environment := {}) : Bool :=
  match source.progBody with
  | none => false
  | some src => checkLocal src (target.body.spine.drop offset |>.foldr Prog.seq .skip) e

private def checkOutcomeSelector : Bool :=
  match readPrefix target.body.spine with
  | some (p, [.stmt (.condFrame [s] _)]) => p.checkSelector {} s
  | _ => false

private def checkSecondWithHistory : Bool :=
  match target.codes, readPrefix target.body.spine with
  | code :: _, some (first, rest) =>
    match readPrefix rest with
    | some (second, _) =>
      let e : Environment := {
        usedAncilla := [first.allocatedData.at {}, first.allocatedChecks.at {}] ++
          first.extraction.eanc.toList.map (fun b ↦ b.at {})
        usedRecord := [first.merged.mout.at {}]
        usedSyndrome := [first.extraction.edst.at {}] }
      second.check code target.mergedDecls e
    | _ => false
  | _, _ => false

-- Serialization coverage only: the current local measurement checker does not certify this change.

theorem complete_traversal_check :
  FormalRV.Compile.ValidationTraversal.checkFile source target {} = true := by decide
#verify_clean complete_traversal_check



end FormalRV.CompilerExportTests.CCZPort


/-!
# Compiler artifact `FormalRV.CompilerExportTests.SteaneTwoBlockY`

Generated from the actual OCaml source and target ASTs.
No compilation rule is replayed here, and loops and calls are not expanded.
The exporter, the source parser and the association of raw text with tree are trusted
boundaries.
-/

namespace FormalRV.CompilerExportTests.SteaneTwoBlockY

def source : FormalRV.QParamQEC.Syntax.SourceFile :=
  { params := [], gadgets := [], progQubits := (some (.lit 3)), progBits := (some (.lit 8)), progBody := (some (.app (.measP [{ qubit := (.lit 0), kind := .y, reg := .q }, { qubit := (.lit 1), kind := .z, reg := .q }] { idx := (.lit 0), reg := .c }) (.cond { idx := (.lit 0), reg := .c } (.frameP [{ qubit := (.lit 1), kind := .x, reg := .q }])))), codeDecl := (some ("steane", 3)), witnessDecl := none, codes := [] }

def target : FormalRV.QParamQEC.Syntax.File :=
  { params := [], witness := [], codes := [{ name := "Steane", n := 7, k := 1, d := 3, stabs := [(.uniform .x [3, 4, 5, 6]), (.uniform .x [1, 2, 5, 6]), (.uniform .x [0, 2, 4, 6]), (.uniform .z [3, 4, 5, 6]), (.uniform .z [1, 2, 5, 6]), (.uniform .z [0, 2, 4, 6])], logX := [(.uniform .x [0, 1, 2])], logZ := [(.uniform .z [0, 1, 2])] }], mergedDecls := [("merged2", "Steane", 2)], gadgets := [], progFormals := [(.fam "Steane" (.lit 3) "LogicData"), (.fam "Steane" (.lit 0) "LogicalAncilla")], progQ := (some (.lit 3)), progC := (some (.lit 36)), progAnc := (some (.lit 43)), body := (.seq (.seq (.seq (.seq (.stmt (.alloc .phys { lo := (.lit 0), hi := (.lit 1) })) (.stmt (.prepPlus { lo := (.lit 0), hi := (.lit 1) }))) (.stmt (.alloc .phys { lo := (.lit 1), hi := (.lit 7) }))) (.seq (.seq (.seq (.seq (.stmt (.mergeOp [{ lfam := "LogicData", patch := (.lit 0), logical := (.lit 0), lkind := .y, boundDepth := 0 }, { lfam := "LogicData", patch := (.lit 1), logical := (.lit 0), lkind := .z, boundDepth := 0 }] (some { mty := "merged2", mname := "LogicDataMerged0", manc := { lo := (.lit 0), hi := (.lit 1) }, mcheckAnc := { lo := (.lit 1), hi := (.lit 7) }, mout := { lo := (.lit 0), hi := (.lit 6) }, mcommuting := true }))) (.stmt (.extract (.lit 3) (some { eblk := { fam := "LogicDataMerged0", blk := (.lit 0), log := (.lit 0) }, edst := { lo := (.lit 0), hi := (.lit 36) }, eblocks := 2, eanc := (some { lo := (.lit 7), hi := (.lit 43) }), eparents := (some [{ lfam := "LogicData", patch := (.lit 0), logical := (.lit 0), lkind := .y, boundDepth := 0 }, { lfam := "LogicData", patch := (.lit 1), logical := (.lit 0), lkind := .z, boundDepth := 0 }]) })))) (.stmt (.decode (.lit 3) (some (.cSyn, { lo := (.lit 0), hi := (.lit 36) }))))) (.stmt (.decode (.lit 3) (some (.cRec, { lo := (.lit 0), hi := (.lit 6) }))))) (.stmt (.split (some { sblk := "LogicDataMerged0", yields := [{ lfam := "LogicData", patch := (.lit 0), logical := (.lit 0), lkind := .y, boundDepth := 0 }, { lfam := "LogicData", patch := (.lit 1), logical := (.lit 0), lkind := .z, boundDepth := 0 }] }))))) (.stmt (.condFrame [(.bits .cRec { lo := (.lit 4), hi := (.lit 6) } 0)] [{ lfam := "LogicData", patch := (.lit 1), logical := (.lit 0), lkind := .x, boundDepth := 0 }]))), ftotals := { tBits := (.lit 36), tAnc := (.lit 43), tQubits := (.lit 2) } }

def sourceText : Option String :=
  none

def qecText : String :=
  "\ncodes:\n  Steane [[7,1,3]]:\n    stab    X[3]X[4]X[5]X[6]\n    stab    X[1]X[2]X[5]X[6]\n    stab    X[0]X[2]X[4]X[6]\n    stab    Z[3]Z[4]Z[5]Z[6]\n    stab    Z[1]Z[2]Z[5]Z[6]\n    stab    Z[0]Z[2]Z[4]Z[6]\n    logX[0] X[0]X[1]X[2]\n    logZ[0] Z[0]Z[1]Z[2]\n  merged2 = canonical_product base=Steane factors=2 requires=commuting_factors(P) blocks=distinct(family,block) n=sum(n)+1 k=sum(k)-rank(P_mod_base_checks) distance=unclaimed ancillas=1 checks=(base_checks,P*X[a],X[a]) check_signs=decoded_outcomes check_scope=(P*X[a],X[a]) check_prepare=|+> check_read=X split=Z\n\nprogram[LogicData: 3, c: 36, ancilla: 43] (Steane[3] LogicData, Steane[0] LogicalAncilla):\n  alloc ancilla[0,1)\n  prepare |+> -> ancilla[0,1)\n  alloc ancilla[1,7)\n  merged2 LogicDataMerged0 = merge Y[LogicData[0][0]] Z[LogicData[1][0]] with ancilla[0,1) checks ancilla[1,7) -> c[0,6) commuting=proved\n  extract LogicDataMerged0[0][0] rounds=3 using ancilla[7,43) -> syndrome[0,36)\n  decode rounds=3 syndrome[0,36)\n  decode rounds=3 c[0,6)\n  Y[LogicData[0][0]] Z[LogicData[1][0]] = split LogicDataMerged0\n  frame on c[4,6) X[LogicData[1][0]]\n\nresource { merges: 1, extracts: 1, decodes: 2, allocs: 2, magic: 0, frames: 1, ppmrots: 0, log_meas: 0, calls: 0, loops: 0, guards: 0, preps: 0 }\n"

end FormalRV.CompilerExportTests.SteaneTwoBlockY

namespace FormalRV.CompilerExportTests.SteaneTwoBlockY

open FormalRV.QParamQEC.Syntax
open FormalRV.QParamPPM
open FormalRV.Compile.TranslationValidation

private def firstMeasurement : QParamPPMAST → List PFactorS
  | .meas q _ => [⟨q, .z, .q⟩]
  | .measP fs _ => fs
  | .app a b => match firstMeasurement a with
      | [] => firstMeasurement b
      | fs => fs
  | _ => []

private def checkLocal (src : QParamPPMAST) (prog : Prog) (e : Environment) : Bool :=
  match target.codes with
  | [] => false
  | code :: _ => checkMeasurement code target.mergedDecls e (firstMeasurement src)
      (prog.spine.take 8 |>.foldr Prog.seq .skip)

private def checkBodyLocal (offset : Nat := 0) (e : Environment := {}) : Bool :=
  match source.progBody with
  | none => false
  | some src => checkLocal src (target.body.spine.drop offset |>.foldr Prog.seq .skip) e

private def checkOutcomeSelector : Bool :=
  match readPrefix target.body.spine with
  | some (p, [.stmt (.condFrame [s] _)]) => p.checkSelector {} s
  | _ => false

private def checkSecondWithHistory : Bool :=
  match target.codes, readPrefix target.body.spine with
  | code :: _, some (first, rest) =>
    match readPrefix rest with
    | some (second, _) =>
      let e : Environment := {
        usedAncilla := [first.allocatedData.at {}, first.allocatedChecks.at {}] ++
          first.extraction.eanc.toList.map (fun b ↦ b.at {})
        usedRecord := [first.merged.mout.at {}]
        usedSyndrome := [first.extraction.edst.at {}] }
      second.check code target.mergedDecls e
    | _ => false
  | _, _ => false

theorem local_check : checkBodyLocal = true := by decide
#verify_clean local_check

theorem complete_traversal_check :
  FormalRV.Compile.ValidationTraversal.checkFile source target {} = true := by decide
#verify_clean complete_traversal_check



end FormalRV.CompilerExportTests.SteaneTwoBlockY


/-!
# Compiler artifact `FormalRV.CompilerExportTests.LP2ThreeLogicalProduct`

Generated from the actual OCaml source and target ASTs.
No compilation rule is replayed here, and loops and calls are not expanded.
The exporter, the source parser and the association of raw text with tree are trusted
boundaries.
-/

namespace FormalRV.CompilerExportTests.LP2ThreeLogicalProduct

def source : FormalRV.QParamQEC.Syntax.SourceFile :=
  { params := [], gadgets := [], progQubits := (some (.lit 3)), progBits := (some (.lit 8)), progBody := (some (.app (.measP [{ qubit := (.lit 0), kind := .x, reg := .q }, { qubit := (.lit 1), kind := .y, reg := .q }, { qubit := (.lit 2), kind := .z, reg := .q }] { idx := (.lit 0), reg := .c }) (.cond { idx := (.lit 0), reg := .c } (.frameP [{ qubit := (.lit 2), kind := .x, reg := .q }])))), codeDecl := (some ("lp2", 3)), witnessDecl := none, codes := [] }

def target : FormalRV.QParamQEC.Syntax.File :=
  { params := [], witness := [], codes := [{ name := "LP2", n := 6, k := 2, d := 2, stabs := [(.uniform .x [0, 1, 2, 3]), (.uniform .x [2, 3, 4, 5]), (.uniform .z [0, 1, 2, 3]), (.uniform .z [2, 3, 4, 5])], logX := [(.uniform .x [0, 1]), (.uniform .x [1, 2, 4])], logZ := [(.uniform .z [0, 2, 4]), (.uniform .z [0, 1])] }], mergedDecls := [("merged3", "LP2", 3)], gadgets := [], progFormals := [(.fam "LP2" (.lit 2) "LogicData"), (.fam "LP2" (.lit 0) "LogicalAncilla")], progQ := (some (.lit 2)), progC := (some (.lit 16)), progAnc := (some (.lit 21)), body := (.seq (.seq (.seq (.seq (.stmt (.alloc .phys { lo := (.lit 0), hi := (.lit 1) })) (.stmt (.prepPlus { lo := (.lit 0), hi := (.lit 1) }))) (.stmt (.alloc .phys { lo := (.lit 1), hi := (.lit 5) }))) (.seq (.seq (.seq (.seq (.stmt (.mergeOp [{ lfam := "LogicData", patch := (.lit 0), logical := (.lit 0), lkind := .x, boundDepth := 0 }, { lfam := "LogicData", patch := (.lit 0), logical := (.lit 1), lkind := .y, boundDepth := 0 }, { lfam := "LogicData", patch := (.lit 1), logical := (.lit 0), lkind := .z, boundDepth := 0 }] (some { mty := "merged3", mname := "LogicDataMerged0", manc := { lo := (.lit 0), hi := (.lit 1) }, mcheckAnc := { lo := (.lit 1), hi := (.lit 5) }, mout := { lo := (.lit 0), hi := (.lit 4) }, mcommuting := true }))) (.stmt (.extract (.lit 2) (some { eblk := { fam := "LogicDataMerged0", blk := (.lit 0), log := (.lit 0) }, edst := { lo := (.lit 0), hi := (.lit 16) }, eblocks := 3, eanc := (some { lo := (.lit 5), hi := (.lit 21) }), eparents := (some [{ lfam := "LogicData", patch := (.lit 0), logical := (.lit 0), lkind := .x, boundDepth := 0 }, { lfam := "LogicData", patch := (.lit 0), logical := (.lit 1), lkind := .y, boundDepth := 0 }, { lfam := "LogicData", patch := (.lit 1), logical := (.lit 0), lkind := .z, boundDepth := 0 }]) })))) (.stmt (.decode (.lit 2) (some (.cSyn, { lo := (.lit 0), hi := (.lit 16) }))))) (.stmt (.decode (.lit 2) (some (.cRec, { lo := (.lit 0), hi := (.lit 4) }))))) (.stmt (.split (some { sblk := "LogicDataMerged0", yields := [{ lfam := "LogicData", patch := (.lit 0), logical := (.lit 0), lkind := .x, boundDepth := 0 }, { lfam := "LogicData", patch := (.lit 0), logical := (.lit 1), lkind := .y, boundDepth := 0 }, { lfam := "LogicData", patch := (.lit 1), logical := (.lit 0), lkind := .z, boundDepth := 0 }] }))))) (.stmt (.condFrame [(.bits .cRec { lo := (.lit 2), hi := (.lit 4) } 0)] [{ lfam := "LogicData", patch := (.lit 1), logical := (.lit 0), lkind := .x, boundDepth := 0 }]))), ftotals := { tBits := (.lit 16), tAnc := (.lit 21), tQubits := (.lit 2) } }

def sourceText : Option String :=
  none

def qecText : String :=
  "\ncodes:\n  LP2 [[6,2,2]]:\n    stab    X[0]X[1]X[2]X[3]\n    stab    X[2]X[3]X[4]X[5]\n    stab    Z[0]Z[1]Z[2]Z[3]\n    stab    Z[2]Z[3]Z[4]Z[5]\n    logX[0] X[0]X[1]\n    logX[1] X[1]X[2]X[4]\n    logZ[0] Z[0]Z[2]Z[4]\n    logZ[1] Z[0]Z[1]\n  merged3 = canonical_product base=LP2 factors=3 requires=commuting_factors(P) blocks=distinct(family,block) n=sum(n)+1 k=sum(k)-rank(P_mod_base_checks) distance=unclaimed ancillas=1 checks=(base_checks,P*X[a],X[a]) check_signs=decoded_outcomes check_scope=(P*X[a],X[a]) check_prepare=|+> check_read=X split=Z\n\nprogram[LogicData: 2, c: 16, ancilla: 21] (LP2[2] LogicData, LP2[0] LogicalAncilla):\n  alloc ancilla[0,1)\n  prepare |+> -> ancilla[0,1)\n  alloc ancilla[1,5)\n  merged3 LogicDataMerged0 = merge X[LogicData[0][0]] Y[LogicData[0][1]] Z[LogicData[1][0]] with ancilla[0,1) checks ancilla[1,5) -> c[0,4) commuting=proved\n  extract LogicDataMerged0[0][0] rounds=2 using ancilla[5,21) -> syndrome[0,16)\n  decode rounds=2 syndrome[0,16)\n  decode rounds=2 c[0,4)\n  X[LogicData[0][0]] Y[LogicData[0][1]] Z[LogicData[1][0]] = split LogicDataMerged0\n  frame on c[2,4) X[LogicData[1][0]]\n\nresource { merges: 1, extracts: 1, decodes: 2, allocs: 2, magic: 0, frames: 1, ppmrots: 0, log_meas: 0, calls: 0, loops: 0, guards: 0, preps: 0 }\n"

end FormalRV.CompilerExportTests.LP2ThreeLogicalProduct

namespace FormalRV.CompilerExportTests.LP2ThreeLogicalProduct

open FormalRV.QParamQEC.Syntax
open FormalRV.QParamPPM
open FormalRV.Compile.TranslationValidation

private def firstMeasurement : QParamPPMAST → List PFactorS
  | .meas q _ => [⟨q, .z, .q⟩]
  | .measP fs _ => fs
  | .app a b => match firstMeasurement a with
      | [] => firstMeasurement b
      | fs => fs
  | _ => []

private def checkLocal (src : QParamPPMAST) (prog : Prog) (e : Environment) : Bool :=
  match target.codes with
  | [] => false
  | code :: _ => checkMeasurement code target.mergedDecls e (firstMeasurement src)
      (prog.spine.take 8 |>.foldr Prog.seq .skip)

private def checkBodyLocal (offset : Nat := 0) (e : Environment := {}) : Bool :=
  match source.progBody with
  | none => false
  | some src => checkLocal src (target.body.spine.drop offset |>.foldr Prog.seq .skip) e

private def checkOutcomeSelector : Bool :=
  match readPrefix target.body.spine with
  | some (p, [.stmt (.condFrame [s] _)]) => p.checkSelector {} s
  | _ => false

private def checkSecondWithHistory : Bool :=
  match target.codes, readPrefix target.body.spine with
  | code :: _, some (first, rest) =>
    match readPrefix rest with
    | some (second, _) =>
      let e : Environment := {
        usedAncilla := [first.allocatedData.at {}, first.allocatedChecks.at {}] ++
          first.extraction.eanc.toList.map (fun b ↦ b.at {})
        usedRecord := [first.merged.mout.at {}]
        usedSyndrome := [first.extraction.edst.at {}] }
      second.check code target.mergedDecls e
    | _ => false
  | _, _ => false

theorem local_check : checkBodyLocal = true := by decide
#verify_clean local_check

theorem complete_traversal_check :
  FormalRV.Compile.ValidationTraversal.checkFile source target {} = true := by decide
#verify_clean complete_traversal_check



end FormalRV.CompilerExportTests.LP2ThreeLogicalProduct


/-!
# Compiler artifact `FormalRV.CompilerExportTests.SymbolicRotation`

Generated from the actual OCaml source and target ASTs.
No compilation rule is replayed here, and loops and calls are not expanded.
The exporter, the source parser and the association of raw text with tree are trusted
boundaries.
-/

namespace FormalRV.CompilerExportTests.SymbolicRotation

def source : FormalRV.QParamQEC.Syntax.SourceFile :=
  { params := ["e", "cost", "a", "c"], gadgets := [], progQubits := (some (.lit 3)), progBits := (some (.lit 8)), progBody := (some (.ppmRot true [{ qubit := (.lit 0), kind := .z, reg := .q }] (.var "e") (.var "cost") (.lit 0) (.var "a") (.lit 0) (.var "c"))), codeDecl := (some ("surface", 3)), witnessDecl := none, codes := [] }

def target : FormalRV.QParamQEC.Syntax.File :=
  { params := ["e", "cost", "a", "c"], witness := [], codes := [{ name := "Surface", n := 9, k := 1, d := 3, stabs := [(.uniform .x [1, 2]), (.uniform .x [0, 1, 3, 4]), (.uniform .x [4, 5, 7, 8]), (.uniform .x [6, 7]), (.uniform .z [0, 3]), (.uniform .z [1, 2, 4, 5]), (.uniform .z [3, 4, 6, 7]), (.uniform .z [5, 8])], logX := [(.uniform .x [0, 3, 6])], logZ := [(.uniform .z [0, 1, 2])] }], mergedDecls := [], gadgets := [], progFormals := [(.fam "Surface" (.lit 3) "LogicData"), (.fam "Surface" (.lit 0) "LogicalAncilla")], progQ := (some (.lit 3)), progC := (some (.add (.lit 8) (.var "c"))), progAnc := (some (.var "a")), body := (.stmt (.ppmRot { rneg := true, raxis := [{ lfam := "LogicData", patch := (.lit 0), logical := (.lit 0), lkind := .z, boundDepth := 0 }], rcommuting := true, rexp := (.var "e"), rmagic := (.var "cost"), ranc := { lo := (.lit 0), hi := (.var "a") }, rbits := { lo := (.lit 0), hi := (.var "c") }, rrounds := (.lit 3) })), ftotals := { tBits := (.var "c"), tAnc := (.var "a"), tQubits := (.lit 1) } }

def sourceText : Option String :=
  none

def qecText : String :=
  "params  e, cost, a, c\n\ncodes:\n  Surface [[9,1,3]]:\n    stab    X[1]X[2]\n    stab    X[0]X[1]X[3]X[4]\n    stab    X[4]X[5]X[7]X[8]\n    stab    X[6]X[7]\n    stab    Z[0]Z[3]\n    stab    Z[1]Z[2]Z[4]Z[5]\n    stab    Z[3]Z[4]Z[6]Z[7]\n    stab    Z[5]Z[8]\n    logX[0] X[0]X[3]X[6]\n    logZ[0] Z[0]Z[1]Z[2]\n\nprogram[LogicData: 3, c: c + 8, ancilla: a] (Surface[3] LogicData, Surface[0] LogicalAncilla):\n  ppmrot(-pi/2^e) Z[LogicData[0][0]] with cost magic states rounds=3 ancilla[0,a) c[0,c) requires=commuting_factors(P) commuting=proved\n\nresource { merges: 0, extracts: 0, decodes: 0, allocs: 0, magic: 0, frames: 0, ppmrots: 1, log_meas: 0, calls: 0, loops: 0, guards: 0, preps: 0 }\n"

end FormalRV.CompilerExportTests.SymbolicRotation

namespace FormalRV.CompilerExportTests.SymbolicRotation

open FormalRV.QParamQEC.Syntax
open FormalRV.QParamPPM
open FormalRV.Compile.TranslationValidation

private def firstMeasurement : QParamPPMAST → List PFactorS
  | .meas q _ => [⟨q, .z, .q⟩]
  | .measP fs _ => fs
  | .app a b => match firstMeasurement a with
      | [] => firstMeasurement b
      | fs => fs
  | _ => []

private def checkLocal (src : QParamPPMAST) (prog : Prog) (e : Environment) : Bool :=
  match target.codes with
  | [] => false
  | code :: _ => checkMeasurement code target.mergedDecls e (firstMeasurement src)
      (prog.spine.take 8 |>.foldr Prog.seq .skip)

private def checkBodyLocal (offset : Nat := 0) (e : Environment := {}) : Bool :=
  match source.progBody with
  | none => false
  | some src => checkLocal src (target.body.spine.drop offset |>.foldr Prog.seq .skip) e

private def checkOutcomeSelector : Bool :=
  match readPrefix target.body.spine with
  | some (p, [.stmt (.condFrame [s] _)]) => p.checkSelector {} s
  | _ => false

private def checkSecondWithHistory : Bool :=
  match target.codes, readPrefix target.body.spine with
  | code :: _, some (first, rest) =>
    match readPrefix rest with
    | some (second, _) =>
      let e : Environment := {
        usedAncilla := [first.allocatedData.at {}, first.allocatedChecks.at {}] ++
          first.extraction.eanc.toList.map (fun b ↦ b.at {})
        usedRecord := [first.merged.mout.at {}]
        usedSyndrome := [first.extraction.edst.at {}] }
      second.check code target.mergedDecls e
    | _ => false
  | _, _ => false

-- Serialization coverage only: the current local measurement checker does not certify this change.

-- Compound adaptive injections and symbolic synthesis are not accepted by this traversal.



end FormalRV.CompilerExportTests.SymbolicRotation


/-!
# Compiler artifact `FormalRV.CompilerExportTests.ParsedMemory`

Generated from the actual OCaml source and target ASTs.
No compilation rule is replayed here, and loops and calls are not expanded.
The exporter, the source parser and the association of raw text with tree are trusted
boundaries.
-/

namespace FormalRV.CompilerExportTests.ParsedMemory

def source : FormalRV.QParamQEC.Syntax.SourceFile :=
  { params := ["n"], gadgets := [], progQubits := (some (.lit 1)), progBits := (some (.lit 1)), progBody := (some (.measP [{ qubit := (.lit 0), kind := .z, reg := .q }] { idx := (.lit 0), reg := .c })), codeDecl := (some ("surface", 3)), witnessDecl := none, codes := [] }

def target : FormalRV.QParamQEC.Syntax.File :=
  { params := ["n"], witness := [], codes := [{ name := "Surface", n := 9, k := 1, d := 3, stabs := [(.uniform .x [1, 2]), (.uniform .x [0, 1, 3, 4]), (.uniform .x [4, 5, 7, 8]), (.uniform .x [6, 7]), (.uniform .z [0, 3]), (.uniform .z [1, 2, 4, 5]), (.uniform .z [3, 4, 6, 7]), (.uniform .z [5, 8])], logX := [(.uniform .x [0, 3, 6])], logZ := [(.uniform .z [0, 1, 2])] }], mergedDecls := [("merged1", "Surface", 1)], gadgets := [], progFormals := [(.fam "Surface" (.lit 1) "LogicData"), (.fam "Surface" (.lit 0) "LogicalAncilla")], progQ := (some (.lit 1)), progC := (some (.lit 24)), progAnc := (some (.lit 31)), body := (.seq (.seq (.seq (.stmt (.alloc .phys { lo := (.lit 0), hi := (.lit 1) })) (.stmt (.prepPlus { lo := (.lit 0), hi := (.lit 1) }))) (.stmt (.alloc .phys { lo := (.lit 1), hi := (.lit 7) }))) (.seq (.seq (.seq (.seq (.stmt (.mergeOp [{ lfam := "LogicData", patch := (.lit 0), logical := (.lit 0), lkind := .z, boundDepth := 0 }] (some { mty := "merged1", mname := "LogicDataMerged0", manc := { lo := (.lit 0), hi := (.lit 1) }, mcheckAnc := { lo := (.lit 1), hi := (.lit 7) }, mout := { lo := (.lit 0), hi := (.lit 6) }, mcommuting := true }))) (.stmt (.extract (.lit 3) (some { eblk := { fam := "LogicDataMerged0", blk := (.lit 0), log := (.lit 0) }, edst := { lo := (.lit 0), hi := (.lit 24) }, eblocks := 1, eanc := (some { lo := (.lit 7), hi := (.lit 31) }), eparents := (some [{ lfam := "LogicData", patch := (.lit 0), logical := (.lit 0), lkind := .z, boundDepth := 0 }]) })))) (.stmt (.decode (.lit 3) (some (.cSyn, { lo := (.lit 0), hi := (.lit 24) }))))) (.stmt (.decode (.lit 3) (some (.cRec, { lo := (.lit 0), hi := (.lit 6) }))))) (.stmt (.split (some { sblk := "LogicDataMerged0", yields := [{ lfam := "LogicData", patch := (.lit 0), logical := (.lit 0), lkind := .z, boundDepth := 0 }] }))))), ftotals := { tBits := (.lit 24), tAnc := (.lit 31), tQubits := (.lit 1) } }

def sourceText : Option String :=
  (some "# ─────────────────────────────────────────────────────────────────────────────\n# memory — THE SMALLEST COMPLETE PROGRAM.\n#\n# One logical qubit, measured nondestructively in logical Z. The compiler adds\n# surgery ancillas, parent-code extraction, and decoding for this measurement.\n# No magic state is needed.\n#\n#     main.exe sys compiler/examples/memory.qppm -d 3 -o compiler/examples/memory.qec\n# ─────────────────────────────────────────────────────────────────────────────\n\n# The code this program is compiled against — declared by the source, not by\n# the invocation, because every derived number is a function of it.\ncode surface d=3\n\nparams  n\n\nprogram[q: 1, c: 1]:\n  measure Z data[0] -> c[0]\n")

def qecText : String :=
  "params  n\n\ncodes:\n  Surface [[9,1,3]]:\n    stab    X[1]X[2]\n    stab    X[0]X[1]X[3]X[4]\n    stab    X[4]X[5]X[7]X[8]\n    stab    X[6]X[7]\n    stab    Z[0]Z[3]\n    stab    Z[1]Z[2]Z[4]Z[5]\n    stab    Z[3]Z[4]Z[6]Z[7]\n    stab    Z[5]Z[8]\n    logX[0] X[0]X[3]X[6]\n    logZ[0] Z[0]Z[1]Z[2]\n  merged1 = canonical_product base=Surface factors=1 requires=commuting_factors(P) blocks=distinct(family,block) n=sum(n)+1 k=sum(k)-rank(P_mod_base_checks) distance=unclaimed ancillas=1 checks=(base_checks,P*X[a],X[a]) check_signs=decoded_outcomes check_scope=(P*X[a],X[a]) check_prepare=|+> check_read=X split=Z\n\nprogram[LogicData: 1, c: 24, ancilla: 31] (Surface[1] LogicData, Surface[0] LogicalAncilla):\n  alloc ancilla[0,1)\n  prepare |+> -> ancilla[0,1)\n  alloc ancilla[1,7)\n  merged1 LogicDataMerged0 = merge Z[LogicData[0][0]] with ancilla[0,1) checks ancilla[1,7) -> c[0,6) commuting=proved\n  extract LogicDataMerged0[0][0] rounds=3 using ancilla[7,31) -> syndrome[0,24)\n  decode rounds=3 syndrome[0,24)\n  decode rounds=3 c[0,6)\n  Z[LogicData[0][0]] = split LogicDataMerged0\n\nresource { merges: 1, extracts: 1, decodes: 2, allocs: 2, magic: 0, frames: 0, ppmrots: 0, log_meas: 0, calls: 0, loops: 0, guards: 0, preps: 0 }\n"

end FormalRV.CompilerExportTests.ParsedMemory

namespace FormalRV.CompilerExportTests.ParsedMemory

open FormalRV.QParamQEC.Syntax
open FormalRV.QParamPPM
open FormalRV.Compile.TranslationValidation

private def firstMeasurement : QParamPPMAST → List PFactorS
  | .meas q _ => [⟨q, .z, .q⟩]
  | .measP fs _ => fs
  | .app a b => match firstMeasurement a with
      | [] => firstMeasurement b
      | fs => fs
  | _ => []

private def checkLocal (src : QParamPPMAST) (prog : Prog) (e : Environment) : Bool :=
  match target.codes with
  | [] => false
  | code :: _ => checkMeasurement code target.mergedDecls e (firstMeasurement src)
      (prog.spine.take 8 |>.foldr Prog.seq .skip)

private def checkBodyLocal (offset : Nat := 0) (e : Environment := {}) : Bool :=
  match source.progBody with
  | none => false
  | some src => checkLocal src (target.body.spine.drop offset |>.foldr Prog.seq .skip) e

private def checkOutcomeSelector : Bool :=
  match readPrefix target.body.spine with
  | some (p, [.stmt (.condFrame [s] _)]) => p.checkSelector {} s
  | _ => false

private def checkSecondWithHistory : Bool :=
  match target.codes, readPrefix target.body.spine with
  | code :: _, some (first, rest) =>
    match readPrefix rest with
    | some (second, _) =>
      let e : Environment := {
        usedAncilla := [first.allocatedData.at {}, first.allocatedChecks.at {}] ++
          first.extraction.eanc.toList.map (fun b ↦ b.at {})
        usedRecord := [first.merged.mout.at {}]
        usedSyndrome := [first.extraction.edst.at {}] }
      second.check code target.mergedDecls e
    | _ => false
  | _, _ => false

theorem local_check : checkBodyLocal = true := by decide
#verify_clean local_check

theorem complete_traversal_check :
  FormalRV.Compile.ValidationTraversal.checkFile source target { vars := [("n", 0)] } = true := by decide
#verify_clean complete_traversal_check



end FormalRV.CompilerExportTests.ParsedMemory


/-!
# Compiler artifact `FormalRV.CompilerExportTests.ParsedMeasurement`

Generated from the actual OCaml source and target ASTs.
No compilation rule is replayed here, and loops and calls are not expanded.
The exporter, the source parser and the association of raw text with tree are trusted
boundaries.
-/

namespace FormalRV.CompilerExportTests.ParsedMeasurement

def source : FormalRV.QParamQEC.Syntax.SourceFile :=
  { params := [], gadgets := [], progQubits := (some (.lit 3)), progBits := (some (.lit 1)), progBody := (some (.app (.measP [{ qubit := (.lit 0), kind := .x, reg := .q }, { qubit := (.lit 1), kind := .y, reg := .q }, { qubit := (.lit 2), kind := .z, reg := .q }] { idx := (.lit 0), reg := .c }) (.cond { idx := (.lit 0), reg := .c } (.frameP [{ qubit := (.lit 0), kind := .z, reg := .q }])))), codeDecl := (some ("surface", 3)), witnessDecl := none, codes := [] }

def target : FormalRV.QParamQEC.Syntax.File :=
  { params := [], witness := [], codes := [{ name := "Surface", n := 9, k := 1, d := 3, stabs := [(.uniform .x [1, 2]), (.uniform .x [0, 1, 3, 4]), (.uniform .x [4, 5, 7, 8]), (.uniform .x [6, 7]), (.uniform .z [0, 3]), (.uniform .z [1, 2, 4, 5]), (.uniform .z [3, 4, 6, 7]), (.uniform .z [5, 8])], logX := [(.uniform .x [0, 3, 6])], logZ := [(.uniform .z [0, 1, 2])] }], mergedDecls := [("merged3", "Surface", 3)], gadgets := [], progFormals := [(.fam "Surface" (.lit 3) "LogicData"), (.fam "Surface" (.lit 0) "LogicalAncilla")], progQ := (some (.lit 3)), progC := (some (.lit 72)), progAnc := (some (.lit 79)), body := (.seq (.seq (.seq (.seq (.stmt (.alloc .phys { lo := (.lit 0), hi := (.lit 1) })) (.stmt (.prepPlus { lo := (.lit 0), hi := (.lit 1) }))) (.stmt (.alloc .phys { lo := (.lit 1), hi := (.lit 7) }))) (.seq (.seq (.seq (.seq (.stmt (.mergeOp [{ lfam := "LogicData", patch := (.lit 0), logical := (.lit 0), lkind := .x, boundDepth := 0 }, { lfam := "LogicData", patch := (.lit 1), logical := (.lit 0), lkind := .y, boundDepth := 0 }, { lfam := "LogicData", patch := (.lit 2), logical := (.lit 0), lkind := .z, boundDepth := 0 }] (some { mty := "merged3", mname := "LogicDataMerged0", manc := { lo := (.lit 0), hi := (.lit 1) }, mcheckAnc := { lo := (.lit 1), hi := (.lit 7) }, mout := { lo := (.lit 0), hi := (.lit 6) }, mcommuting := true }))) (.stmt (.extract (.lit 3) (some { eblk := { fam := "LogicDataMerged0", blk := (.lit 0), log := (.lit 0) }, edst := { lo := (.lit 0), hi := (.lit 72) }, eblocks := 3, eanc := (some { lo := (.lit 7), hi := (.lit 79) }), eparents := (some [{ lfam := "LogicData", patch := (.lit 0), logical := (.lit 0), lkind := .x, boundDepth := 0 }, { lfam := "LogicData", patch := (.lit 1), logical := (.lit 0), lkind := .y, boundDepth := 0 }, { lfam := "LogicData", patch := (.lit 2), logical := (.lit 0), lkind := .z, boundDepth := 0 }]) })))) (.stmt (.decode (.lit 3) (some (.cSyn, { lo := (.lit 0), hi := (.lit 72) }))))) (.stmt (.decode (.lit 3) (some (.cRec, { lo := (.lit 0), hi := (.lit 6) }))))) (.stmt (.split (some { sblk := "LogicDataMerged0", yields := [{ lfam := "LogicData", patch := (.lit 0), logical := (.lit 0), lkind := .x, boundDepth := 0 }, { lfam := "LogicData", patch := (.lit 1), logical := (.lit 0), lkind := .y, boundDepth := 0 }, { lfam := "LogicData", patch := (.lit 2), logical := (.lit 0), lkind := .z, boundDepth := 0 }] }))))) (.stmt (.condFrame [(.bits .cRec { lo := (.lit 4), hi := (.lit 6) } 0)] [{ lfam := "LogicData", patch := (.lit 0), logical := (.lit 0), lkind := .z, boundDepth := 0 }]))), ftotals := { tBits := (.lit 72), tAnc := (.lit 79), tQubits := (.lit 3) } }

def sourceText : Option String :=
  (some "# A complete adaptive measurement example for Lean translation validation.\n# All data qubits are virtual encoded qubits; no geometry is specified.\ncode surface d=3\n\nprogram[q: 3, c: 1]:\n  measure X data[0] Y data[1] Z data[2] -> c[0]\n  when c[0]:\n    frame Z data[0]\n")

def qecText : String :=
  "\ncodes:\n  Surface [[9,1,3]]:\n    stab    X[1]X[2]\n    stab    X[0]X[1]X[3]X[4]\n    stab    X[4]X[5]X[7]X[8]\n    stab    X[6]X[7]\n    stab    Z[0]Z[3]\n    stab    Z[1]Z[2]Z[4]Z[5]\n    stab    Z[3]Z[4]Z[6]Z[7]\n    stab    Z[5]Z[8]\n    logX[0] X[0]X[3]X[6]\n    logZ[0] Z[0]Z[1]Z[2]\n  merged3 = canonical_product base=Surface factors=3 requires=commuting_factors(P) blocks=distinct(family,block) n=sum(n)+1 k=sum(k)-rank(P_mod_base_checks) distance=unclaimed ancillas=1 checks=(base_checks,P*X[a],X[a]) check_signs=decoded_outcomes check_scope=(P*X[a],X[a]) check_prepare=|+> check_read=X split=Z\n\nprogram[LogicData: 3, c: 72, ancilla: 79] (Surface[3] LogicData, Surface[0] LogicalAncilla):\n  alloc ancilla[0,1)\n  prepare |+> -> ancilla[0,1)\n  alloc ancilla[1,7)\n  merged3 LogicDataMerged0 = merge X[LogicData[0][0]] Y[LogicData[1][0]] Z[LogicData[2][0]] with ancilla[0,1) checks ancilla[1,7) -> c[0,6) commuting=proved\n  extract LogicDataMerged0[0][0] rounds=3 using ancilla[7,79) -> syndrome[0,72)\n  decode rounds=3 syndrome[0,72)\n  decode rounds=3 c[0,6)\n  X[LogicData[0][0]] Y[LogicData[1][0]] Z[LogicData[2][0]] = split LogicDataMerged0\n  frame on c[4,6) Z[LogicData[0][0]]\n\nresource { merges: 1, extracts: 1, decodes: 2, allocs: 2, magic: 0, frames: 1, ppmrots: 0, log_meas: 0, calls: 0, loops: 0, guards: 0, preps: 0 }\n"

end FormalRV.CompilerExportTests.ParsedMeasurement

namespace FormalRV.CompilerExportTests.ParsedMeasurement

open FormalRV.QParamQEC.Syntax
open FormalRV.QParamPPM
open FormalRV.Compile.TranslationValidation

private def firstMeasurement : QParamPPMAST → List PFactorS
  | .meas q _ => [⟨q, .z, .q⟩]
  | .measP fs _ => fs
  | .app a b => match firstMeasurement a with
      | [] => firstMeasurement b
      | fs => fs
  | _ => []

private def checkLocal (src : QParamPPMAST) (prog : Prog) (e : Environment) : Bool :=
  match target.codes with
  | [] => false
  | code :: _ => checkMeasurement code target.mergedDecls e (firstMeasurement src)
      (prog.spine.take 8 |>.foldr Prog.seq .skip)

private def checkBodyLocal (offset : Nat := 0) (e : Environment := {}) : Bool :=
  match source.progBody with
  | none => false
  | some src => checkLocal src (target.body.spine.drop offset |>.foldr Prog.seq .skip) e

private def checkOutcomeSelector : Bool :=
  match readPrefix target.body.spine with
  | some (p, [.stmt (.condFrame [s] _)]) => p.checkSelector {} s
  | _ => false

private def checkSecondWithHistory : Bool :=
  match target.codes, readPrefix target.body.spine with
  | code :: _, some (first, rest) =>
    match readPrefix rest with
    | some (second, _) =>
      let e : Environment := {
        usedAncilla := [first.allocatedData.at {}, first.allocatedChecks.at {}] ++
          first.extraction.eanc.toList.map (fun b ↦ b.at {})
        usedRecord := [first.merged.mout.at {}]
        usedSyndrome := [first.extraction.edst.at {}] }
      second.check code target.mergedDecls e
    | _ => false
  | _, _ => false

theorem local_check : checkBodyLocal = true := by decide
#verify_clean local_check

theorem complete_traversal_check :
  FormalRV.Compile.ValidationTraversal.checkFile source target {} = true := by decide
#verify_clean complete_traversal_check


private def adaptiveCode : CodeBlock := target.codes.get ⟨0, by decide⟩
private def adaptiveSource : QParamPPMAST := source.progBody.getD .nop
open FormalRV.Compile.ValidatedAdaptive
theorem adaptive_check :
  checkAdaptive adaptiveCode target.mergedDecls {} adaptiveSource target.body = true := by decide
#verify_clean adaptive_check

theorem adaptive_quantum_correct {d : Type*} [Fintype d] [DecidableEq d]
    (model : OperatorModel d)
    (s : FormalRV.QParamPPM.Instrument.State (Matrix d d ℂ)) (b : Bool)
    (hvalid : ∀ tgt, readTarget target.body = some tgt →
      (tgt.protocol.plan model adaptiveCode {}).ValidFor s.quantum) :
    denoteTarget model adaptiveCode {} adaptiveSource target.body s b =
      denoteSource model adaptiveCode {} adaptiveSource s b := by
  exact checked_adaptive_correct model adaptiveCode target.mergedDecls {} adaptiveSource
    target.body s b adaptive_check hvalid

theorem adaptive_record_preserved {d : Type*} [Fintype d] [DecidableEq d]
    (model : OperatorModel d)
    (s out : FormalRV.QParamPPM.Instrument.State (Matrix d d ℂ)) (b : Bool)
    (src : SourceUnit) (hs : readSource adaptiveSource = some src)
    (hout : denoteTarget model adaptiveCode {} adaptiveSource target.body s b = some out) :
    out.records src.destination.reg (recordIndex {} src.destination) = b := by
  exact checked_adaptive_record model adaptiveCode target.mergedDecls {} adaptiveSource
    target.body s out b src hs adaptive_check hout

#verify_clean adaptive_quantum_correct
#verify_clean adaptive_record_preserved


end FormalRV.CompilerExportTests.ParsedMeasurement


/-!
# Compiler artifact `FormalRV.CompilerExportTests.ParsedLoop`

Generated from the actual OCaml source and target ASTs.
No compilation rule is replayed here, and loops and calls are not expanded.
The exporter, the source parser and the association of raw text with tree are trusted
boundaries.
-/

namespace FormalRV.CompilerExportTests.ParsedLoop

def source : FormalRV.QParamQEC.Syntax.SourceFile :=
  { params := ["n"], gadgets := [], progQubits := (some (.var "n")), progBits := (some (.var "n")), progBody := (some (.forRange "i" (.lit 0) (.var "n") (.app (.measP [{ qubit := (.var "i"), kind := .z, reg := .q }] { idx := (.var "i"), reg := .c }) (.cond { idx := (.var "i"), reg := .c } (.frameP [{ qubit := (.var "i"), kind := .x, reg := .q }]))))), codeDecl := (some ("surface", 3)), witnessDecl := (some [("n", 3)]), codes := [] }

def target : FormalRV.QParamQEC.Syntax.File :=
  { params := ["n"], witness := [("n", 3)], codes := [{ name := "Surface", n := 9, k := 1, d := 3, stabs := [(.uniform .x [1, 2]), (.uniform .x [0, 1, 3, 4]), (.uniform .x [4, 5, 7, 8]), (.uniform .x [6, 7]), (.uniform .z [0, 3]), (.uniform .z [1, 2, 4, 5]), (.uniform .z [3, 4, 6, 7]), (.uniform .z [5, 8])], logX := [(.uniform .x [0, 3, 6])], logZ := [(.uniform .z [0, 1, 2])] }], mergedDecls := [("merged1", "Surface", 1)], gadgets := [], progFormals := [(.fam "Surface" (.var "n") "LogicData"), (.fam "Surface" (.lit 0) "LogicalAncilla")], progQ := (some (.var "n")), progC := (some (.add (.var "n") (.add (.mul (.var "n") (.lit 24)) (.mul (.var "n") (.lit 6))))), progAnc := (some (.mul (.var "n") (.lit 31))), body := (.forRange "i" (.lit 0) (.var "n") (.seq (.seq (.seq (.seq (.stmt (.alloc .phys { lo := (.add (.mul (.var "i") (.lit 31)) (.lit 0)), hi := (.add (.mul (.var "i") (.lit 31)) (.lit 1)) })) (.stmt (.prepPlus { lo := (.add (.mul (.var "i") (.lit 31)) (.lit 0)), hi := (.add (.mul (.var "i") (.lit 31)) (.lit 1)) }))) (.stmt (.alloc .phys { lo := (.add (.mul (.var "i") (.lit 31)) (.lit 1)), hi := (.add (.mul (.var "i") (.lit 31)) (.lit 7)) }))) (.seq (.seq (.seq (.seq (.stmt (.mergeOp [{ lfam := "LogicData", patch := (.var "i"), logical := (.lit 0), lkind := .z, boundDepth := 0 }] (some { mty := "merged1", mname := "LogicDataMerged0", manc := { lo := (.add (.mul (.var "i") (.lit 31)) (.lit 0)), hi := (.add (.mul (.var "i") (.lit 31)) (.lit 1)) }, mcheckAnc := { lo := (.add (.mul (.var "i") (.lit 31)) (.lit 1)), hi := (.add (.mul (.var "i") (.lit 31)) (.lit 7)) }, mout := { lo := (.add (.mul (.var "i") (.lit 6)) (.lit 0)), hi := (.add (.mul (.var "i") (.lit 6)) (.lit 6)) }, mcommuting := true }))) (.stmt (.extract (.lit 3) (some { eblk := { fam := "LogicDataMerged0", blk := (.lit 0), log := (.lit 0) }, edst := { lo := (.add (.mul (.var "i") (.lit 24)) (.lit 0)), hi := (.add (.mul (.var "i") (.lit 24)) (.lit 24)) }, eblocks := 1, eanc := (some { lo := (.add (.mul (.var "i") (.lit 31)) (.lit 7)), hi := (.add (.mul (.var "i") (.lit 31)) (.lit 31)) }), eparents := (some [{ lfam := "LogicData", patch := (.var "i"), logical := (.lit 0), lkind := .z, boundDepth := 0 }]) })))) (.stmt (.decode (.lit 3) (some (.cSyn, { lo := (.add (.mul (.var "i") (.lit 24)) (.lit 0)), hi := (.add (.mul (.var "i") (.lit 24)) (.lit 24)) }))))) (.stmt (.decode (.lit 3) (some (.cRec, { lo := (.add (.mul (.var "i") (.lit 6)) (.lit 0)), hi := (.add (.mul (.var "i") (.lit 6)) (.lit 6)) }))))) (.stmt (.split (some { sblk := "LogicDataMerged0", yields := [{ lfam := "LogicData", patch := (.var "i"), logical := (.lit 0), lkind := .z, boundDepth := 0 }] }))))) (.stmt (.condFrame [(.bits .cRec { lo := (.add (.mul (.var "i") (.lit 6)) (.lit 4)), hi := (.add (.mul (.var "i") (.lit 6)) (.lit 6)) } 1)] [{ lfam := "LogicData", patch := (.var "i"), logical := (.lit 0), lkind := .x, boundDepth := 0 }])))), ftotals := { tBits := (.add (.mul (.var "n") (.lit 24)) (.mul (.var "n") (.lit 6))), tAnc := (.mul (.var "n") (.lit 31)), tQubits := (.lit 1) } }

def sourceText : Option String :=
  (some "# The output remains parametric. The certificate checks the explicit witness n=3.\ncode surface d=3\nparams n\nwitness n=3\n\nprogram[q: n, c: n]:\n  for 0 <= i < n:\n    measure Z data[i] -> c[i]\n    when c[i]:\n      frame X data[i]\n")

def qecText : String :=
  "params  n\nwitness n=3\n\ncodes:\n  Surface [[9,1,3]]:\n    stab    X[1]X[2]\n    stab    X[0]X[1]X[3]X[4]\n    stab    X[4]X[5]X[7]X[8]\n    stab    X[6]X[7]\n    stab    Z[0]Z[3]\n    stab    Z[1]Z[2]Z[4]Z[5]\n    stab    Z[3]Z[4]Z[6]Z[7]\n    stab    Z[5]Z[8]\n    logX[0] X[0]X[3]X[6]\n    logZ[0] Z[0]Z[1]Z[2]\n  merged1 = canonical_product base=Surface factors=1 requires=commuting_factors(P) blocks=distinct(family,block) n=sum(n)+1 k=sum(k)-rank(P_mod_base_checks) distance=unclaimed ancillas=1 checks=(base_checks,P*X[a],X[a]) check_signs=decoded_outcomes check_scope=(P*X[a],X[a]) check_prepare=|+> check_read=X split=Z\n\nprogram[LogicData: n, c: n*31, ancilla: n*31] (Surface[n] LogicData, Surface[0] LogicalAncilla):\n  for 0 <= i < n:\n    alloc ancilla[i*31,i*31 + 1)\n    prepare |+> -> ancilla[i*31,i*31 + 1)\n    alloc ancilla[i*31 + 1,i*31 + 7)\n    merged1 LogicDataMerged0 = merge Z[LogicData[i][0]] with ancilla[i*31,i*31 + 1) checks ancilla[i*31 + 1,i*31 + 7) -> c[i*6,i*6 + 6) commuting=proved\n    extract LogicDataMerged0[0][0] rounds=3 using ancilla[i*31 + 7,i*31 + 31) -> syndrome[i*24,i*24 + 24)\n    decode rounds=3 syndrome[i*24,i*24 + 24)\n    decode rounds=3 c[i*6,i*6 + 6)\n    Z[LogicData[i][0]] = split LogicDataMerged0\n    frame on c[i*6 + 4,i*6 + 6) X[LogicData[i][0]]\n\nresource { merges: 1, extracts: 1, decodes: 2, allocs: 2, magic: 0, frames: 1, ppmrots: 0, log_meas: 0, calls: 0, loops: 1, guards: 0, preps: 0 }\n"

end FormalRV.CompilerExportTests.ParsedLoop

namespace FormalRV.CompilerExportTests.ParsedLoop

open FormalRV.QParamQEC.Syntax
open FormalRV.QParamPPM
open FormalRV.Compile.TranslationValidation

private def firstMeasurement : QParamPPMAST → List PFactorS
  | .meas q _ => [⟨q, .z, .q⟩]
  | .measP fs _ => fs
  | .app a b => match firstMeasurement a with
      | [] => firstMeasurement b
      | fs => fs
  | _ => []

private def checkLocal (src : QParamPPMAST) (prog : Prog) (e : Environment) : Bool :=
  match target.codes with
  | [] => false
  | code :: _ => checkMeasurement code target.mergedDecls e (firstMeasurement src)
      (prog.spine.take 8 |>.foldr Prog.seq .skip)

private def checkBodyLocal (offset : Nat := 0) (e : Environment := {}) : Bool :=
  match source.progBody with
  | none => false
  | some src => checkLocal src (target.body.spine.drop offset |>.foldr Prog.seq .skip) e

private def checkOutcomeSelector : Bool :=
  match readPrefix target.body.spine with
  | some (p, [.stmt (.condFrame [s] _)]) => p.checkSelector {} s
  | _ => false

private def checkSecondWithHistory : Bool :=
  match target.codes, readPrefix target.body.spine with
  | code :: _, some (first, rest) =>
    match readPrefix rest with
    | some (second, _) =>
      let e : Environment := {
        usedAncilla := [first.allocatedData.at {}, first.allocatedChecks.at {}] ++
          first.extraction.eanc.toList.map (fun b ↦ b.at {})
        usedRecord := [first.merged.mout.at {}]
        usedSyndrome := [first.extraction.edst.at {}] }
      second.check code target.mergedDecls e
    | _ => false
  | _, _ => false

-- Serialization coverage only: the current local measurement checker does not certify this change.

theorem complete_traversal_check :
  FormalRV.Compile.ValidationTraversal.checkFile source target { vars := [("n", 3)] } = true := by decide
#verify_clean complete_traversal_check
theorem missing_loop_parameter_rejected :
  FormalRV.Compile.ValidationTraversal.checkFile source target {} = false := by decide
#verify_clean missing_loop_parameter_rejected
theorem insufficient_loop_budget_rejected :
  FormalRV.Compile.ValidationTraversal.checkFile source target { vars := [("n", 3)] } 0 = false := by decide
#verify_clean insufficient_loop_budget_rejected



end FormalRV.CompilerExportTests.ParsedLoop


/-!
# Compiler artifact `FormalRV.CompilerExportTests.MissingPlus`

Generated from the actual OCaml source and target ASTs.
No compilation rule is replayed here, and loops and calls are not expanded.
The exporter, the source parser and the association of raw text with tree are trusted
boundaries.
-/

namespace FormalRV.CompilerExportTests.MissingPlus

def source : FormalRV.QParamQEC.Syntax.SourceFile :=
  { params := [], gadgets := [], progQubits := (some (.lit 3)), progBits := (some (.lit 8)), progBody := (some (.app (.measP [{ qubit := (.lit 0), kind := .z, reg := .q }, { qubit := (.lit 1), kind := .z, reg := .q }] { idx := (.lit 0), reg := .c }) (.cond { idx := (.lit 0), reg := .c } (.frameP [{ qubit := (.lit 0), kind := .x, reg := .q }])))), codeDecl := (some ("surface", 3)), witnessDecl := none, codes := [] }

def target : FormalRV.QParamQEC.Syntax.File :=
  { params := [], witness := [], codes := [{ name := "Surface", n := 9, k := 1, d := 3, stabs := [(.uniform .x [1, 2]), (.uniform .x [0, 1, 3, 4]), (.uniform .x [4, 5, 7, 8]), (.uniform .x [6, 7]), (.uniform .z [0, 3]), (.uniform .z [1, 2, 4, 5]), (.uniform .z [3, 4, 6, 7]), (.uniform .z [5, 8])], logX := [(.uniform .x [0, 3, 6])], logZ := [(.uniform .z [0, 1, 2])] }], mergedDecls := [("merged2", "Surface", 2)], gadgets := [], progFormals := [(.fam "Surface" (.lit 3) "LogicData"), (.fam "Surface" (.lit 0) "LogicalAncilla")], progQ := (some (.lit 3)), progC := (some (.lit 48)), progAnc := (some (.lit 55)), body := (.seq (.seq (.seq (.seq (.stmt (.alloc .phys { lo := (.lit 0), hi := (.lit 1) })) .skip) (.stmt (.alloc .phys { lo := (.lit 1), hi := (.lit 7) }))) (.seq (.seq (.seq (.seq (.stmt (.mergeOp [{ lfam := "LogicData", patch := (.lit 0), logical := (.lit 0), lkind := .z, boundDepth := 0 }, { lfam := "LogicData", patch := (.lit 1), logical := (.lit 0), lkind := .z, boundDepth := 0 }] (some { mty := "merged2", mname := "LogicDataMerged0", manc := { lo := (.lit 0), hi := (.lit 1) }, mcheckAnc := { lo := (.lit 1), hi := (.lit 7) }, mout := { lo := (.lit 0), hi := (.lit 6) }, mcommuting := true }))) (.stmt (.extract (.lit 3) (some { eblk := { fam := "LogicDataMerged0", blk := (.lit 0), log := (.lit 0) }, edst := { lo := (.lit 0), hi := (.lit 48) }, eblocks := 2, eanc := (some { lo := (.lit 7), hi := (.lit 55) }), eparents := (some [{ lfam := "LogicData", patch := (.lit 0), logical := (.lit 0), lkind := .z, boundDepth := 0 }, { lfam := "LogicData", patch := (.lit 1), logical := (.lit 0), lkind := .z, boundDepth := 0 }]) })))) (.stmt (.decode (.lit 3) (some (.cSyn, { lo := (.lit 0), hi := (.lit 48) }))))) (.stmt (.decode (.lit 3) (some (.cRec, { lo := (.lit 0), hi := (.lit 6) }))))) (.stmt (.split (some { sblk := "LogicDataMerged0", yields := [{ lfam := "LogicData", patch := (.lit 0), logical := (.lit 0), lkind := .z, boundDepth := 0 }, { lfam := "LogicData", patch := (.lit 1), logical := (.lit 0), lkind := .z, boundDepth := 0 }] }))))) (.stmt (.condFrame [(.bits .cRec { lo := (.lit 4), hi := (.lit 6) } 0)] [{ lfam := "LogicData", patch := (.lit 0), logical := (.lit 0), lkind := .x, boundDepth := 0 }]))), ftotals := { tBits := (.lit 48), tAnc := (.lit 55), tQubits := (.lit 2) } }

def sourceText : Option String :=
  none

def qecText : String :=
  "\ncodes:\n  Surface [[9,1,3]]:\n    stab    X[1]X[2]\n    stab    X[0]X[1]X[3]X[4]\n    stab    X[4]X[5]X[7]X[8]\n    stab    X[6]X[7]\n    stab    Z[0]Z[3]\n    stab    Z[1]Z[2]Z[4]Z[5]\n    stab    Z[3]Z[4]Z[6]Z[7]\n    stab    Z[5]Z[8]\n    logX[0] X[0]X[3]X[6]\n    logZ[0] Z[0]Z[1]Z[2]\n  merged2 = canonical_product base=Surface factors=2 requires=commuting_factors(P) blocks=distinct(family,block) n=sum(n)+1 k=sum(k)-rank(P_mod_base_checks) distance=unclaimed ancillas=1 checks=(base_checks,P*X[a],X[a]) check_signs=decoded_outcomes check_scope=(P*X[a],X[a]) check_prepare=|+> check_read=X split=Z\n\nprogram[LogicData: 3, c: 48, ancilla: 55] (Surface[3] LogicData, Surface[0] LogicalAncilla):\n  alloc ancilla[0,1)\n  skip\n  alloc ancilla[1,7)\n  merged2 LogicDataMerged0 = merge Z[LogicData[0][0]] Z[LogicData[1][0]] with ancilla[0,1) checks ancilla[1,7) -> c[0,6) commuting=proved\n  extract LogicDataMerged0[0][0] rounds=3 using ancilla[7,55) -> syndrome[0,48)\n  decode rounds=3 syndrome[0,48)\n  decode rounds=3 c[0,6)\n  Z[LogicData[0][0]] Z[LogicData[1][0]] = split LogicDataMerged0\n  frame on c[4,6) X[LogicData[0][0]]\n\nresource { merges: 1, extracts: 1, decodes: 2, allocs: 2, magic: 0, frames: 1, ppmrots: 0, log_meas: 0, calls: 0, loops: 0, guards: 0, preps: 0 }\n"

end FormalRV.CompilerExportTests.MissingPlus

namespace FormalRV.CompilerExportTests.MissingPlus

open FormalRV.QParamQEC.Syntax
open FormalRV.QParamPPM
open FormalRV.Compile.TranslationValidation

private def firstMeasurement : QParamPPMAST → List PFactorS
  | .meas q _ => [⟨q, .z, .q⟩]
  | .measP fs _ => fs
  | .app a b => match firstMeasurement a with
      | [] => firstMeasurement b
      | fs => fs
  | _ => []

private def checkLocal (src : QParamPPMAST) (prog : Prog) (e : Environment) : Bool :=
  match target.codes with
  | [] => false
  | code :: _ => checkMeasurement code target.mergedDecls e (firstMeasurement src)
      (prog.spine.take 8 |>.foldr Prog.seq .skip)

private def checkBodyLocal (offset : Nat := 0) (e : Environment := {}) : Bool :=
  match source.progBody with
  | none => false
  | some src => checkLocal src (target.body.spine.drop offset |>.foldr Prog.seq .skip) e

private def checkOutcomeSelector : Bool :=
  match readPrefix target.body.spine with
  | some (p, [.stmt (.condFrame [s] _)]) => p.checkSelector {} s
  | _ => false

private def checkSecondWithHistory : Bool :=
  match target.codes, readPrefix target.body.spine with
  | code :: _, some (first, rest) =>
    match readPrefix rest with
    | some (second, _) =>
      let e : Environment := {
        usedAncilla := [first.allocatedData.at {}, first.allocatedChecks.at {}] ++
          first.extraction.eanc.toList.map (fun b ↦ b.at {})
        usedRecord := [first.merged.mout.at {}]
        usedSyndrome := [first.extraction.edst.at {}] }
      second.check code target.mergedDecls e
    | _ => false
  | _, _ => false

theorem local_check : checkBodyLocal = false := by decide
#verify_clean local_check

theorem complete_traversal_check :
  FormalRV.Compile.ValidationTraversal.checkFile source target {} = false := by decide
#verify_clean complete_traversal_check



end FormalRV.CompilerExportTests.MissingPlus


/-!
# Compiler artifact `FormalRV.CompilerExportTests.WrongPlusBand`

Generated from the actual OCaml source and target ASTs.
No compilation rule is replayed here, and loops and calls are not expanded.
The exporter, the source parser and the association of raw text with tree are trusted
boundaries.
-/

namespace FormalRV.CompilerExportTests.WrongPlusBand

def source : FormalRV.QParamQEC.Syntax.SourceFile :=
  { params := [], gadgets := [], progQubits := (some (.lit 3)), progBits := (some (.lit 8)), progBody := (some (.app (.measP [{ qubit := (.lit 0), kind := .z, reg := .q }, { qubit := (.lit 1), kind := .z, reg := .q }] { idx := (.lit 0), reg := .c }) (.cond { idx := (.lit 0), reg := .c } (.frameP [{ qubit := (.lit 0), kind := .x, reg := .q }])))), codeDecl := (some ("surface", 3)), witnessDecl := none, codes := [] }

def target : FormalRV.QParamQEC.Syntax.File :=
  { params := [], witness := [], codes := [{ name := "Surface", n := 9, k := 1, d := 3, stabs := [(.uniform .x [1, 2]), (.uniform .x [0, 1, 3, 4]), (.uniform .x [4, 5, 7, 8]), (.uniform .x [6, 7]), (.uniform .z [0, 3]), (.uniform .z [1, 2, 4, 5]), (.uniform .z [3, 4, 6, 7]), (.uniform .z [5, 8])], logX := [(.uniform .x [0, 3, 6])], logZ := [(.uniform .z [0, 1, 2])] }], mergedDecls := [("merged2", "Surface", 2)], gadgets := [], progFormals := [(.fam "Surface" (.lit 3) "LogicData"), (.fam "Surface" (.lit 0) "LogicalAncilla")], progQ := (some (.lit 3)), progC := (some (.lit 48)), progAnc := (some (.lit 55)), body := (.seq (.seq (.seq (.seq (.stmt (.alloc .phys { lo := (.lit 0), hi := (.lit 1) })) (.stmt (.prepPlus { lo := (.add (.lit 0) (.lit 1)), hi := (.add (.lit 1) (.lit 1)) }))) (.stmt (.alloc .phys { lo := (.lit 1), hi := (.lit 7) }))) (.seq (.seq (.seq (.seq (.stmt (.mergeOp [{ lfam := "LogicData", patch := (.lit 0), logical := (.lit 0), lkind := .z, boundDepth := 0 }, { lfam := "LogicData", patch := (.lit 1), logical := (.lit 0), lkind := .z, boundDepth := 0 }] (some { mty := "merged2", mname := "LogicDataMerged0", manc := { lo := (.lit 0), hi := (.lit 1) }, mcheckAnc := { lo := (.lit 1), hi := (.lit 7) }, mout := { lo := (.lit 0), hi := (.lit 6) }, mcommuting := true }))) (.stmt (.extract (.lit 3) (some { eblk := { fam := "LogicDataMerged0", blk := (.lit 0), log := (.lit 0) }, edst := { lo := (.lit 0), hi := (.lit 48) }, eblocks := 2, eanc := (some { lo := (.lit 7), hi := (.lit 55) }), eparents := (some [{ lfam := "LogicData", patch := (.lit 0), logical := (.lit 0), lkind := .z, boundDepth := 0 }, { lfam := "LogicData", patch := (.lit 1), logical := (.lit 0), lkind := .z, boundDepth := 0 }]) })))) (.stmt (.decode (.lit 3) (some (.cSyn, { lo := (.lit 0), hi := (.lit 48) }))))) (.stmt (.decode (.lit 3) (some (.cRec, { lo := (.lit 0), hi := (.lit 6) }))))) (.stmt (.split (some { sblk := "LogicDataMerged0", yields := [{ lfam := "LogicData", patch := (.lit 0), logical := (.lit 0), lkind := .z, boundDepth := 0 }, { lfam := "LogicData", patch := (.lit 1), logical := (.lit 0), lkind := .z, boundDepth := 0 }] }))))) (.stmt (.condFrame [(.bits .cRec { lo := (.lit 4), hi := (.lit 6) } 0)] [{ lfam := "LogicData", patch := (.lit 0), logical := (.lit 0), lkind := .x, boundDepth := 0 }]))), ftotals := { tBits := (.lit 48), tAnc := (.lit 55), tQubits := (.lit 2) } }

def sourceText : Option String :=
  none

def qecText : String :=
  "\ncodes:\n  Surface [[9,1,3]]:\n    stab    X[1]X[2]\n    stab    X[0]X[1]X[3]X[4]\n    stab    X[4]X[5]X[7]X[8]\n    stab    X[6]X[7]\n    stab    Z[0]Z[3]\n    stab    Z[1]Z[2]Z[4]Z[5]\n    stab    Z[3]Z[4]Z[6]Z[7]\n    stab    Z[5]Z[8]\n    logX[0] X[0]X[3]X[6]\n    logZ[0] Z[0]Z[1]Z[2]\n  merged2 = canonical_product base=Surface factors=2 requires=commuting_factors(P) blocks=distinct(family,block) n=sum(n)+1 k=sum(k)-rank(P_mod_base_checks) distance=unclaimed ancillas=1 checks=(base_checks,P*X[a],X[a]) check_signs=decoded_outcomes check_scope=(P*X[a],X[a]) check_prepare=|+> check_read=X split=Z\n\nprogram[LogicData: 3, c: 48, ancilla: 55] (Surface[3] LogicData, Surface[0] LogicalAncilla):\n  alloc ancilla[0,1)\n  prepare |+> -> ancilla[1,2)\n  alloc ancilla[1,7)\n  merged2 LogicDataMerged0 = merge Z[LogicData[0][0]] Z[LogicData[1][0]] with ancilla[0,1) checks ancilla[1,7) -> c[0,6) commuting=proved\n  extract LogicDataMerged0[0][0] rounds=3 using ancilla[7,55) -> syndrome[0,48)\n  decode rounds=3 syndrome[0,48)\n  decode rounds=3 c[0,6)\n  Z[LogicData[0][0]] Z[LogicData[1][0]] = split LogicDataMerged0\n  frame on c[4,6) X[LogicData[0][0]]\n\nresource { merges: 1, extracts: 1, decodes: 2, allocs: 2, magic: 0, frames: 1, ppmrots: 0, log_meas: 0, calls: 0, loops: 0, guards: 0, preps: 0 }\n"

end FormalRV.CompilerExportTests.WrongPlusBand

namespace FormalRV.CompilerExportTests.WrongPlusBand

open FormalRV.QParamQEC.Syntax
open FormalRV.QParamPPM
open FormalRV.Compile.TranslationValidation

private def firstMeasurement : QParamPPMAST → List PFactorS
  | .meas q _ => [⟨q, .z, .q⟩]
  | .measP fs _ => fs
  | .app a b => match firstMeasurement a with
      | [] => firstMeasurement b
      | fs => fs
  | _ => []

private def checkLocal (src : QParamPPMAST) (prog : Prog) (e : Environment) : Bool :=
  match target.codes with
  | [] => false
  | code :: _ => checkMeasurement code target.mergedDecls e (firstMeasurement src)
      (prog.spine.take 8 |>.foldr Prog.seq .skip)

private def checkBodyLocal (offset : Nat := 0) (e : Environment := {}) : Bool :=
  match source.progBody with
  | none => false
  | some src => checkLocal src (target.body.spine.drop offset |>.foldr Prog.seq .skip) e

private def checkOutcomeSelector : Bool :=
  match readPrefix target.body.spine with
  | some (p, [.stmt (.condFrame [s] _)]) => p.checkSelector {} s
  | _ => false

private def checkSecondWithHistory : Bool :=
  match target.codes, readPrefix target.body.spine with
  | code :: _, some (first, rest) =>
    match readPrefix rest with
    | some (second, _) =>
      let e : Environment := {
        usedAncilla := [first.allocatedData.at {}, first.allocatedChecks.at {}] ++
          first.extraction.eanc.toList.map (fun b ↦ b.at {})
        usedRecord := [first.merged.mout.at {}]
        usedSyndrome := [first.extraction.edst.at {}] }
      second.check code target.mergedDecls e
    | _ => false
  | _, _ => false

theorem local_check : checkBodyLocal = false := by decide
#verify_clean local_check

theorem complete_traversal_check :
  FormalRV.Compile.ValidationTraversal.checkFile source target {} = false := by decide
#verify_clean complete_traversal_check



end FormalRV.CompilerExportTests.WrongPlusBand


/-!
# Compiler artifact `FormalRV.CompilerExportTests.WrongLastPair`

Generated from the actual OCaml source and target ASTs.
No compilation rule is replayed here, and loops and calls are not expanded.
The exporter, the source parser and the association of raw text with tree are trusted
boundaries.
-/

namespace FormalRV.CompilerExportTests.WrongLastPair

def source : FormalRV.QParamQEC.Syntax.SourceFile :=
  { params := [], gadgets := [], progQubits := (some (.lit 3)), progBits := (some (.lit 8)), progBody := (some (.app (.measP [{ qubit := (.lit 0), kind := .z, reg := .q }, { qubit := (.lit 1), kind := .z, reg := .q }] { idx := (.lit 0), reg := .c }) (.cond { idx := (.lit 0), reg := .c } (.frameP [{ qubit := (.lit 0), kind := .x, reg := .q }])))), codeDecl := (some ("surface", 3)), witnessDecl := none, codes := [] }

def target : FormalRV.QParamQEC.Syntax.File :=
  { params := [], witness := [], codes := [{ name := "Surface", n := 9, k := 1, d := 3, stabs := [(.uniform .x [1, 2]), (.uniform .x [0, 1, 3, 4]), (.uniform .x [4, 5, 7, 8]), (.uniform .x [6, 7]), (.uniform .z [0, 3]), (.uniform .z [1, 2, 4, 5]), (.uniform .z [3, 4, 6, 7]), (.uniform .z [5, 8])], logX := [(.uniform .x [0, 3, 6])], logZ := [(.uniform .z [0, 1, 2])] }], mergedDecls := [("merged2", "Surface", 2)], gadgets := [], progFormals := [(.fam "Surface" (.lit 3) "LogicData"), (.fam "Surface" (.lit 0) "LogicalAncilla")], progQ := (some (.lit 3)), progC := (some (.lit 48)), progAnc := (some (.lit 55)), body := (.seq (.seq (.seq (.seq (.stmt (.alloc .phys { lo := (.lit 0), hi := (.lit 1) })) (.stmt (.prepPlus { lo := (.lit 0), hi := (.lit 1) }))) (.stmt (.alloc .phys { lo := (.lit 1), hi := (.lit 7) }))) (.seq (.seq (.seq (.seq (.stmt (.mergeOp [{ lfam := "LogicData", patch := (.lit 0), logical := (.lit 0), lkind := .z, boundDepth := 0 }, { lfam := "LogicData", patch := (.lit 1), logical := (.lit 0), lkind := .z, boundDepth := 0 }] (some { mty := "merged2", mname := "LogicDataMerged0", manc := { lo := (.lit 0), hi := (.lit 1) }, mcheckAnc := { lo := (.lit 1), hi := (.lit 7) }, mout := { lo := (.lit 0), hi := (.lit 6) }, mcommuting := true }))) (.stmt (.extract (.lit 3) (some { eblk := { fam := "LogicDataMerged0", blk := (.lit 0), log := (.lit 0) }, edst := { lo := (.lit 0), hi := (.lit 48) }, eblocks := 2, eanc := (some { lo := (.lit 7), hi := (.lit 55) }), eparents := (some [{ lfam := "LogicData", patch := (.lit 0), logical := (.lit 0), lkind := .z, boundDepth := 0 }, { lfam := "LogicData", patch := (.lit 1), logical := (.lit 0), lkind := .z, boundDepth := 0 }]) })))) (.stmt (.decode (.lit 3) (some (.cSyn, { lo := (.lit 0), hi := (.lit 48) }))))) (.stmt (.decode (.lit 3) (some (.cRec, { lo := (.lit 0), hi := (.lit 6) }))))) (.stmt (.split (some { sblk := "LogicDataMerged0", yields := [{ lfam := "LogicData", patch := (.lit 0), logical := (.lit 0), lkind := .z, boundDepth := 0 }, { lfam := "LogicData", patch := (.lit 1), logical := (.lit 0), lkind := .z, boundDepth := 0 }] }))))) (.stmt (.condFrame [(.bits .cRec { lo := (.sub (.lit 6) (.lit 6)), hi := (.add (.sub (.lit 6) (.lit 6)) (.lit 2)) } 0)] [{ lfam := "LogicData", patch := (.lit 0), logical := (.lit 0), lkind := .x, boundDepth := 0 }]))), ftotals := { tBits := (.lit 48), tAnc := (.lit 55), tQubits := (.lit 2) } }

def sourceText : Option String :=
  none

def qecText : String :=
  "\ncodes:\n  Surface [[9,1,3]]:\n    stab    X[1]X[2]\n    stab    X[0]X[1]X[3]X[4]\n    stab    X[4]X[5]X[7]X[8]\n    stab    X[6]X[7]\n    stab    Z[0]Z[3]\n    stab    Z[1]Z[2]Z[4]Z[5]\n    stab    Z[3]Z[4]Z[6]Z[7]\n    stab    Z[5]Z[8]\n    logX[0] X[0]X[3]X[6]\n    logZ[0] Z[0]Z[1]Z[2]\n  merged2 = canonical_product base=Surface factors=2 requires=commuting_factors(P) blocks=distinct(family,block) n=sum(n)+1 k=sum(k)-rank(P_mod_base_checks) distance=unclaimed ancillas=1 checks=(base_checks,P*X[a],X[a]) check_signs=decoded_outcomes check_scope=(P*X[a],X[a]) check_prepare=|+> check_read=X split=Z\n\nprogram[LogicData: 3, c: 48, ancilla: 55] (Surface[3] LogicData, Surface[0] LogicalAncilla):\n  alloc ancilla[0,1)\n  prepare |+> -> ancilla[0,1)\n  alloc ancilla[1,7)\n  merged2 LogicDataMerged0 = merge Z[LogicData[0][0]] Z[LogicData[1][0]] with ancilla[0,1) checks ancilla[1,7) -> c[0,6) commuting=proved\n  extract LogicDataMerged0[0][0] rounds=3 using ancilla[7,55) -> syndrome[0,48)\n  decode rounds=3 syndrome[0,48)\n  decode rounds=3 c[0,6)\n  Z[LogicData[0][0]] Z[LogicData[1][0]] = split LogicDataMerged0\n  frame on c[0,2) X[LogicData[0][0]]\n\nresource { merges: 1, extracts: 1, decodes: 2, allocs: 2, magic: 0, frames: 1, ppmrots: 0, log_meas: 0, calls: 0, loops: 0, guards: 0, preps: 0 }\n"

end FormalRV.CompilerExportTests.WrongLastPair

namespace FormalRV.CompilerExportTests.WrongLastPair

open FormalRV.QParamQEC.Syntax
open FormalRV.QParamPPM
open FormalRV.Compile.TranslationValidation

private def firstMeasurement : QParamPPMAST → List PFactorS
  | .meas q _ => [⟨q, .z, .q⟩]
  | .measP fs _ => fs
  | .app a b => match firstMeasurement a with
      | [] => firstMeasurement b
      | fs => fs
  | _ => []

private def checkLocal (src : QParamPPMAST) (prog : Prog) (e : Environment) : Bool :=
  match target.codes with
  | [] => false
  | code :: _ => checkMeasurement code target.mergedDecls e (firstMeasurement src)
      (prog.spine.take 8 |>.foldr Prog.seq .skip)

private def checkBodyLocal (offset : Nat := 0) (e : Environment := {}) : Bool :=
  match source.progBody with
  | none => false
  | some src => checkLocal src (target.body.spine.drop offset |>.foldr Prog.seq .skip) e

private def checkOutcomeSelector : Bool :=
  match readPrefix target.body.spine with
  | some (p, [.stmt (.condFrame [s] _)]) => p.checkSelector {} s
  | _ => false

private def checkSecondWithHistory : Bool :=
  match target.codes, readPrefix target.body.spine with
  | code :: _, some (first, rest) =>
    match readPrefix rest with
    | some (second, _) =>
      let e : Environment := {
        usedAncilla := [first.allocatedData.at {}, first.allocatedChecks.at {}] ++
          first.extraction.eanc.toList.map (fun b ↦ b.at {})
        usedRecord := [first.merged.mout.at {}]
        usedSyndrome := [first.extraction.edst.at {}] }
      second.check code target.mergedDecls e
    | _ => false
  | _, _ => false

theorem local_check : checkBodyLocal = true := by decide
#verify_clean local_check
theorem selector_rejected : checkOutcomeSelector = false := by decide
#verify_clean selector_rejected

theorem complete_traversal_check :
  FormalRV.Compile.ValidationTraversal.checkFile source target {} = false := by decide
#verify_clean complete_traversal_check


private def adaptiveCode : CodeBlock := target.codes.get ⟨0, by decide⟩
private def adaptiveSource : QParamPPMAST := source.progBody.getD .nop
open FormalRV.Compile.ValidatedAdaptive
theorem adaptive_check :
  checkAdaptive adaptiveCode target.mergedDecls {} adaptiveSource target.body = false := by decide
#verify_clean adaptive_check


end FormalRV.CompilerExportTests.WrongLastPair


/-!
# Compiler artifact `FormalRV.CompilerExportTests.WrongMergeAxis`

Generated from the actual OCaml source and target ASTs.
No compilation rule is replayed here, and loops and calls are not expanded.
The exporter, the source parser and the association of raw text with tree are trusted
boundaries.
-/

namespace FormalRV.CompilerExportTests.WrongMergeAxis

def source : FormalRV.QParamQEC.Syntax.SourceFile :=
  { params := [], gadgets := [], progQubits := (some (.lit 3)), progBits := (some (.lit 8)), progBody := (some (.app (.measP [{ qubit := (.lit 0), kind := .z, reg := .q }, { qubit := (.lit 1), kind := .z, reg := .q }] { idx := (.lit 0), reg := .c }) (.cond { idx := (.lit 0), reg := .c } (.frameP [{ qubit := (.lit 0), kind := .x, reg := .q }])))), codeDecl := (some ("surface", 3)), witnessDecl := none, codes := [] }

def target : FormalRV.QParamQEC.Syntax.File :=
  { params := [], witness := [], codes := [{ name := "Surface", n := 9, k := 1, d := 3, stabs := [(.uniform .x [1, 2]), (.uniform .x [0, 1, 3, 4]), (.uniform .x [4, 5, 7, 8]), (.uniform .x [6, 7]), (.uniform .z [0, 3]), (.uniform .z [1, 2, 4, 5]), (.uniform .z [3, 4, 6, 7]), (.uniform .z [5, 8])], logX := [(.uniform .x [0, 3, 6])], logZ := [(.uniform .z [0, 1, 2])] }], mergedDecls := [("merged2", "Surface", 2)], gadgets := [], progFormals := [(.fam "Surface" (.lit 3) "LogicData"), (.fam "Surface" (.lit 0) "LogicalAncilla")], progQ := (some (.lit 3)), progC := (some (.lit 48)), progAnc := (some (.lit 55)), body := (.seq (.seq (.seq (.seq (.stmt (.alloc .phys { lo := (.lit 0), hi := (.lit 1) })) (.stmt (.prepPlus { lo := (.lit 0), hi := (.lit 1) }))) (.stmt (.alloc .phys { lo := (.lit 1), hi := (.lit 7) }))) (.seq (.seq (.seq (.seq (.stmt (.mergeOp [{ lfam := "LogicData", patch := (.lit 0), logical := (.lit 0), lkind := .x, boundDepth := 0 }, { lfam := "LogicData", patch := (.lit 1), logical := (.lit 0), lkind := .z, boundDepth := 0 }] (some { mty := "merged2", mname := "LogicDataMerged0", manc := { lo := (.lit 0), hi := (.lit 1) }, mcheckAnc := { lo := (.lit 1), hi := (.lit 7) }, mout := { lo := (.lit 0), hi := (.lit 6) }, mcommuting := true }))) (.stmt (.extract (.lit 3) (some { eblk := { fam := "LogicDataMerged0", blk := (.lit 0), log := (.lit 0) }, edst := { lo := (.lit 0), hi := (.lit 48) }, eblocks := 2, eanc := (some { lo := (.lit 7), hi := (.lit 55) }), eparents := (some [{ lfam := "LogicData", patch := (.lit 0), logical := (.lit 0), lkind := .z, boundDepth := 0 }, { lfam := "LogicData", patch := (.lit 1), logical := (.lit 0), lkind := .z, boundDepth := 0 }]) })))) (.stmt (.decode (.lit 3) (some (.cSyn, { lo := (.lit 0), hi := (.lit 48) }))))) (.stmt (.decode (.lit 3) (some (.cRec, { lo := (.lit 0), hi := (.lit 6) }))))) (.stmt (.split (some { sblk := "LogicDataMerged0", yields := [{ lfam := "LogicData", patch := (.lit 0), logical := (.lit 0), lkind := .z, boundDepth := 0 }, { lfam := "LogicData", patch := (.lit 1), logical := (.lit 0), lkind := .z, boundDepth := 0 }] }))))) (.stmt (.condFrame [(.bits .cRec { lo := (.lit 4), hi := (.lit 6) } 0)] [{ lfam := "LogicData", patch := (.lit 0), logical := (.lit 0), lkind := .x, boundDepth := 0 }]))), ftotals := { tBits := (.lit 48), tAnc := (.lit 55), tQubits := (.lit 2) } }

def sourceText : Option String :=
  none

def qecText : String :=
  "\ncodes:\n  Surface [[9,1,3]]:\n    stab    X[1]X[2]\n    stab    X[0]X[1]X[3]X[4]\n    stab    X[4]X[5]X[7]X[8]\n    stab    X[6]X[7]\n    stab    Z[0]Z[3]\n    stab    Z[1]Z[2]Z[4]Z[5]\n    stab    Z[3]Z[4]Z[6]Z[7]\n    stab    Z[5]Z[8]\n    logX[0] X[0]X[3]X[6]\n    logZ[0] Z[0]Z[1]Z[2]\n  merged2 = canonical_product base=Surface factors=2 requires=commuting_factors(P) blocks=distinct(family,block) n=sum(n)+1 k=sum(k)-rank(P_mod_base_checks) distance=unclaimed ancillas=1 checks=(base_checks,P*X[a],X[a]) check_signs=decoded_outcomes check_scope=(P*X[a],X[a]) check_prepare=|+> check_read=X split=Z\n\nprogram[LogicData: 3, c: 48, ancilla: 55] (Surface[3] LogicData, Surface[0] LogicalAncilla):\n  alloc ancilla[0,1)\n  prepare |+> -> ancilla[0,1)\n  alloc ancilla[1,7)\n  merged2 LogicDataMerged0 = merge X[LogicData[0][0]] Z[LogicData[1][0]] with ancilla[0,1) checks ancilla[1,7) -> c[0,6) commuting=proved\n  extract LogicDataMerged0[0][0] rounds=3 using ancilla[7,55) -> syndrome[0,48)\n  decode rounds=3 syndrome[0,48)\n  decode rounds=3 c[0,6)\n  Z[LogicData[0][0]] Z[LogicData[1][0]] = split LogicDataMerged0\n  frame on c[4,6) X[LogicData[0][0]]\n\nresource { merges: 1, extracts: 1, decodes: 2, allocs: 2, magic: 0, frames: 1, ppmrots: 0, log_meas: 0, calls: 0, loops: 0, guards: 0, preps: 0 }\n"

end FormalRV.CompilerExportTests.WrongMergeAxis

namespace FormalRV.CompilerExportTests.WrongMergeAxis

open FormalRV.QParamQEC.Syntax
open FormalRV.QParamPPM
open FormalRV.Compile.TranslationValidation

private def firstMeasurement : QParamPPMAST → List PFactorS
  | .meas q _ => [⟨q, .z, .q⟩]
  | .measP fs _ => fs
  | .app a b => match firstMeasurement a with
      | [] => firstMeasurement b
      | fs => fs
  | _ => []

private def checkLocal (src : QParamPPMAST) (prog : Prog) (e : Environment) : Bool :=
  match target.codes with
  | [] => false
  | code :: _ => checkMeasurement code target.mergedDecls e (firstMeasurement src)
      (prog.spine.take 8 |>.foldr Prog.seq .skip)

private def checkBodyLocal (offset : Nat := 0) (e : Environment := {}) : Bool :=
  match source.progBody with
  | none => false
  | some src => checkLocal src (target.body.spine.drop offset |>.foldr Prog.seq .skip) e

private def checkOutcomeSelector : Bool :=
  match readPrefix target.body.spine with
  | some (p, [.stmt (.condFrame [s] _)]) => p.checkSelector {} s
  | _ => false

private def checkSecondWithHistory : Bool :=
  match target.codes, readPrefix target.body.spine with
  | code :: _, some (first, rest) =>
    match readPrefix rest with
    | some (second, _) =>
      let e : Environment := {
        usedAncilla := [first.allocatedData.at {}, first.allocatedChecks.at {}] ++
          first.extraction.eanc.toList.map (fun b ↦ b.at {})
        usedRecord := [first.merged.mout.at {}]
        usedSyndrome := [first.extraction.edst.at {}] }
      second.check code target.mergedDecls e
    | _ => false
  | _, _ => false

theorem local_check : checkBodyLocal = false := by decide
#verify_clean local_check

theorem complete_traversal_check :
  FormalRV.Compile.ValidationTraversal.checkFile source target {} = false := by decide
#verify_clean complete_traversal_check



end FormalRV.CompilerExportTests.WrongMergeAxis


/-!
# Compiler artifact `FormalRV.CompilerExportTests.WrongConditionalFrame`

Generated from the actual OCaml source and target ASTs.
No compilation rule is replayed here, and loops and calls are not expanded.
The exporter, the source parser and the association of raw text with tree are trusted
boundaries.
-/

namespace FormalRV.CompilerExportTests.WrongConditionalFrame

def source : FormalRV.QParamQEC.Syntax.SourceFile :=
  { params := [], gadgets := [], progQubits := (some (.lit 3)), progBits := (some (.lit 8)), progBody := (some (.app (.measP [{ qubit := (.lit 0), kind := .z, reg := .q }, { qubit := (.lit 1), kind := .z, reg := .q }] { idx := (.lit 0), reg := .c }) (.cond { idx := (.lit 0), reg := .c } (.frameP [{ qubit := (.lit 0), kind := .x, reg := .q }])))), codeDecl := (some ("surface", 3)), witnessDecl := none, codes := [] }

def target : FormalRV.QParamQEC.Syntax.File :=
  { params := [], witness := [], codes := [{ name := "Surface", n := 9, k := 1, d := 3, stabs := [(.uniform .x [1, 2]), (.uniform .x [0, 1, 3, 4]), (.uniform .x [4, 5, 7, 8]), (.uniform .x [6, 7]), (.uniform .z [0, 3]), (.uniform .z [1, 2, 4, 5]), (.uniform .z [3, 4, 6, 7]), (.uniform .z [5, 8])], logX := [(.uniform .x [0, 3, 6])], logZ := [(.uniform .z [0, 1, 2])] }], mergedDecls := [("merged2", "Surface", 2)], gadgets := [], progFormals := [(.fam "Surface" (.lit 3) "LogicData"), (.fam "Surface" (.lit 0) "LogicalAncilla")], progQ := (some (.lit 3)), progC := (some (.lit 48)), progAnc := (some (.lit 55)), body := (.seq (.seq (.seq (.seq (.stmt (.alloc .phys { lo := (.lit 0), hi := (.lit 1) })) (.stmt (.prepPlus { lo := (.lit 0), hi := (.lit 1) }))) (.stmt (.alloc .phys { lo := (.lit 1), hi := (.lit 7) }))) (.seq (.seq (.seq (.seq (.stmt (.mergeOp [{ lfam := "LogicData", patch := (.lit 0), logical := (.lit 0), lkind := .z, boundDepth := 0 }, { lfam := "LogicData", patch := (.lit 1), logical := (.lit 0), lkind := .z, boundDepth := 0 }] (some { mty := "merged2", mname := "LogicDataMerged0", manc := { lo := (.lit 0), hi := (.lit 1) }, mcheckAnc := { lo := (.lit 1), hi := (.lit 7) }, mout := { lo := (.lit 0), hi := (.lit 6) }, mcommuting := true }))) (.stmt (.extract (.lit 3) (some { eblk := { fam := "LogicDataMerged0", blk := (.lit 0), log := (.lit 0) }, edst := { lo := (.lit 0), hi := (.lit 48) }, eblocks := 2, eanc := (some { lo := (.lit 7), hi := (.lit 55) }), eparents := (some [{ lfam := "LogicData", patch := (.lit 0), logical := (.lit 0), lkind := .z, boundDepth := 0 }, { lfam := "LogicData", patch := (.lit 1), logical := (.lit 0), lkind := .z, boundDepth := 0 }]) })))) (.stmt (.decode (.lit 3) (some (.cSyn, { lo := (.lit 0), hi := (.lit 48) }))))) (.stmt (.decode (.lit 3) (some (.cRec, { lo := (.lit 0), hi := (.lit 6) }))))) (.stmt (.split (some { sblk := "LogicDataMerged0", yields := [{ lfam := "LogicData", patch := (.lit 0), logical := (.lit 0), lkind := .z, boundDepth := 0 }, { lfam := "LogicData", patch := (.lit 1), logical := (.lit 0), lkind := .z, boundDepth := 0 }] }))))) (.stmt (.condFrame [(.bits .cRec { lo := (.lit 4), hi := (.lit 6) } 0)] [{ lfam := "LogicData", patch := (.lit 0), logical := (.lit 0), lkind := .z, boundDepth := 0 }]))), ftotals := { tBits := (.lit 48), tAnc := (.lit 55), tQubits := (.lit 2) } }

def sourceText : Option String :=
  none

def qecText : String :=
  "\ncodes:\n  Surface [[9,1,3]]:\n    stab    X[1]X[2]\n    stab    X[0]X[1]X[3]X[4]\n    stab    X[4]X[5]X[7]X[8]\n    stab    X[6]X[7]\n    stab    Z[0]Z[3]\n    stab    Z[1]Z[2]Z[4]Z[5]\n    stab    Z[3]Z[4]Z[6]Z[7]\n    stab    Z[5]Z[8]\n    logX[0] X[0]X[3]X[6]\n    logZ[0] Z[0]Z[1]Z[2]\n  merged2 = canonical_product base=Surface factors=2 requires=commuting_factors(P) blocks=distinct(family,block) n=sum(n)+1 k=sum(k)-rank(P_mod_base_checks) distance=unclaimed ancillas=1 checks=(base_checks,P*X[a],X[a]) check_signs=decoded_outcomes check_scope=(P*X[a],X[a]) check_prepare=|+> check_read=X split=Z\n\nprogram[LogicData: 3, c: 48, ancilla: 55] (Surface[3] LogicData, Surface[0] LogicalAncilla):\n  alloc ancilla[0,1)\n  prepare |+> -> ancilla[0,1)\n  alloc ancilla[1,7)\n  merged2 LogicDataMerged0 = merge Z[LogicData[0][0]] Z[LogicData[1][0]] with ancilla[0,1) checks ancilla[1,7) -> c[0,6) commuting=proved\n  extract LogicDataMerged0[0][0] rounds=3 using ancilla[7,55) -> syndrome[0,48)\n  decode rounds=3 syndrome[0,48)\n  decode rounds=3 c[0,6)\n  Z[LogicData[0][0]] Z[LogicData[1][0]] = split LogicDataMerged0\n  frame on c[4,6) Z[LogicData[0][0]]\n\nresource { merges: 1, extracts: 1, decodes: 2, allocs: 2, magic: 0, frames: 1, ppmrots: 0, log_meas: 0, calls: 0, loops: 0, guards: 0, preps: 0 }\n"

end FormalRV.CompilerExportTests.WrongConditionalFrame

namespace FormalRV.CompilerExportTests.WrongConditionalFrame

open FormalRV.QParamQEC.Syntax
open FormalRV.QParamPPM
open FormalRV.Compile.TranslationValidation

private def firstMeasurement : QParamPPMAST → List PFactorS
  | .meas q _ => [⟨q, .z, .q⟩]
  | .measP fs _ => fs
  | .app a b => match firstMeasurement a with
      | [] => firstMeasurement b
      | fs => fs
  | _ => []

private def checkLocal (src : QParamPPMAST) (prog : Prog) (e : Environment) : Bool :=
  match target.codes with
  | [] => false
  | code :: _ => checkMeasurement code target.mergedDecls e (firstMeasurement src)
      (prog.spine.take 8 |>.foldr Prog.seq .skip)

private def checkBodyLocal (offset : Nat := 0) (e : Environment := {}) : Bool :=
  match source.progBody with
  | none => false
  | some src => checkLocal src (target.body.spine.drop offset |>.foldr Prog.seq .skip) e

private def checkOutcomeSelector : Bool :=
  match readPrefix target.body.spine with
  | some (p, [.stmt (.condFrame [s] _)]) => p.checkSelector {} s
  | _ => false

private def checkSecondWithHistory : Bool :=
  match target.codes, readPrefix target.body.spine with
  | code :: _, some (first, rest) =>
    match readPrefix rest with
    | some (second, _) =>
      let e : Environment := {
        usedAncilla := [first.allocatedData.at {}, first.allocatedChecks.at {}] ++
          first.extraction.eanc.toList.map (fun b ↦ b.at {})
        usedRecord := [first.merged.mout.at {}]
        usedSyndrome := [first.extraction.edst.at {}] }
      second.check code target.mergedDecls e
    | _ => false
  | _, _ => false

theorem local_check : checkBodyLocal = true := by decide
#verify_clean local_check
theorem selector_still_valid : checkOutcomeSelector = true := by decide
#verify_clean selector_still_valid

theorem complete_traversal_check :
  FormalRV.Compile.ValidationTraversal.checkFile source target {} = false := by decide
#verify_clean complete_traversal_check


private def adaptiveCode : CodeBlock := target.codes.get ⟨0, by decide⟩
private def adaptiveSource : QParamPPMAST := source.progBody.getD .nop
open FormalRV.Compile.ValidatedAdaptive
theorem adaptive_check :
  checkAdaptive adaptiveCode target.mergedDecls {} adaptiveSource target.body = false := by decide
#verify_clean adaptive_check


end FormalRV.CompilerExportTests.WrongConditionalFrame


/-!
# Compiler artifact `FormalRV.CompilerExportTests.InternallyConsistentWrongTarget`

Generated from the actual OCaml source and target ASTs.
No compilation rule is replayed here, and loops and calls are not expanded.
The exporter, the source parser and the association of raw text with tree are trusted
boundaries.
-/

namespace FormalRV.CompilerExportTests.InternallyConsistentWrongTarget

def source : FormalRV.QParamQEC.Syntax.SourceFile :=
  { params := [], gadgets := [], progQubits := (some (.lit 3)), progBits := (some (.lit 8)), progBody := (some (.app (.measP [{ qubit := (.lit 0), kind := .z, reg := .q }, { qubit := (.lit 1), kind := .z, reg := .q }] { idx := (.lit 0), reg := .c }) (.cond { idx := (.lit 0), reg := .c } (.frameP [{ qubit := (.lit 0), kind := .x, reg := .q }])))), codeDecl := (some ("surface", 3)), witnessDecl := none, codes := [] }

def target : FormalRV.QParamQEC.Syntax.File :=
  { params := [], witness := [], codes := [{ name := "Surface", n := 9, k := 1, d := 3, stabs := [(.uniform .x [1, 2]), (.uniform .x [0, 1, 3, 4]), (.uniform .x [4, 5, 7, 8]), (.uniform .x [6, 7]), (.uniform .z [0, 3]), (.uniform .z [1, 2, 4, 5]), (.uniform .z [3, 4, 6, 7]), (.uniform .z [5, 8])], logX := [(.uniform .x [0, 3, 6])], logZ := [(.uniform .z [0, 1, 2])] }], mergedDecls := [("merged2", "Surface", 2)], gadgets := [], progFormals := [(.fam "Surface" (.lit 3) "LogicData"), (.fam "Surface" (.lit 0) "LogicalAncilla")], progQ := (some (.lit 3)), progC := (some (.lit 48)), progAnc := (some (.lit 55)), body := (.seq (.seq (.seq (.seq (.stmt (.alloc .phys { lo := (.lit 0), hi := (.lit 1) })) (.stmt (.prepPlus { lo := (.lit 0), hi := (.lit 1) }))) (.stmt (.alloc .phys { lo := (.lit 1), hi := (.lit 7) }))) (.seq (.seq (.seq (.seq (.stmt (.mergeOp [{ lfam := "LogicData", patch := (.lit 0), logical := (.lit 0), lkind := .x, boundDepth := 0 }, { lfam := "LogicData", patch := (.lit 1), logical := (.lit 0), lkind := .z, boundDepth := 0 }] (some { mty := "merged2", mname := "LogicDataMerged0", manc := { lo := (.lit 0), hi := (.lit 1) }, mcheckAnc := { lo := (.lit 1), hi := (.lit 7) }, mout := { lo := (.lit 0), hi := (.lit 6) }, mcommuting := true }))) (.stmt (.extract (.lit 3) (some { eblk := { fam := "LogicDataMerged0", blk := (.lit 0), log := (.lit 0) }, edst := { lo := (.lit 0), hi := (.lit 48) }, eblocks := 2, eanc := (some { lo := (.lit 7), hi := (.lit 55) }), eparents := (some [{ lfam := "LogicData", patch := (.lit 0), logical := (.lit 0), lkind := .x, boundDepth := 0 }, { lfam := "LogicData", patch := (.lit 1), logical := (.lit 0), lkind := .z, boundDepth := 0 }]) })))) (.stmt (.decode (.lit 3) (some (.cSyn, { lo := (.lit 0), hi := (.lit 48) }))))) (.stmt (.decode (.lit 3) (some (.cRec, { lo := (.lit 0), hi := (.lit 6) }))))) (.stmt (.split (some { sblk := "LogicDataMerged0", yields := [{ lfam := "LogicData", patch := (.lit 0), logical := (.lit 0), lkind := .x, boundDepth := 0 }, { lfam := "LogicData", patch := (.lit 1), logical := (.lit 0), lkind := .z, boundDepth := 0 }] }))))) (.stmt (.condFrame [(.bits .cRec { lo := (.lit 4), hi := (.lit 6) } 0)] [{ lfam := "LogicData", patch := (.lit 0), logical := (.lit 0), lkind := .x, boundDepth := 0 }]))), ftotals := { tBits := (.lit 48), tAnc := (.lit 55), tQubits := (.lit 2) } }

def sourceText : Option String :=
  none

def qecText : String :=
  "\ncodes:\n  Surface [[9,1,3]]:\n    stab    X[1]X[2]\n    stab    X[0]X[1]X[3]X[4]\n    stab    X[4]X[5]X[7]X[8]\n    stab    X[6]X[7]\n    stab    Z[0]Z[3]\n    stab    Z[1]Z[2]Z[4]Z[5]\n    stab    Z[3]Z[4]Z[6]Z[7]\n    stab    Z[5]Z[8]\n    logX[0] X[0]X[3]X[6]\n    logZ[0] Z[0]Z[1]Z[2]\n  merged2 = canonical_product base=Surface factors=2 requires=commuting_factors(P) blocks=distinct(family,block) n=sum(n)+1 k=sum(k)-rank(P_mod_base_checks) distance=unclaimed ancillas=1 checks=(base_checks,P*X[a],X[a]) check_signs=decoded_outcomes check_scope=(P*X[a],X[a]) check_prepare=|+> check_read=X split=Z\n\nprogram[LogicData: 3, c: 48, ancilla: 55] (Surface[3] LogicData, Surface[0] LogicalAncilla):\n  alloc ancilla[0,1)\n  prepare |+> -> ancilla[0,1)\n  alloc ancilla[1,7)\n  merged2 LogicDataMerged0 = merge X[LogicData[0][0]] Z[LogicData[1][0]] with ancilla[0,1) checks ancilla[1,7) -> c[0,6) commuting=proved\n  extract LogicDataMerged0[0][0] rounds=3 using ancilla[7,55) -> syndrome[0,48)\n  decode rounds=3 syndrome[0,48)\n  decode rounds=3 c[0,6)\n  X[LogicData[0][0]] Z[LogicData[1][0]] = split LogicDataMerged0\n  frame on c[4,6) X[LogicData[0][0]]\n\nresource { merges: 1, extracts: 1, decodes: 2, allocs: 2, magic: 0, frames: 1, ppmrots: 0, log_meas: 0, calls: 0, loops: 0, guards: 0, preps: 0 }\n"

end FormalRV.CompilerExportTests.InternallyConsistentWrongTarget

namespace FormalRV.CompilerExportTests.InternallyConsistentWrongTarget

open FormalRV.QParamQEC.Syntax
open FormalRV.QParamPPM
open FormalRV.Compile.TranslationValidation

private def firstMeasurement : QParamPPMAST → List PFactorS
  | .meas q _ => [⟨q, .z, .q⟩]
  | .measP fs _ => fs
  | .app a b => match firstMeasurement a with
      | [] => firstMeasurement b
      | fs => fs
  | _ => []

private def checkLocal (src : QParamPPMAST) (prog : Prog) (e : Environment) : Bool :=
  match target.codes with
  | [] => false
  | code :: _ => checkMeasurement code target.mergedDecls e (firstMeasurement src)
      (prog.spine.take 8 |>.foldr Prog.seq .skip)

private def checkBodyLocal (offset : Nat := 0) (e : Environment := {}) : Bool :=
  match source.progBody with
  | none => false
  | some src => checkLocal src (target.body.spine.drop offset |>.foldr Prog.seq .skip) e

private def checkOutcomeSelector : Bool :=
  match readPrefix target.body.spine with
  | some (p, [.stmt (.condFrame [s] _)]) => p.checkSelector {} s
  | _ => false

private def checkSecondWithHistory : Bool :=
  match target.codes, readPrefix target.body.spine with
  | code :: _, some (first, rest) =>
    match readPrefix rest with
    | some (second, _) =>
      let e : Environment := {
        usedAncilla := [first.allocatedData.at {}, first.allocatedChecks.at {}] ++
          first.extraction.eanc.toList.map (fun b ↦ b.at {})
        usedRecord := [first.merged.mout.at {}]
        usedSyndrome := [first.extraction.edst.at {}] }
      second.check code target.mergedDecls e
    | _ => false
  | _, _ => false

theorem local_check : checkBodyLocal = false := by decide
#verify_clean local_check
theorem local_shape_still_valid :
  (match target.codes, readPrefix target.body.spine with
   | code :: _, some (p, _) => p.check code target.mergedDecls {}
   | _, _ => false) = true := by decide
#verify_clean local_shape_still_valid

theorem complete_traversal_check :
  FormalRV.Compile.ValidationTraversal.checkFile source target {} = false := by decide
#verify_clean complete_traversal_check


private def adaptiveCode : CodeBlock := target.codes.get ⟨0, by decide⟩
private def adaptiveSource : QParamPPMAST := source.progBody.getD .nop
open FormalRV.Compile.ValidatedAdaptive
theorem adaptive_check :
  checkAdaptive adaptiveCode target.mergedDecls {} adaptiveSource target.body = false := by decide
#verify_clean adaptive_check


end FormalRV.CompilerExportTests.InternallyConsistentWrongTarget


/-!
# Compiler artifact `FormalRV.CompilerExportTests.WrongSplitName`

Generated from the actual OCaml source and target ASTs.
No compilation rule is replayed here, and loops and calls are not expanded.
The exporter, the source parser and the association of raw text with tree are trusted
boundaries.
-/

namespace FormalRV.CompilerExportTests.WrongSplitName

def source : FormalRV.QParamQEC.Syntax.SourceFile :=
  { params := [], gadgets := [], progQubits := (some (.lit 3)), progBits := (some (.lit 8)), progBody := (some (.app (.measP [{ qubit := (.lit 0), kind := .z, reg := .q }, { qubit := (.lit 1), kind := .z, reg := .q }] { idx := (.lit 0), reg := .c }) (.cond { idx := (.lit 0), reg := .c } (.frameP [{ qubit := (.lit 0), kind := .x, reg := .q }])))), codeDecl := (some ("surface", 3)), witnessDecl := none, codes := [] }

def target : FormalRV.QParamQEC.Syntax.File :=
  { params := [], witness := [], codes := [{ name := "Surface", n := 9, k := 1, d := 3, stabs := [(.uniform .x [1, 2]), (.uniform .x [0, 1, 3, 4]), (.uniform .x [4, 5, 7, 8]), (.uniform .x [6, 7]), (.uniform .z [0, 3]), (.uniform .z [1, 2, 4, 5]), (.uniform .z [3, 4, 6, 7]), (.uniform .z [5, 8])], logX := [(.uniform .x [0, 3, 6])], logZ := [(.uniform .z [0, 1, 2])] }], mergedDecls := [("merged2", "Surface", 2)], gadgets := [], progFormals := [(.fam "Surface" (.lit 3) "LogicData"), (.fam "Surface" (.lit 0) "LogicalAncilla")], progQ := (some (.lit 3)), progC := (some (.lit 48)), progAnc := (some (.lit 55)), body := (.seq (.seq (.seq (.seq (.stmt (.alloc .phys { lo := (.lit 0), hi := (.lit 1) })) (.stmt (.prepPlus { lo := (.lit 0), hi := (.lit 1) }))) (.stmt (.alloc .phys { lo := (.lit 1), hi := (.lit 7) }))) (.seq (.seq (.seq (.seq (.stmt (.mergeOp [{ lfam := "LogicData", patch := (.lit 0), logical := (.lit 0), lkind := .z, boundDepth := 0 }, { lfam := "LogicData", patch := (.lit 1), logical := (.lit 0), lkind := .z, boundDepth := 0 }] (some { mty := "merged2", mname := "LogicDataMerged0", manc := { lo := (.lit 0), hi := (.lit 1) }, mcheckAnc := { lo := (.lit 1), hi := (.lit 7) }, mout := { lo := (.lit 0), hi := (.lit 6) }, mcommuting := true }))) (.stmt (.extract (.lit 3) (some { eblk := { fam := "LogicDataMerged0", blk := (.lit 0), log := (.lit 0) }, edst := { lo := (.lit 0), hi := (.lit 48) }, eblocks := 2, eanc := (some { lo := (.lit 7), hi := (.lit 55) }), eparents := (some [{ lfam := "LogicData", patch := (.lit 0), logical := (.lit 0), lkind := .z, boundDepth := 0 }, { lfam := "LogicData", patch := (.lit 1), logical := (.lit 0), lkind := .z, boundDepth := 0 }]) })))) (.stmt (.decode (.lit 3) (some (.cSyn, { lo := (.lit 0), hi := (.lit 48) }))))) (.stmt (.decode (.lit 3) (some (.cRec, { lo := (.lit 0), hi := (.lit 6) }))))) (.stmt (.split (some { sblk := "LogicDataMerged0Wrong", yields := [{ lfam := "LogicData", patch := (.lit 0), logical := (.lit 0), lkind := .z, boundDepth := 0 }, { lfam := "LogicData", patch := (.lit 1), logical := (.lit 0), lkind := .z, boundDepth := 0 }] }))))) (.stmt (.condFrame [(.bits .cRec { lo := (.lit 4), hi := (.lit 6) } 0)] [{ lfam := "LogicData", patch := (.lit 0), logical := (.lit 0), lkind := .x, boundDepth := 0 }]))), ftotals := { tBits := (.lit 48), tAnc := (.lit 55), tQubits := (.lit 2) } }

def sourceText : Option String :=
  none

def qecText : String :=
  "\ncodes:\n  Surface [[9,1,3]]:\n    stab    X[1]X[2]\n    stab    X[0]X[1]X[3]X[4]\n    stab    X[4]X[5]X[7]X[8]\n    stab    X[6]X[7]\n    stab    Z[0]Z[3]\n    stab    Z[1]Z[2]Z[4]Z[5]\n    stab    Z[3]Z[4]Z[6]Z[7]\n    stab    Z[5]Z[8]\n    logX[0] X[0]X[3]X[6]\n    logZ[0] Z[0]Z[1]Z[2]\n  merged2 = canonical_product base=Surface factors=2 requires=commuting_factors(P) blocks=distinct(family,block) n=sum(n)+1 k=sum(k)-rank(P_mod_base_checks) distance=unclaimed ancillas=1 checks=(base_checks,P*X[a],X[a]) check_signs=decoded_outcomes check_scope=(P*X[a],X[a]) check_prepare=|+> check_read=X split=Z\n\nprogram[LogicData: 3, c: 48, ancilla: 55] (Surface[3] LogicData, Surface[0] LogicalAncilla):\n  alloc ancilla[0,1)\n  prepare |+> -> ancilla[0,1)\n  alloc ancilla[1,7)\n  merged2 LogicDataMerged0 = merge Z[LogicData[0][0]] Z[LogicData[1][0]] with ancilla[0,1) checks ancilla[1,7) -> c[0,6) commuting=proved\n  extract LogicDataMerged0[0][0] rounds=3 using ancilla[7,55) -> syndrome[0,48)\n  decode rounds=3 syndrome[0,48)\n  decode rounds=3 c[0,6)\n  Z[LogicData[0][0]] Z[LogicData[1][0]] = split LogicDataMerged0Wrong\n  frame on c[4,6) X[LogicData[0][0]]\n\nresource { merges: 1, extracts: 1, decodes: 2, allocs: 2, magic: 0, frames: 1, ppmrots: 0, log_meas: 0, calls: 0, loops: 0, guards: 0, preps: 0 }\n"

end FormalRV.CompilerExportTests.WrongSplitName

namespace FormalRV.CompilerExportTests.WrongSplitName

open FormalRV.QParamQEC.Syntax
open FormalRV.QParamPPM
open FormalRV.Compile.TranslationValidation

private def firstMeasurement : QParamPPMAST → List PFactorS
  | .meas q _ => [⟨q, .z, .q⟩]
  | .measP fs _ => fs
  | .app a b => match firstMeasurement a with
      | [] => firstMeasurement b
      | fs => fs
  | _ => []

private def checkLocal (src : QParamPPMAST) (prog : Prog) (e : Environment) : Bool :=
  match target.codes with
  | [] => false
  | code :: _ => checkMeasurement code target.mergedDecls e (firstMeasurement src)
      (prog.spine.take 8 |>.foldr Prog.seq .skip)

private def checkBodyLocal (offset : Nat := 0) (e : Environment := {}) : Bool :=
  match source.progBody with
  | none => false
  | some src => checkLocal src (target.body.spine.drop offset |>.foldr Prog.seq .skip) e

private def checkOutcomeSelector : Bool :=
  match readPrefix target.body.spine with
  | some (p, [.stmt (.condFrame [s] _)]) => p.checkSelector {} s
  | _ => false

private def checkSecondWithHistory : Bool :=
  match target.codes, readPrefix target.body.spine with
  | code :: _, some (first, rest) =>
    match readPrefix rest with
    | some (second, _) =>
      let e : Environment := {
        usedAncilla := [first.allocatedData.at {}, first.allocatedChecks.at {}] ++
          first.extraction.eanc.toList.map (fun b ↦ b.at {})
        usedRecord := [first.merged.mout.at {}]
        usedSyndrome := [first.extraction.edst.at {}] }
      second.check code target.mergedDecls e
    | _ => false
  | _, _ => false

theorem local_check : checkBodyLocal = false := by decide
#verify_clean local_check

theorem complete_traversal_check :
  FormalRV.Compile.ValidationTraversal.checkFile source target {} = false := by decide
#verify_clean complete_traversal_check



end FormalRV.CompilerExportTests.WrongSplitName


/-!
# Compiler artifact `FormalRV.CompilerExportTests.WrongSplitYield`

Generated from the actual OCaml source and target ASTs.
No compilation rule is replayed here, and loops and calls are not expanded.
The exporter, the source parser and the association of raw text with tree are trusted
boundaries.
-/

namespace FormalRV.CompilerExportTests.WrongSplitYield

def source : FormalRV.QParamQEC.Syntax.SourceFile :=
  { params := [], gadgets := [], progQubits := (some (.lit 3)), progBits := (some (.lit 8)), progBody := (some (.app (.measP [{ qubit := (.lit 0), kind := .z, reg := .q }, { qubit := (.lit 1), kind := .z, reg := .q }] { idx := (.lit 0), reg := .c }) (.cond { idx := (.lit 0), reg := .c } (.frameP [{ qubit := (.lit 0), kind := .x, reg := .q }])))), codeDecl := (some ("surface", 3)), witnessDecl := none, codes := [] }

def target : FormalRV.QParamQEC.Syntax.File :=
  { params := [], witness := [], codes := [{ name := "Surface", n := 9, k := 1, d := 3, stabs := [(.uniform .x [1, 2]), (.uniform .x [0, 1, 3, 4]), (.uniform .x [4, 5, 7, 8]), (.uniform .x [6, 7]), (.uniform .z [0, 3]), (.uniform .z [1, 2, 4, 5]), (.uniform .z [3, 4, 6, 7]), (.uniform .z [5, 8])], logX := [(.uniform .x [0, 3, 6])], logZ := [(.uniform .z [0, 1, 2])] }], mergedDecls := [("merged2", "Surface", 2)], gadgets := [], progFormals := [(.fam "Surface" (.lit 3) "LogicData"), (.fam "Surface" (.lit 0) "LogicalAncilla")], progQ := (some (.lit 3)), progC := (some (.lit 48)), progAnc := (some (.lit 55)), body := (.seq (.seq (.seq (.seq (.stmt (.alloc .phys { lo := (.lit 0), hi := (.lit 1) })) (.stmt (.prepPlus { lo := (.lit 0), hi := (.lit 1) }))) (.stmt (.alloc .phys { lo := (.lit 1), hi := (.lit 7) }))) (.seq (.seq (.seq (.seq (.stmt (.mergeOp [{ lfam := "LogicData", patch := (.lit 0), logical := (.lit 0), lkind := .z, boundDepth := 0 }, { lfam := "LogicData", patch := (.lit 1), logical := (.lit 0), lkind := .z, boundDepth := 0 }] (some { mty := "merged2", mname := "LogicDataMerged0", manc := { lo := (.lit 0), hi := (.lit 1) }, mcheckAnc := { lo := (.lit 1), hi := (.lit 7) }, mout := { lo := (.lit 0), hi := (.lit 6) }, mcommuting := true }))) (.stmt (.extract (.lit 3) (some { eblk := { fam := "LogicDataMerged0", blk := (.lit 0), log := (.lit 0) }, edst := { lo := (.lit 0), hi := (.lit 48) }, eblocks := 2, eanc := (some { lo := (.lit 7), hi := (.lit 55) }), eparents := (some [{ lfam := "LogicData", patch := (.lit 0), logical := (.lit 0), lkind := .z, boundDepth := 0 }, { lfam := "LogicData", patch := (.lit 1), logical := (.lit 0), lkind := .z, boundDepth := 0 }]) })))) (.stmt (.decode (.lit 3) (some (.cSyn, { lo := (.lit 0), hi := (.lit 48) }))))) (.stmt (.decode (.lit 3) (some (.cRec, { lo := (.lit 0), hi := (.lit 6) }))))) (.stmt (.split (some { sblk := "LogicDataMerged0", yields := [] }))))) (.stmt (.condFrame [(.bits .cRec { lo := (.lit 4), hi := (.lit 6) } 0)] [{ lfam := "LogicData", patch := (.lit 0), logical := (.lit 0), lkind := .x, boundDepth := 0 }]))), ftotals := { tBits := (.lit 48), tAnc := (.lit 55), tQubits := (.lit 2) } }

def sourceText : Option String :=
  none

def qecText : String :=
  "\ncodes:\n  Surface [[9,1,3]]:\n    stab    X[1]X[2]\n    stab    X[0]X[1]X[3]X[4]\n    stab    X[4]X[5]X[7]X[8]\n    stab    X[6]X[7]\n    stab    Z[0]Z[3]\n    stab    Z[1]Z[2]Z[4]Z[5]\n    stab    Z[3]Z[4]Z[6]Z[7]\n    stab    Z[5]Z[8]\n    logX[0] X[0]X[3]X[6]\n    logZ[0] Z[0]Z[1]Z[2]\n  merged2 = canonical_product base=Surface factors=2 requires=commuting_factors(P) blocks=distinct(family,block) n=sum(n)+1 k=sum(k)-rank(P_mod_base_checks) distance=unclaimed ancillas=1 checks=(base_checks,P*X[a],X[a]) check_signs=decoded_outcomes check_scope=(P*X[a],X[a]) check_prepare=|+> check_read=X split=Z\n\nprogram[LogicData: 3, c: 48, ancilla: 55] (Surface[3] LogicData, Surface[0] LogicalAncilla):\n  alloc ancilla[0,1)\n  prepare |+> -> ancilla[0,1)\n  alloc ancilla[1,7)\n  merged2 LogicDataMerged0 = merge Z[LogicData[0][0]] Z[LogicData[1][0]] with ancilla[0,1) checks ancilla[1,7) -> c[0,6) commuting=proved\n  extract LogicDataMerged0[0][0] rounds=3 using ancilla[7,55) -> syndrome[0,48)\n  decode rounds=3 syndrome[0,48)\n  decode rounds=3 c[0,6)\n   = split LogicDataMerged0\n  frame on c[4,6) X[LogicData[0][0]]\n\nresource { merges: 1, extracts: 1, decodes: 2, allocs: 2, magic: 0, frames: 1, ppmrots: 0, log_meas: 0, calls: 0, loops: 0, guards: 0, preps: 0 }\n"

end FormalRV.CompilerExportTests.WrongSplitYield

namespace FormalRV.CompilerExportTests.WrongSplitYield

open FormalRV.QParamQEC.Syntax
open FormalRV.QParamPPM
open FormalRV.Compile.TranslationValidation

private def firstMeasurement : QParamPPMAST → List PFactorS
  | .meas q _ => [⟨q, .z, .q⟩]
  | .measP fs _ => fs
  | .app a b => match firstMeasurement a with
      | [] => firstMeasurement b
      | fs => fs
  | _ => []

private def checkLocal (src : QParamPPMAST) (prog : Prog) (e : Environment) : Bool :=
  match target.codes with
  | [] => false
  | code :: _ => checkMeasurement code target.mergedDecls e (firstMeasurement src)
      (prog.spine.take 8 |>.foldr Prog.seq .skip)

private def checkBodyLocal (offset : Nat := 0) (e : Environment := {}) : Bool :=
  match source.progBody with
  | none => false
  | some src => checkLocal src (target.body.spine.drop offset |>.foldr Prog.seq .skip) e

private def checkOutcomeSelector : Bool :=
  match readPrefix target.body.spine with
  | some (p, [.stmt (.condFrame [s] _)]) => p.checkSelector {} s
  | _ => false

private def checkSecondWithHistory : Bool :=
  match target.codes, readPrefix target.body.spine with
  | code :: _, some (first, rest) =>
    match readPrefix rest with
    | some (second, _) =>
      let e : Environment := {
        usedAncilla := [first.allocatedData.at {}, first.allocatedChecks.at {}] ++
          first.extraction.eanc.toList.map (fun b ↦ b.at {})
        usedRecord := [first.merged.mout.at {}]
        usedSyndrome := [first.extraction.edst.at {}] }
      second.check code target.mergedDecls e
    | _ => false
  | _, _ => false

theorem local_check : checkBodyLocal = false := by decide
#verify_clean local_check

theorem complete_traversal_check :
  FormalRV.Compile.ValidationTraversal.checkFile source target {} = false := by decide
#verify_clean complete_traversal_check



end FormalRV.CompilerExportTests.WrongSplitYield


/-!
# Compiler artifact `FormalRV.CompilerExportTests.OverlappingCheckAncilla`

Generated from the actual OCaml source and target ASTs.
No compilation rule is replayed here, and loops and calls are not expanded.
The exporter, the source parser and the association of raw text with tree are trusted
boundaries.
-/

namespace FormalRV.CompilerExportTests.OverlappingCheckAncilla

def source : FormalRV.QParamQEC.Syntax.SourceFile :=
  { params := [], gadgets := [], progQubits := (some (.lit 3)), progBits := (some (.lit 8)), progBody := (some (.app (.measP [{ qubit := (.lit 0), kind := .z, reg := .q }, { qubit := (.lit 1), kind := .z, reg := .q }] { idx := (.lit 0), reg := .c }) (.cond { idx := (.lit 0), reg := .c } (.frameP [{ qubit := (.lit 0), kind := .x, reg := .q }])))), codeDecl := (some ("surface", 3)), witnessDecl := none, codes := [] }

def target : FormalRV.QParamQEC.Syntax.File :=
  { params := [], witness := [], codes := [{ name := "Surface", n := 9, k := 1, d := 3, stabs := [(.uniform .x [1, 2]), (.uniform .x [0, 1, 3, 4]), (.uniform .x [4, 5, 7, 8]), (.uniform .x [6, 7]), (.uniform .z [0, 3]), (.uniform .z [1, 2, 4, 5]), (.uniform .z [3, 4, 6, 7]), (.uniform .z [5, 8])], logX := [(.uniform .x [0, 3, 6])], logZ := [(.uniform .z [0, 1, 2])] }], mergedDecls := [("merged2", "Surface", 2)], gadgets := [], progFormals := [(.fam "Surface" (.lit 3) "LogicData"), (.fam "Surface" (.lit 0) "LogicalAncilla")], progQ := (some (.lit 3)), progC := (some (.lit 48)), progAnc := (some (.lit 55)), body := (.seq (.seq (.seq (.seq (.stmt (.alloc .phys { lo := (.lit 0), hi := (.lit 1) })) (.stmt (.prepPlus { lo := (.lit 0), hi := (.lit 1) }))) (.stmt (.alloc .phys { lo := (.lit 1), hi := (.lit 7) }))) (.seq (.seq (.seq (.seq (.stmt (.mergeOp [{ lfam := "LogicData", patch := (.lit 0), logical := (.lit 0), lkind := .z, boundDepth := 0 }, { lfam := "LogicData", patch := (.lit 1), logical := (.lit 0), lkind := .z, boundDepth := 0 }] (some { mty := "merged2", mname := "LogicDataMerged0", manc := { lo := (.lit 0), hi := (.lit 1) }, mcheckAnc := { lo := (.lit 0), hi := (.add (.lit 0) (.sub (.lit 7) (.lit 1))) }, mout := { lo := (.lit 0), hi := (.lit 6) }, mcommuting := true }))) (.stmt (.extract (.lit 3) (some { eblk := { fam := "LogicDataMerged0", blk := (.lit 0), log := (.lit 0) }, edst := { lo := (.lit 0), hi := (.lit 48) }, eblocks := 2, eanc := (some { lo := (.lit 7), hi := (.lit 55) }), eparents := (some [{ lfam := "LogicData", patch := (.lit 0), logical := (.lit 0), lkind := .z, boundDepth := 0 }, { lfam := "LogicData", patch := (.lit 1), logical := (.lit 0), lkind := .z, boundDepth := 0 }]) })))) (.stmt (.decode (.lit 3) (some (.cSyn, { lo := (.lit 0), hi := (.lit 48) }))))) (.stmt (.decode (.lit 3) (some (.cRec, { lo := (.lit 0), hi := (.lit 6) }))))) (.stmt (.split (some { sblk := "LogicDataMerged0", yields := [{ lfam := "LogicData", patch := (.lit 0), logical := (.lit 0), lkind := .z, boundDepth := 0 }, { lfam := "LogicData", patch := (.lit 1), logical := (.lit 0), lkind := .z, boundDepth := 0 }] }))))) (.stmt (.condFrame [(.bits .cRec { lo := (.lit 4), hi := (.lit 6) } 0)] [{ lfam := "LogicData", patch := (.lit 0), logical := (.lit 0), lkind := .x, boundDepth := 0 }]))), ftotals := { tBits := (.lit 48), tAnc := (.lit 55), tQubits := (.lit 2) } }

def sourceText : Option String :=
  none

def qecText : String :=
  "\ncodes:\n  Surface [[9,1,3]]:\n    stab    X[1]X[2]\n    stab    X[0]X[1]X[3]X[4]\n    stab    X[4]X[5]X[7]X[8]\n    stab    X[6]X[7]\n    stab    Z[0]Z[3]\n    stab    Z[1]Z[2]Z[4]Z[5]\n    stab    Z[3]Z[4]Z[6]Z[7]\n    stab    Z[5]Z[8]\n    logX[0] X[0]X[3]X[6]\n    logZ[0] Z[0]Z[1]Z[2]\n  merged2 = canonical_product base=Surface factors=2 requires=commuting_factors(P) blocks=distinct(family,block) n=sum(n)+1 k=sum(k)-rank(P_mod_base_checks) distance=unclaimed ancillas=1 checks=(base_checks,P*X[a],X[a]) check_signs=decoded_outcomes check_scope=(P*X[a],X[a]) check_prepare=|+> check_read=X split=Z\n\nprogram[LogicData: 3, c: 48, ancilla: 55] (Surface[3] LogicData, Surface[0] LogicalAncilla):\n  alloc ancilla[0,1)\n  prepare |+> -> ancilla[0,1)\n  alloc ancilla[1,7)\n  merged2 LogicDataMerged0 = merge Z[LogicData[0][0]] Z[LogicData[1][0]] with ancilla[0,1) checks ancilla[0,6) -> c[0,6) commuting=proved\n  extract LogicDataMerged0[0][0] rounds=3 using ancilla[7,55) -> syndrome[0,48)\n  decode rounds=3 syndrome[0,48)\n  decode rounds=3 c[0,6)\n  Z[LogicData[0][0]] Z[LogicData[1][0]] = split LogicDataMerged0\n  frame on c[4,6) X[LogicData[0][0]]\n\nresource { merges: 1, extracts: 1, decodes: 2, allocs: 2, magic: 0, frames: 1, ppmrots: 0, log_meas: 0, calls: 0, loops: 0, guards: 0, preps: 0 }\n"

end FormalRV.CompilerExportTests.OverlappingCheckAncilla

namespace FormalRV.CompilerExportTests.OverlappingCheckAncilla

open FormalRV.QParamQEC.Syntax
open FormalRV.QParamPPM
open FormalRV.Compile.TranslationValidation

private def firstMeasurement : QParamPPMAST → List PFactorS
  | .meas q _ => [⟨q, .z, .q⟩]
  | .measP fs _ => fs
  | .app a b => match firstMeasurement a with
      | [] => firstMeasurement b
      | fs => fs
  | _ => []

private def checkLocal (src : QParamPPMAST) (prog : Prog) (e : Environment) : Bool :=
  match target.codes with
  | [] => false
  | code :: _ => checkMeasurement code target.mergedDecls e (firstMeasurement src)
      (prog.spine.take 8 |>.foldr Prog.seq .skip)

private def checkBodyLocal (offset : Nat := 0) (e : Environment := {}) : Bool :=
  match source.progBody with
  | none => false
  | some src => checkLocal src (target.body.spine.drop offset |>.foldr Prog.seq .skip) e

private def checkOutcomeSelector : Bool :=
  match readPrefix target.body.spine with
  | some (p, [.stmt (.condFrame [s] _)]) => p.checkSelector {} s
  | _ => false

private def checkSecondWithHistory : Bool :=
  match target.codes, readPrefix target.body.spine with
  | code :: _, some (first, rest) =>
    match readPrefix rest with
    | some (second, _) =>
      let e : Environment := {
        usedAncilla := [first.allocatedData.at {}, first.allocatedChecks.at {}] ++
          first.extraction.eanc.toList.map (fun b ↦ b.at {})
        usedRecord := [first.merged.mout.at {}]
        usedSyndrome := [first.extraction.edst.at {}] }
      second.check code target.mergedDecls e
    | _ => false
  | _, _ => false

theorem local_check : checkBodyLocal = false := by decide
#verify_clean local_check

theorem complete_traversal_check :
  FormalRV.Compile.ValidationTraversal.checkFile source target {} = false := by decide
#verify_clean complete_traversal_check



end FormalRV.CompilerExportTests.OverlappingCheckAncilla


/-!
# Compiler artifact `FormalRV.CompilerExportTests.OverlappingParentAncilla`

Generated from the actual OCaml source and target ASTs.
No compilation rule is replayed here, and loops and calls are not expanded.
The exporter, the source parser and the association of raw text with tree are trusted
boundaries.
-/

namespace FormalRV.CompilerExportTests.OverlappingParentAncilla

def source : FormalRV.QParamQEC.Syntax.SourceFile :=
  { params := [], gadgets := [], progQubits := (some (.lit 3)), progBits := (some (.lit 8)), progBody := (some (.app (.measP [{ qubit := (.lit 0), kind := .z, reg := .q }, { qubit := (.lit 1), kind := .z, reg := .q }] { idx := (.lit 0), reg := .c }) (.cond { idx := (.lit 0), reg := .c } (.frameP [{ qubit := (.lit 0), kind := .x, reg := .q }])))), codeDecl := (some ("surface", 3)), witnessDecl := none, codes := [] }

def target : FormalRV.QParamQEC.Syntax.File :=
  { params := [], witness := [], codes := [{ name := "Surface", n := 9, k := 1, d := 3, stabs := [(.uniform .x [1, 2]), (.uniform .x [0, 1, 3, 4]), (.uniform .x [4, 5, 7, 8]), (.uniform .x [6, 7]), (.uniform .z [0, 3]), (.uniform .z [1, 2, 4, 5]), (.uniform .z [3, 4, 6, 7]), (.uniform .z [5, 8])], logX := [(.uniform .x [0, 3, 6])], logZ := [(.uniform .z [0, 1, 2])] }], mergedDecls := [("merged2", "Surface", 2)], gadgets := [], progFormals := [(.fam "Surface" (.lit 3) "LogicData"), (.fam "Surface" (.lit 0) "LogicalAncilla")], progQ := (some (.lit 3)), progC := (some (.lit 48)), progAnc := (some (.lit 55)), body := (.seq (.seq (.seq (.seq (.stmt (.alloc .phys { lo := (.lit 0), hi := (.lit 1) })) (.stmt (.prepPlus { lo := (.lit 0), hi := (.lit 1) }))) (.stmt (.alloc .phys { lo := (.lit 1), hi := (.lit 7) }))) (.seq (.seq (.seq (.seq (.stmt (.mergeOp [{ lfam := "LogicData", patch := (.lit 0), logical := (.lit 0), lkind := .z, boundDepth := 0 }, { lfam := "LogicData", patch := (.lit 1), logical := (.lit 0), lkind := .z, boundDepth := 0 }] (some { mty := "merged2", mname := "LogicDataMerged0", manc := { lo := (.lit 0), hi := (.lit 1) }, mcheckAnc := { lo := (.lit 1), hi := (.lit 7) }, mout := { lo := (.lit 0), hi := (.lit 6) }, mcommuting := true }))) (.stmt (.extract (.lit 3) (some { eblk := { fam := "LogicDataMerged0", blk := (.lit 0), log := (.lit 0) }, edst := { lo := (.lit 0), hi := (.lit 48) }, eblocks := 2, eanc := (some { lo := (.lit 0), hi := (.sub (.lit 55) (.lit 7)) }), eparents := (some [{ lfam := "LogicData", patch := (.lit 0), logical := (.lit 0), lkind := .z, boundDepth := 0 }, { lfam := "LogicData", patch := (.lit 1), logical := (.lit 0), lkind := .z, boundDepth := 0 }]) })))) (.stmt (.decode (.lit 3) (some (.cSyn, { lo := (.lit 0), hi := (.lit 48) }))))) (.stmt (.decode (.lit 3) (some (.cRec, { lo := (.lit 0), hi := (.lit 6) }))))) (.stmt (.split (some { sblk := "LogicDataMerged0", yields := [{ lfam := "LogicData", patch := (.lit 0), logical := (.lit 0), lkind := .z, boundDepth := 0 }, { lfam := "LogicData", patch := (.lit 1), logical := (.lit 0), lkind := .z, boundDepth := 0 }] }))))) (.stmt (.condFrame [(.bits .cRec { lo := (.lit 4), hi := (.lit 6) } 0)] [{ lfam := "LogicData", patch := (.lit 0), logical := (.lit 0), lkind := .x, boundDepth := 0 }]))), ftotals := { tBits := (.lit 48), tAnc := (.lit 55), tQubits := (.lit 2) } }

def sourceText : Option String :=
  none

def qecText : String :=
  "\ncodes:\n  Surface [[9,1,3]]:\n    stab    X[1]X[2]\n    stab    X[0]X[1]X[3]X[4]\n    stab    X[4]X[5]X[7]X[8]\n    stab    X[6]X[7]\n    stab    Z[0]Z[3]\n    stab    Z[1]Z[2]Z[4]Z[5]\n    stab    Z[3]Z[4]Z[6]Z[7]\n    stab    Z[5]Z[8]\n    logX[0] X[0]X[3]X[6]\n    logZ[0] Z[0]Z[1]Z[2]\n  merged2 = canonical_product base=Surface factors=2 requires=commuting_factors(P) blocks=distinct(family,block) n=sum(n)+1 k=sum(k)-rank(P_mod_base_checks) distance=unclaimed ancillas=1 checks=(base_checks,P*X[a],X[a]) check_signs=decoded_outcomes check_scope=(P*X[a],X[a]) check_prepare=|+> check_read=X split=Z\n\nprogram[LogicData: 3, c: 48, ancilla: 55] (Surface[3] LogicData, Surface[0] LogicalAncilla):\n  alloc ancilla[0,1)\n  prepare |+> -> ancilla[0,1)\n  alloc ancilla[1,7)\n  merged2 LogicDataMerged0 = merge Z[LogicData[0][0]] Z[LogicData[1][0]] with ancilla[0,1) checks ancilla[1,7) -> c[0,6) commuting=proved\n  extract LogicDataMerged0[0][0] rounds=3 using ancilla[0,48) -> syndrome[0,48)\n  decode rounds=3 syndrome[0,48)\n  decode rounds=3 c[0,6)\n  Z[LogicData[0][0]] Z[LogicData[1][0]] = split LogicDataMerged0\n  frame on c[4,6) X[LogicData[0][0]]\n\nresource { merges: 1, extracts: 1, decodes: 2, allocs: 2, magic: 0, frames: 1, ppmrots: 0, log_meas: 0, calls: 0, loops: 0, guards: 0, preps: 0 }\n"

end FormalRV.CompilerExportTests.OverlappingParentAncilla

namespace FormalRV.CompilerExportTests.OverlappingParentAncilla

open FormalRV.QParamQEC.Syntax
open FormalRV.QParamPPM
open FormalRV.Compile.TranslationValidation

private def firstMeasurement : QParamPPMAST → List PFactorS
  | .meas q _ => [⟨q, .z, .q⟩]
  | .measP fs _ => fs
  | .app a b => match firstMeasurement a with
      | [] => firstMeasurement b
      | fs => fs
  | _ => []

private def checkLocal (src : QParamPPMAST) (prog : Prog) (e : Environment) : Bool :=
  match target.codes with
  | [] => false
  | code :: _ => checkMeasurement code target.mergedDecls e (firstMeasurement src)
      (prog.spine.take 8 |>.foldr Prog.seq .skip)

private def checkBodyLocal (offset : Nat := 0) (e : Environment := {}) : Bool :=
  match source.progBody with
  | none => false
  | some src => checkLocal src (target.body.spine.drop offset |>.foldr Prog.seq .skip) e

private def checkOutcomeSelector : Bool :=
  match readPrefix target.body.spine with
  | some (p, [.stmt (.condFrame [s] _)]) => p.checkSelector {} s
  | _ => false

private def checkSecondWithHistory : Bool :=
  match target.codes, readPrefix target.body.spine with
  | code :: _, some (first, rest) =>
    match readPrefix rest with
    | some (second, _) =>
      let e : Environment := {
        usedAncilla := [first.allocatedData.at {}, first.allocatedChecks.at {}] ++
          first.extraction.eanc.toList.map (fun b ↦ b.at {})
        usedRecord := [first.merged.mout.at {}]
        usedSyndrome := [first.extraction.edst.at {}] }
      second.check code target.mergedDecls e
    | _ => false
  | _, _ => false

theorem local_check : checkBodyLocal = false := by decide
#verify_clean local_check

theorem complete_traversal_check :
  FormalRV.Compile.ValidationTraversal.checkFile source target {} = false := by decide
#verify_clean complete_traversal_check



end FormalRV.CompilerExportTests.OverlappingParentAncilla


/-!
# Compiler artifact `FormalRV.CompilerExportTests.ReusedSecondSurgeryBands`

Generated from the actual OCaml source and target ASTs.
No compilation rule is replayed here, and loops and calls are not expanded.
The exporter, the source parser and the association of raw text with tree are trusted
boundaries.
-/

namespace FormalRV.CompilerExportTests.ReusedSecondSurgeryBands

def source : FormalRV.QParamQEC.Syntax.SourceFile :=
  { params := [], gadgets := [], progQubits := (some (.lit 3)), progBits := (some (.lit 8)), progBody := (some (.app (.measP [{ qubit := (.lit 0), kind := .z, reg := .q }, { qubit := (.lit 1), kind := .z, reg := .q }] { idx := (.lit 0), reg := .c }) (.app (.measP [{ qubit := (.lit 1), kind := .z, reg := .q }, { qubit := (.lit 2), kind := .z, reg := .q }] { idx := (.lit 1), reg := .c }) (.cond { idx := (.lit 1), reg := .c } (.frameP [{ qubit := (.lit 2), kind := .x, reg := .q }]))))), codeDecl := (some ("surface", 3)), witnessDecl := none, codes := [] }

def target : FormalRV.QParamQEC.Syntax.File :=
  { params := [], witness := [], codes := [{ name := "Surface", n := 9, k := 1, d := 3, stabs := [(.uniform .x [1, 2]), (.uniform .x [0, 1, 3, 4]), (.uniform .x [4, 5, 7, 8]), (.uniform .x [6, 7]), (.uniform .z [0, 3]), (.uniform .z [1, 2, 4, 5]), (.uniform .z [3, 4, 6, 7]), (.uniform .z [5, 8])], logX := [(.uniform .x [0, 3, 6])], logZ := [(.uniform .z [0, 1, 2])] }], mergedDecls := [("merged2", "Surface", 2)], gadgets := [], progFormals := [(.fam "Surface" (.lit 3) "LogicData"), (.fam "Surface" (.lit 0) "LogicalAncilla")], progQ := (some (.lit 3)), progC := (some (.lit 96)), progAnc := (some (.lit 110)), body := (.seq (.seq (.seq (.seq (.stmt (.alloc .phys { lo := (.lit 0), hi := (.lit 1) })) (.stmt (.prepPlus { lo := (.lit 0), hi := (.lit 1) }))) (.stmt (.alloc .phys { lo := (.lit 1), hi := (.lit 7) }))) (.seq (.seq (.seq (.seq (.stmt (.mergeOp [{ lfam := "LogicData", patch := (.lit 0), logical := (.lit 0), lkind := .z, boundDepth := 0 }, { lfam := "LogicData", patch := (.lit 1), logical := (.lit 0), lkind := .z, boundDepth := 0 }] (some { mty := "merged2", mname := "LogicDataMerged0", manc := { lo := (.lit 0), hi := (.lit 1) }, mcheckAnc := { lo := (.lit 1), hi := (.lit 7) }, mout := { lo := (.lit 0), hi := (.lit 6) }, mcommuting := true }))) (.stmt (.extract (.lit 3) (some { eblk := { fam := "LogicDataMerged0", blk := (.lit 0), log := (.lit 0) }, edst := { lo := (.lit 0), hi := (.lit 48) }, eblocks := 2, eanc := (some { lo := (.lit 7), hi := (.lit 55) }), eparents := (some [{ lfam := "LogicData", patch := (.lit 0), logical := (.lit 0), lkind := .z, boundDepth := 0 }, { lfam := "LogicData", patch := (.lit 1), logical := (.lit 0), lkind := .z, boundDepth := 0 }]) })))) (.stmt (.decode (.lit 3) (some (.cSyn, { lo := (.lit 0), hi := (.lit 48) }))))) (.stmt (.decode (.lit 3) (some (.cRec, { lo := (.lit 0), hi := (.lit 6) }))))) (.stmt (.split (some { sblk := "LogicDataMerged0", yields := [{ lfam := "LogicData", patch := (.lit 0), logical := (.lit 0), lkind := .z, boundDepth := 0 }, { lfam := "LogicData", patch := (.lit 1), logical := (.lit 0), lkind := .z, boundDepth := 0 }] }))))) (.seq (.seq (.seq (.seq (.stmt (.alloc .phys { lo := (.lit 0), hi := (.lit 1) })) (.stmt (.prepPlus { lo := (.lit 0), hi := (.lit 1) }))) (.stmt (.alloc .phys { lo := (.lit 1), hi := (.lit 7) }))) (.seq (.seq (.seq (.seq (.stmt (.mergeOp [{ lfam := "LogicData", patch := (.lit 1), logical := (.lit 0), lkind := .z, boundDepth := 0 }, { lfam := "LogicData", patch := (.lit 2), logical := (.lit 0), lkind := .z, boundDepth := 0 }] (some { mty := "merged2", mname := "LogicDataMerged1", manc := { lo := (.lit 0), hi := (.lit 1) }, mcheckAnc := { lo := (.lit 1), hi := (.lit 7) }, mout := { lo := (.lit 0), hi := (.lit 6) }, mcommuting := true }))) (.stmt (.extract (.lit 3) (some { eblk := { fam := "LogicDataMerged1", blk := (.lit 0), log := (.lit 0) }, edst := { lo := (.lit 0), hi := (.lit 48) }, eblocks := 2, eanc := (some { lo := (.lit 7), hi := (.lit 55) }), eparents := (some [{ lfam := "LogicData", patch := (.lit 1), logical := (.lit 0), lkind := .z, boundDepth := 0 }, { lfam := "LogicData", patch := (.lit 2), logical := (.lit 0), lkind := .z, boundDepth := 0 }]) })))) (.stmt (.decode (.lit 3) (some (.cSyn, { lo := (.lit 0), hi := (.lit 48) }))))) (.stmt (.decode (.lit 3) (some (.cRec, { lo := (.lit 0), hi := (.lit 6) }))))) (.stmt (.split (some { sblk := "LogicDataMerged1", yields := [{ lfam := "LogicData", patch := (.lit 1), logical := (.lit 0), lkind := .z, boundDepth := 0 }, { lfam := "LogicData", patch := (.lit 2), logical := (.lit 0), lkind := .z, boundDepth := 0 }] }))))) (.stmt (.condFrame [(.bits .cRec { lo := (.lit 4), hi := (.lit 6) } 0)] [{ lfam := "LogicData", patch := (.lit 2), logical := (.lit 0), lkind := .x, boundDepth := 0 }])))), ftotals := { tBits := (.lit 96), tAnc := (.lit 110), tQubits := (.lit 3) } }

def sourceText : Option String :=
  none

def qecText : String :=
  "\ncodes:\n  Surface [[9,1,3]]:\n    stab    X[1]X[2]\n    stab    X[0]X[1]X[3]X[4]\n    stab    X[4]X[5]X[7]X[8]\n    stab    X[6]X[7]\n    stab    Z[0]Z[3]\n    stab    Z[1]Z[2]Z[4]Z[5]\n    stab    Z[3]Z[4]Z[6]Z[7]\n    stab    Z[5]Z[8]\n    logX[0] X[0]X[3]X[6]\n    logZ[0] Z[0]Z[1]Z[2]\n  merged2 = canonical_product base=Surface factors=2 requires=commuting_factors(P) blocks=distinct(family,block) n=sum(n)+1 k=sum(k)-rank(P_mod_base_checks) distance=unclaimed ancillas=1 checks=(base_checks,P*X[a],X[a]) check_signs=decoded_outcomes check_scope=(P*X[a],X[a]) check_prepare=|+> check_read=X split=Z\n\nprogram[LogicData: 3, c: 96, ancilla: 110] (Surface[3] LogicData, Surface[0] LogicalAncilla):\n  alloc ancilla[0,1)\n  prepare |+> -> ancilla[0,1)\n  alloc ancilla[1,7)\n  merged2 LogicDataMerged0 = merge Z[LogicData[0][0]] Z[LogicData[1][0]] with ancilla[0,1) checks ancilla[1,7) -> c[0,6) commuting=proved\n  extract LogicDataMerged0[0][0] rounds=3 using ancilla[7,55) -> syndrome[0,48)\n  decode rounds=3 syndrome[0,48)\n  decode rounds=3 c[0,6)\n  Z[LogicData[0][0]] Z[LogicData[1][0]] = split LogicDataMerged0\n  alloc ancilla[0,1)\n  prepare |+> -> ancilla[0,1)\n  alloc ancilla[1,7)\n  merged2 LogicDataMerged1 = merge Z[LogicData[1][0]] Z[LogicData[2][0]] with ancilla[0,1) checks ancilla[1,7) -> c[0,6) commuting=proved\n  extract LogicDataMerged1[0][0] rounds=3 using ancilla[7,55) -> syndrome[0,48)\n  decode rounds=3 syndrome[0,48)\n  decode rounds=3 c[0,6)\n  Z[LogicData[1][0]] Z[LogicData[2][0]] = split LogicDataMerged1\n  frame on c[4,6) X[LogicData[2][0]]\n\nresource { merges: 2, extracts: 2, decodes: 4, allocs: 4, magic: 0, frames: 1, ppmrots: 0, log_meas: 0, calls: 0, loops: 0, guards: 0, preps: 0 }\n"

end FormalRV.CompilerExportTests.ReusedSecondSurgeryBands

namespace FormalRV.CompilerExportTests.ReusedSecondSurgeryBands

open FormalRV.QParamQEC.Syntax
open FormalRV.QParamPPM
open FormalRV.Compile.TranslationValidation

private def firstMeasurement : QParamPPMAST → List PFactorS
  | .meas q _ => [⟨q, .z, .q⟩]
  | .measP fs _ => fs
  | .app a b => match firstMeasurement a with
      | [] => firstMeasurement b
      | fs => fs
  | _ => []

private def checkLocal (src : QParamPPMAST) (prog : Prog) (e : Environment) : Bool :=
  match target.codes with
  | [] => false
  | code :: _ => checkMeasurement code target.mergedDecls e (firstMeasurement src)
      (prog.spine.take 8 |>.foldr Prog.seq .skip)

private def checkBodyLocal (offset : Nat := 0) (e : Environment := {}) : Bool :=
  match source.progBody with
  | none => false
  | some src => checkLocal src (target.body.spine.drop offset |>.foldr Prog.seq .skip) e

private def checkOutcomeSelector : Bool :=
  match readPrefix target.body.spine with
  | some (p, [.stmt (.condFrame [s] _)]) => p.checkSelector {} s
  | _ => false

private def checkSecondWithHistory : Bool :=
  match target.codes, readPrefix target.body.spine with
  | code :: _, some (first, rest) =>
    match readPrefix rest with
    | some (second, _) =>
      let e : Environment := {
        usedAncilla := [first.allocatedData.at {}, first.allocatedChecks.at {}] ++
          first.extraction.eanc.toList.map (fun b ↦ b.at {})
        usedRecord := [first.merged.mout.at {}]
        usedSyndrome := [first.extraction.edst.at {}] }
      second.check code target.mergedDecls e
    | _ => false
  | _, _ => false

theorem reused_bands_rejected : checkSecondWithHistory = false := by decide
#verify_clean reused_bands_rejected

theorem complete_traversal_check :
  FormalRV.Compile.ValidationTraversal.checkFile source target {} = false := by decide
#verify_clean complete_traversal_check



end FormalRV.CompilerExportTests.ReusedSecondSurgeryBands


/-!
# Compiler artifact `FormalRV.CompilerExportTests.LostLoop`

Generated from the actual OCaml source and target ASTs.
No compilation rule is replayed here, and loops and calls are not expanded.
The exporter, the source parser and the association of raw text with tree are trusted
boundaries.
-/

namespace FormalRV.CompilerExportTests.LostLoop

def source : FormalRV.QParamQEC.Syntax.SourceFile :=
  { params := ["n"], gadgets := [], progQubits := (some (.var "n")), progBits := (some (.var "n")), progBody := (some (.forRange "i" (.lit 0) (.var "n") (.app (.meas (.var "i") (.var "i")) (.cond { idx := (.var "i"), reg := .c } (.frameP [{ qubit := (.var "i"), kind := .x, reg := .q }]))))), codeDecl := (some ("surface", 3)), witnessDecl := none, codes := [] }

def target : FormalRV.QParamQEC.Syntax.File :=
  { params := ["n"], witness := [], codes := [{ name := "Surface", n := 9, k := 1, d := 3, stabs := [(.uniform .x [1, 2]), (.uniform .x [0, 1, 3, 4]), (.uniform .x [4, 5, 7, 8]), (.uniform .x [6, 7]), (.uniform .z [0, 3]), (.uniform .z [1, 2, 4, 5]), (.uniform .z [3, 4, 6, 7]), (.uniform .z [5, 8])], logX := [(.uniform .x [0, 3, 6])], logZ := [(.uniform .z [0, 1, 2])] }], mergedDecls := [("merged1", "Surface", 1)], gadgets := [], progFormals := [(.fam "Surface" (.var "n") "LogicData"), (.fam "Surface" (.lit 0) "LogicalAncilla")], progQ := (some (.var "n")), progC := (some (.add (.var "n") (.add (.mul (.var "n") (.lit 24)) (.mul (.var "n") (.lit 6))))), progAnc := (some (.mul (.var "n") (.lit 31))), body := (.seq (.seq (.seq (.seq (.stmt (.alloc .phys { lo := (.add (.mul (.var "i") (.lit 31)) (.lit 0)), hi := (.add (.mul (.var "i") (.lit 31)) (.lit 1)) })) (.stmt (.prepPlus { lo := (.add (.mul (.var "i") (.lit 31)) (.lit 0)), hi := (.add (.mul (.var "i") (.lit 31)) (.lit 1)) }))) (.stmt (.alloc .phys { lo := (.add (.mul (.var "i") (.lit 31)) (.lit 1)), hi := (.add (.mul (.var "i") (.lit 31)) (.lit 7)) }))) (.seq (.seq (.seq (.seq (.stmt (.mergeOp [{ lfam := "LogicData", patch := (.var "i"), logical := (.lit 0), lkind := .z, boundDepth := 0 }] (some { mty := "merged1", mname := "LogicDataMerged0", manc := { lo := (.add (.mul (.var "i") (.lit 31)) (.lit 0)), hi := (.add (.mul (.var "i") (.lit 31)) (.lit 1)) }, mcheckAnc := { lo := (.add (.mul (.var "i") (.lit 31)) (.lit 1)), hi := (.add (.mul (.var "i") (.lit 31)) (.lit 7)) }, mout := { lo := (.add (.mul (.var "i") (.lit 6)) (.lit 0)), hi := (.add (.mul (.var "i") (.lit 6)) (.lit 6)) }, mcommuting := true }))) (.stmt (.extract (.lit 3) (some { eblk := { fam := "LogicDataMerged0", blk := (.lit 0), log := (.lit 0) }, edst := { lo := (.add (.mul (.var "i") (.lit 24)) (.lit 0)), hi := (.add (.mul (.var "i") (.lit 24)) (.lit 24)) }, eblocks := 1, eanc := (some { lo := (.add (.mul (.var "i") (.lit 31)) (.lit 7)), hi := (.add (.mul (.var "i") (.lit 31)) (.lit 31)) }), eparents := (some [{ lfam := "LogicData", patch := (.var "i"), logical := (.lit 0), lkind := .z, boundDepth := 0 }]) })))) (.stmt (.decode (.lit 3) (some (.cSyn, { lo := (.add (.mul (.var "i") (.lit 24)) (.lit 0)), hi := (.add (.mul (.var "i") (.lit 24)) (.lit 24)) }))))) (.stmt (.decode (.lit 3) (some (.cRec, { lo := (.add (.mul (.var "i") (.lit 6)) (.lit 0)), hi := (.add (.mul (.var "i") (.lit 6)) (.lit 6)) }))))) (.stmt (.split (some { sblk := "LogicDataMerged0", yields := [{ lfam := "LogicData", patch := (.var "i"), logical := (.lit 0), lkind := .z, boundDepth := 0 }] }))))) (.stmt (.condFrame [(.bits .cRec { lo := (.add (.mul (.var "i") (.lit 6)) (.lit 4)), hi := (.add (.mul (.var "i") (.lit 6)) (.lit 6)) } 1)] [{ lfam := "LogicData", patch := (.var "i"), logical := (.lit 0), lkind := .x, boundDepth := 0 }]))), ftotals := { tBits := (.add (.mul (.var "n") (.lit 24)) (.mul (.var "n") (.lit 6))), tAnc := (.mul (.var "n") (.lit 31)), tQubits := (.lit 1) } }

def sourceText : Option String :=
  none

def qecText : String :=
  "params  n\n\ncodes:\n  Surface [[9,1,3]]:\n    stab    X[1]X[2]\n    stab    X[0]X[1]X[3]X[4]\n    stab    X[4]X[5]X[7]X[8]\n    stab    X[6]X[7]\n    stab    Z[0]Z[3]\n    stab    Z[1]Z[2]Z[4]Z[5]\n    stab    Z[3]Z[4]Z[6]Z[7]\n    stab    Z[5]Z[8]\n    logX[0] X[0]X[3]X[6]\n    logZ[0] Z[0]Z[1]Z[2]\n  merged1 = canonical_product base=Surface factors=1 requires=commuting_factors(P) blocks=distinct(family,block) n=sum(n)+1 k=sum(k)-rank(P_mod_base_checks) distance=unclaimed ancillas=1 checks=(base_checks,P*X[a],X[a]) check_signs=decoded_outcomes check_scope=(P*X[a],X[a]) check_prepare=|+> check_read=X split=Z\n\nprogram[LogicData: n, c: n*31, ancilla: n*31] (Surface[n] LogicData, Surface[0] LogicalAncilla):\n  alloc ancilla[i*31,i*31 + 1)\n  prepare |+> -> ancilla[i*31,i*31 + 1)\n  alloc ancilla[i*31 + 1,i*31 + 7)\n  merged1 LogicDataMerged0 = merge Z[LogicData[i][0]] with ancilla[i*31,i*31 + 1) checks ancilla[i*31 + 1,i*31 + 7) -> c[i*6,i*6 + 6) commuting=proved\n  extract LogicDataMerged0[0][0] rounds=3 using ancilla[i*31 + 7,i*31 + 31) -> syndrome[i*24,i*24 + 24)\n  decode rounds=3 syndrome[i*24,i*24 + 24)\n  decode rounds=3 c[i*6,i*6 + 6)\n  Z[LogicData[i][0]] = split LogicDataMerged0\n  frame on c[i*6 + 4,i*6 + 6) X[LogicData[i][0]]\n\nresource { merges: 1, extracts: 1, decodes: 2, allocs: 2, magic: 0, frames: 1, ppmrots: 0, log_meas: 0, calls: 0, loops: 0, guards: 0, preps: 0 }\n"

end FormalRV.CompilerExportTests.LostLoop

namespace FormalRV.CompilerExportTests.LostLoop

open FormalRV.QParamQEC.Syntax
open FormalRV.QParamPPM
open FormalRV.Compile.TranslationValidation

private def firstMeasurement : QParamPPMAST → List PFactorS
  | .meas q _ => [⟨q, .z, .q⟩]
  | .measP fs _ => fs
  | .app a b => match firstMeasurement a with
      | [] => firstMeasurement b
      | fs => fs
  | _ => []

private def checkLocal (src : QParamPPMAST) (prog : Prog) (e : Environment) : Bool :=
  match target.codes with
  | [] => false
  | code :: _ => checkMeasurement code target.mergedDecls e (firstMeasurement src)
      (prog.spine.take 8 |>.foldr Prog.seq .skip)

private def checkBodyLocal (offset : Nat := 0) (e : Environment := {}) : Bool :=
  match source.progBody with
  | none => false
  | some src => checkLocal src (target.body.spine.drop offset |>.foldr Prog.seq .skip) e

private def checkOutcomeSelector : Bool :=
  match readPrefix target.body.spine with
  | some (p, [.stmt (.condFrame [s] _)]) => p.checkSelector {} s
  | _ => false

private def checkSecondWithHistory : Bool :=
  match target.codes, readPrefix target.body.spine with
  | code :: _, some (first, rest) =>
    match readPrefix rest with
    | some (second, _) =>
      let e : Environment := {
        usedAncilla := [first.allocatedData.at {}, first.allocatedChecks.at {}] ++
          first.extraction.eanc.toList.map (fun b ↦ b.at {})
        usedRecord := [first.merged.mout.at {}]
        usedSyndrome := [first.extraction.edst.at {}] }
      second.check code target.mergedDecls e
    | _ => false
  | _, _ => false

-- Serialization coverage only: the current local measurement checker does not certify this change.

theorem complete_traversal_check :
  FormalRV.Compile.ValidationTraversal.checkFile source target { vars := [("n", 2)] } = false := by decide
#verify_clean complete_traversal_check



end FormalRV.CompilerExportTests.LostLoop


/-!
# Compiler artifact `FormalRV.CompilerExportTests.ReusedLoopBands`

Generated from the actual OCaml source and target ASTs.
No compilation rule is replayed here, and loops and calls are not expanded.
The exporter, the source parser and the association of raw text with tree are trusted
boundaries.
-/

namespace FormalRV.CompilerExportTests.ReusedLoopBands

def source : FormalRV.QParamQEC.Syntax.SourceFile :=
  { params := ["n"], gadgets := [], progQubits := (some (.var "n")), progBits := (some (.var "n")), progBody := (some (.forRange "i" (.lit 0) (.var "n") (.app (.meas (.var "i") (.var "i")) (.cond { idx := (.var "i"), reg := .c } (.frameP [{ qubit := (.var "i"), kind := .x, reg := .q }]))))), codeDecl := (some ("surface", 3)), witnessDecl := none, codes := [] }

def target : FormalRV.QParamQEC.Syntax.File :=
  { params := ["n"], witness := [], codes := [{ name := "Surface", n := 9, k := 1, d := 3, stabs := [(.uniform .x [1, 2]), (.uniform .x [0, 1, 3, 4]), (.uniform .x [4, 5, 7, 8]), (.uniform .x [6, 7]), (.uniform .z [0, 3]), (.uniform .z [1, 2, 4, 5]), (.uniform .z [3, 4, 6, 7]), (.uniform .z [5, 8])], logX := [(.uniform .x [0, 3, 6])], logZ := [(.uniform .z [0, 1, 2])] }], mergedDecls := [("merged1", "Surface", 1)], gadgets := [], progFormals := [(.fam "Surface" (.var "n") "LogicData"), (.fam "Surface" (.lit 0) "LogicalAncilla")], progQ := (some (.var "n")), progC := (some (.add (.var "n") (.add (.mul (.var "n") (.lit 24)) (.mul (.var "n") (.lit 6))))), progAnc := (some (.mul (.var "n") (.lit 31))), body := (.forRange "i" (.lit 0) (.var "n") (.seq (.seq (.seq (.seq (.stmt (.alloc .phys { lo := (.lit 0), hi := (.lit 1) })) (.stmt (.prepPlus { lo := (.lit 0), hi := (.lit 1) }))) (.stmt (.alloc .phys { lo := (.lit 1), hi := (.lit 7) }))) (.seq (.seq (.seq (.seq (.stmt (.mergeOp [{ lfam := "LogicData", patch := (.var "i"), logical := (.lit 0), lkind := .z, boundDepth := 0 }] (some { mty := "merged1", mname := "LogicDataMerged0", manc := { lo := (.lit 0), hi := (.lit 1) }, mcheckAnc := { lo := (.lit 1), hi := (.lit 7) }, mout := { lo := (.lit 0), hi := (.lit 6) }, mcommuting := true }))) (.stmt (.extract (.lit 3) (some { eblk := { fam := "LogicDataMerged0", blk := (.lit 0), log := (.lit 0) }, edst := { lo := (.lit 0), hi := (.lit 24) }, eblocks := 1, eanc := (some { lo := (.lit 7), hi := (.lit 31) }), eparents := (some [{ lfam := "LogicData", patch := (.var "i"), logical := (.lit 0), lkind := .z, boundDepth := 0 }]) })))) (.stmt (.decode (.lit 3) (some (.cSyn, { lo := (.lit 0), hi := (.lit 24) }))))) (.stmt (.decode (.lit 3) (some (.cRec, { lo := (.lit 0), hi := (.lit 6) }))))) (.stmt (.split (some { sblk := "LogicDataMerged0", yields := [{ lfam := "LogicData", patch := (.var "i"), logical := (.lit 0), lkind := .z, boundDepth := 0 }] }))))) (.stmt (.condFrame [(.bits .cRec { lo := (.lit 4), hi := (.lit 6) } 1)] [{ lfam := "LogicData", patch := (.var "i"), logical := (.lit 0), lkind := .x, boundDepth := 0 }])))), ftotals := { tBits := (.add (.mul (.var "n") (.lit 24)) (.mul (.var "n") (.lit 6))), tAnc := (.mul (.var "n") (.lit 31)), tQubits := (.lit 1) } }

def sourceText : Option String :=
  none

def qecText : String :=
  "params  n\n\ncodes:\n  Surface [[9,1,3]]:\n    stab    X[1]X[2]\n    stab    X[0]X[1]X[3]X[4]\n    stab    X[4]X[5]X[7]X[8]\n    stab    X[6]X[7]\n    stab    Z[0]Z[3]\n    stab    Z[1]Z[2]Z[4]Z[5]\n    stab    Z[3]Z[4]Z[6]Z[7]\n    stab    Z[5]Z[8]\n    logX[0] X[0]X[3]X[6]\n    logZ[0] Z[0]Z[1]Z[2]\n  merged1 = canonical_product base=Surface factors=1 requires=commuting_factors(P) blocks=distinct(family,block) n=sum(n)+1 k=sum(k)-rank(P_mod_base_checks) distance=unclaimed ancillas=1 checks=(base_checks,P*X[a],X[a]) check_signs=decoded_outcomes check_scope=(P*X[a],X[a]) check_prepare=|+> check_read=X split=Z\n\nprogram[LogicData: n, c: n*31, ancilla: n*31] (Surface[n] LogicData, Surface[0] LogicalAncilla):\n  for 0 <= i < n:\n    alloc ancilla[0,1)\n    prepare |+> -> ancilla[0,1)\n    alloc ancilla[1,7)\n    merged1 LogicDataMerged0 = merge Z[LogicData[i][0]] with ancilla[0,1) checks ancilla[1,7) -> c[0,6) commuting=proved\n    extract LogicDataMerged0[0][0] rounds=3 using ancilla[7,31) -> syndrome[0,24)\n    decode rounds=3 syndrome[0,24)\n    decode rounds=3 c[0,6)\n    Z[LogicData[i][0]] = split LogicDataMerged0\n    frame on c[4,6) X[LogicData[i][0]]\n\nresource { merges: 1, extracts: 1, decodes: 2, allocs: 2, magic: 0, frames: 1, ppmrots: 0, log_meas: 0, calls: 0, loops: 1, guards: 0, preps: 0 }\n"

end FormalRV.CompilerExportTests.ReusedLoopBands

namespace FormalRV.CompilerExportTests.ReusedLoopBands

open FormalRV.QParamQEC.Syntax
open FormalRV.QParamPPM
open FormalRV.Compile.TranslationValidation

private def firstMeasurement : QParamPPMAST → List PFactorS
  | .meas q _ => [⟨q, .z, .q⟩]
  | .measP fs _ => fs
  | .app a b => match firstMeasurement a with
      | [] => firstMeasurement b
      | fs => fs
  | _ => []

private def checkLocal (src : QParamPPMAST) (prog : Prog) (e : Environment) : Bool :=
  match target.codes with
  | [] => false
  | code :: _ => checkMeasurement code target.mergedDecls e (firstMeasurement src)
      (prog.spine.take 8 |>.foldr Prog.seq .skip)

private def checkBodyLocal (offset : Nat := 0) (e : Environment := {}) : Bool :=
  match source.progBody with
  | none => false
  | some src => checkLocal src (target.body.spine.drop offset |>.foldr Prog.seq .skip) e

private def checkOutcomeSelector : Bool :=
  match readPrefix target.body.spine with
  | some (p, [.stmt (.condFrame [s] _)]) => p.checkSelector {} s
  | _ => false

private def checkSecondWithHistory : Bool :=
  match target.codes, readPrefix target.body.spine with
  | code :: _, some (first, rest) =>
    match readPrefix rest with
    | some (second, _) =>
      let e : Environment := {
        usedAncilla := [first.allocatedData.at {}, first.allocatedChecks.at {}] ++
          first.extraction.eanc.toList.map (fun b ↦ b.at {})
        usedRecord := [first.merged.mout.at {}]
        usedSyndrome := [first.extraction.edst.at {}] }
      second.check code target.mergedDecls e
    | _ => false
  | _, _ => false

-- Serialization coverage only: the current local measurement checker does not certify this change.

theorem complete_traversal_check :
  FormalRV.Compile.ValidationTraversal.checkFile source target { vars := [("n", 2)] } = false := by decide
#verify_clean complete_traversal_check



end FormalRV.CompilerExportTests.ReusedLoopBands


/-!
# Compiler artifact `FormalRV.CompilerExportTests.AscendingDescendingLoop`

Generated from the actual OCaml source and target ASTs.
No compilation rule is replayed here, and loops and calls are not expanded.
The exporter, the source parser and the association of raw text with tree are trusted
boundaries.
-/

namespace FormalRV.CompilerExportTests.AscendingDescendingLoop

def source : FormalRV.QParamQEC.Syntax.SourceFile :=
  { params := ["n"], gadgets := [], progQubits := (some (.var "n")), progBits := (some (.var "n")), progBody := (some (.forRangeDown "i" (.var "n") (.app (.meas (.var "i") (.var "i")) (.cond { idx := (.var "i"), reg := .c } (.frameP [{ qubit := (.var "i"), kind := .x, reg := .q }]))))), codeDecl := (some ("surface", 3)), witnessDecl := none, codes := [] }

def target : FormalRV.QParamQEC.Syntax.File :=
  { params := ["n"], witness := [], codes := [{ name := "Surface", n := 9, k := 1, d := 3, stabs := [(.uniform .x [1, 2]), (.uniform .x [0, 1, 3, 4]), (.uniform .x [4, 5, 7, 8]), (.uniform .x [6, 7]), (.uniform .z [0, 3]), (.uniform .z [1, 2, 4, 5]), (.uniform .z [3, 4, 6, 7]), (.uniform .z [5, 8])], logX := [(.uniform .x [0, 3, 6])], logZ := [(.uniform .z [0, 1, 2])] }], mergedDecls := [("merged1", "Surface", 1)], gadgets := [], progFormals := [(.fam "Surface" (.var "n") "LogicData"), (.fam "Surface" (.lit 0) "LogicalAncilla")], progQ := (some (.var "n")), progC := (some (.add (.var "n") (.add (.mul (.var "n") (.lit 24)) (.mul (.var "n") (.lit 6))))), progAnc := (some (.mul (.var "n") (.lit 31))), body := (.forRange "rv_d0" (.lit 0) (.var "n") (.forRange "i" (.var "rv_d0") (.add (.var "rv_d0") (.lit 1)) (.seq (.seq (.seq (.seq (.stmt (.alloc .phys { lo := (.add (.mul (.var "rv_d0") (.lit 31)) (.lit 0)), hi := (.add (.mul (.var "rv_d0") (.lit 31)) (.lit 1)) })) (.stmt (.prepPlus { lo := (.add (.mul (.var "rv_d0") (.lit 31)) (.lit 0)), hi := (.add (.mul (.var "rv_d0") (.lit 31)) (.lit 1)) }))) (.stmt (.alloc .phys { lo := (.add (.mul (.var "rv_d0") (.lit 31)) (.lit 1)), hi := (.add (.mul (.var "rv_d0") (.lit 31)) (.lit 7)) }))) (.seq (.seq (.seq (.seq (.stmt (.mergeOp [{ lfam := "LogicData", patch := (.var "i"), logical := (.lit 0), lkind := .z, boundDepth := 0 }] (some { mty := "merged1", mname := "LogicDataMerged0", manc := { lo := (.add (.mul (.var "rv_d0") (.lit 31)) (.lit 0)), hi := (.add (.mul (.var "rv_d0") (.lit 31)) (.lit 1)) }, mcheckAnc := { lo := (.add (.mul (.var "rv_d0") (.lit 31)) (.lit 1)), hi := (.add (.mul (.var "rv_d0") (.lit 31)) (.lit 7)) }, mout := { lo := (.add (.mul (.var "rv_d0") (.lit 6)) (.lit 0)), hi := (.add (.mul (.var "rv_d0") (.lit 6)) (.lit 6)) }, mcommuting := true }))) (.stmt (.extract (.lit 3) (some { eblk := { fam := "LogicDataMerged0", blk := (.lit 0), log := (.lit 0) }, edst := { lo := (.add (.mul (.var "rv_d0") (.lit 24)) (.lit 0)), hi := (.add (.mul (.var "rv_d0") (.lit 24)) (.lit 24)) }, eblocks := 1, eanc := (some { lo := (.add (.mul (.var "rv_d0") (.lit 31)) (.lit 7)), hi := (.add (.mul (.var "rv_d0") (.lit 31)) (.lit 31)) }), eparents := (some [{ lfam := "LogicData", patch := (.var "i"), logical := (.lit 0), lkind := .z, boundDepth := 0 }]) })))) (.stmt (.decode (.lit 3) (some (.cSyn, { lo := (.add (.mul (.var "rv_d0") (.lit 24)) (.lit 0)), hi := (.add (.mul (.var "rv_d0") (.lit 24)) (.lit 24)) }))))) (.stmt (.decode (.lit 3) (some (.cRec, { lo := (.add (.mul (.var "rv_d0") (.lit 6)) (.lit 0)), hi := (.add (.mul (.var "rv_d0") (.lit 6)) (.lit 6)) }))))) (.stmt (.split (some { sblk := "LogicDataMerged0", yields := [{ lfam := "LogicData", patch := (.var "i"), logical := (.lit 0), lkind := .z, boundDepth := 0 }] }))))) (.stmt (.condFrame [(.bits .cRec { lo := (.add (.mul (.var "rv_d0") (.lit 6)) (.lit 4)), hi := (.add (.mul (.var "rv_d0") (.lit 6)) (.lit 6)) } 1)] [{ lfam := "LogicData", patch := (.var "i"), logical := (.lit 0), lkind := .x, boundDepth := 0 }]))))), ftotals := { tBits := (.add (.mul (.var "n") (.lit 24)) (.mul (.var "n") (.lit 6))), tAnc := (.mul (.var "n") (.lit 31)), tQubits := (.lit 1) } }

def sourceText : Option String :=
  none

def qecText : String :=
  "params  n\n\ncodes:\n  Surface [[9,1,3]]:\n    stab    X[1]X[2]\n    stab    X[0]X[1]X[3]X[4]\n    stab    X[4]X[5]X[7]X[8]\n    stab    X[6]X[7]\n    stab    Z[0]Z[3]\n    stab    Z[1]Z[2]Z[4]Z[5]\n    stab    Z[3]Z[4]Z[6]Z[7]\n    stab    Z[5]Z[8]\n    logX[0] X[0]X[3]X[6]\n    logZ[0] Z[0]Z[1]Z[2]\n  merged1 = canonical_product base=Surface factors=1 requires=commuting_factors(P) blocks=distinct(family,block) n=sum(n)+1 k=sum(k)-rank(P_mod_base_checks) distance=unclaimed ancillas=1 checks=(base_checks,P*X[a],X[a]) check_signs=decoded_outcomes check_scope=(P*X[a],X[a]) check_prepare=|+> check_read=X split=Z\n\nprogram[LogicData: n, c: n*31, ancilla: n*31] (Surface[n] LogicData, Surface[0] LogicalAncilla):\n  for 0 <= rv_d0 < n:\n    for rv_d0 <= i < rv_d0 + 1:\n      alloc ancilla[rv_d0*31,rv_d0*31 + 1)\n      prepare |+> -> ancilla[rv_d0*31,rv_d0*31 + 1)\n      alloc ancilla[rv_d0*31 + 1,rv_d0*31 + 7)\n      merged1 LogicDataMerged0 = merge Z[LogicData[i][0]] with ancilla[rv_d0*31,rv_d0*31 + 1) checks ancilla[rv_d0*31 + 1,rv_d0*31 + 7) -> c[rv_d0*6,rv_d0*6 + 6) commuting=proved\n      extract LogicDataMerged0[0][0] rounds=3 using ancilla[rv_d0*31 + 7,rv_d0*31 + 31) -> syndrome[rv_d0*24,rv_d0*24 + 24)\n      decode rounds=3 syndrome[rv_d0*24,rv_d0*24 + 24)\n      decode rounds=3 c[rv_d0*6,rv_d0*6 + 6)\n      Z[LogicData[i][0]] = split LogicDataMerged0\n      frame on c[rv_d0*6 + 4,rv_d0*6 + 6) X[LogicData[i][0]]\n\nresource { merges: 1, extracts: 1, decodes: 2, allocs: 2, magic: 0, frames: 1, ppmrots: 0, log_meas: 0, calls: 0, loops: 2, guards: 0, preps: 0 }\n"

end FormalRV.CompilerExportTests.AscendingDescendingLoop

namespace FormalRV.CompilerExportTests.AscendingDescendingLoop

open FormalRV.QParamQEC.Syntax
open FormalRV.QParamPPM
open FormalRV.Compile.TranslationValidation

private def firstMeasurement : QParamPPMAST → List PFactorS
  | .meas q _ => [⟨q, .z, .q⟩]
  | .measP fs _ => fs
  | .app a b => match firstMeasurement a with
      | [] => firstMeasurement b
      | fs => fs
  | _ => []

private def checkLocal (src : QParamPPMAST) (prog : Prog) (e : Environment) : Bool :=
  match target.codes with
  | [] => false
  | code :: _ => checkMeasurement code target.mergedDecls e (firstMeasurement src)
      (prog.spine.take 8 |>.foldr Prog.seq .skip)

private def checkBodyLocal (offset : Nat := 0) (e : Environment := {}) : Bool :=
  match source.progBody with
  | none => false
  | some src => checkLocal src (target.body.spine.drop offset |>.foldr Prog.seq .skip) e

private def checkOutcomeSelector : Bool :=
  match readPrefix target.body.spine with
  | some (p, [.stmt (.condFrame [s] _)]) => p.checkSelector {} s
  | _ => false

private def checkSecondWithHistory : Bool :=
  match target.codes, readPrefix target.body.spine with
  | code :: _, some (first, rest) =>
    match readPrefix rest with
    | some (second, _) =>
      let e : Environment := {
        usedAncilla := [first.allocatedData.at {}, first.allocatedChecks.at {}] ++
          first.extraction.eanc.toList.map (fun b ↦ b.at {})
        usedRecord := [first.merged.mout.at {}]
        usedSyndrome := [first.extraction.edst.at {}] }
      second.check code target.mergedDecls e
    | _ => false
  | _, _ => false

-- Serialization coverage only: the current local measurement checker does not certify this change.

theorem complete_traversal_check :
  FormalRV.Compile.ValidationTraversal.checkFile source target { vars := [("n", 2)] } = false := by decide
#verify_clean complete_traversal_check



end FormalRV.CompilerExportTests.AscendingDescendingLoop


/-!
# Compiler artifact `FormalRV.CompilerExportTests.DoubledDescendingLoop`

Generated from the actual OCaml source and target ASTs.
No compilation rule is replayed here, and loops and calls are not expanded.
The exporter, the source parser and the association of raw text with tree are trusted
boundaries.
-/

namespace FormalRV.CompilerExportTests.DoubledDescendingLoop

def source : FormalRV.QParamQEC.Syntax.SourceFile :=
  { params := ["n"], gadgets := [], progQubits := (some (.var "n")), progBits := (some (.var "n")), progBody := (some (.forRangeDown "i" (.var "n") (.app (.meas (.var "i") (.var "i")) (.cond { idx := (.var "i"), reg := .c } (.frameP [{ qubit := (.var "i"), kind := .x, reg := .q }]))))), codeDecl := (some ("surface", 3)), witnessDecl := none, codes := [] }

def target : FormalRV.QParamQEC.Syntax.File :=
  { params := ["n"], witness := [], codes := [{ name := "Surface", n := 9, k := 1, d := 3, stabs := [(.uniform .x [1, 2]), (.uniform .x [0, 1, 3, 4]), (.uniform .x [4, 5, 7, 8]), (.uniform .x [6, 7]), (.uniform .z [0, 3]), (.uniform .z [1, 2, 4, 5]), (.uniform .z [3, 4, 6, 7]), (.uniform .z [5, 8])], logX := [(.uniform .x [0, 3, 6])], logZ := [(.uniform .z [0, 1, 2])] }], mergedDecls := [("merged1", "Surface", 1)], gadgets := [], progFormals := [(.fam "Surface" (.var "n") "LogicData"), (.fam "Surface" (.lit 0) "LogicalAncilla")], progQ := (some (.var "n")), progC := (some (.add (.var "n") (.add (.mul (.var "n") (.lit 24)) (.mul (.var "n") (.lit 6))))), progAnc := (some (.mul (.var "n") (.lit 31))), body := (.forRange "rv_d0" (.lit 0) (.var "n") (.forRange "i" (.sub (.sub (.var "n") (.lit 1)) (.var "rv_d0")) (.add (.add (.sub (.sub (.var "n") (.lit 1)) (.var "rv_d0")) (.lit 1)) (.lit 1)) (.seq (.seq (.seq (.seq (.stmt (.alloc .phys { lo := (.add (.mul (.var "rv_d0") (.lit 31)) (.lit 0)), hi := (.add (.mul (.var "rv_d0") (.lit 31)) (.lit 1)) })) (.stmt (.prepPlus { lo := (.add (.mul (.var "rv_d0") (.lit 31)) (.lit 0)), hi := (.add (.mul (.var "rv_d0") (.lit 31)) (.lit 1)) }))) (.stmt (.alloc .phys { lo := (.add (.mul (.var "rv_d0") (.lit 31)) (.lit 1)), hi := (.add (.mul (.var "rv_d0") (.lit 31)) (.lit 7)) }))) (.seq (.seq (.seq (.seq (.stmt (.mergeOp [{ lfam := "LogicData", patch := (.var "i"), logical := (.lit 0), lkind := .z, boundDepth := 0 }] (some { mty := "merged1", mname := "LogicDataMerged0", manc := { lo := (.add (.mul (.var "rv_d0") (.lit 31)) (.lit 0)), hi := (.add (.mul (.var "rv_d0") (.lit 31)) (.lit 1)) }, mcheckAnc := { lo := (.add (.mul (.var "rv_d0") (.lit 31)) (.lit 1)), hi := (.add (.mul (.var "rv_d0") (.lit 31)) (.lit 7)) }, mout := { lo := (.add (.mul (.var "rv_d0") (.lit 6)) (.lit 0)), hi := (.add (.mul (.var "rv_d0") (.lit 6)) (.lit 6)) }, mcommuting := true }))) (.stmt (.extract (.lit 3) (some { eblk := { fam := "LogicDataMerged0", blk := (.lit 0), log := (.lit 0) }, edst := { lo := (.add (.mul (.var "rv_d0") (.lit 24)) (.lit 0)), hi := (.add (.mul (.var "rv_d0") (.lit 24)) (.lit 24)) }, eblocks := 1, eanc := (some { lo := (.add (.mul (.var "rv_d0") (.lit 31)) (.lit 7)), hi := (.add (.mul (.var "rv_d0") (.lit 31)) (.lit 31)) }), eparents := (some [{ lfam := "LogicData", patch := (.var "i"), logical := (.lit 0), lkind := .z, boundDepth := 0 }]) })))) (.stmt (.decode (.lit 3) (some (.cSyn, { lo := (.add (.mul (.var "rv_d0") (.lit 24)) (.lit 0)), hi := (.add (.mul (.var "rv_d0") (.lit 24)) (.lit 24)) }))))) (.stmt (.decode (.lit 3) (some (.cRec, { lo := (.add (.mul (.var "rv_d0") (.lit 6)) (.lit 0)), hi := (.add (.mul (.var "rv_d0") (.lit 6)) (.lit 6)) }))))) (.stmt (.split (some { sblk := "LogicDataMerged0", yields := [{ lfam := "LogicData", patch := (.var "i"), logical := (.lit 0), lkind := .z, boundDepth := 0 }] }))))) (.stmt (.condFrame [(.bits .cRec { lo := (.add (.mul (.var "rv_d0") (.lit 6)) (.lit 4)), hi := (.add (.mul (.var "rv_d0") (.lit 6)) (.lit 6)) } 1)] [{ lfam := "LogicData", patch := (.var "i"), logical := (.lit 0), lkind := .x, boundDepth := 0 }]))))), ftotals := { tBits := (.add (.mul (.var "n") (.lit 24)) (.mul (.var "n") (.lit 6))), tAnc := (.mul (.var "n") (.lit 31)), tQubits := (.lit 1) } }

def sourceText : Option String :=
  none

def qecText : String :=
  "params  n\n\ncodes:\n  Surface [[9,1,3]]:\n    stab    X[1]X[2]\n    stab    X[0]X[1]X[3]X[4]\n    stab    X[4]X[5]X[7]X[8]\n    stab    X[6]X[7]\n    stab    Z[0]Z[3]\n    stab    Z[1]Z[2]Z[4]Z[5]\n    stab    Z[3]Z[4]Z[6]Z[7]\n    stab    Z[5]Z[8]\n    logX[0] X[0]X[3]X[6]\n    logZ[0] Z[0]Z[1]Z[2]\n  merged1 = canonical_product base=Surface factors=1 requires=commuting_factors(P) blocks=distinct(family,block) n=sum(n)+1 k=sum(k)-rank(P_mod_base_checks) distance=unclaimed ancillas=1 checks=(base_checks,P*X[a],X[a]) check_signs=decoded_outcomes check_scope=(P*X[a],X[a]) check_prepare=|+> check_read=X split=Z\n\nprogram[LogicData: n, c: n*31, ancilla: n*31] (Surface[n] LogicData, Surface[0] LogicalAncilla):\n  for 0 <= rv_d0 < n:\n    for n - 1 - rv_d0 <= i < n - 1 - rv_d0 + 2:\n      alloc ancilla[rv_d0*31,rv_d0*31 + 1)\n      prepare |+> -> ancilla[rv_d0*31,rv_d0*31 + 1)\n      alloc ancilla[rv_d0*31 + 1,rv_d0*31 + 7)\n      merged1 LogicDataMerged0 = merge Z[LogicData[i][0]] with ancilla[rv_d0*31,rv_d0*31 + 1) checks ancilla[rv_d0*31 + 1,rv_d0*31 + 7) -> c[rv_d0*6,rv_d0*6 + 6) commuting=proved\n      extract LogicDataMerged0[0][0] rounds=3 using ancilla[rv_d0*31 + 7,rv_d0*31 + 31) -> syndrome[rv_d0*24,rv_d0*24 + 24)\n      decode rounds=3 syndrome[rv_d0*24,rv_d0*24 + 24)\n      decode rounds=3 c[rv_d0*6,rv_d0*6 + 6)\n      Z[LogicData[i][0]] = split LogicDataMerged0\n      frame on c[rv_d0*6 + 4,rv_d0*6 + 6) X[LogicData[i][0]]\n\nresource { merges: 1, extracts: 1, decodes: 2, allocs: 2, magic: 0, frames: 1, ppmrots: 0, log_meas: 0, calls: 0, loops: 2, guards: 0, preps: 0 }\n"

end FormalRV.CompilerExportTests.DoubledDescendingLoop

namespace FormalRV.CompilerExportTests.DoubledDescendingLoop

open FormalRV.QParamQEC.Syntax
open FormalRV.QParamPPM
open FormalRV.Compile.TranslationValidation

private def firstMeasurement : QParamPPMAST → List PFactorS
  | .meas q _ => [⟨q, .z, .q⟩]
  | .measP fs _ => fs
  | .app a b => match firstMeasurement a with
      | [] => firstMeasurement b
      | fs => fs
  | _ => []

private def checkLocal (src : QParamPPMAST) (prog : Prog) (e : Environment) : Bool :=
  match target.codes with
  | [] => false
  | code :: _ => checkMeasurement code target.mergedDecls e (firstMeasurement src)
      (prog.spine.take 8 |>.foldr Prog.seq .skip)

private def checkBodyLocal (offset : Nat := 0) (e : Environment := {}) : Bool :=
  match source.progBody with
  | none => false
  | some src => checkLocal src (target.body.spine.drop offset |>.foldr Prog.seq .skip) e

private def checkOutcomeSelector : Bool :=
  match readPrefix target.body.spine with
  | some (p, [.stmt (.condFrame [s] _)]) => p.checkSelector {} s
  | _ => false

private def checkSecondWithHistory : Bool :=
  match target.codes, readPrefix target.body.spine with
  | code :: _, some (first, rest) =>
    match readPrefix rest with
    | some (second, _) =>
      let e : Environment := {
        usedAncilla := [first.allocatedData.at {}, first.allocatedChecks.at {}] ++
          first.extraction.eanc.toList.map (fun b ↦ b.at {})
        usedRecord := [first.merged.mout.at {}]
        usedSyndrome := [first.extraction.edst.at {}] }
      second.check code target.mergedDecls e
    | _ => false
  | _, _ => false

-- Serialization coverage only: the current local measurement checker does not certify this change.

theorem complete_traversal_check :
  FormalRV.Compile.ValidationTraversal.checkFile source target { vars := [("n", 2)] } = false := by decide
#verify_clean complete_traversal_check



end FormalRV.CompilerExportTests.DoubledDescendingLoop


/-!
# Compiler artifact `FormalRV.CompilerExportTests.DoubledParameterGuard`

Generated from the actual OCaml source and target ASTs.
No compilation rule is replayed here, and loops and calls are not expanded.
The exporter, the source parser and the association of raw text with tree are trusted
boundaries.
-/

namespace FormalRV.CompilerExportTests.DoubledParameterGuard

def source : FormalRV.QParamQEC.Syntax.SourceFile :=
  { params := ["n"], gadgets := [], progQubits := (some (.lit 2)), progBits := (some (.lit 1)), progBody := (some (.ite (.nonzero (.var "n")) (.app (.meas (.lit 0) (.lit 0)) (.cond { idx := (.lit 0), reg := .c } (.frameP [{ qubit := (.lit 0), kind := .x, reg := .q }]))) (.app (.measP [{ qubit := (.lit 1), kind := .x, reg := .q }] { idx := (.lit 0), reg := .c }) (.cond { idx := (.lit 0), reg := .c } (.frameP [{ qubit := (.lit 1), kind := .x, reg := .q }]))))), codeDecl := (some ("surface", 3)), witnessDecl := none, codes := [] }

def target : FormalRV.QParamQEC.Syntax.File :=
  { params := ["n"], witness := [], codes := [{ name := "Surface", n := 9, k := 1, d := 3, stabs := [(.uniform .x [1, 2]), (.uniform .x [0, 1, 3, 4]), (.uniform .x [4, 5, 7, 8]), (.uniform .x [6, 7]), (.uniform .z [0, 3]), (.uniform .z [1, 2, 4, 5]), (.uniform .z [3, 4, 6, 7]), (.uniform .z [5, 8])], logX := [(.uniform .x [0, 3, 6])], logZ := [(.uniform .z [0, 1, 2])] }], mergedDecls := [("merged1", "Surface", 1)], gadgets := [], progFormals := [(.fam "Surface" (.lit 2) "LogicData"), (.fam "Surface" (.lit 0) "LogicalAncilla")], progQ := (some (.lit 2)), progC := (some (.lit 48)), progAnc := (some (.lit 62)), body := (.seq (.forRange "rv_g0" (.lit 0) (.lit 2) (.seq (.seq (.seq (.seq (.stmt (.alloc .phys { lo := (.lit 0), hi := (.lit 1) })) (.stmt (.prepPlus { lo := (.lit 0), hi := (.lit 1) }))) (.stmt (.alloc .phys { lo := (.lit 1), hi := (.lit 7) }))) (.seq (.seq (.seq (.seq (.stmt (.mergeOp [{ lfam := "LogicData", patch := (.lit 0), logical := (.lit 0), lkind := .z, boundDepth := 0 }] (some { mty := "merged1", mname := "LogicDataMerged0", manc := { lo := (.lit 0), hi := (.lit 1) }, mcheckAnc := { lo := (.lit 1), hi := (.lit 7) }, mout := { lo := (.lit 0), hi := (.lit 6) }, mcommuting := true }))) (.stmt (.extract (.lit 3) (some { eblk := { fam := "LogicDataMerged0", blk := (.lit 0), log := (.lit 0) }, edst := { lo := (.lit 0), hi := (.lit 24) }, eblocks := 1, eanc := (some { lo := (.lit 7), hi := (.lit 31) }), eparents := (some [{ lfam := "LogicData", patch := (.lit 0), logical := (.lit 0), lkind := .z, boundDepth := 0 }]) })))) (.stmt (.decode (.lit 3) (some (.cSyn, { lo := (.lit 0), hi := (.lit 24) }))))) (.stmt (.decode (.lit 3) (some (.cRec, { lo := (.lit 0), hi := (.lit 6) }))))) (.stmt (.split (some { sblk := "LogicDataMerged0", yields := [{ lfam := "LogicData", patch := (.lit 0), logical := (.lit 0), lkind := .z, boundDepth := 0 }] }))))) (.stmt (.condFrame [(.bits .cRec { lo := (.lit 4), hi := (.lit 6) } 0)] [{ lfam := "LogicData", patch := (.lit 0), logical := (.lit 0), lkind := .x, boundDepth := 0 }])))) (.forRange "rv_e0" (.lit 0) (.sub (.lit 1) (.sub (.lit 1) (.sub (.lit 1) (.var "n")))) (.seq (.seq (.seq (.seq (.stmt (.alloc .phys { lo := (.lit 31), hi := (.lit 32) })) (.stmt (.prepPlus { lo := (.lit 31), hi := (.lit 32) }))) (.stmt (.alloc .phys { lo := (.lit 32), hi := (.lit 38) }))) (.seq (.seq (.seq (.seq (.stmt (.mergeOp [{ lfam := "LogicData", patch := (.lit 1), logical := (.lit 0), lkind := .x, boundDepth := 0 }] (some { mty := "merged1", mname := "LogicDataMerged1", manc := { lo := (.lit 31), hi := (.lit 32) }, mcheckAnc := { lo := (.lit 32), hi := (.lit 38) }, mout := { lo := (.lit 6), hi := (.lit 12) }, mcommuting := true }))) (.stmt (.extract (.lit 3) (some { eblk := { fam := "LogicDataMerged1", blk := (.lit 0), log := (.lit 0) }, edst := { lo := (.lit 24), hi := (.lit 48) }, eblocks := 1, eanc := (some { lo := (.lit 38), hi := (.lit 62) }), eparents := (some [{ lfam := "LogicData", patch := (.lit 1), logical := (.lit 0), lkind := .x, boundDepth := 0 }]) })))) (.stmt (.decode (.lit 3) (some (.cSyn, { lo := (.lit 24), hi := (.lit 48) }))))) (.stmt (.decode (.lit 3) (some (.cRec, { lo := (.lit 6), hi := (.lit 12) }))))) (.stmt (.split (some { sblk := "LogicDataMerged1", yields := [{ lfam := "LogicData", patch := (.lit 1), logical := (.lit 0), lkind := .x, boundDepth := 0 }] }))))) (.stmt (.condFrame [(.bits .cRec { lo := (.lit 10), hi := (.lit 12) } 0)] [{ lfam := "LogicData", patch := (.lit 1), logical := (.lit 0), lkind := .x, boundDepth := 0 }]))))), ftotals := { tBits := (.lit 48), tAnc := (.lit 62), tQubits := (.lit 2) } }

def sourceText : Option String :=
  none

def qecText : String :=
  "params  n\n\ncodes:\n  Surface [[9,1,3]]:\n    stab    X[1]X[2]\n    stab    X[0]X[1]X[3]X[4]\n    stab    X[4]X[5]X[7]X[8]\n    stab    X[6]X[7]\n    stab    Z[0]Z[3]\n    stab    Z[1]Z[2]Z[4]Z[5]\n    stab    Z[3]Z[4]Z[6]Z[7]\n    stab    Z[5]Z[8]\n    logX[0] X[0]X[3]X[6]\n    logZ[0] Z[0]Z[1]Z[2]\n  merged1 = canonical_product base=Surface factors=1 requires=commuting_factors(P) blocks=distinct(family,block) n=sum(n)+1 k=sum(k)-rank(P_mod_base_checks) distance=unclaimed ancillas=1 checks=(base_checks,P*X[a],X[a]) check_signs=decoded_outcomes check_scope=(P*X[a],X[a]) check_prepare=|+> check_read=X split=Z\n\nprogram[LogicData: 2, c: 48, ancilla: 62] (Surface[2] LogicData, Surface[0] LogicalAncilla):\n  for 0 <= rv_g0 < 2:\n    alloc ancilla[0,1)\n    prepare |+> -> ancilla[0,1)\n    alloc ancilla[1,7)\n    merged1 LogicDataMerged0 = merge Z[LogicData[0][0]] with ancilla[0,1) checks ancilla[1,7) -> c[0,6) commuting=proved\n    extract LogicDataMerged0[0][0] rounds=3 using ancilla[7,31) -> syndrome[0,24)\n    decode rounds=3 syndrome[0,24)\n    decode rounds=3 c[0,6)\n    Z[LogicData[0][0]] = split LogicDataMerged0\n    frame on c[4,6) X[LogicData[0][0]]\n  for 0 <= rv_e0 < 1 - (1 - (1 - n)):\n    alloc ancilla[31,32)\n    prepare |+> -> ancilla[31,32)\n    alloc ancilla[32,38)\n    merged1 LogicDataMerged1 = merge X[LogicData[1][0]] with ancilla[31,32) checks ancilla[32,38) -> c[6,12) commuting=proved\n    extract LogicDataMerged1[0][0] rounds=3 using ancilla[38,62) -> syndrome[24,48)\n    decode rounds=3 syndrome[24,48)\n    decode rounds=3 c[6,12)\n    X[LogicData[1][0]] = split LogicDataMerged1\n    frame on c[10,12) X[LogicData[1][0]]\n\nresource { merges: 2, extracts: 2, decodes: 4, allocs: 4, magic: 0, frames: 2, ppmrots: 0, log_meas: 0, calls: 0, loops: 2, guards: 0, preps: 0 }\n"

end FormalRV.CompilerExportTests.DoubledParameterGuard

namespace FormalRV.CompilerExportTests.DoubledParameterGuard

open FormalRV.QParamQEC.Syntax
open FormalRV.QParamPPM
open FormalRV.Compile.TranslationValidation

private def firstMeasurement : QParamPPMAST → List PFactorS
  | .meas q _ => [⟨q, .z, .q⟩]
  | .measP fs _ => fs
  | .app a b => match firstMeasurement a with
      | [] => firstMeasurement b
      | fs => fs
  | _ => []

private def checkLocal (src : QParamPPMAST) (prog : Prog) (e : Environment) : Bool :=
  match target.codes with
  | [] => false
  | code :: _ => checkMeasurement code target.mergedDecls e (firstMeasurement src)
      (prog.spine.take 8 |>.foldr Prog.seq .skip)

private def checkBodyLocal (offset : Nat := 0) (e : Environment := {}) : Bool :=
  match source.progBody with
  | none => false
  | some src => checkLocal src (target.body.spine.drop offset |>.foldr Prog.seq .skip) e

private def checkOutcomeSelector : Bool :=
  match readPrefix target.body.spine with
  | some (p, [.stmt (.condFrame [s] _)]) => p.checkSelector {} s
  | _ => false

private def checkSecondWithHistory : Bool :=
  match target.codes, readPrefix target.body.spine with
  | code :: _, some (first, rest) =>
    match readPrefix rest with
    | some (second, _) =>
      let e : Environment := {
        usedAncilla := [first.allocatedData.at {}, first.allocatedChecks.at {}] ++
          first.extraction.eanc.toList.map (fun b ↦ b.at {})
        usedRecord := [first.merged.mout.at {}]
        usedSyndrome := [first.extraction.edst.at {}] }
      second.check code target.mergedDecls e
    | _ => false
  | _, _ => false

-- Serialization coverage only: the current local measurement checker does not certify this change.

theorem complete_traversal_check :
  FormalRV.Compile.ValidationTraversal.checkFile source target { vars := [("n", 2)] } = false := by decide
#verify_clean complete_traversal_check
theorem zero_parameter_mutation_refused :
  FormalRV.Compile.ValidationTraversal.checkFile source target { vars := [("n", 0)] } = false := by decide
#verify_clean zero_parameter_mutation_refused



end FormalRV.CompilerExportTests.DoubledParameterGuard


/-!
# Compiler artifact `FormalRV.CompilerExportTests.BothParameterArms`

Generated from the actual OCaml source and target ASTs.
No compilation rule is replayed here, and loops and calls are not expanded.
The exporter, the source parser and the association of raw text with tree are trusted
boundaries.
-/

namespace FormalRV.CompilerExportTests.BothParameterArms

def source : FormalRV.QParamQEC.Syntax.SourceFile :=
  { params := ["n"], gadgets := [], progQubits := (some (.lit 2)), progBits := (some (.lit 1)), progBody := (some (.ite (.nonzero (.var "n")) (.app (.meas (.lit 0) (.lit 0)) (.cond { idx := (.lit 0), reg := .c } (.frameP [{ qubit := (.lit 0), kind := .x, reg := .q }]))) (.app (.measP [{ qubit := (.lit 1), kind := .x, reg := .q }] { idx := (.lit 0), reg := .c }) (.cond { idx := (.lit 0), reg := .c } (.frameP [{ qubit := (.lit 1), kind := .x, reg := .q }]))))), codeDecl := (some ("surface", 3)), witnessDecl := none, codes := [] }

def target : FormalRV.QParamQEC.Syntax.File :=
  { params := ["n"], witness := [], codes := [{ name := "Surface", n := 9, k := 1, d := 3, stabs := [(.uniform .x [1, 2]), (.uniform .x [0, 1, 3, 4]), (.uniform .x [4, 5, 7, 8]), (.uniform .x [6, 7]), (.uniform .z [0, 3]), (.uniform .z [1, 2, 4, 5]), (.uniform .z [3, 4, 6, 7]), (.uniform .z [5, 8])], logX := [(.uniform .x [0, 3, 6])], logZ := [(.uniform .z [0, 1, 2])] }], mergedDecls := [("merged1", "Surface", 1)], gadgets := [], progFormals := [(.fam "Surface" (.lit 2) "LogicData"), (.fam "Surface" (.lit 0) "LogicalAncilla")], progQ := (some (.lit 2)), progC := (some (.lit 48)), progAnc := (some (.lit 62)), body := (.seq (.forRange "rv_g0" (.lit 0) (.lit 1) (.seq (.seq (.seq (.seq (.stmt (.alloc .phys { lo := (.lit 0), hi := (.lit 1) })) (.stmt (.prepPlus { lo := (.lit 0), hi := (.lit 1) }))) (.stmt (.alloc .phys { lo := (.lit 1), hi := (.lit 7) }))) (.seq (.seq (.seq (.seq (.stmt (.mergeOp [{ lfam := "LogicData", patch := (.lit 0), logical := (.lit 0), lkind := .z, boundDepth := 0 }] (some { mty := "merged1", mname := "LogicDataMerged0", manc := { lo := (.lit 0), hi := (.lit 1) }, mcheckAnc := { lo := (.lit 1), hi := (.lit 7) }, mout := { lo := (.lit 0), hi := (.lit 6) }, mcommuting := true }))) (.stmt (.extract (.lit 3) (some { eblk := { fam := "LogicDataMerged0", blk := (.lit 0), log := (.lit 0) }, edst := { lo := (.lit 0), hi := (.lit 24) }, eblocks := 1, eanc := (some { lo := (.lit 7), hi := (.lit 31) }), eparents := (some [{ lfam := "LogicData", patch := (.lit 0), logical := (.lit 0), lkind := .z, boundDepth := 0 }]) })))) (.stmt (.decode (.lit 3) (some (.cSyn, { lo := (.lit 0), hi := (.lit 24) }))))) (.stmt (.decode (.lit 3) (some (.cRec, { lo := (.lit 0), hi := (.lit 6) }))))) (.stmt (.split (some { sblk := "LogicDataMerged0", yields := [{ lfam := "LogicData", patch := (.lit 0), logical := (.lit 0), lkind := .z, boundDepth := 0 }] }))))) (.stmt (.condFrame [(.bits .cRec { lo := (.lit 4), hi := (.lit 6) } 0)] [{ lfam := "LogicData", patch := (.lit 0), logical := (.lit 0), lkind := .x, boundDepth := 0 }])))) (.forRange "rv_e0" (.lit 0) (.lit 1) (.seq (.seq (.seq (.seq (.stmt (.alloc .phys { lo := (.lit 31), hi := (.lit 32) })) (.stmt (.prepPlus { lo := (.lit 31), hi := (.lit 32) }))) (.stmt (.alloc .phys { lo := (.lit 32), hi := (.lit 38) }))) (.seq (.seq (.seq (.seq (.stmt (.mergeOp [{ lfam := "LogicData", patch := (.lit 1), logical := (.lit 0), lkind := .x, boundDepth := 0 }] (some { mty := "merged1", mname := "LogicDataMerged1", manc := { lo := (.lit 31), hi := (.lit 32) }, mcheckAnc := { lo := (.lit 32), hi := (.lit 38) }, mout := { lo := (.lit 6), hi := (.lit 12) }, mcommuting := true }))) (.stmt (.extract (.lit 3) (some { eblk := { fam := "LogicDataMerged1", blk := (.lit 0), log := (.lit 0) }, edst := { lo := (.lit 24), hi := (.lit 48) }, eblocks := 1, eanc := (some { lo := (.lit 38), hi := (.lit 62) }), eparents := (some [{ lfam := "LogicData", patch := (.lit 1), logical := (.lit 0), lkind := .x, boundDepth := 0 }]) })))) (.stmt (.decode (.lit 3) (some (.cSyn, { lo := (.lit 24), hi := (.lit 48) }))))) (.stmt (.decode (.lit 3) (some (.cRec, { lo := (.lit 6), hi := (.lit 12) }))))) (.stmt (.split (some { sblk := "LogicDataMerged1", yields := [{ lfam := "LogicData", patch := (.lit 1), logical := (.lit 0), lkind := .x, boundDepth := 0 }] }))))) (.stmt (.condFrame [(.bits .cRec { lo := (.lit 10), hi := (.lit 12) } 0)] [{ lfam := "LogicData", patch := (.lit 1), logical := (.lit 0), lkind := .x, boundDepth := 0 }]))))), ftotals := { tBits := (.lit 48), tAnc := (.lit 62), tQubits := (.lit 2) } }

def sourceText : Option String :=
  none

def qecText : String :=
  "params  n\n\ncodes:\n  Surface [[9,1,3]]:\n    stab    X[1]X[2]\n    stab    X[0]X[1]X[3]X[4]\n    stab    X[4]X[5]X[7]X[8]\n    stab    X[6]X[7]\n    stab    Z[0]Z[3]\n    stab    Z[1]Z[2]Z[4]Z[5]\n    stab    Z[3]Z[4]Z[6]Z[7]\n    stab    Z[5]Z[8]\n    logX[0] X[0]X[3]X[6]\n    logZ[0] Z[0]Z[1]Z[2]\n  merged1 = canonical_product base=Surface factors=1 requires=commuting_factors(P) blocks=distinct(family,block) n=sum(n)+1 k=sum(k)-rank(P_mod_base_checks) distance=unclaimed ancillas=1 checks=(base_checks,P*X[a],X[a]) check_signs=decoded_outcomes check_scope=(P*X[a],X[a]) check_prepare=|+> check_read=X split=Z\n\nprogram[LogicData: 2, c: 48, ancilla: 62] (Surface[2] LogicData, Surface[0] LogicalAncilla):\n  for 0 <= rv_g0 < 1:\n    alloc ancilla[0,1)\n    prepare |+> -> ancilla[0,1)\n    alloc ancilla[1,7)\n    merged1 LogicDataMerged0 = merge Z[LogicData[0][0]] with ancilla[0,1) checks ancilla[1,7) -> c[0,6) commuting=proved\n    extract LogicDataMerged0[0][0] rounds=3 using ancilla[7,31) -> syndrome[0,24)\n    decode rounds=3 syndrome[0,24)\n    decode rounds=3 c[0,6)\n    Z[LogicData[0][0]] = split LogicDataMerged0\n    frame on c[4,6) X[LogicData[0][0]]\n  for 0 <= rv_e0 < 1:\n    alloc ancilla[31,32)\n    prepare |+> -> ancilla[31,32)\n    alloc ancilla[32,38)\n    merged1 LogicDataMerged1 = merge X[LogicData[1][0]] with ancilla[31,32) checks ancilla[32,38) -> c[6,12) commuting=proved\n    extract LogicDataMerged1[0][0] rounds=3 using ancilla[38,62) -> syndrome[24,48)\n    decode rounds=3 syndrome[24,48)\n    decode rounds=3 c[6,12)\n    X[LogicData[1][0]] = split LogicDataMerged1\n    frame on c[10,12) X[LogicData[1][0]]\n\nresource { merges: 2, extracts: 2, decodes: 4, allocs: 4, magic: 0, frames: 2, ppmrots: 0, log_meas: 0, calls: 0, loops: 2, guards: 0, preps: 0 }\n"

end FormalRV.CompilerExportTests.BothParameterArms

namespace FormalRV.CompilerExportTests.BothParameterArms

open FormalRV.QParamQEC.Syntax
open FormalRV.QParamPPM
open FormalRV.Compile.TranslationValidation

private def firstMeasurement : QParamPPMAST → List PFactorS
  | .meas q _ => [⟨q, .z, .q⟩]
  | .measP fs _ => fs
  | .app a b => match firstMeasurement a with
      | [] => firstMeasurement b
      | fs => fs
  | _ => []

private def checkLocal (src : QParamPPMAST) (prog : Prog) (e : Environment) : Bool :=
  match target.codes with
  | [] => false
  | code :: _ => checkMeasurement code target.mergedDecls e (firstMeasurement src)
      (prog.spine.take 8 |>.foldr Prog.seq .skip)

private def checkBodyLocal (offset : Nat := 0) (e : Environment := {}) : Bool :=
  match source.progBody with
  | none => false
  | some src => checkLocal src (target.body.spine.drop offset |>.foldr Prog.seq .skip) e

private def checkOutcomeSelector : Bool :=
  match readPrefix target.body.spine with
  | some (p, [.stmt (.condFrame [s] _)]) => p.checkSelector {} s
  | _ => false

private def checkSecondWithHistory : Bool :=
  match target.codes, readPrefix target.body.spine with
  | code :: _, some (first, rest) =>
    match readPrefix rest with
    | some (second, _) =>
      let e : Environment := {
        usedAncilla := [first.allocatedData.at {}, first.allocatedChecks.at {}] ++
          first.extraction.eanc.toList.map (fun b ↦ b.at {})
        usedRecord := [first.merged.mout.at {}]
        usedSyndrome := [first.extraction.edst.at {}] }
      second.check code target.mergedDecls e
    | _ => false
  | _, _ => false

-- Serialization coverage only: the current local measurement checker does not certify this change.

theorem complete_traversal_check :
  FormalRV.Compile.ValidationTraversal.checkFile source target { vars := [("n", 2)] } = false := by decide
#verify_clean complete_traversal_check
theorem zero_parameter_mutation_refused :
  FormalRV.Compile.ValidationTraversal.checkFile source target { vars := [("n", 0)] } = false := by decide
#verify_clean zero_parameter_mutation_refused



end FormalRV.CompilerExportTests.BothParameterArms


/-!
# Compiler artifact `FormalRV.CompilerExportTests.WrongParameterArm`

Generated from the actual OCaml source and target ASTs.
No compilation rule is replayed here, and loops and calls are not expanded.
The exporter, the source parser and the association of raw text with tree are trusted
boundaries.
-/

namespace FormalRV.CompilerExportTests.WrongParameterArm

def source : FormalRV.QParamQEC.Syntax.SourceFile :=
  { params := ["n"], gadgets := [], progQubits := (some (.lit 2)), progBits := (some (.lit 1)), progBody := (some (.ite (.nonzero (.var "n")) (.app (.meas (.lit 0) (.lit 0)) (.cond { idx := (.lit 0), reg := .c } (.frameP [{ qubit := (.lit 0), kind := .x, reg := .q }]))) (.app (.measP [{ qubit := (.lit 1), kind := .x, reg := .q }] { idx := (.lit 0), reg := .c }) (.cond { idx := (.lit 0), reg := .c } (.frameP [{ qubit := (.lit 1), kind := .x, reg := .q }]))))), codeDecl := (some ("surface", 3)), witnessDecl := none, codes := [] }

def target : FormalRV.QParamQEC.Syntax.File :=
  { params := ["n"], witness := [], codes := [{ name := "Surface", n := 9, k := 1, d := 3, stabs := [(.uniform .x [1, 2]), (.uniform .x [0, 1, 3, 4]), (.uniform .x [4, 5, 7, 8]), (.uniform .x [6, 7]), (.uniform .z [0, 3]), (.uniform .z [1, 2, 4, 5]), (.uniform .z [3, 4, 6, 7]), (.uniform .z [5, 8])], logX := [(.uniform .x [0, 3, 6])], logZ := [(.uniform .z [0, 1, 2])] }], mergedDecls := [("merged1", "Surface", 1)], gadgets := [], progFormals := [(.fam "Surface" (.lit 2) "LogicData"), (.fam "Surface" (.lit 0) "LogicalAncilla")], progQ := (some (.lit 2)), progC := (some (.lit 48)), progAnc := (some (.lit 62)), body := (.seq (.forRange "rv_g0" (.lit 0) (.sub (.lit 1) (.sub (.lit 1) (.var "n"))) (.seq (.seq (.seq (.seq (.stmt (.alloc .phys { lo := (.lit 31), hi := (.lit 32) })) (.stmt (.prepPlus { lo := (.lit 31), hi := (.lit 32) }))) (.stmt (.alloc .phys { lo := (.lit 32), hi := (.lit 38) }))) (.seq (.seq (.seq (.seq (.stmt (.mergeOp [{ lfam := "LogicData", patch := (.lit 1), logical := (.lit 0), lkind := .x, boundDepth := 0 }] (some { mty := "merged1", mname := "LogicDataMerged1", manc := { lo := (.lit 31), hi := (.lit 32) }, mcheckAnc := { lo := (.lit 32), hi := (.lit 38) }, mout := { lo := (.lit 6), hi := (.lit 12) }, mcommuting := true }))) (.stmt (.extract (.lit 3) (some { eblk := { fam := "LogicDataMerged1", blk := (.lit 0), log := (.lit 0) }, edst := { lo := (.lit 24), hi := (.lit 48) }, eblocks := 1, eanc := (some { lo := (.lit 38), hi := (.lit 62) }), eparents := (some [{ lfam := "LogicData", patch := (.lit 1), logical := (.lit 0), lkind := .x, boundDepth := 0 }]) })))) (.stmt (.decode (.lit 3) (some (.cSyn, { lo := (.lit 24), hi := (.lit 48) }))))) (.stmt (.decode (.lit 3) (some (.cRec, { lo := (.lit 6), hi := (.lit 12) }))))) (.stmt (.split (some { sblk := "LogicDataMerged1", yields := [{ lfam := "LogicData", patch := (.lit 1), logical := (.lit 0), lkind := .x, boundDepth := 0 }] }))))) (.stmt (.condFrame [(.bits .cRec { lo := (.lit 10), hi := (.lit 12) } 0)] [{ lfam := "LogicData", patch := (.lit 1), logical := (.lit 0), lkind := .x, boundDepth := 0 }])))) (.forRange "rv_e0" (.lit 0) (.sub (.lit 1) (.sub (.lit 1) (.sub (.lit 1) (.var "n")))) (.seq (.seq (.seq (.seq (.stmt (.alloc .phys { lo := (.lit 0), hi := (.lit 1) })) (.stmt (.prepPlus { lo := (.lit 0), hi := (.lit 1) }))) (.stmt (.alloc .phys { lo := (.lit 1), hi := (.lit 7) }))) (.seq (.seq (.seq (.seq (.stmt (.mergeOp [{ lfam := "LogicData", patch := (.lit 0), logical := (.lit 0), lkind := .z, boundDepth := 0 }] (some { mty := "merged1", mname := "LogicDataMerged0", manc := { lo := (.lit 0), hi := (.lit 1) }, mcheckAnc := { lo := (.lit 1), hi := (.lit 7) }, mout := { lo := (.lit 0), hi := (.lit 6) }, mcommuting := true }))) (.stmt (.extract (.lit 3) (some { eblk := { fam := "LogicDataMerged0", blk := (.lit 0), log := (.lit 0) }, edst := { lo := (.lit 0), hi := (.lit 24) }, eblocks := 1, eanc := (some { lo := (.lit 7), hi := (.lit 31) }), eparents := (some [{ lfam := "LogicData", patch := (.lit 0), logical := (.lit 0), lkind := .z, boundDepth := 0 }]) })))) (.stmt (.decode (.lit 3) (some (.cSyn, { lo := (.lit 0), hi := (.lit 24) }))))) (.stmt (.decode (.lit 3) (some (.cRec, { lo := (.lit 0), hi := (.lit 6) }))))) (.stmt (.split (some { sblk := "LogicDataMerged0", yields := [{ lfam := "LogicData", patch := (.lit 0), logical := (.lit 0), lkind := .z, boundDepth := 0 }] }))))) (.stmt (.condFrame [(.bits .cRec { lo := (.lit 4), hi := (.lit 6) } 0)] [{ lfam := "LogicData", patch := (.lit 0), logical := (.lit 0), lkind := .x, boundDepth := 0 }]))))), ftotals := { tBits := (.lit 48), tAnc := (.lit 62), tQubits := (.lit 2) } }

def sourceText : Option String :=
  none

def qecText : String :=
  "params  n\n\ncodes:\n  Surface [[9,1,3]]:\n    stab    X[1]X[2]\n    stab    X[0]X[1]X[3]X[4]\n    stab    X[4]X[5]X[7]X[8]\n    stab    X[6]X[7]\n    stab    Z[0]Z[3]\n    stab    Z[1]Z[2]Z[4]Z[5]\n    stab    Z[3]Z[4]Z[6]Z[7]\n    stab    Z[5]Z[8]\n    logX[0] X[0]X[3]X[6]\n    logZ[0] Z[0]Z[1]Z[2]\n  merged1 = canonical_product base=Surface factors=1 requires=commuting_factors(P) blocks=distinct(family,block) n=sum(n)+1 k=sum(k)-rank(P_mod_base_checks) distance=unclaimed ancillas=1 checks=(base_checks,P*X[a],X[a]) check_signs=decoded_outcomes check_scope=(P*X[a],X[a]) check_prepare=|+> check_read=X split=Z\n\nprogram[LogicData: 2, c: 48, ancilla: 62] (Surface[2] LogicData, Surface[0] LogicalAncilla):\n  for 0 <= rv_g0 < 1 - (1 - n):\n    alloc ancilla[31,32)\n    prepare |+> -> ancilla[31,32)\n    alloc ancilla[32,38)\n    merged1 LogicDataMerged1 = merge X[LogicData[1][0]] with ancilla[31,32) checks ancilla[32,38) -> c[6,12) commuting=proved\n    extract LogicDataMerged1[0][0] rounds=3 using ancilla[38,62) -> syndrome[24,48)\n    decode rounds=3 syndrome[24,48)\n    decode rounds=3 c[6,12)\n    X[LogicData[1][0]] = split LogicDataMerged1\n    frame on c[10,12) X[LogicData[1][0]]\n  for 0 <= rv_e0 < 1 - (1 - (1 - n)):\n    alloc ancilla[0,1)\n    prepare |+> -> ancilla[0,1)\n    alloc ancilla[1,7)\n    merged1 LogicDataMerged0 = merge Z[LogicData[0][0]] with ancilla[0,1) checks ancilla[1,7) -> c[0,6) commuting=proved\n    extract LogicDataMerged0[0][0] rounds=3 using ancilla[7,31) -> syndrome[0,24)\n    decode rounds=3 syndrome[0,24)\n    decode rounds=3 c[0,6)\n    Z[LogicData[0][0]] = split LogicDataMerged0\n    frame on c[4,6) X[LogicData[0][0]]\n\nresource { merges: 2, extracts: 2, decodes: 4, allocs: 4, magic: 0, frames: 2, ppmrots: 0, log_meas: 0, calls: 0, loops: 2, guards: 0, preps: 0 }\n"

end FormalRV.CompilerExportTests.WrongParameterArm

namespace FormalRV.CompilerExportTests.WrongParameterArm

open FormalRV.QParamQEC.Syntax
open FormalRV.QParamPPM
open FormalRV.Compile.TranslationValidation

private def firstMeasurement : QParamPPMAST → List PFactorS
  | .meas q _ => [⟨q, .z, .q⟩]
  | .measP fs _ => fs
  | .app a b => match firstMeasurement a with
      | [] => firstMeasurement b
      | fs => fs
  | _ => []

private def checkLocal (src : QParamPPMAST) (prog : Prog) (e : Environment) : Bool :=
  match target.codes with
  | [] => false
  | code :: _ => checkMeasurement code target.mergedDecls e (firstMeasurement src)
      (prog.spine.take 8 |>.foldr Prog.seq .skip)

private def checkBodyLocal (offset : Nat := 0) (e : Environment := {}) : Bool :=
  match source.progBody with
  | none => false
  | some src => checkLocal src (target.body.spine.drop offset |>.foldr Prog.seq .skip) e

private def checkOutcomeSelector : Bool :=
  match readPrefix target.body.spine with
  | some (p, [.stmt (.condFrame [s] _)]) => p.checkSelector {} s
  | _ => false

private def checkSecondWithHistory : Bool :=
  match target.codes, readPrefix target.body.spine with
  | code :: _, some (first, rest) =>
    match readPrefix rest with
    | some (second, _) =>
      let e : Environment := {
        usedAncilla := [first.allocatedData.at {}, first.allocatedChecks.at {}] ++
          first.extraction.eanc.toList.map (fun b ↦ b.at {})
        usedRecord := [first.merged.mout.at {}]
        usedSyndrome := [first.extraction.edst.at {}] }
      second.check code target.mergedDecls e
    | _ => false
  | _, _ => false

-- Serialization coverage only: the current local measurement checker does not certify this change.

theorem complete_traversal_check :
  FormalRV.Compile.ValidationTraversal.checkFile source target { vars := [("n", 2)] } = false := by decide
#verify_clean complete_traversal_check
theorem zero_parameter_mutation_refused :
  FormalRV.Compile.ValidationTraversal.checkFile source target { vars := [("n", 0)] } = false := by decide
#verify_clean zero_parameter_mutation_refused



end FormalRV.CompilerExportTests.WrongParameterArm


/-!
# Compiler artifact `FormalRV.CompilerExportTests.LostCall`

Generated from the actual OCaml source and target ASTs.
No compilation rule is replayed here, and loops and calls are not expanded.
The exporter, the source parser and the association of raw text with tree are trusted
boundaries.
-/

namespace FormalRV.CompilerExportTests.LostCall

def source : FormalRV.QParamQEC.Syntax.SourceFile :=
  { params := ["n"], gadgets := [{ name := "resetWire", params := ["wire", "record"], body := (.app (.meas (.var "wire") (.var "record")) (.cond { idx := (.var "record"), reg := .c } (.frameP [{ qubit := (.var "wire"), kind := .x, reg := .q }]))) }], progQubits := (some (.var "n")), progBits := (some (.var "n")), progBody := (some (.forRange "i" (.lit 0) (.var "n") (.call "resetWire" [(.var "i"), (.var "i")] (.gen (.var "#i"))))), codeDecl := (some ("surface", 3)), witnessDecl := none, codes := [] }

def target : FormalRV.QParamQEC.Syntax.File :=
  { params := ["n"], witness := [], codes := [{ name := "Surface", n := 9, k := 1, d := 3, stabs := [(.uniform .x [1, 2]), (.uniform .x [0, 1, 3, 4]), (.uniform .x [4, 5, 7, 8]), (.uniform .x [6, 7]), (.uniform .z [0, 3]), (.uniform .z [1, 2, 4, 5]), (.uniform .z [3, 4, 6, 7]), (.uniform .z [5, 8])], logX := [(.uniform .x [0, 3, 6])], logZ := [(.uniform .z [0, 1, 2])] }], mergedDecls := [("merged1", "Surface", 1)], gadgets := [{ gname := "resetWire", gformals := [(.idx "wire"), (.idx "record"), (.idx "rv_database"), (.idx "rv_ancillabase"), (.idx "rv_logicalancillabase"), (.idx "rv_synbase"), (.idx "rv_recbase"), (.fam "Surface" (.var "n") "LogicData"), (.fam "Surface" (.lit 0) "LogicalAncilla")], gbody := (.seq (.seq (.seq (.seq (.stmt (.alloc .phys { lo := (.lit 0), hi := (.lit 1) })) (.stmt (.prepPlus { lo := (.lit 0), hi := (.lit 1) }))) (.stmt (.alloc .phys { lo := (.lit 1), hi := (.lit 7) }))) (.seq (.seq (.seq (.seq (.stmt (.mergeOp [{ lfam := "LogicData", patch := (.add (.var "rv_database") (.var "wire")), logical := (.lit 0), lkind := .z, boundDepth := 0 }] (some { mty := "merged1", mname := "LogicDataMerged0", manc := { lo := (.lit 0), hi := (.lit 1) }, mcheckAnc := { lo := (.lit 1), hi := (.lit 7) }, mout := { lo := (.lit 0), hi := (.lit 6) }, mcommuting := true }))) (.stmt (.extract (.lit 3) (some { eblk := { fam := "LogicDataMerged0", blk := (.lit 0), log := (.lit 0) }, edst := { lo := (.lit 0), hi := (.lit 24) }, eblocks := 1, eanc := (some { lo := (.lit 7), hi := (.lit 31) }), eparents := (some [{ lfam := "LogicData", patch := (.add (.var "rv_database") (.var "wire")), logical := (.lit 0), lkind := .z, boundDepth := 0 }]) })))) (.stmt (.decode (.lit 3) (some (.cSyn, { lo := (.lit 0), hi := (.lit 24) }))))) (.stmt (.decode (.lit 3) (some (.cRec, { lo := (.lit 0), hi := (.lit 6) }))))) (.stmt (.split (some { sblk := "LogicDataMerged0", yields := [{ lfam := "LogicData", patch := (.add (.var "rv_database") (.var "wire")), logical := (.lit 0), lkind := .z, boundDepth := 0 }] }))))) (.stmt (.condFrame [(.bits .cRec { lo := (.lit 4), hi := (.lit 6) } 0)] [{ lfam := "LogicData", patch := (.add (.var "rv_database") (.var "wire")), logical := (.lit 0), lkind := .x, boundDepth := 0 }]))), gtotals := { tBits := (.lit 24), tAnc := (.lit 31), tQubits := (.lit 1) } }], progFormals := [(.fam "Surface" (.var "n") "LogicData"), (.fam "Surface" (.lit 0) "LogicalAncilla")], progQ := (some (.var "n")), progC := (some (.add (.var "n") (.add (.mul (.var "n") (.lit 24)) (.mul (.var "n") (.lit 6))))), progAnc := (some (.mul (.var "n") (.lit 31))), body := (.forRange "i" (.lit 0) (.var "n") .skip), ftotals := { tBits := (.add (.mul (.var "n") (.lit 24)) (.mul (.var "n") (.lit 6))), tAnc := (.mul (.var "n") (.lit 31)), tQubits := (.lit 1) } }

def sourceText : Option String :=
  none

def qecText : String :=
  "params  n\n\ncodes:\n  Surface [[9,1,3]]:\n    stab    X[1]X[2]\n    stab    X[0]X[1]X[3]X[4]\n    stab    X[4]X[5]X[7]X[8]\n    stab    X[6]X[7]\n    stab    Z[0]Z[3]\n    stab    Z[1]Z[2]Z[4]Z[5]\n    stab    Z[3]Z[4]Z[6]Z[7]\n    stab    Z[5]Z[8]\n    logX[0] X[0]X[3]X[6]\n    logZ[0] Z[0]Z[1]Z[2]\n  merged1 = canonical_product base=Surface factors=1 requires=commuting_factors(P) blocks=distinct(family,block) n=sum(n)+1 k=sum(k)-rank(P_mod_base_checks) distance=unclaimed ancillas=1 checks=(base_checks,P*X[a],X[a]) check_signs=decoded_outcomes check_scope=(P*X[a],X[a]) check_prepare=|+> check_read=X split=Z\n\ngadget resetWire[LogicData: 1, c: 24, ancilla: 31](wire, record, rv_database, rv_ancillabase, rv_logicalancillabase, rv_synbase, rv_recbase, Surface[n] LogicData, Surface[0] LogicalAncilla):\n  alloc ancilla[0,1)\n  prepare |+> -> ancilla[0,1)\n  alloc ancilla[1,7)\n  merged1 LogicDataMerged0 = merge Z[LogicData[rv_database + wire][0]] with ancilla[0,1) checks ancilla[1,7) -> c[0,6) commuting=proved\n  extract LogicDataMerged0[0][0] rounds=3 using ancilla[7,31) -> syndrome[0,24)\n  decode rounds=3 syndrome[0,24)\n  decode rounds=3 c[0,6)\n  Z[LogicData[rv_database + wire][0]] = split LogicDataMerged0\n  frame on c[4,6) X[LogicData[rv_database + wire][0]]\n\nprogram[LogicData: n, c: n*31, ancilla: n*31] (Surface[n] LogicData, Surface[0] LogicalAncilla):\n  for 0 <= i < n:\n    skip\n\nresource { merges: 1, extracts: 1, decodes: 2, allocs: 2, magic: 0, frames: 1, ppmrots: 0, log_meas: 0, calls: 0, loops: 1, guards: 0, preps: 0 }\n"

end FormalRV.CompilerExportTests.LostCall

namespace FormalRV.CompilerExportTests.LostCall

open FormalRV.QParamQEC.Syntax
open FormalRV.QParamPPM
open FormalRV.Compile.TranslationValidation

private def firstMeasurement : QParamPPMAST → List PFactorS
  | .meas q _ => [⟨q, .z, .q⟩]
  | .measP fs _ => fs
  | .app a b => match firstMeasurement a with
      | [] => firstMeasurement b
      | fs => fs
  | _ => []

private def checkLocal (src : QParamPPMAST) (prog : Prog) (e : Environment) : Bool :=
  match target.codes with
  | [] => false
  | code :: _ => checkMeasurement code target.mergedDecls e (firstMeasurement src)
      (prog.spine.take 8 |>.foldr Prog.seq .skip)

private def checkBodyLocal (offset : Nat := 0) (e : Environment := {}) : Bool :=
  match source.progBody with
  | none => false
  | some src => checkLocal src (target.body.spine.drop offset |>.foldr Prog.seq .skip) e

private def checkOutcomeSelector : Bool :=
  match readPrefix target.body.spine with
  | some (p, [.stmt (.condFrame [s] _)]) => p.checkSelector {} s
  | _ => false

private def checkSecondWithHistory : Bool :=
  match target.codes, readPrefix target.body.spine with
  | code :: _, some (first, rest) =>
    match readPrefix rest with
    | some (second, _) =>
      let e : Environment := {
        usedAncilla := [first.allocatedData.at {}, first.allocatedChecks.at {}] ++
          first.extraction.eanc.toList.map (fun b ↦ b.at {})
        usedRecord := [first.merged.mout.at {}]
        usedSyndrome := [first.extraction.edst.at {}] }
      second.check code target.mergedDecls e
    | _ => false
  | _, _ => false

theorem local_gadget_measurement :
  (match source.gadgets, target.gadgets with
   | sg :: _, tg :: _ => checkLocal sg.body tg.gbody {}
   | _, _ => false) = true := by decide
#verify_clean local_gadget_measurement

theorem complete_traversal_check :
  FormalRV.Compile.ValidationTraversal.checkFile source target { vars := [("n", 2)] } = false := by decide
#verify_clean complete_traversal_check



end FormalRV.CompilerExportTests.LostCall


/-!
# Compiler artifact `FormalRV.CompilerExportTests.WrongCallActual`

Generated from the actual OCaml source and target ASTs.
No compilation rule is replayed here, and loops and calls are not expanded.
The exporter, the source parser and the association of raw text with tree are trusted
boundaries.
-/

namespace FormalRV.CompilerExportTests.WrongCallActual

def source : FormalRV.QParamQEC.Syntax.SourceFile :=
  { params := ["n"], gadgets := [{ name := "resetWire", params := ["wire", "record"], body := (.app (.meas (.var "wire") (.var "record")) (.cond { idx := (.var "record"), reg := .c } (.frameP [{ qubit := (.var "wire"), kind := .x, reg := .q }]))) }], progQubits := (some (.var "n")), progBits := (some (.var "n")), progBody := (some (.forRange "i" (.lit 0) (.var "n") (.call "resetWire" [(.var "i"), (.var "i")] (.gen (.var "#i"))))), codeDecl := (some ("surface", 3)), witnessDecl := none, codes := [] }

def target : FormalRV.QParamQEC.Syntax.File :=
  { params := ["n"], witness := [], codes := [{ name := "Surface", n := 9, k := 1, d := 3, stabs := [(.uniform .x [1, 2]), (.uniform .x [0, 1, 3, 4]), (.uniform .x [4, 5, 7, 8]), (.uniform .x [6, 7]), (.uniform .z [0, 3]), (.uniform .z [1, 2, 4, 5]), (.uniform .z [3, 4, 6, 7]), (.uniform .z [5, 8])], logX := [(.uniform .x [0, 3, 6])], logZ := [(.uniform .z [0, 1, 2])] }], mergedDecls := [("merged1", "Surface", 1)], gadgets := [{ gname := "resetWire", gformals := [(.idx "wire"), (.idx "record"), (.idx "rv_database"), (.idx "rv_ancillabase"), (.idx "rv_logicalancillabase"), (.idx "rv_synbase"), (.idx "rv_recbase"), (.fam "Surface" (.var "n") "LogicData"), (.fam "Surface" (.lit 0) "LogicalAncilla")], gbody := (.seq (.seq (.seq (.seq (.stmt (.alloc .phys { lo := (.lit 0), hi := (.lit 1) })) (.stmt (.prepPlus { lo := (.lit 0), hi := (.lit 1) }))) (.stmt (.alloc .phys { lo := (.lit 1), hi := (.lit 7) }))) (.seq (.seq (.seq (.seq (.stmt (.mergeOp [{ lfam := "LogicData", patch := (.add (.var "rv_database") (.var "wire")), logical := (.lit 0), lkind := .z, boundDepth := 0 }] (some { mty := "merged1", mname := "LogicDataMerged0", manc := { lo := (.lit 0), hi := (.lit 1) }, mcheckAnc := { lo := (.lit 1), hi := (.lit 7) }, mout := { lo := (.lit 0), hi := (.lit 6) }, mcommuting := true }))) (.stmt (.extract (.lit 3) (some { eblk := { fam := "LogicDataMerged0", blk := (.lit 0), log := (.lit 0) }, edst := { lo := (.lit 0), hi := (.lit 24) }, eblocks := 1, eanc := (some { lo := (.lit 7), hi := (.lit 31) }), eparents := (some [{ lfam := "LogicData", patch := (.add (.var "rv_database") (.var "wire")), logical := (.lit 0), lkind := .z, boundDepth := 0 }]) })))) (.stmt (.decode (.lit 3) (some (.cSyn, { lo := (.lit 0), hi := (.lit 24) }))))) (.stmt (.decode (.lit 3) (some (.cRec, { lo := (.lit 0), hi := (.lit 6) }))))) (.stmt (.split (some { sblk := "LogicDataMerged0", yields := [{ lfam := "LogicData", patch := (.add (.var "rv_database") (.var "wire")), logical := (.lit 0), lkind := .z, boundDepth := 0 }] }))))) (.stmt (.condFrame [(.bits .cRec { lo := (.lit 4), hi := (.lit 6) } 0)] [{ lfam := "LogicData", patch := (.add (.var "rv_database") (.var "wire")), logical := (.lit 0), lkind := .x, boundDepth := 0 }]))), gtotals := { tBits := (.lit 24), tAnc := (.lit 31), tQubits := (.lit 1) } }], progFormals := [(.fam "Surface" (.var "n") "LogicData"), (.fam "Surface" (.lit 0) "LogicalAncilla")], progQ := (some (.var "n")), progC := (some (.add (.var "n") (.add (.mul (.var "n") (.lit 24)) (.mul (.var "n") (.lit 6))))), progAnc := (some (.mul (.var "n") (.lit 31))), body := (.forRange "i" (.lit 0) (.var "n") (.call "resetWire" [(.add (.var "i") (.lit 1)), (.var "i"), (.lit 0), (.add (.mul (.var "i") (.lit 31)) (.lit 0)), (.add (.lit 0) (.lit 0)), (.add (.mul (.var "i") (.lit 24)) (.lit 0)), (.add (.mul (.var "i") (.lit 6)) (.lit 0)), (.var "LogicData"), (.var "LogicalAncilla")])), ftotals := { tBits := (.add (.mul (.var "n") (.lit 24)) (.mul (.var "n") (.lit 6))), tAnc := (.mul (.var "n") (.lit 31)), tQubits := (.lit 1) } }

def sourceText : Option String :=
  none

def qecText : String :=
  "params  n\n\ncodes:\n  Surface [[9,1,3]]:\n    stab    X[1]X[2]\n    stab    X[0]X[1]X[3]X[4]\n    stab    X[4]X[5]X[7]X[8]\n    stab    X[6]X[7]\n    stab    Z[0]Z[3]\n    stab    Z[1]Z[2]Z[4]Z[5]\n    stab    Z[3]Z[4]Z[6]Z[7]\n    stab    Z[5]Z[8]\n    logX[0] X[0]X[3]X[6]\n    logZ[0] Z[0]Z[1]Z[2]\n  merged1 = canonical_product base=Surface factors=1 requires=commuting_factors(P) blocks=distinct(family,block) n=sum(n)+1 k=sum(k)-rank(P_mod_base_checks) distance=unclaimed ancillas=1 checks=(base_checks,P*X[a],X[a]) check_signs=decoded_outcomes check_scope=(P*X[a],X[a]) check_prepare=|+> check_read=X split=Z\n\ngadget resetWire[LogicData: 1, c: 24, ancilla: 31](wire, record, rv_database, rv_ancillabase, rv_logicalancillabase, rv_synbase, rv_recbase, Surface[n] LogicData, Surface[0] LogicalAncilla):\n  alloc ancilla[0,1)\n  prepare |+> -> ancilla[0,1)\n  alloc ancilla[1,7)\n  merged1 LogicDataMerged0 = merge Z[LogicData[rv_database + wire][0]] with ancilla[0,1) checks ancilla[1,7) -> c[0,6) commuting=proved\n  extract LogicDataMerged0[0][0] rounds=3 using ancilla[7,31) -> syndrome[0,24)\n  decode rounds=3 syndrome[0,24)\n  decode rounds=3 c[0,6)\n  Z[LogicData[rv_database + wire][0]] = split LogicDataMerged0\n  frame on c[4,6) X[LogicData[rv_database + wire][0]]\n\nprogram[LogicData: n, c: n*31, ancilla: n*31] (Surface[n] LogicData, Surface[0] LogicalAncilla):\n  for 0 <= i < n:\n    resetWire(i + 1, i, 0, i*31, 0, i*24, i*6, LogicData, LogicalAncilla)\n\nresource { merges: 1, extracts: 1, decodes: 2, allocs: 2, magic: 0, frames: 1, ppmrots: 0, log_meas: 0, calls: 1, loops: 1, guards: 0, preps: 0 }\n"

end FormalRV.CompilerExportTests.WrongCallActual

namespace FormalRV.CompilerExportTests.WrongCallActual

open FormalRV.QParamQEC.Syntax
open FormalRV.QParamPPM
open FormalRV.Compile.TranslationValidation

private def firstMeasurement : QParamPPMAST → List PFactorS
  | .meas q _ => [⟨q, .z, .q⟩]
  | .measP fs _ => fs
  | .app a b => match firstMeasurement a with
      | [] => firstMeasurement b
      | fs => fs
  | _ => []

private def checkLocal (src : QParamPPMAST) (prog : Prog) (e : Environment) : Bool :=
  match target.codes with
  | [] => false
  | code :: _ => checkMeasurement code target.mergedDecls e (firstMeasurement src)
      (prog.spine.take 8 |>.foldr Prog.seq .skip)

private def checkBodyLocal (offset : Nat := 0) (e : Environment := {}) : Bool :=
  match source.progBody with
  | none => false
  | some src => checkLocal src (target.body.spine.drop offset |>.foldr Prog.seq .skip) e

private def checkOutcomeSelector : Bool :=
  match readPrefix target.body.spine with
  | some (p, [.stmt (.condFrame [s] _)]) => p.checkSelector {} s
  | _ => false

private def checkSecondWithHistory : Bool :=
  match target.codes, readPrefix target.body.spine with
  | code :: _, some (first, rest) =>
    match readPrefix rest with
    | some (second, _) =>
      let e : Environment := {
        usedAncilla := [first.allocatedData.at {}, first.allocatedChecks.at {}] ++
          first.extraction.eanc.toList.map (fun b ↦ b.at {})
        usedRecord := [first.merged.mout.at {}]
        usedSyndrome := [first.extraction.edst.at {}] }
      second.check code target.mergedDecls e
    | _ => false
  | _, _ => false

-- Serialization coverage only: the current local measurement checker does not certify this change.

theorem complete_traversal_check :
  FormalRV.Compile.ValidationTraversal.checkFile source target { vars := [("n", 2)] } = false := by decide
#verify_clean complete_traversal_check



end FormalRV.CompilerExportTests.WrongCallActual


/-!
# Compiler artifact `FormalRV.CompilerExportTests.WrongCallDataBase`

Generated from the actual OCaml source and target ASTs.
No compilation rule is replayed here, and loops and calls are not expanded.
The exporter, the source parser and the association of raw text with tree are trusted
boundaries.
-/

namespace FormalRV.CompilerExportTests.WrongCallDataBase

def source : FormalRV.QParamQEC.Syntax.SourceFile :=
  { params := ["n"], gadgets := [{ name := "resetWire", params := ["wire", "record"], body := (.app (.meas (.var "wire") (.var "record")) (.cond { idx := (.var "record"), reg := .c } (.frameP [{ qubit := (.var "wire"), kind := .x, reg := .q }]))) }], progQubits := (some (.var "n")), progBits := (some (.var "n")), progBody := (some (.forRange "i" (.lit 0) (.var "n") (.call "resetWire" [(.var "i"), (.var "i")] (.gen (.var "#i"))))), codeDecl := (some ("surface", 3)), witnessDecl := none, codes := [] }

def target : FormalRV.QParamQEC.Syntax.File :=
  { params := ["n"], witness := [], codes := [{ name := "Surface", n := 9, k := 1, d := 3, stabs := [(.uniform .x [1, 2]), (.uniform .x [0, 1, 3, 4]), (.uniform .x [4, 5, 7, 8]), (.uniform .x [6, 7]), (.uniform .z [0, 3]), (.uniform .z [1, 2, 4, 5]), (.uniform .z [3, 4, 6, 7]), (.uniform .z [5, 8])], logX := [(.uniform .x [0, 3, 6])], logZ := [(.uniform .z [0, 1, 2])] }], mergedDecls := [("merged1", "Surface", 1)], gadgets := [{ gname := "resetWire", gformals := [(.idx "wire"), (.idx "record"), (.idx "rv_database"), (.idx "rv_ancillabase"), (.idx "rv_logicalancillabase"), (.idx "rv_synbase"), (.idx "rv_recbase"), (.fam "Surface" (.var "n") "LogicData"), (.fam "Surface" (.lit 0) "LogicalAncilla")], gbody := (.seq (.seq (.seq (.seq (.stmt (.alloc .phys { lo := (.lit 0), hi := (.lit 1) })) (.stmt (.prepPlus { lo := (.lit 0), hi := (.lit 1) }))) (.stmt (.alloc .phys { lo := (.lit 1), hi := (.lit 7) }))) (.seq (.seq (.seq (.seq (.stmt (.mergeOp [{ lfam := "LogicData", patch := (.add (.var "rv_database") (.var "wire")), logical := (.lit 0), lkind := .z, boundDepth := 0 }] (some { mty := "merged1", mname := "LogicDataMerged0", manc := { lo := (.lit 0), hi := (.lit 1) }, mcheckAnc := { lo := (.lit 1), hi := (.lit 7) }, mout := { lo := (.lit 0), hi := (.lit 6) }, mcommuting := true }))) (.stmt (.extract (.lit 3) (some { eblk := { fam := "LogicDataMerged0", blk := (.lit 0), log := (.lit 0) }, edst := { lo := (.lit 0), hi := (.lit 24) }, eblocks := 1, eanc := (some { lo := (.lit 7), hi := (.lit 31) }), eparents := (some [{ lfam := "LogicData", patch := (.add (.var "rv_database") (.var "wire")), logical := (.lit 0), lkind := .z, boundDepth := 0 }]) })))) (.stmt (.decode (.lit 3) (some (.cSyn, { lo := (.lit 0), hi := (.lit 24) }))))) (.stmt (.decode (.lit 3) (some (.cRec, { lo := (.lit 0), hi := (.lit 6) }))))) (.stmt (.split (some { sblk := "LogicDataMerged0", yields := [{ lfam := "LogicData", patch := (.add (.var "rv_database") (.var "wire")), logical := (.lit 0), lkind := .z, boundDepth := 0 }] }))))) (.stmt (.condFrame [(.bits .cRec { lo := (.lit 4), hi := (.lit 6) } 0)] [{ lfam := "LogicData", patch := (.add (.var "rv_database") (.var "wire")), logical := (.lit 0), lkind := .x, boundDepth := 0 }]))), gtotals := { tBits := (.lit 24), tAnc := (.lit 31), tQubits := (.lit 1) } }], progFormals := [(.fam "Surface" (.var "n") "LogicData"), (.fam "Surface" (.lit 0) "LogicalAncilla")], progQ := (some (.var "n")), progC := (some (.add (.var "n") (.add (.mul (.var "n") (.lit 24)) (.mul (.var "n") (.lit 6))))), progAnc := (some (.mul (.var "n") (.lit 31))), body := (.forRange "i" (.lit 0) (.var "n") (.call "resetWire" [(.var "i"), (.var "i"), (.add (.lit 0) (.lit 1)), (.add (.mul (.var "i") (.lit 31)) (.lit 0)), (.add (.lit 0) (.lit 0)), (.add (.mul (.var "i") (.lit 24)) (.lit 0)), (.add (.mul (.var "i") (.lit 6)) (.lit 0)), (.var "LogicData"), (.var "LogicalAncilla")])), ftotals := { tBits := (.add (.mul (.var "n") (.lit 24)) (.mul (.var "n") (.lit 6))), tAnc := (.mul (.var "n") (.lit 31)), tQubits := (.lit 1) } }

def sourceText : Option String :=
  none

def qecText : String :=
  "params  n\n\ncodes:\n  Surface [[9,1,3]]:\n    stab    X[1]X[2]\n    stab    X[0]X[1]X[3]X[4]\n    stab    X[4]X[5]X[7]X[8]\n    stab    X[6]X[7]\n    stab    Z[0]Z[3]\n    stab    Z[1]Z[2]Z[4]Z[5]\n    stab    Z[3]Z[4]Z[6]Z[7]\n    stab    Z[5]Z[8]\n    logX[0] X[0]X[3]X[6]\n    logZ[0] Z[0]Z[1]Z[2]\n  merged1 = canonical_product base=Surface factors=1 requires=commuting_factors(P) blocks=distinct(family,block) n=sum(n)+1 k=sum(k)-rank(P_mod_base_checks) distance=unclaimed ancillas=1 checks=(base_checks,P*X[a],X[a]) check_signs=decoded_outcomes check_scope=(P*X[a],X[a]) check_prepare=|+> check_read=X split=Z\n\ngadget resetWire[LogicData: 1, c: 24, ancilla: 31](wire, record, rv_database, rv_ancillabase, rv_logicalancillabase, rv_synbase, rv_recbase, Surface[n] LogicData, Surface[0] LogicalAncilla):\n  alloc ancilla[0,1)\n  prepare |+> -> ancilla[0,1)\n  alloc ancilla[1,7)\n  merged1 LogicDataMerged0 = merge Z[LogicData[rv_database + wire][0]] with ancilla[0,1) checks ancilla[1,7) -> c[0,6) commuting=proved\n  extract LogicDataMerged0[0][0] rounds=3 using ancilla[7,31) -> syndrome[0,24)\n  decode rounds=3 syndrome[0,24)\n  decode rounds=3 c[0,6)\n  Z[LogicData[rv_database + wire][0]] = split LogicDataMerged0\n  frame on c[4,6) X[LogicData[rv_database + wire][0]]\n\nprogram[LogicData: n, c: n*31, ancilla: n*31] (Surface[n] LogicData, Surface[0] LogicalAncilla):\n  for 0 <= i < n:\n    resetWire(i, i, 1, i*31, 0, i*24, i*6, LogicData, LogicalAncilla)\n\nresource { merges: 1, extracts: 1, decodes: 2, allocs: 2, magic: 0, frames: 1, ppmrots: 0, log_meas: 0, calls: 1, loops: 1, guards: 0, preps: 0 }\n"

end FormalRV.CompilerExportTests.WrongCallDataBase

namespace FormalRV.CompilerExportTests.WrongCallDataBase

open FormalRV.QParamQEC.Syntax
open FormalRV.QParamPPM
open FormalRV.Compile.TranslationValidation

private def firstMeasurement : QParamPPMAST → List PFactorS
  | .meas q _ => [⟨q, .z, .q⟩]
  | .measP fs _ => fs
  | .app a b => match firstMeasurement a with
      | [] => firstMeasurement b
      | fs => fs
  | _ => []

private def checkLocal (src : QParamPPMAST) (prog : Prog) (e : Environment) : Bool :=
  match target.codes with
  | [] => false
  | code :: _ => checkMeasurement code target.mergedDecls e (firstMeasurement src)
      (prog.spine.take 8 |>.foldr Prog.seq .skip)

private def checkBodyLocal (offset : Nat := 0) (e : Environment := {}) : Bool :=
  match source.progBody with
  | none => false
  | some src => checkLocal src (target.body.spine.drop offset |>.foldr Prog.seq .skip) e

private def checkOutcomeSelector : Bool :=
  match readPrefix target.body.spine with
  | some (p, [.stmt (.condFrame [s] _)]) => p.checkSelector {} s
  | _ => false

private def checkSecondWithHistory : Bool :=
  match target.codes, readPrefix target.body.spine with
  | code :: _, some (first, rest) =>
    match readPrefix rest with
    | some (second, _) =>
      let e : Environment := {
        usedAncilla := [first.allocatedData.at {}, first.allocatedChecks.at {}] ++
          first.extraction.eanc.toList.map (fun b ↦ b.at {})
        usedRecord := [first.merged.mout.at {}]
        usedSyndrome := [first.extraction.edst.at {}] }
      second.check code target.mergedDecls e
    | _ => false
  | _, _ => false

-- Serialization coverage only: the current local measurement checker does not certify this change.

theorem complete_traversal_check :
  FormalRV.Compile.ValidationTraversal.checkFile source target { vars := [("n", 2)] } = false := by decide
#verify_clean complete_traversal_check



end FormalRV.CompilerExportTests.WrongCallDataBase


/-!
# Compiler artifact `FormalRV.CompilerExportTests.WrongCallFamily`

Generated from the actual OCaml source and target ASTs.
No compilation rule is replayed here, and loops and calls are not expanded.
The exporter, the source parser and the association of raw text with tree are trusted
boundaries.
-/

namespace FormalRV.CompilerExportTests.WrongCallFamily

def source : FormalRV.QParamQEC.Syntax.SourceFile :=
  { params := ["n"], gadgets := [{ name := "resetWire", params := ["wire", "record"], body := (.app (.meas (.var "wire") (.var "record")) (.cond { idx := (.var "record"), reg := .c } (.frameP [{ qubit := (.var "wire"), kind := .x, reg := .q }]))) }], progQubits := (some (.var "n")), progBits := (some (.var "n")), progBody := (some (.forRange "i" (.lit 0) (.var "n") (.call "resetWire" [(.var "i"), (.var "i")] (.gen (.var "#i"))))), codeDecl := (some ("surface", 3)), witnessDecl := none, codes := [] }

def target : FormalRV.QParamQEC.Syntax.File :=
  { params := ["n"], witness := [], codes := [{ name := "Surface", n := 9, k := 1, d := 3, stabs := [(.uniform .x [1, 2]), (.uniform .x [0, 1, 3, 4]), (.uniform .x [4, 5, 7, 8]), (.uniform .x [6, 7]), (.uniform .z [0, 3]), (.uniform .z [1, 2, 4, 5]), (.uniform .z [3, 4, 6, 7]), (.uniform .z [5, 8])], logX := [(.uniform .x [0, 3, 6])], logZ := [(.uniform .z [0, 1, 2])] }], mergedDecls := [("merged1", "Surface", 1)], gadgets := [{ gname := "resetWire", gformals := [(.idx "wire"), (.idx "record"), (.idx "rv_database"), (.idx "rv_ancillabase"), (.idx "rv_logicalancillabase"), (.idx "rv_synbase"), (.idx "rv_recbase"), (.fam "Surface" (.var "n") "LogicData"), (.fam "Surface" (.lit 0) "LogicalAncilla")], gbody := (.seq (.seq (.seq (.seq (.stmt (.alloc .phys { lo := (.lit 0), hi := (.lit 1) })) (.stmt (.prepPlus { lo := (.lit 0), hi := (.lit 1) }))) (.stmt (.alloc .phys { lo := (.lit 1), hi := (.lit 7) }))) (.seq (.seq (.seq (.seq (.stmt (.mergeOp [{ lfam := "LogicData", patch := (.add (.var "rv_database") (.var "wire")), logical := (.lit 0), lkind := .z, boundDepth := 0 }] (some { mty := "merged1", mname := "LogicDataMerged0", manc := { lo := (.lit 0), hi := (.lit 1) }, mcheckAnc := { lo := (.lit 1), hi := (.lit 7) }, mout := { lo := (.lit 0), hi := (.lit 6) }, mcommuting := true }))) (.stmt (.extract (.lit 3) (some { eblk := { fam := "LogicDataMerged0", blk := (.lit 0), log := (.lit 0) }, edst := { lo := (.lit 0), hi := (.lit 24) }, eblocks := 1, eanc := (some { lo := (.lit 7), hi := (.lit 31) }), eparents := (some [{ lfam := "LogicData", patch := (.add (.var "rv_database") (.var "wire")), logical := (.lit 0), lkind := .z, boundDepth := 0 }]) })))) (.stmt (.decode (.lit 3) (some (.cSyn, { lo := (.lit 0), hi := (.lit 24) }))))) (.stmt (.decode (.lit 3) (some (.cRec, { lo := (.lit 0), hi := (.lit 6) }))))) (.stmt (.split (some { sblk := "LogicDataMerged0", yields := [{ lfam := "LogicData", patch := (.add (.var "rv_database") (.var "wire")), logical := (.lit 0), lkind := .z, boundDepth := 0 }] }))))) (.stmt (.condFrame [(.bits .cRec { lo := (.lit 4), hi := (.lit 6) } 0)] [{ lfam := "LogicData", patch := (.add (.var "rv_database") (.var "wire")), logical := (.lit 0), lkind := .x, boundDepth := 0 }]))), gtotals := { tBits := (.lit 24), tAnc := (.lit 31), tQubits := (.lit 1) } }], progFormals := [(.fam "Surface" (.var "n") "LogicData"), (.fam "Surface" (.lit 0) "LogicalAncilla")], progQ := (some (.var "n")), progC := (some (.add (.var "n") (.add (.mul (.var "n") (.lit 24)) (.mul (.var "n") (.lit 6))))), progAnc := (some (.mul (.var "n") (.lit 31))), body := (.forRange "i" (.lit 0) (.var "n") (.call "resetWire" [(.var "i"), (.var "i"), (.lit 0), (.add (.mul (.var "i") (.lit 31)) (.lit 0)), (.add (.lit 0) (.lit 0)), (.add (.mul (.var "i") (.lit 24)) (.lit 0)), (.add (.mul (.var "i") (.lit 6)) (.lit 0)), (.var "WrongDataFamily"), (.var "LogicalAncilla")])), ftotals := { tBits := (.add (.mul (.var "n") (.lit 24)) (.mul (.var "n") (.lit 6))), tAnc := (.mul (.var "n") (.lit 31)), tQubits := (.lit 1) } }

def sourceText : Option String :=
  none

def qecText : String :=
  "params  n\n\ncodes:\n  Surface [[9,1,3]]:\n    stab    X[1]X[2]\n    stab    X[0]X[1]X[3]X[4]\n    stab    X[4]X[5]X[7]X[8]\n    stab    X[6]X[7]\n    stab    Z[0]Z[3]\n    stab    Z[1]Z[2]Z[4]Z[5]\n    stab    Z[3]Z[4]Z[6]Z[7]\n    stab    Z[5]Z[8]\n    logX[0] X[0]X[3]X[6]\n    logZ[0] Z[0]Z[1]Z[2]\n  merged1 = canonical_product base=Surface factors=1 requires=commuting_factors(P) blocks=distinct(family,block) n=sum(n)+1 k=sum(k)-rank(P_mod_base_checks) distance=unclaimed ancillas=1 checks=(base_checks,P*X[a],X[a]) check_signs=decoded_outcomes check_scope=(P*X[a],X[a]) check_prepare=|+> check_read=X split=Z\n\ngadget resetWire[LogicData: 1, c: 24, ancilla: 31](wire, record, rv_database, rv_ancillabase, rv_logicalancillabase, rv_synbase, rv_recbase, Surface[n] LogicData, Surface[0] LogicalAncilla):\n  alloc ancilla[0,1)\n  prepare |+> -> ancilla[0,1)\n  alloc ancilla[1,7)\n  merged1 LogicDataMerged0 = merge Z[LogicData[rv_database + wire][0]] with ancilla[0,1) checks ancilla[1,7) -> c[0,6) commuting=proved\n  extract LogicDataMerged0[0][0] rounds=3 using ancilla[7,31) -> syndrome[0,24)\n  decode rounds=3 syndrome[0,24)\n  decode rounds=3 c[0,6)\n  Z[LogicData[rv_database + wire][0]] = split LogicDataMerged0\n  frame on c[4,6) X[LogicData[rv_database + wire][0]]\n\nprogram[LogicData: n, c: n*31, ancilla: n*31] (Surface[n] LogicData, Surface[0] LogicalAncilla):\n  for 0 <= i < n:\n    resetWire(i, i, 0, i*31, 0, i*24, i*6, WrongDataFamily, LogicalAncilla)\n\nresource { merges: 1, extracts: 1, decodes: 2, allocs: 2, magic: 0, frames: 1, ppmrots: 0, log_meas: 0, calls: 1, loops: 1, guards: 0, preps: 0 }\n"

end FormalRV.CompilerExportTests.WrongCallFamily

namespace FormalRV.CompilerExportTests.WrongCallFamily

open FormalRV.QParamQEC.Syntax
open FormalRV.QParamPPM
open FormalRV.Compile.TranslationValidation

private def firstMeasurement : QParamPPMAST → List PFactorS
  | .meas q _ => [⟨q, .z, .q⟩]
  | .measP fs _ => fs
  | .app a b => match firstMeasurement a with
      | [] => firstMeasurement b
      | fs => fs
  | _ => []

private def checkLocal (src : QParamPPMAST) (prog : Prog) (e : Environment) : Bool :=
  match target.codes with
  | [] => false
  | code :: _ => checkMeasurement code target.mergedDecls e (firstMeasurement src)
      (prog.spine.take 8 |>.foldr Prog.seq .skip)

private def checkBodyLocal (offset : Nat := 0) (e : Environment := {}) : Bool :=
  match source.progBody with
  | none => false
  | some src => checkLocal src (target.body.spine.drop offset |>.foldr Prog.seq .skip) e

private def checkOutcomeSelector : Bool :=
  match readPrefix target.body.spine with
  | some (p, [.stmt (.condFrame [s] _)]) => p.checkSelector {} s
  | _ => false

private def checkSecondWithHistory : Bool :=
  match target.codes, readPrefix target.body.spine with
  | code :: _, some (first, rest) =>
    match readPrefix rest with
    | some (second, _) =>
      let e : Environment := {
        usedAncilla := [first.allocatedData.at {}, first.allocatedChecks.at {}] ++
          first.extraction.eanc.toList.map (fun b ↦ b.at {})
        usedRecord := [first.merged.mout.at {}]
        usedSyndrome := [first.extraction.edst.at {}] }
      second.check code target.mergedDecls e
    | _ => false
  | _, _ => false

-- Serialization coverage only: the current local measurement checker does not certify this change.

theorem complete_traversal_check :
  FormalRV.Compile.ValidationTraversal.checkFile source target { vars := [("n", 2)] } = false := by decide
#verify_clean complete_traversal_check



end FormalRV.CompilerExportTests.WrongCallFamily


/-!
# Compiler artifact `FormalRV.CompilerExportTests.WrongCallArity`

Generated from the actual OCaml source and target ASTs.
No compilation rule is replayed here, and loops and calls are not expanded.
The exporter, the source parser and the association of raw text with tree are trusted
boundaries.
-/

namespace FormalRV.CompilerExportTests.WrongCallArity

def source : FormalRV.QParamQEC.Syntax.SourceFile :=
  { params := ["n"], gadgets := [{ name := "resetWire", params := ["wire", "record"], body := (.app (.meas (.var "wire") (.var "record")) (.cond { idx := (.var "record"), reg := .c } (.frameP [{ qubit := (.var "wire"), kind := .x, reg := .q }]))) }], progQubits := (some (.var "n")), progBits := (some (.var "n")), progBody := (some (.forRange "i" (.lit 0) (.var "n") (.call "resetWire" [(.var "i"), (.var "i")] (.gen (.var "#i"))))), codeDecl := (some ("surface", 3)), witnessDecl := none, codes := [] }

def target : FormalRV.QParamQEC.Syntax.File :=
  { params := ["n"], witness := [], codes := [{ name := "Surface", n := 9, k := 1, d := 3, stabs := [(.uniform .x [1, 2]), (.uniform .x [0, 1, 3, 4]), (.uniform .x [4, 5, 7, 8]), (.uniform .x [6, 7]), (.uniform .z [0, 3]), (.uniform .z [1, 2, 4, 5]), (.uniform .z [3, 4, 6, 7]), (.uniform .z [5, 8])], logX := [(.uniform .x [0, 3, 6])], logZ := [(.uniform .z [0, 1, 2])] }], mergedDecls := [("merged1", "Surface", 1)], gadgets := [{ gname := "resetWire", gformals := [(.idx "wire"), (.idx "record"), (.idx "rv_database"), (.idx "rv_ancillabase"), (.idx "rv_logicalancillabase"), (.idx "rv_synbase"), (.idx "rv_recbase"), (.fam "Surface" (.var "n") "LogicData"), (.fam "Surface" (.lit 0) "LogicalAncilla")], gbody := (.seq (.seq (.seq (.seq (.stmt (.alloc .phys { lo := (.lit 0), hi := (.lit 1) })) (.stmt (.prepPlus { lo := (.lit 0), hi := (.lit 1) }))) (.stmt (.alloc .phys { lo := (.lit 1), hi := (.lit 7) }))) (.seq (.seq (.seq (.seq (.stmt (.mergeOp [{ lfam := "LogicData", patch := (.add (.var "rv_database") (.var "wire")), logical := (.lit 0), lkind := .z, boundDepth := 0 }] (some { mty := "merged1", mname := "LogicDataMerged0", manc := { lo := (.lit 0), hi := (.lit 1) }, mcheckAnc := { lo := (.lit 1), hi := (.lit 7) }, mout := { lo := (.lit 0), hi := (.lit 6) }, mcommuting := true }))) (.stmt (.extract (.lit 3) (some { eblk := { fam := "LogicDataMerged0", blk := (.lit 0), log := (.lit 0) }, edst := { lo := (.lit 0), hi := (.lit 24) }, eblocks := 1, eanc := (some { lo := (.lit 7), hi := (.lit 31) }), eparents := (some [{ lfam := "LogicData", patch := (.add (.var "rv_database") (.var "wire")), logical := (.lit 0), lkind := .z, boundDepth := 0 }]) })))) (.stmt (.decode (.lit 3) (some (.cSyn, { lo := (.lit 0), hi := (.lit 24) }))))) (.stmt (.decode (.lit 3) (some (.cRec, { lo := (.lit 0), hi := (.lit 6) }))))) (.stmt (.split (some { sblk := "LogicDataMerged0", yields := [{ lfam := "LogicData", patch := (.add (.var "rv_database") (.var "wire")), logical := (.lit 0), lkind := .z, boundDepth := 0 }] }))))) (.stmt (.condFrame [(.bits .cRec { lo := (.lit 4), hi := (.lit 6) } 0)] [{ lfam := "LogicData", patch := (.add (.var "rv_database") (.var "wire")), logical := (.lit 0), lkind := .x, boundDepth := 0 }]))), gtotals := { tBits := (.lit 24), tAnc := (.lit 31), tQubits := (.lit 1) } }], progFormals := [(.fam "Surface" (.var "n") "LogicData"), (.fam "Surface" (.lit 0) "LogicalAncilla")], progQ := (some (.var "n")), progC := (some (.add (.var "n") (.add (.mul (.var "n") (.lit 24)) (.mul (.var "n") (.lit 6))))), progAnc := (some (.mul (.var "n") (.lit 31))), body := (.forRange "i" (.lit 0) (.var "n") (.call "resetWire" [(.var "i"), (.lit 0), (.add (.mul (.var "i") (.lit 31)) (.lit 0)), (.add (.lit 0) (.lit 0)), (.add (.mul (.var "i") (.lit 24)) (.lit 0)), (.add (.mul (.var "i") (.lit 6)) (.lit 0)), (.var "LogicData"), (.var "LogicalAncilla")])), ftotals := { tBits := (.add (.mul (.var "n") (.lit 24)) (.mul (.var "n") (.lit 6))), tAnc := (.mul (.var "n") (.lit 31)), tQubits := (.lit 1) } }

def sourceText : Option String :=
  none

def qecText : String :=
  "params  n\n\ncodes:\n  Surface [[9,1,3]]:\n    stab    X[1]X[2]\n    stab    X[0]X[1]X[3]X[4]\n    stab    X[4]X[5]X[7]X[8]\n    stab    X[6]X[7]\n    stab    Z[0]Z[3]\n    stab    Z[1]Z[2]Z[4]Z[5]\n    stab    Z[3]Z[4]Z[6]Z[7]\n    stab    Z[5]Z[8]\n    logX[0] X[0]X[3]X[6]\n    logZ[0] Z[0]Z[1]Z[2]\n  merged1 = canonical_product base=Surface factors=1 requires=commuting_factors(P) blocks=distinct(family,block) n=sum(n)+1 k=sum(k)-rank(P_mod_base_checks) distance=unclaimed ancillas=1 checks=(base_checks,P*X[a],X[a]) check_signs=decoded_outcomes check_scope=(P*X[a],X[a]) check_prepare=|+> check_read=X split=Z\n\ngadget resetWire[LogicData: 1, c: 24, ancilla: 31](wire, record, rv_database, rv_ancillabase, rv_logicalancillabase, rv_synbase, rv_recbase, Surface[n] LogicData, Surface[0] LogicalAncilla):\n  alloc ancilla[0,1)\n  prepare |+> -> ancilla[0,1)\n  alloc ancilla[1,7)\n  merged1 LogicDataMerged0 = merge Z[LogicData[rv_database + wire][0]] with ancilla[0,1) checks ancilla[1,7) -> c[0,6) commuting=proved\n  extract LogicDataMerged0[0][0] rounds=3 using ancilla[7,31) -> syndrome[0,24)\n  decode rounds=3 syndrome[0,24)\n  decode rounds=3 c[0,6)\n  Z[LogicData[rv_database + wire][0]] = split LogicDataMerged0\n  frame on c[4,6) X[LogicData[rv_database + wire][0]]\n\nprogram[LogicData: n, c: n*31, ancilla: n*31] (Surface[n] LogicData, Surface[0] LogicalAncilla):\n  for 0 <= i < n:\n    resetWire(i, 0, i*31, 0, i*24, i*6, LogicData, LogicalAncilla)\n\nresource { merges: 1, extracts: 1, decodes: 2, allocs: 2, magic: 0, frames: 1, ppmrots: 0, log_meas: 0, calls: 1, loops: 1, guards: 0, preps: 0 }\n"

end FormalRV.CompilerExportTests.WrongCallArity

namespace FormalRV.CompilerExportTests.WrongCallArity

open FormalRV.QParamQEC.Syntax
open FormalRV.QParamPPM
open FormalRV.Compile.TranslationValidation

private def firstMeasurement : QParamPPMAST → List PFactorS
  | .meas q _ => [⟨q, .z, .q⟩]
  | .measP fs _ => fs
  | .app a b => match firstMeasurement a with
      | [] => firstMeasurement b
      | fs => fs
  | _ => []

private def checkLocal (src : QParamPPMAST) (prog : Prog) (e : Environment) : Bool :=
  match target.codes with
  | [] => false
  | code :: _ => checkMeasurement code target.mergedDecls e (firstMeasurement src)
      (prog.spine.take 8 |>.foldr Prog.seq .skip)

private def checkBodyLocal (offset : Nat := 0) (e : Environment := {}) : Bool :=
  match source.progBody with
  | none => false
  | some src => checkLocal src (target.body.spine.drop offset |>.foldr Prog.seq .skip) e

private def checkOutcomeSelector : Bool :=
  match readPrefix target.body.spine with
  | some (p, [.stmt (.condFrame [s] _)]) => p.checkSelector {} s
  | _ => false

private def checkSecondWithHistory : Bool :=
  match target.codes, readPrefix target.body.spine with
  | code :: _, some (first, rest) =>
    match readPrefix rest with
    | some (second, _) =>
      let e : Environment := {
        usedAncilla := [first.allocatedData.at {}, first.allocatedChecks.at {}] ++
          first.extraction.eanc.toList.map (fun b ↦ b.at {})
        usedRecord := [first.merged.mout.at {}]
        usedSyndrome := [first.extraction.edst.at {}] }
      second.check code target.mergedDecls e
    | _ => false
  | _, _ => false

-- Serialization coverage only: the current local measurement checker does not certify this change.

theorem complete_traversal_check :
  FormalRV.Compile.ValidationTraversal.checkFile source target { vars := [("n", 2)] } = false := by decide
#verify_clean complete_traversal_check



end FormalRV.CompilerExportTests.WrongCallArity


/-!
# Compiler artifact `FormalRV.CompilerExportTests.MissingCallee`

Generated from the actual OCaml source and target ASTs.
No compilation rule is replayed here, and loops and calls are not expanded.
The exporter, the source parser and the association of raw text with tree are trusted
boundaries.
-/

namespace FormalRV.CompilerExportTests.MissingCallee

def source : FormalRV.QParamQEC.Syntax.SourceFile :=
  { params := ["n"], gadgets := [{ name := "resetWire", params := ["wire", "record"], body := (.app (.meas (.var "wire") (.var "record")) (.cond { idx := (.var "record"), reg := .c } (.frameP [{ qubit := (.var "wire"), kind := .x, reg := .q }]))) }], progQubits := (some (.var "n")), progBits := (some (.var "n")), progBody := (some (.forRange "i" (.lit 0) (.var "n") (.call "resetWire" [(.var "i"), (.var "i")] (.gen (.var "#i"))))), codeDecl := (some ("surface", 3)), witnessDecl := none, codes := [] }

def target : FormalRV.QParamQEC.Syntax.File :=
  { params := ["n"], witness := [], codes := [{ name := "Surface", n := 9, k := 1, d := 3, stabs := [(.uniform .x [1, 2]), (.uniform .x [0, 1, 3, 4]), (.uniform .x [4, 5, 7, 8]), (.uniform .x [6, 7]), (.uniform .z [0, 3]), (.uniform .z [1, 2, 4, 5]), (.uniform .z [3, 4, 6, 7]), (.uniform .z [5, 8])], logX := [(.uniform .x [0, 3, 6])], logZ := [(.uniform .z [0, 1, 2])] }], mergedDecls := [("merged1", "Surface", 1)], gadgets := [], progFormals := [(.fam "Surface" (.var "n") "LogicData"), (.fam "Surface" (.lit 0) "LogicalAncilla")], progQ := (some (.var "n")), progC := (some (.add (.var "n") (.add (.mul (.var "n") (.lit 24)) (.mul (.var "n") (.lit 6))))), progAnc := (some (.mul (.var "n") (.lit 31))), body := (.forRange "i" (.lit 0) (.var "n") (.call "resetWire" [(.var "i"), (.var "i"), (.lit 0), (.add (.mul (.var "i") (.lit 31)) (.lit 0)), (.add (.lit 0) (.lit 0)), (.add (.mul (.var "i") (.lit 24)) (.lit 0)), (.add (.mul (.var "i") (.lit 6)) (.lit 0)), (.var "LogicData"), (.var "LogicalAncilla")])), ftotals := { tBits := (.add (.mul (.var "n") (.lit 24)) (.mul (.var "n") (.lit 6))), tAnc := (.mul (.var "n") (.lit 31)), tQubits := (.lit 1) } }

def sourceText : Option String :=
  none

def qecText : String :=
  "params  n\n\ncodes:\n  Surface [[9,1,3]]:\n    stab    X[1]X[2]\n    stab    X[0]X[1]X[3]X[4]\n    stab    X[4]X[5]X[7]X[8]\n    stab    X[6]X[7]\n    stab    Z[0]Z[3]\n    stab    Z[1]Z[2]Z[4]Z[5]\n    stab    Z[3]Z[4]Z[6]Z[7]\n    stab    Z[5]Z[8]\n    logX[0] X[0]X[3]X[6]\n    logZ[0] Z[0]Z[1]Z[2]\n  merged1 = canonical_product base=Surface factors=1 requires=commuting_factors(P) blocks=distinct(family,block) n=sum(n)+1 k=sum(k)-rank(P_mod_base_checks) distance=unclaimed ancillas=1 checks=(base_checks,P*X[a],X[a]) check_signs=decoded_outcomes check_scope=(P*X[a],X[a]) check_prepare=|+> check_read=X split=Z\n\nprogram[LogicData: n, c: n*31, ancilla: n*31] (Surface[n] LogicData, Surface[0] LogicalAncilla):\n  for 0 <= i < n:\n    resetWire(i, i, 0, i*31, 0, i*24, i*6, LogicData, LogicalAncilla)\n\nresource { merges: 0, extracts: 0, decodes: 0, allocs: 0, magic: 0, frames: 0, ppmrots: 0, log_meas: 0, calls: 1, loops: 1, guards: 0, preps: 0 }\n"

end FormalRV.CompilerExportTests.MissingCallee

namespace FormalRV.CompilerExportTests.MissingCallee

open FormalRV.QParamQEC.Syntax
open FormalRV.QParamPPM
open FormalRV.Compile.TranslationValidation

private def firstMeasurement : QParamPPMAST → List PFactorS
  | .meas q _ => [⟨q, .z, .q⟩]
  | .measP fs _ => fs
  | .app a b => match firstMeasurement a with
      | [] => firstMeasurement b
      | fs => fs
  | _ => []

private def checkLocal (src : QParamPPMAST) (prog : Prog) (e : Environment) : Bool :=
  match target.codes with
  | [] => false
  | code :: _ => checkMeasurement code target.mergedDecls e (firstMeasurement src)
      (prog.spine.take 8 |>.foldr Prog.seq .skip)

private def checkBodyLocal (offset : Nat := 0) (e : Environment := {}) : Bool :=
  match source.progBody with
  | none => false
  | some src => checkLocal src (target.body.spine.drop offset |>.foldr Prog.seq .skip) e

private def checkOutcomeSelector : Bool :=
  match readPrefix target.body.spine with
  | some (p, [.stmt (.condFrame [s] _)]) => p.checkSelector {} s
  | _ => false

private def checkSecondWithHistory : Bool :=
  match target.codes, readPrefix target.body.spine with
  | code :: _, some (first, rest) =>
    match readPrefix rest with
    | some (second, _) =>
      let e : Environment := {
        usedAncilla := [first.allocatedData.at {}, first.allocatedChecks.at {}] ++
          first.extraction.eanc.toList.map (fun b ↦ b.at {})
        usedRecord := [first.merged.mout.at {}]
        usedSyndrome := [first.extraction.edst.at {}] }
      second.check code target.mergedDecls e
    | _ => false
  | _, _ => false

-- Serialization coverage only: the current local measurement checker does not certify this change.

theorem complete_traversal_check :
  FormalRV.Compile.ValidationTraversal.checkFile source target { vars := [("n", 2)] } = false := by decide
#verify_clean complete_traversal_check



end FormalRV.CompilerExportTests.MissingCallee


/-!
# Compiler artifact `FormalRV.CompilerExportTests.ReusedCallBases`

Generated from the actual OCaml source and target ASTs.
No compilation rule is replayed here, and loops and calls are not expanded.
The exporter, the source parser and the association of raw text with tree are trusted
boundaries.
-/

namespace FormalRV.CompilerExportTests.ReusedCallBases

def source : FormalRV.QParamQEC.Syntax.SourceFile :=
  { params := [], gadgets := [{ name := "jointZZ", params := ["a", "b"], body := (.measP [{ qubit := (.var "a"), kind := .z, reg := .q }, { qubit := (.var "b"), kind := .z, reg := .q }] { idx := (.lit 0), reg := .c }) }], progQubits := (some (.lit 3)), progBits := (some (.lit 1)), progBody := (some (.app (.call "jointZZ" [(.lit 0), (.lit 1)] (.gen (.var "#i"))) (.app (.call "jointZZ" [(.lit 1), (.lit 2)] (.gen (.var "#i"))) (.cond { idx := (.lit 0), reg := .c } (.frameP [{ qubit := (.lit 2), kind := .x, reg := .q }]))))), codeDecl := (some ("surface", 3)), witnessDecl := none, codes := [] }

def target : FormalRV.QParamQEC.Syntax.File :=
  { params := [], witness := [], codes := [{ name := "Surface", n := 9, k := 1, d := 3, stabs := [(.uniform .x [1, 2]), (.uniform .x [0, 1, 3, 4]), (.uniform .x [4, 5, 7, 8]), (.uniform .x [6, 7]), (.uniform .z [0, 3]), (.uniform .z [1, 2, 4, 5]), (.uniform .z [3, 4, 6, 7]), (.uniform .z [5, 8])], logX := [(.uniform .x [0, 3, 6])], logZ := [(.uniform .z [0, 1, 2])] }], mergedDecls := [("merged2", "Surface", 2)], gadgets := [{ gname := "jointZZ", gformals := [(.idx "a"), (.idx "b"), (.idx "rv_database"), (.idx "rv_ancillabase"), (.idx "rv_logicalancillabase"), (.idx "rv_synbase"), (.idx "rv_recbase"), (.fam "Surface" (.lit 3) "LogicData"), (.fam "Surface" (.lit 0) "LogicalAncilla")], gbody := (.seq (.seq (.seq (.stmt (.alloc .phys { lo := (.lit 0), hi := (.lit 1) })) (.stmt (.prepPlus { lo := (.lit 0), hi := (.lit 1) }))) (.stmt (.alloc .phys { lo := (.lit 1), hi := (.lit 7) }))) (.seq (.seq (.seq (.seq (.stmt (.mergeOp [{ lfam := "LogicData", patch := (.add (.var "rv_database") (.var "a")), logical := (.lit 0), lkind := .z, boundDepth := 0 }, { lfam := "LogicData", patch := (.add (.var "rv_database") (.var "b")), logical := (.lit 0), lkind := .z, boundDepth := 0 }] (some { mty := "merged2", mname := "LogicDataMerged0", manc := { lo := (.lit 0), hi := (.lit 1) }, mcheckAnc := { lo := (.lit 1), hi := (.lit 7) }, mout := { lo := (.lit 0), hi := (.lit 6) }, mcommuting := true }))) (.stmt (.extract (.lit 3) (some { eblk := { fam := "LogicDataMerged0", blk := (.lit 0), log := (.lit 0) }, edst := { lo := (.lit 0), hi := (.mul (.add (.lit 1) (.sub (.lit 1) (.sub (.lit 1) (.add (.sub (.var "b") (.var "a")) (.sub (.var "a") (.var "b")))))) (.lit 24)) }, eblocks := 2, eanc := (some { lo := (.lit 7), hi := (.add (.lit 7) (.mul (.add (.lit 1) (.sub (.lit 1) (.sub (.lit 1) (.add (.sub (.var "b") (.var "a")) (.sub (.var "a") (.var "b")))))) (.lit 24))) }), eparents := (some [{ lfam := "LogicData", patch := (.add (.var "rv_database") (.var "a")), logical := (.lit 0), lkind := .z, boundDepth := 0 }, { lfam := "LogicData", patch := (.add (.var "rv_database") (.var "b")), logical := (.lit 0), lkind := .z, boundDepth := 0 }]) })))) (.stmt (.decode (.lit 3) (some (.cSyn, { lo := (.lit 0), hi := (.mul (.add (.lit 1) (.sub (.lit 1) (.sub (.lit 1) (.add (.sub (.var "b") (.var "a")) (.sub (.var "a") (.var "b")))))) (.lit 24)) }))))) (.stmt (.decode (.lit 3) (some (.cRec, { lo := (.lit 0), hi := (.lit 6) }))))) (.stmt (.split (some { sblk := "LogicDataMerged0", yields := [{ lfam := "LogicData", patch := (.add (.var "rv_database") (.var "a")), logical := (.lit 0), lkind := .z, boundDepth := 0 }, { lfam := "LogicData", patch := (.add (.var "rv_database") (.var "b")), logical := (.lit 0), lkind := .z, boundDepth := 0 }] }))))), gtotals := { tBits := (.lit 48), tAnc := (.lit 55), tQubits := (.lit 2) } }], progFormals := [(.fam "Surface" (.lit 3) "LogicData"), (.fam "Surface" (.lit 0) "LogicalAncilla")], progQ := (some (.lit 3)), progC := (some (.lit 96)), progAnc := (some (.lit 110)), body := (.seq (.call "jointZZ" [(.lit 0), (.lit 1), (.lit 0), (.lit 0), (.lit 0), (.lit 0), (.lit 0), (.var "LogicData"), (.var "LogicalAncilla")]) (.seq (.call "jointZZ" [(.lit 1), (.lit 2), (.lit 0), (.lit 0), (.lit 0), (.lit 0), (.lit 0), (.var "LogicData"), (.var "LogicalAncilla")]) (.stmt (.condFrame [(.bits .cRec { lo := (.lit 10), hi := (.lit 12) } 0)] [{ lfam := "LogicData", patch := (.lit 2), logical := (.lit 0), lkind := .x, boundDepth := 0 }])))), ftotals := { tBits := (.lit 96), tAnc := (.lit 110), tQubits := (.lit 3) } }

def sourceText : Option String :=
  none

def qecText : String :=
  "\ncodes:\n  Surface [[9,1,3]]:\n    stab    X[1]X[2]\n    stab    X[0]X[1]X[3]X[4]\n    stab    X[4]X[5]X[7]X[8]\n    stab    X[6]X[7]\n    stab    Z[0]Z[3]\n    stab    Z[1]Z[2]Z[4]Z[5]\n    stab    Z[3]Z[4]Z[6]Z[7]\n    stab    Z[5]Z[8]\n    logX[0] X[0]X[3]X[6]\n    logZ[0] Z[0]Z[1]Z[2]\n  merged2 = canonical_product base=Surface factors=2 requires=commuting_factors(P) blocks=distinct(family,block) n=sum(n)+1 k=sum(k)-rank(P_mod_base_checks) distance=unclaimed ancillas=1 checks=(base_checks,P*X[a],X[a]) check_signs=decoded_outcomes check_scope=(P*X[a],X[a]) check_prepare=|+> check_read=X split=Z\n\ngadget jointZZ[LogicData: 2, c: 48, ancilla: 55](a, b, rv_database, rv_ancillabase, rv_logicalancillabase, rv_synbase, rv_recbase, Surface[3] LogicData, Surface[0] LogicalAncilla):\n  alloc ancilla[0,1)\n  prepare |+> -> ancilla[0,1)\n  alloc ancilla[1,7)\n  merged2 LogicDataMerged0 = merge Z[LogicData[rv_database + a][0]] Z[LogicData[rv_database + b][0]] with ancilla[0,1) checks ancilla[1,7) -> c[0,6) commuting=proved\n  extract LogicDataMerged0[0][0] rounds=3 using ancilla[7,(1 - (1 - (b - a + (a - b))) + 1)*24 + 7) -> syndrome[0,(1 - (1 - (b - a + (a - b))) + 1)*24)\n  decode rounds=3 syndrome[0,(1 - (1 - (b - a + (a - b))) + 1)*24)\n  decode rounds=3 c[0,6)\n  Z[LogicData[rv_database + a][0]] Z[LogicData[rv_database + b][0]] = split LogicDataMerged0\n\nprogram[LogicData: 3, c: 96, ancilla: 110] (Surface[3] LogicData, Surface[0] LogicalAncilla):\n  jointZZ(0, 1, 0, 0, 0, 0, 0, LogicData, LogicalAncilla)\n  jointZZ(1, 2, 0, 0, 0, 0, 0, LogicData, LogicalAncilla)\n  frame on c[10,12) X[LogicData[2][0]]\n\nresource { merges: 1, extracts: 1, decodes: 2, allocs: 2, magic: 0, frames: 1, ppmrots: 0, log_meas: 0, calls: 2, loops: 0, guards: 0, preps: 0 }\n"

end FormalRV.CompilerExportTests.ReusedCallBases

namespace FormalRV.CompilerExportTests.ReusedCallBases

open FormalRV.QParamQEC.Syntax
open FormalRV.QParamPPM
open FormalRV.Compile.TranslationValidation

private def firstMeasurement : QParamPPMAST → List PFactorS
  | .meas q _ => [⟨q, .z, .q⟩]
  | .measP fs _ => fs
  | .app a b => match firstMeasurement a with
      | [] => firstMeasurement b
      | fs => fs
  | _ => []

private def checkLocal (src : QParamPPMAST) (prog : Prog) (e : Environment) : Bool :=
  match target.codes with
  | [] => false
  | code :: _ => checkMeasurement code target.mergedDecls e (firstMeasurement src)
      (prog.spine.take 8 |>.foldr Prog.seq .skip)

private def checkBodyLocal (offset : Nat := 0) (e : Environment := {}) : Bool :=
  match source.progBody with
  | none => false
  | some src => checkLocal src (target.body.spine.drop offset |>.foldr Prog.seq .skip) e

private def checkOutcomeSelector : Bool :=
  match readPrefix target.body.spine with
  | some (p, [.stmt (.condFrame [s] _)]) => p.checkSelector {} s
  | _ => false

private def checkSecondWithHistory : Bool :=
  match target.codes, readPrefix target.body.spine with
  | code :: _, some (first, rest) =>
    match readPrefix rest with
    | some (second, _) =>
      let e : Environment := {
        usedAncilla := [first.allocatedData.at {}, first.allocatedChecks.at {}] ++
          first.extraction.eanc.toList.map (fun b ↦ b.at {})
        usedRecord := [first.merged.mout.at {}]
        usedSyndrome := [first.extraction.edst.at {}] }
      second.check code target.mergedDecls e
    | _ => false
  | _, _ => false

-- Serialization coverage only: the current local measurement checker does not certify this change.

theorem complete_traversal_check :
  FormalRV.Compile.ValidationTraversal.checkFile source target {} = false := by decide
#verify_clean complete_traversal_check



end FormalRV.CompilerExportTests.ReusedCallBases


/-!
# Compiler artifact `FormalRV.CompilerExportTests.WrongSecondSelector`

Generated from the actual OCaml source and target ASTs.
No compilation rule is replayed here, and loops and calls are not expanded.
The exporter, the source parser and the association of raw text with tree are trusted
boundaries.
-/

namespace FormalRV.CompilerExportTests.WrongSecondSelector

def source : FormalRV.QParamQEC.Syntax.SourceFile :=
  { params := [], gadgets := [], progQubits := (some (.lit 3)), progBits := (some (.lit 1)), progBody := (some (.app (.measP [{ qubit := (.lit 0), kind := .z, reg := .q }, { qubit := (.lit 1), kind := .z, reg := .q }] { idx := (.lit 0), reg := .c }) (.app (.cond { idx := (.lit 0), reg := .c } (.frameP [{ qubit := (.lit 0), kind := .x, reg := .q }])) (.app (.measP [{ qubit := (.lit 1), kind := .z, reg := .q }, { qubit := (.lit 2), kind := .z, reg := .q }] { idx := (.lit 0), reg := .c }) (.cond { idx := (.lit 0), reg := .c } (.frameP [{ qubit := (.lit 2), kind := .x, reg := .q }])))))), codeDecl := (some ("surface", 3)), witnessDecl := none, codes := [] }

def target : FormalRV.QParamQEC.Syntax.File :=
  { params := [], witness := [], codes := [{ name := "Surface", n := 9, k := 1, d := 3, stabs := [(.uniform .x [1, 2]), (.uniform .x [0, 1, 3, 4]), (.uniform .x [4, 5, 7, 8]), (.uniform .x [6, 7]), (.uniform .z [0, 3]), (.uniform .z [1, 2, 4, 5]), (.uniform .z [3, 4, 6, 7]), (.uniform .z [5, 8])], logX := [(.uniform .x [0, 3, 6])], logZ := [(.uniform .z [0, 1, 2])] }], mergedDecls := [("merged2", "Surface", 2)], gadgets := [], progFormals := [(.fam "Surface" (.lit 3) "LogicData"), (.fam "Surface" (.lit 0) "LogicalAncilla")], progQ := (some (.lit 3)), progC := (some (.lit 96)), progAnc := (some (.lit 110)), body := (.seq (.seq (.seq (.seq (.stmt (.alloc .phys { lo := (.lit 0), hi := (.lit 1) })) (.stmt (.prepPlus { lo := (.lit 0), hi := (.lit 1) }))) (.stmt (.alloc .phys { lo := (.lit 1), hi := (.lit 7) }))) (.seq (.seq (.seq (.seq (.stmt (.mergeOp [{ lfam := "LogicData", patch := (.lit 0), logical := (.lit 0), lkind := .z, boundDepth := 0 }, { lfam := "LogicData", patch := (.lit 1), logical := (.lit 0), lkind := .z, boundDepth := 0 }] (some { mty := "merged2", mname := "LogicDataMerged0", manc := { lo := (.lit 0), hi := (.lit 1) }, mcheckAnc := { lo := (.lit 1), hi := (.lit 7) }, mout := { lo := (.lit 0), hi := (.lit 6) }, mcommuting := true }))) (.stmt (.extract (.lit 3) (some { eblk := { fam := "LogicDataMerged0", blk := (.lit 0), log := (.lit 0) }, edst := { lo := (.lit 0), hi := (.lit 48) }, eblocks := 2, eanc := (some { lo := (.lit 7), hi := (.lit 55) }), eparents := (some [{ lfam := "LogicData", patch := (.lit 0), logical := (.lit 0), lkind := .z, boundDepth := 0 }, { lfam := "LogicData", patch := (.lit 1), logical := (.lit 0), lkind := .z, boundDepth := 0 }]) })))) (.stmt (.decode (.lit 3) (some (.cSyn, { lo := (.lit 0), hi := (.lit 48) }))))) (.stmt (.decode (.lit 3) (some (.cRec, { lo := (.lit 0), hi := (.lit 6) }))))) (.stmt (.split (some { sblk := "LogicDataMerged0", yields := [{ lfam := "LogicData", patch := (.lit 0), logical := (.lit 0), lkind := .z, boundDepth := 0 }, { lfam := "LogicData", patch := (.lit 1), logical := (.lit 0), lkind := .z, boundDepth := 0 }] }))))) (.seq (.stmt (.condFrame [(.bits .cRec { lo := (.lit 4), hi := (.lit 6) } 0)] [{ lfam := "LogicData", patch := (.lit 0), logical := (.lit 0), lkind := .x, boundDepth := 0 }])) (.seq (.seq (.seq (.seq (.stmt (.alloc .phys { lo := (.lit 55), hi := (.lit 56) })) (.stmt (.prepPlus { lo := (.lit 55), hi := (.lit 56) }))) (.stmt (.alloc .phys { lo := (.lit 56), hi := (.lit 62) }))) (.seq (.seq (.seq (.seq (.stmt (.mergeOp [{ lfam := "LogicData", patch := (.lit 1), logical := (.lit 0), lkind := .z, boundDepth := 0 }, { lfam := "LogicData", patch := (.lit 2), logical := (.lit 0), lkind := .z, boundDepth := 0 }] (some { mty := "merged2", mname := "LogicDataMerged1", manc := { lo := (.lit 55), hi := (.lit 56) }, mcheckAnc := { lo := (.lit 56), hi := (.lit 62) }, mout := { lo := (.lit 6), hi := (.lit 12) }, mcommuting := true }))) (.stmt (.extract (.lit 3) (some { eblk := { fam := "LogicDataMerged1", blk := (.lit 0), log := (.lit 0) }, edst := { lo := (.lit 48), hi := (.lit 96) }, eblocks := 2, eanc := (some { lo := (.lit 62), hi := (.lit 110) }), eparents := (some [{ lfam := "LogicData", patch := (.lit 1), logical := (.lit 0), lkind := .z, boundDepth := 0 }, { lfam := "LogicData", patch := (.lit 2), logical := (.lit 0), lkind := .z, boundDepth := 0 }]) })))) (.stmt (.decode (.lit 3) (some (.cSyn, { lo := (.lit 48), hi := (.lit 96) }))))) (.stmt (.decode (.lit 3) (some (.cRec, { lo := (.lit 6), hi := (.lit 12) }))))) (.stmt (.split (some { sblk := "LogicDataMerged1", yields := [{ lfam := "LogicData", patch := (.lit 1), logical := (.lit 0), lkind := .z, boundDepth := 0 }, { lfam := "LogicData", patch := (.lit 2), logical := (.lit 0), lkind := .z, boundDepth := 0 }] }))))) (.stmt (.condFrame [(.bits .cRec { lo := (.lit 4), hi := (.lit 6) } 0)] [{ lfam := "LogicData", patch := (.lit 2), logical := (.lit 0), lkind := .x, boundDepth := 0 }]))))), ftotals := { tBits := (.lit 96), tAnc := (.lit 110), tQubits := (.lit 3) } }

def sourceText : Option String :=
  none

def qecText : String :=
  "\ncodes:\n  Surface [[9,1,3]]:\n    stab    X[1]X[2]\n    stab    X[0]X[1]X[3]X[4]\n    stab    X[4]X[5]X[7]X[8]\n    stab    X[6]X[7]\n    stab    Z[0]Z[3]\n    stab    Z[1]Z[2]Z[4]Z[5]\n    stab    Z[3]Z[4]Z[6]Z[7]\n    stab    Z[5]Z[8]\n    logX[0] X[0]X[3]X[6]\n    logZ[0] Z[0]Z[1]Z[2]\n  merged2 = canonical_product base=Surface factors=2 requires=commuting_factors(P) blocks=distinct(family,block) n=sum(n)+1 k=sum(k)-rank(P_mod_base_checks) distance=unclaimed ancillas=1 checks=(base_checks,P*X[a],X[a]) check_signs=decoded_outcomes check_scope=(P*X[a],X[a]) check_prepare=|+> check_read=X split=Z\n\nprogram[LogicData: 3, c: 96, ancilla: 110] (Surface[3] LogicData, Surface[0] LogicalAncilla):\n  alloc ancilla[0,1)\n  prepare |+> -> ancilla[0,1)\n  alloc ancilla[1,7)\n  merged2 LogicDataMerged0 = merge Z[LogicData[0][0]] Z[LogicData[1][0]] with ancilla[0,1) checks ancilla[1,7) -> c[0,6) commuting=proved\n  extract LogicDataMerged0[0][0] rounds=3 using ancilla[7,55) -> syndrome[0,48)\n  decode rounds=3 syndrome[0,48)\n  decode rounds=3 c[0,6)\n  Z[LogicData[0][0]] Z[LogicData[1][0]] = split LogicDataMerged0\n  frame on c[4,6) X[LogicData[0][0]]\n  alloc ancilla[55,56)\n  prepare |+> -> ancilla[55,56)\n  alloc ancilla[56,62)\n  merged2 LogicDataMerged1 = merge Z[LogicData[1][0]] Z[LogicData[2][0]] with ancilla[55,56) checks ancilla[56,62) -> c[6,12) commuting=proved\n  extract LogicDataMerged1[0][0] rounds=3 using ancilla[62,110) -> syndrome[48,96)\n  decode rounds=3 syndrome[48,96)\n  decode rounds=3 c[6,12)\n  Z[LogicData[1][0]] Z[LogicData[2][0]] = split LogicDataMerged1\n  frame on c[4,6) X[LogicData[2][0]]\n\nresource { merges: 2, extracts: 2, decodes: 4, allocs: 4, magic: 0, frames: 2, ppmrots: 0, log_meas: 0, calls: 0, loops: 0, guards: 0, preps: 0 }\n"

end FormalRV.CompilerExportTests.WrongSecondSelector

namespace FormalRV.CompilerExportTests.WrongSecondSelector

open FormalRV.QParamQEC.Syntax
open FormalRV.QParamPPM
open FormalRV.Compile.TranslationValidation

private def firstMeasurement : QParamPPMAST → List PFactorS
  | .meas q _ => [⟨q, .z, .q⟩]
  | .measP fs _ => fs
  | .app a b => match firstMeasurement a with
      | [] => firstMeasurement b
      | fs => fs
  | _ => []

private def checkLocal (src : QParamPPMAST) (prog : Prog) (e : Environment) : Bool :=
  match target.codes with
  | [] => false
  | code :: _ => checkMeasurement code target.mergedDecls e (firstMeasurement src)
      (prog.spine.take 8 |>.foldr Prog.seq .skip)

private def checkBodyLocal (offset : Nat := 0) (e : Environment := {}) : Bool :=
  match source.progBody with
  | none => false
  | some src => checkLocal src (target.body.spine.drop offset |>.foldr Prog.seq .skip) e

private def checkOutcomeSelector : Bool :=
  match readPrefix target.body.spine with
  | some (p, [.stmt (.condFrame [s] _)]) => p.checkSelector {} s
  | _ => false

private def checkSecondWithHistory : Bool :=
  match target.codes, readPrefix target.body.spine with
  | code :: _, some (first, rest) =>
    match readPrefix rest with
    | some (second, _) =>
      let e : Environment := {
        usedAncilla := [first.allocatedData.at {}, first.allocatedChecks.at {}] ++
          first.extraction.eanc.toList.map (fun b ↦ b.at {})
        usedRecord := [first.merged.mout.at {}]
        usedSyndrome := [first.extraction.edst.at {}] }
      second.check code target.mergedDecls e
    | _ => false
  | _, _ => false

theorem local_check : checkBodyLocal = true := by decide
#verify_clean local_check

theorem complete_traversal_check :
  FormalRV.Compile.ValidationTraversal.checkFile source target {} = false := by decide
#verify_clean complete_traversal_check



open FormalRV.Compile.ValidatedSequence

private def sequenceCode : CodeBlock := target.codes.get ⟨0, by decide⟩
private def sequenceSource : QParamPPMAST := source.progBody.getD .nop
private def sequenceSegments : List Segment := [0, 1].map fun i ↦ {
  source := (FormalRV.Compile.ValidatedAdaptive.sourceSpine sequenceSource).drop (i * 2)
    |>.take 2 |>.foldr QParamPPMAST.app .nop
  target := target.body.spine.drop (i * 9) |>.take 9 |>.foldr Prog.seq .skip }
theorem sequence_check :
  check sequenceCode target.mergedDecls {} sequenceSource target.body sequenceSegments = false := by decide
#verify_clean sequence_check

end FormalRV.CompilerExportTests.WrongSecondSelector


/-!
# Compiler artifact `FormalRV.CompilerExportTests.ReusedAdaptiveBands`

Generated from the actual OCaml source and target ASTs.
No compilation rule is replayed here, and loops and calls are not expanded.
The exporter, the source parser and the association of raw text with tree are trusted
boundaries.
-/

namespace FormalRV.CompilerExportTests.ReusedAdaptiveBands

def source : FormalRV.QParamQEC.Syntax.SourceFile :=
  { params := [], gadgets := [], progQubits := (some (.lit 3)), progBits := (some (.lit 1)), progBody := (some (.app (.measP [{ qubit := (.lit 0), kind := .z, reg := .q }, { qubit := (.lit 1), kind := .z, reg := .q }] { idx := (.lit 0), reg := .c }) (.app (.cond { idx := (.lit 0), reg := .c } (.frameP [{ qubit := (.lit 0), kind := .x, reg := .q }])) (.app (.measP [{ qubit := (.lit 1), kind := .z, reg := .q }, { qubit := (.lit 2), kind := .z, reg := .q }] { idx := (.lit 0), reg := .c }) (.cond { idx := (.lit 0), reg := .c } (.frameP [{ qubit := (.lit 2), kind := .x, reg := .q }])))))), codeDecl := (some ("surface", 3)), witnessDecl := none, codes := [] }

def target : FormalRV.QParamQEC.Syntax.File :=
  { params := [], witness := [], codes := [{ name := "Surface", n := 9, k := 1, d := 3, stabs := [(.uniform .x [1, 2]), (.uniform .x [0, 1, 3, 4]), (.uniform .x [4, 5, 7, 8]), (.uniform .x [6, 7]), (.uniform .z [0, 3]), (.uniform .z [1, 2, 4, 5]), (.uniform .z [3, 4, 6, 7]), (.uniform .z [5, 8])], logX := [(.uniform .x [0, 3, 6])], logZ := [(.uniform .z [0, 1, 2])] }], mergedDecls := [("merged2", "Surface", 2)], gadgets := [], progFormals := [(.fam "Surface" (.lit 3) "LogicData"), (.fam "Surface" (.lit 0) "LogicalAncilla")], progQ := (some (.lit 3)), progC := (some (.lit 96)), progAnc := (some (.lit 110)), body := (.seq (.seq (.seq (.seq (.stmt (.alloc .phys { lo := (.lit 0), hi := (.lit 1) })) (.stmt (.prepPlus { lo := (.lit 0), hi := (.lit 1) }))) (.stmt (.alloc .phys { lo := (.lit 1), hi := (.lit 7) }))) (.seq (.seq (.seq (.seq (.stmt (.mergeOp [{ lfam := "LogicData", patch := (.lit 0), logical := (.lit 0), lkind := .z, boundDepth := 0 }, { lfam := "LogicData", patch := (.lit 1), logical := (.lit 0), lkind := .z, boundDepth := 0 }] (some { mty := "merged2", mname := "LogicDataMerged0", manc := { lo := (.lit 0), hi := (.lit 1) }, mcheckAnc := { lo := (.lit 1), hi := (.lit 7) }, mout := { lo := (.lit 0), hi := (.lit 6) }, mcommuting := true }))) (.stmt (.extract (.lit 3) (some { eblk := { fam := "LogicDataMerged0", blk := (.lit 0), log := (.lit 0) }, edst := { lo := (.lit 0), hi := (.lit 48) }, eblocks := 2, eanc := (some { lo := (.lit 7), hi := (.lit 55) }), eparents := (some [{ lfam := "LogicData", patch := (.lit 0), logical := (.lit 0), lkind := .z, boundDepth := 0 }, { lfam := "LogicData", patch := (.lit 1), logical := (.lit 0), lkind := .z, boundDepth := 0 }]) })))) (.stmt (.decode (.lit 3) (some (.cSyn, { lo := (.lit 0), hi := (.lit 48) }))))) (.stmt (.decode (.lit 3) (some (.cRec, { lo := (.lit 0), hi := (.lit 6) }))))) (.stmt (.split (some { sblk := "LogicDataMerged0", yields := [{ lfam := "LogicData", patch := (.lit 0), logical := (.lit 0), lkind := .z, boundDepth := 0 }, { lfam := "LogicData", patch := (.lit 1), logical := (.lit 0), lkind := .z, boundDepth := 0 }] }))))) (.seq (.stmt (.condFrame [(.bits .cRec { lo := (.lit 4), hi := (.lit 6) } 0)] [{ lfam := "LogicData", patch := (.lit 0), logical := (.lit 0), lkind := .x, boundDepth := 0 }])) (.seq (.seq (.seq (.seq (.stmt (.alloc .phys { lo := (.lit 0), hi := (.lit 1) })) (.stmt (.prepPlus { lo := (.lit 0), hi := (.lit 1) }))) (.stmt (.alloc .phys { lo := (.lit 1), hi := (.lit 7) }))) (.seq (.seq (.seq (.seq (.stmt (.mergeOp [{ lfam := "LogicData", patch := (.lit 1), logical := (.lit 0), lkind := .z, boundDepth := 0 }, { lfam := "LogicData", patch := (.lit 2), logical := (.lit 0), lkind := .z, boundDepth := 0 }] (some { mty := "merged2", mname := "LogicDataMerged1", manc := { lo := (.lit 0), hi := (.lit 1) }, mcheckAnc := { lo := (.lit 1), hi := (.lit 7) }, mout := { lo := (.lit 0), hi := (.lit 6) }, mcommuting := true }))) (.stmt (.extract (.lit 3) (some { eblk := { fam := "LogicDataMerged1", blk := (.lit 0), log := (.lit 0) }, edst := { lo := (.lit 0), hi := (.lit 48) }, eblocks := 2, eanc := (some { lo := (.lit 7), hi := (.lit 55) }), eparents := (some [{ lfam := "LogicData", patch := (.lit 1), logical := (.lit 0), lkind := .z, boundDepth := 0 }, { lfam := "LogicData", patch := (.lit 2), logical := (.lit 0), lkind := .z, boundDepth := 0 }]) })))) (.stmt (.decode (.lit 3) (some (.cSyn, { lo := (.lit 0), hi := (.lit 48) }))))) (.stmt (.decode (.lit 3) (some (.cRec, { lo := (.lit 0), hi := (.lit 6) }))))) (.stmt (.split (some { sblk := "LogicDataMerged1", yields := [{ lfam := "LogicData", patch := (.lit 1), logical := (.lit 0), lkind := .z, boundDepth := 0 }, { lfam := "LogicData", patch := (.lit 2), logical := (.lit 0), lkind := .z, boundDepth := 0 }] }))))) (.stmt (.condFrame [(.bits .cRec { lo := (.lit 4), hi := (.lit 6) } 0)] [{ lfam := "LogicData", patch := (.lit 2), logical := (.lit 0), lkind := .x, boundDepth := 0 }]))))), ftotals := { tBits := (.lit 96), tAnc := (.lit 110), tQubits := (.lit 3) } }

def sourceText : Option String :=
  none

def qecText : String :=
  "\ncodes:\n  Surface [[9,1,3]]:\n    stab    X[1]X[2]\n    stab    X[0]X[1]X[3]X[4]\n    stab    X[4]X[5]X[7]X[8]\n    stab    X[6]X[7]\n    stab    Z[0]Z[3]\n    stab    Z[1]Z[2]Z[4]Z[5]\n    stab    Z[3]Z[4]Z[6]Z[7]\n    stab    Z[5]Z[8]\n    logX[0] X[0]X[3]X[6]\n    logZ[0] Z[0]Z[1]Z[2]\n  merged2 = canonical_product base=Surface factors=2 requires=commuting_factors(P) blocks=distinct(family,block) n=sum(n)+1 k=sum(k)-rank(P_mod_base_checks) distance=unclaimed ancillas=1 checks=(base_checks,P*X[a],X[a]) check_signs=decoded_outcomes check_scope=(P*X[a],X[a]) check_prepare=|+> check_read=X split=Z\n\nprogram[LogicData: 3, c: 96, ancilla: 110] (Surface[3] LogicData, Surface[0] LogicalAncilla):\n  alloc ancilla[0,1)\n  prepare |+> -> ancilla[0,1)\n  alloc ancilla[1,7)\n  merged2 LogicDataMerged0 = merge Z[LogicData[0][0]] Z[LogicData[1][0]] with ancilla[0,1) checks ancilla[1,7) -> c[0,6) commuting=proved\n  extract LogicDataMerged0[0][0] rounds=3 using ancilla[7,55) -> syndrome[0,48)\n  decode rounds=3 syndrome[0,48)\n  decode rounds=3 c[0,6)\n  Z[LogicData[0][0]] Z[LogicData[1][0]] = split LogicDataMerged0\n  frame on c[4,6) X[LogicData[0][0]]\n  alloc ancilla[0,1)\n  prepare |+> -> ancilla[0,1)\n  alloc ancilla[1,7)\n  merged2 LogicDataMerged1 = merge Z[LogicData[1][0]] Z[LogicData[2][0]] with ancilla[0,1) checks ancilla[1,7) -> c[0,6) commuting=proved\n  extract LogicDataMerged1[0][0] rounds=3 using ancilla[7,55) -> syndrome[0,48)\n  decode rounds=3 syndrome[0,48)\n  decode rounds=3 c[0,6)\n  Z[LogicData[1][0]] Z[LogicData[2][0]] = split LogicDataMerged1\n  frame on c[4,6) X[LogicData[2][0]]\n\nresource { merges: 2, extracts: 2, decodes: 4, allocs: 4, magic: 0, frames: 2, ppmrots: 0, log_meas: 0, calls: 0, loops: 0, guards: 0, preps: 0 }\n"

end FormalRV.CompilerExportTests.ReusedAdaptiveBands

namespace FormalRV.CompilerExportTests.ReusedAdaptiveBands

open FormalRV.QParamQEC.Syntax
open FormalRV.QParamPPM
open FormalRV.Compile.TranslationValidation

private def firstMeasurement : QParamPPMAST → List PFactorS
  | .meas q _ => [⟨q, .z, .q⟩]
  | .measP fs _ => fs
  | .app a b => match firstMeasurement a with
      | [] => firstMeasurement b
      | fs => fs
  | _ => []

private def checkLocal (src : QParamPPMAST) (prog : Prog) (e : Environment) : Bool :=
  match target.codes with
  | [] => false
  | code :: _ => checkMeasurement code target.mergedDecls e (firstMeasurement src)
      (prog.spine.take 8 |>.foldr Prog.seq .skip)

private def checkBodyLocal (offset : Nat := 0) (e : Environment := {}) : Bool :=
  match source.progBody with
  | none => false
  | some src => checkLocal src (target.body.spine.drop offset |>.foldr Prog.seq .skip) e

private def checkOutcomeSelector : Bool :=
  match readPrefix target.body.spine with
  | some (p, [.stmt (.condFrame [s] _)]) => p.checkSelector {} s
  | _ => false

private def checkSecondWithHistory : Bool :=
  match target.codes, readPrefix target.body.spine with
  | code :: _, some (first, rest) =>
    match readPrefix rest with
    | some (second, _) =>
      let e : Environment := {
        usedAncilla := [first.allocatedData.at {}, first.allocatedChecks.at {}] ++
          first.extraction.eanc.toList.map (fun b ↦ b.at {})
        usedRecord := [first.merged.mout.at {}]
        usedSyndrome := [first.extraction.edst.at {}] }
      second.check code target.mergedDecls e
    | _ => false
  | _, _ => false

theorem local_check : checkBodyLocal = true := by decide
#verify_clean local_check

theorem complete_traversal_check :
  FormalRV.Compile.ValidationTraversal.checkFile source target {} = false := by decide
#verify_clean complete_traversal_check



open FormalRV.Compile.ValidatedSequence

private def sequenceCode : CodeBlock := target.codes.get ⟨0, by decide⟩
private def sequenceSource : QParamPPMAST := source.progBody.getD .nop
private def sequenceSegments : List Segment := [0, 1].map fun i ↦ {
  source := (FormalRV.Compile.ValidatedAdaptive.sourceSpine sequenceSource).drop (i * 2)
    |>.take 2 |>.foldr QParamPPMAST.app .nop
  target := target.body.spine.drop (i * 9) |>.take 9 |>.foldr Prog.seq .skip }
theorem sequence_check :
  check sequenceCode target.mergedDecls {} sequenceSource target.body sequenceSegments = false := by decide
#verify_clean sequence_check

end FormalRV.CompilerExportTests.ReusedAdaptiveBands


/-!
# Compiler artifact `FormalRV.CompilerExportTests.LostNestedLoop`

Generated from the actual OCaml source and target ASTs.
No compilation rule is replayed here, and loops and calls are not expanded.
The exporter, the source parser and the association of raw text with tree are trusted
boundaries.
-/

namespace FormalRV.CompilerExportTests.LostNestedLoop

def source : FormalRV.QParamQEC.Syntax.SourceFile :=
  { params := ["n", "m"], gadgets := [{ name := "resetWire", params := ["wire", "record"], body := (.app (.meas (.var "wire") (.var "record")) (.cond { idx := (.var "record"), reg := .c } (.frameP [{ qubit := (.var "wire"), kind := .x, reg := .q }]))) }], progQubits := (some (.mul (.var "n") (.var "m"))), progBits := (some (.mul (.var "n") (.var "m"))), progBody := (some (.forRange "i" (.lit 0) (.var "n") (.forRange "j" (.lit 0) (.var "m") (.call "resetWire" [(.add (.mul (.var "m") (.var "i")) (.var "j")), (.add (.mul (.var "m") (.var "i")) (.var "j"))] (.gen (.var "#i")))))), codeDecl := (some ("surface", 3)), witnessDecl := none, codes := [] }

def target : FormalRV.QParamQEC.Syntax.File :=
  { params := ["n", "m"], witness := [], codes := [{ name := "Surface", n := 9, k := 1, d := 3, stabs := [(.uniform .x [1, 2]), (.uniform .x [0, 1, 3, 4]), (.uniform .x [4, 5, 7, 8]), (.uniform .x [6, 7]), (.uniform .z [0, 3]), (.uniform .z [1, 2, 4, 5]), (.uniform .z [3, 4, 6, 7]), (.uniform .z [5, 8])], logX := [(.uniform .x [0, 3, 6])], logZ := [(.uniform .z [0, 1, 2])] }], mergedDecls := [("merged1", "Surface", 1)], gadgets := [{ gname := "resetWire", gformals := [(.idx "wire"), (.idx "record"), (.idx "rv_database"), (.idx "rv_ancillabase"), (.idx "rv_logicalancillabase"), (.idx "rv_synbase"), (.idx "rv_recbase"), (.fam "Surface" (.mul (.var "n") (.var "m")) "LogicData"), (.fam "Surface" (.lit 0) "LogicalAncilla")], gbody := (.seq (.seq (.seq (.seq (.stmt (.alloc .phys { lo := (.lit 0), hi := (.lit 1) })) (.stmt (.prepPlus { lo := (.lit 0), hi := (.lit 1) }))) (.stmt (.alloc .phys { lo := (.lit 1), hi := (.lit 7) }))) (.seq (.seq (.seq (.seq (.stmt (.mergeOp [{ lfam := "LogicData", patch := (.add (.var "rv_database") (.var "wire")), logical := (.lit 0), lkind := .z, boundDepth := 0 }] (some { mty := "merged1", mname := "LogicDataMerged0", manc := { lo := (.lit 0), hi := (.lit 1) }, mcheckAnc := { lo := (.lit 1), hi := (.lit 7) }, mout := { lo := (.lit 0), hi := (.lit 6) }, mcommuting := true }))) (.stmt (.extract (.lit 3) (some { eblk := { fam := "LogicDataMerged0", blk := (.lit 0), log := (.lit 0) }, edst := { lo := (.lit 0), hi := (.lit 24) }, eblocks := 1, eanc := (some { lo := (.lit 7), hi := (.lit 31) }), eparents := (some [{ lfam := "LogicData", patch := (.add (.var "rv_database") (.var "wire")), logical := (.lit 0), lkind := .z, boundDepth := 0 }]) })))) (.stmt (.decode (.lit 3) (some (.cSyn, { lo := (.lit 0), hi := (.lit 24) }))))) (.stmt (.decode (.lit 3) (some (.cRec, { lo := (.lit 0), hi := (.lit 6) }))))) (.stmt (.split (some { sblk := "LogicDataMerged0", yields := [{ lfam := "LogicData", patch := (.add (.var "rv_database") (.var "wire")), logical := (.lit 0), lkind := .z, boundDepth := 0 }] }))))) (.stmt (.condFrame [(.bits .cRec { lo := (.lit 4), hi := (.lit 6) } 0)] [{ lfam := "LogicData", patch := (.add (.var "rv_database") (.var "wire")), logical := (.lit 0), lkind := .x, boundDepth := 0 }]))), gtotals := { tBits := (.lit 24), tAnc := (.lit 31), tQubits := (.lit 1) } }], progFormals := [(.fam "Surface" (.mul (.var "n") (.var "m")) "LogicData"), (.fam "Surface" (.lit 0) "LogicalAncilla")], progQ := (some (.mul (.var "n") (.var "m"))), progC := (some (.add (.mul (.var "n") (.var "m")) (.add (.mul (.var "n") (.mul (.var "m") (.lit 24))) (.mul (.var "n") (.mul (.var "m") (.lit 6)))))), progAnc := (some (.mul (.var "n") (.mul (.var "m") (.lit 31)))), body := (.forRange "j" (.lit 0) (.var "m") (.call "resetWire" [(.add (.mul (.var "m") (.var "i")) (.var "j")), (.add (.mul (.var "m") (.var "i")) (.var "j")), (.lit 0), (.add (.mul (.var "i") (.mul (.var "m") (.lit 31))) (.add (.mul (.var "j") (.lit 31)) (.lit 0))), (.add (.lit 0) (.add (.lit 0) (.lit 0))), (.add (.mul (.var "i") (.mul (.var "m") (.lit 24))) (.add (.mul (.var "j") (.lit 24)) (.lit 0))), (.add (.mul (.var "i") (.mul (.var "m") (.lit 6))) (.add (.mul (.var "j") (.lit 6)) (.lit 0))), (.var "LogicData"), (.var "LogicalAncilla")])), ftotals := { tBits := (.add (.mul (.var "n") (.mul (.var "m") (.lit 24))) (.mul (.var "n") (.mul (.var "m") (.lit 6)))), tAnc := (.mul (.var "n") (.mul (.var "m") (.lit 31))), tQubits := (.lit 1) } }

def sourceText : Option String :=
  none

def qecText : String :=
  "params  n, m\n\ncodes:\n  Surface [[9,1,3]]:\n    stab    X[1]X[2]\n    stab    X[0]X[1]X[3]X[4]\n    stab    X[4]X[5]X[7]X[8]\n    stab    X[6]X[7]\n    stab    Z[0]Z[3]\n    stab    Z[1]Z[2]Z[4]Z[5]\n    stab    Z[3]Z[4]Z[6]Z[7]\n    stab    Z[5]Z[8]\n    logX[0] X[0]X[3]X[6]\n    logZ[0] Z[0]Z[1]Z[2]\n  merged1 = canonical_product base=Surface factors=1 requires=commuting_factors(P) blocks=distinct(family,block) n=sum(n)+1 k=sum(k)-rank(P_mod_base_checks) distance=unclaimed ancillas=1 checks=(base_checks,P*X[a],X[a]) check_signs=decoded_outcomes check_scope=(P*X[a],X[a]) check_prepare=|+> check_read=X split=Z\n\ngadget resetWire[LogicData: 1, c: 24, ancilla: 31](wire, record, rv_database, rv_ancillabase, rv_logicalancillabase, rv_synbase, rv_recbase, Surface[n*m] LogicData, Surface[0] LogicalAncilla):\n  alloc ancilla[0,1)\n  prepare |+> -> ancilla[0,1)\n  alloc ancilla[1,7)\n  merged1 LogicDataMerged0 = merge Z[LogicData[rv_database + wire][0]] with ancilla[0,1) checks ancilla[1,7) -> c[0,6) commuting=proved\n  extract LogicDataMerged0[0][0] rounds=3 using ancilla[7,31) -> syndrome[0,24)\n  decode rounds=3 syndrome[0,24)\n  decode rounds=3 c[0,6)\n  Z[LogicData[rv_database + wire][0]] = split LogicDataMerged0\n  frame on c[4,6) X[LogicData[rv_database + wire][0]]\n\nprogram[LogicData: n*m, c: n*m + n*(m*24) + n*(m*6), ancilla: n*(m*31)] (Surface[n*m] LogicData, Surface[0] LogicalAncilla):\n  for 0 <= j < m:\n    resetWire(m*i + j, m*i + j, 0, i*(m*31) + j*31, 0, i*(m*24) + j*24, i*(m*6) + j*6, LogicData, LogicalAncilla)\n\nresource { merges: 1, extracts: 1, decodes: 2, allocs: 2, magic: 0, frames: 1, ppmrots: 0, log_meas: 0, calls: 1, loops: 1, guards: 0, preps: 0 }\n"

end FormalRV.CompilerExportTests.LostNestedLoop

namespace FormalRV.CompilerExportTests.LostNestedLoop

open FormalRV.QParamQEC.Syntax
open FormalRV.QParamPPM
open FormalRV.Compile.TranslationValidation

private def firstMeasurement : QParamPPMAST → List PFactorS
  | .meas q _ => [⟨q, .z, .q⟩]
  | .measP fs _ => fs
  | .app a b => match firstMeasurement a with
      | [] => firstMeasurement b
      | fs => fs
  | _ => []

private def checkLocal (src : QParamPPMAST) (prog : Prog) (e : Environment) : Bool :=
  match target.codes with
  | [] => false
  | code :: _ => checkMeasurement code target.mergedDecls e (firstMeasurement src)
      (prog.spine.take 8 |>.foldr Prog.seq .skip)

private def checkBodyLocal (offset : Nat := 0) (e : Environment := {}) : Bool :=
  match source.progBody with
  | none => false
  | some src => checkLocal src (target.body.spine.drop offset |>.foldr Prog.seq .skip) e

private def checkOutcomeSelector : Bool :=
  match readPrefix target.body.spine with
  | some (p, [.stmt (.condFrame [s] _)]) => p.checkSelector {} s
  | _ => false

private def checkSecondWithHistory : Bool :=
  match target.codes, readPrefix target.body.spine with
  | code :: _, some (first, rest) =>
    match readPrefix rest with
    | some (second, _) =>
      let e : Environment := {
        usedAncilla := [first.allocatedData.at {}, first.allocatedChecks.at {}] ++
          first.extraction.eanc.toList.map (fun b ↦ b.at {})
        usedRecord := [first.merged.mout.at {}]
        usedSyndrome := [first.extraction.edst.at {}] }
      second.check code target.mergedDecls e
    | _ => false
  | _, _ => false

-- Serialization coverage only: the current local measurement checker does not certify this change.

theorem complete_traversal_check :
  FormalRV.Compile.ValidationTraversal.checkFile source target { vars := [("n", 2), ("m", 2)] } = false := by decide
#verify_clean complete_traversal_check



end FormalRV.CompilerExportTests.LostNestedLoop


/-!
# Compiler artifact `FormalRV.CompilerExportTests.ReusedNestedCallBases`

Generated from the actual OCaml source and target ASTs.
No compilation rule is replayed here, and loops and calls are not expanded.
The exporter, the source parser and the association of raw text with tree are trusted
boundaries.
-/

namespace FormalRV.CompilerExportTests.ReusedNestedCallBases

def source : FormalRV.QParamQEC.Syntax.SourceFile :=
  { params := ["n", "m"], gadgets := [{ name := "resetWire", params := ["wire", "record"], body := (.app (.meas (.var "wire") (.var "record")) (.cond { idx := (.var "record"), reg := .c } (.frameP [{ qubit := (.var "wire"), kind := .x, reg := .q }]))) }], progQubits := (some (.mul (.var "n") (.var "m"))), progBits := (some (.mul (.var "n") (.var "m"))), progBody := (some (.forRange "i" (.lit 0) (.var "n") (.forRange "j" (.lit 0) (.var "m") (.call "resetWire" [(.add (.mul (.var "m") (.var "i")) (.var "j")), (.add (.mul (.var "m") (.var "i")) (.var "j"))] (.gen (.var "#i")))))), codeDecl := (some ("surface", 3)), witnessDecl := none, codes := [] }

def target : FormalRV.QParamQEC.Syntax.File :=
  { params := ["n", "m"], witness := [], codes := [{ name := "Surface", n := 9, k := 1, d := 3, stabs := [(.uniform .x [1, 2]), (.uniform .x [0, 1, 3, 4]), (.uniform .x [4, 5, 7, 8]), (.uniform .x [6, 7]), (.uniform .z [0, 3]), (.uniform .z [1, 2, 4, 5]), (.uniform .z [3, 4, 6, 7]), (.uniform .z [5, 8])], logX := [(.uniform .x [0, 3, 6])], logZ := [(.uniform .z [0, 1, 2])] }], mergedDecls := [("merged1", "Surface", 1)], gadgets := [{ gname := "resetWire", gformals := [(.idx "wire"), (.idx "record"), (.idx "rv_database"), (.idx "rv_ancillabase"), (.idx "rv_logicalancillabase"), (.idx "rv_synbase"), (.idx "rv_recbase"), (.fam "Surface" (.mul (.var "n") (.var "m")) "LogicData"), (.fam "Surface" (.lit 0) "LogicalAncilla")], gbody := (.seq (.seq (.seq (.seq (.stmt (.alloc .phys { lo := (.lit 0), hi := (.lit 1) })) (.stmt (.prepPlus { lo := (.lit 0), hi := (.lit 1) }))) (.stmt (.alloc .phys { lo := (.lit 1), hi := (.lit 7) }))) (.seq (.seq (.seq (.seq (.stmt (.mergeOp [{ lfam := "LogicData", patch := (.add (.var "rv_database") (.var "wire")), logical := (.lit 0), lkind := .z, boundDepth := 0 }] (some { mty := "merged1", mname := "LogicDataMerged0", manc := { lo := (.lit 0), hi := (.lit 1) }, mcheckAnc := { lo := (.lit 1), hi := (.lit 7) }, mout := { lo := (.lit 0), hi := (.lit 6) }, mcommuting := true }))) (.stmt (.extract (.lit 3) (some { eblk := { fam := "LogicDataMerged0", blk := (.lit 0), log := (.lit 0) }, edst := { lo := (.lit 0), hi := (.lit 24) }, eblocks := 1, eanc := (some { lo := (.lit 7), hi := (.lit 31) }), eparents := (some [{ lfam := "LogicData", patch := (.add (.var "rv_database") (.var "wire")), logical := (.lit 0), lkind := .z, boundDepth := 0 }]) })))) (.stmt (.decode (.lit 3) (some (.cSyn, { lo := (.lit 0), hi := (.lit 24) }))))) (.stmt (.decode (.lit 3) (some (.cRec, { lo := (.lit 0), hi := (.lit 6) }))))) (.stmt (.split (some { sblk := "LogicDataMerged0", yields := [{ lfam := "LogicData", patch := (.add (.var "rv_database") (.var "wire")), logical := (.lit 0), lkind := .z, boundDepth := 0 }] }))))) (.stmt (.condFrame [(.bits .cRec { lo := (.lit 4), hi := (.lit 6) } 0)] [{ lfam := "LogicData", patch := (.add (.var "rv_database") (.var "wire")), logical := (.lit 0), lkind := .x, boundDepth := 0 }]))), gtotals := { tBits := (.lit 24), tAnc := (.lit 31), tQubits := (.lit 1) } }], progFormals := [(.fam "Surface" (.mul (.var "n") (.var "m")) "LogicData"), (.fam "Surface" (.lit 0) "LogicalAncilla")], progQ := (some (.mul (.var "n") (.var "m"))), progC := (some (.add (.mul (.var "n") (.var "m")) (.add (.mul (.var "n") (.mul (.var "m") (.lit 24))) (.mul (.var "n") (.mul (.var "m") (.lit 6)))))), progAnc := (some (.mul (.var "n") (.mul (.var "m") (.lit 31)))), body := (.forRange "i" (.lit 0) (.var "n") (.forRange "j" (.lit 0) (.var "m") (.call "resetWire" [(.add (.mul (.var "m") (.var "i")) (.var "j")), (.add (.mul (.var "m") (.var "i")) (.var "j")), (.lit 0), (.lit 0), (.lit 0), (.lit 0), (.lit 0), (.var "LogicData"), (.var "LogicalAncilla")]))), ftotals := { tBits := (.add (.mul (.var "n") (.mul (.var "m") (.lit 24))) (.mul (.var "n") (.mul (.var "m") (.lit 6)))), tAnc := (.mul (.var "n") (.mul (.var "m") (.lit 31))), tQubits := (.lit 1) } }

def sourceText : Option String :=
  none

def qecText : String :=
  "params  n, m\n\ncodes:\n  Surface [[9,1,3]]:\n    stab    X[1]X[2]\n    stab    X[0]X[1]X[3]X[4]\n    stab    X[4]X[5]X[7]X[8]\n    stab    X[6]X[7]\n    stab    Z[0]Z[3]\n    stab    Z[1]Z[2]Z[4]Z[5]\n    stab    Z[3]Z[4]Z[6]Z[7]\n    stab    Z[5]Z[8]\n    logX[0] X[0]X[3]X[6]\n    logZ[0] Z[0]Z[1]Z[2]\n  merged1 = canonical_product base=Surface factors=1 requires=commuting_factors(P) blocks=distinct(family,block) n=sum(n)+1 k=sum(k)-rank(P_mod_base_checks) distance=unclaimed ancillas=1 checks=(base_checks,P*X[a],X[a]) check_signs=decoded_outcomes check_scope=(P*X[a],X[a]) check_prepare=|+> check_read=X split=Z\n\ngadget resetWire[LogicData: 1, c: 24, ancilla: 31](wire, record, rv_database, rv_ancillabase, rv_logicalancillabase, rv_synbase, rv_recbase, Surface[n*m] LogicData, Surface[0] LogicalAncilla):\n  alloc ancilla[0,1)\n  prepare |+> -> ancilla[0,1)\n  alloc ancilla[1,7)\n  merged1 LogicDataMerged0 = merge Z[LogicData[rv_database + wire][0]] with ancilla[0,1) checks ancilla[1,7) -> c[0,6) commuting=proved\n  extract LogicDataMerged0[0][0] rounds=3 using ancilla[7,31) -> syndrome[0,24)\n  decode rounds=3 syndrome[0,24)\n  decode rounds=3 c[0,6)\n  Z[LogicData[rv_database + wire][0]] = split LogicDataMerged0\n  frame on c[4,6) X[LogicData[rv_database + wire][0]]\n\nprogram[LogicData: n*m, c: n*m + n*(m*24) + n*(m*6), ancilla: n*(m*31)] (Surface[n*m] LogicData, Surface[0] LogicalAncilla):\n  for 0 <= i < n:\n    for 0 <= j < m:\n      resetWire(m*i + j, m*i + j, 0, 0, 0, 0, 0, LogicData, LogicalAncilla)\n\nresource { merges: 1, extracts: 1, decodes: 2, allocs: 2, magic: 0, frames: 1, ppmrots: 0, log_meas: 0, calls: 1, loops: 2, guards: 0, preps: 0 }\n"

end FormalRV.CompilerExportTests.ReusedNestedCallBases

namespace FormalRV.CompilerExportTests.ReusedNestedCallBases

open FormalRV.QParamQEC.Syntax
open FormalRV.QParamPPM
open FormalRV.Compile.TranslationValidation

private def firstMeasurement : QParamPPMAST → List PFactorS
  | .meas q _ => [⟨q, .z, .q⟩]
  | .measP fs _ => fs
  | .app a b => match firstMeasurement a with
      | [] => firstMeasurement b
      | fs => fs
  | _ => []

private def checkLocal (src : QParamPPMAST) (prog : Prog) (e : Environment) : Bool :=
  match target.codes with
  | [] => false
  | code :: _ => checkMeasurement code target.mergedDecls e (firstMeasurement src)
      (prog.spine.take 8 |>.foldr Prog.seq .skip)

private def checkBodyLocal (offset : Nat := 0) (e : Environment := {}) : Bool :=
  match source.progBody with
  | none => false
  | some src => checkLocal src (target.body.spine.drop offset |>.foldr Prog.seq .skip) e

private def checkOutcomeSelector : Bool :=
  match readPrefix target.body.spine with
  | some (p, [.stmt (.condFrame [s] _)]) => p.checkSelector {} s
  | _ => false

private def checkSecondWithHistory : Bool :=
  match target.codes, readPrefix target.body.spine with
  | code :: _, some (first, rest) =>
    match readPrefix rest with
    | some (second, _) =>
      let e : Environment := {
        usedAncilla := [first.allocatedData.at {}, first.allocatedChecks.at {}] ++
          first.extraction.eanc.toList.map (fun b ↦ b.at {})
        usedRecord := [first.merged.mout.at {}]
        usedSyndrome := [first.extraction.edst.at {}] }
      second.check code target.mergedDecls e
    | _ => false
  | _, _ => false

-- Serialization coverage only: the current local measurement checker does not certify this change.

theorem complete_traversal_check :
  FormalRV.Compile.ValidationTraversal.checkFile source target { vars := [("n", 2), ("m", 2)] } = false := by decide
#verify_clean complete_traversal_check



end FormalRV.CompilerExportTests.ReusedNestedCallBases


/-!
# Compiler artifact `FormalRV.CompilerExportTests.WrongAddressedBlock`

Generated from the actual OCaml source and target ASTs.
No compilation rule is replayed here, and loops and calls are not expanded.
The exporter, the source parser and the association of raw text with tree are trusted
boundaries.
-/

namespace FormalRV.CompilerExportTests.WrongAddressedBlock

def source : FormalRV.QParamQEC.Syntax.SourceFile :=
  { params := [], gadgets := [], progQubits := (some (.lit 3)), progBits := (some (.lit 8)), progBody := (some (.app (.measP [{ qubit := (.lit 0), kind := .y, reg := .q }, { qubit := (.lit 1), kind := .z, reg := .q }] { idx := (.lit 0), reg := .c }) (.cond { idx := (.lit 0), reg := .c } (.frameP [{ qubit := (.lit 1), kind := .x, reg := .q }])))), codeDecl := (some ("steane", 3)), witnessDecl := none, codes := [] }

def target : FormalRV.QParamQEC.Syntax.File :=
  { params := [], witness := [], codes := [{ name := "Steane", n := 7, k := 1, d := 3, stabs := [(.uniform .x [3, 4, 5, 6]), (.uniform .x [1, 2, 5, 6]), (.uniform .x [0, 2, 4, 6]), (.uniform .z [3, 4, 5, 6]), (.uniform .z [1, 2, 5, 6]), (.uniform .z [0, 2, 4, 6])], logX := [(.uniform .x [0, 1, 2])], logZ := [(.uniform .z [0, 1, 2])] }], mergedDecls := [("merged2", "Steane", 2)], gadgets := [], progFormals := [(.fam "Steane" (.lit 3) "LogicData"), (.fam "Steane" (.lit 0) "LogicalAncilla")], progQ := (some (.lit 3)), progC := (some (.lit 36)), progAnc := (some (.lit 43)), body := (.seq (.seq (.seq (.seq (.stmt (.alloc .phys { lo := (.lit 0), hi := (.lit 1) })) (.stmt (.prepPlus { lo := (.lit 0), hi := (.lit 1) }))) (.stmt (.alloc .phys { lo := (.lit 1), hi := (.lit 7) }))) (.seq (.seq (.seq (.seq (.stmt (.mergeOp [{ lfam := "LogicData", patch := (.lit 1), logical := (.lit 0), lkind := .y, boundDepth := 0 }, { lfam := "LogicData", patch := (.lit 0), logical := (.lit 0), lkind := .z, boundDepth := 0 }] (some { mty := "merged2", mname := "LogicDataMerged0", manc := { lo := (.lit 0), hi := (.lit 1) }, mcheckAnc := { lo := (.lit 1), hi := (.lit 7) }, mout := { lo := (.lit 0), hi := (.lit 6) }, mcommuting := true }))) (.stmt (.extract (.lit 3) (some { eblk := { fam := "LogicDataMerged0", blk := (.lit 0), log := (.lit 0) }, edst := { lo := (.lit 0), hi := (.lit 36) }, eblocks := 2, eanc := (some { lo := (.lit 7), hi := (.lit 43) }), eparents := (some [{ lfam := "LogicData", patch := (.lit 1), logical := (.lit 0), lkind := .y, boundDepth := 0 }, { lfam := "LogicData", patch := (.lit 0), logical := (.lit 0), lkind := .z, boundDepth := 0 }]) })))) (.stmt (.decode (.lit 3) (some (.cSyn, { lo := (.lit 0), hi := (.lit 36) }))))) (.stmt (.decode (.lit 3) (some (.cRec, { lo := (.lit 0), hi := (.lit 6) }))))) (.stmt (.split (some { sblk := "LogicDataMerged0", yields := [{ lfam := "LogicData", patch := (.lit 1), logical := (.lit 0), lkind := .y, boundDepth := 0 }, { lfam := "LogicData", patch := (.lit 0), logical := (.lit 0), lkind := .z, boundDepth := 0 }] }))))) (.stmt (.condFrame [(.bits .cRec { lo := (.lit 4), hi := (.lit 6) } 0)] [{ lfam := "LogicData", patch := (.lit 1), logical := (.lit 0), lkind := .x, boundDepth := 0 }]))), ftotals := { tBits := (.lit 36), tAnc := (.lit 43), tQubits := (.lit 2) } }

def sourceText : Option String :=
  none

def qecText : String :=
  "\ncodes:\n  Steane [[7,1,3]]:\n    stab    X[3]X[4]X[5]X[6]\n    stab    X[1]X[2]X[5]X[6]\n    stab    X[0]X[2]X[4]X[6]\n    stab    Z[3]Z[4]Z[5]Z[6]\n    stab    Z[1]Z[2]Z[5]Z[6]\n    stab    Z[0]Z[2]Z[4]Z[6]\n    logX[0] X[0]X[1]X[2]\n    logZ[0] Z[0]Z[1]Z[2]\n  merged2 = canonical_product base=Steane factors=2 requires=commuting_factors(P) blocks=distinct(family,block) n=sum(n)+1 k=sum(k)-rank(P_mod_base_checks) distance=unclaimed ancillas=1 checks=(base_checks,P*X[a],X[a]) check_signs=decoded_outcomes check_scope=(P*X[a],X[a]) check_prepare=|+> check_read=X split=Z\n\nprogram[LogicData: 3, c: 36, ancilla: 43] (Steane[3] LogicData, Steane[0] LogicalAncilla):\n  alloc ancilla[0,1)\n  prepare |+> -> ancilla[0,1)\n  alloc ancilla[1,7)\n  merged2 LogicDataMerged0 = merge Y[LogicData[1][0]] Z[LogicData[0][0]] with ancilla[0,1) checks ancilla[1,7) -> c[0,6) commuting=proved\n  extract LogicDataMerged0[0][0] rounds=3 using ancilla[7,43) -> syndrome[0,36)\n  decode rounds=3 syndrome[0,36)\n  decode rounds=3 c[0,6)\n  Y[LogicData[1][0]] Z[LogicData[0][0]] = split LogicDataMerged0\n  frame on c[4,6) X[LogicData[1][0]]\n\nresource { merges: 1, extracts: 1, decodes: 2, allocs: 2, magic: 0, frames: 1, ppmrots: 0, log_meas: 0, calls: 0, loops: 0, guards: 0, preps: 0 }\n"

end FormalRV.CompilerExportTests.WrongAddressedBlock

namespace FormalRV.CompilerExportTests.WrongAddressedBlock

open FormalRV.QParamQEC.Syntax
open FormalRV.QParamPPM
open FormalRV.Compile.TranslationValidation

private def firstMeasurement : QParamPPMAST → List PFactorS
  | .meas q _ => [⟨q, .z, .q⟩]
  | .measP fs _ => fs
  | .app a b => match firstMeasurement a with
      | [] => firstMeasurement b
      | fs => fs
  | _ => []

private def checkLocal (src : QParamPPMAST) (prog : Prog) (e : Environment) : Bool :=
  match target.codes with
  | [] => false
  | code :: _ => checkMeasurement code target.mergedDecls e (firstMeasurement src)
      (prog.spine.take 8 |>.foldr Prog.seq .skip)

private def checkBodyLocal (offset : Nat := 0) (e : Environment := {}) : Bool :=
  match source.progBody with
  | none => false
  | some src => checkLocal src (target.body.spine.drop offset |>.foldr Prog.seq .skip) e

private def checkOutcomeSelector : Bool :=
  match readPrefix target.body.spine with
  | some (p, [.stmt (.condFrame [s] _)]) => p.checkSelector {} s
  | _ => false

private def checkSecondWithHistory : Bool :=
  match target.codes, readPrefix target.body.spine with
  | code :: _, some (first, rest) =>
    match readPrefix rest with
    | some (second, _) =>
      let e : Environment := {
        usedAncilla := [first.allocatedData.at {}, first.allocatedChecks.at {}] ++
          first.extraction.eanc.toList.map (fun b ↦ b.at {})
        usedRecord := [first.merged.mout.at {}]
        usedSyndrome := [first.extraction.edst.at {}] }
      second.check code target.mergedDecls e
    | _ => false
  | _, _ => false

theorem local_check : checkBodyLocal = false := by decide
#verify_clean local_check
theorem local_address_shape_still_valid :
  (match target.codes, readPrefix target.body.spine with
   | code :: _, some (p, _) => p.check code target.mergedDecls {}
   | _, _ => false) = true := by decide
#verify_clean local_address_shape_still_valid

theorem complete_traversal_check :
  FormalRV.Compile.ValidationTraversal.checkFile source target {} = false := by decide
#verify_clean complete_traversal_check



end FormalRV.CompilerExportTests.WrongAddressedBlock


/-!
# Compiler artifact `FormalRV.CompilerExportTests.WrongAddressFamily`

Generated from the actual OCaml source and target ASTs.
No compilation rule is replayed here, and loops and calls are not expanded.
The exporter, the source parser and the association of raw text with tree are trusted
boundaries.
-/

namespace FormalRV.CompilerExportTests.WrongAddressFamily

def source : FormalRV.QParamQEC.Syntax.SourceFile :=
  { params := [], gadgets := [], progQubits := (some (.lit 3)), progBits := (some (.lit 8)), progBody := (some (.app (.measP [{ qubit := (.lit 0), kind := .y, reg := .q }, { qubit := (.lit 1), kind := .z, reg := .q }] { idx := (.lit 0), reg := .c }) (.cond { idx := (.lit 0), reg := .c } (.frameP [{ qubit := (.lit 1), kind := .x, reg := .q }])))), codeDecl := (some ("steane", 3)), witnessDecl := none, codes := [] }

def target : FormalRV.QParamQEC.Syntax.File :=
  { params := [], witness := [], codes := [{ name := "Steane", n := 7, k := 1, d := 3, stabs := [(.uniform .x [3, 4, 5, 6]), (.uniform .x [1, 2, 5, 6]), (.uniform .x [0, 2, 4, 6]), (.uniform .z [3, 4, 5, 6]), (.uniform .z [1, 2, 5, 6]), (.uniform .z [0, 2, 4, 6])], logX := [(.uniform .x [0, 1, 2])], logZ := [(.uniform .z [0, 1, 2])] }], mergedDecls := [("merged2", "Steane", 2)], gadgets := [], progFormals := [(.fam "Steane" (.lit 3) "LogicData"), (.fam "Steane" (.lit 0) "LogicalAncilla")], progQ := (some (.lit 3)), progC := (some (.lit 36)), progAnc := (some (.lit 43)), body := (.seq (.seq (.seq (.seq (.stmt (.alloc .phys { lo := (.lit 0), hi := (.lit 1) })) (.stmt (.prepPlus { lo := (.lit 0), hi := (.lit 1) }))) (.stmt (.alloc .phys { lo := (.lit 1), hi := (.lit 7) }))) (.seq (.seq (.seq (.seq (.stmt (.mergeOp [{ lfam := "UnrelatedData", patch := (.lit 0), logical := (.lit 0), lkind := .y, boundDepth := 0 }, { lfam := "UnrelatedData", patch := (.lit 1), logical := (.lit 0), lkind := .z, boundDepth := 0 }] (some { mty := "merged2", mname := "LogicDataMerged0", manc := { lo := (.lit 0), hi := (.lit 1) }, mcheckAnc := { lo := (.lit 1), hi := (.lit 7) }, mout := { lo := (.lit 0), hi := (.lit 6) }, mcommuting := true }))) (.stmt (.extract (.lit 3) (some { eblk := { fam := "LogicDataMerged0", blk := (.lit 0), log := (.lit 0) }, edst := { lo := (.lit 0), hi := (.lit 36) }, eblocks := 2, eanc := (some { lo := (.lit 7), hi := (.lit 43) }), eparents := (some [{ lfam := "UnrelatedData", patch := (.lit 0), logical := (.lit 0), lkind := .y, boundDepth := 0 }, { lfam := "UnrelatedData", patch := (.lit 1), logical := (.lit 0), lkind := .z, boundDepth := 0 }]) })))) (.stmt (.decode (.lit 3) (some (.cSyn, { lo := (.lit 0), hi := (.lit 36) }))))) (.stmt (.decode (.lit 3) (some (.cRec, { lo := (.lit 0), hi := (.lit 6) }))))) (.stmt (.split (some { sblk := "LogicDataMerged0", yields := [{ lfam := "UnrelatedData", patch := (.lit 0), logical := (.lit 0), lkind := .y, boundDepth := 0 }, { lfam := "UnrelatedData", patch := (.lit 1), logical := (.lit 0), lkind := .z, boundDepth := 0 }] }))))) (.stmt (.condFrame [(.bits .cRec { lo := (.lit 4), hi := (.lit 6) } 0)] [{ lfam := "LogicData", patch := (.lit 1), logical := (.lit 0), lkind := .x, boundDepth := 0 }]))), ftotals := { tBits := (.lit 36), tAnc := (.lit 43), tQubits := (.lit 2) } }

def sourceText : Option String :=
  none

def qecText : String :=
  "\ncodes:\n  Steane [[7,1,3]]:\n    stab    X[3]X[4]X[5]X[6]\n    stab    X[1]X[2]X[5]X[6]\n    stab    X[0]X[2]X[4]X[6]\n    stab    Z[3]Z[4]Z[5]Z[6]\n    stab    Z[1]Z[2]Z[5]Z[6]\n    stab    Z[0]Z[2]Z[4]Z[6]\n    logX[0] X[0]X[1]X[2]\n    logZ[0] Z[0]Z[1]Z[2]\n  merged2 = canonical_product base=Steane factors=2 requires=commuting_factors(P) blocks=distinct(family,block) n=sum(n)+1 k=sum(k)-rank(P_mod_base_checks) distance=unclaimed ancillas=1 checks=(base_checks,P*X[a],X[a]) check_signs=decoded_outcomes check_scope=(P*X[a],X[a]) check_prepare=|+> check_read=X split=Z\n\nprogram[LogicData: 3, c: 36, ancilla: 43] (Steane[3] LogicData, Steane[0] LogicalAncilla):\n  alloc ancilla[0,1)\n  prepare |+> -> ancilla[0,1)\n  alloc ancilla[1,7)\n  merged2 LogicDataMerged0 = merge Y[UnrelatedData[0][0]] Z[UnrelatedData[1][0]] with ancilla[0,1) checks ancilla[1,7) -> c[0,6) commuting=proved\n  extract LogicDataMerged0[0][0] rounds=3 using ancilla[7,43) -> syndrome[0,36)\n  decode rounds=3 syndrome[0,36)\n  decode rounds=3 c[0,6)\n  Y[UnrelatedData[0][0]] Z[UnrelatedData[1][0]] = split LogicDataMerged0\n  frame on c[4,6) X[LogicData[1][0]]\n\nresource { merges: 1, extracts: 1, decodes: 2, allocs: 2, magic: 0, frames: 1, ppmrots: 0, log_meas: 0, calls: 0, loops: 0, guards: 0, preps: 0 }\n"

end FormalRV.CompilerExportTests.WrongAddressFamily

namespace FormalRV.CompilerExportTests.WrongAddressFamily

open FormalRV.QParamQEC.Syntax
open FormalRV.QParamPPM
open FormalRV.Compile.TranslationValidation

private def firstMeasurement : QParamPPMAST → List PFactorS
  | .meas q _ => [⟨q, .z, .q⟩]
  | .measP fs _ => fs
  | .app a b => match firstMeasurement a with
      | [] => firstMeasurement b
      | fs => fs
  | _ => []

private def checkLocal (src : QParamPPMAST) (prog : Prog) (e : Environment) : Bool :=
  match target.codes with
  | [] => false
  | code :: _ => checkMeasurement code target.mergedDecls e (firstMeasurement src)
      (prog.spine.take 8 |>.foldr Prog.seq .skip)

private def checkBodyLocal (offset : Nat := 0) (e : Environment := {}) : Bool :=
  match source.progBody with
  | none => false
  | some src => checkLocal src (target.body.spine.drop offset |>.foldr Prog.seq .skip) e

private def checkOutcomeSelector : Bool :=
  match readPrefix target.body.spine with
  | some (p, [.stmt (.condFrame [s] _)]) => p.checkSelector {} s
  | _ => false

private def checkSecondWithHistory : Bool :=
  match target.codes, readPrefix target.body.spine with
  | code :: _, some (first, rest) =>
    match readPrefix rest with
    | some (second, _) =>
      let e : Environment := {
        usedAncilla := [first.allocatedData.at {}, first.allocatedChecks.at {}] ++
          first.extraction.eanc.toList.map (fun b ↦ b.at {})
        usedRecord := [first.merged.mout.at {}]
        usedSyndrome := [first.extraction.edst.at {}] }
      second.check code target.mergedDecls e
    | _ => false
  | _, _ => false

theorem local_check : checkBodyLocal = false := by decide
#verify_clean local_check

theorem complete_traversal_check :
  FormalRV.Compile.ValidationTraversal.checkFile source target {} = false := by decide
#verify_clean complete_traversal_check



end FormalRV.CompilerExportTests.WrongAddressFamily


/-!
# Compiler artifact `FormalRV.CompilerExportTests.WrongAddressLogical`

Generated from the actual OCaml source and target ASTs.
No compilation rule is replayed here, and loops and calls are not expanded.
The exporter, the source parser and the association of raw text with tree are trusted
boundaries.
-/

namespace FormalRV.CompilerExportTests.WrongAddressLogical

def source : FormalRV.QParamQEC.Syntax.SourceFile :=
  { params := [], gadgets := [], progQubits := (some (.lit 3)), progBits := (some (.lit 8)), progBody := (some (.app (.measP [{ qubit := (.lit 0), kind := .x, reg := .q }, { qubit := (.lit 1), kind := .y, reg := .q }, { qubit := (.lit 2), kind := .z, reg := .q }] { idx := (.lit 0), reg := .c }) (.cond { idx := (.lit 0), reg := .c } (.frameP [{ qubit := (.lit 2), kind := .x, reg := .q }])))), codeDecl := (some ("lp2", 3)), witnessDecl := none, codes := [] }

def target : FormalRV.QParamQEC.Syntax.File :=
  { params := [], witness := [], codes := [{ name := "LP2", n := 6, k := 2, d := 2, stabs := [(.uniform .x [0, 1, 2, 3]), (.uniform .x [2, 3, 4, 5]), (.uniform .z [0, 1, 2, 3]), (.uniform .z [2, 3, 4, 5])], logX := [(.uniform .x [0, 1]), (.uniform .x [1, 2, 4])], logZ := [(.uniform .z [0, 2, 4]), (.uniform .z [0, 1])] }], mergedDecls := [("merged3", "LP2", 3)], gadgets := [], progFormals := [(.fam "LP2" (.lit 2) "LogicData"), (.fam "LP2" (.lit 0) "LogicalAncilla")], progQ := (some (.lit 2)), progC := (some (.lit 16)), progAnc := (some (.lit 21)), body := (.seq (.seq (.seq (.seq (.stmt (.alloc .phys { lo := (.lit 0), hi := (.lit 1) })) (.stmt (.prepPlus { lo := (.lit 0), hi := (.lit 1) }))) (.stmt (.alloc .phys { lo := (.lit 1), hi := (.lit 5) }))) (.seq (.seq (.seq (.seq (.stmt (.mergeOp [{ lfam := "LogicData", patch := (.lit 0), logical := (.lit 1), lkind := .x, boundDepth := 0 }, { lfam := "LogicData", patch := (.lit 0), logical := (.lit 0), lkind := .y, boundDepth := 0 }, { lfam := "LogicData", patch := (.lit 1), logical := (.lit 1), lkind := .z, boundDepth := 0 }] (some { mty := "merged3", mname := "LogicDataMerged0", manc := { lo := (.lit 0), hi := (.lit 1) }, mcheckAnc := { lo := (.lit 1), hi := (.lit 5) }, mout := { lo := (.lit 0), hi := (.lit 4) }, mcommuting := true }))) (.stmt (.extract (.lit 2) (some { eblk := { fam := "LogicDataMerged0", blk := (.lit 0), log := (.lit 0) }, edst := { lo := (.lit 0), hi := (.lit 16) }, eblocks := 3, eanc := (some { lo := (.lit 5), hi := (.lit 21) }), eparents := (some [{ lfam := "LogicData", patch := (.lit 0), logical := (.lit 1), lkind := .x, boundDepth := 0 }, { lfam := "LogicData", patch := (.lit 0), logical := (.lit 0), lkind := .y, boundDepth := 0 }, { lfam := "LogicData", patch := (.lit 1), logical := (.lit 1), lkind := .z, boundDepth := 0 }]) })))) (.stmt (.decode (.lit 2) (some (.cSyn, { lo := (.lit 0), hi := (.lit 16) }))))) (.stmt (.decode (.lit 2) (some (.cRec, { lo := (.lit 0), hi := (.lit 4) }))))) (.stmt (.split (some { sblk := "LogicDataMerged0", yields := [{ lfam := "LogicData", patch := (.lit 0), logical := (.lit 1), lkind := .x, boundDepth := 0 }, { lfam := "LogicData", patch := (.lit 0), logical := (.lit 0), lkind := .y, boundDepth := 0 }, { lfam := "LogicData", patch := (.lit 1), logical := (.lit 1), lkind := .z, boundDepth := 0 }] }))))) (.stmt (.condFrame [(.bits .cRec { lo := (.lit 2), hi := (.lit 4) } 0)] [{ lfam := "LogicData", patch := (.lit 1), logical := (.lit 0), lkind := .x, boundDepth := 0 }]))), ftotals := { tBits := (.lit 16), tAnc := (.lit 21), tQubits := (.lit 2) } }

def sourceText : Option String :=
  none

def qecText : String :=
  "\ncodes:\n  LP2 [[6,2,2]]:\n    stab    X[0]X[1]X[2]X[3]\n    stab    X[2]X[3]X[4]X[5]\n    stab    Z[0]Z[1]Z[2]Z[3]\n    stab    Z[2]Z[3]Z[4]Z[5]\n    logX[0] X[0]X[1]\n    logX[1] X[1]X[2]X[4]\n    logZ[0] Z[0]Z[2]Z[4]\n    logZ[1] Z[0]Z[1]\n  merged3 = canonical_product base=LP2 factors=3 requires=commuting_factors(P) blocks=distinct(family,block) n=sum(n)+1 k=sum(k)-rank(P_mod_base_checks) distance=unclaimed ancillas=1 checks=(base_checks,P*X[a],X[a]) check_signs=decoded_outcomes check_scope=(P*X[a],X[a]) check_prepare=|+> check_read=X split=Z\n\nprogram[LogicData: 2, c: 16, ancilla: 21] (LP2[2] LogicData, LP2[0] LogicalAncilla):\n  alloc ancilla[0,1)\n  prepare |+> -> ancilla[0,1)\n  alloc ancilla[1,5)\n  merged3 LogicDataMerged0 = merge X[LogicData[0][1]] Y[LogicData[0][0]] Z[LogicData[1][1]] with ancilla[0,1) checks ancilla[1,5) -> c[0,4) commuting=proved\n  extract LogicDataMerged0[0][0] rounds=2 using ancilla[5,21) -> syndrome[0,16)\n  decode rounds=2 syndrome[0,16)\n  decode rounds=2 c[0,4)\n  X[LogicData[0][1]] Y[LogicData[0][0]] Z[LogicData[1][1]] = split LogicDataMerged0\n  frame on c[2,4) X[LogicData[1][0]]\n\nresource { merges: 1, extracts: 1, decodes: 2, allocs: 2, magic: 0, frames: 1, ppmrots: 0, log_meas: 0, calls: 0, loops: 0, guards: 0, preps: 0 }\n"

end FormalRV.CompilerExportTests.WrongAddressLogical

namespace FormalRV.CompilerExportTests.WrongAddressLogical

open FormalRV.QParamQEC.Syntax
open FormalRV.QParamPPM
open FormalRV.Compile.TranslationValidation

private def firstMeasurement : QParamPPMAST → List PFactorS
  | .meas q _ => [⟨q, .z, .q⟩]
  | .measP fs _ => fs
  | .app a b => match firstMeasurement a with
      | [] => firstMeasurement b
      | fs => fs
  | _ => []

private def checkLocal (src : QParamPPMAST) (prog : Prog) (e : Environment) : Bool :=
  match target.codes with
  | [] => false
  | code :: _ => checkMeasurement code target.mergedDecls e (firstMeasurement src)
      (prog.spine.take 8 |>.foldr Prog.seq .skip)

private def checkBodyLocal (offset : Nat := 0) (e : Environment := {}) : Bool :=
  match source.progBody with
  | none => false
  | some src => checkLocal src (target.body.spine.drop offset |>.foldr Prog.seq .skip) e

private def checkOutcomeSelector : Bool :=
  match readPrefix target.body.spine with
  | some (p, [.stmt (.condFrame [s] _)]) => p.checkSelector {} s
  | _ => false

private def checkSecondWithHistory : Bool :=
  match target.codes, readPrefix target.body.spine with
  | code :: _, some (first, rest) =>
    match readPrefix rest with
    | some (second, _) =>
      let e : Environment := {
        usedAncilla := [first.allocatedData.at {}, first.allocatedChecks.at {}] ++
          first.extraction.eanc.toList.map (fun b ↦ b.at {})
        usedRecord := [first.merged.mout.at {}]
        usedSyndrome := [first.extraction.edst.at {}] }
      second.check code target.mergedDecls e
    | _ => false
  | _, _ => false

theorem local_check : checkBodyLocal = false := by decide
#verify_clean local_check
theorem local_address_shape_still_valid :
  (match target.codes, readPrefix target.body.spine with
   | code :: _, some (p, _) => p.check code target.mergedDecls {}
   | _, _ => false) = true := by decide
#verify_clean local_address_shape_still_valid

theorem complete_traversal_check :
  FormalRV.Compile.ValidationTraversal.checkFile source target {} = false := by decide
#verify_clean complete_traversal_check



end FormalRV.CompilerExportTests.WrongAddressLogical


/-!
# Compiler artifact `FormalRV.CompilerExportTests.WrongMagicDestination`

Generated from the actual OCaml source and target ASTs.
No compilation rule is replayed here, and loops and calls are not expanded.
The exporter, the source parser and the association of raw text with tree are trusted
boundaries.
-/

namespace FormalRV.CompilerExportTests.WrongMagicDestination

def source : FormalRV.QParamQEC.Syntax.SourceFile :=
  { params := [], gadgets := [], progQubits := (some (.lit 3)), progBits := (some (.lit 8)), progBody := (some (.app (.prepMagic .tState (.lit 7)) (.app (.measP [{ qubit := (.lit 0), kind := .z, reg := .q }, { qubit := (.lit 7), kind := .z, reg := .anc }] { idx := (.lit 0), reg := .c }) (.cond { idx := (.lit 0), reg := .c } (.frameP [{ qubit := (.lit 0), kind := .x, reg := .q }]))))), codeDecl := (some ("surface", 3)), witnessDecl := none, codes := [] }

def target : FormalRV.QParamQEC.Syntax.File :=
  { params := [], witness := [], codes := [{ name := "Surface", n := 9, k := 1, d := 3, stabs := [(.uniform .x [1, 2]), (.uniform .x [0, 1, 3, 4]), (.uniform .x [4, 5, 7, 8]), (.uniform .x [6, 7]), (.uniform .z [0, 3]), (.uniform .z [1, 2, 4, 5]), (.uniform .z [3, 4, 6, 7]), (.uniform .z [5, 8])], logX := [(.uniform .x [0, 3, 6])], logZ := [(.uniform .z [0, 1, 2])] }], mergedDecls := [("merged2", "Surface", 2)], gadgets := [], progFormals := [(.fam "Surface" (.lit 3) "LogicData"), (.fam "Surface" (.lit 1) "LogicalAncilla")], progQ := (some (.lit 3)), progC := (some (.lit 48)), progAnc := (some (.lit 55)), body := (.seq (.seq (.stmt (.alloc .logical { lo := (.lit 0), hi := (.lit 1) })) (.stmt (.magic .tState (.lit 1) (some { lo := (.add (.lit 0) (.lit 1)), hi := (.add (.lit 1) (.lit 1)) })))) (.seq (.seq (.seq (.seq (.stmt (.alloc .phys { lo := (.lit 0), hi := (.lit 1) })) (.stmt (.prepPlus { lo := (.lit 0), hi := (.lit 1) }))) (.stmt (.alloc .phys { lo := (.lit 1), hi := (.lit 7) }))) (.seq (.seq (.seq (.seq (.stmt (.mergeOp [{ lfam := "LogicData", patch := (.lit 0), logical := (.lit 0), lkind := .z, boundDepth := 0 }, { lfam := "LogicalAncilla", patch := (.lit 0), logical := (.lit 0), lkind := .z, boundDepth := 0 }] (some { mty := "merged2", mname := "LogicDataMerged0", manc := { lo := (.lit 0), hi := (.lit 1) }, mcheckAnc := { lo := (.lit 1), hi := (.lit 7) }, mout := { lo := (.lit 0), hi := (.lit 6) }, mcommuting := true }))) (.stmt (.extract (.lit 3) (some { eblk := { fam := "LogicDataMerged0", blk := (.lit 0), log := (.lit 0) }, edst := { lo := (.lit 0), hi := (.lit 48) }, eblocks := 2, eanc := (some { lo := (.lit 7), hi := (.lit 55) }), eparents := (some [{ lfam := "LogicData", patch := (.lit 0), logical := (.lit 0), lkind := .z, boundDepth := 0 }, { lfam := "LogicalAncilla", patch := (.lit 0), logical := (.lit 0), lkind := .z, boundDepth := 0 }]) })))) (.stmt (.decode (.lit 3) (some (.cSyn, { lo := (.lit 0), hi := (.lit 48) }))))) (.stmt (.decode (.lit 3) (some (.cRec, { lo := (.lit 0), hi := (.lit 6) }))))) (.stmt (.split (some { sblk := "LogicDataMerged0", yields := [{ lfam := "LogicData", patch := (.lit 0), logical := (.lit 0), lkind := .z, boundDepth := 0 }, { lfam := "LogicalAncilla", patch := (.lit 0), logical := (.lit 0), lkind := .z, boundDepth := 0 }] }))))) (.stmt (.condFrame [(.bits .cRec { lo := (.lit 4), hi := (.lit 6) } 0)] [{ lfam := "LogicData", patch := (.lit 0), logical := (.lit 0), lkind := .x, boundDepth := 0 }])))), ftotals := { tBits := (.lit 48), tAnc := (.lit 55), tQubits := (.lit 2) } }

def sourceText : Option String :=
  none

def qecText : String :=
  "\ncodes:\n  Surface [[9,1,3]]:\n    stab    X[1]X[2]\n    stab    X[0]X[1]X[3]X[4]\n    stab    X[4]X[5]X[7]X[8]\n    stab    X[6]X[7]\n    stab    Z[0]Z[3]\n    stab    Z[1]Z[2]Z[4]Z[5]\n    stab    Z[3]Z[4]Z[6]Z[7]\n    stab    Z[5]Z[8]\n    logX[0] X[0]X[3]X[6]\n    logZ[0] Z[0]Z[1]Z[2]\n  merged2 = canonical_product base=Surface factors=2 requires=commuting_factors(P) blocks=distinct(family,block) n=sum(n)+1 k=sum(k)-rank(P_mod_base_checks) distance=unclaimed ancillas=1 checks=(base_checks,P*X[a],X[a]) check_signs=decoded_outcomes check_scope=(P*X[a],X[a]) check_prepare=|+> check_read=X split=Z\n\nprogram[LogicData: 3, c: 48, ancilla: 55] (Surface[3] LogicData, Surface[1] LogicalAncilla):\n  alloc LogicalAncilla[0,1)\n  1 magic |T> -> LogicalAncilla[1,2)\n  alloc ancilla[0,1)\n  prepare |+> -> ancilla[0,1)\n  alloc ancilla[1,7)\n  merged2 LogicDataMerged0 = merge Z[LogicData[0][0]] Z[LogicalAncilla[0][0]] with ancilla[0,1) checks ancilla[1,7) -> c[0,6) commuting=proved\n  extract LogicDataMerged0[0][0] rounds=3 using ancilla[7,55) -> syndrome[0,48)\n  decode rounds=3 syndrome[0,48)\n  decode rounds=3 c[0,6)\n  Z[LogicData[0][0]] Z[LogicalAncilla[0][0]] = split LogicDataMerged0\n  frame on c[4,6) X[LogicData[0][0]]\n\nresource { merges: 1, extracts: 1, decodes: 2, allocs: 3, magic: 1, frames: 1, ppmrots: 0, log_meas: 0, calls: 0, loops: 0, guards: 0, preps: 0 }\n"

end FormalRV.CompilerExportTests.WrongMagicDestination

namespace FormalRV.CompilerExportTests.WrongMagicDestination

open FormalRV.QParamQEC.Syntax
open FormalRV.QParamPPM
open FormalRV.Compile.TranslationValidation

private def firstMeasurement : QParamPPMAST → List PFactorS
  | .meas q _ => [⟨q, .z, .q⟩]
  | .measP fs _ => fs
  | .app a b => match firstMeasurement a with
      | [] => firstMeasurement b
      | fs => fs
  | _ => []

private def checkLocal (src : QParamPPMAST) (prog : Prog) (e : Environment) : Bool :=
  match target.codes with
  | [] => false
  | code :: _ => checkMeasurement code target.mergedDecls e (firstMeasurement src)
      (prog.spine.take 8 |>.foldr Prog.seq .skip)

private def checkBodyLocal (offset : Nat := 0) (e : Environment := {}) : Bool :=
  match source.progBody with
  | none => false
  | some src => checkLocal src (target.body.spine.drop offset |>.foldr Prog.seq .skip) e

private def checkOutcomeSelector : Bool :=
  match readPrefix target.body.spine with
  | some (p, [.stmt (.condFrame [s] _)]) => p.checkSelector {} s
  | _ => false

private def checkSecondWithHistory : Bool :=
  match target.codes, readPrefix target.body.spine with
  | code :: _, some (first, rest) =>
    match readPrefix rest with
    | some (second, _) =>
      let e : Environment := {
        usedAncilla := [first.allocatedData.at {}, first.allocatedChecks.at {}] ++
          first.extraction.eanc.toList.map (fun b ↦ b.at {})
        usedRecord := [first.merged.mout.at {}]
        usedSyndrome := [first.extraction.edst.at {}] }
      second.check code target.mergedDecls e
    | _ => false
  | _, _ => false

theorem first_prepared_port_measurement : checkBodyLocal 2
  { ancilla := fun i ↦ if i = 7 then some ("LogicalAncilla", 0, 0) else none } = true := by decide
#verify_clean first_prepared_port_measurement

theorem complete_traversal_check :
  FormalRV.Compile.ValidationTraversal.checkFile source target {} = false := by decide
#verify_clean complete_traversal_check



end FormalRV.CompilerExportTests.WrongMagicDestination


/-!
# Compiler artifact `FormalRV.CompilerExportTests.MissingEncodedY`

Generated from the actual OCaml source and target ASTs.
No compilation rule is replayed here, and loops and calls are not expanded.
The exporter, the source parser and the association of raw text with tree are trusted
boundaries.
-/

namespace FormalRV.CompilerExportTests.MissingEncodedY

def source : FormalRV.QParamQEC.Syntax.SourceFile :=
  { params := [], gadgets := [], progQubits := (some (.lit 3)), progBits := (some (.lit 8)), progBody := (some (.app (.prepMagic .yState (.lit 7)) (.measP [{ qubit := (.lit 0), kind := .z, reg := .q }, { qubit := (.lit 7), kind := .z, reg := .anc }] { idx := (.lit 0), reg := .c }))), codeDecl := (some ("surface", 3)), witnessDecl := none, codes := [] }

def target : FormalRV.QParamQEC.Syntax.File :=
  { params := [], witness := [], codes := [{ name := "Surface", n := 9, k := 1, d := 3, stabs := [(.uniform .x [1, 2]), (.uniform .x [0, 1, 3, 4]), (.uniform .x [4, 5, 7, 8]), (.uniform .x [6, 7]), (.uniform .z [0, 3]), (.uniform .z [1, 2, 4, 5]), (.uniform .z [3, 4, 6, 7]), (.uniform .z [5, 8])], logX := [(.uniform .x [0, 3, 6])], logZ := [(.uniform .z [0, 1, 2])] }], mergedDecls := [("merged2", "Surface", 2)], gadgets := [], progFormals := [(.fam "Surface" (.lit 3) "LogicData"), (.fam "Surface" (.lit 1) "LogicalAncilla")], progQ := (some (.lit 3)), progC := (some (.lit 48)), progAnc := (some (.lit 55)), body := (.seq (.seq (.stmt (.alloc .logical { lo := (.lit 0), hi := (.lit 1) })) .skip) (.seq (.seq (.seq (.stmt (.alloc .phys { lo := (.lit 0), hi := (.lit 1) })) (.stmt (.prepPlus { lo := (.lit 0), hi := (.lit 1) }))) (.stmt (.alloc .phys { lo := (.lit 1), hi := (.lit 7) }))) (.seq (.seq (.seq (.seq (.stmt (.mergeOp [{ lfam := "LogicData", patch := (.lit 0), logical := (.lit 0), lkind := .z, boundDepth := 0 }, { lfam := "LogicalAncilla", patch := (.lit 0), logical := (.lit 0), lkind := .z, boundDepth := 0 }] (some { mty := "merged2", mname := "LogicDataMerged0", manc := { lo := (.lit 0), hi := (.lit 1) }, mcheckAnc := { lo := (.lit 1), hi := (.lit 7) }, mout := { lo := (.lit 0), hi := (.lit 6) }, mcommuting := true }))) (.stmt (.extract (.lit 3) (some { eblk := { fam := "LogicDataMerged0", blk := (.lit 0), log := (.lit 0) }, edst := { lo := (.lit 0), hi := (.lit 48) }, eblocks := 2, eanc := (some { lo := (.lit 7), hi := (.lit 55) }), eparents := (some [{ lfam := "LogicData", patch := (.lit 0), logical := (.lit 0), lkind := .z, boundDepth := 0 }, { lfam := "LogicalAncilla", patch := (.lit 0), logical := (.lit 0), lkind := .z, boundDepth := 0 }]) })))) (.stmt (.decode (.lit 3) (some (.cSyn, { lo := (.lit 0), hi := (.lit 48) }))))) (.stmt (.decode (.lit 3) (some (.cRec, { lo := (.lit 0), hi := (.lit 6) }))))) (.stmt (.split (some { sblk := "LogicDataMerged0", yields := [{ lfam := "LogicData", patch := (.lit 0), logical := (.lit 0), lkind := .z, boundDepth := 0 }, { lfam := "LogicalAncilla", patch := (.lit 0), logical := (.lit 0), lkind := .z, boundDepth := 0 }] })))))), ftotals := { tBits := (.lit 48), tAnc := (.lit 55), tQubits := (.lit 2) } }

def sourceText : Option String :=
  none

def qecText : String :=
  "\ncodes:\n  Surface [[9,1,3]]:\n    stab    X[1]X[2]\n    stab    X[0]X[1]X[3]X[4]\n    stab    X[4]X[5]X[7]X[8]\n    stab    X[6]X[7]\n    stab    Z[0]Z[3]\n    stab    Z[1]Z[2]Z[4]Z[5]\n    stab    Z[3]Z[4]Z[6]Z[7]\n    stab    Z[5]Z[8]\n    logX[0] X[0]X[3]X[6]\n    logZ[0] Z[0]Z[1]Z[2]\n  merged2 = canonical_product base=Surface factors=2 requires=commuting_factors(P) blocks=distinct(family,block) n=sum(n)+1 k=sum(k)-rank(P_mod_base_checks) distance=unclaimed ancillas=1 checks=(base_checks,P*X[a],X[a]) check_signs=decoded_outcomes check_scope=(P*X[a],X[a]) check_prepare=|+> check_read=X split=Z\n\nprogram[LogicData: 3, c: 48, ancilla: 55] (Surface[3] LogicData, Surface[1] LogicalAncilla):\n  alloc LogicalAncilla[0,1)\n  skip\n  alloc ancilla[0,1)\n  prepare |+> -> ancilla[0,1)\n  alloc ancilla[1,7)\n  merged2 LogicDataMerged0 = merge Z[LogicData[0][0]] Z[LogicalAncilla[0][0]] with ancilla[0,1) checks ancilla[1,7) -> c[0,6) commuting=proved\n  extract LogicDataMerged0[0][0] rounds=3 using ancilla[7,55) -> syndrome[0,48)\n  decode rounds=3 syndrome[0,48)\n  decode rounds=3 c[0,6)\n  Z[LogicData[0][0]] Z[LogicalAncilla[0][0]] = split LogicDataMerged0\n\nresource { merges: 1, extracts: 1, decodes: 2, allocs: 3, magic: 0, frames: 0, ppmrots: 0, log_meas: 0, calls: 0, loops: 0, guards: 0, preps: 0 }\n"

end FormalRV.CompilerExportTests.MissingEncodedY

namespace FormalRV.CompilerExportTests.MissingEncodedY

open FormalRV.QParamQEC.Syntax
open FormalRV.QParamPPM
open FormalRV.Compile.TranslationValidation

private def firstMeasurement : QParamPPMAST → List PFactorS
  | .meas q _ => [⟨q, .z, .q⟩]
  | .measP fs _ => fs
  | .app a b => match firstMeasurement a with
      | [] => firstMeasurement b
      | fs => fs
  | _ => []

private def checkLocal (src : QParamPPMAST) (prog : Prog) (e : Environment) : Bool :=
  match target.codes with
  | [] => false
  | code :: _ => checkMeasurement code target.mergedDecls e (firstMeasurement src)
      (prog.spine.take 8 |>.foldr Prog.seq .skip)

private def checkBodyLocal (offset : Nat := 0) (e : Environment := {}) : Bool :=
  match source.progBody with
  | none => false
  | some src => checkLocal src (target.body.spine.drop offset |>.foldr Prog.seq .skip) e

private def checkOutcomeSelector : Bool :=
  match readPrefix target.body.spine with
  | some (p, [.stmt (.condFrame [s] _)]) => p.checkSelector {} s
  | _ => false

private def checkSecondWithHistory : Bool :=
  match target.codes, readPrefix target.body.spine with
  | code :: _, some (first, rest) =>
    match readPrefix rest with
    | some (second, _) =>
      let e : Environment := {
        usedAncilla := [first.allocatedData.at {}, first.allocatedChecks.at {}] ++
          first.extraction.eanc.toList.map (fun b ↦ b.at {})
        usedRecord := [first.merged.mout.at {}]
        usedSyndrome := [first.extraction.edst.at {}] }
      second.check code target.mergedDecls e
    | _ => false
  | _, _ => false

-- Serialization coverage only: the current local measurement checker does not certify this change.

theorem complete_traversal_check :
  FormalRV.Compile.ValidationTraversal.checkFile source target {} = false := by decide
#verify_clean complete_traversal_check



end FormalRV.CompilerExportTests.MissingEncodedY

