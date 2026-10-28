import FormalRV.Compile.Lowering.Calls.FramedOperandNormalization
import FormalRV.Compile.Lowering.Scoped.TargetReplayTransport

/-!
# Canonical protocol normalization preserving validity

This module normalizes canonical protocol fields while preserving the full unchanged validity predicate.
A protocol is read into `Data` (`data`, `Data.protocol`), normalized by `Data.normal`, and `validity`
and `compatible` show that normalization keeps validity and compatibility. Redundant syntax is
reconstructed consistently; arbitrary malformed protocols are not repaired or admitted by this theorem.
The separate exact-shape gate `shape` checks that reconstruction.
-/

namespace FormalRV.Compile.CanonicalProtocolNormalization

open FormalRV.QParamQEC.Syntax
open FormalRV.QEC.Parametric (IdxExpr)
open TranslationValidation ValidationTraversal
open FramedOperandNormalization (index band target)

structure Data where
  factors : LTarget
  typeName : String
  blockName : String
  helper : Band
  checks : Band
  outcome : Band
  syndrome : Band
  parent : Option Band
  rounds : IdxExpr
  parentRounds : IdxExpr
  outcomeRounds : IdxExpr
  commuting : Bool
  deriving DecidableEq, Repr

def Data.protocol (d : Data) : Protocol :=
  { allocatedData := d.helper, preparedData := d.helper, allocatedChecks := d.checks
    target := d.factors
    merged := ⟨d.typeName, d.blockName, d.helper, d.checks, d.outcome, d.commuting, none⟩
    rounds := d.rounds
    extraction := ⟨⟨d.blockName, .lit 0, .lit 0⟩, d.syndrome, d.factors.length, d.parent,
      some d.factors, none⟩
    parentDecodeRounds := d.parentRounds, parentDecodeReg := .cSyn, parentDecodeBand := d.syndrome
    outcomeDecodeRounds := d.outcomeRounds, outcomeDecodeReg := .cRec
    outcomeDecodeBand := d.outcome
    split := ⟨d.blockName, d.factors⟩ }

def data (p : Protocol) : Data :=
  ⟨p.target, p.merged.mty, p.merged.mname, p.allocatedData, p.allocatedChecks, p.merged.mout,
    p.extraction.edst, p.extraction.eanc, p.rounds, p.parentDecodeRounds, p.outcomeDecodeRounds,
    p.merged.mcommuting⟩

def shape (p : Protocol) : Bool := decide (p = (data p).protocol)

def Data.normal (d : Data) : Data :=
  { d with
    factors := target d.factors, helper := band d.helper, checks := band d.checks
    outcome := band d.outcome, syndrome := band d.syndrome, parent := d.parent.map band
    rounds := index d.rounds, parentRounds := index d.parentRounds
    outcomeRounds := index d.outcomeRounds }

theorem validity (d : Data) (frame : CallFrame) (family : String) (env : Environment)
    (code : CodeBlock) (decls : List (String × String × Nat)) :
    (frame.protocol family d.normal.protocol).Valid code decls env ↔
      (frame.protocol family d.protocol).Valid code decls env := by
  simp only [Protocol.Valid, Data.protocol, Data.normal, CallFrame.protocol]
  simp only [FramedOperandNormalization.ground_target, FramedOperandNormalization.parent_target,
    FramedOperandNormalization.logical_bounds, FramedOperandNormalization.index_eval]
  cases d.parent <;>
    simp [CallFrame.target, FramedOperandNormalization.target, offsetBand, band,
      Band.at, CallFrame.classical, Environment.eval, nexpr_eval, index,
      SymbolicLoopAffine.normal_eval]

theorem compatible (d : Data) (frame : CallFrame) (family : String) (env : Environment)
    (code : CodeBlock) (decls : List (String × String × Nat)) :
    TargetReplayTransport.AtomCompatible code decls
      (.measurement env (frame.protocol family d.protocol))
      (.measurement env (frame.protocol family d.normal.protocol)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact decide_eq_decide.mpr (validity d frame family env code decls).symm
  · exact (FramedOperandNormalization.ground_target env frame family d.factors).symm
  · simp [ExecutionMatch.finalPair, Data.protocol, Data.normal, CallFrame.protocol, offsetBand,
      band, Band.at, Environment.eval, nexpr_eval, index, SymbolicLoopAffine.normal_eval]
  · cases parent : d.parent <;>
      simp [TargetReplayTransport.footprint, Data.protocol, Data.normal, CallFrame.protocol,
        FramedOperandNormalization.band_at, CallFrame.classical, parent]

#verify_clean validity
#verify_clean compatible

end FormalRV.Compile.CanonicalProtocolNormalization
