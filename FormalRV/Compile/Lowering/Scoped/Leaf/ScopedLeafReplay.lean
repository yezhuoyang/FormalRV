import FormalRV.Compile.Lowering.Scoped.ScopedRotationReplay

/-!
# Quantum matcher of accepted plain source leaves

This module proves `matched`: every accepted plain source leaf constructs its quantum matcher under explicit
local code, axis and band `Conditions` and generated context invariants. Conditional leaves are excluded:
`source_leaf` shows that a plain emitted operation comes from a source leaf.
-/

namespace FormalRV.Compile.ScopedLeafReplay

open FormalRV.QParamPPM
open LocalLowering (Config Op)
open TranslationValidation (Environment)

def Conditions (cfg : Config) (env : Environment) (offset : ProgramRelocation.Offsets)
    (above : Nat) (decls : List (String × String × Nat)) : Op → Prop
  | .measure target _ _ => ScopedMeasurementReplay.Conditions cfg env offset above decls target
  | op => ScopedRotationReplay.Conditions cfg env offset above op

theorem source_leaf (result : ScopedLeafEmission.Result cfg caller initial source)
    (plain : ScopedSequenceRecords.Plain result.op) : Instrument.IsLeaf source := by
  have accepted := result.accepted
  cases source with
  | prepMagic | measP | meas | frameP | ppmRot => trivial
  | cond site body =>
      exfalso
      cases body <;> try { simp [ScopedLeafLowering.leaf] at accepted }
      rename_i factors
      cases hi : SourceIndex.lower site.idx with
      | none => simp [ScopedLeafLowering.leaf, hi] at accepted
      | some index =>
        cases hr : SymbolicRecordLookup.resolve site.reg index
            (ScopedRecursiveContext.entry caller initial).bindings.records with
        | error message => simp [ScopedLeafLowering.leaf, hi, hr,
            Except.bind, Bind.bind] at accepted
        | ok pair =>
          cases pair with
          | none => simp [ScopedLeafLowering.leaf, hi, hr,
              Except.bind, Bind.bind] at accepted
          | some pair =>
            cases hf : ScopedLeafLowering.factors cfg caller.ports factors with
            | error message =>
                simp [ScopedLeafLowering.leaf, hi, hr, hf,
                  Except.bind, Bind.bind] at accepted
            | ok target =>
                have operation : result.op = .conditional pair target := by
                  simpa [ScopedLeafLowering.leaf, hi, hr, hf,
                    Except.bind, Bind.bind, Except.pure, Pure.pure] using! accepted.symm
                simp only [operation, ScopedSequenceRecords.Plain] at plain
  | _ => simp [ScopedLeafLowering.leaf] at accepted

#verify_clean source_leaf

theorem matched (result : ScopedLeafEmission.Result cfg before.position.bindings
    before.position.position source) (plain : ScopedSequenceRecords.Plain result.op)
    (valid : ScopedCursorContext.Invariant cfg offset above env ctx before cursor)
    (resources : ScopedResourceContext.Invariant cfg env offset before cursor)
    (allocated : ScopedAllocationContext.Allocated env above depth before.position.bindings)
    (imports : OriginAllocationLedger.Imports env above offset.logical
      before.position.bindings.ledger)
    (data : cfg.dataFamily ≠ "LogicalAncilla") (positive : 0 < cfg.code.k) (rounds : 0 < cfg.code.d)
    (conditions : Conditions cfg env offset above decls result.op) :
    Instrument.IsLeaf source ∧
      DynamicPreparationMatch.Matched cfg.code decls (.leaf ctx source)
        (ScopedLeafSyntax.action cfg (ScopedResourceWindows.position before)
        offset above env result.op)
        cursor (ScopedCursorContext.update result offset above env cursor) := by
  have accepted := result.accepted
  cases source with
  | prepMagic species index =>
      exact ⟨trivial, ScopedPreparationReplay.matched result valid positive⟩
  | measP factors destination =>
      refine ⟨trivial, ScopedMeasurementReplay.matched result valid resources allocated imports
        data positive rounds ?_⟩
      obtain ⟨index, operation⟩ := result.surgery_op
      simpa only [operation, Conditions] using! conditions
  | meas qubit destination =>
      refine ⟨trivial, ScopedMeasurementReplay.ordinary result valid resources allocated imports
        data positive rounds ?_⟩
      obtain ⟨index, operation⟩ := (ScopedMeasurementReplay.asPauli result).surgery_op
      change result.op = .measure _ _ _ at operation
      simpa only [operation, Conditions] using! conditions
  | frameP factors => exact ⟨trivial, ScopedFrameReplay.frame result valid positive⟩
  | ppmRot negative factors exponent magic ancLo ancHi bitLo bitHi =>
      refine ⟨trivial, ScopedRotationReplay.matched result valid positive rounds ?_⟩
      cases operation : result.op <;> try trivial
      simpa only [Conditions, operation] using! conditions
  | cond site body => exact False.elim (source_leaf result plain)
  | _ => simp [ScopedLeafLowering.leaf] at accepted

#verify_clean matched

end FormalRV.Compile.ScopedLeafReplay
