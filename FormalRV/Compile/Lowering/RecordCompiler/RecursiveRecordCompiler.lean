import FormalRV.Compile.Lowering.RecordCompiler.RecordCompilerLoop
import FormalRV.Compile.Lowering.RecordCompiler.RecordCompilerChoice
import FormalRV.Compile.Lowering.RecordCompiler.Counter.RecordCompilerCounterReturn

/-!
# Recursive source walk of the record compiler

This module defines the recursive source walk `lower`, with `sequence` for source sequences, that constructs
compositional receipts for sequences and retained ascending and descending loops at arbitrary depth. Both
resource-sizing passes use this walk recursively, and guards, parameter choices and embeddings use the same
receipt interface.
-/

namespace FormalRV.Compile.RecursiveRecordCompiler

open FormalRV.QParamPPM
open RecordContextLowering (State Output)
open RecordCompilerCertificate (Receipt)

def sequence
    (left : Receipt cfg scope offset above depth gadgets decls serial before first a)
    (right : Receipt cfg scope offset above depth gadgets decls a.nextName a.after second b) :
    Receipt cfg scope offset above depth gadgets decls serial before (.app first second)
      ⟨b.after, a.instructions ++ b.instructions, b.nextName⟩ where
  tree env := TargetContinuation.attach (left.tree env) (right.tree env)
  budget := left.budget + right.budget
  ports := by
    obtain ⟨a, ha⟩ := left.ports
    obtain ⟨b, hb⟩ := right.ports
    exact ⟨b ++ a, by simpa only [List.append_assoc, ha] using! hb⟩
  ordered env := (left.ordered env).trans (right.ordered env)
  ready env ready fresh := right.ready env (left.ready env ready fresh) fresh
  histories env ctx inputs nonempty valid floors tracked ready fresh data positive rounds held
      names fuel := by
    obtain ⟨middle, leftReplay, leftValid, leftFloors, leftTracked, leftPorts⟩ :=
      left.histories env ctx inputs nonempty valid floors tracked ready fresh data positive rounds
        held names fuel
    obtain ⟨after, rightReplay, rightValid, rightFloors, rightTracked, rightPorts⟩ :=
      right.histories env ctx middle (leftReplay.nonempty nonempty) leftValid leftFloors (by
        intro c member
        obtain ⟨initial, present, extension⟩ := leftTracked c member
        exact extension.tracks (tracked initial present))
        (left.ready env ready fresh) fresh data positive rounds held names fuel
    refine ⟨after, ?_, rightValid, rightFloors, ?_, leftPorts.trans rightPorts⟩
    · simpa only [TargetContinuation.spine_attach, SourceComposition.expansion,
        SourceExecution.expandBody] using! SparseReplay.Derivation.seq leftReplay rightReplay
    · intro final member
      obtain ⟨middle, present, second⟩ := rightTracked final member
      obtain ⟨initial, initialMember, first⟩ := leftTracked middle present
      exact ⟨initial, initialMember, first.trans second⟩
  decoded env targetGadgets fuel :=
    ⟨TargetContinuation.append (left.decoding env targetGadgets fuel)
      (right.decoding env targetGadgets fuel)⟩

def lower (cfg : LocalLowering.Config) (scope : List SymbolicSelectorRange.Bound)
    (offset : ProgramRelocation.Offsets) (above depth serial : Nat) (before : State)
    (gadgets : PPMGadgetEnv) (decls : List (String × String × Nat)) (source : QParamPPMAST) :
    Option (Σ output, Receipt cfg scope offset above depth gadgets decls serial before source
      output) :=
  match source with
  | .embed sourceOffset body =>
      match indexed : SourceIndex.lower sourceOffset with
      | none => none
      | some index => do
          let compiled ← lower (cfg.embedded index) scope offset above depth serial before gadgets
            decls body
          return ⟨_, RecordCompilerControl.embed indexed compiled.2⟩
  | .ite predicate first second =>
      match indexed : ProductionPredicate.lower predicate with
      | none => none
      | some _index => do
          let left ← lower cfg scope offset above depth (serial + 1) before gadgets decls first
          let right ← lower cfg scope offset above depth left.1.nextName
            (RecordContextLowering.secondEntry before left.1.after) gadgets decls second
          return ⟨_, RecordCompilerChoice.certificate indexed left.2 right.2⟩
  | .cond site (.frameP factors) => do
      let result ← (RecursiveRecordConditional.lower cfg scope before.core.position.bindings.ports
        before.records site factors).toOption
      return ⟨_, RecordCompilerCertificate.ofProgram (.block (.conditional result))⟩
  | .cond site body => do
      let result ← (RecursiveRecordGuard.lower scope before.records site).toOption
      let compiled ← lower cfg scope offset above depth serial before gadgets decls body
      return ⟨_, RecordCompilerControl.guard result compiled.2⟩
  | .app first second => do
      let left ← lower cfg scope offset above depth serial before gadgets decls first
      let right ← lower cfg scope offset above depth left.1.nextName left.1.after gadgets decls
        second
      return ⟨_, sequence left.2 right.2⟩
  | .forRange binder sourceLo sourceHi body =>
      match indexedLo : SourceIndex.lower sourceLo, indexedHi : SourceIndex.lower sourceHi with
      | some lo, some hi => do
          let result ← RecordCompilerLoop.lower cfg scope offset above (depth + 1) serial before
            gadgets decls binder lo hi body (fun entry ↦
              lower cfg (⟨binder, lo, hi⟩ :: scope) offset above (depth + 1) serial entry gadgets
                decls body)
          return ⟨_, RecordCompilerLoop.certificate result indexedLo indexedHi⟩
      | _, _ => none
  | .forRangeH binder sourceLo sourceHi body =>
      match indexedLo : SourceIndex.lower sourceLo, indexedHi : SourceIndex.lower sourceHi with
      | some lo, some hi => do
          let result ← RecordCompilerLoop.lower cfg scope offset above (depth + 1) serial before
            gadgets decls binder lo hi body (fun entry ↦
              lower cfg (⟨binder, lo, hi⟩ :: scope) offset above (depth + 1) serial entry gadgets
                decls body)
          return ⟨_, RecordCompilerControl.headFirst
            (RecordCompilerLoop.certificate result indexedLo indexedHi)⟩
      | _, _ => none
  | .forRangeDown binder sourceHi body =>
      match gadgets with
      | [] =>
          match indexed : SourceIndex.lower sourceHi with
          | none => none
          | some hi => do
              let counter := "rv_d" ++ toString (depth - 1)
              let result ← RecordCompilerCounterLowering.lower cfg scope offset above (depth + 1)
                serial before decls counter binder hi body (fun entry ↦
                  lower cfg (⟨binder, .lit 0, hi⟩ :: ⟨counter, .lit 0, hi⟩ :: scope) offset above
                    (depth + 1) serial entry [] decls body)
              return ⟨_, RecordCompilerCounterReturn.certificate result indexed⟩
      | _ :: _ => none
  | other => do
      let body ← RecordContextLowering.lower cfg scope offset above depth serial before gadgets
        decls other
      return ⟨_, RecordCompilerCertificate.ofProgram (.block body.2)⟩

#verify_clean sequence
#verify_clean lower

end FormalRV.Compile.RecursiveRecordCompiler
