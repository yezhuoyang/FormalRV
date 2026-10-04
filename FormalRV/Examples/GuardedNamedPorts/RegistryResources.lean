import FormalRV.Examples.GuardedNamedPorts.Registry
import FormalRV.QParamSpecSys.Guarded.GuardedExactRebinding

/-! Reuse the existing caller resource proof after lexical call reconstruction. The rewrite
preserves the exact opaque entries, so memory, services and physical execution are imported
unchanged. The parsed files' shared tables, witnesses and resource fields are checked separately.
-/
namespace FormalRV.Examples.GuardedNamedPorts.Registry
open List FormalRV.System.SysProg FormalRV.QParamSpecSys
open Materialize SystemInstrumentPaths SystemInstrumentTrace GuardedBoundaryAssembly
open Opaque Hierarchy
set_option autoImplicit false
set_option maxRecDepth 60000
set_option maxHeartbeats 6000000

def siteArgs : List QEC.Parametric.IdxExpr :=
  [.sub (.var "i") (.lit 2), .lit 0, .sub (.var "i") (.lit 1)]

theorem scoped_shape (slow : Bool) : (scopedFile slow).body =
    .seq (.op rootMeasure) (.seq (.op (rootDecode slow)) (.seq (.op (rootPulse slow))
      (.forRange "i" (.lit 3) (.lit 4) ⟨.lit 19000, .ns⟩
        (.call "batch" siteArgs ⟨.lit (startNs slow), .ns⟩)))) := by
  cases slow <;> decide +kernel

theorem source_rebinding (slow : Bool) {trace : List Event}
    {entries : List (Entry (timing slow) (env slow) (VerifiedResources.factoryDemand []))}
    (source : GuardedBoundaryHierarchy.Layout (timing slow) (file slow).gadgets (file slow).witness
      (specs slow) (VerifiedResources.factoryDemand []) 2 [] 0 (file slow).body trace entries) :
    GuardedBoundaryHierarchy.Layout (timing slow) (file slow).gadgets (file slow).witness
      (specs slow) (VerifiedResources.factoryDemand []) 2 [] 0 (scopedFile slow).body
      trace entries := by
  rw [root_shape] at source
  rw [scoped_shape]
  cases source with
  | sequence first rest =>
      cases rest with
      | sequence second rest =>
          cases rest with
          | sequence third invoked =>
              have rebound := GuardedExactRebinding.layout (target := [("i", 3)])
                (nextOffset := 0) (nextArgs := siteArgs)
                (nextTime := ⟨.lit (startNs slow), .ns⟩) invoked
                (by cases slow <;> decide +kernel)
                (by cases slow <;> decide +kernel)
                (by cases slow <;> decide +kernel)
              have trip := GuardedBoundaryHierarchy.Trips.cons
                (fuel := 2) (locals := []) (offset := 0) (binder := "i")
                (first := 3) (step := 19000)
                (body := .call "batch" siteArgs ⟨.lit (startNs slow), .ns⟩)
                (j := 0) (js := []) rebound .nil
              have looped := GuardedBoundaryHierarchy.Layout.loop (lo := .lit 3) (hi := .lit 4)
                (period := ⟨.lit 19000, .ns⟩) (by cases slow <;> decide +kernel) trip
              exact .sequence first (.sequence second (.sequence third
                (by simpa only [List.append_nil] using looped)))

theorem every_path_resources (slow : Bool) (trace : List Event)
    (allowed : SystemExecutionPaths.language (scopedFile slow).gadgets (scopedFile slow).witness 2
      (envOf (scopedFile slow).witness) 0 (scopedFile slow).body trace) :
    ∃ boundary : Block (timing slow) (env slow) (VerifiedResources.factoryDemand []) trace,
      GuardedBoundaryHierarchy.Layout (timing slow) (file slow).gadgets (file slow).witness
        (specs slow) (VerifiedResources.factoryDemand []) 2 [] 0 (scopedFile slow).body trace
        boundary.entries ∧
      Nonempty (Admission boundary (VerifiedResources.dataInputs 4)
        (supply slow) 4 (upperNs slow)) ∧
      ∃ checked : VerifiedResources.Certificate (timing slow) (env slow) (supply slow) [] 4
          (asProgram boundary.ops), checked.ops = boundary.ops ∧
        AuthoredResourceSpec.Budget.check ⟨4, upperNs slow⟩ checked = true ∧
        ∀ (body : SysProg) (candidate : VerifiedResources.Certificate (timing slow) (env slow)
            (supply slow) [] 4 body),
          ProgramResourceBounds.SameInstructions boundary.ops candidate.ops →
          4 ≤ candidate.ledger.peak ∧ (timing slow).decoderLatencyNs ≤
            TextResourceAudit.completionNs (timing slow) (env slow) candidate.ops := by
  rw [same_language] at allowed
  obtain ⟨boundary, source, admitted, checked, exactOps, upper, lower⟩ :=
    Hierarchy.every_path_resources slow trace allowed
  exact ⟨boundary, source_rebinding slow source, admitted, checked, exactOps, upper, lower⟩

theorem all_source_paths_ssa (slow : Bool) (trace : List Event)
    (allowed : SystemExecutionPaths.language (scopedFile slow).gadgets (scopedFile slow).witness 2
      (envOf (scopedFile slow).witness) 0 (scopedFile slow).body trace) :
    ∃ raw, Reifies trace raw ∧ raw <+ (potential slow).ops ∧
      WholeTraceSSA.check (env slow) raw = true := by
  rw [same_language] at allowed
  exact FormalRV.Examples.GuardedNamedPorts.all_source_paths_ssa slow trace allowed

#verify_clean scoped_shape
#verify_clean source_rebinding
#verify_clean every_path_resources
#verify_clean all_source_paths_ssa
end FormalRV.Examples.GuardedNamedPorts.Registry
