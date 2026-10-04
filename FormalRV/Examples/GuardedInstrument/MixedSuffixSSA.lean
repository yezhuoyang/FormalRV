import FormalRV.Examples.GuardedInstrument.MixedSuffixResources
import FormalRV.QParamSpecSys.SSA.PhysicalSSAAssembly

/-! Whole-trace SSA uses canonical protocol write freshness plus the source's allocation effect.
The proof composes local source paths and never sorts a flattened caller as a proof premise. -/
namespace FormalRV.Examples.GuardedInstrument.MixedSuffixSSA
open FormalRV.System.SysProg FormalRV.QParamSpecSys
open SystemInstrumentPaths SystemInstrumentTrace
open NestedState MixedSuffixAssembly
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 16000000

theorem collect_clear (languages : Nat → Language) (indices : List Nat)
    (children : ∀ i ∈ indices, ∀ events, languages i events →
      ∃ ops, Reifies events ops ∧ WholeTraceSSA.allocations env ops = [])
    (events : List Event) (permitted : trips languages indices events) :
    ∃ ops, Reifies events ops ∧ WholeTraceSSA.allocations env ops = [] := by
  induction indices generalizing events with
  | nil => subst events; exact ⟨[], .nil, rfl⟩
  | cons i indices ih =>
      obtain ⟨head, tail, headPath, tailPath, rfl⟩ := permitted
      obtain ⟨first, firstImage, firstClear⟩ := children i (by simp) head headPath
      obtain ⟨rest, restImage, restClear⟩ := ih
        (fun j member ↦ children j (by simp [member])) tail tailPath
      exact ⟨first ++ rest, reifies_append firstImage restImage, by
        rw [WholeTraceSSA.allocations_append, firstClear, restClear]; rfl⟩

theorem batch_clear (n i : Nat) (events : List Event) (permitted : callLanguage n i events) :
    ∃ ops, Reifies events ops ∧ WholeTraceSSA.allocations env ops = [] := by
  apply collect_clear (fun j ↦ senseLanguage n (2 * i + j) (ticks i + j * 2000))
    (List.range 2) _ events permitted
  intro j _ trace path
  obtain ⟨chosen, rfl⟩ := sense_paths n (2 * i + j) (ticks i + j * 2000) trace path
  exact ⟨NestedState.ops (2 * i + j) (ticks i + j * 2000) chosen,
    NestedState.reifies n (2 * i + j) (ticks i + j * 2000) chosen,
    by cases chosen <;> rfl⟩

theorem tail_clear (i : Nat) : WholeTraceSSA.allocations env (tailOps i) = [] := by
  simp [WholeTraceSSA.allocations, tailOps, tailOp, rawTail, FormalRV.Compile.SystemGuardRead.operation,
    Materialize.instantiateOp, Materialize.literalBindings, substOp, Lifetimes.allocationKeys,
    Lifetimes.workspaceKeys, Lifetimes.keysOf, Function.comp_def]

theorem path_clear (n : Nat) (events : List Event)
    (permitted : MixedSuffixAssembly.programLanguage n events) (ops : List SysOp)
    (reified : Reifies events ops) : WholeTraceSSA.allocations env ops = [] := by
  have localProof (i : Nat) (trace : List Event)
      (path : GuardedMixedCallAssembly.language (callLanguage n) (tailLanguage n) i trace) :
      ∃ ops, Reifies trace ops ∧ WholeTraceSSA.allocations env ops = [] := by
    obtain ⟨first, rest, firstPath, restPath, rfl⟩ := path
    subst rest
    obtain ⟨callOps, image, clear⟩ := batch_clear n i first firstPath
    exact ⟨callOps ++ tailOps i, reifies_append image (tail_reifies n i), by
      rw [WholeTraceSSA.allocations_append, clear, tail_clear]; rfl⟩
  obtain ⟨actual, actualImage, clear⟩ := collect_clear _ (List.range n)
    (fun i _ ↦ localProof i) events permitted
  rw [SystemPathReification.unique reified actualImage]
  exact clear

theorem checked_path (n : Nat) (events : List Event)
    (permitted : MixedSuffixAssembly.programLanguage n events) (ops : List SysOp)
    (reified : Reifies events ops) : WholeTraceSSA.check env ops = true := by
  obtain ⟨actual, actualImage, certificate, _⟩ :=
    MixedSuffixResources.certified_path n events permitted
  have original := SystemPathReification.unique reified actualImage
  have exactOps := Option.some.inj
    (certificate.exactTrace.symm.trans (Materialize.flatten_asProgram actual))
  apply PhysicalSSAAssembly.checked env ops
  · rw [path_clear n events permitted ops reified]
    exact List.nodup_nil
  · rw [original, ← exactOps]
    exact ProtocolSSA.certificate_ssa certificate

theorem successful_source_resources {α : Type*} (original : SystemInstrument.Leaf α) (n : Nat)
    (state : FormalRV.QParamPPM.Instrument.State α)
    (outputs : List (FormalRV.QParamPPM.Instrument.State (α × List Event)))
    (executed : SystemInstrument.execute (leaf original) source.gadgets [("n", n)] 2
      (PotentialSSA.scope n) 0 source.body (attach [] state) = .ok outputs)
    (next : FormalRV.QParamPPM.Instrument.State (α × List Event)) (member : next ∈ outputs) :
    ∃ ops, Reifies next.quantum.2 ops ∧ WholeTraceSSA.check env ops = true ∧
      ∃ certificate : VerifiedResources.Certificate timing env NestedResources.supply [] 1
          (Materialize.asProgram ops), certificate.ledger.peak ≤ 1 ∧
        TextResourceAudit.completionNs timing env ops ≤ ticks n ∧
        MixedSuffixWork.decoderWork ops = 2000 * n ∧
        MixedSuffixWork.volume ops = 7 * n + n / 2 := by
  obtain ⟨delta, permitted, history⟩ :=
    MixedSuffixSource.source_produces original n _ _ executed next member
  have same : next.quantum.2 = delta := by simpa only [attach, List.nil_append] using history
  have path : MixedSuffixAssembly.programLanguage n next.quantum.2 := same ▸ permitted
  obtain ⟨ops, image, certificate, peak, time, work, traffic⟩ :=
    MixedSuffixResources.certified_path n next.quantum.2 path
  exact ⟨ops, image, checked_path n next.quantum.2 path ops image,
    certificate, peak, time, work, traffic⟩

#verify_clean collect_clear
#verify_clean batch_clear
#verify_clean tail_clear
#verify_clean path_clear
#verify_clean checked_path
#verify_clean successful_source_resources
end FormalRV.Examples.GuardedInstrument.MixedSuffixSSA
