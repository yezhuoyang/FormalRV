import FormalRV.Examples.GuardedInstrument.NestedResources
import FormalRV.QParamSpecSys.Guarded.GuardedCallContracts
import FormalRV.QParamSpecSys.CallMemory.CallMemoryClosedCalls
import FormalRV.QParamSpecSys.Guarded.GuardedClosedCallAssembly
import FormalRV.QParamSpecSys.Instrument.SystemPathChoices

/-! Opaque interfaces for the actual nested guarded sense/batch source. The physical state and
service proofs are reused, not rerun. Every occurrence locks data[0] for its declared full span,
and each enclosing level charges its immediate children only. All loop counts and local branch
choices are quantified. Upstream QEC compilation is not part of this SysProg certificate. -/
namespace FormalRV.Examples.GuardedInstrument.NestedCalls
open FormalRV.System.SysProg FormalRV.QParamSpecSys FormalRV.Compile
open SystemInstrumentPaths SystemInstrumentTrace GuardedCallInterface
open NestedState
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

def interface (time duration : Nat) : Interface where
  reservation := NestedServices.window time duration
  ordered := Nat.le_add_right _ _
  borrowed := [(.data, 0)]
  privateKeys := []
  privateSlots := 0

def summary (time duration : Nat) : CallMemory.Summary := (interface time duration).summary []

theorem entry_ready (base time : Nat) :
    Ready base time (Lifetimes.initial [(.data, 0)]) (Protocol.initial []) :=
  ⟨0, 0, 0, [], rfl, rfl, by omega, by omega, by omega, by simp⟩

theorem returned_empty (next finish : Nat) (m : Lifetimes.Ledger) (p : Protocol.State)
    (returned : Ready next finish m p) : CallLifetimeContract.retained [(.data, 0)] m = [] := by
  obtain ⟨busy, mt, pt, records, rfl, _, _⟩ := returned
  rfl

theorem return_valid (time duration next : Nat) (m : Lifetimes.Ledger) (p : Protocol.State)
    (returned : Ready next (time + duration) m p) :
    ((interface time duration).summary
      (CallLifetimeContract.retained [(.data, 0)] m)).valid = true := by
  rw [returned_empty _ _ _ _ returned]
  simp [interface, Interface.summary, CallMemory.Summary.valid, NestedServices.window,
    Lifetimes.unique]

theorem sense_within (n base time start duration : Nat) :
    GuardedCallContracts.Within env (interface start duration) (senseLanguage n base time) := by
  intro trace permitted
  obtain ⟨chosen, rfl⟩ := sense_paths n base time trace permitted
  refine ⟨ops base time chosen, NestedState.reifies n base time chosen, ?_⟩
  cases chosen <;>
    simp [ops, NestedState.measure, decode, selector, pulse, SystemGuardRead.operation,
      GuardedCallContracts.respects, interface, Interface.footprint,
      LifetimeFrame.touched, LifetimeFrame.opened, Lifetimes.usedKeys, Lifetimes.keysOf,
      Lifetimes.siteKeys, Lifetimes.allocationKeys, Lifetimes.workspaceKeys,
      Lifetimes.releasedKeys, siteKeysAt, Site.dataAt, nexpr_eval]

theorem batch_within (n base time start duration : Nat) :
    GuardedCallContracts.Within env (interface start duration) (batchLanguage n base time) :=
  GuardedCallContracts.within_trips _ _
    (fun j _ ↦ sense_within n (base + j) (time + j * 2000) start duration)

/-- A sense exports the same borrowed interface on both outcomes, with its real local return. -/
theorem sense_opaque (n base time : Nat) (trace : List Event)
    (permitted : senseLanguage n base time trace) :
    ∃ implementation : Implementation timing env (VerifiedResources.factoryDemand [])
        (interface time 2000) (Protocol.initial []) trace,
      implementation.summary = summary time 2000 ∧ NestedServices.Facts 1 implementation.body.ops := by
  obtain ⟨implementation, returned, facts⟩ := GuardedCallContracts.enclose
    (sense_contract n base time) (NestedServices.sense_service n base time)
    (sense_within n base time time 2000) (return_valid time 2000 (base + 1))
    (Protocol.initial []) (entry_ready base time) trace permitted
  refine ⟨implementation, ?_, facts⟩
  change (interface time 2000).summary
    (CallLifetimeContract.retained [(.data, 0)] implementation.body.execution.memoryAfter) = _
  rw [returned_empty _ _ _ _ returned]
  rfl

/-- A batch is packaged from its already composed body; the caller does not inspect its senses. -/
theorem batch_opaque (n base time : Nat) (trace : List Event)
    (permitted : batchLanguage n base time trace) :
    ∃ implementation : Implementation timing env (VerifiedResources.factoryDemand [])
        (interface time 4000) (Protocol.initial []) trace,
      implementation.summary = summary time 4000 ∧ NestedServices.Facts 2 implementation.body.ops := by
  obtain ⟨implementation, returned, facts⟩ := GuardedCallContracts.enclose
    (batch_contract n base time) (NestedServices.batch_service n base time)
    (batch_within n base time time 4000) (return_valid time 4000 (base + 2))
    (Protocol.initial []) (entry_ready base time) trace permitted
  refine ⟨implementation, ?_, facts⟩
  change (interface time 4000).summary
    (CallLifetimeContract.retained [(.data, 0)] implementation.body.execution.memoryAfter) = _
  rw [returned_empty _ _ _ _ returned]
  rfl

def calls (epoch period count : Nat) : List CallMemory.Action :=
  (List.range count).map (fun i ↦ .call (summary (epoch + i * period) period))

theorem calls_eq (epoch period count : Nat) : calls epoch period count =
    CallMemoryIterations.actions
      (CallMemoryClosedCalls.body (.data, 0) (fun _ ↦ []) 0 epoch period) count := by
  unfold calls CallMemoryIterations.actions
  rw [List.map_eq_flatMap]
  apply congrArg (fun f : Nat → List CallMemory.Action ↦ (List.range count).flatMap f)
  funext i
  simp [CallMemoryClosedCalls.body, CallMemoryClosedCalls.summary, summary, interface,
    Interface.summary, NestedServices.window, Nat.add_mul, Nat.add_assoc]

def memory (epoch period count : Nat) (positive : 0 < period) :
    CallMemory.Certificate timing env (calls epoch period count) [(.data, 0)] := by
  let checked := CallMemoryClosedCalls.certificate timing env (.data, 0) (fun _ ↦ [])
    0 epoch period count positive (fun _ ↦ rfl) (fun _ ↦ by simp)
  exact ⟨checked.final, by rw [calls_eq]; exact checked.executed,
    checked.uniqueInputs, checked.closed⟩

theorem memory_peak (epoch period count : Nat) (positive : 0 < period) :
    (memory epoch period count positive).final.peak = 1 := by
  unfold memory
  cases count <;> rfl

/-- These are the canonical source call expressions, before choosing any runtime guard. -/
theorem source_call_shapes :
    NestedResources.currentSource.body =
      .forRange "i" (.lit 0) (.var "n") ⟨.lit 4000, .ns⟩
        (.call "batch" [.mul (.lit 2) (.var "i")] ⟨.lit 0, .ns⟩) ∧
    (NestedResources.currentSource.gadgets.get ⟨1, by decide +kernel⟩).body =
      .forRange "j" (.lit 0) (.lit 2) ⟨.lit 2000, .ns⟩
        (.call "sense" [.add (.var "base") (.var "j")] ⟨.lit 0, .ns⟩) := by
  decide +kernel

/-- Collect and admit the two immediate sense calls of any actual batch path. The child bodies
remain in their local certificates; neither memory nor service slots are counted twice. -/
theorem batch_children (n base time : Nat) (trace : List Event)
    (permitted : batchLanguage n base time trace) :
    ∃ groups : List (GadgetServices.CertifiedGroup timing env (VerifiedResources.factoryDemand [])),
      List.Forall₂ (GuardedCallContracts.CallEvidence timing env
        (VerifiedResources.factoryDemand []) (fun j ↦ interface (time + j * 2000) 2000)
        (fun _ ↦ Protocol.initial [])
        (fun j ↦ senseLanguage n (base + j) (time + j * 2000))
        (fun j ↦ summary (time + j * 2000) 2000)) (List.range 2) groups ∧
      Reifies trace (groups.flatMap GadgetServices.CertifiedGroup.ops) ∧
      ReservationAdmission.parentFits groups (NestedServices.window time 4000) = true ∧
      Nonempty (CallMemory.Certificate timing env (calls time 2000 2) [(.data, 0)]) := by
  obtain ⟨groups, evidence, reified, reserved, checked, _, _⟩ :=
    GuardedClosedCallAssembly.assemble
    (fun j ↦ interface (time + j * 2000) 2000) (fun _ ↦ Protocol.initial [])
    (fun j ↦ senseLanguage n (base + j) (time + j * 2000))
    (fun j ↦ time + j * 2000)
    (fun _ _ h ↦ Nat.add_lt_add_left (Nat.mul_lt_mul_of_pos_right h
      (by decide +kernel)) time) NestedServices.profile
    (fun j ↦ by simp [interface, NestedServices.window, Nat.add_mul, Nat.add_assoc])
    [(.data, 0)] 1 2 (by decide +kernel) (by decide +kernel)
    (fun j ↦ by
      constructor <;>
        simp [GuardedClosedCallAssembly.summaries, interface, Interface.summary,
          NestedServices.window, CallMemory.Summary.valid, Lifetimes.unique])
    (fun j ↦ by simp [interface])
    (fun j events allowed ↦ by
      obtain ⟨implementation, returned, _⟩ := sense_opaque n (base + j)
        (time + j * 2000) events allowed
      exact ⟨implementation, returned⟩) trace permitted
  have sameActions : calls time 2000 2 = GuardedClosedCallAssembly.actions
      (fun j ↦ interface (time + j * 2000) 2000) 2 := by
    unfold calls GuardedClosedCallAssembly.actions CallMemoryIterations.actions
    rw [List.map_eq_flatMap]
    rfl
  exact ⟨groups, evidence, reified, by simpa [NestedServices.window] using reserved,
    ⟨⟨checked.final, by rw [sameActions]; exact checked.executed,
      checked.uniqueInputs, checked.closed⟩⟩⟩

/-- Every dynamic root path has exactly its source-indexed opaque batch contracts and admitted
full-window reservations. Each batch separately supplies the same evidence for its sense calls. -/
theorem program_calls (n : Nat) (trace : List Event) (permitted : programLanguage n trace) :
    ∃ groups : List (GadgetServices.CertifiedGroup timing env (VerifiedResources.factoryDemand [])),
      List.Forall₂ (GuardedCallContracts.CallEvidence timing env
        (VerifiedResources.factoryDemand []) (fun i ↦ interface (4000 * i) 4000)
        (fun _ ↦ Protocol.initial []) (fun i ↦ batchLanguage n (2 * i) (4000 * i))
        (fun i ↦ summary (4000 * i) 4000)) (List.range n) groups ∧
      Reifies trace (groups.flatMap GadgetServices.CertifiedGroup.ops) ∧
      ReservationAdmission.parentFits groups (NestedServices.window 0 (4000 * n)) = true ∧
      Nonempty (CallMemory.Certificate timing env (calls 0 4000 n) [(.data, 0)]) := by
  obtain ⟨groups, evidence, reified, reserved, checked, _, _⟩ :=
    GuardedClosedCallAssembly.assemble
    (fun i ↦ interface (4000 * i) 4000) (fun _ ↦ Protocol.initial [])
    (fun i ↦ batchLanguage n (2 * i) (4000 * i)) (fun i ↦ 4000 * i)
    (fun _ _ h ↦ Nat.mul_lt_mul_of_pos_left h (by decide +kernel)) NestedServices.profile
    (fun i ↦ by simp [interface, NestedServices.window, Nat.mul_add])
    [(.data, 0)] 1 n (by decide +kernel) (by decide +kernel)
    (fun i ↦ by
      constructor <;>
        simp [GuardedClosedCallAssembly.summaries, interface, Interface.summary,
          NestedServices.window, CallMemory.Summary.valid, Lifetimes.unique])
    (fun i ↦ by simp [interface])
    (fun i events allowed ↦ by
      obtain ⟨implementation, returned, _⟩ := batch_opaque n (2 * i) (4000 * i) events allowed
      exact ⟨implementation, returned⟩) trace permitted
  have sameActions : calls 0 4000 n = GuardedClosedCallAssembly.actions
      (fun i ↦ interface (4000 * i) 4000) n := by
    unfold calls GuardedClosedCallAssembly.actions CallMemoryIterations.actions
    rw [List.map_eq_flatMap]
    apply congrArg (fun f : Nat → List CallMemory.Action ↦ (List.range n).flatMap f)
    funext i
    simp [CallMemoryClosedFamily.body, GuardedClosedCallAssembly.summaries, summary, Nat.mul_comm]
  exact ⟨groups, evidence, reified, by simpa [NestedServices.window] using reserved,
    ⟨⟨checked.final, by rw [sameActions]; exact checked.executed,
      checked.uniqueInputs, checked.closed⟩⟩⟩

def BatchChildren (n i : Nat)
    (parent : GadgetServices.CertifiedGroup timing env (VerifiedResources.factoryDemand [])) : Prop :=
  ∃ children : List (GadgetServices.CertifiedGroup timing env (VerifiedResources.factoryDemand [])),
    List.Forall₂ (GuardedCallContracts.CallEvidence timing env
      (VerifiedResources.factoryDemand []) (fun j ↦ interface (4000 * i + j * 2000) 2000)
      (fun _ ↦ Protocol.initial [])
      (fun j ↦ senseLanguage n (2 * i + j) (4000 * i + j * 2000))
      (fun j ↦ summary (4000 * i + j * 2000) 2000)) (List.range 2) children ∧
    children.flatMap GadgetServices.CertifiedGroup.ops = parent.ops ∧
    ReservationAdmission.parentFits children parent.reservation = true ∧
    ∃ checked : CallMemory.Certificate timing env (calls (4000 * i) 2000 2) [(.data, 0)],
      checked.final.peak ≤ 1

/-- The child admission is attached to this precise exported batch, not a different branch
or an unrelated group with the same budget. Exact reification identifies the full operation list. -/
theorem batch_group_children (n i : Nat)
    (group : GadgetServices.CertifiedGroup timing env (VerifiedResources.factoryDemand []))
    (evidence : GuardedCallContracts.CallEvidence timing env (VerifiedResources.factoryDemand [])
      (fun i ↦ interface (4000 * i) 4000) (fun _ ↦ Protocol.initial [])
      (fun i ↦ batchLanguage n (2 * i) (4000 * i)) (fun i ↦ summary (4000 * i) 4000) i group) :
    BatchChildren n i group := by
  obtain ⟨events, permitted, implementation, rfl, returned⟩ := evidence
  obtain ⟨children, childEvidence, reified, reserved, _⟩ :=
    batch_children n (2 * i) (4000 * i) events permitted
  exact ⟨children, childEvidence,
    SystemPathReification.unique reified implementation.body.reifies, reserved,
    memory (4000 * i) 2000 2 (by decide +kernel),
    (memory_peak (4000 * i) 2000 2 (by decide +kernel)).le⟩

/-- Successful execution of the parsed source supplies both physical admission and its exact
opaque batch evidence. The fixed call ledger bounds all reservation prefixes; each selected
batch's nested sense admission is supplied by `batch_children`. No chosen path is assumed. -/
theorem actual_source_admission (n : Nat)
    (state : FormalRV.QParamPPM.Instrument.State (Matrix (Fin 4) (Fin 4) ℂ)) :
    (memory 0 4000 n (by decide +kernel)).final.peak = 1 ∧
    ∃ outputs : List (FormalRV.QParamPPM.Instrument.State
      (Matrix (Fin 4) (Fin 4) ℂ × List Event)),
      SystemInstrument.execute (leaf (SystemPhysicalInstrument.leaf GuardRead.arena))
        NestedResources.currentSource.gadgets [("n", n)] 2 (PotentialSSA.scope n) 0
        NestedResources.currentSource.body (attach [] state) = .ok outputs ∧
      ∀ next ∈ outputs, ∃ groups : List
        (GadgetServices.CertifiedGroup timing env (VerifiedResources.factoryDemand [])),
        List.Forall₂ (fun i group ↦ GuardedCallContracts.CallEvidence timing env
          (VerifiedResources.factoryDemand []) (fun i ↦ interface (4000 * i) 4000)
          (fun _ ↦ Protocol.initial []) (fun i ↦ batchLanguage n (2 * i) (4000 * i))
          (fun i ↦ summary (4000 * i) 4000) i group ∧ BatchChildren n i group)
          (List.range n) groups ∧
        Reifies next.quantum.2 (groups.flatMap GadgetServices.CertifiedGroup.ops) ∧
        (∀ axis time, GadgetServices.load groups axis time ≤
          MachineContract.capacity NestedResources.supply axis) ∧
        WholeTraceSSA.check env (groups.flatMap GadgetServices.CertifiedGroup.ops) = true ∧
        ∃ certificate : VerifiedResources.Certificate timing env NestedResources.supply [] 1
          (Materialize.asProgram (groups.flatMap GadgetServices.CertifiedGroup.ops)),
          certificate.ledger.peak ≤ 1 ∧ TextResourceAudit.completionNs timing env
            (groups.flatMap GadgetServices.CertifiedGroup.ops) ≤ 4000 * n := by
  obtain ⟨outputs, traced, physical⟩ := NestedResources.complete_physical_resources n state
  refine ⟨memory_peak 0 4000 n (by decide +kernel), outputs,
    by simpa only [NestedResources.current_source] using traced, ?_⟩
  intro next member
  obtain ⟨delta, permitted, history⟩ := NestedResources.source_produces
    (SystemPhysicalInstrument.leaf GuardRead.arena) n _ _ traced next member
  have sameHistory : next.quantum.2 = delta := by
    simpa only [attach, List.nil_append] using history
  obtain ⟨groups, evidence, reified, reserved, _⟩ :=
    program_calls n next.quantum.2 (sameHistory ▸ permitted)
  obtain ⟨ops, image, ssa, certificate, peak, completion, _⟩ := physical next member
  have sameOps := SystemPathReification.unique image reified
  refine ⟨groups, List.Forall₂.imp
    (fun i group localProof ↦ ⟨localProof, batch_group_children n i group localProof⟩) evidence,
    reified, ?_, ?_⟩
  · intro axis time
    apply ((ReservationAdmission.parentFits_sound reserved).2.2 axis time).trans
    unfold GadgetServices.Reservation.load
    split
    · exact NestedResources.profile_fits axis
    · exact Nat.zero_le _
  · rw [← sameOps]
    exact ⟨ssa, certificate, peak, completion⟩

theorem slack_still_locked :
    (CallMemory.certify timing env [.call (summary 0 4000),
      .primitive (pulse 3900)] [(.data, 0)]).isSome = false := by decide +kernel

theorem early_next_call_rejected :
    (CallMemory.certify timing env [.call (summary 0 4000), .call (summary 3999 4000)]
      [(.data, 0)]).isSome = false := by decide +kernel

#verify_clean entry_ready
#verify_clean returned_empty
#verify_clean return_valid
#verify_clean sense_within
#verify_clean batch_within
#verify_clean sense_opaque
#verify_clean batch_opaque
#verify_clean calls_eq
#verify_clean memory
#verify_clean memory_peak
#verify_clean source_call_shapes
#verify_clean batch_children
#verify_clean program_calls
#verify_clean batch_group_children
#verify_clean actual_source_admission
#verify_clean slack_still_locked
#verify_clean early_next_call_rejected
end FormalRV.Examples.GuardedInstrument.NestedCalls
