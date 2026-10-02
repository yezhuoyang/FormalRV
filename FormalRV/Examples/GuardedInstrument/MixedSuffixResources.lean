import FormalRV.Examples.GuardedInstrument.MixedSuffixState

/-! Complete canonical physical certificates for every permitted mixed guarded source path.
Local decoded-record contracts supply the actual protocol returns. The same interleaved
source operations supply memory, machine reservations, timing and mandatory-work evidence. -/
namespace FormalRV.Examples.GuardedInstrument.MixedSuffixResources
open FormalRV.System.SysProg FormalRV.QParamSpecSys
open SystemInstrumentPaths SystemInstrumentTrace GadgetServices GuardedCallInterface
open NestedState MixedSuffixAssembly
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 16000000

def legal (op : SysOp) : Bool := VerifiedResources.supported env op &&
  VerifiedResources.factoryFits timing env [] op && MachineContract.timed timing env op

theorem call_legal (n i : Nat) (group : CertifiedGroup timing env (VerifiedResources.factoryDemand []))
    (evidence : GuardedCallContracts.CallEvidence timing env (VerifiedResources.factoryDemand [])
      interfaces (fun _ ↦ Protocol.initial []) (callLanguage n)
      (GuardedMixedCallAssembly.summaries interfaces) i group) : group.ops.all legal = true := by
  obtain ⟨events, permitted, implementation, rfl, _⟩ := evidence
  obtain ⟨service, _⟩ := NestedServices.batch_service n (2 * i) (ticks i) events permitted
  change implementation.body.ops.all legal = true
  rw [SystemPathReification.unique implementation.body.reifies service.reifies]
  apply List.all_eq_true.mpr
  intro op member
  simp only [legal, List.all_eq_true.mp service.supported op member,
    List.all_eq_true.mp service.factoryFits op member, List.all_eq_true.mp service.timed op member]
  rfl

theorem suffix_legal (i : Nat) : (suffix i).ops.all legal = true := by
  apply List.all_eq_true.mpr
  intro op member
  obtain ⟨j, _, rfl⟩ := List.mem_map.mp member
  rfl

theorem interleaved_legal (n : Nat) (indices : List Nat)
    (groups : List (CertifiedGroup timing env (VerifiedResources.factoryDemand [])))
    (evidence : List.Forall₂ (GuardedCallContracts.CallEvidence timing env
      (VerifiedResources.factoryDemand []) interfaces (fun _ ↦ Protocol.initial [])
      (callLanguage n) (GuardedMixedCallAssembly.summaries interfaces)) indices groups) :
    ((GuardedMixedCallAssembly.interleave suffix indices groups).flatMap CertifiedGroup.ops).all
      legal = true := by
  induction evidence with
  | nil => rfl
  | @cons i group indices groups head tail ih =>
      simp only [GuardedMixedCallAssembly.interleave, List.flatMap_cons, List.all_append,
        call_legal n i group head, suffix_legal i, ih, Bool.and_self]

theorem certified_path (n : Nat) (events : List Event)
    (permitted : MixedSuffixAssembly.programLanguage n events) :
    ∃ ops, Reifies events ops ∧
      ∃ certificate : VerifiedResources.Certificate timing env NestedResources.supply [] 1
          (Materialize.asProgram ops), certificate.ledger.peak ≤ 1 ∧
        TextResourceAudit.completionNs timing env ops ≤ ticks n ∧
        MixedSuffixWork.decoderWork ops = 2000 * n ∧
        MixedSuffixWork.volume ops = 7 * n + n / 2 := by
  obtain ⟨state, returned⟩ := MixedSuffixState.program_contract n _ _
    MixedSuffixState.initially_ready events permitted
  obtain ⟨calls, evidence, reified, admitted, _⟩ := assembled n events permitted
  have same := SystemPathReification.unique state.reifies reified
  have valid : state.ops.all legal = true := by
    rw [same]
    exact interleaved_legal n (List.range n) calls evidence
  have supported : state.ops.all (VerifiedResources.supported env) = true := by
    apply List.all_eq_true.mpr
    intro op member
    have each := List.all_eq_true.mp valid op member
    simp only [legal, Bool.and_eq_true] at each
    exact each.1.1
  have factoryFits : state.ops.all (VerifiedResources.factoryFits timing env []) = true := by
    apply List.all_eq_true.mpr
    intro op member
    have each := List.all_eq_true.mp valid op member
    simp only [legal, Bool.and_eq_true] at each
    exact each.1.2
  have timed : state.ops.all (MachineContract.timed timing env) = true := by
    apply List.all_eq_true.mpr
    intro op member
    have each := List.all_eq_true.mp valid op member
    simp only [legal, Bool.and_eq_true] at each
    exact each.2
  have reservations : ∀ axis time,
      load (GuardedMixedCallAssembly.interleave suffix (List.range n) calls) axis time ≤
        MachineContract.capacity NestedResources.supply axis := by
    intro axis time
    have bounded := (ReservationAdmission.parentFits_sound admitted).2.2 axis time
    apply bounded.trans
    unfold Reservation.load
    split
    · exact NestedResources.profile_fits axis
    · exact Nat.zero_le _
  obtain ⟨closed, complete⟩ := ready_closed _ _ _ _ returned.1
  let certificate := ExecutionComposition.verified state.execution supported factoryFits closed complete
    (machine_check_of_reservations _ (List.Perm.of_eq same) NestedResources.supply reservations
      1 (by decide +kernel) timed)
  obtain ⟨decoded, traffic⟩ := MixedSuffixWork.path_facts n events permitted state.ops state.reifies
  exact ⟨state.ops, state.reifies, certificate, state.execution.peakBound,
    MixedSuffixWork.path_window n events permitted state.ops state.reifies, decoded, traffic⟩

def skippedBatch (n i : Nat) : List Event := (List.range 2).flatMap fun j ↦
  NestedState.events n (2 * i + j) (ticks i + j * 2000) false
def skippedPath (n : Nat) : List Event :=
  (List.range n).flatMap (fun i ↦ skippedBatch n i ++ tailEvents n i)

theorem skipped_permitted (n : Nat) : MixedSuffixAssembly.programLanguage n (skippedPath n) := by
  apply SystemPathChoices.trips_selected
  intro i _
  refine ⟨skippedBatch n i, tailEvents n i, ?_, rfl, rfl⟩
  apply SystemPathChoices.trips_selected
  intro j _
  exact ⟨_, _, rfl, ⟨_, _, rfl, ⟨_, _, rfl, Or.inl rfl, rfl⟩, rfl⟩, rfl⟩

theorem nonempty_certificate_domain (n : Nat) :
    ∃ ops, Reifies (skippedPath n) ops ∧
      Nonempty (VerifiedResources.Certificate timing env NestedResources.supply [] 1
        (Materialize.asProgram ops)) := by
  obtain ⟨ops, reified, certificate, _⟩ := certified_path n _ (skipped_permitted n)
  exact ⟨ops, reified, ⟨certificate⟩⟩

theorem authored_bounds (events : List Event)
    (permitted : MixedSuffixAssembly.programLanguage 3 events) :
    ∃ ops, Reifies events ops ∧
      ∃ certificate : VerifiedResources.Certificate timing env NestedResources.supply [] 1
          (Materialize.asProgram ops), certificate.ledger.peak ≤ 1 ∧
        TextResourceAudit.completionNs timing env ops ≤ 13000 ∧
        ∀ body (candidate : VerifiedResources.Certificate timing env NestedResources.supply [] 1 body),
          ProgramResourceBounds.SameInstructions ops candidate.ops →
          1 ≤ candidate.ledger.peak ∧
            6000 ≤ TextResourceAudit.completionNs timing env candidate.ops := by
  obtain ⟨ops, reified, certificate, peak, time, _⟩ := certified_path 3 events permitted
  refine ⟨ops, reified, certificate, peak, time, ?_⟩
  intro body candidate same
  have lower := MixedSuffixWork.every_schedule 3 events permitted ops reified NestedResources.supply
    body candidate same _ (Nat.le_refl _)
  exact ⟨lower.1, by simpa only [NestedResources.supply, Nat.one_mul] using lower.2.1⟩

#verify_clean call_legal
#verify_clean suffix_legal
#verify_clean interleaved_legal
#verify_clean certified_path
#verify_clean skipped_permitted
#verify_clean nonempty_certificate_domain
#verify_clean authored_bounds
end FormalRV.Examples.GuardedInstrument.MixedSuffixResources
