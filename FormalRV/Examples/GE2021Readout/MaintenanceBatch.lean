import FormalRV.Examples.GE2021Round.RepetitionServices

/-! A maintenance batch closes its own extraction records with the atomic decoder used by
the compiled readout. Protocol execution works for any positive batch size. Machine admission
additionally requires the declared bits to fit the decoder window; with the fixed machine this
allows at most three rounds per batch. The extraction proof is reused without replaying it. -/
namespace FormalRV.Examples.GE2021Readout.MaintenanceBatch
open FormalRV.System.SysProg FormalRV.QEC.Parametric QParamSpecSys GE2021Round Resource
open ClosedExecutionEpoch MachineContract GadgetServices
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 16000000
set_option Elab.async false

def decoder (n : Nat) : SysOp where
  kind := .decodeSyndrome (.lit n)
  qubits := []
  reads := [⟨.lit 0, .lit (728 * n - 1), .syndrome⟩]
  startAt := ⟨.lit (353800 * n), .ns⟩

def operations (n : Nat) := Repetition.operations n ++ [decoder n]
def finish (n : Nat) := 353800 * n + 12000
noncomputable def prior (n : Nat) := (Repetition.all_counts n).choose

theorem prefix_ready (n : Nat) : ReadyBoundary LeafExecution.inputs (353800 * n) 1358
    (prior n).memoryAfter (prior n).protocolAfter :=
  (Repetition.all_counts n).choose_spec.1

theorem prefix_records (n : Nat) :
    (prior n).protocolAfter.records.length = 728 * n := by
  rw [prior, (Repetition.all_counts n).choose_spec.2]
  exact Repetition.record_count n

theorem prefix_bounds (n : Nat) : ∀ record ∈ (prior n).protocolAfter.records,
    record.key.1 = .syndrome ∧ record.key.2 < 728 * n ∧ record.readyAt ≤ 353800 * n := by
  intro record member
  rw [prior, (Repetition.all_counts n).choose_spec.2] at member
  exact RepetitionDecode.records_bounds n record member

theorem decoder_step (n : Nat) (positive : 0 < n) :
    Protocol.step timing program.env (prior n).protocolAfter (decoder n) =
      some (ProtocolDecoderAssembly.decoded timing program.env
        (prior n).protocolAfter (decoder n)) := by
  have count := prefix_records n
  have covered := ProtocolDecoderAssembly.record_range (prior n).protocolAfter.records
    .syndrome 0 (728 * n)
    (ProtocolSSA.run_unique (prior n).protocol (by decide +kernel)) count
    (fun record member ↦ ⟨(prefix_bounds n record member).1, Nat.zero_le _,
      by simpa only [Nat.zero_add] using (prefix_bounds n record member).2.1⟩)
  have width : (⟨.lit 0, .lit (728 * n - 1), .syndrome⟩ : RecordBand).lenOf program.env =
      728 * n := by simp [RecordBand.lenOf, nexpr_eval]; omega
  apply ProtocolDecoderAssembly.step timing program.env (prior n).protocolAfter
    (decoder n) (.lit n) rfl positive
  · exact ProtocolBandValidity.single program.env _ (by rw [width]; omega)
  · simpa only [decoder, Protocol.recordKeys, List.flatMap_cons, List.flatMap_nil,
      List.append_nil, Protocol.bandKeys, width, nexpr_eval] using covered.symm
  · intro empty
    simp only [empty, List.length_nil] at count
    omega
  · rfl
  · rfl
  · exact fun record member ↦ (prefix_bounds n record member).2.2
  · exact (prefix_ready n).protocolClock

noncomputable def saved (n : Nat) (positive : 0 < n) :
    ExecutionComposition.Certificate timing program.env (operations n)
      (Lifetimes.initial LeafExecution.inputs) (Protocol.initial []) 1358 where
  memoryAfter := {(prior n).memoryAfter with lastStart := 353800 * n}
  protocolAfter := ProtocolDecoderAssembly.decoded timing program.env
    (prior n).protocolAfter (decoder n)
  lifetime := by
    have step := PassiveExecution.step (timing := timing) (env := program.env)
      (Lifetimes.run_live_le_peak (Lifetimes.initial_live_le_peak _) (prior n).lifetime)
      (op := decoder n) ⟨rfl, rfl, rfl, rfl⟩ rfl (by change 0 < 12000; decide +kernel)
      (prefix_ready n).memoryClock
    rw [operations, Lifetimes.run_append, (prior n).lifetime, Option.bind_some]
    simp only [Lifetimes.run, step, Option.bind_some]
    rfl
  protocol := by
    rw [operations, Protocol.run_append, (prior n).protocol, Option.bind_some]
    simp only [Protocol.run, decoder_step n positive, Option.bind_some]
  peakBound := (prior n).peakBound

theorem boundary (n : Nat) (positive : 0 < n) :
    Boundary LeafExecution.inputs (finish n) 1358
      (saved n positive).memoryAfter (saved n positive).protocolAfter := by
  refine ⟨(prefix_ready n).keys, ?_, ?_, (prefix_ready n).sane,
    (prefix_ready n).peak, ?_, ProtocolDecoderAssembly.complete _ _ _ _⟩
  · intro lease member
    exact ((prefix_ready n).ready lease member).trans (Nat.le_add_right _ _)
  · exact Nat.le_add_right _ _
  · exact Nat.le_add_right _ _

theorem records_bounds (n : Nat) (positive : 0 < n) :
    ∀ record ∈ (saved n positive).protocolAfter.records,
      record.key.1 = .syndrome ∧ record.key.2 < 728 * n := by
  intro record member
  obtain ⟨original, present, rfl⟩ := List.mem_map.mp member
  exact ⟨(prefix_bounds n original present).1, (prefix_bounds n original present).2.1⟩

theorem record_count (n : Nat) (positive : 0 < n) :
    (saved n positive).protocolAfter.records.length = 728 * n := by
  change ((prior n).protocolAfter.records.map _).length = _
  rw [List.length_map, prefix_records]

def decoderGroup (n : Nat) := PrimitiveServiceGroups.group timing program.env
  (VerifiedResources.factoryDemand []) (decoder n)
def groups (n : Nat) := (List.range n).map RepetitionServices.roundGroup ++ [decoderGroup n]

theorem exact_ops (n : Nat) : (groups n).flatMap CertifiedGroup.ops = operations n := by
  simp only [groups, List.flatMap_append, List.flatMap_map, List.flatMap_cons,
    List.flatMap_nil, List.append_nil]
  rfl

theorem ordered (n : Nat) : (groups n).Pairwise
    (fun a b ↦ a.reservation.finishNs ≤ b.reservation.startNs) := by
  rw [groups, List.pairwise_append]
  refine ⟨IterationResources.ordered_groups RepetitionServices.roundGroup n ?_, by simp, ?_⟩
  · intro i j earlier _
    change 353800 + 353800 * i ≤ 0 + 353800 * j
    omega
  · intro a member b last
    obtain ⟨i, present, rfl⟩ := List.mem_map.mp member
    have same := List.mem_singleton.mp last
    subst b
    have earlier := List.mem_range.mp present
    change 353800 + 353800 * i ≤ 353800 * n
    omega

/-- The capacity premise is work divided by time, not a syntactic limit on decoder input size. -/
theorem decoder_bandwidth (n bandwidth : Nat) (positive : 0 < n) :
    (decoderGroup n).reservation.profile.classicalBitsPerUs ≤ bandwidth ↔
      728 * n * 1000 ≤ bandwidth * 12000 := by
  change ratePerUs (bandBits program.env (decoder n).reads +
    bandBits program.env (decoder n).writes) 12000 + 0 ≤ bandwidth ↔ _
  have width : bandBits program.env (decoder n).reads +
      bandBits program.env (decoder n).writes = 728 * n := by
    simp [decoder, bandBits, RecordBand.lenOf, nexpr_eval]
    omega
  rw [width, Nat.add_zero, ratePerUs_le_iff _ _ _ (by decide +kernel)]

theorem three_round_limit (n : Nat) (positive : 0 < n) :
    (decoderGroup n).reservation.profile.classicalBitsPerUs ≤ 192 ↔ n ≤ 3 := by
  rw [decoder_bandwidth n 192 positive]
  omega

theorem reserved (n : Nat) (positive : 0 < n) (size : n ≤ 3) (axis : Axis) (time : Nat) :
    GadgetServices.load (groups n) axis time ≤ capacity supply axis := by
  apply sequential_load_bound _ (ordered n) axis time _
  intro group member
  rcases List.mem_append.mp member with call | final
  · obtain ⟨i, _, rfl⟩ := List.mem_map.mp call
    change LeafServices.profile.capacity axis ≤ capacity supply axis
    cases axis <;> decide +kernel
  · have same := List.mem_singleton.mp final
    subst group
    cases axis with
    | classical => exact (three_round_limit n positive).mpr size
    | decoders => change 1 ≤ 12; decide +kernel
    | ancilla =>
        change ratePerUs 0 12000 + 0 ≤ 20
        decide +kernel
    | gates => change 0 ≤ 96; omega
    | factories => change 0 ≤ 28; omega
    | routing => change 0 ≤ 12; omega

theorem timed (n : Nat) :
    (operations n).all (MachineContract.timed timing program.env) = true := by
  have calls := IterationResources.all_trips _ n _
    (fun i _ ↦ (RepetitionServices.call_static i).2.2)
  simp only [operations, List.all_append, List.all_cons, List.all_nil, Bool.and_true,
    Bool.and_eq_true]
  refine ⟨calls, ?_⟩
  change decide (0 < 12000) = true
  decide +kernel

/-- All machine service axes and the physical qubit capacity use the canonical checker. -/
theorem admitted (n : Nat) (positive : 0 < n) (size : n ≤ 3) :
    MachineContract.check timing program.env supply 1358 (operations n)
      (VerifiedResources.factoryDemand []) = true :=
  machine_check_of_reservations (groups n) ((exact_ops n).symm ▸ List.Perm.refl _) supply
    (reserved n positive size) 1358 (by decide +kernel) (timed n)

theorem completion (n : Nat) :
    TextResourceAudit.completionNs timing program.env (operations n) ≤ finish n := by
  apply (TextResourceAudit.completion_le_iff _ _ _ _).mpr
  rw [← exact_ops]
  have within := windows_within_parent (groups n) ⟨0, finish n, LeafServices.profile⟩ (by
    intro group member
    rcases List.mem_append.mp member with call | final
    · obtain ⟨i, index, rfl⟩ := List.mem_map.mp call
      have earlier := List.mem_range.mp index
      change 0 ≤ 0 + 353800*i ∧ 353800 + 353800*i ≤ finish n
      unfold finish
      omega
    · have same := List.mem_singleton.mp final
      subst group
      change 0 ≤ 353800*n ∧ 353800*n + 12000 ≤ finish n
      exact ⟨Nat.zero_le _, Nat.le_refl _⟩)
  exact fun window member ↦ (within window member).2

theorem supported (n : Nat) :
    (operations n).all (VerifiedResources.supported program.env) = true ∧
    (operations n).all (VerifiedResources.factoryFits timing program.env []) = true := by
  have calls := IterationResources.all_trips _ n _
    (fun i _ ↦ (RepetitionServices.call_static i).1)
  have factories := IterationResources.all_trips _ n _
    (fun i _ ↦ (RepetitionServices.call_static i).2.1)
  simp only [operations, List.all_append, List.all_cons, List.all_nil, Bool.and_true,
    Bool.and_eq_true]
  exact ⟨⟨calls, rfl⟩, ⟨factories, rfl⟩⟩

theorem returned (n : Nat) (positive : 0 < n) :
    VerifiedResources.closed (saved n positive).memoryAfter = true := by
  apply List.all_eq_true.mpr
  intro lease member
  have present : lease.key ∈ LeafExecution.inputs := by
    rw [← (boundary n positive).keys]
    exact List.mem_map.mpr ⟨lease, member, rfl⟩
  obtain ⟨index, _, equal⟩ := List.mem_map.mp present
  change (lease.key.1 == Reg.data) = true
  rw [← equal]
  rfl

/-- A complete physical resource certificate for the local batch, reusing the canonical rules.
Full source-call ownership, global SSA and caller source expansion remain separate obligations. -/
noncomputable def certificate (n : Nat) (positive : 0 < n) (size : n ≤ 3) :
    VerifiedResources.Certificate timing program.env supply [] 729
      (Materialize.asProgram (operations n)) :=
  ExecutionComposition.verified (saved n positive) (supported n).1 (supported n).2
    (returned n positive) (boundary n positive).complete (admitted n positive size)

theorem certificate_peak (n : Nat) (positive : 0 < n) (size : n ≤ 3) :
    (certificate n positive size).ledger.peak ≤ 1358 := (saved n positive).peakBound

#verify_clean decoder_step
#verify_clean saved
#verify_clean boundary
#verify_clean records_bounds
#verify_clean record_count
#verify_clean exact_ops
#verify_clean ordered
#verify_clean decoder_bandwidth
#verify_clean three_round_limit
#verify_clean reserved
#verify_clean timed
#verify_clean admitted
#verify_clean completion
#verify_clean supported
#verify_clean returned
#verify_clean certificate
#verify_clean certificate_peak
end FormalRV.Examples.GE2021Readout.MaintenanceBatch
