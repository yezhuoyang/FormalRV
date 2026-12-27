import FormalRV.Compile.FileCertificate.SparseReplayQuantum
import FormalRV.Compile.FileCertificate.CertifiedFuel
import FormalRV.Examples.CompilerExport.ParameterGapFixture

/-! Actual OCaml parameter-branch allocation gaps. Both branch outcomes are checked, including
the preparation and measurement after their join. No target allocation is rewritten. -/
namespace FormalRV.CompilerExportTests.ParameterGap

open FormalRV.Compile FormalRV.QParamPPM
open TranslationValidation AddressedPauliMatrix ParameterGapFixture
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

def code := target.codes[0]
def environment (n : Fin 2) : Environment := { vars := [("n", n.val)] }
def body := source.progBody.getD .nop
def expanded (n : Fin 2) := SourceExecution.expand source.gadgets 8
  (CheckedExecution.sourceContext (environment n)) body
def decoded (n : Fin 2) := GuardedTargetExecution.expand target.gadgets 32 8
  (CheckedExecution.targetContext (environment n)) target.body.spine
def tree (n : Fin 2) := (decoded n).toOption.getD .skip
def initialCursor (n : Fin 2) := DynamicFileStructure.initialCursor (environment n)
def checked (n : Fin 2) := SparseReplay.certifyAll code target.mergedDecls
  [initialCursor n] (expanded n) (tree n)

theorem decoded_exact : ∀ n, decoded n = .ok (tree n) := by
  intro n
  fin_cases n <;> rfl
theorem accepted : ∀ n, (checked n).isSome = true := by decide +kernel
def certificate (n : Fin 2) := (checked n).get (accepted n)

theorem old_matcher_refused : ∀ n,
    (DynamicReplayProducer.certifyAll code target.mergedDecls
      [initialCursor n] (expanded n) (tree n)).isSome = false := by decide +kernel

def place : Placement := fun address _ ↦ address.2
def inventory : List GroundFactor :=
  [("LogicalAncilla", 0, 0, .z), ("LogicalAncilla", 1, 0, .z),
    ("LogicalAncilla", 2, 0, .z)]

theorem layout : layoutValid 3 code.n place inventory = true := by decide +kernel
theorem block_accepted : (LogicalEncoderSearch.generate code).toOption.isSome = true :=
  by decide +kernel
def block := (LogicalEncoderSearch.generate code).toOption.get block_accepted

theorem header : ∀ n,
    (ValidationTraversal.validateHeader source target (environment n)).isOk = true :=
  by decide +kernel
theorem scope : ∀ n, DynamicFileScope.check source target (environment n)
    (expanded n) (tree n) = true := by decide +kernel
theorem source_bounds : ∀ n, CanonicalPreparation.check 0 2 (expanded n) = true :=
  by decide +kernel
theorem actions : ∀ n, (GuardedTargetExecution.atoms (tree n)).all
    (DynamicFileStructure.checkAction code 3 place inventory) = true := by decide +kernel

theorem entry_accepted : ∀ n,
    (CursorLogicalLayout.generate code 0 2 inventory (initialCursor n).ports).toOption.isSome =
      true := by decide +kernel
def entry (n : Fin 2) :=
  (CursorLogicalLayout.generate code 0 2 inventory (initialCursor n).ports).toOption.get
    (entry_accepted n)

theorem ready (n : Fin 2) : CursorReachability.Available code 0 2 inventory (initialCursor n) := by
  refine ⟨⟨by change "LogicData" ≠ "LogicalAncilla"; decide, ?_⟩, ⟨entry n⟩⟩
  intro source port h
  cases h

theorem reserved_three : ∀ n, ∀ cursor ∈ (certificate n).after, cursor.reserved = 3 :=
  by decide +kernel

theorem tail_binding : ∀ n, ∀ cursor ∈ (certificate n).after,
    cursor.addressing.ancilla 1 = some ("LogicalAncilla", 2, 0) := by decide +kernel

def mapAtoms (f : TargetExecution.Action → TargetExecution.Action) :
    GuardedTargetExecution.Action → GuardedTargetExecution.Action
  | .skip => .skip
  | .atom action => .atom (f action)
  | .seq first second => .seq (mapAtoms f first) (mapAtoms f second)
  | .guard selectors inside => .guard selectors (mapAtoms f inside)

def reuseBands : TargetExecution.Action → TargetExecution.Action
  | .preparation species family _ => .preparation species family (0, 1)
  | action => action

def wrongSpecies : TargetExecution.Action → TargetExecution.Action
  | .preparation _ family band => .preparation .cczState family band
  | action => action

def wrongSize : TargetExecution.Action → TargetExecution.Action
  | .preparation species family band => .preparation species family (band.1, band.2 + 1)
  | action => action

theorem mutations_refused : ∀ n, ∀ mutation ∈ [reuseBands, wrongSpecies, wrongSize],
    (SparseReplay.certifyAll code target.mergedDecls [initialCursor n] (expanded n)
      (mapAtoms mutation (tree n))).isSome = false := by
  intro n mutation member
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl
  all_goals fin_cases n <;> decide +kernel

def guardedCursor (n : Fin 2) :=
  { initialCursor n with records := (initialCursor n).records.bind .c 0 (8, 9) }

def guarded (n : Fin 2) := SparseReplay.certifyAll code target.mergedDecls [guardedCursor n]
  (.guard (CheckedExecution.sourceContext (environment n)) ⟨.lit 0, .c⟩ (expanded n))
  (.guard [(8, 9)] (tree n))

theorem guarded_accepted : ∀ n, (guarded n).isSome = true := by decide +kernel

/-- Wrapping the actual gap-containing tree in a runtime guard keeps the skipped branch's
ports inactive and its entry selector intact, while both branches reserve through slot 3. -/
theorem guarded_states : ∀ n,
    (((guarded n).get (guarded_accepted n)).after.map
      (fun cursor ↦ (cursor.reserved, cursor.addressing.ancilla 1, cursor.records.lookup .c 0))) =
        [(3, some ("LogicalAncilla", 2, 0), some (0, 2)), (3, none, some (8, 9))] :=
  by intro n; fin_cases n <;> rfl

theorem actual_quantum (n : Fin 2) (initial : CReg → Nat → Bool)
    (state : GuardedObservation.State (Density 3))
    (hs : DynamicPreparationSimulation.AtCursor
      (AddressedExecution.GlobalSpace code 3 place inventory) (initialCursor n) state) :
    let leaf := SparseReplay.quantumLeaf layout block
    let observation := SparseReplay.observation (dataCapacity := 0) (sourceWidth := 2)
      layout block initial
    let outputs := (certificate n).plan.run leaf state
    GuardedTargetExecution.denote leaf target.gadgets 32 8
        (CheckedExecution.targetContext (environment n)) target.body state.physical =
      .ok (outputs.map GuardedObservation.State.physical) ∧
    Instrument.eval (CanonicalPreparation.sourceLeaf 0 2) source.gadgets 8
        (CheckedExecution.sourceContext (environment n)) body (observation state) =
      .ok (outputs.map observation) := by
  have result := (certificate n).quantum_correct layout block initial (source_bounds n)
    (actions n) (fun c hc ↦ by simpa only [List.mem_singleton.mp hc] using! ready n)
    state ⟨by simp only [List.mem_singleton]; exact hs.1, hs.2⟩
  constructor
  · change (decoded n).map (fun t ↦ GuardedTargetExecution.run _ t state.physical) = _
    rw [decoded_exact]
    exact congrArg Except.ok result.1.symm
  · rw [← SourceExecution.run_expand]
    exact result.2.1

theorem actual_quantum_fuel (n : Fin 2) (budget fuel : Nat) (hb : 32 ≤ budget) (hf : 8 ≤ fuel)
    (initial : CReg → Nat → Bool) (state : GuardedObservation.State (Density 3))
    (hs : DynamicPreparationSimulation.AtCursor
      (AddressedExecution.GlobalSpace code 3 place inventory) (initialCursor n) state) :
    let leaf := SparseReplay.quantumLeaf layout block
    let observation := SparseReplay.observation (dataCapacity := 0) (sourceWidth := 2)
      layout block initial
    let outputs := (certificate n).plan.run leaf state
    GuardedTargetExecution.denote leaf target.gadgets budget fuel
        (CheckedExecution.targetContext (environment n)) target.body state.physical =
      .ok (outputs.map GuardedObservation.State.physical) ∧
    Instrument.eval (CanonicalPreparation.sourceLeaf 0 2) source.gadgets fuel
        (CheckedExecution.sourceContext (environment n)) body (observation state) =
      .ok (outputs.map observation) := by
  dsimp only
  rw [TargetFuel.denote_le _ _ _ _ hb hf (decoded_exact n) state.physical,
    SourceFuel.eval_le _ _ _ _ (CertifiedFuel.checked_ready (source_bounds n)) hf]
  exact actual_quantum n initial state hs

#verify_clean decoded_exact
#verify_clean accepted
#verify_clean old_matcher_refused
#verify_clean layout
#verify_clean block_accepted
#verify_clean header
#verify_clean scope
#verify_clean source_bounds
#verify_clean actions
#verify_clean entry_accepted
#verify_clean ready
#verify_clean reserved_three
#verify_clean tail_binding
#verify_clean mutations_refused
#verify_clean guarded_accepted
#verify_clean guarded_states
#verify_clean actual_quantum
#verify_clean actual_quantum_fuel

end FormalRV.CompilerExportTests.ParameterGap
