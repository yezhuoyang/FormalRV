import FormalRV.Examples.CompactGuardedFrames.NamedCaller
import FormalRV.Examples.CompactGuardedFrames.SerialAdmission
import FormalRV.QParamSpecSys.Guarded.GuardedAdmissionReuse

/-! Join recursive named-source evidence to the already-proved serial resource certificate.
Exact opaque actions and reservations reuse admission without replaying the caller. Exact
reification binds the physical execution and lower bound to the very same source path.
-/
namespace FormalRV.Examples.CompactGuardedFrames.NamedSerialAdmission
open FormalRV.System.SysProg FormalRV.QParamSpecSys
open SystemInstrumentTrace SystemInstrumentPaths GuardedBoundaryAssembly
open GuardedCallInterface GadgetServices
open SourceSSA (Variant period delay)
open SerialState (side pick)
open SerialCell (port)
set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 8000000

def indexed (n : Nat) (choices : Nat → Bool × Bool) (j : Nat) :
    Entry CellResources.timing (SourceSSA.scope n) (VerifiedResources.factoryDemand []) :=
  .call (NamedCell.implementation n (port (side j)) j (j * 3500) (pick choices j))

theorem entries_order (variant : Variant) (serial : variant ≠ .fast)
    (n : Nat) (choices : Nat → Bool × Bool) :
    (NamedCaller.block variant n choices).entries =
      (List.range (2 * n)).map (indexed n choices) := by
  change NamedCaller.entries variant n choices = _
  rw [List.map_eq_flatMap, CountedCallPaths.pairs]
  apply congrArg (fun body : Nat → List (Entry CellResources.timing (SourceSSA.scope n)
    (VerifiedResources.factoryDemand [])) ↦ (List.range n).flatMap body)
  funext i
  have even : side (2 * i) = false := by simp [side]
  have odd : side (2 * i + 1) = true := by simp [side]
  have halfEven : 2 * i / 2 = i := by omega
  have halfOdd : (2 * i + 1) / 2 = i := by omega
  dsimp only [NamedCaller.rowEntries, indexed, pick, port, period, delay]
  rw [if_neg serial, if_neg serial, even, odd, halfEven, halfOdd,
    show 2 * i * 3500 = i * 7000 by omega,
    show (2 * i + 1) * 3500 = i * 7000 + 3500 by omega]
  rfl

theorem actions (variant : Variant) (serial : variant ≠ .fast)
    (n : Nat) (choices : Nat → Bool × Bool) :
    (NamedCaller.block variant n choices).actions =
      GuardedClosedCallAssembly.actions SerialBoundaries.interfaces (2 * n) := by
  rw [Block.actions, entries_order variant serial]
  rw [← GuardedClosedCallBlocks.mapped_actions]
  simp only [List.map_map, Function.comp_def, indexed, Entry.action, NamedCell.returned,
    GuardedClosedCallAssembly.summaries, SerialBoundaries.interfaces]

theorem reservations (variant : Variant) (serial : variant ≠ .fast)
    (n : Nat) (choices : Nat → Bool × Bool) :
    (NamedCaller.block variant n choices).groups.map CertifiedGroup.reservation =
      (List.range (2 * n)).map (fun j ↦ (SerialBoundaries.interfaces j).reservation) := by
  rw [Block.groups, entries_order variant serial]
  simp only [List.map_map]
  rfl

theorem closed_actions (variant : Variant) (serial : variant ≠ .fast)
    (n : Nat) (choices : Nat → Bool × Bool) :
    ClosedOperationEnvironment.actionsClosed (NamedCaller.block variant n choices).actions =
      true := by
  rw [Block.actions, entries_order variant serial]
  simp [ClosedOperationEnvironment.actionsClosed, List.all_map, indexed, Entry.action]

theorem every_path (variant : Variant) (serial : variant ≠ .fast) (n : Nat)
    (trace : List Event)
    (permitted : SystemExecutionPaths.language (SourceSSA.output variant).gadgets
      (SourceSSA.globals n) 1 (SourceSSA.scope n) 0 (SourceSSA.output variant).body trace) :
    Nonempty (SystemGuardProgram.Plan CellResources.timing
      (SystemGuardRegistry.Admitted CellResources.timing (SourceSSA.output variant).gadgets
        (SourceSSA.globals n) 1) (SourceSSA.scope n) 0 [] (SourceSSA.output variant).body []) ∧
    ∃ block : Block CellResources.timing (SourceSSA.scope n)
        (VerifiedResources.factoryDemand []) trace,
      GuardedBoundaryHierarchy.Layout CellResources.timing (SourceSSA.output variant).gadgets
        (SourceSSA.globals n) (NamedCell.specs variant) (VerifiedResources.factoryDemand [])
        1 [] 0 (SourceSSA.output variant).body trace block.entries ∧
      WholeTraceSSA.check CellResources.env block.ops = true ∧
      ∃ admitted : Admission block (VerifiedResources.dataInputs 2)
          (Specifications.supply variant) 3 (period variant * n),
        ∃ checked : VerifiedResources.Certificate CellResources.timing CellResources.env
            (Specifications.supply variant) [] 2 (Materialize.asProgram block.ops),
          checked.ops = block.ops ∧ max checked.ledger.peak admitted.memory.final.peak ≤ 3 ∧
          AuthoredResourceSpec.Budget.check ⟨4, period variant * n⟩ checked = true ∧
          ∀ (program : SysProg) (candidate : VerifiedResources.Certificate CellResources.timing
            CellResources.env (Specifications.supply variant) [] 2 program),
            ProgramResourceBounds.SameInstructions block.ops candidate.ops →
              2 ≤ candidate.ledger.peak ∧
                700 * n ≤ TextResourceAudit.completionNs CellResources.timing
                  CellResources.env candidate.ops := by
  obtain ⟨choices, rfl⟩ := SourceChoices.every_path variant n trace permitted
  obtain ⟨guards, old, evidence, oldActions, ssa, admitted, checked,
      exactOps, peak, budget, lower⟩ := SerialAdmission.every_path variant serial n _ permitted
  let block := NamedCaller.block variant n choices
  have sameActions : block.actions = old.actions :=
    (actions variant serial n choices).trans oldActions.symm
  have closed : ClosedOperationEnvironment.actionsClosed old.actions = true := by
    rw [← sameActions]
    exact closed_actions variant serial n choices
  have sameReservations : block.groups.map CertifiedGroup.reservation =
      old.groups.map CertifiedGroup.reservation :=
    (reservations variant serial n choices).trans
      (GuardedCallContracts.evidence_reservations evidence).symm
  let moved := GuardedAdmissionReuse.admission admitted sameActions closed sameReservations
  have sameOps : old.ops = block.ops := SystemPathReification.unique old.exact block.exact
  have physical : ∃ proof : VerifiedResources.Certificate CellResources.timing CellResources.env
      (Specifications.supply variant) [] 2 (Materialize.asProgram old.ops),
      proof.ops = old.ops ∧ max proof.ledger.peak admitted.memory.final.peak ≤ 3 ∧
        AuthoredResourceSpec.Budget.check ⟨4, period variant * n⟩ proof = true :=
    ⟨checked, exactOps, peak, budget⟩
  rw [sameOps] at physical
  obtain ⟨proof, exactOps, peak, budget⟩ := physical
  refine ⟨guards, block, NamedCaller.selected variant n choices, ?_, moved, proof,
    exactOps, peak, budget, ?_⟩
  · rw [← sameOps]
    exact ssa
  · rw [← sameOps]
    exact lower

theorem admitted_for_every_count (variant : Variant) (serial : variant ≠ .fast) (n : Nat) :
    ∃ trace, SystemExecutionPaths.language (SourceSSA.output variant).gadgets
      (SourceSSA.globals n) 1 (SourceSSA.scope n) 0 (SourceSSA.output variant).body trace ∧
      ∃ block : Block CellResources.timing (SourceSSA.scope n)
          (VerifiedResources.factoryDemand []) trace,
        GuardedBoundaryHierarchy.Layout CellResources.timing (SourceSSA.output variant).gadgets
          (SourceSSA.globals n) (NamedCell.specs variant) (VerifiedResources.factoryDemand [])
          1 [] 0 (SourceSSA.output variant).body trace block.entries ∧
        ∃ admitted : Admission block (VerifiedResources.dataInputs 2)
            (Specifications.supply variant) 3 (period variant * n),
          ∃ checked : VerifiedResources.Certificate CellResources.timing CellResources.env
              (Specifications.supply variant) [] 2 (Materialize.asProgram block.ops),
            checked.ops = block.ops ∧ max checked.ledger.peak admitted.memory.final.peak ≤ 3 ∧
              AuthoredResourceSpec.Budget.check ⟨4, period variant * n⟩ checked = true := by
  have permitted := SourceChoices.permitted variant n (fun _ ↦ (false, false))
  obtain ⟨_, block, source, _, admitted, checked, exactOps, peak, budget, _⟩ :=
    every_path variant serial n _ permitted
  exact ⟨_, permitted, block, source, admitted, checked, exactOps, peak, budget⟩

#verify_clean entries_order
#verify_clean actions
#verify_clean reservations
#verify_clean closed_actions
#verify_clean every_path
#verify_clean admitted_for_every_count
end FormalRV.Examples.CompactGuardedFrames.NamedSerialAdmission
