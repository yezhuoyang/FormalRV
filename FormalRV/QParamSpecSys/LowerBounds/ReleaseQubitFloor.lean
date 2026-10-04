import FormalRV.QParamSpecSys.Certificate.ProgramResourceBounds

/-! A release of distinct named qubits requires those identities to be live together.
It therefore supplies a space lower bound even for programs with no initial data. The bound
survives every admitted retiming and reordering; it never uses the emitted timestamps or peak. -/
namespace FormalRV.QParamSpecSys.ReleaseQubitFloor
open FormalRV.System.SysProg Lifetimes ProgramResourceBounds
set_option autoImplicit false

theorem step_release_unique {timing : SysParams} {env : String → Nat}
    {before after : Ledger} {op : SysOp} (legal : step timing env before op = some after) :
    (releasedKeys env op).Nodup := by
  have valid := step_valid legal
  simp only [validStep, Bool.and_eq_true] at valid
  have shape : shapeOK env op = true := valid.1.1.1.1.1
  cases kind : op.kind <;> simp only [releasedKeys, kind] <;> try exact List.nodup_nil
  simp only [shapeOK, kind, Bool.and_eq_true] at shape
  exact of_decide_eq_true shape.1.2

theorem step_release_width {timing : SysParams} {env : String → Nat}
    {before after : Ledger} {op : SysOp} (legal : step timing env before op = some after) :
    (releasedKeys env op).length ≤ before.live.length := by
  have subset : (releasedKeys env op).toFinset ⊆ (before.live.map Lease.key).toFinset := by
    intro key member
    obtain ⟨lease, live, owned, _⟩ := step_owned_ready legal
      (List.mem_append_right _ (List.mem_toFinset.mp member))
    exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨lease, live, owned⟩)
  have bound := Finset.card_le_card subset
  rw [List.toFinset_card_of_nodup (step_release_unique legal)] at bound
  exact bound.trans (by simpa only [List.length_map] using
    List.toFinset_card_le (l := before.live.map Lease.key))

theorem run_release_floor {timing : SysParams} {env : String → Nat}
    {ops : List SysOp} {before after : Ledger} (initial : before.live.length ≤ before.peak)
    (legal : run timing env ops before = some after) (op : SysOp) (member : op ∈ ops) :
    (releasedKeys env op).length ≤ after.peak := by
  induction ops generalizing before with
  | nil => simp at member
  | cons head tail ih =>
    simp only [run] at legal
    cases nextStep : step timing env before head with
    | none => simp [nextStep] at legal
    | some next =>
      simp only [nextStep, Option.bind_some] at legal
      rcases List.mem_cons.mp member with rfl | member
      · exact (step_release_width nextStep).trans
          (initial.trans ((step_peak_mono nextStep).trans (run_peak_mono legal)))
      · exact ih (step_live_le_peak nextStep) legal member

/-- Every independently certified schedule has enough space for each source release footprint. -/
theorem every_schedule_floor {timing : SysParams} {env : String → Nat}
    {supply : MachineContract.Supply} {factories : List VerifiedResources.FactoryFootprint}
    {dataWidth : Nat} {program : SysProg} {original : List SysOp}
    (candidate : VerifiedResources.Certificate timing env supply factories dataWidth program)
    (same : SameInstructions original candidate.ops) (op : SysOp) (member : op ∈ original) :
    (releasedKeys env op).length ≤ candidate.ledger.peak := by
  have widths : (candidate.ops.map fun o ↦ (releasedKeys env o).length).Perm
      (original.map fun o ↦ (releasedKeys env o).length) := by
    simpa only [List.map_map, Function.comp_def, withoutStart, releasedKeys] using
      same.map (fun o ↦ (releasedKeys env o).length)
  obtain ⟨other, present, equal⟩ := List.mem_map.mp
    (widths.mem_iff.mpr (List.mem_map.mpr ⟨op, member, rfl⟩))
  rw [← equal]
  exact run_release_floor (initial_live_le_peak _) candidate.lifetime other present

#verify_clean step_release_unique
#verify_clean step_release_width
#verify_clean run_release_floor
#verify_clean every_schedule_floor
end FormalRV.QParamSpecSys.ReleaseQubitFloor
