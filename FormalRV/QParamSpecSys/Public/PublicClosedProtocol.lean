import FormalRV.QParamSpecSys.Public.PublicProtocolContract

/-! No-input, no-pending-output gadgets compose through their public record interfaces.
The saved local rule supplies decoding and routing correctness. Callers establish only
fresh record names, a ready clock and completion of their existing history. -/
namespace FormalRV.QParamSpecSys.PublicClosedProtocol
open FormalRV.System.SysProg Protocol PublicProtocolContract
set_option autoImplicit false

theorem return_complete {declaration : GadgetInterfaceSpec.Declaration} {env : String → Nat}
    {finish : Nat} {before after : State}
    (post : Return declaration env finish before after)
    (noInputs : declaration.reads = []) (noPending : declaration.pending = []) :
    complete after = true := by
  apply List.all_eq_true.mpr
  intro record member
  have output : record.key ∈ outputs declaration env := by
    have present := post.keys.mem_iff.mp (List.mem_map.mpr ⟨record, member, rfl⟩)
    simpa only [footprint, inputs, noInputs, recordKeys, List.flatMap_nil,
      List.nil_append] using present
  have status := post.pending record member output
  simp only [noPending, recordKeys, List.flatMap_nil, List.not_mem_nil, iff_false] at status
  cases kind : record.key.1 <;> cases decoded : record.decodedAt <;>
    simp_all [complete]

/-- Existing records survive exactly; the new record keys and decoding status are public.
An empty implementation is excluded explicitly because its clock is not overwritten. -/
theorem call {declaration : GadgetInterfaceSpec.Declaration} {timing : SysParams}
    {env : String → Nat} {start finish : Nat} {ops : List SysOp}
    (saved : Certificate declaration timing env start finish ops)
    (noInputs : declaration.reads = []) (noPending : declaration.pending = [])
    (nonempty : ops ≠ []) (before : State) (apart : Apart declaration env before)
    (clock : before.lastStart ≤ start) (closed : complete before = true) :
    ∃ after, run timing env ops before = some after ∧
      (after.records.map Record.key).Perm
        (before.records.map Record.key ++ outputs declaration env) ∧
      complete after = true ∧ after.lastStart ≤ finish := by
  have emptyInputs : inputs declaration env = [] := by
    simp only [inputs, noInputs, recordKeys, List.flatMap_nil]
  have entry : Entry declaration env start ⟨[], [], start⟩ := by
    refine ⟨?_, by simp, ?_, Nat.le_refl _⟩
    · simp only [List.map_nil, emptyInputs]; exact List.Perm.refl _
    · intro key member
      have present := saved.wellFormed.controls member
      rw [emptyInputs] at present
      exact False.elim (List.not_mem_nil present)
  obtain ⟨localAfter, ran, post⟩ := saved.localRule _ entry
  have lifted := ProtocolHistory.run_empty_entry ran (saved.separate apart) nonempty clock
  refine ⟨_, lifted, ?_, ?_, post.clock⟩
  · change (before.records ++ localAfter.records).map Record.key |>.Perm _
    rw [List.map_append]
    have keys := post.keys
    simp only [footprint, emptyInputs, List.nil_append] at keys
    exact keys.append_left _
  · rw [ProtocolHistory.complete_history, closed, return_complete post noInputs noPending]
    rfl

#verify_clean return_complete
#verify_clean call
end FormalRV.QParamSpecSys.PublicClosedProtocol
