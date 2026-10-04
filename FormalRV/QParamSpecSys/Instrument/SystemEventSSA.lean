import FormalRV.QParamSpecSys.Instrument.SystemPotentialSSA
import FormalRV.QParamSpecSys.SSA.CursorSSA

/-! Historical identity contracts on the executor's actual scoped events. Each instruction uses
the canonical WholeTraceSSA projection, including factory workspace and classical writes.
This avoids scalar reification when proving a parametric source inventory. It proves historical
uniqueness only; execution success, quantum correctness and machine admission remain separate. -/
namespace FormalRV.QParamSpecSys.SystemEventSSA

open List FormalRV.System.SysProg WholeTraceSSA SystemInstrument SystemInstrumentTrace
open FormalRV.QParamPPM.Instrument
set_option autoImplicit false

def births (events : List Event) : List Identity :=
  events.flatMap (fun event ↦ identities event.environment [event.instruction])

structure Contract (base width : Fin 6 → Nat) (events : List Event) : Prop where
  unique : (births events).Nodup
  bounded : ∀ key ∈ births events, Inside base width key

/-- Event order interleaves quantum and classical births; the canonical checker groups them.
Their histories differ only by permutation, so they express the same uniqueness property. -/
theorem uniform_history (env : Environment) (offset : Nat) (ops : List SysOp) :
    (identities env ops).Perm (births (ops.map (fun op ↦ (⟨env, offset, op⟩ : Event)))) := by
  simpa [births, identities, allocations, ProtocolSSA.writes, List.flatMap_map,
    List.map_flatMap, Function.comp_def] using
    List.flatMap_append_perm ops
      (fun op ↦ (Lifetimes.allocationKeys env op ++ Lifetimes.workspaceKeys env op).map quantum)
      (fun op ↦ (Protocol.recordKeys env op.writes).map classical)

theorem uniform_iff (env : Environment) (offset : Nat) (ops : List SysOp) :
    (births (ops.map (fun op ↦ (⟨env, offset, op⟩ : Event)))).Nodup ↔
      WholeTraceSSA.check env ops = true :=
  ⟨fun h ↦ WholeTraceSSA.complete ((uniform_history env offset ops).nodup_iff.mpr h),
    fun h ↦ (uniform_history env offset ops).nodup_iff.mp (WholeTraceSSA.checked h)⟩

/-- Existing local cursor certificates can be reused directly as scoped event contracts. -/
theorem of_cursor {env : Environment} {base width : CursorSSA.Cursor} {ops : List SysOp}
    (proved : CursorSSA.Certificate env base width ops) (offset : Nat) :
    Contract base width (ops.map (fun op ↦ (⟨env, offset, op⟩ : Event))) := by
  exact ⟨(uniform_iff env offset ops).mpr proved.ssa,
    fun key member ↦ proved.bounded key ((uniform_history env offset ops).mem_iff.mpr member)⟩

theorem subtrace {events full : List Event} (subset : events <+ full)
    (unique : (births full).Nodup) : (births events).Nodup :=
  unique.sublist (subset.flatMap _)

theorem append {base leftWidth rightWidth : Fin 6 → Nat} {left right : List Event}
    (a : Contract base leftWidth left) (b : Contract (base + leftWidth) rightWidth right) :
    Contract base (leftWidth + rightWidth) (left ++ right) := by
  have apart : List.Disjoint (births left) (births right) := by
    intro key hl hr
    have ha := a.bounded key hl
    have hb := b.bounded key hr
    change base key.space ≤ key.index ∧ key.index < base key.space + leftWidth key.space at ha
    change base key.space + leftWidth key.space ≤ key.index ∧ _ at hb
    omega
  constructor
  · simpa only [births, List.flatMap_append] using List.nodup_append.mpr ⟨a.unique, b.unique,
      fun _ ha _ hb same ↦ apart ha (same ▸ hb)⟩
  · intro key member
    simp only [births, List.flatMap_append] at member
    rcases List.mem_append.mp member with hl | hr
    · have bound := a.bounded key hl
      change base key.space ≤ key.index ∧
        key.index < base key.space + (leftWidth key.space + rightWidth key.space)
      unfold Inside at bound
      omega
    · have bound := b.bounded key hr
      change base key.space + leftWidth key.space ≤ key.index ∧
        key.index < base key.space + leftWidth key.space + rightWidth key.space at bound
      change base key.space ≤ key.index ∧
        key.index < base key.space + (leftWidth key.space + rightWidth key.space)
      omega

/-- Fixed-pitch frames separate arbitrary scoped child event histories, including retired names. -/
theorem loop (count : Nat) (base pitch : Fin 6 → Nat) (body : Nat → List Event)
    (locals : ∀ i < count,
      Contract (fun space ↦ base space + i * pitch space) pitch (body i)) :
    Contract base (fun space ↦ count * pitch space) ((List.range count).flatMap body) := by
  constructor
  · change (((List.range count).flatMap body).flatMap _).Nodup
    rw [List.flatMap_assoc]
    apply List.nodup_flatMap.mpr
    refine ⟨fun i hi ↦ (locals i (List.mem_range.mp hi)).unique, ?_⟩
    apply List.pairwise_iff_getElem.mpr
    intro i j hi hj ordered
    simp only [List.length_range] at hi hj
    simp only [List.getElem_range]
    intro key left right
    have a := (locals i hi).bounded key left
    have b := (locals j hj).bounded key right
    have gap := Nat.mul_le_mul_right (pitch key.space) ordered
    simp only [Inside, Nat.succ_mul] at a b gap
    omega
  · intro key member
    change key ∈ ((List.range count).flatMap body).flatMap _ at member
    rw [List.flatMap_assoc] at member
    obtain ⟨i, hi, member⟩ := List.mem_flatMap.mp member
    have bound := (locals i (List.mem_range.mp hi)).bounded key member
    have gap := Nat.mul_le_mul_right (pitch key.space) (List.mem_range.mp hi)
    simp only [Inside, Nat.succ_mul] at bound gap ⊢
    omega

/-- A source inventory certificate covers every actual successful branch of nested calls,
guards and loops using the existing executor theorem. No alternative execution is introduced. -/
theorem execution {α : Type*} (original : Leaf α) (gadgets : List SysGadget)
    (globals : Materialize.Bindings) (fuel : Nat) (env : Environment) (offset : Nat)
    (program : SysProg)
    (proved : (births (SystemPotentialSSA.executionInventory gadgets globals fuel
      env offset program)).Nodup)
    (state : State (α × List Event)) (outputs : List (State (α × List Event)))
    (success : execute (leaf original) gadgets globals fuel env offset program state = .ok outputs)
    (next : State (α × List Event)) (member : next ∈ outputs) :
    ∃ events, next.quantum.2 = state.quantum.2 ++ events ∧ (births events).Nodup := by
  obtain ⟨events, subset, history⟩ := SystemPotentialSSA.execution_covers original gadgets globals
    fuel env offset program state outputs success next member
  exact ⟨events, history, subtrace subset proved⟩

#verify_clean subtrace
#verify_clean uniform_history
#verify_clean uniform_iff
#verify_clean of_cursor
#verify_clean append
#verify_clean loop
#verify_clean execution

end FormalRV.QParamSpecSys.SystemEventSSA
