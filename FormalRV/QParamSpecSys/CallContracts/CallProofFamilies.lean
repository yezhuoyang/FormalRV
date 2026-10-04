import FormalRV.QParamSpecSys.CallContracts.CallProofRegistry

/-! Executable parametric call registration. A family constructs the canonical local block,
including nested memory and service evidence. The existing exact-key registry checks the
proposed instance, and the existing caller assembler reuses it without opening the callee.
-/
namespace FormalRV.QParamSpecSys.CallProofFamilies
open FormalRV.System.SysProg SourceServices Materialize MachineContract CallProofRegistry
set_option autoImplicit false

structure Family (timing : SysParams) (gadgets : List SysGadget) (globals : Bindings)
    (fields : List (String × Nat)) (extra : Axis → SysOp → Nat) where
  Parameters : Type
  recognize : Key → Option Parameters
  admitted : Parameters → Bool
  entry : (parameters : Parameters) → admitted parameters = true →
    Entry timing gadgets globals fields extra

variable {timing : SysParams} {gadgets : List SysGadget} {globals : Bindings}
  {fields : List (String × Nat)} {extra : Axis → SysOp → Nat}

/-- Recognition alone cannot authorize a call: reuse the complete canonical key check. -/
def Family.lookup (family : Family timing gadgets globals fields extra) (key : Key) :
    Option (Block timing gadgets globals fields extra
      key.locals key.active key.offset key.program) := do
  let parameters ← family.recognize key
  if admitted : family.admitted parameters = true then
    CallProofRegistry.lookup [family.entry parameters admitted] key
  else none

def Family.regions (family : Family timing gadgets globals fields extra) :
    ProvenRegions timing gadgets globals fields extra
  | locals, active, offset, .call name args time =>
    family.lookup ⟨locals, active, offset, name, args, time.value, time.unit⟩
  | _, _, _, _ => none

theorem Family.registered (family : Family timing gadgets globals fields extra)
    (parameters : family.Parameters) (admitted : family.admitted parameters = true)
    (recognized : family.recognize (family.entry parameters admitted).key = some parameters) :
    family.lookup (family.entry parameters admitted).key =
      some (family.entry parameters admitted).block := by
  simp [Family.lookup, recognized, admitted, CallProofRegistry.lookup_head]

/-- Caller assembly needs positive fuel only; the local implementation is supplied by the family. -/
theorem Family.assemble (family : Family timing gadgets globals fields extra)
    (parameters : family.Parameters) (admitted : family.admitted parameters = true)
    (recognized : family.recognize (family.entry parameters admitted).key = some parameters)
    (fuel : Nat) :
    compileUsing timing gadgets globals fields extra family.regions (fuel + 1)
      (family.entry parameters admitted).key.locals (family.entry parameters admitted).key.active
      (family.entry parameters admitted).key.offset (family.entry parameters admitted).key.program =
        some (family.entry parameters admitted).block := by
  apply compileUsing_hit
  exact family.registered parameters admitted recognized

/-- The returned evidence carries exact source expansion, not a numeric summary. -/
theorem Family.source_exact (family : Family timing gadgets globals fields extra)
    (key : Key) (block : Block timing gadgets globals fields extra
      key.locals key.active key.offset key.program) (_hit : family.lookup key = some block) :
    Expands gadgets globals key.locals key.active key.offset key.program
      (block.groups.flatMap GadgetServices.CertifiedGroup.ops) := block.layout.expands

/-- A caller may use many separately proved gadget families in the same fixed context. -/
def regions (families : List (Family timing gadgets globals fields extra)) :
    ProvenRegions timing gadgets globals fields extra :=
  fun locals active offset program ↦ match families with
  | [] => none
  | first :: rest => (first.regions locals active offset program).orElse
      (fun _ ↦ regions rest locals active offset program)

theorem regions_head {first : Family timing gadgets globals fields extra}
    (rest : List (Family timing gadgets globals fields extra))
    {locals : Bindings} {active : List String} {offset : Nat} {program : SysProg}
    {block : Block timing gadgets globals fields extra locals active offset program}
    (hit : first.regions locals active offset program = some block) :
    regions (first :: rest) locals active offset program = some block := by
  simp [regions, hit]

#verify_clean Family.lookup
#verify_clean Family.registered
#verify_clean Family.assemble
#verify_clean Family.source_exact
#verify_clean regions
#verify_clean regions_head
end FormalRV.QParamSpecSys.CallProofFamilies
