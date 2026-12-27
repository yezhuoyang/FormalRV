import FormalRV.QParamSpecSys.SourceAssembly.PrimitiveServiceGroups

/-!
# Saved expansions for primitive source regions

This module reuses a saved expansion for a source region containing primitive operations and loops
(`layout`, `block`, `exact_ops`). The syntactic boundary check `noCalls` rejects every call, so this
construction cannot erase an opaque callee. The resulting layout and registry are the source-service
evidence types.
-/
namespace FormalRV.QParamSpecSys.PrimitiveSourceAssembly
open FormalRV.System.SysProg FormalRV.QEC.Parametric Materialize PrimitiveServiceGroups
set_option autoImplicit false

def noCalls : SysProg → Bool
  | .skip | .op _ => true
  | .seq left right => noCalls left && noCalls right
  | .forRange _ _ _ _ body => noCalls body
  | .call _ _ _ | .guard _ _ => false

variable {timing : SysParams} {gadgets : List SysGadget} {globals locals : Bindings}
  {fields : List (String × Nat)} {extra : MachineContract.Axis → SysOp → Nat}
  {active : List String} {offset : Nat} {program : SysProg} {ops : List SysOp}

theorem layout (source : Expands gadgets globals locals active offset program ops)
    (primitive : noCalls program = true) :
    SourceServices.Layout timing gadgets globals fields extra locals active offset program
      (groups timing (envOf globals) extra ops) (ops.map CallMemory.Action.primitive) := by
  induction source using Expands.rec
      (motive_2 := fun locals active offset binder first step body indices ops _ ↦
        noCalls body = true →
          SourceServices.Trips timing gadgets globals fields extra locals active offset
            binder first step body indices (groups timing (envOf globals) extra ops)
            (ops.map CallMemory.Action.primitive)) with
  | skip => exact .skip
  | op closed => exact .op closed rfl
  | seq _ _ first second =>
      simp only [noCalls, Bool.and_eq_true] at primitive
      obtain ⟨left, right⟩ := primitive
      simpa only [groups, List.map_append] using!
        SourceServices.Layout.seq (first left) (second right)
  | loop closed _ trips => exact .loop closed (trips primitive)
  | call => simp [noCalls] at primitive
  | nil => exact .nil
  | cons _ _ first second =>
      rename_i primitive
      simpa only [groups, List.map_append] using!
        SourceServices.Trips.cons (first primitive) (second primitive)

def block (source : Expands gadgets globals locals active offset program ops)
    (primitive : noCalls program = true) :
    SourceServices.Block timing gadgets globals fields extra locals active offset program :=
  ⟨groups timing (envOf globals) extra ops, ops.map CallMemory.Action.primitive,
    layout source primitive, registry timing globals fields extra ops⟩

theorem exact_ops (source : Expands gadgets globals locals active offset program ops)
    (primitive : noCalls program = true) :
    (block (timing := timing) (fields := fields) (extra := extra) source primitive).groups.flatMap
      GadgetServices.CertifiedGroup.ops = ops := PrimitiveServiceGroups.exact_ops _ _ _ _

#verify_clean layout
#verify_clean block
#verify_clean exact_ops
end FormalRV.QParamSpecSys.PrimitiveSourceAssembly
