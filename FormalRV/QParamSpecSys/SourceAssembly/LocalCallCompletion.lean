import FormalRV.QParamSpecSys.SourceAssembly.PrimitiveSourceCompletion

/-! Compose saved call-completion proofs through source sequences and arbitrary loop counts.
The result is the canonical completion checker, including each opaque call's return event. -/
namespace FormalRV.QParamSpecSys.LocalCallCompletion
open FormalRV.System.SysProg Materialize SourceCompletion
set_option autoImplicit false

def usesOnly (allowed : String → Bool) : SysProg → Bool
  | .skip | .op _ => true
  | .seq a b => usesOnly allowed a && usesOnly allowed b
  | .forRange _ _ _ _ body => usesOnly allowed body
  | .call name _ _ => allowed name
  | .guard _ _ => false

/-- A local proof must close the original named call, not just its expanded instructions.
The deadline premise is about its actual trace; a callee must justify any additional span. -/
def Family (timing : SysParams) (gadgets : List SysGadget) (globals : Bindings)
    (fields : List (String × Nat)) (allowed : String → Bool) (depth : Nat) : Prop :=
  ∀ locals active offset name args time ops,
    allowed name = true → Expands gadgets globals locals active offset (.call name args time) ops →
    ∀ deadline, (∀ op ∈ ops, op.startAt.toNs (envOf globals) +
      opHoldNsAt timing (envOf globals) op.kind ≤ deadline) →
    ∀ fuel, depth < fuel → check timing gadgets globals fields fuel locals active offset
      (.call name args time) deadline = true

theorem assemble {timing : SysParams} {gadgets : List SysGadget} {globals locals : Bindings}
    {fields : List (String × Nat)} {allowed : String → Bool} {depth : Nat}
    {active : List String} {offset : Nat} {program : SysProg} {ops : List SysOp}
    (calls : Family timing gadgets globals fields allowed depth)
    (source : Expands gadgets globals locals active offset program ops) :
    usesOnly allowed program = true →
    ∀ deadline, (∀ op ∈ ops, op.startAt.toNs (envOf globals) +
      opHoldNsAt timing (envOf globals) op.kind ≤ deadline) →
    ∀ fuel, program.nodes + depth < fuel →
      check timing gadgets globals fields fuel locals active offset program deadline = true := by
  induction source using Expands.rec
      (motive_2 := fun locals active offset binder first step body indices ops _ ↦
        usesOnly allowed body = true → ∀ deadline,
        (∀ op ∈ ops, op.startAt.toNs (envOf globals) +
          opHoldNsAt timing (envOf globals) op.kind ≤ deadline) →
        ∀ fuel, body.nodes + depth < fuel → indices.all (fun j ↦
          check timing gadgets globals fields fuel ((binder, first+j) :: locals)
            active (offset+j*step) body deadline) = true) with
  | skip =>
      intro _ _ _ fuel enough
      cases fuel with
      | zero => omega
      | succ fuel => rfl
  | op closed =>
      intro _ deadline ends fuel enough
      cases fuel with
      | zero => omega
      | succ fuel => exact Bool.and_eq_true_iff.mpr ⟨closed, decide_eq_true (ends _ (by simp))⟩
  | @seq locals active offset a b left right _ _ first second =>
      intro allowed deadline ends fuel enough
      have parts := Bool.and_eq_true_iff.mp allowed
      cases fuel with
      | zero => omega
      | succ fuel =>
          apply CompletionAssembly.sequence
          · exact first parts.1 deadline (fun op member ↦ ends op (List.mem_append_left _ member))
              fuel (by change 1+a.nodes+b.nodes+depth < fuel+1 at enough; omega)
          · exact second parts.2 deadline (fun op member ↦ ends op (List.mem_append_right _ member))
              fuel (by change 1+a.nodes+b.nodes+depth < fuel+1 at enough; omega)
  | @loop locals active offset binder lo hi period body ops closed _ trips =>
      intro allowed deadline ends fuel enough
      cases fuel with
      | zero => omega
      | succ fuel =>
          apply CompletionAssembly.loop
          · exact closed
          · exact trips allowed deadline ends fuel
              (by change 1+body.nodes+depth < fuel+1 at enough; omega)
  | call fresh found closed body _ =>
      intro allowed deadline ends fuel enough
      exact calls _ _ _ _ _ _ _ allowed (.call fresh found closed body) deadline ends fuel
        (by omega)
  | nil => rfl
  | cons _ _ first second =>
      rename_i allowed deadline ends fuel enough
      exact Bool.and_eq_true_iff.mpr
        ⟨first allowed deadline (fun op member ↦ ends op (List.mem_append_left _ member)) fuel enough,
          second allowed deadline (fun op member ↦ ends op (List.mem_append_right _ member))
            fuel enough⟩

#verify_clean assemble
end FormalRV.QParamSpecSys.LocalCallCompletion
