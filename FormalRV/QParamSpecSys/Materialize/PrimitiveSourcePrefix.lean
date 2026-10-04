import FormalRV.QParamSpecSys.Materialize.Materialize

/-! Keep a literal primitive prefix separate from its structured continuation. The
source rule follows the original right spine and never expands a loop or a call. -/
namespace FormalRV.QParamSpecSys.PrimitiveSourcePrefix
open FormalRV.System.SysProg Materialize
set_option autoImplicit false

def split : SysProg → List SysOp × SysProg
  | .seq (.op op) rest => let (ops, tail) := split rest; (op :: ops, tail)
  | other => ([], other)

def attach (ops : List SysOp) (tail : SysProg) : SysProg :=
  ops.foldr (fun op rest ↦ .seq (.op op) rest) tail

theorem reconstruct (program : SysProg) : attach (split program).1 (split program).2 = program := by
  induction program with
  | seq left right ihLeft ihRight =>
    cases left <;> simp only [split, attach, List.foldr_nil, List.foldr_cons] at *
    exact congrArg (SysProg.seq _) ihRight
  | _ => rfl

theorem source {gadgets : List SysGadget} {globals locals : Bindings}
    {active : List String} {epoch : Nat} (ops : List SysOp) {tail : SysProg} {rest : List SysOp}
    (closed : ∀ op ∈ ops, opClosed (locals ++ globals) op = true)
    (suffix : Expands gadgets globals locals active epoch tail rest) :
    Expands gadgets globals locals active epoch (attach ops tail)
      (ops.map (instantiateOp (locals ++ globals) epoch) ++ rest) := by
  induction ops with
  | nil => exact suffix
  | cons op ops ih =>
    have first : Expands gadgets globals locals active epoch (.op op)
        [instantiateOp (locals ++ globals) epoch op] := .op (closed op (List.mem_cons_self ..))
    simpa only [attach, List.foldr_cons, List.map_cons, List.cons_append, List.nil_append]
      using Expands.seq first (ih (fun other member ↦ closed other (List.mem_cons_of_mem _ member)))

#verify_clean reconstruct
#verify_clean source
end FormalRV.QParamSpecSys.PrimitiveSourcePrefix
