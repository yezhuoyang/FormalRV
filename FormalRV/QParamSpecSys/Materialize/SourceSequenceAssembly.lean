import FormalRV.QParamSpecSys.Materialize.Materialize

/-! Attach an existing source suffix to a saved sequence without opening any primitive
implementation. Source bracketing and list bracketing are changed together. -/
namespace FormalRV.QParamSpecSys.SourceSequenceAssembly
open FormalRV.System.SysProg Materialize
set_option autoImplicit false

theorem append_three {gadgets : List SysGadget} {globals locals : Bindings}
    {active : List String} {epoch : Nat} {a b c tail : SysProg} {front rest : List SysOp}
    (first : Expands gadgets globals locals active epoch (.seq a (.seq b c)) front)
    (last : Expands gadgets globals locals active epoch tail rest) :
    Expands gadgets globals locals active epoch (.seq a (.seq b (.seq c tail)))
      (front ++ rest) := by
  cases first with
  | seq aFirst remaining =>
    cases remaining with
    | seq bFirst cFirst =>
      simpa only [List.append_assoc] using
        Expands.seq aFirst (Expands.seq bFirst (Expands.seq cFirst last))

#verify_clean append_three
end FormalRV.QParamSpecSys.SourceSequenceAssembly
