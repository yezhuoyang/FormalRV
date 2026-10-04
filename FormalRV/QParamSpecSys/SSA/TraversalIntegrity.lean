import FormalRV.QParamSpecSys.SSA.ProtocolSSA

/-! Exact traversal counts derived from the existing expansion relation. These quantify over
unbounded natural trip counts: no machine-word arithmetic or enumeration is used in the proof.
-/
namespace FormalRV.QParamSpecSys.TraversalIntegrity
open FormalRV.System.SysProg FormalRV.QEC.Parametric Materialize
set_option autoImplicit false

theorem primitive_trips_length {gadgets : List SysGadget} {globals locals : Bindings}
    {active : List String} {offset first step : Nat} {binder : String} {op : SysOp}
    {indices : List Nat} {ops : List SysOp}
    (trips : Trips gadgets globals locals active offset binder first step (.op op) indices ops) :
    ops.length = indices.length := by
  induction indices generalizing ops with
  | nil => cases trips; rfl
  | cons index tail ih =>
    cases trips with
    | cons trip rest => cases trip; simp [ih rest]

theorem primitive_loop_length {gadgets : List SysGadget} {globals locals : Bindings}
    {active : List String} {offset : Nat} {binder : String} {lo hi : IdxExpr} {period : Time}
    {op : SysOp} {ops : List SysOp}
    (expanded : Expands gadgets globals locals active offset
      (.forRange binder lo hi period (.op op)) ops) :
    ops.length = hi.eval (envOf (locals ++ globals)) - lo.eval (envOf (locals ++ globals)) := by
  cases expanded with
  | loop closed trips => simpa using primitive_trips_length trips

/-- A retained primitive before a loop cannot make an omitted loop look like a complete trace. -/
theorem prefixed_loop_length {gadgets : List SysGadget} {globals locals : Bindings}
    {active : List String} {offset : Nat} {binder : String} {lo hi : IdxExpr} {period : Time}
    {headOp op : SysOp} {ops : List SysOp}
    (expanded : Expands gadgets globals locals active offset
      (.seq (.op headOp) (.forRange binder lo hi period (.op op))) ops) :
    ops.length = 1 + (hi.eval (envOf (locals ++ globals)) -
      lo.eval (envOf (locals ++ globals))) := by
  cases expanded with
  | seq first second => cases first; simp [primitive_loop_length second, Nat.add_comm]

/-- In particular, the compiler regression's 2^63-trip loop cannot become one prefix operation. -/
theorem overflowing_loop_not_skipped {gadgets : List SysGadget} {globals : Bindings}
    {fuel : Nat} {headOp op : SysOp} {ops : List SysOp}
    (expanded : materialize fuel globals gadgets
      (.seq (.op headOp) (.forRange "i" (.lit 0) (.pow (.lit 2) (.lit 63))
        ⟨.lit 1, .ns⟩ (.op op))) = some ops) : ops.length ≠ 1 := by
  have count := prefixed_loop_length (materialize_sound expanded).2
  norm_num [nexpr_eval] at count
  omega

#verify_clean primitive_trips_length
#verify_clean primitive_loop_length
#verify_clean prefixed_loop_length
#verify_clean overflowing_loop_not_skipped
end FormalRV.QParamSpecSys.TraversalIntegrity
