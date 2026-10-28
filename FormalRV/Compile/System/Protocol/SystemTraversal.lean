import FormalRV.QParamSpecSys.Materialize.Materialize

/-!
# Local instruction transformations lifted through the system materializer

This module lifts a local instruction transformation (`Morphism`, applied by `program` and `gadget`)
through the existing finite system materializer. `expanded`, `declarations` and `materialized` cover
every syntax branch and preserve refusal, including guards and recursion. The two local obligations
concern closure and substitution; no expanded execution certificate is an input. This is a structural
traversal rule, not a quantum correctness theorem.
-/

namespace FormalRV.Compile.SystemTraversal
open FormalRV.System.SysProg FormalRV.QParamSpecSys Materialize

structure Morphism where
  op : SysOp → SysOp
  selector : RecordBand → RecordBand
  totals : Totals → Totals := id
  closed : ∀ bindings source, opClosed bindings (op source) = opClosed bindings source
  instantiate : ∀ bindings time source,
    instantiateOp bindings time (op source) = op (instantiateOp bindings time source)

def program (m : Morphism) : SysProg → SysProg
  | .skip => .skip
  | .op op => .op (m.op op)
  | .seq a b => .seq (program m a) (program m b)
  | .guard bands body => .guard (bands.map m.selector) (program m body)
  | .forRange binder lo hi period body => .forRange binder lo hi period (program m body)
  | .call name args time => .call name args time

def gadget (m : Morphism) (g : SysGadget) : SysGadget :=
  { g with body := program m g.body, totals := g.totals.map m.totals }

theorem collected {α : Type} (transform : SysOp → SysOp)
    (source target : α → Option (List SysOp)) (items : List α)
    (images : ∀ item, target item = (source item).map (List.map transform)) :
    collect target items = (collect source items).map (List.map transform) := by
  induction items with
  | nil => rfl
  | cons head rest ih =>
    simp only [collect, images, ih]
    cases source head <;> cases collect source rest <;> simp [List.map_append]

/-- Nested calls retain their table lookup, lexical argument scope, fuel and active-call stack. -/
theorem expanded (m : Morphism) (gadgets : List SysGadget) (globals : Bindings)
    (fuel : Nat) (locals : Bindings) (active : List String) (time : Nat) (source : SysProg) :
    expand (gadgets.map (gadget m)) globals fuel locals active time (program m source) =
      (expand gadgets globals fuel locals active time source).map (List.map m.op) := by
  induction fuel generalizing locals active time source with
  | zero => rfl
  | succ fuel ih =>
    cases source with
    | skip => rfl
    | op op =>
      simp only [program, expand, m.closed]
      split <;> simp [m.instantiate]
    | seq a b =>
      simp only [program, expand, ih]
      cases expand gadgets globals fuel locals active time a <;>
        cases expand gadgets globals fuel locals active time b <;> simp [List.map_append]
    | guard bands body => rfl
    | forRange binder lo hi period body =>
      simp only [program, expand]
      split
      · exact collected m.op _ _ _ (fun _ ↦ ih _ _ _ body)
      · rfl
    | call name args start =>
      simp only [program, expand]
      split
      · rfl
      · have found : (gadgets.map (gadget m)).find? (fun g ↦ g.name == name) =
            (gadgets.find? (fun g ↦ g.name == name)).map (gadget m) := by
          simp [List.find?_map, gadget, Function.comp_def]
        rw [found]
        cases lookup : gadgets.find? (fun g ↦ g.name == name) with
        | none => rfl
        | some child =>
          simp only [Option.map_some, Option.bind_some, gadget]
          dsimp
          split
          · exact ih _ _ _ child.body
          · rfl

theorem declarations (m : Morphism) (globals : Bindings) (gadgets : List SysGadget) :
    declarationsOK globals (gadgets.map (gadget m)) = declarationsOK globals gadgets := by
  simp [declarationsOK, List.map_map, List.all_map, gadget, Function.comp_def]

/-- The exact executable result transports, including `none`; unsupported work never disappears. -/
theorem materialized (m : Morphism) (fuel : Nat) (globals : Bindings)
    (gadgets : List SysGadget) (source : SysProg) :
    materialize fuel globals (gadgets.map (gadget m)) (program m source) =
      (materialize fuel globals gadgets source).map (List.map m.op) := by
  simp only [materialize, declarations]
  split
  · exact expanded m gadgets globals fuel [] [] 0 source
  · rfl

#verify_clean collected
#verify_clean expanded
#verify_clean declarations
#verify_clean materialized

end FormalRV.Compile.SystemTraversal
