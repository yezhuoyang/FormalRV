import FormalRV.QParamSpecSys.CallMemory.PrimitiveCallMemoryConverse
import FormalRV.QParamSpecSys.CallMemory.LocalCallContract
import FormalRV.QParamSpecSys.Certificate.ResourceReflection

/-! Reuse exact primitive ordering before inferring borrowed ports. Reflected key lists are
candidate data only; the local-input equality and any permutation must still be kernel checked. -/
namespace FormalRV.QParamSpecSys.BorrowedInputAssembly
open FormalRV.System.SysProg
set_option autoImplicit false

theorem canonical_order (env : String → Nat) (ops : List SysOp)
    (events : CallMemory.events env (ops.map CallMemory.Action.primitive) =
      ops.map CallMemory.Event.primitive) : CallLifetimeContract.ordered env ops = ops := by
  apply (List.map_inj_right (fun _ _ h ↦ CallMemory.Event.primitive.inj h)).mp
  exact (PrimitiveCallMemory.events_primitives env ops).symm.trans events

theorem local_inputs (env : String → Nat) (ops : List SysOp)
    (events : CallMemory.events env (ops.map CallMemory.Action.primitive) =
      ops.map CallMemory.Event.primitive) :
    SourceServices.localInputs env ops = CallLifetimeContract.borrowed env ops := by
  unfold SourceServices.localInputs
  rw [canonical_order env ops events]

/-- Only the identities consulted by the canonical borrowed-input fold. -/
structure Footprint where
  opened : List Lifetimes.Key
  required : List Lifetimes.Key
  deriving Lean.ToExpr

def project (env : String → Nat) (op : SysOp) : Footprint :=
  ⟨LifetimeFrame.opened env op, Lifetimes.usedKeys env op ++ Lifetimes.releasedKeys env op⟩

def infer (items : List Footprint) : List Lifetimes.Key :=
  ((items.foldl (fun (state : List Lifetimes.Key × List Lifetimes.Key) item ↦
    (state.1 ++ item.opened,
      state.2 ++ item.required.filter (fun key ↦ !state.1.contains key))) ([], [])).2).eraseDups

/-- Projection preserves the original inference algorithm, including first-use order. -/
theorem infer_project (env : String → Nat) (ops : List SysOp) :
    infer (ops.map (project env)) = CallLifetimeContract.borrowed env ops := by
  simp only [infer, List.foldl_map, project, CallLifetimeContract.borrowed]

open Lean Elab Command Term Meta
syntax "sys_keys " ident " := " term : command
elab_rules : command
  | `(sys_keys $name:ident := $input:term) => liftTermElabM do
    let type := toTypeExpr (List Lifetimes.Key)
    let expression ← Term.elabTermEnsuringType input type
    Term.synthesizeSyntheticMVarsNoPostponing
    let expression ← instantiateMVars expression
    let value ← unsafe Meta.evalExpr (List Lifetimes.Key) type expression
    Lean.addAndCompile (.defnDecl {
      name := (← getCurrNamespace) ++ name.getId, levelParams := [], type, value := toExpr value
      hints := .regular 0, safety := .safe })

syntax "sys_footprints " ident " := " term : command
elab_rules : command
  | `(sys_footprints $name:ident := $input:term) => liftTermElabM do
    let type := toTypeExpr (List Footprint)
    let expression ← Term.elabTermEnsuringType input type
    Term.synthesizeSyntheticMVarsNoPostponing
    let expression ← instantiateMVars expression
    let value ← unsafe Meta.evalExpr (List Footprint) type expression
    let root := (← getCurrNamespace) ++ name.getId
    let mut remaining := value
    let mut chunks : Array Expr := #[]
    while !remaining.isEmpty do
      let chunk := root ++ Name.mkSimple s!"chunk_{chunks.size}"
      Lean.addAndCompile (.defnDecl {
        name := chunk, levelParams := [], type, value := toExpr (remaining.take 64)
        hints := .regular 0, safety := .safe })
      chunks := chunks.push (mkConst chunk)
      remaining := remaining.drop 64
    let mut result := toExpr ([] : List Footprint)
    for chunk in chunks.reverse do
      result := mkApp3 (mkConst ``List.append [levelZero]) (mkConst ``Footprint) chunk result
    Lean.addAndCompile (.defnDecl {
      name := root, levelParams := [], type, value := result, hints := .regular 0, safety := .safe })

#verify_clean canonical_order
#verify_clean local_inputs
#verify_clean infer_project
end FormalRV.QParamSpecSys.BorrowedInputAssembly
