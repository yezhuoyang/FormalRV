import FormalRV.Compile.Validation.ValidationTraversal
import FormalRV.Compile.Validation.ValidatedSurgery
import FormalRV.Compile.Code.RotationPrimitive

/-!
# Independent execution view of the QEC tree

This module gives an independent execution view of the actual QEC tree (`expand`, `run`, `denote`).
Canonical measurements retain their complete protocol. Calls resolve the target gadget table,
evaluate actuals before binding formals, and rebase the four resource namespaces (`Context`). Loops
expand only in this finite semantic view; the input tree and emitted program remain parametric.
Exhaustion and unsupported instructions are errors, including instructions outside a recognized
protocol.
-/

namespace FormalRV.Compile.TargetExecution

open FormalRV.QParamQEC.Syntax
open FormalRV.Compile.TranslationValidation
open FormalRV.Compile.ValidationTraversal

structure Context where
  environment : Environment := {}
  frame : CallFrame := {}
  logicalFamily : String := "LogicalAncilla"

/-- A decoded pair denotes its public XOR, after internal outcomes have been marginalized. -/
abbrev Pair := Nat × Nat

structure Rotation where
  negative : Bool
  exponent : Nat
  magic : Nat
  ancilla : Pair
  records : Pair
  rounds : Nat
  commuting : Bool
  factors : List GroundFactor
  deriving DecidableEq

inductive Action where
  | measurement (environment : Environment) (protocol : Protocol)
  | rotation (request : Rotation)
  | frame (factors : List GroundFactor)
  | conditional (pair : Pair) (factors : List GroundFactor)
  | preparation (species : FormalRV.QParamPPM.MagicSpecies) (family : String) (band : Pair)

def Context.target (ctx : Context) (factors : LTarget) : List GroundFactor :=
  groundTarget ctx.environment (ctx.frame.target ctx.logicalFamily factors)

def Context.selector (ctx : Context) : CSel → Except String Pair
  | .bits .cRec band _ => .ok ((offsetBand ctx.frame.record band).at ctx.environment)
  | _ => .error "execution: expected an explicit decoded outcome pair"

private def require (test : Bool) (message : String) : Except String Unit :=
  if test then .ok () else .error message

/-- Interpret the target calling convention without consulting a source gadget or source body. -/
def called (gadgets : List Gadget) (ctx : Context) (name : String)
    (args : List FormalRV.QEC.Parametric.IdxExpr) : Except String (Context × Gadget) := do
  let some gadget := gadgets.find? fun g ↦ g.gname == name
    | throw "execution: undeclared target gadget"
  let arity := gadget.gformals.length - 7
  require (gadget.gformals.length == arity + 7 && args.length == arity + 7)
    "execution: invalid target call arity"
  let scalarNames ← (gadget.gformals.take arity).mapM fun formal ↦ match formal with
    | .idx name => pure name
    | _ => throw "execution: a source scalar position contains a family formal"
  require ((gadget.gformals.drop arity).take 5 == hiddenScalarFormals.map Formal.idx)
    "execution: target resource-base formals are out of order"
  let [.fam dataCode _ dataFamily, .fam ancillaCode _ logicalFamily] :=
      gadget.gformals.drop (arity + 5)
    | throw "execution: missing target family formals"
  require (dataCode == ancillaCode && dataFamily == ctx.environment.dataFamily &&
      logicalFamily == ctx.logicalFamily)
    "execution: unsupported target family renaming or differing code types"
  let [database, physical, logical, syndrome, record, .var actualData, .var actualLogical] :=
      args.drop arity
    | throw "execution: target family actuals must be identifiers"
  require (actualData == dataFamily && actualLogical == logicalFamily)
    "execution: target family actuals differ from their declarations"
  let values := (args.take arity).map ctx.environment.eval
  let bases := [database, physical, logical, syndrome, record].map ctx.environment.eval
  return ({ ctx with
    environment := { ctx.environment with
      vars := scalarNames.zip values ++ hiddenScalarFormals.zip bases ++ ctx.environment.vars }
    frame := {
      physical := ctx.frame.physical + ctx.environment.eval physical
      logical := ctx.frame.logical + ctx.environment.eval logical
      syndrome := ctx.frame.syndrome + ctx.environment.eval syndrome
      record := ctx.frame.record + ctx.environment.eval record } }, gadget)

/-- A finite interpreter with separate syntax-depth and call-depth budgets. No source syntax
guides protocol recognition or selects the body of a target call. -/
def expand (gadgets : List Gadget) : Nat → Nat → Context → List Prog →
    Except String (List Action)
  | 0, _, _, _ => .error "execution: target syntax-depth budget exhausted"
  | budget + 1, fuel, ctx, input => do
      match input with
      | [] => return []
      | _ =>
        match readPrefix input with
        | some (raw, rest) =>
            let tail ← expand gadgets budget fuel ctx rest
            return .measurement ctx.environment (ctx.frame.protocol ctx.logicalFamily raw) :: tail
        | none =>
          match input with
          | .stmt (.ppmRot r) :: rest =>
              return .rotation {
                negative := r.rneg
                exponent := ctx.environment.eval r.rexp
                magic := ctx.environment.eval r.rmagic
                ancilla := (offsetBand ctx.frame.physical r.ranc).at ctx.environment
                records := (offsetBand ctx.frame.record r.rbits).at ctx.environment
                rounds := ctx.environment.eval r.rrounds
                commuting := r.rcommuting
                factors := ctx.target r.raxis } :: (← expand gadgets budget fuel ctx rest)
          | .stmt (.frame factors) :: rest =>
              return .frame (ctx.target factors) :: (← expand gadgets budget fuel ctx rest)
          | .stmt (.condFrame [selector] factors) :: rest =>
              let pair ← ctx.selector selector
              return .conditional pair (ctx.target factors) ::
                (← expand gadgets budget fuel ctx rest)
          | .stmt (.alloc .logical allocation) :: .stmt delivery :: rest =>
              let species ← match delivery with
                | .magic .tState count (some band) => do
                    require (band == allocation && ctx.environment.eval count == 1)
                      "execution: mismatched T delivery allocation"
                    pure FormalRV.QParamPPM.MagicSpecies.tState
                | .magic .cczState count (some band) => do
                    require (band == allocation && ctx.environment.eval count == 1)
                      "execution: mismatched CCZ delivery allocation"
                    pure FormalRV.QParamPPM.MagicSpecies.cczState
                | .prepState .yPlus band => do
                    require (band == allocation) "execution: mismatched Y delivery allocation"
                    pure FormalRV.QParamPPM.MagicSpecies.yState
                | _ => throw "execution: logical allocation lacks a recognized state delivery"
              return .preparation species ctx.logicalFamily
                ((offsetBand ctx.frame.logical allocation).at ctx.environment) ::
                (← expand gadgets budget fuel ctx rest)
          | .forRange loopVar lo hi body :: rest =>
              let lower := ctx.environment.eval lo
              let upper := ctx.environment.eval hi
              let bodies ← (List.range (upper - lower)).mapM fun offset ↦
                expand gadgets budget fuel { ctx with environment := { ctx.environment with
                  vars := (loopVar, lower + offset) :: ctx.environment.vars } } body.spine
              return bodies.flatten ++ (← expand gadgets budget fuel ctx rest)
          | .call name args :: rest =>
              match fuel with
              | 0 => throw "execution: target call-depth budget exhausted"
              | fuel + 1 =>
                  let (inside, gadget) ← called gadgets ctx name args
                  let body ← expand gadgets budget fuel inside gadget.gbody.spine
                  return body ++ (← expand gadgets budget (fuel + 1) ctx rest)
          | _ => throw "execution: unsupported instruction or incomplete canonical protocol"

structure State (α : Type*) where
  quantum : α
  outcomes : Pair → Bool

def State.write (state : State α) (pair : Pair) (outcome : Bool) : State α :=
  { state with outcomes := fun other ↦ if other = pair then outcome else state.outcomes other }

@[simp] theorem State.write_same (state : State α) (pair : Pair) (outcome : Bool) :
    (state.write pair outcome).outcomes pair = outcome := by simp [State.write]

theorem State.write_other (state : State α) (pair other : Pair) (outcome : Bool)
    (h : other ≠ pair) : (state.write pair outcome).outcomes other = state.outcomes other := by
  simp [State.write, h]

abbrev Step (α : Type*) := State α → List (State α)

def run (leaf : Action → Step α) : List Action → Step α
  | [], state => [state]
  | action :: rest, state => (leaf action state).flatMap (run leaf rest)

def denote (leaf : Action → Step α) (gadgets : List Gadget) (budget fuel : Nat)
    (ctx : Context) (program : Prog) (state : State α) : Except String (List (State α)) :=
  (expand gadgets budget fuel ctx program.spine).map fun instructions ↦ run leaf instructions state

theorem run_append (leaf : Action → Step α) (left right : List Action) (state : State α) :
    run leaf (left ++ right) state = (run leaf left state).flatMap (run leaf right) := by
  induction left generalizing state with
  | nil => simp [run]
  | cons action rest ih =>
      simp only [List.cons_append, run, List.flatMap_assoc]
      congr 1
      funext next
      exact ih next

variable {d : Type*} [Fintype d] [DecidableEq d]

/-- Execute actual target observables and selectors. A preparation remains an explicit typed
delivery interpretation; no fidelity or synthesis property is silently assumed. -/
noncomputable def densityLeaf (model : OperatorModel d) (code : CodeBlock)
    (delivery : FormalRV.QParamPPM.MagicSpecies → String → Pair → Step (Matrix d d ℂ)) :
    Action → Step (Matrix d d ℂ)
  | .measurement environment protocol, state =>
      let plan := protocol.plan model code environment
      let output := protocol.merged.mout.at environment
      [false, true].map fun b ↦
        { state.write (output.2 - 2, output.2) b with
          quantum := FormalRV.QEC.Semantics.CanonicalSurgery.runRepeatedThenParents
            (List.replicate plan.parentRounds plan.parents).flatten plan.precedingRounds
            plan.observable state.quantum b }
  | .rotation request, state =>
      let U := FormalRV.PauliRotation.rotOf
        (RotationPrimitive.angle request.negative request.exponent)
        (model.product code request.factors)
      [{ state with quantum := U * state.quantum * U.conjTranspose }]
  | .frame factors, state =>
      let F := model.product code factors
      [{ state with quantum := F * state.quantum * F.conjTranspose }]
  | .conditional pair factors, state =>
      let F := model.product code factors
      [{ state with quantum := if state.outcomes pair then
          F * state.quantum * F.conjTranspose else state.quantum }]
  | .preparation species family band, state => delivery species family band state

#verify_clean State.write_other
#verify_clean run_append

end FormalRV.Compile.TargetExecution
