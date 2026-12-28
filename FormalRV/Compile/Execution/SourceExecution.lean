import FormalRV.QParamPPM.Instrument

/-!
# Finite verification actions for parametric PPM syntax

This module expands the actual parametric PPM syntax into finite verification `Action`s (`expand`).
The expansion is a proof device; the source and emitted programs retain their loops and gadget
calls. Each executable leaf keeps its own parameter, array and placement context, and runtime guards
remain guards (a `when` and its other arm `when !`), so an unresolved call in a branch that is not
taken does not become an eager expansion error. The interpreter `run` delegates every executable
leaf to an arbitrary `LeafAlgebra`, so unsupported operations are retained and can return the same
explicit leaf error as `Instrument.eval`. `run_expand` is exact equality with that interpreter,
including its branch order, record stores, call-depth fuel, placement and errors.
-/

namespace FormalRV.Compile.SourceExecution

open FormalRV.QParamPPM
open FormalRV.QParamPPM.Instrument
open FormalRV.Shor.Program.GateLang

/-- A verification execution tree, with source contexts attached before any leaf is run. -/
inductive Action where
  | skip
  | leaf (ctx : Context) (program : QParamPPMAST)
  | seq (first second : Action)
  | guard (ctx : Context) (site : CSite) (body : Action)
  | error (reason : Error)
  /-- The other arm of a guard: the body runs when the record is false (`when !m`).  Appended at the
  end, so that the earlier constructors keep their positions. -/
  | guardNot (ctx : Context) (site : CSite) (body : Action)

/-- Only sequencing parentheses and empty sequences are introduced by finite expansion. -/
def sequence : List Action → Action
  | [] => .skip
  | action :: rest => .seq action (sequence rest)

/-- Errors are actions, rather than errors of expansion: a false guard never executes one. -/
def run (leaf : LeafAlgebra α) : Action → Step α
  | .skip, s => pureStep s
  | .leaf ctx program, s => leaf ctx program s
  | .seq first second, s => follow (run leaf first s) (run leaf second)
  | .guard ctx site body, s =>
      if s.records site.reg (ctx.index site.idx) then run leaf body s else pureStep s
  | .error reason, _ => .error reason
  | .guardNot ctx site body, s =>
      if s.records site.reg (ctx.index site.idx) then pureStep s else run leaf body s

abbrev CallExpansion := Context → String → List GExpr → MapExpr → Action

/-- Structural expansion with an explicit call handler. Array expressions, loop bounds,
parameter branches, and placements use the same `Context` operations as the source semantics. -/
def expandBody (call : CallExpansion) (ctx : Context) : QParamPPMAST → Action
  | .nop => .skip
  | .app first second => .seq (expandBody call ctx first) (expandBody call ctx second)
  | .cond site body => .guard ctx site (expandBody call ctx body)
  | .condNot site body => .guardNot ctx site (expandBody call ctx body)
  | .embed off body => expandBody call (ctx.embedded off) body
  | .ite pred first second =>
      if pred.eval ctx.env ctx.aenv then expandBody call ctx first else expandBody call ctx second
  | .forRange name lo hi body => sequence ((List.range (ctx.index hi - ctx.index lo)).map
      fun i => expandBody call { ctx with env := (name, ctx.index lo + i) :: ctx.env } body)
  | .forRangeH name lo hi body => sequence ((List.range (ctx.index hi - ctx.index lo)).map
      fun i => expandBody call { ctx with env := (name, ctx.index lo + i) :: ctx.env } body)
  | .forRangeDown name hi body => sequence ((List.range (ctx.index hi)).reverse.map
      fun i => expandBody call { ctx with env := (name, i) :: ctx.env } body)
  | .call name args placement => call ctx name args placement
  | program => .leaf ctx program

/-- Call fuel counts resolved call depth, never loop trips. An exhausted or malformed call
keeps exactly the source interpreter's error, at its original execution position. -/
def expand (gadgets : PPMGadgetEnv) : Nat → Context → QParamPPMAST → Action
  | 0, ctx, program => expandBody (fun _ name _ _ => .error (.callFuel name)) ctx program
  | fuel + 1, ctx, program => expandBody (fun caller name args placement =>
      match gadgets.find? (fun g => g.name == name) with
      | none => .error (.missingGadget name)
      | some g =>
          if g.params.length = args.length then
            expand gadgets fuel (caller.called g args placement) g.body
          else .error (.callArity name g.params.length args.length)) ctx program

theorem run_sequence (leaf : LeafAlgebra α) (body : Nat → Action) (indices : List Nat) :
    run leaf (sequence (indices.map body)) =
      runIndices (fun i => run leaf (body i)) indices := by
  induction indices with
  | nil => rfl
  | cons i rest ih => simp only [List.map_cons, sequence, run, runIndices, ih]

theorem run_expandBody (leaf : LeafAlgebra α) (calls : CallExpansion)
    (callSemantics : CallAlgebra α)
    (hcall : ∀ ctx name args placement,
      run leaf (calls ctx name args placement) = callSemantics ctx name args placement)
    (ctx : Context) (program : QParamPPMAST) :
    run leaf (expandBody calls ctx program) = evalBody leaf callSemantics ctx program := by
  induction program generalizing ctx with
  | nop => rfl
  | app first second ihFirst ihSecond => simp only [expandBody, run, evalBody, ihFirst, ihSecond]
  | cond site body ih => simp only [expandBody, run, evalBody, ih]
  | embed off body ih => exact ih _
  | ite pred first second ihFirst ihSecond =>
      funext s
      simp only [expandBody, evalBody]
      split <;> simp only [ihFirst, ihSecond]
  | forRange name lo hi body ih =>
      simp only [expandBody, evalBody, run_sequence, ih]
  | forRangeH name lo hi body ih =>
      simp only [expandBody, evalBody, run_sequence, ih]
  | forRangeDown name hi body ih =>
      simp only [expandBody, evalBody, run_sequence, ih]
  | call name args placement => exact hcall ctx name args placement
  | gate g => rfl
  | rot r => rfl
  | meas q c => rfl
  | measP factors site => rfl
  | frameP factors => rfl
  | frameC factors => rfl
  | prepMagic kind site => rfl
  | ppmRot negative factors exponent magic ancLo ancHi bitLo bitHi => rfl
  | parityC binder count source predicate site => rfl
  | prepAutoCcz site => rfl
  | condNot site body ih => simp only [expandBody, run, evalBody, ih]

/-- Faithful expansion for every source AST, parameter and array environment, placement,
runtime record state, and finite call budget. No leaf quantum correctness is assumed here. -/
theorem run_expand (leaf : LeafAlgebra α) (gadgets : PPMGadgetEnv) (fuel : Nat)
    (ctx : Context) (program : QParamPPMAST) :
    run leaf (expand gadgets fuel ctx program) = eval leaf gadgets fuel ctx program := by
  induction fuel generalizing ctx program with
  | zero => exact run_expandBody leaf _ _ (by intros; rfl) ctx program
  | succ fuel ih =>
      apply run_expandBody
      intro caller name args placement
      cases gadgets.find? (fun g => g.name == name) with
      | none => rfl
      | some g =>
          dsimp only
          split
          · exact ih _ _
          · rfl

/-- A false runtime guard leaves every source register and quantum state untouched, even
when its expanded body contains a missing-call, exhausted-fuel, or unsupported-leaf error. -/
theorem run_guard_false (leaf : LeafAlgebra α) (ctx : Context) (site : CSite) (body : Action)
    (state : State α) (h : state.records site.reg (ctx.index site.idx) = false) :
    run leaf (.guard ctx site body) state = pureStep state := by
  simp only [run, h, Bool.false_eq_true, ↓reduceIte]

/-- A true record skips the body of the other arm, whatever its expansion holds. -/
theorem run_guardNot_true (leaf : LeafAlgebra α) (ctx : Context) (site : CSite) (body : Action)
    (state : State α) (h : state.records site.reg (ctx.index site.idx) = true) :
    run leaf (.guardNot ctx site body) state = pureStep state := by
  simp only [run, h, ↓reduceIte]

/-- Leaf syntax is never erased by this structural proof device. -/
theorem expand_leaf (gadgets : PPMGadgetEnv) (fuel : Nat) (ctx : Context)
    (program : QParamPPMAST) (h : IsLeaf program) :
    expand gadgets fuel ctx program = .leaf ctx program := by
  cases fuel <;> cases program <;> simp_all only [IsLeaf, expand, expandBody]

#verify_clean run_sequence
#verify_clean run_expandBody
#verify_clean run_expand
#verify_clean run_guard_false
#verify_clean run_guardNot_true
#verify_clean expand_leaf

end FormalRV.Compile.SourceExecution
