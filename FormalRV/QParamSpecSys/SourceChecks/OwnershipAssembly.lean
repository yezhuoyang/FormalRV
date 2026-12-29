import FormalRV.QParamSpecSys.SourceChecks.SourceOwnership
import FormalRV.QParamSpecSys.SourceChecks.CompletionAssembly

/-!
# Ownership certificates from checked local pieces

This module constructs the ownership certificate from checked local pieces through the tactics
`ownership_by_parts` and `source_expands_by_parts`, with `PrimitiveRegions`, `primitive_append`,
`ExposedTrips`, `exposed_nil` and `exposed_cons` as supporting facts. Every footprint stays tied to
a declarative `Expands` derivation. Primitive regions use the primitive-only ownership rule, and all
call boundaries keep the full `Safe` predicate. Physical resource admission is separate.
-/
namespace FormalRV.QParamSpecSys.OwnershipAssembly
open FormalRV.System.SysProg FormalRV.QEC.Parametric Materialize SourceOwnership

def PrimitiveRegions (regions : List Region) : Prop :=
  regions.all (fun region ↦ !region.isCall) = true

theorem primitive_append (a b : List Region)
    (left : PrimitiveRegions a) (right : PrimitiveRegions b) :
    PrimitiveRegions (a ++ b) := by
  unfold PrimitiveRegions at left right ⊢
  rw [List.all_append]
  exact Bool.and_eq_true_iff.mpr ⟨left, right⟩

def callHeader (globals locals : Bindings) (gadget : SysGadget)
    (args : List IdxExpr) (time : Time) : Bool :=
  args.length == gadget.formals.length && args.all (exprClosed (locals ++ globals)) &&
    exprClosed (locals ++ globals) time.value

def loopHeader (globals locals : Bindings) (lo hi : IdxExpr) (period : Time) : Bool :=
  exprClosed (locals ++ globals) lo && exprClosed (locals ++ globals) hi &&
    exprClosed (locals ++ globals) period.value

def firstIndex (globals locals : Bindings) (lo : IdxExpr) : Nat :=
  lo.eval (envOf (locals ++ globals))

def tripCount (globals locals : Bindings) (lo hi : IdxExpr) : Nat :=
  hi.eval (envOf (locals ++ globals)) - firstIndex globals locals lo

def tripStep (globals locals : Bindings) (period : Time) : Nat :=
  period.toNs (envOf (locals ++ globals))

def tripLocals (locals : Bindings) (binder : String) (first j : Nat) : Bindings :=
  (binder, first + j) :: locals

def tripOffset (offset step j : Nat) : Nat := offset + j * step

def activeContains (active : List String) (name : String) : Bool := active.contains name

def spanClosed (globals locals : Bindings) (gadget : SysGadget) (args : List IdxExpr) : Bool :=
  exprClosed (SourceCompletion.arguments globals locals gadget args ++ globals) gadget.span.value

def ExposedTrips (timing : SysParams) (gadgets : List SysGadget) (globals locals : Bindings)
    (active : List String) (offset : Nat) (binder : String) (first step : Nat) (body : SysProg)
    (blocks : List (Nat × List Region)) : Prop :=
  ∀ pair ∈ blocks, Exposes timing gadgets globals ((binder, first + pair.1) :: locals)
    active (offset + pair.1 * step) body pair.2

theorem exposed_nil (timing : SysParams) (gadgets : List SysGadget) (globals locals : Bindings)
    (active : List String) (offset : Nat) (binder : String) (first step : Nat) (body : SysProg) :
    ExposedTrips timing gadgets globals locals active offset binder first step body [] := by
  simp [ExposedTrips]

theorem exposed_cons (timing : SysParams) (gadgets : List SysGadget) (globals locals : Bindings)
    (active : List String) (offset : Nat) (binder : String) (first step : Nat) (body : SysProg)
    (j : Nat) (regions : List Region) (rest : List (Nat × List Region))
    (head : Exposes timing gadgets globals ((binder, first + j) :: locals) active
      (offset + j * step) body regions)
    (tail : ExposedTrips timing gadgets globals locals active offset binder first step body rest) :
    ExposedTrips timing gadgets globals locals active offset binder first step body
      ((j, regions) :: rest) := by
  intro pair member
  rcases List.mem_cons.mp member with rfl | member
  · exact head
  · exact tail pair member

def blockRegions (blocks : List (Nat × List Region)) : List Region := blocks.flatMap Prod.snd
def blockIndices (blocks : List (Nat × List Region)) : List Nat := blocks.map Prod.fst

open Lean Meta Elab Tactic

private structure Context where
  timing : Expr
  gadgets : Expr
  globals : Expr
  locals : Expr
  active : Expr
  offset : Expr
  program : Expr

private def Context.expansion (c : Context) : Array Expr :=
  #[c.gadgets, c.globals, c.locals, c.active, c.offset]
private def Context.exposure (c : Context) : Array Expr :=
  #[c.timing, c.gadgets, c.globals, c.locals, c.active, c.offset]

private structure Built where
  ops : Expr
  regions : Expr
  expanded : Expr
  exposed : Expr
  safe : Expr
  primitive : Option Expr

private def empty (type : Expr) : Expr := mkApp (mkConst ``List.nil [Level.zero]) type
private def cons (type head tail : Expr) : Expr :=
  mkApp3 (mkConst ``List.cons [Level.zero]) type head tail
private def single (type value : Expr) : Expr := cons type value (empty type)
private def append (a b : Expr) : MetaM Expr := mkAppM ``List.append #[a, b]

private def close (type : Expr) : TacticM Expr := do
  let type ← instantiateMVars type
  let goal ← mkFreshExprMVar type
  setGoals [goal.mvarId!]
  -- `decide` rejects free variables before reduction. The ordinary decision proof
  -- term also works when unused caller bindings disappear during kernel reduction.
  if type.hasFVar then
    evalTactic (← `(tactic| first | rfl | exact of_decide_eq_true rfl))
  else
    evalTactic (← `(tactic| first | rfl | decide +kernel))
  unless (← getGoals).isEmpty do throwError "ownership assembly has unsolved local obligations"
  let proof ← instantiateMVars goal
  if proof.hasMVar then throwError "ownership assembly has unresolved proof inputs"
  return proof

private def trueProof (value : Expr) : TacticM Expr := do
  close (← mkEq value (mkConst ``Bool.true))

private def saveData (value : Expr) : MetaM Expr := do
  mkAuxDefinitionFor (← mkAuxDeclName `ownership_data) value

private def saveProof (type value : Expr) : MetaM Expr :=
  mkAuxTheorem type value (kind? := some `ownership_piece)

private def cache (c : Context) (built : Built) : MetaM Built := do
  let ops ← saveData built.ops
  let regions ← saveData built.regions
  let expanded ← saveProof
    (mkAppN (mkConst ``Expands) (c.expansion ++ #[c.program, ops])) built.expanded
  let exposed ← saveProof
    (mkAppN (mkConst ``Exposes) (c.exposure ++ #[c.program, regions])) built.exposed
  let safe ← saveProof (mkApp (mkConst ``Safe) regions) built.safe
  let primitive ← built.primitive.mapM fun proof =>
    saveProof (mkApp (mkConst ``PrimitiveRegions) regions) proof
  return ⟨ops, regions, expanded, exposed, safe, primitive⟩

private def finishSafety (regions : Expr) (primitive : Option Expr) : TacticM Expr := do
  if let some proof := primitive then
    return mkApp2 (mkConst ``safe_primitives) regions proof
  close (mkApp (mkConst ``Safe) regions)

private def joinedPrimitive (a b : Built) : MetaM (Option Expr) := do
  match a.primitive, b.primitive with
  | some left, some right =>
      return some (mkAppN (mkConst ``primitive_append) #[a.regions, b.regions, left, right])
  | _, _ => return none

private def leaf (c : Context) (op : Option Expr) : TacticM Built := do
  let (ops, regions, expanded, exposed) ← match op with
    | none => pure (empty (mkConst ``SysOp), empty (mkConst ``Region),
        mkAppN (mkConst ``Expands.skip) c.expansion,
        mkAppN (mkConst ``Exposes.skip) c.exposure)
    | some op => do
        let bindings ← append c.locals c.globals
        let closed ← trueProof (mkApp2 (mkConst ``opClosed) bindings op)
        -- Store the resolved operation, so runtime data does not retain a dependency on
        -- the complete gadget declaration through its formal-argument projections.
        -- Expands.op still checks definitional equality with the original instantiation.
        let instantiated ← reduce (mkApp3 (mkConst ``instantiateOp) bindings c.offset op)
        pure (single (mkConst ``SysOp) instantiated,
          single (mkConst ``Region) (mkAppN (mkConst ``SourceOwnership.primitive)
            #[c.timing, c.globals, c.locals, c.offset, op]),
          mkAppN (mkConst ``Expands.op) (c.expansion ++ #[op, closed]),
          mkAppN (mkConst ``Exposes.op) (c.exposure ++ #[op]))
  let primitive ← close (mkApp (mkConst ``PrimitiveRegions) regions)
  return ⟨ops, regions, expanded, exposed, ← finishSafety regions (some primitive), some primitive⟩

private def sequence (c : Context) (a b : Expr) (left right : Built) : TacticM Built := do
  let ops ← append left.ops right.ops
  let regions ← append left.regions right.regions
  let primitive ← joinedPrimitive left right
  return ⟨ops, regions,
    mkAppN (mkConst ``Expands.seq)
      (c.expansion ++ #[a, b, left.ops, right.ops, left.expanded, right.expanded]),
    mkAppN (mkConst ``Exposes.seq)
      (c.exposure ++ #[a, b, left.regions, right.regions, left.exposed, right.exposed]),
    ← finishSafety regions primitive, primitive⟩

private structure CallInfo where
  name : Expr
  args : Expr
  time : Expr
  gadget : Expr
  fresh : Expr
  found : Expr
  closed : Expr

private def enterCall (c : Context) (args : Array Expr) : TacticM (CallInfo × Context) := do
  let name := args[0]!
  let selected := mkApp2 (mkConst ``CompletionAssembly.selectedGadget) c.gadgets name
  let someGadget ← whnf selected
  unless someGadget.isAppOfArity ``Option.some 2 do
    throwError "ownership assembly: missing called gadget"
  let gadget := someGadget.getAppArgs[1]!
  let fresh ← close (← mkEq (mkApp2 (mkConst ``activeContains) c.active name)
    (mkConst ``Bool.false))
  let found ← close (← mkEq selected someGadget)
  let closed ← trueProof (mkAppN (mkConst ``callHeader)
    #[c.globals, c.locals, gadget, args[1]!, args[2]!])
  discard <| trueProof (mkAppN (mkConst ``spanClosed) #[c.globals, c.locals, gadget, args[1]!])
  -- Resolve the interface once. Otherwise each primitive below the call repeatedly
  -- reduces a projection through the complete gadget declaration to recover the
  -- same three argument values. The source constructor checks the same definitional
  -- equality; reducing these expressions changes no ownership premise.
  let locals ← reduce (mkAppN (mkConst ``SourceCompletion.arguments)
    #[c.globals, c.locals, gadget, args[1]!])
  let offset ← reduce (mkAppN (mkConst ``SourceCompletion.start)
    #[c.globals, c.locals, c.offset, args[2]!])
  let body := mkApp (mkConst ``SysGadget.body) gadget
  return (⟨name, args[1]!, args[2]!, gadget, fresh, found, closed⟩,
    { c with locals, offset, active := cons (mkConst ``String) name c.active, program := body })

private def leaveCall (c : Context) (call : CallInfo) (child : Built) : TacticM Built := do
  let expanded := mkAppN (mkConst ``Expands.call)
    (c.expansion ++ #[call.name, call.args, call.time, call.gadget, child.ops,
      call.fresh, call.found, call.closed, child.expanded])
  let regions := single (mkConst ``Region) (mkAppN (mkConst ``callRegion)
    #[c.globals, c.locals, c.offset, call.time, call.gadget, call.args, child.ops])
  let exposed := mkAppN (mkConst ``Exposes.call)
    (c.exposure ++ #[call.name, call.args, call.time, call.gadget, child.ops, child.regions,
      call.found, expanded, child.exposed, child.safe])
  return ⟨child.ops, regions, expanded, exposed, ← finishSafety regions none, none⟩

private structure LoopInfo where
  binder : Expr
  lo : Expr
  hi : Expr
  period : Expr
  body : Expr
  first : Expr
  step : Expr
  count : Nat
  closed : Expr

private def enterLoop (c : Context) (args : Array Expr) : TacticM (LoopInfo × List Context) := do
  let closed ← trueProof (mkAppN (mkConst ``loopHeader)
    #[c.globals, c.locals, args[1]!, args[2]!, args[3]!])
  let first := mkApp3 (mkConst ``firstIndex) c.globals c.locals args[1]!
  let step := mkApp3 (mkConst ``tripStep) c.globals c.locals args[3]!
  let actualCount ← whnf (mkAppN (mkConst ``tripCount)
    #[c.globals, c.locals, args[1]!, args[2]!])
  let some count ← getNatValue? actualCount
    | throwError "ownership assembly needs a concrete loop witness"
  let children := (List.range count).map fun j =>
    { c with
      locals := mkAppN (mkConst ``tripLocals) #[c.locals, args[0]!, first, mkNatLit j]
      offset := mkApp3 (mkConst ``tripOffset) c.offset step (mkNatLit j)
      program := args[4]! }
  return (⟨args[0]!, args[1]!, args[2]!, args[3]!, args[4]!, first, step, count, closed⟩, children)

private def leaveLoop (c : Context) (loop : LoopInfo) (children : List Built) : TacticM Built := do
  let tripArgs := c.expansion ++ #[loop.binder, loop.first, loop.step, loop.body]
  let exposedArgs := c.exposure ++ #[loop.binder, loop.first, loop.step, loop.body]
  let pairType := mkApp2 (mkConst ``Prod [Level.zero, Level.zero]) (mkConst ``Nat)
    (mkApp (mkConst ``List [Level.zero]) (mkConst ``Region))
  let mut indices := empty (mkConst ``Nat)
  let mut blocks := empty pairType
  let mut ops := empty (mkConst ``SysOp)
  let mut regions := empty (mkConst ``Region)
  let mut expanded := mkAppN (mkConst ``Trips.nil) tripArgs
  let mut exposed := mkAppN (mkConst ``exposed_nil) exposedArgs
  let mut primitive := some (← close (mkApp (mkConst ``PrimitiveRegions) regions))
  for (child, j) in children.zipIdx |>.reverse do
    let index := mkNatLit j
    let nextOps ← append child.ops ops
    let nextRegions ← append child.regions regions
    expanded := mkAppN (mkConst ``Trips.cons)
      (tripArgs ++ #[index, indices, child.ops, ops, child.expanded, expanded])
    exposed := mkAppN (mkConst ``exposed_cons)
      (exposedArgs ++ #[index, child.regions, blocks, child.exposed, exposed])
    let pair ← mkAppM ``Prod.mk #[index, child.regions]
    indices := cons (mkConst ``Nat) index indices
    blocks := cons pairType pair blocks
    primitive := match child.primitive, primitive with
      | some head, some tail => some (mkAppN (mkConst ``primitive_append)
          #[child.regions, regions, head, tail])
      | _, _ => none
    ops := nextOps
    regions := nextRegions
    if j % 32 == 0 then
      indices ← saveData indices
      blocks ← saveData blocks
      ops ← saveData ops
      expanded ← saveProof (mkAppN (mkConst ``Trips) (tripArgs ++ #[indices, ops])) expanded
      exposed ← saveProof (mkAppN (mkConst ``ExposedTrips) (exposedArgs ++ #[blocks])) exposed
      regions := mkApp (mkConst ``blockRegions) blocks
      primitive ← primitive.mapM fun proof =>
        saveProof (mkApp (mkConst ``PrimitiveRegions) regions) proof
  let actualRegions := mkApp (mkConst ``blockRegions) blocks
  let indicesProof ← close (← mkEq (mkApp (mkConst ``blockIndices) blocks)
    (mkApp (mkConst ``List.range) (mkNatLit loop.count)))
  let expansion := mkAppN (mkConst ``Expands.loop)
    (c.expansion ++ #[loop.binder, loop.lo, loop.hi, loop.period, loop.body, ops,
      loop.closed, expanded])
  let exposure := mkAppN (mkConst ``Exposes.loop)
    (c.exposure ++ #[loop.binder, loop.lo, loop.hi, loop.period, loop.body, blocks,
      indicesProof, exposed])
  return ⟨ops, actualRegions, expansion, exposure,
    ← finishSafety actualRegions primitive, primitive⟩

private inductive Work where
  | visit (context : Context) (depth : Nat)
  | sequence (context : Context) (a b : Expr)
  | call (context : Context) (info : CallInfo)
  | loop (context : Context) (info : LoopInfo)
  | save (context : Context)

private def assemble (initial : Context) : TacticM Built := do
  let mut work := [Work.visit initial 0]
  let mut values : List Built := []
  while !work.isEmpty do
    let action :: rest := work | throwError "ownership work list unexpectedly empty"
    work := rest
    match action with
    | .visit c depth =>
        if depth % 32 == 0 then work := .save c :: work
        let source ← whnf c.program
        if source.isConstOf ``SysProg.skip then
          values := (← leaf c none) :: values
        else if source.isAppOfArity ``SysProg.op 1 then
          values := (← leaf c (some source.getAppArgs[0]!)) :: values
        else if source.isAppOfArity ``SysProg.seq 2 then
          let a := source.getAppArgs[0]!
          let b := source.getAppArgs[1]!
          work := .visit { c with program := a } (depth + 1) ::
            .visit { c with program := b } (depth + 1) :: .sequence c a b :: work
        else if source.isAppOfArity ``SysProg.call 3 then
          let (info, child) ← enterCall c source.getAppArgs
          work := .visit child (depth + 1) :: .call c info :: work
        else if source.isAppOfArity ``SysProg.forRange 5 then
          let (info, children) ← enterLoop c source.getAppArgs
          work := children.map (Work.visit · (depth + 1)) ++ (.loop c info :: work)
        else throwError "ownership assembly: unsupported source construct"
    | .sequence c a b =>
        let right :: left :: rest := values | throwError "ownership sequence lacks a child"
        values := (← sequence c a b left right) :: rest
    | .call c info =>
        let child :: rest := values | throwError "ownership call lacks its implementation"
        values := (← leaveCall c info child) :: rest
    | .loop c info =>
        let children := values.take info.count |>.reverse
        unless children.length == info.count do throwError "ownership loop lacks a trip"
        values := (← leaveLoop c info children) :: values.drop info.count
    | .save c =>
        let child :: rest := values | throwError "ownership cache lacks a checked piece"
        values := (← cache c child) :: rest
  let [result] := values | throwError "ownership assembly did not construct one complete source"
  return result

/-- `ownership_by_parts` proves the ownership check of a source from proofs of its parts. -/
syntax "ownership_by_parts" : tactic
elab_rules : tactic
  | `(tactic| ownership_by_parts) => do
    let goal ← getMainGoal
    let pending := (← getGoals).drop 1
    goal.withContext do
      let target ← whnf (← goal.getType)
      unless target.isAppOfArity ``Block 7 do
        throwError "ownership_by_parts expects the canonical source ownership certificate"
      let args := target.getAppArgs
      let context : Context :=
        ⟨args[0]!, args[1]!, args[2]!, args[3]!, args[4]!, args[5]!, args[6]!⟩
      discard <| trueProof (mkApp2 (mkConst ``declarationsOK) context.globals context.gadgets)
      let built ← assemble context
      goal.assign (mkAppN (mkConst ``Block.mk)
        (context.exposure ++ #[context.program, built.regions, built.exposed, built.safe]))
    setGoals pending

/-- Reuse the same checked traversal to bind a reflected trace to its actual source.
The supplied timing table is also used for the traversal's whole-call ownership checks. -/
syntax "source_expands_by_parts " term:max : tactic
elab_rules : tactic
  | `(tactic| source_expands_by_parts $timingInput:term) => do
    let goal ← getMainGoal
    let pending := (← getGoals).drop 1
    goal.withContext do
      let target ← whnf (← goal.getType)
      unless target.isAppOfArity ``Expands 7 do
        throwError "source_expands_by_parts expects the canonical source expansion relation"
      let timing ← Term.elabTermEnsuringType timingInput (mkConst ``SysParams)
      Term.synthesizeSyntheticMVarsNoPostponing
      let timing ← instantiateMVars timing
      if timing.hasMVar then throwError "source expansion has unresolved machine timing"
      let args := target.getAppArgs
      let context : Context :=
        ⟨timing, args[0]!, args[1]!, args[2]!, args[3]!, args[4]!, args[5]!⟩
      discard <| trueProof (mkApp2 (mkConst ``declarationsOK) context.globals context.gadgets)
      let built ← assemble context
      let exactOps ← close (← mkEq built.ops args[6]!)
      let predicate ← withLocalDeclD `operations (toTypeExpr (List SysOp)) fun operations =>
        mkLambdaFVars #[operations]
          (mkAppN (mkConst ``Expands) (context.expansion ++ #[context.program, operations]))
      goal.assign (← mkEqMP (← mkCongrArg predicate exactOps) built.expanded)
    setGoals pending

/-- Construct operations together with their canonical source proof, avoiding comparison with
a separately reconstructed large trace. This reuses the existing ownership traversal. -/
syntax "source_trace_by_parts " term:max : tactic
elab_rules : tactic
  | `(tactic| source_trace_by_parts $timingInput:term) => do
    let goal ← getMainGoal
    let pending := (← getGoals).drop 1
    goal.withContext do
      let target ← whnf (← goal.getType)
      unless target.isAppOfArity ``Subtype 2 do
        throwError "source_trace_by_parts expects operations paired with their source proof"
      let carrier := target.getAppArgs[0]!
      let predicate := target.getAppArgs[1]!
      unless ← isDefEq carrier (toTypeExpr (List SysOp)) do
        throwError "source_trace_by_parts expects a list of system operations"
      let timing ← Term.elabTermEnsuringType timingInput (mkConst ``SysParams)
      Term.synthesizeSyntheticMVarsNoPostponing
      let timing ← instantiateMVars timing
      if timing.hasMVar then throwError "source trace has unresolved machine timing"
      lambdaTelescope predicate fun traceBinder conclusion => do
        let conclusion ← whnf conclusion
        unless traceBinder.size == 1 && conclusion.isAppOfArity ``Expands 7 do
          throwError "source_trace_by_parts expects the canonical expansion relation"
        let args := conclusion.getAppArgs
        unless args[6]! == traceBinder[0]! do
          throwError "source trace predicate must name the constructed operations"
        if (args.extract 0 6).any (fun arg ↦
            arg.containsFVar traceBinder[0]!.fvarId!) then
          throwError "source inputs must not depend on the operations being constructed"
        let context : Context :=
          ⟨timing, args[0]!, args[1]!, args[2]!, args[3]!, args[4]!, args[5]!⟩
        discard <| trueProof (mkApp2 (mkConst ``declarationsOK) context.globals context.gadgets)
        let built ← assemble context
        goal.assign (← mkAppOptM ``Subtype.mk
          #[some carrier, some predicate, some built.ops, some built.expanded])
    setGoals pending

#verify_clean primitive_append
#verify_clean exposed_nil
#verify_clean exposed_cons
end FormalRV.QParamSpecSys.OwnershipAssembly
