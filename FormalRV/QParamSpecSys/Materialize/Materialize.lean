import FormalRV.QParamSpecSys.Execution.Lifetimes

/-!
# Finite expansion of system syntax at a scalar witness

This module expands the system syntax exactly at one explicit scalar witness. The source keeps its loops
and calls; `expand` and `materialize` construct only a verification trace, in source traversal order,
and `expand_sound` and `materialize_sound` prove that it follows the declarative `Expands` relation. It
does not sort operations or assign new durations: the resource certificate checks the resulting trace,
and overlapping loop iterations may be rejected by that certificate's chronological order requirement.
Declared gadget spans and makespan are not certified here.

## Scalars and admission

Every scalar expression uses `IdxExpr.eval`, and operation substitution uses `substOp` (`instantiateOp`,
`substOp_closed_values`). Unbound names and all array reads are refused, including in operand upper
endpoints, workspace, consumption, record bands and opcode payloads (`exprClosed`, `opClosed`). Guards
need a separate runtime branch rule and are refused (`guard_not_expanded`). Only executed nodes are
checked: a zero-trip body and an uncalled gadget need not belong to this finite fragment. Gadget names,
formal lists and global names must be unique, even for unused declarations (`declarationsOK`). Active
recursive calls and fuel exhaustion are refused.

## Binding and time

Loops bind `lo + j`, while their relative time offset is `j * period`; bounds and period are evaluated
before the binder shadows an outer name. Calls snapshot actuals in the caller scope, then enter a scope
containing only those formals and the global witness, so caller loop bindings do not leak into callees.
All time offsets are added after exact conversion to nanoseconds.

## Addresses

Addresses follow the printed AST literally. There is no implicit register frame or register-name
heuristic: a gadget requiring a base must use that base in its index expressions. This is an
explicit-coordinate system semantics, not a theorem about any unprinted compiler call convention.
-/

namespace FormalRV.QParamSpecSys.Materialize

open FormalRV.System.SysProg FormalRV.QEC.Parametric

abbrev Bindings := List (String × Nat)

/-- A finite witness; lookup takes the innermost (first) binding. -/
def envOf (bindings : Bindings) (name : String) : Nat :=
  ((bindings.find? (fun entry ↦ entry.1 == name)).map Prod.snd).getD 0

/-- The default in `envOf` is never used by an accepted expression. -/
def bound (bindings : Bindings) (name : String) : Bool :=
  (bindings.find? (fun entry ↦ entry.1 == name)).isSome

/-- Scalar closure is checked before the canonical evaluator is used. Arrays require a new rule. -/
def exprClosed (bindings : Bindings) : IdxExpr → Bool
  | .lit _ => true
  | .var name => bound bindings name
  | .add a b | .sub a b | .mul a b | .pow a b | .div a b | .mod a b =>
      exprClosed bindings a && exprClosed bindings b
  | .arr _ _ | .tableMax _ _ => false
  | .ifLt _ _ _ _ | .recBand _ _ _ => false

def literalBindings (bindings : Bindings) : List (String × IdxExpr) :=
  bindings.map (fun entry ↦ (entry.1, .lit entry.2))

theorem bound_lookup {bindings : Bindings} {name : String} (h : bound bindings name = true) :
    ∃ entry, bindings.find? (fun entry ↦ entry.1 == name) = some entry ∧
      envOf bindings name = entry.2 := by
  cases found : bindings.find? (fun entry ↦ entry.1 == name) with
  | none => simp [bound, found] at h
  | some entry => exact ⟨entry, rfl, by simp [envOf, found]⟩

private theorem substitute_bound_name {bindings : Bindings} {name : String}
    (h : bound bindings name = true) (env : String → Nat) :
    (substIdx (literalBindings bindings) (.var name)).eval env = envOf bindings name := by
  obtain ⟨entry, found, value⟩ := bound_lookup h
  simp [substIdx, literalBindings, List.find?_map, Function.comp_def, found, value, nexpr_eval]

/-- Substitution really fixes the numeric value, independently of any later evaluation environment.
This uses the canonical arithmetic evaluator, including its natural subtraction/division rules.
-/
theorem substIdx_closed_eval {bindings : Bindings} {expr : IdxExpr}
    (closed : exprClosed bindings expr = true) (env : String → Nat) :
    (substIdx (literalBindings bindings) expr).eval env = expr.eval (envOf bindings) := by
  induction expr with
  | lit n => rfl
  | var name => exact substitute_bound_name closed env
  | idx name index _ | tableMax name index _ => simp [exprClosed] at closed
  | ifLt _ _ _ _ _ _ _ _ | recBand _ _ _ _ _ _ => simp [exprClosed] at closed
  | add a b ia ib =>
      simp only [exprClosed, Bool.and_eq_true] at closed
      obtain ⟨ha, hb⟩ := closed
      simp only [substIdx, nexpr_eval, ia ha, ib hb]
  | sub a b ia ib =>
      simp only [exprClosed, Bool.and_eq_true] at closed
      obtain ⟨ha, hb⟩ := closed
      simp only [substIdx, nexpr_eval, ia ha, ib hb]
  | mul a b ia ib =>
      simp only [exprClosed, Bool.and_eq_true] at closed
      obtain ⟨ha, hb⟩ := closed
      simp only [substIdx, nexpr_eval, ia ha, ib hb]
  | pow a b ia ib =>
      simp only [exprClosed, Bool.and_eq_true] at closed
      obtain ⟨ha, hb⟩ := closed
      simp only [substIdx, nexpr_eval, ia ha, ib hb]
  | div a b ia ib =>
      simp only [exprClosed, Bool.and_eq_true] at closed
      obtain ⟨ha, hb⟩ := closed
      simp only [substIdx, nexpr_eval, ia ha, ib hb]
  | mod a b ia ib =>
      simp only [exprClosed, Bool.and_eq_true] at closed
      obtain ⟨ha, hb⟩ := closed
      simp only [substIdx, nexpr_eval, ia ha, ib hb]

/-- Every payload that can contain an index, with no wildcard for payload-bearing constructors. -/
def kindExprs : SysOpKind → List IdxExpr
  | .requestAncilla n | .releaseAncilla n | .decodeSyndrome n => [n]
  | .decodeSyndromeInput n input => [n, input]
  | .ppmRotate e m r b | .ppmRotateNeg e m r b => [e, m, r, b]
  | .idleExtract p r => [p, r]
  | .gate1q _ | .gate2q _ | .measure _ | .route | .requestMagic _ | .pauliFrameUpdate => []

def siteExprs (site : Site) : List IdxExpr := site.idx :: site.hi.toList

def recordExprs (record : RecordBand) : List IdxExpr := [record.base, record.hi]

def opExprs (op : SysOp) : List IdxExpr :=
  op.startAt.value :: kindExprs op.kind ++
    (op.qubits ++ op.work ++ op.consumes).flatMap siteExprs ++
    (op.writes ++ op.reads).flatMap recordExprs

def opClosed (bindings : Bindings) (op : SysOp) : Bool :=
  (opExprs op).all (exprClosed bindings)

theorem siteExprs_subst (substitution : List (String × IdxExpr)) (site : Site) :
    siteExprs ⟨site.reg, substIdx substitution site.idx,
      site.hi.map (substIdx substitution), site.pauli⟩ =
    (siteExprs site).map (substIdx substitution) := by
  cases endpoint : site.hi <;> simp [siteExprs, endpoint]

theorem opExprs_subst (substitution : List (String × IdxExpr)) (op : SysOp) :
    opExprs (substOp substitution op) = (opExprs op).map (substIdx substitution) := by
  cases kind : op.kind <;>
    simp [opExprs, substOp, kindExprs, kind, recordExprs, List.map_append, List.flatMap_append,
      List.flatMap_map, List.map_flatMap, siteExprs_subst]

/-- Every indexed field keeps its value, including upper endpoints, workspace and record bands. -/
theorem substOp_closed_values {bindings : Bindings} {op : SysOp}
    (closed : opClosed bindings op = true) (env : String → Nat) :
    (opExprs (substOp (literalBindings bindings) op)).map (IdxExpr.eval env) =
      (opExprs op).map (IdxExpr.eval (envOf bindings)) := by
  rw [opExprs_subst, List.map_map]
  apply List.map_congr_left
  intro expr member
  exact substIdx_closed_eval (List.all_eq_true.mp closed expr member) env

/-- Canonical simultaneous substitution preserves every non-index field; time becomes absolute ns.
Closed arithmetic is retained, so the output need not replace every arithmetic tree with a literal.
-/
def instantiateOp (bindings : Bindings) (offsetNs : Nat) (op : SysOp) : SysOp :=
  { substOp (literalBindings bindings) op with
    startAt := ⟨.lit (offsetNs + Time.toNs (envOf bindings) op.startAt), .ns⟩ }

def uniqueNames (names : List String) : Bool := names.eraseDups.length == names.length

def declarationsOK (globals : Bindings) (gadgets : List SysGadget) : Bool :=
  uniqueNames (globals.map Prod.fst) && uniqueNames (gadgets.map SysGadget.name) &&
    gadgets.all (fun gadget ↦ uniqueNames gadget.formals)

/-- Exact concatenation with failure propagation; no missing child can become an empty trace. -/
def collect {α : Type} (f : α → Option (List SysOp)) : List α → Option (List SysOp)
  | [] => some []
  | x :: xs => do return (← f x) ++ (← collect f xs)

/-- Fuel bounds syntax/call nesting, not the number of loop trips. Reaching zero always fails. -/
def expand (gadgets : List SysGadget) (globals : Bindings) : Nat → Bindings →
    List String → Nat → SysProg → Option (List SysOp)
  | 0, _, _, _, _ => none
  | fuel + 1, locals, active, offset, program =>
      let bindings := locals ++ globals
      match program with
      | .skip => some []
      | .op op =>
          if opClosed bindings op then some [instantiateOp bindings offset op] else none
      | .seq a b => do
          return (← expand gadgets globals fuel locals active offset a) ++
            (← expand gadgets globals fuel locals active offset b)
      | .guard _ _ => none
      | .forRange binder lo hi period body =>
          if exprClosed bindings lo && exprClosed bindings hi &&
              exprClosed bindings period.value then
            let first := lo.eval (envOf bindings)
            let count := hi.eval (envOf bindings) - first
            let step := Time.toNs (envOf bindings) period
            collect (fun j ↦ expand gadgets globals fuel ((binder, first + j) :: locals)
              active (offset + j * step) body) (List.range count)
          else none
      | .call name args startAt => do
          if active.contains name then none else do
            let gadget ← gadgets.find? (fun gadget ↦ gadget.name == name)
            if args.length == gadget.formals.length &&
                args.all (exprClosed bindings) && exprClosed bindings startAt.value then
              let values := args.map (IdxExpr.eval (envOf bindings))
              expand gadgets globals fuel (gadget.formals.zip values) (name :: active)
                (offset + Time.toNs (envOf bindings) startAt) gadget.body
            else none

mutual
  /-- Declarative source expansion. There is deliberately no constructor for a runtime guard. -/
  inductive Expands (gadgets : List SysGadget) (globals : Bindings) :
      Bindings → List String → Nat → SysProg → List SysOp → Prop where
    | skip {locals active offset} : Expands gadgets globals locals active offset .skip []
    | op {locals active offset op}
        (closed : opClosed (locals ++ globals) op = true) :
        Expands gadgets globals locals active offset (.op op)
          [instantiateOp (locals ++ globals) offset op]
    | seq {locals active offset a b left right}
        (first : Expands gadgets globals locals active offset a left)
        (second : Expands gadgets globals locals active offset b right) :
        Expands gadgets globals locals active offset (.seq a b) (left ++ right)
    | loop {locals active offset binder lo hi period body ops}
        (closed : (exprClosed (locals ++ globals) lo && exprClosed (locals ++ globals) hi &&
          exprClosed (locals ++ globals) period.value) = true)
        (trips : Trips gadgets globals locals active offset binder
          (lo.eval (envOf (locals ++ globals))) (Time.toNs (envOf (locals ++ globals)) period)
          body (List.range (hi.eval (envOf (locals ++ globals)) -
            lo.eval (envOf (locals ++ globals)))) ops) :
        Expands gadgets globals locals active offset (.forRange binder lo hi period body) ops
    | call {locals active offset name args startAt gadget ops}
        (fresh : active.contains name = false)
        (found : gadgets.find? (fun gadget ↦ gadget.name == name) = some gadget)
        (closed : (args.length == gadget.formals.length &&
          args.all (exprClosed (locals ++ globals)) &&
          exprClosed (locals ++ globals) startAt.value) = true)
        (body : Expands gadgets globals
          (gadget.formals.zip (args.map (IdxExpr.eval (envOf (locals ++ globals)))))
          (name :: active) (offset + Time.toNs (envOf (locals ++ globals)) startAt)
          gadget.body ops) :
        Expands gadgets globals locals active offset (.call name args startAt) ops

  /-- Every trip has its own binder and relative offset; all trip outputs occur exactly once. -/
  inductive Trips (gadgets : List SysGadget) (globals : Bindings) : Bindings → List String →
      Nat → String → Nat → Nat → SysProg → List Nat → List SysOp → Prop where
    | nil {locals active offset binder first step body} :
        Trips gadgets globals locals active offset binder first step body [] []
    | cons {locals active offset binder first step body j js head tail}
        (trip : Expands gadgets globals ((binder, first + j) :: locals) active
          (offset + j * step) body head)
        (rest : Trips gadgets globals locals active offset binder first step body js tail) :
        Trips gadgets globals locals active offset binder first step body (j :: js) (head ++ tail)
end

theorem collect_trips {gadgets : List SysGadget} {globals locals : Bindings}
    {active : List String} {offset first step : Nat} {binder : String} {body : SysProg}
    {f : Nat → Option (List SysOp)}
    (sound : ∀ j ops, f j = some ops →
      Expands gadgets globals ((binder, first + j) :: locals) active
        (offset + j * step) body ops)
    {indices : List Nat} {ops : List SysOp} (h : collect f indices = some ops) :
    Trips gadgets globals locals active offset binder first step body indices ops := by
  induction indices generalizing ops with
  | nil => cases Option.some.inj h; exact .nil
  | cons j js ih =>
      simp only [collect] at h
      obtain ⟨head, hh, h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨tail, ht, h⟩ := Option.bind_eq_some_iff.mp h
      cases Option.some.inj h
      exact .cons (sound j head hh) (ih ht)

/-- Success supplies a declarative derivation covering the complete source traversal. -/
theorem expand_sound {gadgets : List SysGadget} {globals : Bindings} {fuel : Nat}
    {locals : Bindings} {active : List String} {offset : Nat} {program : SysProg}
    {ops : List SysOp} (h : expand gadgets globals fuel locals active offset program = some ops) :
    Expands gadgets globals locals active offset program ops := by
  induction fuel generalizing locals active offset program ops with
  | zero => simp [expand] at h
  | succ fuel ih =>
      cases program with
      | skip => cases Option.some.inj h; exact .skip
      | op op =>
          simp only [expand] at h
          split at h
          · cases Option.some.inj h; exact .op ‹_›
          · contradiction
      | seq a b =>
          simp only [expand] at h
          obtain ⟨left, hl, h⟩ := Option.bind_eq_some_iff.mp h
          obtain ⟨right, hr, h⟩ := Option.bind_eq_some_iff.mp h
          cases Option.some.inj h
          exact .seq (ih hl) (ih hr)
      | guard records body => simp [expand] at h
      | forRange binder lo hi period body =>
          simp only [expand] at h
          split at h
          · exact .loop ‹_› (collect_trips (fun _ _ hj ↦ ih hj) h)
          · contradiction
      | call name args startAt =>
          simp only [expand] at h
          split at h
          · contradiction
          next fresh =>
            obtain ⟨gadget, found, h⟩ := Option.bind_eq_some_iff.mp h
            split at h
            · exact .call (Bool.eq_false_iff.mpr fresh) found ‹_› (ih h)
            · contradiction

/-- Public entry point. Witness completeness at a parsed file's parameter list is a caller check. -/
def materialize (fuel : Nat) (globals : Bindings) (gadgets : List SysGadget)
    (program : SysProg) : Option (List SysOp) :=
  if declarationsOK globals gadgets then expand gadgets globals fuel [] [] 0 program else none

theorem materialize_sound {fuel : Nat} {globals : Bindings} {gadgets : List SysGadget}
    {program : SysProg} {ops : List SysOp}
    (h : materialize fuel globals gadgets program = some ops) :
    declarationsOK globals gadgets = true ∧ Expands gadgets globals [] [] 0 program ops := by
  unfold materialize at h
  split at h
  · exact ⟨‹_›, expand_sound h⟩
  · contradiction

/-- The existing straight-line resource certificate consumes this exact materialized trace. -/
def asProgram (ops : List SysOp) : SysProg :=
  ops.foldr (fun op rest ↦ .seq (.op op) rest) .skip

theorem flatten_asProgram (ops : List SysOp) : Lifetimes.flatten (asProgram ops) = some ops := by
  induction ops with
  | nil => rfl
  | cons op ops ih =>
      change Lifetimes.flatten (.seq (.op op) (asProgram ops)) = some (op :: ops)
      simp [Lifetimes.flatten, ih]

theorem guard_not_expanded {gadgets : List SysGadget} {globals locals : Bindings}
    {active : List String} {offset : Nat} {records : List RecordBand} {body : SysProg}
    {ops : List SysOp} : ¬ Expands gadgets globals locals active offset (.guard records body) ops := by
  intro h
  cases h

theorem instantiateOp_time (bindings : Bindings) (offset : Nat) (op : SysOp)
    (env : String → Nat) :
    Time.toNs env (instantiateOp bindings offset op).startAt =
      offset + Time.toNs (envOf bindings) op.startAt := rfl

#verify_clean collect_trips
#verify_clean bound_lookup
#verify_clean substIdx_closed_eval
#verify_clean siteExprs_subst
#verify_clean opExprs_subst
#verify_clean substOp_closed_values
#verify_clean expand_sound
#verify_clean materialize_sound
#verify_clean flatten_asProgram
#verify_clean guard_not_expanded
#verify_clean instantiateOp_time

end FormalRV.QParamSpecSys.Materialize
