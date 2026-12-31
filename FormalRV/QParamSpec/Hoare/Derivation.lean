import FormalRV.QParamSpec.Hoare

/-!
# The derivation inside a Hoare proof

`Derivation.read n` returns the theorem `n` as data that another program can print as mathematics:
its hypotheses, its statement, and the rules of Hoare logic that its proof applies, each with the
judgment it proves and the premises it takes. It reads the proof term, which the kernel has checked,
and not the tactics that produced it. The Python package `formalrv` prints the result.

Every proof is accepted. Where a proof leaves the rules of `Triple`, the derivation ends in a leaf
that names the theorems the proof uses.

## The data

A term is one of

* `{"var": x}`, `{"num": n}`, `{"str": s}`;
* `{"const": c, "args": [t, …]}`: the constant `c` applied to its explicit arguments; for an
  arithmetic operation `"on"` is `"matrix"` or the type of its result;
* `{"apply": f, "args": [t, …]}`: any other function applied to arguments;
* `{"fun": x, "type": t, "body": b}`, `{"all": x, "type": t, "body": b}`;
* `{"if": p, "then": q}`, and `{"from": t, "to": u}` for the type of a function.

Implicit arguments, instances and proofs inside a term are left out. A step is
`{"rule": r, "judgment": t, "lean": s, "premises": [step, …], "uses": [theorem, …]}`. Its rule is a
rule of `Triple`, a theorem of the library, `"hypothesis"` (the theorem assumes it), `"intro"` (its
premise holds for all the variables that it names in `"given"`), `"rewrite"` (its premise is the same
triple up to equations), `"meaning"` (the triple is proved from its definition), `"cases"` (an
inductive predicate of the library, from the premises of its constructors) or `"lean"` (any other
proof).
-/

set_option autoImplicit false

namespace FormalRV.QParamSpec.Hoare.Derivation

open Lean Meta

/-- What has been met: the constants shown, the rules applied, and the theorems used. -/
structure Met where
  shown : NameSet := {}
  rules : NameSet := {}
  used : NameSet := {}

/-- Reading keeps account of the constants and theorems met. -/
abbrev ReadM := StateRefT Met MetaM

/-- Whether a constant belongs to this library and has a name that an author gave. -/
def isOurs (n : Name) : Bool := (`FormalRV).isPrefixOf n && !n.isInternalDetail

/-- Continue with a variable whose name no other variable of the context has. -/
def withVariable {α : Type} (name : Name) (type : Expr) (k : Expr → ReadM α) : ReadM α := do
  let base := name.eraseMacroScopes
  let mut fresh := if base.isAnonymous || base.isInternal then `x else base
  while (← getLCtx).usesUserName fresh do
    fresh := fresh.appendAfter "'"
  withLocalDeclD fresh type k

/-- The name of a variable, as an author would write it. -/
def nameOf (x : Expr) : ReadM String :=
  return toString (← x.fvarId!.getUserName).eraseMacroScopes

/-- The operations whose meaning depends on what they work on. -/
def arithmetic : NameSet := .ofList [``HMul.hMul, ``HSub.hSub, ``HDiv.hDiv]

/-- What an arithmetic operation gives: a matrix, or the name of a type. -/
def kindOf (e : Expr) : MetaM String := do
  let type ← instantiateMVars (← inferType e)
  if (← withDefault <| whnf type).isForall then return "matrix"
  return (type.getAppFn.constName?.map toString).getD "other"

mutual

/-- The explicit arguments of an application that are not proofs. -/
partial def arguments (f : Expr) (args : Array Expr) : ReadM (Array Json) := do
  let info ← getFunInfoNArgs f args.size
  let mut read := #[]
  for h : i in [0:args.size] do
    if (info.paramInfo[i]?.map (·.binderInfo.isExplicit)).getD true then
      unless ← isProof args[i] do
        read := read.push (← term args[i])
  return read

/-- A term as data. -/
partial def term (e : Expr) : ReadM Json := do
  match e.consumeMData.headBeta with
  | .fvar x => return json% {"var": $(← nameOf (.fvar x))}
  | .lit (.natVal n) => return json% {"num": $n}
  | .lit (.strVal s) => return json% {"str": $s}
  | .sort u => return json% {"const": $(if u.isZero then "Prop" else "Type"), "args": []}
  | .letE _ _ v b _ => term (b.instantiate1 v)
  | .proj s i b =>
      let field := (getStructureFields (← getEnv) s)[i]?.getD (.mkSimple (toString (i + 1)))
      return json% {"const": $(toString (s ++ field)), "args": [$(← term b)]}
  | .lam x t b _ =>
      withVariable x t fun v ↦ do
        return json% {"fun": $(← nameOf v), "type": $(← term t),
          "body": $(← term (b.instantiate1 v))}
  | .forallE x t b _ => do
      if !b.hasLooseBVars then
        if ← isProp t then return json% {"if": $(← term t), "then": $(← term b)}
        if !(← isProp b) then return json% {"from": $(← term t), "to": $(← term b)}
      withVariable x t fun v ↦ do
        return json% {"all": $(← nameOf v), "type": $(← term t),
          "body": $(← term (b.instantiate1 v))}
  | e =>
      let f := e.getAppFn
      let args := e.getAppArgs
      match f with
      | .const ``OfNat.ofNat _ => term (args[1]?.getD (mkRawNatLit 0))
      | .const c _ =>
          modify fun met ↦ { met with shown := met.shown.insert c }
          let read := Json.mkObj
            [("const", toJson (toString c)), ("args", toJson (← arguments f args))]
          if arithmetic.contains c then
            return read.setObjVal! "on" (← kindOf e)
          return read
      | _ => return json% {"apply": $(← term f), "args": $(← arguments f args)}

end

/-- A proof without the wrappers that elaboration leaves: annotations, `let`, `id`, redexes, and
the auxiliary theorems into which Lean moves nested proofs. -/
partial def bare (e : Expr) : MetaM Expr := do
  match e.consumeMData.headBeta with
  | .letE _ _ v b _ => bare (b.instantiate1 v)
  | e =>
      let .const n us := e.getAppFn | return e
      let args := e.getAppArgs
      if n == ``id && args.size ≥ 2 then
        return ← bare (mkAppN args[1]! args[2:])
      if n.isInternalDetail then
        if let some info := (← getEnv).find? n then
          if let some value := info.value? (allowOpaque := true) then
            return ← bare ((value.instantiateLevelParams info.levelParams us).beta args)
      return e

/-- The theorems of this library that a proof uses, also through its auxiliary theorems. -/
partial def theorems (e : Expr) (found : NameSet := {}) : MetaM NameSet := do
  let mut found := found
  for n in e.getUsedConstants do
    if let some info := (← getEnv).find? n then
      if n.isInternalDetail then
        if let some value := info.value? (allowOpaque := true) then
          found ← theorems value found
      else if isOurs n && info.isTheorem then
        found := found.insert n
  return found

/-- A proof that changes its goal by equations: the goal that is left, its proof, and the theorems
that the equations use. -/
partial def rewritten? (e : Expr) (uses : NameSet := {}) : MetaM (Option (Expr × Expr × NameSet)) := do
  let e ← bare e
  let (goal, equation, rest) ← match e.getAppFnArgs with
    | (``Eq.mpr, #[_, β, h, b]) => pure (β, h, b)
    | (``Eq.mp, #[α, _, h, a]) | (``cast, #[α, _, h, a]) => pure (α, h, a)
    | _ => return none
  let uses ← theorems equation uses
  return (← rewritten? rest uses).getD (← Core.betaReduce goal, rest, uses)

/-- One step, with the judgment it proves. -/
def step (rule : String) (judgment : Expr) (premises : Array Json := #[]) (uses : NameSet := {}) :
    ReadM Json := do
  modify fun met ↦ { met with used := uses.foldl (·.insert ·) met.used }
  return json% {
    "rule": $rule,
    "judgment": $(← term judgment),
    "lean": $((← ppExpr judgment).pretty 100),
    "premises": $premises,
    "uses": $(uses.toList.map toString)}

/-- The variables and hypotheses that a statement is about. -/
def given (xs : Array Expr) : ReadM (Array Json) :=
  xs.filterMapM fun x ↦ do
    let type ← inferType x
    if (← isClass? type).isSome then return none
    return some (json% {"name": $(← nameOf x), "type": $(← term type),
      "hypothesis": $(← isProp type)})

/-- A step that applies a rule of `Triple`. -/
def ruleStep (rule : Name) (judgment : Expr) (premises : Array Json) : ReadM Json := do
  modify fun met ↦ { met with rules := met.rules.insert rule }
  step (toString rule) judgment premises

/-- The derivation of `goal` that the proof `e` contains. -/
partial def steps (goal e : Expr) : ReadM Json := do
  let goal ← Core.betaReduce (← instantiateMVars goal)
  let e ← bare e
  if e.isLambda && goal.isForall then
    if let some read ← intro goal e then return read
  if !goal.isAppOf ``Triple then
    if let some read ← cases goal e then return read
    return ← step "lean" goal (uses := ← theorems e)
  if e.getAppFn.isFVar then return ← step "hypothesis" goal
  if let some (left, rest, uses) ← rewritten? e then
    if left.isAppOf ``Triple then
      return ← step "rewrite" goal #[← steps left rest] uses
  let .const n _ := e.getAppFn | return ← meaning goal e
  if (``Triple).isPrefixOf n && n != ``Triple then
    ruleStep n goal (← premises e)
  else if isOurs n && !e.isLambda then
    step (toString n) goal (uses := .ofList [n])
  else
    meaning goal e
where
  /-- The proofs that an application of a rule takes, each with the judgment the rule asks for. -/
  premises (e : Expr) : ReadM (Array Json) := do
    let mut type ← inferType e.getAppFn
    let mut read := #[]
    for a in e.getAppArgs do
      let .forallE _ domain body info ← whnf type | break
      if info.isExplicit && (← isProof a) then
        read := read.push (← steps domain a)
      type := body.instantiate1 a
    return read
  /-- A proof by the constructors of an inductive predicate, whose own premises are listed. -/
  cases (goal e : Expr) : ReadM (Option Json) := do
    let some predicate := goal.getAppFn.constName? | return none
    unless isOurs predicate do return none
    let rec list (e : Expr) : ReadM (Option (Array Json)) := do
      let e ← bare e
      let some (.ctorInfo info) := e.getAppFn.constName?.bind (← getEnv).find? | return none
      unless info.induct == predicate do return none
      let mut type ← inferType e.getAppFn
      let mut read := #[]
      for a in e.getAppArgs do
        let .forallE _ domain body info ← whnf type | break
        if info.isExplicit && (← isProof a) then
          if (← whnfR domain).isAppOf predicate then
            let some more ← list a | return none
            read := read ++ more
          else
            read := read.push (← steps domain a)
        type := body.instantiate1 a
      return read
    let some found ← list e | return none
    some <$> step "cases" goal found
  /-- A proof of a triple for all values of some variables. -/
  intro (goal e : Expr) : ReadM (Option Json) :=
    forallTelescope goal fun xs body ↦ do
      if !(← Core.betaReduce body).isAppOf ``Triple then return none
      let read ← steps body (e.beta xs)
      return some ((← step "intro" goal #[read]).setObjVal! "given" (toJson (← given xs)))
  /-- A triple proved from its definition: every state of the precondition is followed. -/
  meaning (goal e : Expr) : ReadM Json := do
    let unfolded := (← unfoldDefinition? goal).getD goal
    step "meaning" goal #[← step "lean" (← Core.betaReduce unfolded) (uses := ← theorems e)]

/-- A theorem as data, without its proof. -/
def statement (n : Name) : ReadM Json := do
  let info ← getConstInfo n
  forallTelescope info.type fun xs body ↦ do
    return json% {"given": $(← given xs), "judgment": $(← term body),
      "doc": $(← findDocString? (← getEnv) n)}

/-- A theorem as data, with the derivation that its proof contains. -/
def proof (n : Name) : ReadM Json := do
  let info ← getConstInfo n
  forallTelescope info.type fun xs body ↦ do
    let value := (info.value? (allowOpaque := true)).getD (mkConst n)
    return json% {"given": $(← given xs), "judgment": $(← term body),
      "doc": $(← findDocString? (← getEnv) n), "proof": $(← steps body (value.beta xs))}

/-- A definition as data: the constant applied to its variables, and what that stands for. -/
def meaning (n : Name) : ReadM Json := do
  let info ← getConstInfo n
  let some value := info.value? | return .null
  lambdaTelescope value fun xs body ↦ do
    let applied := mkAppN (mkConst n (info.levelParams.map mkLevelParam)) xs
    return json% {"term": $(← term applied), "meaning": $(← term body),
      "doc": $(← findDocString? (← getEnv) n)}

/-- The theorem `n`, the rules and the triples that its derivation rests on, these with their own
derivations, the statements of the other theorems it names, and the definitions that its judgments
mention. -/
partial def read (n : Name) : MetaM Json := do
  let (root, met) ← (proof n).run {}
  let mut met := met
  let mut lemmas : List (String × Json) := []
  let mut seen : NameSet := .ofList [n]
  let mut waiting := met.used.toList
  while !waiting.isEmpty do
    let m := waiting.head!
    waiting := waiting.tail!
    if seen.contains m then continue
    seen := seen.insert m
    let isTriple ← forallTelescope (← getConstInfo m).type fun _ body ↦
      return body.isAppOf ``Triple
    let (read, more) ← (if isTriple then proof m else statement m).run { met with used := {} }
    lemmas := (toString m, read) :: lemmas
    met := more
    waiting := waiting ++ more.used.toList
  let rules ← met.rules.toList.mapM fun r ↦ return (toString r, ← (statement r).run' {})
  let mut definitions : List (String × Json) := []
  for c in met.shown.toList do
    if isOurs c then
      if let .defnInfo _ ← getConstInfo c then
        definitions := (toString c, ← (meaning c).run' {}) :: definitions
  return root.mergeObj (json% {"name": $(toString n), "rules": $(Json.mkObj rules),
    "lemmas": $(Json.mkObj lemmas), "definitions": $(Json.mkObj definitions)})

end FormalRV.QParamSpec.Hoare.Derivation
