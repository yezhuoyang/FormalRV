/-
  FormalRV.Core.Symbolic.Tactics — **THE THREE ℕ TACTICS OF THE NORMAL FORM.**

  `docs/design/SYMBOLIC_ARITHMETIC_PLAN.md` §3.5.  A goal about natural-number terms built from
  `+ - * / % ^`, `min`, `max`, `if x < y then … else …` and literals over ANY other subterms
  (`v "cb"`, `bandWidth v`, a bound variable, …) is REIFIED into an `NExpr` whose atoms are those
  other subterms, normalised, and closed by the theorems of `Poly.lean`:

    nexpr_eq     closes `t₁ = t₂`             when `norm e₁ = norm e₂`          (`eq_of_norm_eq`)
    nexpr_le     closes `t₁ ≤ t₂` / `t₁ < t₂`  when `Poly.le? …` decides it      (`le_of_norm_le`)
    nexpr_prep   rewrites both sides of an `=`, `≤`, `<` goal into their canonical spelling and
                 adds the atom facts (`x - y ≤ x`, `x / y ≤ x`, `x % y ≤ x`, `n < 2 ^ n`) to the
                 context, leaving an `omega`-shaped goal.  This is the manual recipe of the audit
                 proofs — unfold, inject every `2^` fact, then `omega` — made mechanical.

  ★ THE KERNEL DOES THE ARITHMETIC.  `norm e₁ = norm e₂` is checked as an auxiliary lemma whose
  proof is `of_decide_eq_true (Eq.refl true)`, so the kernel evaluates `norm` by reduction and
  the elaborator never unfolds it (the route `QParamSpecPPM/KernelSyntax.lean` takes, and the
  reason: `rfl` in the elaborator blows up where the kernel does not).  The meta level runs the
  compiled `norm` first, so a false goal fails fast with both normal forms printed.

  ⚠ ATOMS ARE COMPARED UP TO DEFINITIONAL EQUALITY (`isDefEq`), so `v "cb"` twice is one atom.
  ⚠ THE ENVIRONMENT IS A CHAIN OF `Env.update`s keyed by the atom names `a0, a1, …`; the kernel
  resolves a lookup by deciding string equality on literals, which is cheap for a few dozen atoms.
-/
import Lean
import FormalRV.Core.Symbolic.Poly

namespace FormalRV.Symbolic.Tactic

open Lean Meta Elab Tactic

/-! ## §1 Reification: ℕ term → `NExpr` with an atom table -/

structure ReifyState where
  atoms : Array Expr := #[]

abbrev ReifyM := StateRefT ReifyState MetaM

def atomName (i : Nat) : String := "a" ++ toString i

def natTy : Expr := mkConst ``Nat

def isNatTy (e : Expr) : Bool := e == natTy

/-- The head constant and the arguments of an application. -/
def fnArgs (e : Expr) : Name × Array Expr :=
  (e.getAppFn.constName?.getD .anonymous, e.getAppArgs)

def atomOf (e : Expr) : ReifyM NExpr := do
  let s ← get
  for i in [0:s.atoms.size] do
    if ← isDefEq s.atoms[i]! e then
      return .var (atomName i)
  set { s with atoms := s.atoms.push e }
  return .var (atomName s.atoms.size)

partial def reify (e : Expr) : ReifyM NExpr := do
  let e ← instantiateMVars e
  if let some n := e.nat? then return .lit n
  match fnArgs e with
  | (``HAdd.hAdd, #[α, _, _, _, a, b]) =>
      if isNatTy α then return .add (← reify a) (← reify b) else atomOf e
  | (``HSub.hSub, #[α, _, _, _, a, b]) =>
      if isNatTy α then return .sub (← reify a) (← reify b) else atomOf e
  | (``HMul.hMul, #[α, _, _, _, a, b]) =>
      if isNatTy α then return .mul (← reify a) (← reify b) else atomOf e
  | (``HDiv.hDiv, #[α, _, _, _, a, b]) =>
      if isNatTy α then return .div (← reify a) (← reify b) else atomOf e
  | (``HMod.hMod, #[α, _, _, _, a, b]) =>
      if isNatTy α then return .mod (← reify a) (← reify b) else atomOf e
  | (``HPow.hPow, #[α, β, _, _, a, b]) =>
      if isNatTy α && isNatTy β then return .pow (← reify a) (← reify b) else atomOf e
  | (``Nat.add, #[a, b]) => return .add (← reify a) (← reify b)
  | (``Nat.sub, #[a, b]) => return .sub (← reify a) (← reify b)
  | (``Nat.mul, #[a, b]) => return .mul (← reify a) (← reify b)
  | (``Nat.div, #[a, b]) => return .div (← reify a) (← reify b)
  | (``Nat.mod, #[a, b]) => return .mod (← reify a) (← reify b)
  | (``Nat.pow, #[a, b]) => return .pow (← reify a) (← reify b)
  | (``Nat.succ, #[a]) => return .add (← reify a) (.lit 1)
  | (``Min.min, #[α, _, a, b]) =>
      if isNatTy α then
        let x ← reify a; let y ← reify b
        return .ifLt x y x y
      else atomOf e
  | (``Max.max, #[α, _, a, b]) =>
      if isNatTy α then
        let x ← reify a; let y ← reify b
        return .ifLt x y y x
      else atomOf e
  | (``ite, #[α, c, _, x, y]) =>
      if isNatTy α then
        match fnArgs c with
        | (``LT.lt, #[β, _, l, r]) =>
            if isNatTy β then return .ifLt (← reify l) (← reify r) (← reify x) (← reify y)
            else atomOf e
        | _ => atomOf e
      else atomOf e
  | _ => atomOf e

/-! ## §2 Quotation: `NExpr` value → the Lean term of that value, and back to a ℕ term -/

partial def quote : NExpr → Expr
  | .var s => mkApp (mkConst ``NExpr.var) (mkStrLit s)
  | .lit n => mkApp (mkConst ``NExpr.lit) (mkNatLit n)
  | .add a b => mkApp2 (mkConst ``NExpr.add) (quote a) (quote b)
  | .sub a b => mkApp2 (mkConst ``NExpr.sub) (quote a) (quote b)
  | .mul a b => mkApp2 (mkConst ``NExpr.mul) (quote a) (quote b)
  | .div a b => mkApp2 (mkConst ``NExpr.div) (quote a) (quote b)
  | .pow a b => mkApp2 (mkConst ``NExpr.pow) (quote a) (quote b)
  | .mod a b => mkApp2 (mkConst ``NExpr.mod) (quote a) (quote b)
  | .idx n i => mkApp2 (mkConst ``NExpr.idx) (mkStrLit n) (quote i)
  | .ifLt x y a b => mkApp4 (mkConst ``NExpr.ifLt) (quote x) (quote y) (quote a) (quote b)
  | .tableMax n b => mkApp2 (mkConst ``NExpr.tableMax) (mkStrLit n) (quote b)
  | .recBand lo hi st => mkApp3 (mkConst ``NExpr.recBand) (quote lo) (quote hi) (quote st)

/-- The environment `fun s => …` as a chain of `Env.update`s over the atom table. -/
def envExpr (atoms : Array Expr) : Expr := Id.run do
  let mut env : Expr := mkLambda `s .default (mkConst ``String) (mkNatLit 0)
  for i in [0:atoms.size] do
    env := mkApp3 (mkConst ``Env.update) env (mkStrLit (atomName i)) atoms[i]!
  return env

/-- The function-environment type and its `ScalarEnv` instance, the two arguments every
    generic theorem of `Poly.lean` takes before `env`. -/
def envTyExpr : Expr := mkForall `s .default (mkConst ``String) natTy
def envInstExpr : Expr := mkConst ``instScalarEnvFun

/-- `([] : ArrEnv)`. -/
def aenvExpr : Expr :=
  mkApp (mkConst ``List.nil [levelZero])
    (mkApp2 (mkConst ``Prod [levelZero, levelZero]) (mkConst ``String)
      (mkForall `x .default natTy natTy))

/-- ℕ term of a canonical expression, the atoms substituted back — spelled with the SAME
    instances `NExpr.eval` unfolds to, so the two sides of `canon_eval` are syntactically equal
    after unfolding. -/
def natBin (op : Name) (inst : Expr) (x y : Expr) : Expr :=
  mkApp6 (mkConst op [0, 0, 0]) natTy natTy natTy inst x y

def instAddE : Expr := mkApp2 (mkConst ``instHAdd [0]) natTy (mkConst ``instAddNat)
def instSubE : Expr := mkApp2 (mkConst ``instHSub [0]) natTy (mkConst ``instSubNat)
def instMulE : Expr := mkApp2 (mkConst ``instHMul [0]) natTy (mkConst ``instMulNat)
def instDivE : Expr := mkApp2 (mkConst ``instHDiv [0]) natTy (mkConst ``Nat.instDiv)
def instModE : Expr := mkApp2 (mkConst ``instHMod [0]) natTy (mkConst ``Nat.instMod)
def instPowE : Expr :=
  mkApp3 (mkConst ``instHPow [0, 0]) natTy natTy
    (mkApp2 (mkConst ``instPowNat [0]) natTy (mkConst ``instNatPowNat))

partial def denote (atoms : Array Expr) : NExpr → MetaM Expr
  | .var s => do
      let i := (s.drop 1).toNat!
      return atoms[i]!
  | .lit n => return mkNatLit n
  | .add a b => do return natBin ``HAdd.hAdd instAddE (← denote atoms a) (← denote atoms b)
  | .sub a b => do return natBin ``HSub.hSub instSubE (← denote atoms a) (← denote atoms b)
  | .mul a b => do return natBin ``HMul.hMul instMulE (← denote atoms a) (← denote atoms b)
  | .div a b => do return natBin ``HDiv.hDiv instDivE (← denote atoms a) (← denote atoms b)
  | .mod a b => do return natBin ``HMod.hMod instModE (← denote atoms a) (← denote atoms b)
  | .pow a b => do return natBin ``HPow.hPow instPowE (← denote atoms a) (← denote atoms b)
  | .ifLt x y a b => do
      let x' ← denote atoms x
      let y' ← denote atoms y
      let a' ← denote atoms a
      let b' ← denote atoms b
      let cond := mkApp4 (mkConst ``LT.lt [0]) natTy (mkConst ``instLTNat) x' y'
      return mkApp5 (mkConst ``ite [1]) natTy cond (mkApp2 (mkConst ``Nat.decLt) x' y') a' b'
  | e => throwError "nexpr: cannot denote {repr e}"

/-! ## §3 The kernel decision -/

/-- Prove a closed decidable proposition by an auxiliary lemma whose proof the KERNEL checks by
    evaluating `decide`; the elaborator never reduces it. -/
def kernelDecide (p : Expr) : MetaM Expr := do
  let inst ← synthInstance (mkApp (mkConst ``Decidable) p)
  let proof := mkApp3 (mkConst ``of_decide_eq_true) p inst (← mkEqRefl (mkConst ``Bool.true))
  let name ← withOptions (Elab.async.set · false) do mkAuxLemma [] p proof
  return mkConst name

/-! ## §4 The goals -/

inductive Rel where
  | eq | le | lt
  deriving Repr, DecidableEq

/-- `(rel, lhs, rhs)` of a ℕ goal `lhs = rhs`, `lhs ≤ rhs`, `lhs < rhs`, `lhs ≥ rhs`, `lhs > rhs`. -/
def natGoal? (tgt : Expr) : Option (Rel × Expr × Expr) :=
  match fnArgs tgt.consumeMData with
  | (``Eq, #[α, a, b]) => if isNatTy α then some (.eq, a, b) else none
  | (``LE.le, #[α, _, a, b]) => if isNatTy α then some (.le, a, b) else none
  | (``LT.lt, #[α, _, a, b]) => if isNatTy α then some (.lt, a, b) else none
  | (``GE.ge, #[α, _, a, b]) => if isNatTy α then some (.le, b, a) else none
  | (``GT.gt, #[α, _, a, b]) => if isNatTy α then some (.lt, b, a) else none
  | _ => none

/-- A readable spelling of a normal form, for error messages. -/
partial def show' : NExpr → String
  | .var s => s
  | .lit n => toString n
  | .add a b => show' a ++ " + " ++ show' b
  | .sub a b => "(" ++ show' a ++ " - " ++ show' b ++ ")"
  | .mul a b => show' a ++ "·" ++ show' b
  | .div a b => "(" ++ show' a ++ " / " ++ show' b ++ ")"
  | .pow a b => show' a ++ "^(" ++ show' b ++ ")"
  | .mod a b => "(" ++ show' a ++ " % " ++ show' b ++ ")"
  | .idx n i => n ++ "[" ++ show' i ++ "]"
  | .ifLt x y a b => "(if " ++ show' x ++ " < " ++ show' y ++ " then " ++ show' a ++ " else " ++ show' b ++ ")"
  | .tableMax n b => "tablemax(" ++ n ++ ", " ++ show' b ++ ")"
  | .recBand lo hi st => "c[" ++ show' lo ++ ", " ++ show' hi ++ " : " ++ show' st ++ ")"

def atomTable (atoms : Array Expr) : MetaM MessageData := do
  let mut md : MessageData := ""
  for i in [0:atoms.size] do
    md := md ++ m!"\n  {atomName i} := {atoms[i]!}"
  return md

/-- `nexpr_eq`: close `t₁ = t₂` over ℕ when both sides have one normal form. -/
elab "nexpr_eq" : tactic => withMainContext do
  let goal ← getMainGoal
  let tgt ← instantiateMVars (← goal.getType)
  let some (.eq, lhs, rhs) := natGoal? tgt
    | throwError "nexpr_eq: expected an equation between naturals, got{indentExpr tgt}"
  let ((n₁, n₂), st) ← (do
    let a ← reify lhs
    let b ← reify rhs
    pure (a, b)).run {}
  let p₁ := norm n₁
  let p₂ := norm n₂
  unless decide (p₁ = p₂) do
    throwError "nexpr_eq: the two sides have different normal forms\n  {show' (Poly.toExpr p₁)}\n  {show' (Poly.toExpr p₂)}\nwith atoms{← atomTable st.atoms}"
  let e₁ := quote n₁
  let e₂ := quote n₂
  let hnorm ← kernelDecide (← mkEq (mkApp (mkConst ``norm) e₁) (mkApp (mkConst ``norm) e₂))
  let proof := mkAppN (mkConst ``eq_of_norm_eq) #[e₁, e₂, hnorm, envTyExpr, envInstExpr, envExpr st.atoms, aenvExpr]
  unless ← isDefEq (← inferType proof) tgt do
    throwError "nexpr_eq: the reified goal does not match the goal (internal)"
  goal.assign proof
  replaceMainGoal []

/-- `nexpr_le`: close `t₁ ≤ t₂` or `t₁ < t₂` over ℕ when the conservative order decides it. -/
elab "nexpr_le" : tactic => withMainContext do
  let goal ← getMainGoal
  let tgt ← instantiateMVars (← goal.getType)
  let some (rel, lhs, rhs) := natGoal? tgt
    | throwError "nexpr_le: expected `≤`, `<`, `≥` or `>` between naturals, got{indentExpr tgt}"
  if rel == .eq then throwError "nexpr_le: the goal is an equation; use nexpr_eq"
  let ((n₁, n₂), st) ← (do
    let a ← reify lhs
    let b ← reify rhs
    pure (a, b)).run {}
  let n₁ := if rel == .lt then NExpr.add n₁ (.lit 1) else n₁
  let p₁ := norm n₁
  let p₂ := norm n₂
  unless Poly.le? p₁ p₂ do
    throwError "nexpr_le: the conservative order cannot decide\n  {show' (Poly.toExpr p₁)} ≤ {show' (Poly.toExpr p₂)}\nwith atoms{← atomTable st.atoms}\n(try `nexpr_prep` then `omega`)"
  let e₁ := quote n₁
  let e₂ := quote n₂
  let prop ← mkEq (mkApp2 (mkConst ``Poly.le?) (mkApp (mkConst ``norm) e₁) (mkApp (mkConst ``norm) e₂))
    (mkConst ``Bool.true)
  let hle ← kernelDecide prop
  let proof := mkAppN (mkConst ``le_of_norm_le) #[e₁, e₂, hle, envTyExpr, envInstExpr, envExpr st.atoms, aenvExpr]
  unless ← isDefEq (← inferType proof) tgt do
    throwError "nexpr_le: the reified goal does not match the goal (internal)"
  goal.assign proof
  replaceMainGoal []

/-- The atom facts a canonical expression carries: `x - y ≤ x`, `x / y ≤ x`, `x % y ≤ x`,
    `n < 2 ^ n`, collected over every subterm. -/
partial def atomFacts (atoms : Array Expr) : NExpr → MetaM (Array (Name × Expr))
  | .sub x y => do
      let fx ← atomFacts atoms x; let fy ← atomFacts atoms y
      let h := mkApp2 (mkConst ``Nat.sub_le) (← denote atoms x) (← denote atoms y)
      return fx ++ fy ++ #[(`hsub, h)]
  | .div x y => do
      let fx ← atomFacts atoms x; let fy ← atomFacts atoms y
      let h := mkApp2 (mkConst ``Nat.div_le_self) (← denote atoms x) (← denote atoms y)
      return fx ++ fy ++ #[(`hdiv, h)]
  | .mod x y => do
      let fx ← atomFacts atoms x; let fy ← atomFacts atoms y
      let h := mkApp2 (mkConst ``Nat.mod_le) (← denote atoms x) (← denote atoms y)
      return fx ++ fy ++ #[(`hmod, h)]
  | .pow (.lit 2) e => do
      let fe ← atomFacts atoms e
      let h := mkApp (mkConst ``Nat.lt_two_pow_self) (← denote atoms e)
      return fe ++ #[(`hpow, h)]
  | .pow a b => do return (← atomFacts atoms a) ++ (← atomFacts atoms b)
  | .add a b => do return (← atomFacts atoms a) ++ (← atomFacts atoms b)
  | .mul a b => do return (← atomFacts atoms a) ++ (← atomFacts atoms b)
  | .ifLt x y a b => do
      return (← atomFacts atoms x) ++ (← atomFacts atoms y) ++ (← atomFacts atoms a) ++ (← atomFacts atoms b)
  | _ => return #[]

/-- Rewrite one side into its canonical spelling: returns the new side and `side = side'`. -/
def canonSide (atoms : Array Expr) (n : NExpr) : MetaM (Expr × Expr × NExpr) := do
  let c := Poly.toExpr (norm n)
  let side' ← denote atoms c
  let e := quote n
  let h := mkApp5 (mkConst ``canon_eval) e envTyExpr envInstExpr (envExpr atoms) aenvExpr
  -- `canon_eval e env aenv : eval (toExpr (norm e)) = eval e`; we want `side = side'`.
  let hsymm ← mkEqSymm h
  return (side', hsymm, c)

/-- One ℕ relation to canonicalise: the goal (`none`) or a hypothesis. -/
structure Item where
  fvar? : Option FVarId
  lhs : Expr
  rhs : Expr
  n₁ : NExpr
  n₂ : NExpr

/-- Rewrite `side` to `side'` in the goal's target. -/
def rewriteTarget (goal : MVarId) (side side' heq : Expr) : MetaM MVarId := goal.withContext do
  let heq ← mkExpectedTypeHint heq (← mkEq side side')
  let r ← goal.rewrite (← goal.getType) heq
  goal.replaceTargetEq r.eNew r.eqProof

/-- The canonical version of a hypothesis, as a NEW hypothesis `(type, proof)` — never a
    replacement: replacing a hypothesis re-introduces everything declared after it under fresh
    variables, which would invalidate the atom table and the other hypotheses. -/
def canonHyp (goal : MVarId) (fv : FVarId) (lhs lhs' h₁ rhs rhs' h₂ : Expr) :
    MetaM (Expr × Expr) := goal.withContext do
  let h₁ ← mkExpectedTypeHint h₁ (← mkEq lhs lhs')
  let h₂ ← mkExpectedTypeHint h₂ (← mkEq rhs rhs')
  let ty ← fv.getType
  let r₁ ← goal.rewrite ty h₁
  let p₁ ← mkEqMP r₁.eqProof (mkFVar fv)
  let r₂ ← goal.rewrite r₁.eNew h₂
  let p₂ ← mkEqMP r₂.eqProof p₁
  return (r₂.eNew, p₂)

/-- `nexpr_prep`: rewrite the goal AND every ℕ relation in the context into canonical form,
    over ONE shared atom table (so a product is spelled the same way everywhere), and add the
    atom facts.  What remains is what `omega` sees. -/
elab "nexpr_prep" : tactic => withMainContext do
  let goal ← getMainGoal
  let tgt ← instantiateMVars (← goal.getType)
  -- what to canonicalise
  let mut targets : Array (Option FVarId × Expr × Expr) := #[]
  if let some (_, l, r) := natGoal? tgt then targets := targets.push (none, l, r)
  for decl in ← getLCtx do
    if decl.isImplementationDetail || decl.isLet then continue
    let ty ← instantiateMVars decl.type
    if let some (_, l, r) := natGoal? ty then targets := targets.push (some decl.fvarId, l, r)
  if targets.isEmpty then
    throwError "nexpr_prep: neither the goal nor a hypothesis is `=`, `≤`, `<`, `≥` or `>` between naturals"
  -- one reification for all of them
  let (items, st) ← (targets.mapM fun (fv, l, r) => do
    let a ← reify l
    let b ← reify r
    pure { fvar? := fv, lhs := l, rhs := r, n₁ := a, n₂ := b : Item }).run {}
  let mut goal := goal
  let mut newHyps : Array Hypothesis := #[]
  let mut seen : Std.HashSet Expr := {}
  for it in items do
    let (lhs', h₁, c₁) ← canonSide st.atoms it.n₁
    let (rhs', h₂, c₂) ← canonSide st.atoms it.n₂
    match it.fvar? with
    | none =>
        goal ← rewriteTarget goal it.lhs lhs' h₁
        goal ← rewriteTarget goal it.rhs rhs' h₂
    | some fv =>
        let (ty, proof) ← canonHyp goal fv it.lhs lhs' h₁ it.rhs rhs' h₂
        let nm := (← goal.withContext fv.getUserName).appendAfter "'"
        newHyps := newHyps.push { userName := nm, type := ty, value := proof }
    for (nm, h) in (← atomFacts st.atoms c₁) ++ (← atomFacts st.atoms c₂) do
      let ty ← goal.withContext (inferType h)
      unless seen.contains ty do
        seen := seen.insert ty
        newHyps := newHyps.push { userName := nm, type := ty, value := h }
  let (_, goal') ← goal.assertHypotheses newHyps
  replaceMainGoal [goal']

end FormalRV.Symbolic.Tactic
