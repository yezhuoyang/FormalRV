import FormalRV.QParamSpecSys.CallExecution.LifetimeSelection
import FormalRV.QParamSpecSys.CallExecution.LifetimeSelectionResult
import FormalRV.QParamSpecSys.Certificate.OperationListChecks

/-!
# Assembly of bounded local lifetime derivations

This module defines the tactic `lifetime_by_selection`, which assembles bounded local lifetime
derivations with shared identity partitions; `singleton_run` is its base lemma. Native evaluation
chooses candidate data only. Every selection, local canonical run, original instruction-list
equality, retained count and exact peak is checked by the kernel. Subtree bounds are cached proof
facts, so a block need not inspect leases outside its complete touched footprint.
-/
namespace FormalRV.QParamSpecSys.LifetimeSelectionAssembly
open FormalRV.System.SysProg Lifetimes LifetimeSelection
open Lean Meta Elab Tactic

theorem singleton_run {timing : SysParams} {env : String → Nat} {op : SysOp}
    {before after : Ledger} (accepted : Lifetimes.step timing env before op = some after) :
    Lifetimes.run timing env [op] before = some after := by
  simp only [Lifetimes.run, accepted, Option.bind_some]

register_option sys.lifetimeSelection.blockSize : Nat := {
  defValue := 32
  descr := "maximum primitive instructions in a locally checked lifetime block"
}

register_option sys.lifetimeSelection.progressFile : String := {
  defValue := ""
  descr := "optional progress file for canonical local lifetime derivations"
}

private def saveData (value : Expr) : MetaM Expr := do
  mkAuxDefinitionFor (← mkAuxDeclName `lifetime_selection_data) value (compile := false)

private def saveProof (type value : Expr) : MetaM Expr :=
  mkAuxTheorem type value (kind? := some `lifetime_selection_check)

private def prove (type : Expr) (rewrites : Array Expr := #[]) : TacticM Expr := do
  unless ← isProp type do throwError "local lifetime premise is not a proposition: {type}"
  if rewrites.isEmpty then
    -- The auxiliary declaration is the one synchronous kernel check. Avoid first reducing
    -- the same canonical equation in a tactic and then checking that reduction again.
    if type.isAppOfArity ``Eq 3 then
      return ← saveProof type (← mkEqRefl type.getAppArgs[2]!)
    if type.isAppOfArity ``List.Perm 3 then
      let args := type.getAppArgs
      if ← isDefEq args[1]! args[2]! then
        return ← saveProof type (← mkAppM ``List.Perm.refl #[args[1]!])
  let goal ← mkFreshExprMVar type
  let saved ← getGoals
  setGoals [goal.mvarId!]
  evalTactic (← `(tactic| try dsimp only [Bounded, Covers]))
  for proof in rewrites do
    let name := proof.constName!
    evalTactic (← `(tactic| try simp only [$(mkIdent name):ident]))
  unless (← getGoals).isEmpty do
    evalTactic (← `(tactic| first | rfl | decide +kernel | constructor <;> decide +kernel))
  unless (← getGoals).isEmpty do throwError "local lifetime premise remains open"
  setGoals saved
  let value ← instantiateMVars goal
  if value.hasMVar then throwError "local lifetime premise has unresolved metavariables"
  saveProof type value

private def checked (type value : Expr) : MetaM Expr := saveProof type value

private def listAppend (type left right : Expr) : Expr :=
  mkApp3 (mkConst ``List.append [Level.zero]) type left right

private def leaseAppend (left right : Expr) : Expr := listAppend (mkConst ``Lease) left right

private def lengthOf (leases : Expr) : Expr :=
  mkApp2 (mkConst ``List.length [Level.zero]) (mkConst ``Lease) leases

private def ledger (live : Expr) (peak clock : Nat) : Expr :=
  mkApp3 (mkConst ``Ledger.mk) live (toExpr peak) (toExpr clock)

private structure Tree where
  lo : Nat
  hi : Nat
  count : Nat
  data : Expr
  bounded : Expr
  size : Expr
  entries : List Lease
  children : Array Tree
  deriving Inhabited

private def leaf (lo hi : Nat) (entries : List Lease) : TacticM Tree := do
  let data ← saveData (toExpr entries)
  let bounded ← prove (mkApp3 (mkConst ``Bounded) (toExpr lo) (toExpr hi) data)
  let size ← prove (← mkEq (lengthOf data) (toExpr entries.length))
  return ⟨lo, hi, entries.length, data, bounded, size, entries, #[]⟩

private def branch (left right : Tree) : TacticM Tree := do
  if left.count + right.count == 0 then return ← leaf left.lo right.hi []
  let data ← saveData (leaseAppend left.data right.data)
  let boundedType := mkApp3 (mkConst ``Bounded) (toExpr left.lo) (toExpr right.hi) data
  let order ← prove (← mkAppM ``And #[← mkAppM ``LE.le #[toExpr left.lo, toExpr left.hi],
    ← mkAppM ``LE.le #[toExpr left.hi, toExpr right.hi]])
  let bounded ← checked boundedType (mkAppN (mkConst ``bounded_append)
    #[toExpr left.lo, toExpr left.hi, toExpr right.hi, left.data, right.data,
      left.bounded, right.bounded, order])
  let size ← checked (← mkEq (lengthOf data) (toExpr (left.count + right.count)))
    (mkAppN (mkConst ``length_append) #[left.data, right.data, toExpr left.count,
      toExpr right.count, left.size, right.size])
  return ⟨left.lo, right.hi, left.count + right.count, data, bounded, size, [], #[left, right]⟩

private partial def buildTree (lo hi : Nat) (entries : List Lease) : TacticM Tree := do
  if hi - lo ≤ 32 || entries.isEmpty then return ← leaf lo hi entries
  let mid := (lo + hi) / 2
  branch (← buildTree lo mid (entries.filter fun lease ↦ code lease.key < mid))
    (← buildTree mid hi (entries.filter fun lease ↦ mid ≤ code lease.key))

private def intersects (tree : Tree) (keys : List Key) : Bool :=
  keys.any fun key ↦ tree.lo ≤ code key && code key < tree.hi

private partial def collect (tree : Tree) (keys : List Key) : List Lease :=
  if !intersects tree keys then []
  else if tree.children.isEmpty then tree.entries.filter fun lease ↦ keys.contains lease.key
  else tree.children.toList.flatMap fun child ↦ collect child keys

private structure Replacement where
  tree : Tree
  before : Expr
  after : Expr
  selection : Expr

private partial def replace (tree : Tree) (keys : List Key) (keyExpr : Expr)
    (result : List Lease) : TacticM Replacement := do
  if !intersects tree keys then
    let outsideType ← do
      let keyType := toTypeExpr Key
      withLocalDeclD `key keyType fun key ↦ do
        let member ← mkAppM ``Membership.mem #[keyExpr, key]
        let coded := mkApp (mkConst ``LifetimeSelection.code) key
        let outside ← mkAppM ``Or #[← mkAppM ``LT.lt #[coded, toExpr tree.lo],
          ← mkAppM ``LE.le #[toExpr tree.hi, coded]]
        mkForallFVars #[key] (← mkArrow member outside)
    let outside ← prove outsideType
    let apart := mkAppN (mkConst ``apart_of_bounds)
      #[toExpr tree.lo, toExpr tree.hi, tree.data, keyExpr, tree.bounded, outside]
    let proof ← mkAppM ``LifetimeSelection.skip #[keyExpr, tree.data, apart]
    let selection ← saveProof (← inferType proof) proof
    return ⟨tree, toExpr ([] : List Lease), toExpr ([] : List Lease), selection⟩
  if tree.children.isEmpty && tree.hi - tree.lo ≤ 32 then
    let beforeValues := tree.entries.filter fun lease ↦ keys.contains lease.key
    let foreign := tree.entries.filter fun lease ↦ !keys.contains lease.key
    let afterValues := result.filter fun lease ↦
      tree.lo ≤ LifetimeSelection.code lease.key && LifetimeSelection.code lease.key < tree.hi
    let updated := (foreign ++ afterValues).mergeSort (fun a b ↦ code a.key ≤ code b.key)
    let next ← leaf tree.lo tree.hi updated
    let before ← saveData (toExpr beforeValues)
    let after ← saveData (toExpr afterValues)
    let foreignExpr ← saveData (toExpr foreign)
    let rule := mkAppN (mkConst ``direct)
      #[keyExpr, tree.data, next.data, before, after, foreignExpr]
    let type ← inferType rule
    let (proof, _) ← forallBoundedTelescope type (some 3) fun premises _ ↦ do
      let mut value := rule
      for premise in premises do value := mkApp value (← prove (← inferType premise))
      pure (value, ())
    let selection ← saveProof (← inferType proof) proof
    return ⟨next, before, after, selection⟩
  let children ← if tree.children.isEmpty then do
      let mid := (tree.lo + tree.hi) / 2
      pure #[← leaf tree.lo mid [], ← leaf mid tree.hi []]
    else pure tree.children
  let left ← replace children[0]! keys keyExpr result
  let right ← replace children[1]! keys keyExpr result
  let next ← branch left.tree right.tree
  let before ← saveData (leaseAppend left.before right.before)
  let after ← saveData (leaseAppend left.after right.after)
  let target := mkAppN (mkConst ``Selection) #[keyExpr, tree.data, next.data, before, after]
  let selection ← checked target (← mkAppM ``LifetimeSelection.join
    #[left.selection, right.selection])
  return ⟨next, before, after, selection⟩

private def expand (tree : Tree) (keys : List Key) : TacticM Tree := do
  let mut current := tree
  while keys.any (fun key ↦ current.hi ≤ code key) do
    let empty ← leaf current.hi (2 * current.hi) []
    current ← branch current empty
  return current

private structure Part where
  data : Expr
  before : Expr
  after : Expr
  proof : Expr

private def joinParts (timing env : Expr) (left right : Part) : TacticM Part := do
  let data ← saveData (listAppend (mkConst ``SysOp) left.data right.data)
  let target := mkAppN (mkConst ``Derivation) #[timing, env, data, left.before, right.after]
  let proof ← checked target (← mkAppM ``LifetimeSelection.append #[left.proof, right.proof])
  return ⟨data, left.before, right.after, proof⟩

private def checkRun (timing env ops before after : Expr)
    (values : List SysOp) (envValue : String → Nat) (initial : Ledger) : TacticM Expr := do
  let type ← mkEq (mkApp4 (mkConst ``Lifetimes.run) timing env ops before)
    (mkApp2 (mkConst ``Option.some [Level.zero]) (mkConst ``Ledger) after)
  if let [op] := values then
    if let .releaseAncilla count := op.kind then
      let keys := initial.live.map Lease.key
      if releasedKeys envValue op == keys &&
          WholeTraceSSA.ascending (keys.map code) then
        let rule := mkAppN (mkConst ``WholeAllocationRelease.step_all)
          #[timing, env, before, toExpr op, toExpr count]
        let ruleType ← inferType rule
        let proof ← forallBoundedTelescope ruleType (some 9) fun premises _ ↦ do
          let mut proof := rule
          for i in [:premises.size] do
            let premise := premises[i]!
            let premiseType ← inferType premise
            let solved ← if i == 6 then do
                let rule ← mkAppM ``WholeAllocationRelease.keys_unique #[toExpr keys]
                let readyType ← whnf (← inferType rule)
                let .forallE _ orderedType _ _ := readyType
                  | throwError "whole release lost its ordered-key premise"
                let ordered ← prove orderedType
                checked premiseType (mkApp rule ordered)
              else prove premiseType
            proof := mkApp proof solved
          pure proof
        let step ← saveProof (← inferType proof) proof
        return ← checked type (← mkAppM ``singleton_run #[step])
  prove type

private def assemble (timing env operations initial expected : Expr) : TacticM Expr := do
  let blockSize := sys.lifetimeSelection.blockSize.get (← getOptions)
  if blockSize == 0 then throwError "lifetime selection block size must be positive"
  let timingValue ← unsafe Meta.evalExpr SysParams (mkConst ``SysParams) timing
  let envType ← mkArrow (mkConst ``String) (mkConst ``Nat)
  let envValue ← unsafe Meta.evalExpr (String → Nat) envType env
  let initialValue ← unsafe Meta.evalExpr Ledger (toTypeExpr Ledger) initial
  let mut limit := 32
  while initialValue.live.any (fun lease ↦ limit ≤ code lease.key) do limit := 2 * limit
  let sorted := initialValue.live.mergeSort (fun a b ↦ code a.key ≤ code b.key)
  let mut tree ← buildTree 0 limit sorted
  let mut peak := initialValue.peak
  let mut clock := initialValue.lastStart
  let mut before ← saveData (ledger tree.data peak clock)
  let reference := before
  let initialSame ← prove (mkApp2 (mkConst ``LifetimeLeaseRefinement.Equivalent) initial reference)
  let progress := sys.lifetimeSelection.progressFile.get (← getOptions)
  let mut pending := [operations]
  let mut parts : Array Part := #[]
  let mut count := 0
  let mut maxLocal := 0
  let mut maxRetained := 0
  while !pending.isEmpty do
    let piece :: tail := pending | throwError "lifetime selection lost an instruction piece"
    pending := tail
    let expression ← match piece with
      | .const name [] => pure (← getConstInfoDefn name).value
      | _ => pure piece
    if expression.isAppOfArity ``List.append 3 then
      pending := expression.getAppArgs[1]! :: expression.getAppArgs[2]! :: pending
      continue
    let values ← unsafe Meta.evalExpr (List SysOp) (toTypeExpr (List SysOp)) piece
    let mut remaining := values
    while !remaining.isEmpty do
      -- Proof facts live in the environment. Transient unification/reduction caches need
      -- not retain the previous blocks' expanded terms for the rest of a large file.
      Meta.resetCache
      let first :: _ := remaining | throwError "lifetime selection lost the next instruction"
      let broad := (LifetimeFrame.touched envValue first).length > 64
      let batchOps := if broad then [first] else
        (remaining.take blockSize).takeWhile fun op ↦
          (LifetimeFrame.touched envValue op).length ≤ 64
      remaining := remaining.drop batchOps.length
      let ops ← saveData (toExpr batchOps)
      let keys := (batchOps.flatMap (LifetimeFrame.touched envValue)).eraseDups
      let keyExpr ← saveData (toExpr keys)
      -- Expanding an empty upper identity range changes no live lease or physical count.
      tree ← expand tree keys
      let localValues := collect tree keys
      let localInitial : Ledger := ⟨localValues, localValues.length, clock⟩
      let some localFinal := Lifetimes.run timingValue envValue batchOps localInitial
        | throwError "canonical local lifetime run rejected instruction block at offset {count}"
      let replacement ← replace tree keys keyExpr localFinal.live
      let localBefore ← saveData (ledger replacement.before localValues.length clock)
      let localAfter ← saveData (toExpr localFinal)
      let permType ← mkAppM ``List.Perm #[replacement.after, toExpr localFinal.live]
      let perm ← prove permType
      let selection ← mkAppM ``selected_after #[replacement.selection, perm]
      let selection ← saveProof (← inferType selection) selection
      let covered ← prove (mkApp3 (mkConst ``Covers) env keyExpr ops)
      let accepted ← checkRun timing env ops localBefore localAfter batchOps envValue localInitial
      let foreignCount := tree.count - localValues.length
      if !broad then maxLocal := max maxLocal localFinal.peak
      maxRetained := max maxRetained foreignCount
      peak := max peak (foreignCount + localFinal.peak)
      clock := localFinal.lastStart
      let after ← saveData (ledger replacement.tree.data peak clock)
      let rule := mkAppN (mkConst ``LifetimeSelection.block)
        #[timing, env, ops, keyExpr, before, after, localBefore, localAfter,
          toExpr foreignCount, selection, covered, accepted]
      let proof ← forallBoundedTelescope (← inferType rule) (some 6) fun premises _ ↦ do
        let mut value := rule
        for premise in premises do
          value := mkApp value (← prove (← inferType premise) #[tree.size])
        pure value
      let proof ← saveProof (← inferType proof) proof
      parts := parts.push ⟨ops, before, after, proof⟩
      tree := replacement.tree
      before := after
      count := count + batchOps.length
      if !progress.isEmpty && (parts.size % 8 == 0 || broad) then
        IO.FS.writeFile progress
          s!"checked {count} instructions; {parts.size} local blocks; peak {peak}\n"
  if !progress.isEmpty then IO.FS.writeFile progress s!"joining {parts.size} local blocks\n"
  let empty := toExpr ([] : List SysOp)
  let done := mkApp3 (mkConst ``LifetimeSelection.nil) timing env before
  let mut result : Part := ⟨empty, before, before, done⟩
  for part in parts.reverse do
    Meta.resetCache
    result ← joinParts timing env part result
  let same ← prove (← mkEq operations result.data)
  let transported ← mkAppM ``LifetimeSelection.transport #[same, result.proof]
  let rebased ← mkAppM ``LifetimeSelection.rebase #[initialSame, transported]
  let target := mkAppN (mkConst ``Derivation) #[timing, env, operations, initial, expected]
  let proof ← if ← isDefEq result.after expected then checked target rebased else do
    let same ← prove (mkApp2 (mkConst ``LifetimeLeaseRefinement.Equivalent) result.after expected)
    checked target (← mkAppM ``LifetimeSelectionResult.finish #[rebased, same])
  logInfo (m!"lifetime selection: {count} instructions; {parts.size} local blocks; " ++
    m!"ordinary local peak {maxLocal}; omitted live leases up to {maxRetained}")
  return proof

/-- `lifetime_by_selection` proves a lifetime check from the leases that each step selects. -/
elab "lifetime_by_selection" : tactic => do
  let goal ← getMainGoal
  goal.withContext do
    let target ← instantiateMVars (← goal.getType)
    unless target.isAppOfArity ``Derivation 5 do
      throwError "lifetime_by_selection expects LifetimeSelection.Derivation"
    let args := target.getAppArgs
    withOptions (Lean.Elab.async.set · false) do
      goal.assign (← assemble args[0]! args[1]! args[2]! args[3]! args[4]!)
    replaceMainGoal []

#verify_clean singleton_run
end FormalRV.QParamSpecSys.LifetimeSelectionAssembly
