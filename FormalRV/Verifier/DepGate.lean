/-
  FormalRV.Verifier.DepGate — ★★★★★★ **THE CHAIN GATE: a theorem must CITE the rows it claims to rest on.**

  `#verify_clean` answers "is it proved?".  It cannot answer the question the chaining programme
  asks — "if THIS gadget's spec were wrong, would THAT theorem break?" — because that is a
  DEPENDENCY property: the top theorem's transitive constant closure must contain the parsed
  block (`shAdderReq`, …) and the callee row (`adder_correct_via_chain`, …), and must NOT contain
  the legacy proof that bypasses the row (`shor_correct`, `modmult_MCP_gate_apply_encode`, …).
  Memory: `the-seventh-link-is-closed-shor-from-the-chained-row` — the legacy `shor_correct`
  never read the `modMulMCP` row; a wrong `modMulMCP` spec text would not have broken it.

      #chain_gate root cites [p₁, p₂, …] avoids [n₁, n₂, …]

  succeeds iff every `pᵢ` is in the transitive closure of `root` (type + value, kernel constants)
  and no `nⱼ` is.  Otherwise it is an ELABORATION ERROR and the build fails.  Every name — positive
  and negative — must resolve: asserting that a chain avoids a legacy theorem requires that theorem
  to be IN SCOPE, so that a renamed legacy theorem cannot make the negative list vacuous.

  ⚠ A dependency check is NOT a proof of relevance: a theorem can cite a row and use it only in a
  dead branch.  The gate is a necessary condition; the `_via_chain` twin discipline (same statement
  as the legacy theorem, ONE `hstep` swapped) is what makes the citation load-bearing.

  No `sorry`, no `axiom`, no `native_decide`.
-/
import Lean

open Lean Elab Command

namespace FormalRV.Verifier

/-- ★ the transitive constant closure of `root`: every constant reachable through the TYPE and
    the VALUE (proof term) of every constant reached.  Kernel-level: `getUsedConstants` reads the
    `Expr`, so a `simp` lemma used by a `simp` call is here, and a `def` mentioned only in a
    docstring is not. -/
partial def depClosure (env : Environment) (root : Name) : NameSet := Id.run do
  let mut seen : NameSet := {}
  let mut stack : List Name := [root]
  while !stack.isEmpty do
    let n := stack.head!
    stack := stack.tail!
    if seen.contains n then continue
    seen := seen.insert n
    match env.find? n with
    | some ci =>
      let cs := ci.type.getUsedConstants ++ (ci.value?.map (·.getUsedConstants)).getD #[]
      for c in cs do
        if !seen.contains c then stack := c :: stack
    | none => pure ()
  return seen

/-- resolve the three name groups and compute (missing positives, present negatives). -/
def chainGateCheck (root : Ident) (pos neg : Array Ident) :
    CommandElabM (Name × List Name × List Name × Nat) := do
  let rootName ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo root
  let posNames ← pos.toList.mapM
    (fun (i : Ident) => liftCoreM <| realizeGlobalConstNoOverloadWithInfo i)
  let negNames ← neg.toList.mapM
    (fun (i : Ident) => liftCoreM <| realizeGlobalConstNoOverloadWithInfo i)
  let closure := depClosure (← getEnv) rootName
  let missing := posNames.filter (fun n => !closure.contains n)
  let present := negNames.filter (fun n => closure.contains n)
  return (rootName, missing, present, closure.size)

/-- `#chain_gate root cites [p, …] avoids [n, …]`: ACCEPT iff every `p` is in the transitive
    closure of `root` and no `n` is.  Every name must resolve.  Failure is a build error. -/
elab "#chain_gate " root:ident " cites " "[" pos:ident,* "]" " avoids " "[" neg:ident,* "]" :
    command => do
  let (rootName, missing, present, size) ← chainGateCheck root pos.getElems neg.getElems
  if missing.isEmpty && present.isEmpty then
    logInfo (m!"✓ chain gate ACCEPTS `{rootName}`: cites all {pos.getElems.size} required "
      ++ m!"constant(s), avoids all {neg.getElems.size} forbidden constant(s) "
      ++ m!"(closure size {size})")
  else
    throwError (m!"✗ chain gate REJECTS `{rootName}`.
"
      ++ m!"NOT cited (the chain does not rest on these): {missing}
"
      ++ m!"CITED but forbidden (the chain leaks through these): {present}")

/-- `#chain_gate_rejects root cites [p, …] avoids [n, …]`: the self-test twin — succeeds iff
    `#chain_gate` with the same lists would FAIL.  Lets a file assert that the gate can see a
    missing citation or a leak, without breaking the build. -/
elab "#chain_gate_rejects " root:ident " cites " "[" pos:ident,* "]" " avoids " "[" neg:ident,* "]" :
    command => do
  let (rootName, missing, present, _) ← chainGateCheck root pos.getElems neg.getElems
  if missing.isEmpty && present.isEmpty then
    throwError m!"✗ expected the chain gate to REJECT `{rootName}`, but it accepted"
  else
    logInfo (m!"✓ chain gate rejects `{rootName}` as expected "
      ++ m!"(not cited: {missing}; forbidden but cited: {present})")

/-- `#deps_of root on [n, …]`: the INFORMATIVE form — logs, for each `n`, whether it is in the
    closure of `root`.  Never fails.  Use it to FIND the lists before pinning them with
    `#chain_gate`. -/
elab "#deps_of " root:ident " on " "[" names:ident,* "]" : command => do
  let rootName ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo root
  let env ← getEnv
  let closure := depClosure env rootName
  let mut msg : MessageData := m!"closure of `{rootName}` has {closure.size} constants"
  for i in names.getElems do
    let n ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo i
    msg := msg ++ m!"\n  {if closure.contains n then "✓ cites " else "✗ avoids"} {n}"
  logInfo msg

end FormalRV.Verifier

/-! ## Self-tests: the gate sees a real citation and refuses a missing one. -/

namespace FormalRV.Verifier.DepGateSelfTest

theorem leaf_fact : (2 : Nat) + 2 = 4 := rfl
theorem other_fact : (3 : Nat) + 3 = 6 := rfl
theorem composite_fact : (2 : Nat) + 2 = 4 ∧ (1 : Nat) = 1 := ⟨leaf_fact, rfl⟩

#chain_gate composite_fact cites [leaf_fact] avoids [other_fact]
#chain_gate_rejects composite_fact cites [other_fact] avoids []
#chain_gate_rejects composite_fact cites [leaf_fact] avoids [leaf_fact]
#deps_of composite_fact on [leaf_fact, other_fact]

end FormalRV.Verifier.DepGateSelfTest
