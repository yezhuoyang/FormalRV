import FormalRV.Verifier.ProofGate

/-! A regression gate for reusing a saved parametric theorem at large inputs.
Inspect the submitted proof body without unfolding its dependencies. Require a direct
application of the named theorem and a bounded syntax tree, including its arguments.
This checks per-instance proof sharing, not the complexity of the saved theorem or the
execution of the certified program. Kernel checking and `#verify_clean` remain separate.
-/
namespace FormalRV.Verifier.ProofSharing
open Lean Elab Command

def nodes : Expr → Nat
  | .app f a => 1 + nodes f + nodes a
  | .lam _ t b _ | .forallE _ t b _ => 1 + nodes t + nodes b
  | .letE _ t v b _ => 1 + nodes t + nodes v + nodes b
  | .mdata _ b | .proj _ _ b => 1 + nodes b
  | _ => 1

private def inspect (root saved : Ident) : CommandElabM (Name × Name × Bool × Nat) := do
  let name ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo root
  let family ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo saved
  let info ← getConstInfo name
  let some value := info.value? | throwError m!"`{name}` has no proof body"
  unless ← liftTermElabM (Lean.Meta.isProp info.type) do
    throwError m!"`{name}` is not a proof"
  return (name, family, value.getAppFn.isConstOf family, nodes value)

elab "#verify_shared " root:ident " via " saved:ident " within " bound:num : command => do
  let (name, family, direct, count) ← inspect root saved
  unless direct do
    throwError m!"sharing gate: `{name}` does not directly apply `{family}`"
  unless count ≤ bound.getNat do
    throwError m!"sharing gate: `{name}` has {count} nodes, exceeding {bound.getNat}"
  logInfo m!"sharing ACCEPTS `{name}` via `{family}`: {count} nodes"

elab "#verify_shared_rejects " root:ident " via " saved:ident " within " bound:num :
    command => do
  let (name, _, direct, count) ← inspect root saved
  if direct && count ≤ bound.getNat then
    throwError m!"sharing gate: expected rejection of `{name}`"
  logInfo m!"sharing rejects `{name}` as expected: direct={direct}, nodes={count}"

namespace Controls
theorem family (n : Nat) : n = n := rfl
def small := family 2
def large := family 1000000000000000000
theorem bypass : (2 : Nat) = 2 := rfl

#verify_shared small via family within 16
#verify_shared large via family within 16
#verify_shared_rejects bypass via family within 16
#verify_shared_rejects small via family within 1
#verify_clean family
#verify_clean small
#verify_clean large
#verify_clean bypass
end Controls
end FormalRV.Verifier.ProofSharing
