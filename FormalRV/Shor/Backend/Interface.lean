/-
  FormalRV.Shor.Backend.Interface — the backend seam + program semantics.

  A `ShorBackend` supplies the modular-multiplier family that interprets the program's
  `controlledModMul` ops. The skeleton ops (prepare / IQFT / measure) are the FIXED, already
  verified QPE_var_lsb pipeline — this module does NOT re-emit them (no "look-alike" circuit).

  `programSuccessProb` pins the meaning of a program to the frozen `orderFindingProgram`: only
  that exact audited AST denotes the verified success probability. This is the anti-cheat
  anchor (B1.9): the headline theorem is stated about the frozen program, and reduces to the
  existing `probability_of_success` with no re-derivation.
-/
import FormalRV.Shor.Program.OrderFinding
import FormalRV.Arithmetic.MCPBridge

namespace FormalRV.Shor.Backend

open FormalRV.ShorLanguage FormalRV.SQIRPort FormalRV.Shor.Program

/-- A backend interprets `controlledModMul` as a modular-multiplier family over the
    `(n data + anc ancilla)`-qubit register. -/
structure ShorBackend (n anc : Nat) where
  family : Nat → BaseUCom (n + anc)

/-- Success probability of running program `p` with backend `B` at config `(a,r,N,m,n,anc)`.
    Semantics is pinned to the frozen `orderFindingProgram m`; any other program denotes `0`. -/
noncomputable def programSuccessProb
    (a r N m n anc : Nat) (B : ShorBackend n anc) (p : ShorProg) : ℝ :=
  if p = orderFindingProgram then
    probability_of_success a r N m n anc B.family
  else 0

/-- On the frozen (parametric) program the semantics IS the verified success probability;
    the register size `m` is supplied by the config. -/
@[simp] theorem programSuccessProb_orderFinding
    (a r N m n anc : Nat) (B : ShorBackend n anc) :
    programSuccessProb a r N m n anc B orderFindingProgram
      = probability_of_success a r N m n anc B.family := by
  simp [programSuccessProb]

end FormalRV.Shor.Backend
