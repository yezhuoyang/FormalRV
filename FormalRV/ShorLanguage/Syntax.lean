/-
  FormalRV.ShorLanguage.Syntax — the frozen syntactic language of Shor programs.

  This is a FROZEN boundary module (see ARCHITECTURE.md §3, REFACTOR_PLAN_SPEC_DRIVEN.md B1):
  it defines the *auditable algorithm as data* — a first-class, serializable AST of NAMED
  quantum operations, with NO arbitrary-unitary escape hatch. Semantics, backends, and proofs
  live in separate layers and may import this; this module imports nothing and depends on no
  proof, so the algorithm is meaningful before any implementation exists.

  Changes here require out-of-band approval (CODEOWNERS): weakening the syntax is a way to
  weaken every theorem stated about a program.
-/
namespace FormalRV.ShorLanguage

/-- The named quantum operations of the (vanilla) Shor order-finding skeleton.
    A finite, closed set — the only way to build a program. There is deliberately no
    `oracle : (State → State) → ShorOp` escape hatch that would make audit impossible. -/
inductive ShorOp where
  /-- Hadamards on the phase register (uniform superposition). -/
  | preparePhase
  /-- Controlled-`U^(2^power)`: the arithmetic backend call — multiply by `a^(2^power) mod N`,
      controlled by phase qubit `power`. The only parametric operation. -/
  | controlledModMul (power : Nat)
  /-- Inverse QFT on the phase register. -/
  | inverseQFT
  /-- Measure the phase register. -/
  | measurePhase
deriving DecidableEq, Repr

/-- A Shor program is a finite sequence of named ops: a first-class, serializable AST. -/
abbrev ShorProg := List ShorOp

/-- Structural read: the list of `controlledModMul` powers a program calls, in order.
    This makes the AST's internal structure semantically inspectable (a well-formed
    order-finding program calls `controlled-U^(2^i)` for each `i`). -/
def modMulPowers : ShorProg → List Nat
  | [] => []
  | ShorOp.controlledModMul k :: rest => k :: modMulPowers rest
  | _ :: rest => modMulPowers rest

/-- Human-readable rendering of one op (generated from the AST, never maintained by hand). -/
def ShorOp.pretty : ShorOp → String
  | .preparePhase       => "prepare      H^⊗m       (phase register → uniform superposition)"
  | .controlledModMul k => s!"cModMul[{k}]   controlled-U^(2^{k})   (× a^(2^{k}) mod N, ctrl phase qubit {k})"
  | .inverseQFT         => "iqft         QFT⁻¹       (inverse QFT on phase register)"
  | .measurePhase       => "measure      M           (measure phase register → outcome x)"

/-- Human-readable rendering of a whole program (generated from the AST). -/
def ShorProg.pretty (p : ShorProg) : String :=
  String.intercalate "\n" (p.zipIdx.map (fun (op, i) => s!"  {i} │ {op.pretty}"))

end FormalRV.ShorLanguage
