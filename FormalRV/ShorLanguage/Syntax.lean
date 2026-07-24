/-
  FormalRV.ShorLanguage.Syntax — the frozen syntactic language of Shor programs.

  FROZEN boundary module (ARCHITECTURE.md §3, REFACTOR_PLAN_SPEC_DRIVEN.md B1). The auditable
  algorithm AS DATA: a program is a CLOSED symbolic term with a first-class loop (`forRange`) and
  explicit symbolic parameters (`NatExpr`), so the parametric GENERATOR is frozen (B1.2). No
  arbitrary-unitary escape hatch — only the named high-level ops below can appear.

  This is the ALGORITHM-level language. The elementary-gate detail of the oracle op `cmul` is the
  repo's own `Gate` IR (X/CX/CCX) — see `Shor.Program.ConcreteCircuit`, which renders the actual
  `modmult_MCP_gate` — so this module does NOT re-invent a gate decomposition.

  Imports nothing, depends on no proof. Changes require out-of-band (CODEOWNERS) approval.
-/
namespace FormalRV.ShorLanguage

/-- Symbolic natural-number expressions: parameters and loop variables are explicit syntax. -/
inductive NatExpr where
  /-- A symbolic variable, e.g. the register size `"m"` or a loop variable `"i"`. -/
  | var (name : String)
  /-- A literal. -/
  | lit (n : Nat)
deriving DecidableEq, Repr

/-- Render a `NatExpr` (generated, never hand-maintained). -/
def NatExpr.pretty : NatExpr → String
  | .var s => s
  | .lit n => toString n

/-- The frozen Shor statement language (directly recursive ⇒ `DecidableEq`/`Repr` derive). -/
inductive Stmt where
  /-- No-op. -/
  | skip
  /-- Hadamard layer on the phase register (uniform superposition) — the repo's `npar_H`. -/
  | prepare
  /-- Controlled-`U^(2^power)`: `|x⟩ ↦ |a^(2^power)·x mod N⟩`, ctrl phase qubit `power`. The oracle
      call; its elementary-gate form is `modmult_MCP_gate` (see `ConcreteCircuit`). -/
  | cmul (power : NatExpr)
  /-- Inverse QFT on the phase register — the repo's `QFTinv` (a PRIMITIVE unitary). -/
  | iqft
  /-- Measure the phase register. -/
  | measure
  /-- Sequential composition. -/
  | seq (a b : Stmt)
  /-- `for loopVar in lo ..< hi do body` — a first-class symbolic loop. -/
  | forRange (loopVar : String) (lo hi : NatExpr) (body : Stmt)
deriving DecidableEq, Repr

/-- A Shor program is a statement (sequenced with `⨾`). -/
abbrev ShorProg := Stmt

@[inherit_doc] infixr:25 " ⨾ " => Stmt.seq

/-- Render a statement to lines (structurally recursive; flattens `seq`, drops `skip`). -/
def Stmt.render (ind : String) : Stmt → List String
  | .skip           => []
  | .prepare        => [ind ++ "H⊗ᵐ"]
  | .cmul p         => [ind ++ "ctrl-U^(2^" ++ NatExpr.pretty p ++ ")"]
  | .iqft           => [ind ++ "QFT⁻¹"]
  | .measure        => [ind ++ "measure"]
  | .seq a b        => Stmt.render ind a ++ Stmt.render ind b
  | .forRange v lo hi b =>
      (ind ++ "for " ++ v ++ " in " ++ NatExpr.pretty lo ++ " ..< " ++ NatExpr.pretty hi ++ " do")
        :: Stmt.render (ind ++ "  ") b

/-- Human-auditable rendering of a whole program (generated from the AST). -/
def ShorProg.pretty (p : ShorProg) : String := String.intercalate "\n" (p.render "")

end FormalRV.ShorLanguage
