/-
  FormalRV.ShorLanguage.Syntax — the frozen syntactic language of Shor programs.

  FROZEN boundary module (ARCHITECTURE.md §3, REFACTOR_PLAN_SPEC_DRIVEN.md B1): the auditable
  algorithm AS DATA. A program is a CLOSED symbolic term — loops are first-class (`forRange`) and
  parameters (`m`) / loop variables (`i`) are explicit `NatExpr` syntax — so the *parametric
  generator itself* is frozen and hashable (B1.2), not merely one unrolled instance. There is no
  arbitrary-unitary escape hatch: only the named ops below can appear.

  Imports nothing; depends on no proof — the algorithm is meaningful before any implementation.
  Changes require out-of-band (CODEOWNERS) approval.
-/
namespace FormalRV.ShorLanguage

/-- Symbolic natural-number expressions: parameters and loop variables are explicit syntax
    (so `m` and `i` appear in the frozen term, not a concrete number). -/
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

/-- The frozen Shor statement language. Directly recursive (so `DecidableEq`/`Repr` derive);
    `seq` sequences and `forRange` is a first-class loop, making a program one closed term. -/
inductive Stmt where
  /-- No-op (identity program). -/
  | skip
  /-- Hadamard layer on the phase register (uniform superposition). -/
  | prepare
  /-- Controlled-`U^(2^power)`: the arithmetic backend call — `|x⟩ ↦ |a^(2^power)·x mod N⟩`,
      controlled by phase qubit `power`. The only parametric operation. -/
  | cmul (power : NatExpr)
  /-- Inverse QFT on the phase register. -/
  | iqft
  /-- Measure the phase register. -/
  | measure
  /-- Sequential composition. -/
  | seq (a b : Stmt)
  /-- `for loopVar in 0 ..< upTo do body` — a first-class symbolic loop. -/
  | forRange (loopVar : String) (upTo : NatExpr) (body : Stmt)
deriving DecidableEq, Repr

/-- A Shor program is a statement (sequenced with `⨾`). -/
abbrev ShorProg := Stmt

@[inherit_doc] infixr:25 " ⨾ " => Stmt.seq

/-- Render a statement to lines (structurally recursive; flattens `seq`, skips `skip`). -/
def Stmt.render (ind : String) : Stmt → List String
  | .skip           => []
  | .prepare        => [ind ++ "H⊗ᵐ"]
  | .cmul p         => [ind ++ "ctrl-U^(2^" ++ NatExpr.pretty p ++ ")"]
  | .iqft           => [ind ++ "QFT⁻¹"]
  | .measure        => [ind ++ "measure"]
  | .seq a b        => Stmt.render ind a ++ Stmt.render ind b
  | .forRange v n b =>
      (ind ++ "for " ++ v ++ " in 0 ..< " ++ NatExpr.pretty n ++ " do") :: Stmt.render (ind ++ "  ") b

/-- Human-auditable rendering of a whole program (generated from the AST, never hand-written). -/
def ShorProg.pretty (p : ShorProg) : String := String.intercalate "\n" (p.render "")

end FormalRV.ShorLanguage
