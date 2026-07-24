/-
  FormalRV.ShorLanguage.Syntax — the frozen syntactic language of Shor programs.

  FROZEN boundary module (ARCHITECTURE.md §3, REFACTOR_PLAN_SPEC_DRIVEN.md B1). The auditable
  algorithm AS DATA: a program is a CLOSED symbolic term with first-class loops (`forRange`) and
  explicit symbolic parameters (`NatExpr`), so the parametric GENERATOR is frozen (B1.2). No
  arbitrary-unitary escape hatch.

  The language spans two abstraction levels in one IR:
    * high-level skeleton ops (`prepare`, `cmul`, `iqft`, `measure`) — the vanilla-Shor algorithm;
    * gate-level detail ops (`h`, `cRot`, `swap`, `cAddModN`, `ctrlBy`) — the DECOMPOSITION of the
      QFT and controlled-modular-multiplication primitives (see `Shor.Program.QFT` / `.ModMul`).

  Imports nothing, depends on no proof. Changes require out-of-band (CODEOWNERS) approval.
-/
namespace FormalRV.ShorLanguage

/-- Symbolic natural-number expressions: parameters, loop variables, and the index/constant
    arithmetic the gate-level programs need (all explicit syntax). -/
inductive NatExpr where
  | var (name : String)
  | lit (n : Nat)
  | add (a b : NatExpr)
  | sub (a b : NatExpr)
  | mul (a b : NatExpr)
  | div (a b : NatExpr)
  | pow (a b : NatExpr)
  | mod (a b : NatExpr)
deriving DecidableEq, Repr

/-- Render a `NatExpr` (generated, never hand-maintained). -/
def NatExpr.pretty : NatExpr → String
  | .var s   => s
  | .lit n   => toString n
  | .add a b => a.pretty ++ " + " ++ b.pretty
  | .sub a b => a.pretty ++ " - " ++ b.pretty
  | .mul a b => a.pretty ++ "·" ++ b.pretty
  | .div a b => a.pretty ++ "/" ++ b.pretty
  | .pow a b => a.pretty ++ "^(" ++ b.pretty ++ ")"
  | .mod a b => a.pretty ++ " mod " ++ b.pretty

/-- The frozen Shor statement language (directly recursive ⇒ `DecidableEq`/`Repr` derive). -/
inductive Stmt where
  /-- No-op. -/
  | skip
  -- ── high-level skeleton ops ──
  /-- Hadamard layer on the phase register (uniform superposition). -/
  | prepare
  /-- Controlled-`U^(2^power)`: `|x⟩ ↦ |a^(2^power)·x mod N⟩`, ctrl phase qubit `power`. -/
  | cmul (power : NatExpr)
  /-- Inverse QFT on the phase register. -/
  | iqft
  /-- Measure the phase register. -/
  | measure
  -- ── gate-level detail ops ──
  /-- Hadamard on qubit `q`. -/
  | h (q : NatExpr)
  /-- Controlled phase rotation `R_level = diag(1, e^{2πi/2^level})`, ctrl `ctrl`, target `targ`. -/
  | cRot (ctrl targ level : NatExpr)
  /-- Swap qubits `a` and `b`. -/
  | swap (a b : NatExpr)
  /-- Controlled modular addition of `addend` (mod N), controlled by qubit `ctrl`. -/
  | cAddModN (ctrl addend : NatExpr)
  /-- An annotation line (for readable rendering). -/
  | note (msg : String)
  /-- `body`, all controlled by qubit `control`. -/
  | ctrlBy (control : NatExpr) (body : Stmt)
  -- ── control flow ──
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
  | .h q            => [ind ++ "H(" ++ NatExpr.pretty q ++ ")"]
  | .cRot c t l     => [ind ++ "cR(ctrl=" ++ NatExpr.pretty c ++ ", targ=" ++ NatExpr.pretty t
                          ++ ", 2π/2^(" ++ NatExpr.pretty l ++ "))"]
  | .swap a b       => [ind ++ "swap(" ++ NatExpr.pretty a ++ ", " ++ NatExpr.pretty b ++ ")"]
  | .cAddModN c a   => [ind ++ "cAddModN(ctrl=" ++ NatExpr.pretty c ++ ", += " ++ NatExpr.pretty a ++ ")"]
  | .note m         => [ind ++ "// " ++ m]
  | .ctrlBy c b     => (ind ++ "controlled by qubit " ++ NatExpr.pretty c ++ ":") :: Stmt.render (ind ++ "  ") b
  | .seq a b        => Stmt.render ind a ++ Stmt.render ind b
  | .forRange v lo hi b =>
      (ind ++ "for " ++ v ++ " in " ++ NatExpr.pretty lo ++ " ..< " ++ NatExpr.pretty hi ++ " do")
        :: Stmt.render (ind ++ "  ") b

/-- Human-auditable rendering of a whole program (generated from the AST). -/
def ShorProg.pretty (p : ShorProg) : String := String.intercalate "\n" (p.render "")

end FormalRV.ShorLanguage
