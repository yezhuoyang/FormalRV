/-
  FormalRV.QEC.Parametric.PhysProg
  ────────────────────────────────
  **THE PHYSICAL-LEVEL PARAMETRIC PROGRAM.**  Definitions only.

  Until this file, `LSPhase.extract d` was a TOKEN: the resource count came from a cost model
  (`PhysSpec.checksPerRound`), not from emitted operations.  A number derived from a contract rather
  than from a program is not auditable, and should not be trusted.

  This module lowers `extract` to ACTUAL physical operations — `prep`, `cx`, `meas` — as a
  **parametric** program: the round loop stays a loop, the check loop stays a loop, the CNOT fan
  stays a loop.  So the physical program is a few dozen lines regardless of `d`, the check count, or
  the program length, and the gate count is then read off the emitted operations.

  ## Shared syntax

  `PhysProgS` reuses `IdxExpr` and the `skip / stmt / seq / forRange` shape of `QecProgS`
  (`Syntax.lean`) and `LSProg` (`Surgery.lean`).  One index language, one loop form, three layers —
  so a loop variable means the same thing at every level and the printer is the same shape.

  ## What one `extract` becomes

      for r in 0 .. d:                       -- d rounds of syndrome extraction
        for c in 0 .. checks:                -- one block per stabilizer check
          prep  X  anc[c]                    -- reset the syndrome ancilla
          for j in 0 .. weight:              -- the CNOT fan onto the check's support
            cx  anc[c]  supp[c,j]
          meas  X  anc[c]                    -- read it out

  matching `CheckBlock.ops` (PhysCircuit.lean:252-259) exactly: one prep, `|supp|` CNOTs, one meas
  per check per round.

  ## What the VM still supplies

  `supp[c,j]` — which data qubit the `j`-th leg of check `c` lands on — is a LAYOUT question.  It is
  emitted as a symbolic index `suppOf`, and the virtual machine resolves it.  That is the standing
  assumption: placement and routing are syscalls.  Nothing else about the physical program is
  assumed; the operations themselves are emitted.
-/
import FormalRV.QEC.Parametric.Surgery

namespace FormalRV.QEC.Parametric

open FormalRV.PPM.Prog

/-! ## §1. Physical statements over symbolic indices. -/

/-- Preparation / measurement basis, mirroring `QEC.Circuit.MeasBasis`. -/
inductive PBasis where
  | z | x
  deriving DecidableEq, Repr, Inhabited

/-- One physical operation at the parametric level.  The three constructors are exactly
`PhysOp`'s (`prep | cx | meas`, PhysCircuit.lean:56-61), with `Nat` qubit indices replaced by
symbolic `IdxExpr` so a loop body can name `anc[c]` rather than a numeral. -/
inductive PhysStmtS where
  | prep (b : PBasis) (q : IdxExpr)
  | cx (ctrl tgt : IdxExpr)
  | meas (b : PBasis) (q : IdxExpr)
  deriving DecidableEq, Repr, Inhabited

/-- The physical parametric program.  SAME shape as `QecProgS` and `LSProg`. -/
inductive PhysProgS where
  | skip
  | stmt (s : PhysStmtS)
  | seq (a b : PhysProgS)
  | forRange (v : String) (lo hi : IdxExpr) (body : PhysProgS)
  deriving Inhabited

/-! ## §2. The syndrome-extraction block, emitted as operations. -/

/-- The `j`-th support leg of check `c` — resolved by the VM's layout syscall.  Symbolic, so the
emitted program never needs the check matrix materialised. -/
def suppOf (c j : IdxExpr) : IdxExpr := .add (.mul c (.lit 1000)) j

/-- Ancilla qubit of check `c`, offset past the data block. -/
def ancOf (ancBase c : IdxExpr) : IdxExpr := .add ancBase c

/-- **ONE CHECK BLOCK**: prep the ancilla, fan CNOTs onto its support, measure it.  This is
`CheckBlock.ops` with the fan kept as a LOOP instead of a materialised list. -/
def checkBlock (ancBase c weight : IdxExpr) : PhysProgS :=
  .seq (.stmt (.prep .x (ancOf ancBase c)))
    (.seq (.forRange "j" (.lit 0) weight
            (.stmt (.cx (ancOf ancBase c) (suppOf c (.var "j")))))
          (.stmt (.meas .x (ancOf ancBase c))))

/-- **ONE SYNDROME-EXTRACTION ROUND**: one check block per stabilizer check. -/
def extractRound (ancBase checks weight : IdxExpr) : PhysProgS :=
  .forRange "c" (.lit 0) checks (checkBlock ancBase (.var "c") weight)

/-- **`d` ROUNDS** — the physical content of one `LSPhase.extract d`. -/
def extractPhys (d : Nat) (ancBase checks weight : IdxExpr) : PhysProgS :=
  .forRange "r" (.lit 0) (.lit d) (extractRound ancBase checks weight)

/-! ## §3. Lowering the surgery program to physical operations.

`merge` and `split` are seam BOOKKEEPING — they tell the VM which code is being extracted; they emit
no operation themselves.  `request`/`release` are syscalls.  All the physical content is in
`extract`. -/

/-- Lower one surgery phase to physical operations. -/
def phaseToPhys (ancBase checks weight : IdxExpr) : LSPhase → PhysProgS
  | .extract d => extractPhys d ancBase checks weight
  | _ => .skip

/-- Lower a phase list. -/
def phasesToPhys (ancBase checks weight : IdxExpr) : List LSPhase → PhysProgS
  | [] => .skip
  | p :: rest =>
      .seq (phaseToPhys ancBase checks weight p) (phasesToPhys ancBase checks weight rest)

/-- **THE PHYSICAL COMPILER.**  Structure-preserving: loops stay loops, all the way down. -/
def toPhys (ancBase checks weight : IdxExpr) : LSProg → PhysProgS
  | .skip => .skip
  | .phases ps => phasesToPhys ancBase checks weight ps
  | .seq a b => .seq (toPhys ancBase checks weight a) (toPhys ancBase checks weight b)
  | .forRange v lo hi b => .forRange v lo hi (toPhys ancBase checks weight b)

/-! ## §4. Counting the EMITTED operations.

These walk the physical program and count what it actually emits — no cost model. -/

/-- Physical operations a statement emits (one each). -/
def stmtOps : PhysStmtS → Nat := fun _ => 1

def stmtPreps : PhysStmtS → Nat
  | .prep _ _ => 1
  | _ => 0

def stmtCxs : PhysStmtS → Nat
  | .cx _ _ => 1
  | _ => 0

def stmtMeas : PhysStmtS → Nat
  | .meas _ _ => 1
  | _ => 0

/-- Generic O(syntax) tally over the physical program: a loop contributes `trips × body`. -/
def physCount (f : PhysStmtS → Nat) (env : String → Nat) : PhysProgS → Nat
  | .skip => 0
  | .stmt s => f s
  | .seq a b => physCount f env a + physCount f env b
  | .forRange v lo hi b =>
      (hi.eval env - lo.eval env)
        * physCount f (fun t => if t = v then 0 else env t) b

/-- Total emitted operations. -/
def totalOps (env : String → Nat) (p : PhysProgS) : Nat := physCount stmtOps env p

def totalPreps (env : String → Nat) (p : PhysProgS) : Nat := physCount stmtPreps env p
def totalCxs (env : String → Nat) (p : PhysProgS) : Nat := physCount stmtCxs env p
def totalMeas (env : String → Nat) (p : PhysProgS) : Nat := physCount stmtMeas env p

end FormalRV.QEC.Parametric
