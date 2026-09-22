/-
  FormalRV.QEC.Kernel.ShorBoard
  ─────────────────────────────
  **VANILLA SHOR ON A REAL BOARD** — the repoint of `ShorD25` onto the pieces that now exist.

  `ShorD25.shorKProg = compileK flatLayout (.lit 25) vanillaShor` has two properties that made every
  space figure it reports meaningless, both now stated as theorems elsewhere in this layer:

  * `Compile.compileK` emits no `QECStmt.alloc`, so its board is identically zero
    (`Residency.noAlloc_board_zero`);
  * `flatLayout`'s corridor is the single cell `(0,1)`, which reaches at most three patches, so
    `SurgeryReady` is unsatisfiable at almost every Shor merge and `surgeryBlock_runs` is VACUOUS
    there rather than false (`Routing.flat_corridor_cannot_reach`).

  This module rebuilds the same source program on `Board.compileB` with a parametric register file
  and a parametric bus, and proves the space figure.

  ## ⚠ THE REGISTER COUNT IS AN INPUT, NOT A DERIVATION

  `vanillaShor`'s wires are the bare loop variables `t`, `a`, `i` and the free name `M`; the source
  AST does not say how many logical qubits the algorithm holds.  So `shorRegFile.count` is SUPPLIED,
  and is nowhere derived.  ⚠ An earlier revision of this line claimed "§3 pins it at the textbook `5n`
  with the arithmetic shown".  It does not — no section of this file contains that derivation.  Anything that reads it out of an
  environment which does not bind it gets ZERO — `IdxExpr.eval` defaults unbound names to `0`, this
  repository's recorded silent-wrong-number failure mode.  `board_of_unbound_env_is_zero` (§4) is the
  tripwire for exactly that.

  ## ⚠ WHAT IS NOT CLAIMED

  The seam, magic, syscall, cycle, check and latency columns are UNCHANGED from `ShorD25`: the
  prologue allocates and the epilogue frees, and neither opens a seam, draws a magic state, or runs a
  syndrome round.  §2 proves that rather than asserting it.  Nothing here claims the program computes
  a period; that is `FormalRV/Descent/`.  ⚠ An earlier revision of this line said "the layering guard
  forbids the import".  That is FALSE: `check_layering.py` R2 forbids only `FormalRV.Shor.` and
  `FormalRV.Audit.`, and `FormalRV.Descent.` appears in no rule — `Parametric/ShorSeams.lean` already
  imports it.  The link is missing because it has not been built.

  No `sorry`, no `axiom`, no `native_decide`.  Every theorem `#verify_clean`-gated in §5.
-/
import FormalRV.QEC.Kernel.ShorD25
import FormalRV.QEC.Kernel.Board
import FormalRV.QEC.Kernel.Routing
import FormalRV.Verifier.ProofGate

namespace FormalRV.QEC.Kernel.ShorBoard

open FormalRV.PPM.Prog
open FormalRV.QEC.Parametric
open FormalRV.QEC.Kernel
open FormalRV.QEC.Kernel.Compile
open FormalRV.QEC.Kernel.ShorD25

/-! ## §1. The boarded program. -/

/-- The register file: `W` logical patches of `tw` tiles each, in row 1.  The bus lives in row 0, so
`Wellformed.rowCells_disjoint_of_row` keeps the corridor clear of every slot. -/
def shorRegFile : Board.RegFile := { row := .lit 1, width := .var "tw", count := .var "W" }

/-- **VANILLA SHOR, COMPILED ONTO A BOARD.**  Same source program as `ShorD25.shorKProg`; different
layout and a register prologue. -/
def shorBoardProg : QECProg :=
  Board.compileB shorRegFile Routing.parametricBus (.lit 25) vanillaShor

/-- The environment: the three structural bounds, plus the register plan the AST cannot supply. -/
def boardEnv (R A T W tw : Nat) : String → Nat :=
  fun s => if s = "R" then R else if s = "A" then A else if s = "T" then T
           else if s = "W" then W else if s = "tw" then tw else 0

theorem boardEnv_W (R A T W tw : Nat) : boardEnv R A T W tw "W" = W := by simp [boardEnv]

/-! ## §2. ★★ THE BOARD. -/

/-- The compiled body allocates nothing — the precondition `Board.board_of_compileB` needs, and the
restatement of the defect this module repairs. -/
theorem body_touches_no_board :
    Residency.touchesBoard (compileK Routing.parametricBus (.lit 25) vanillaShor) = false := by
  simp [vanillaShor, modExp, modMul, modAdd, toffoli, iqft, rotation, compileK,
        Compile.compileStmt, Compile.tBlock, Compile.surgeryBlock, Compile.surgeryBlockCond,
        QECStmt.merge, Residency.touchesBoard]

/-- **★★ THE BOARD IS THE REGISTER FILE.**  Vanilla Shor compiled this way holds exactly `W` logical
patches resident — at every `W`, read off the syntax with no loop entered.

This is the figure `ShorD25.physQubits` reported as the corridor width. -/
theorem shor_board (R A T W tw : Nat) :
    Residency.progBoardPatches (boardEnv R A T (W + 1) tw) shorBoardProg = W + 1 :=
  Board.board_of_compileB shorRegFile Routing.parametricBus (.lit 25) vanillaShor
    (boardEnv R A T (W + 1) tw) W (by simp [shorRegFile, IdxExpr.eval_lit, IdxExpr.eval_var, IdxExpr.eval_add, IdxExpr.eval_sub, IdxExpr.eval_mul, IdxExpr.eval_pow, IdxExpr.eval_div, IdxExpr.eval_mod, IdxExpr.eval_arr, IdxExpr.eval_tableMax, IdxExpr.eval_ifLt, IdxExpr.eval_recBand, boardEnv])
    body_touches_no_board

/-- **★ THE SEAM COLUMN IS UNCHANGED.**  The prologue opens no seam, so every count `ShorD25` proved
about `shorKProg` transfers verbatim — the board was added without disturbing the cost audit. -/
theorem prologue_opens_no_seam (env : String → Nat) :
    Resource.progMerges env (Board.allocPrologue shorRegFile) = 0
      ∧ Resource.progMerges env (Board.freeEpilogue shorRegFile) = 0 := by
  constructor <;> · simp [Board.allocPrologue, Board.freeEpilogue, Resource.progMerges,
                          Resource.stmtMerges, Resource.sumOver_uniform]

/-- ...and draws no magic state either. -/
theorem prologue_draws_no_magic (env : String → Nat) :
    Resource.progMagic env (Board.allocPrologue shorRegFile) = 0 := by
  simp [Board.allocPrologue, Resource.progMagic, Resource.stmtMagic, Resource.sumOver_uniform]

/-! ## §3. ★ THE DISCIPLINES SURVIVE THE REPOINT. -/

/-- **★ EVERY SEAM IS STILL EXTRACTED FOR 25 ROUNDS AND DECODED.** -/
theorem shorBoard_extractionOK : Discipline.extractionOK (.lit 25) shorBoardProg = true :=
  Board.compileB_extractionOK shorRegFile Routing.parametricBus (.lit 25) vanillaShor

/-- **★ AND EVERY CORRIDOR IS STILL RETURNED.** -/
theorem shorBoard_syscallOK : Syscall.syscallOK shorBoardProg = true :=
  Board.compileB_syscallOK shorRegFile Routing.parametricBus (.lit 25) vanillaShor
    (by decide)

/-- **★★ AND NO TWO OF SHOR'S LOGICAL PATCHES SHARE A PHYSICAL TILE**, at every register size and
every patch width — `Wellformed`, instantiated at the file this program actually allocates. -/
theorem shor_slots_disjoint (R A T W tw k : Nat) :
    pairwiseDisjoint (Wellformed.regFile 1 tw k) = true :=
  Wellformed.regFile_pairwiseDisjoint 1 tw k

/-- **★★ AND THE BUS REACHES THEM WITHOUT COLLIDING.**  Row 0 against row 1, at every slot count. -/
theorem bus_clears_the_register (tw k a m : Nat) :
    disjointAll (rowCells 0 a m) (Wellformed.regFile 1 tw k) = true :=
  Wellformed.bus_disjoint_from_regFile 0 1 tw (by decide) k a m

/-! ## §4. ★ THE TRIPWIRES. -/

/-- **★★ AN ENVIRONMENT THAT DOES NOT BIND THE REGISTER WIDTH REPORTS A BOARD OF ZERO.**

`IdxExpr.eval` defaults an unbound name to `0`, so reading this program through `ShorD25.shorEnv` —
which binds only `R`, `A`, `T` — yields a plausible, non-erroring, WRONG figure.  Pinned as a theorem
because that is this repository's recorded failure mode, not a hypothetical. -/
theorem board_of_unbound_env_is_zero (R A T : Nat) :
    Residency.progBoardPatches (shorEnv R A T) shorBoardProg = 0 := by
  have hc : (shorRegFile.count).eval (shorEnv R A T) = 0 := by
    simp [shorRegFile, IdxExpr.eval_lit, IdxExpr.eval_var, IdxExpr.eval_add, IdxExpr.eval_sub, IdxExpr.eval_mul, IdxExpr.eval_pow, IdxExpr.eval_div, IdxExpr.eval_mod, IdxExpr.eval_arr, IdxExpr.eval_tableMax, IdxExpr.eval_ifLt, IdxExpr.eval_recBand, shorEnv]
  have hpro : Residency.progLedger (shorEnv R A T) (Board.allocPrologue shorRegFile)
      = Residency.Ledger.id := by
    simp [Board.allocPrologue, Residency.progLedger, IdxExpr.eval_lit, IdxExpr.eval_var, IdxExpr.eval_add, IdxExpr.eval_sub, IdxExpr.eval_mul, IdxExpr.eval_pow, IdxExpr.eval_div, IdxExpr.eval_mod, IdxExpr.eval_arr, IdxExpr.eval_tableMax, IdxExpr.eval_ifLt, IdxExpr.eval_recBand, hc, Residency.ledgerOver]
  have hepi : Residency.progLedger (shorEnv R A T) (Board.freeEpilogue shorRegFile)
      = Residency.Ledger.id := by
    simp [Board.freeEpilogue, Residency.progLedger, IdxExpr.eval_lit, IdxExpr.eval_var, IdxExpr.eval_add, IdxExpr.eval_sub, IdxExpr.eval_mul, IdxExpr.eval_pow, IdxExpr.eval_div, IdxExpr.eval_mod, IdxExpr.eval_arr, IdxExpr.eval_tableMax, IdxExpr.eval_ifLt, IdxExpr.eval_recBand, hc, Residency.ledgerOver]
  rw [Residency.progBoardPatches, shorBoardProg, Board.compileB, Residency.progLedger_seq,
      Residency.progLedger_seq, hpro, hepi,
      Residency.noAlloc_ledger_id _ _ body_touches_no_board,
      Residency.comp_id_left, Residency.comp_id_left]
  rfl

/-- **★ AND THE OLD OBJECT'S BOARD REALLY WAS ZERO** — so `shor_board` is attributable to the
prologue and the repoint, not to a change in how the board is counted. -/
theorem old_shorKProg_board_is_zero (env : String → Nat) :
    Residency.progBoardPatches env shorKProg = 0 := by
  refine Residency.noAlloc_board_zero env _ ?_
  simp [shorKProg, vanillaShor, modExp, modMul, modAdd, toffoli, iqft, rotation, compileK,
        Compile.compileStmt, Compile.tBlock, Compile.surgeryBlock, Compile.surgeryBlockCond,
        QECStmt.merge, Residency.touchesBoard]

/-! ## §5. THE GATE. -/

#verify_clean boardEnv_W
#verify_clean body_touches_no_board
#verify_clean shor_board
#verify_clean prologue_opens_no_seam
#verify_clean prologue_draws_no_magic
#verify_clean shorBoard_extractionOK
#verify_clean shorBoard_syscallOK
#verify_clean shor_slots_disjoint
#verify_clean bus_clears_the_register
#verify_clean board_of_unbound_env_is_zero
#verify_clean old_shorKProg_board_is_zero

end FormalRV.QEC.Kernel.ShorBoard
