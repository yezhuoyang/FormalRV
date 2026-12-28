import FormalRV.QEC.Kernel.Compile
import FormalRV.QEC.Kernel.Residency
import FormalRV.QEC.Kernel.Discipline
import FormalRV.QEC.Kernel.Wellformed
import FormalRV.QEC.Kernel.Syscall
import FormalRV.Verifier.ProofGate

/-!
# Register allocation around the compiled program

This module wraps `Compile.compileK` with an allocation prologue and a release epilogue:
`compileB RF L d q` allocates the `RF.count` slots of a `RegFile`, runs the compiled program and
frees them, leaving `compileK` unchanged. It proves `board_of_compileB` (the board holds exactly
`RF.count` patches), that the prologue keeps the extraction and corridor disciplines
(`compileB_extractionOK`, `compileB_syscallOK`), and that allocated slots are pairwise disjoint
(`slots_pairwise_disjoint`). `board_is_not_zero` is the control: the same source compiled by
`compileK` alone has a board of zero patches.
-/

namespace FormalRV.QEC.Kernel.Board

open FormalRV.Core
open FormalRV.PPM.Prog
open FormalRV.QEC.Parametric
open FormalRV.QEC.Kernel
open FormalRV.QEC.Kernel.Compile

/-! ## §1. The register plan. -/

/-- **The register file**, symbolically: `count` logical patches of `width` tiles each, laid side by
side in row `row`.  Every field is an `IdxExpr`, so a register of `2n` qubits is one object rather
than a family. -/
structure RegFile where
  row   : IdxExpr
  width : IdxExpr
  count : IdxExpr

/-- The loop variable the prologue binds.  `%` cannot appear in a source-level name, so it cannot
capture one — the shape of the `gLoop1` capture bug this repository has already shipped. -/
def regVar : String := "%reg"

/-- Bring every slot online: slot `i` at columns `[i·width, (i+1)·width)`. -/
def allocPrologue (RF : RegFile) : QECProg :=
  .forRange regVar (.lit 0) RF.count
    (.stmt (.alloc (Wellformed.slotE RF.row RF.width (.var regVar))))

/-- Retire them again, so the program returns the board to the OS. -/
def freeEpilogue (RF : RegFile) : QECProg :=
  .forRange regVar (.lit 0) RF.count (.stmt .free)

/-- **The compiler with a board.** -/
def compileB (RF : RegFile) (L : Layout) (d : IdxExpr) (q : QecProgS) : QECProg :=
  .seq (allocPrologue RF) (.seq (compileK L d q) (freeEpilogue RF))

/-! ## §2. The board is the register file. -/

/-- The prologue's ledger: it demands nothing and leaves `count` patches, peaking at `count`. -/
theorem prologue_ledger (RF : RegFile) (env : String → Nat) (n : Nat)
    (hn : RF.count.eval env = n + 1) :
    Residency.progLedger env (allocPrologue RF) = ⟨0, n + 1, n + 1⟩ := by
  simp only [allocPrologue, Residency.progLedger, nexpr_eval, hn, Nat.sub_zero]
  rw [Residency.ledgerOver_drift 0 n 1 1
        (fun _ => Residency.stmtLedger (.alloc (Wellformed.slotE RF.row RF.width (.var regVar))))
        (Nat.le_refl 1) (fun _ => rfl)]
  simp

/-- `m` consecutive retirements demand `m` patches and leave none. -/
theorem ledgerOver_free (start m : Nat) :
    Residency.ledgerOver start m (fun _ => Residency.stmtLedger .free) = ⟨m, 0, 0⟩ := by
  induction m generalizing start with
  | zero => rfl
  | succ m ih =>
      rw [Residency.ledgerOver, ih]
      simp [Residency.stmtLedger, Residency.Ledger.comp]
      omega

/-- The epilogue's: it demands `count` and leaves nothing. -/
theorem epilogue_ledger (RF : RegFile) (env : String → Nat) (n : Nat)
    (hn : RF.count.eval env = n + 1) :
    Residency.progLedger env (freeEpilogue RF) = ⟨n + 1, 0, 0⟩ := by
  simp only [freeEpilogue, Residency.progLedger, nexpr_eval, hn, Nat.sub_zero]
  exact ledgerOver_free 0 (n + 1)

/-- **The board is exactly the register file.**  The compiled program needs `count` logical
patches resident at once — at every count, every width, and every source program, read off the
syntax with no loop entered.

This is the figure `physQubits` was supposed to be reporting all along, and could not. -/
theorem board_of_compileB (RF : RegFile) (L : Layout) (d : IdxExpr) (q : QecProgS)
    (env : String → Nat) (n : Nat) (hn : RF.count.eval env = n + 1)
    (hq : Residency.touchesBoard (compileK L d q) = false) :
    Residency.progBoardPatches env (compileB RF L d q) = n + 1 := by
  have hbody : Residency.progLedger env (compileK L d q) = Residency.Ledger.id :=
    Residency.noAlloc_ledger_id env _ hq
  rw [Residency.progBoardPatches, compileB, Residency.progLedger_seq, Residency.progLedger_seq,
      hbody, Residency.comp_id_left, prologue_ledger RF env n hn, epilogue_ledger RF env n hn]
  simp [Residency.Ledger.comp, Residency.Ledger.boardPatches]

/-- **The non-vacuity control.**  The same source, compiled without the prologue, has a board of
zero.  So `board_of_compileB` is attributable to the prologue and not to the counting. -/
theorem board_is_not_zero (L : Layout) (d : IdxExpr) (q : QecProgS) (env : String → Nat)
    (hq : Residency.touchesBoard (compileK L d q) = false) :
    Residency.progBoardPatches env (compileK L d q) = 0 :=
  Residency.noAlloc_board_zero env _ hq

/-! ## §3. The prologue disturbs neither discipline.

`alloc` and `free` are transparent to both scans — deliberately, and here is the proof. -/

/-- **The extraction/decode discipline survives.**  Adding the register does not open a seam or
owe a decode, so every seam is still extracted for `d` rounds and decoded. -/
theorem compileB_extractionOK (RF : RegFile) (L : Layout) (d : IdxExpr) (q : QecProgS) :
    Discipline.extractionOK d (compileB RF L d q) = true := by
  simp [Discipline.extractionOK, compileB, allocPrologue, freeEpilogue,
        Discipline.scanE, Discipline.stmtScanE, Discipline.compileK_scan L d q]

/-- **And so does the corridor discipline** — no grant is held across the prologue, so by
`Syscall.no_leak` the program still returns every corridor it takes. -/
theorem compileB_syscallOK (RF : RegFile) (L : Layout) (d : IdxExpr) (q : QecProgS)
    (hq : Syscall.syscallOK (compileK L d q) = true) :
    Syscall.syscallOK (compileB RF L d q) = true := by
  simp only [Syscall.syscallOK, decide_eq_true_eq] at hq ⊢
  simp [compileB, allocPrologue, freeEpilogue, Syscall.syscallScan, Syscall.stmtScan, hq]

/-! ## §4. And the slots do not collide.

`Wellformed` proved this of the semantic layout; here it is at the footprints the prologue actually
allocates, so the two halves are joined rather than merely adjacent. -/

/-- **No two allocated slots share a physical tile.**  At every slot count and every width, the
register file the prologue brings online is pairwise disjoint — so `canAlloc`'s `disjointAll` clause
holds for the whole file, not at a numeral. -/
theorem slots_pairwise_disjoint (RF : RegFile) (env : String → Nat) (k : Nat) :
    pairwiseDisjoint
      (Wellformed.regFile (RF.row.eval env) (RF.width.eval env) k) = true :=
  Wellformed.regFile_pairwiseDisjoint _ _ k

/-- ...and slot `i` as the prologue writes it is the `i`-th region of that file. -/
theorem slot_matches_regFile (RF : RegFile) (env : String → Nat) (i : Nat) :
    evalRegion (Symbolic.Env.update env regVar i) (Wellformed.slotE RF.row RF.width (.var regVar))
      = rowCells ((RF.row).eval (Symbolic.Env.update env regVar i))
      (i * (RF.width).eval (Symbolic.Env.update env regVar i))
          ((RF.width).eval (Symbolic.Env.update env regVar i)) := by
  rw [Wellformed.evalRegion_slotE]
  simp [nexpr_eval, Symbolic.Env.update]

/-- **The file's area reads both parameters** — `k` slots of `w` tiles is `k·w` tiles, so the board
figure is not secretly constant. -/
theorem board_area (RF : RegFile) (env : String → Nat) (k : Nat) :
    cellsOf (Wellformed.regFile (RF.row.eval env) (RF.width.eval env) k)
      = k * RF.width.eval env :=
  Wellformed.regFile_area _ _ k

/-! ## §5. The gate. -/

#verify_clean ledgerOver_free
#verify_clean prologue_ledger
#verify_clean epilogue_ledger
#verify_clean board_of_compileB
#verify_clean board_is_not_zero
#verify_clean compileB_extractionOK
#verify_clean compileB_syscallOK
#verify_clean slots_pairwise_disjoint
#verify_clean slot_matches_regFile
#verify_clean board_area

end FormalRV.QEC.Kernel.Board
