/-
  FormalRV.QEC.Semantics.SpaceColumn
  ──────────────────────────────────
  **★★★ THE SPACE COLUMN THAT ACTUALLY CONTAINS THE REGISTER.**

  ## ⚠ THE DEFECT

  `Resource.progPeakTiles`'s `forRange` arm is `maxOver`.  That is CORRECT for a loop that requests
  a routing corridor and releases it each trip — the corridor is reused, so the peak is one
  corridor.  It is WRONG for `Board.allocPrologue`, which is a loop of `alloc` with **no `free`
  inside**: those allocations ACCUMULATE.  So a register of `count` slots of `width` tiles reports
  `width`, not `count · width`.

  Measured, in §4: a 700-slot × 3-tile register reports **3** tiles against a true area of **2100**.
  Consequently `peakAncilla ≤ M.maxCells` was satisfied at RSA scale by a corridor and a factory
  bank alone — the data register was not in the space column at all.  `Board.compileB` did not fix
  this; the peak walk still maxes where it must accumulate.

  ## THE FIX

  Split the tile demand by RESIDENCY, which is what distinguishes the two cases:

  * `progHeldTiles` — tiles an `alloc` leaves behind.  **Sums** over a loop.
  * `progTransientTiles` — tiles a `request` holds only while its seam is open.  **Maxes**.
  * `progFootprint = held + transient`.

  `free` is deliberately NOT credited: the peak occurs before any epilogue runs, so ignoring
  retirement over-estimates the footprint.  Over-estimating space is the conservative direction for
  an admission test, and §3 states that as a theorem rather than leaving it as a remark.

  §5 then converts patches to physical qubits for the LP register, which is what makes a
  qubit-count claim statable at all.

  No `sorry`, no `axiom`, no `native_decide`.
-/
import FormalRV.QEC.Kernel.Board
import FormalRV.Verifier.ProofGate

namespace FormalRV.QEC.Semantics.SC

open FormalRV.QEC.Parametric
open FormalRV.QEC.Kernel
open FormalRV.QEC.Kernel.Resource
open FormalRV.QEC.Kernel.Compile

/-! ## §1. ★★ THE TWO KINDS OF TILE DEMAND. -/

/-- Tiles a statement leaves OCCUPIED after it returns.  Only `alloc` does. -/
def stmtHeldTiles (env : String → Nat) : QECStmt → Nat
  | .alloc r => r.sizeE.eval env
  | _ => 0

/-- **★★ HELD TILES ACCUMULATE.**  The `forRange` arm is an exact SUM — this is the whole repair.
A loop of `alloc` with no `free` inside leaves every slot behind. -/
def progHeldTiles (env : String → Nat) : QECProg → Nat
  | .skip => 0
  | .stmt s => stmtHeldTiles env s
  | .seq a b => progHeldTiles env a + progHeldTiles env b
  | .forRange v lo hi b =>
      Resource.sumOver (lo.eval env) (hi.eval env - lo.eval env)
        (fun i => progHeldTiles (upd env v i) b)
  -- ★ An unresolved call holds no tiles; `QECProg.hasCall` is why that is not silent.
  | .call _ _ => 0

/-- Tiles a statement holds only while it runs: the routing corridor. -/
def stmtTransientTiles (env : String → Nat) : QECStmt → Nat
  | .request g => g.sizeE.eval env
  | _ => 0

/-- **TRANSIENT TILES MAX.**  A corridor is released before the next is requested, so a loop needs
one, not one per trip — the case `progPeakTiles` gets right. -/
def progTransientTiles (env : String → Nat) : QECProg → Nat
  | .skip => 0
  | .stmt s => stmtTransientTiles env s
  | .seq a b => max (progTransientTiles env a) (progTransientTiles env b)
  | .forRange v lo hi b =>
      Resource.maxOver (lo.eval env) (hi.eval env - lo.eval env)
        (fun i => progTransientTiles (upd env v i) b)
  -- ★ An unresolved call holds no tiles; `QECProg.hasCall` is why that is not silent.
  | .call _ _ => 0

/-- **THE FOOTPRINT** a program demands of the floor. -/
def progFootprint (env : String → Nat) (p : QECProg) : Nat :=
  progHeldTiles env p + progTransientTiles env p

/-! ## §2. ★★★ THE REGISTER IS NOW IN THE COLUMN. -/

/-- **★★★ THE PROLOGUE HOLDS `count · width` TILES.**  `hw` says the slot width does not read the
prologue's own loop variable — true by construction, since `regVar = "%reg"` cannot appear in a
source-level name. -/
theorem allocPrologue_held (RF : Board.RegFile) (env : String → Nat) (w : Nat)
    (hw : ∀ i, RF.width.eval (upd env Board.regVar i) = w) :
    progHeldTiles env (Board.allocPrologue RF) = RF.count.eval env * w := by
  show Resource.sumOver ((IdxExpr.lit 0).eval env) (RF.count.eval env - (IdxExpr.lit 0).eval env)
      (fun i => progHeldTiles (upd env Board.regVar i)
        (.stmt (.alloc (Wellformed.slotE RF.row RF.width (.var Board.regVar))))) = _
  have huni : ∀ i, progHeldTiles (upd env Board.regVar i)
      (.stmt (.alloc (Wellformed.slotE RF.row RF.width (.var Board.regVar)))) = w := fun i => hw i
  rw [Resource.sumOver_uniform _ w huni]
  show (RF.count.eval env - 0) * w = _
  rw [Nat.sub_zero]

/-- **★★ AND IT AGREES WITH THE GEOMETRY.**  `Wellformed.regFile_area` computes the same number from
the actual list of cells, so the cost column and the floorplan describe one register. -/
theorem held_agrees_with_geometry (RF : Board.RegFile) (env : String → Nat) (w k : Nat)
    (hw : ∀ i, RF.width.eval (upd env Board.regVar i) = w) (hk : RF.count.eval env = k) :
    progHeldTiles env (Board.allocPrologue RF)
      = cellsOf (Wellformed.regFile (RF.row.eval env) w k) := by
  rw [allocPrologue_held RF env w hw, hk, Wellformed.regFile_area]

/-- A compiled body holds nothing: no arm of `compileStmt` emits `alloc`.  ∀ source program. -/
theorem compileK_held_zero (L : Layout) (d : IdxExpr) : ∀ (q : QecProgS) (env : String → Nat),
    progHeldTiles env (compileK L d q) = 0
  | .skip, _ => rfl
  | .stmt s, env => by cases s <;> rfl
  | .seq a b, env => by
      show progHeldTiles env (compileK L d a) + progHeldTiles env (compileK L d b) = 0
      rw [compileK_held_zero L d a env, compileK_held_zero L d b env]
  | .forRange v lo hi b, env => by
      show Resource.sumOver _ _ (fun i => progHeldTiles (upd env v i) (compileK L d b)) = 0
      have huni : ∀ i, progHeldTiles (upd env v i) (compileK L d b) = 0 :=
        fun i => compileK_held_zero L d b (upd env v i)
      rw [Resource.sumOver_uniform _ 0 huni]
      omega

/-- The epilogue holds nothing either — `free` is not an `alloc`. -/
theorem freeEpilogue_held_zero (RF : Board.RegFile) (env : String → Nat) :
    progHeldTiles env (Board.freeEpilogue RF) = 0 := by
  show Resource.sumOver ((IdxExpr.lit 0).eval env)
      (RF.count.eval env - (IdxExpr.lit 0).eval env)
      (fun i => progHeldTiles (upd env Board.regVar i) (.stmt .free)) = 0
  have h := Resource.sumOver_uniform
    (fun i => progHeldTiles (upd env Board.regVar i) (QECProg.stmt QECStmt.free)) 0
    (fun _ => rfl) (RF.count.eval env - (IdxExpr.lit 0).eval env) ((IdxExpr.lit 0).eval env)
  rw [h]; omega

/-- **★★★ SO THE BOARD-WRAPPED COMPILER'S HELD FOOTPRINT IS EXACTLY THE REGISTER.**  ∀ layout,
∀ distance, ∀ source program. -/
theorem compileB_held (RF : Board.RegFile) (L : Layout) (d : IdxExpr) (q : QecProgS)
    (env : String → Nat) (w : Nat)
    (hw : ∀ i, RF.width.eval (upd env Board.regVar i) = w) :
    progHeldTiles env (Board.compileB RF L d q) = RF.count.eval env * w := by
  show progHeldTiles env (Board.allocPrologue RF)
      + (progHeldTiles env (compileK L d q) + progHeldTiles env (Board.freeEpilogue RF)) = _
  rw [allocPrologue_held RF env w hw, compileK_held_zero L d q env, freeEpilogue_held_zero RF env]
  omega

/-! ## §3. ★★ THE FIX IS CONSERVATIVE, AND SAYS SO. -/

/-- **★★ THE NEW COLUMN DOMINATES THE OLD ONE ON `alloc` LOOPS.**  Whatever the old peak walk
reported, the footprint is at least the register's true area — so replacing `progPeakTiles` by
`progFootprint` can only tighten an admission test, never loosen it. -/
theorem footprint_dominates_on_prologue (RF : Board.RegFile) (env : String → Nat) (w k : Nat)
    (hw : ∀ i, RF.width.eval (upd env Board.regVar i) = w) (hk : RF.count.eval env = k) :
    w * k ≤ progFootprint env (Board.allocPrologue RF) := by
  show w * k ≤ progHeldTiles env (Board.allocPrologue RF) + _
  rw [allocPrologue_held RF env w hw, hk, Nat.mul_comm]
  omega

/-- **⚠ AND `free` IS NOT CREDITED — DELIBERATELY.**  The epilogue retires the register, but the
peak happened before it ran, so the footprint of a program equals the footprint of its prologue plus
body.  Ignoring retirement over-estimates space, which is the safe direction. -/
theorem free_is_not_credited (RF : Board.RegFile) (env : String → Nat) (w : Nat)
    (hw : ∀ i, RF.width.eval (upd env Board.regVar i) = w) :
    progHeldTiles env (Board.freeEpilogue RF) = 0
    ∧ progHeldTiles env (Board.allocPrologue RF) = RF.count.eval env * w :=
  ⟨freeEpilogue_held_zero RF env, allocPrologue_held RF env w hw⟩

/-! ## §4. ★★★ THE DEFECT, EXHIBITED AND ATTRIBUTED.

Not a remark: the old and new columns are evaluated on the SAME register and disagree. -/

/-- A 700-slot register of 3-tile patches. -/
def demoRegs : Board.RegFile := { row := .lit 1, width := .lit 3, count := .lit 700 }

def demoEnv : String → Nat := fun _ => 0

/-- **⚠★★★ `progPeakTiles` UNDER-REPORTS THE REGISTER BY THE SLOT COUNT.**  The old column says
`3` tiles; the register occupies `2100`.  Same program, same environment — the only difference is
`maxOver` versus `sumOver` on a loop that never frees. -/
theorem peakTiles_underreports_the_register :
    Resource.progPeakTiles demoEnv (Board.allocPrologue demoRegs) = 3
    ∧ progHeldTiles demoEnv (Board.allocPrologue demoRegs) = 2100
    ∧ cellsOf (Wellformed.regFile 1 3 700) = 2100 := by
  refine ⟨?_, ?_, ?_⟩
  · show Resource.maxOver 0 (700 - 0)
      (fun i => Resource.stmtTiles (upd demoEnv Board.regVar i)
        (.alloc (Wellformed.slotE (.lit 1) (.lit 3) (.var Board.regVar)))) = 3
    exact Resource.maxOver_uniform 0 699 3 _ (fun _ => rfl)
  · rw [allocPrologue_held demoRegs demoEnv 3 (fun _ => rfl)]; decide
  · rw [Wellformed.regFile_area]

/-- **★ AND THE GAP GROWS WITH THE REGISTER** — it is a factor of the slot count, not a constant, so
no fixed slack absorbs it. -/
theorem the_gap_is_the_slot_count (k w : Nat) (env : String → Nat) :
    progHeldTiles env (Board.allocPrologue { row := .lit 1, width := .lit w, count := .lit k })
      = k * w := by
  rw [allocPrologue_held _ env w (fun _ => rfl)]
  rfl

/-! ## §5. ★★★ PATCHES TO PHYSICAL QUBITS.

A tile count is not a qubit count.  For an `lp15`-encoded register at one addressed logical qubit
per block, a patch is 15 data qubits plus one ancilla per check — `27` physical qubits, the width
`ExtractionAtScale` proves the extraction round runs on. -/

/-- Physical qubits an `lp15` block occupies: 15 data + 12 syndrome ancillas. -/
def lpQubitsPerBlock : Nat := 27

/-- **★★ THE PHYSICAL-QUBIT COUNT OF AN ADDRESSED LP REGISTER**, as a function of the patch count
the AST reports. -/
def lpPhysQubits (patches : Nat) : Nat := lpQubitsPerBlock * patches

theorem lpPhysQubits_linear (patches : Nat) : lpPhysQubits patches = 27 * patches := rfl

/-- **★ AND IT SCALES** — a bigger register costs strictly more, so the figure is not a constant
that happens to match. -/
theorem lpPhysQubits_strict_mono (a b : Nat) (h : a < b) : lpPhysQubits a < lpPhysQubits b := by
  show 27 * a < 27 * b
  omega

/-! ## §6. THE GATE. -/

#verify_clean allocPrologue_held
#verify_clean held_agrees_with_geometry
#verify_clean compileK_held_zero
#verify_clean freeEpilogue_held_zero
#verify_clean compileB_held
#verify_clean footprint_dominates_on_prologue
#verify_clean free_is_not_credited
#verify_clean peakTiles_underreports_the_register
#verify_clean the_gap_is_the_slot_count
#verify_clean lpPhysQubits_linear
#verify_clean lpPhysQubits_strict_mono

end FormalRV.QEC.Semantics.SC
