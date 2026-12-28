import FormalRV.QEC.Kernel.Resource
import FormalRV.QEC.Parametric.CycleModel
import FormalRV.Verifier.ProofGate

/-!
# System-level resource audit of a QECProg from its syntax

This module defines `SysReport` and `audit`, which reads a parametric `QECProg` at code distance
`d` in one pass over its syntax: peak tiles including factory tiles, physical qubits through
`CycleModel.patchQubits`, extraction cycles, syscall latency and total cycles, syscalls, merges,
magic states and factory tiles. No program is executed and no loop is unrolled
(`audit_space_of_uniform_loop`, `audit_qubits_derived`, `audit_qubits_scale_with_d`).
`auditFitsSpaceAndTime` decides fit against a `Device`, with rejecting and accepting controls, and
the demo programs `auditDemo` and `magicDemo` show that the report reads the program text. It is a
resource audit only and does not use the execution semantics of `Exec`.

The audit of a Shor-scale program therefore costs what its source costs, not what its run costs.

## Where each figure comes from

- physical qubits: `tilesPeak × patchQubits d`, reusing `CycleModel.patchQubits` (`2(d+1)²`);
- peak tiles: `progPeakTiles` (a max) plus the factory tiles `progFactoryTiles` (a max, since
  the bank is reused);
- extraction cycles: `progCycles`, the exact per-trip sum; syscall latency:
  `progSyscallLatency`; `totalCycles` is their sum;
- syscalls: `progSyscalls`, countable because `request` and `release` are AST nodes;
- merges: `progMerges`; magic states: `progMagic` (a sum, since states are consumed), drawn by
  the `QECStmt.magic` node of `Kernel/Syntax.lean`.

## What the audit does not claim

- It says nothing about whether the program is correct. `Kernel/Resource.lean` and
  `Kernel/Exec.lean` are independent by construction and this module sits on the resource side
  only; that the figures describe the executed program is a separate statement, not made here.
- Syscalls are charged their latency: charging them zero would make every runtime figure an
  underestimate.
- Whether a tile really costs `2(d+1)²` physical qubits is the modelling assumption of
  `CycleModel`, not re-derived here.
-/

namespace FormalRV.QEC.Kernel.Audit

open FormalRV.PPM.Prog
open FormalRV.QEC.Parametric
open FormalRV.QEC.Parametric.CycleModel
open FormalRV.QEC.Kernel
open FormalRV.QEC.Kernel.Resource

/-! ## §1. The report. -/

/-- The system-level resource reading of one parametric program. -/
structure SysReport where
  tilesPeak      : Nat
  physQubits     : Nat
  /-- Syndrome-extraction cycles only. -/
  cycles         : Nat
  /-- Cycles spent waiting on system calls — routing setup, decoder reaction, magic supply. -/
  syscallLatency : Nat
  /-- The honest runtime: extraction plus syscall latency. -/
  totalCycles    : Nat
  syscalls       : Nat
  merges         : Nat
  /-- Magic states consumed — a sum, since states are used up. -/
  magicStates    : Nat
  /-- Factory tiles at peak — a max, since the bank is reused. -/
  factoryTiles   : Nat
  deriving DecidableEq, Repr

/-- **The audit.**  One pass over the AST at code distance `d`. -/
def audit (S : SyscallSpec) (env : String → Nat) (d : Nat) (p : QECProg) : SysReport :=
  let tiles := progPeakTiles env p
  let fac := progFactoryTiles S p
  let ext := progCycles env p
  let lat := progSyscallLatency S env p
  { tilesPeak      := tiles + fac
    physQubits     := (tiles + fac) * patchQubits d
    cycles         := ext
    syscallLatency := lat
    totalCycles    := ext + lat
    syscalls       := progSyscalls env p
    merges         := progMerges env p
    magicStates    := progMagic env p
    factoryTiles   := fac }

/-! ## §2. The audit is `O(syntax)`.

The loop arm of `progPeakTiles` is the BODY's peak, so the dominant space figure is read off the
program text without knowing any trip count.  This is the property that makes an RSA-scale audit
finite. -/

/-- **The space figure now sees the trip count and the parameters — deliberately.**

Two theorems stood here: `audit_space_is_loop_invariant` (a loop's space equals its body's) and
`audit_space_is_parameter_free` (two environments, same space figure).  Both were `rfl`, and both
were artefacts of `RegionE` being a concrete cell list: a footprint could not mention a parameter,
so of course the space figure did not read one.  That is exactly how a data register came to occupy
no tiles.  With `RegionE.rect` they are false, and they are gone rather than weakened.

What survives is the honest version: the loop arm is a `maxOver`, so a loop's space is its body's
only when the body is uniform — `Resource.peak_is_loop_invariant_of_uniform`, which carries that
hypothesis.  The audit of a uniform loop still costs the audit of its body, which is what kept an
RSA-scale audit finite; nothing about that changed. -/
theorem audit_space_of_uniform_loop (S : SyscallSpec) (env : String → Nat) (d : Nat) (v : String)
    (lo hi : IdxExpr) (b : QECProg) (c : Nat) (hpos : lo.eval env < hi.eval env)
    (h : ∀ i, progPeakTiles (Symbolic.Env.update env v i) b = c) :
    (audit S env d (.forRange v lo hi b)).tilesPeak = c + progFactoryTiles S b := by
  show progPeakTiles env (.forRange v lo hi b) + progFactoryTiles S b = c + progFactoryTiles S b
  rw [peak_is_loop_invariant_of_uniform env v lo hi b c hpos h]

/-- The qubit figure is derived from the tile figure and the distance, not typed. -/
theorem audit_qubits_derived (S : SyscallSpec) (env : String → Nat) (d : Nat) (p : QECProg) :
    (audit S env d p).physQubits = (audit S env d p).tilesPeak * patchQubits d := rfl

/-- **The qubit figure scales with the distance.**  A model insensitive to `d` would fail this. -/
theorem audit_qubits_scale_with_d (S : SyscallSpec) (env : String → Nat) (p : QECProg)
    (hp : 0 < progPeakTiles env p + progFactoryTiles S p) :
    (audit S env 3 p).physQubits < (audit S env 5 p).physQubits := by
  show (progPeakTiles env p + progFactoryTiles S p) * patchQubits 3
      < (progPeakTiles env p + progFactoryTiles S p) * patchQubits 5
  exact Nat.mul_lt_mul_of_pos_left (by decide) hp

/-! ## §3. Admission against a device — the audit decides fit. -/

/-- Does the audited program fit the machine? -/
def auditFitsSpaceAndTime (M : Device) (S : SyscallSpec) (env : String → Nat) (d budgetCycles : Nat)
    (p : QECProg) : Bool :=
  let r := audit S env d p
  decide (r.tilesPeak ≤ M.maxCells) && decide (r.totalCycles ≤ budgetCycles)

/-- **The fit test binds on space.**  A program demanding more tiles than the board has is
rejected. -/
theorem auditFitsSpaceAndTime_rejects_oversized :
    auditFitsSpaceAndTime tinyBoard demoSyscalls (fun _ => 0) 3 1000
      (.stmt (.request (.cells
      (List.map (fun i => ((IdxExpr.lit 5), IdxExpr.lit i)) (List.range 40)))))
      = false := by decide

/-- **And on time.**  A program overrunning its cycle budget is rejected. -/
theorem auditFitsSpaceAndTime_rejects_overrun :
    auditFitsSpaceAndTime tinyBoard demoSyscalls (fun _ => 0) 3 2 (.stmt (.extract (.lit 99))) =
    false := by decide

/-- **And it accepts a real program.**  Without this the two rejections would be uninformative. -/
theorem auditFitsSpaceAndTime_accepts_feasible :
    auditFitsSpaceAndTime tinyBoard demoSyscalls (fun _ => 0) 3 100
      (.seq (.stmt (.request (.cells [(.lit 0, .lit 1)]))) (.stmt (.extract (.lit 3)))) = true := by
      decide

/-! ## §4. The audit reads the program.

A tally that survived replacing the program would be a spreadsheet.  Each control below changes one
feature of the program and shows the corresponding figure move. -/

def auditDemo : QECProg :=
  .forRange "j" (.lit 0) (.var "k")
    (.seq (.stmt (.request (.cells [(.lit 0, .lit 1)])))
      (.seq (.stmt (.merge PKind.z [.lit 0, .lit 1]))
        (.seq (.stmt (.extract (.var "d")))
          (.seq (.stmt .split) (.stmt .release)))))

def demoEnv (k d : Nat) : String → Nat := fun t => if t = "k" then k else if t = "d" then d else 0

/-- Trips of the demo ladder. -/
theorem demoEnv_k (k d : Nat) : demoEnv k d "k" = k := by simp [demoEnv]

/-- Each round costs `d` cycles, whatever the round index — the uniformity side condition. -/
theorem auditDemo_body_uniform (k d : Nat) : ∀ i,
    progCycles (Symbolic.Env.update (demoEnv k d) "j" i)
      (.seq (.stmt (.request (.cells [((IdxExpr.lit 0), IdxExpr.lit 1)])))
        (.seq (.stmt (.merge PKind.z [.lit 0, .lit 1]))
          (.seq (.stmt (.extract (.var "d")))
            (.seq (.stmt .split) (.stmt .release))))) = d := by
  intro i; simp [progCycles, stmtCycles, QECStmt.merge, nexpr_eval, Symbolic.Env.update, demoEnv]

/-- **The audit in closed form**, per field, at every round count and distance.  Split by field
rather than as one record equality: the syscall columns are new, and stating them separately shows
which of them the loop scales and which it does not. -/
theorem auditDemo_cycles (k d : Nat) :
    (audit demoSyscalls (demoEnv k d) d auditDemo).cycles = k * d := by
  have hk : (IdxExpr.var "k").eval (demoEnv k d) - (IdxExpr.lit 0).eval (demoEnv k d) = k := by
    simp [nexpr_eval, demoEnv]
  show progCycles (demoEnv k d) auditDemo = _
  rw [auditDemo, progCycles_forRange_uniform _ _ _ _ _ d (auditDemo_body_uniform k d), hk]

/-- **The syscall latency scales with the loop.**  Two calls per round — a `request` and a
`release` — each costing a cycle, so the program waits `2k` cycles on the OS.  This column was
identically zero before. -/
theorem auditDemo_latency (k d : Nat) :
    (audit demoSyscalls (demoEnv k d) d auditDemo).syscallLatency = k * 2 := by
  have hk : (IdxExpr.var "k").eval (demoEnv k d) - (IdxExpr.lit 0).eval (demoEnv k d) = k := by
    simp [nexpr_eval, demoEnv]
  have huni : ∀ i, progSyscallLatency demoSyscalls (Symbolic.Env.update (demoEnv k d) "j" i)
      (.seq (.stmt (.request (.cells [((IdxExpr.lit 0), IdxExpr.lit 1)])))
        (.seq (.stmt (QECStmt.merge PKind.z [.lit 0, .lit 1]))
          (.seq (.stmt (.extract (.var "d")))
            (.seq (.stmt .split) (.stmt .release))))) = 2 := fun _ => rfl
  show progSyscallLatency demoSyscalls (demoEnv k d) auditDemo = _
  rw [auditDemo, progSyscallLatency, sumOver_uniform _ 2 huni, hk]

/-- **The space figure still does not.**  Tiles are reused; latency and material are not. -/
theorem auditDemo_tiles (k d : Nat) (hk : 0 < k) :
    (audit demoSyscalls (demoEnv k d) d auditDemo).tilesPeak = 1 := by
  show progPeakTiles (demoEnv k d) auditDemo + progFactoryTiles demoSyscalls auditDemo = 1
  rw [auditDemo, peak_is_loop_invariant_of_uniform _ "j" (.lit 0) (.var "k") _ 1
        (by simpa [nexpr_eval, demoEnv] using hk) (fun _ => rfl)]
  rfl

/-- **And this program's factory column is zero** — because it draws nothing, not because
nothing could be counted.  (The magic-count law itself is `Resource.magic_count_grows_with_trips`;
it is not restated here.) -/
theorem auditDemo_no_factory (k d : Nat) :
    (audit demoSyscalls (demoEnv k d) d auditDemo).factoryTiles = 0 := rfl

/-- **The honest runtime** is extraction plus the time spent waiting on system calls.  At
`d = 25` that is `25k + 2k` cycles, not `25k`: charging zero for the OS understated it by 8%. -/
theorem auditDemo_total (k : Nat) :
    (audit demoSyscalls (demoEnv k 25) 25 auditDemo).totalCycles = k * 25 + k * 2 := by
  show progCycles (demoEnv k 25) auditDemo + progSyscallLatency demoSyscalls (demoEnv k 25)
    auditDemo = _
  rw [show progCycles (demoEnv k 25) auditDemo = k * 25 from auditDemo_cycles k 25,
      show progSyscallLatency demoSyscalls (demoEnv k 25) auditDemo = k * 2 from
        auditDemo_latency k 25]

/-- **A magic-drawing program does charge its factory.**  Separating obligation for the two
theorems above: a program that draws states reports them, and its factory tiles enter the qubit
figure. -/
def magicDemo : QECProg :=
  .forRange "j" (.lit 0) (.var "k") (.stmt (.magic .tState (.lit 1)))

theorem magicDemo_charges_factory (k : Nat) (hk : 0 < k) :
    (audit demoSyscalls (demoEnv k 25) 25 magicDemo).factoryTiles = 4
      ∧ (audit demoSyscalls (demoEnv k 25) 25 magicDemo).tilesPeak = 4 := by
  refine ⟨rfl, ?_⟩
  show progPeakTiles (demoEnv k 25) magicDemo + progFactoryTiles demoSyscalls magicDemo = 4
  rw [magicDemo, peak_is_loop_invariant_of_uniform _ "j" (.lit 0) (.var "k") _ 0
        (by simpa [nexpr_eval, demoEnv] using hk) (fun _ => rfl)]
  rfl

/-! ## §6. The gate. -/

#verify_clean audit_space_of_uniform_loop
#verify_clean audit_qubits_derived
#verify_clean audit_qubits_scale_with_d
#verify_clean auditFitsSpaceAndTime_rejects_oversized
#verify_clean auditFitsSpaceAndTime_rejects_overrun
#verify_clean auditFitsSpaceAndTime_accepts_feasible
#verify_clean auditDemo_body_uniform
#verify_clean auditDemo_cycles
#verify_clean auditDemo_latency
#verify_clean auditDemo_tiles
#verify_clean auditDemo_no_factory
#verify_clean auditDemo_total
#verify_clean magicDemo_charges_factory

end FormalRV.QEC.Kernel.Audit
