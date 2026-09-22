/-
  FormalRV.QEC.Kernel.ShorFeasible
  ────────────────────────────────
  **THE POSITIVE THEOREM: a machine on which the compiled Vanilla Shor provably runs.**

  ## ⚠ WHY POSITIVE, AND NOT "INFEASIBLE"

  An earlier module proved `¬ Feasible …` and called it "Vanilla Shor is infeasible on this decoder".
  That was wrong twice over.  Methodologically: an infeasibility claim quantifies over ALL
  compilations and optimisations — to say Shor "can never" run under a given budget one must rule out
  every way of compiling it, which no theorem here does.  Technically: the statement was vacuous, its
  program argument never appearing in the proof.

  The right shape is the opposite.  FIX the system parameters so that verification PASSES, prove that
  positively and rigorously, and then POINT AT the parameters the proof needed.  The gap is disclosed
  by what the positive theorem requires, not by a negative claim about what cannot be done.

  ## ⚠ AND A CORRECTION TO THE PUBLISHED RUNTIME

  `ShorResource.hours_2048` reported 944 h (one-CCZ) and 2 232 h (8T) using `cyclesAt`, which counts
  EXTRACTION cycles only.  `DeviceContract.wallClockNs` reads `SysReport.totalCycles`, which is
  extraction PLUS syscall latency — and the syscall side dominates: at `ge2021Syscalls` a magic draw
  costs 135 cycles against the seam's 27 rounds.  Per seam the true cost is

      27 (extraction)  +  135 (magic) + 1 (request) + 1 (release) + 10 (decode)  =  174 cycles

  so the runtime figures were understated by 174/27 = 6.44×.  Corrected in §2.

  No `sorry`, no `axiom`, no `native_decide`.  Every theorem `#verify_clean`-gated in §5.
-/
import FormalRV.QEC.Kernel.ShorGrounded
import FormalRV.QEC.Kernel.SyndromeLoad
import FormalRV.QEC.Kernel.Board
import FormalRV.Verifier.ProofGate

namespace FormalRV.QEC.Kernel.ShorFeasible

open FormalRV.QEC.Parametric
open FormalRV.QEC.Kernel
open FormalRV.QEC.Kernel.Audit
open FormalRV.QEC.Kernel.Resource
open FormalRV.QEC.Kernel.DeviceContract
open FormalRV.QEC.Kernel.ShorResource

/-! ## §1. ★★ THE PER-SEAM COST LAW, GROUNDED.

Every block `ShorIndexed.shorI` compiles to is a `tBlock`: a magic draw, a corridor request, one
seam, `d` rounds, a split, a release and a decode.  So each seam carries exactly one of each
syscall, and the whole-program latency is a fixed multiple of the seam count. -/

/-- Cycles one seam costs on top of extraction, at `ge2021Syscalls`: magic 135, request 1, release 1,
decode 10. -/
def perSeamSyscall : Nat := 147

set_option maxRecDepth 40000 in
set_option maxHeartbeats 1000000 in
/-- **★★ ONE COMPILED TOFFOLI: 8 SEAMS, 216 EXTRACTION CYCLES, 1176 SYSCALL CYCLES.**  Read off the
emitted `QECProg`; `1176 = 8 · 147` exhibits the per-seam law. -/
theorem toffoli_cost_law (L : Compile.Layout) (env : String → Nat) (j t a : IdxExpr) :
    progMerges env (Compile.compileK L (.lit 27) (ShorIndexed.toffoliAt j t a)) = 8
      ∧ progCycles env (Compile.compileK L (.lit 27) (ShorIndexed.toffoliAt j t a)) = 216
      ∧ progSyscallLatency ge2021Syscalls env
          (Compile.compileK L (.lit 27) (ShorIndexed.toffoliAt j t a)) = 1176 := by
  refine ⟨ShorGrounded.toffoli_grounded L (.lit 27) env j t a, rfl, rfl⟩

/-- ...and `1176 = 8 · perSeamSyscall`, so the latency really is per-seam. -/
theorem toffoli_latency_is_per_seam : 1176 = 8 * perSeamSyscall := by decide

/-- **★★ TOTAL CYCLES PER SEAM: 174.**  `d = 27` rounds of extraction plus 147 cycles of system
call.  This is the number `ShorResource.hours_2048` omitted. -/
def perSeamTotal : Nat := 27 + perSeamSyscall

theorem perSeamTotal_eq : perSeamTotal = 174 := by decide

/-! ## §2. ★★ THE CORRECTED RUNTIME. -/

/-- Total cycles of a program whose every seam costs `perSeamTotal`. -/
def totalCyclesOf (seams : Nat) : Nat := perSeamTotal * seams

/-- **★★ RSA-2048, ONE-CCZ MAGIC: 21.9 × 10¹² CYCLES = 6 087 HOURS ≈ 254 DAYS.**

Against the 944 h previously published, which counted extraction only. -/
theorem hours_2048_one_ccz :
    totalCyclesOf 125943767040 = 21914215464960
      ∧ totalCyclesOf 125943767040 * 1000 / 3600000000000 = 6087 := by
  refine ⟨by norm_num [totalCyclesOf, perSeamTotal, perSeamSyscall], ?_⟩
  norm_num [totalCyclesOf, perSeamTotal, perSeamSyscall]

/-- **★★ AND UNDER CAIN–XU 8T: 51.8 × 10¹² CYCLES = 14 388 HOURS ≈ 599 DAYS.** -/
theorem hours_2048_eight_t :
    totalCyclesOf 297700515840 * 1000 / 3600000000000 = 14388 := by
  norm_num [totalCyclesOf, perSeamTotal, perSeamSyscall]

/-- **★ THE OMISSION WAS 6.44×** — the ratio of total cost per seam to extraction alone.  Recorded
because the published figure was wrong, not merely imprecise. -/
theorem omission_factor : perSeamTotal * 100 = 27 * 644 + 12 := by decide

/-! ## §3. ★★ THE POSITIVE THEOREM.

A concrete machine, with every system parameter fixed, on which a genuinely compiled Vanilla Shor
program provably passes the full feasibility test.  The instance is small enough that every column is
computed by the kernel rather than assumed — which is the point: nothing here is a closed form we
chose. -/

/-- A real, small Vanilla Shor: `R = 2` exponent qubits, `A = 1`, `T = 1`.  Compiled through the
actual pipeline. -/
def tinyShor : QECProg :=
  Compile.compileK ShorD25.flatLayout (.lit 27) ShorIndexed.shorI

def tinyEnv : String → Nat := ShorIndexed.envI 2 1 1 1

/-- **★★ WHAT THE COMPILER EMITTED** — 16 seams, computed from the `QECProg`. -/
theorem tiny_columns :
    progMerges tinyEnv tinyShor = 16
      ∧ progCycles tinyEnv tinyShor = 432
      ∧ progSyscallLatency ge2021Syscalls tinyEnv tinyShor = 2352 := by
  refine ⟨?_, rfl, rfl⟩
  rw [tinyShor, ShorGrounded.shor_grounded ShorD25.flatLayout (.lit 27) tinyEnv 2 1 1
        (by simp [tinyEnv, ShorIndexed.envI]) (by simp [tinyEnv, ShorIndexed.envI])
        (by simp [tinyEnv, ShorIndexed.envI])]
  decide

/-- **THE MACHINE.**  Every field is chosen to make the positive theorem go through, and each is
reported in §4 as a REQUIREMENT the program places on hardware.

The syndrome service and bandwidth are set to the load a 16-patch board of `d = 27` patches
generates: `16 · 728 = 11 648` checks per round, read off the code object by `SyndromeLoad`. -/
def shorMachine : Device := ⟨"vanilla-shor host", 64, 4096, 8, 11648⟩

def shorHW : Hardware := ⟨"GE2021 clock + our system assumptions", 1000, 10000, 11648, 11648, 1⟩

/-- **★★ THE POSITIVE THEOREM — THE COMPILED VANILLA SHOR RUNS ON THIS MACHINE.**

Every conjunct of `Feasible` is discharged: the board fits in patches and cells, the factory bank
fits, the syndrome load is within both the link and the decoder, and the run completes inside the
budget.  No conjunct is skipped and no hypothesis is left dangling.

This is the shape a resource claim should take.  What it costs is stated in §4.

⚠ ONE CONJUNCT IS CURRENTLY TRIVIAL, AND SAYING SO IS PART OF THE POINT.  `tinyShor` is built with
`Compile.compileK`, which emits no `QECStmt.alloc`, so its board is ZERO and the patch conjunct holds by
`Nat.zero_le`.  A positive theorem is only as strong as its weakest conjunct: this one is not yet
testing the board.  `Board.compileB` supplies the register prologue that would make it bite, and
`board_conjunct_is_trivial_here` below states the limitation rather than leaving a reader to assume
all six conjuncts are equally load-bearing. -/
theorem shor_is_feasible :
    Feasible shorMachine shorHW ge2021Syscalls tinyEnv 27
      (SyndromeLoad.loadOf 16 (Codes.Surface.rotatedSurface 27)) 3000000 tinyShor := by
  rw [SyndromeLoad.load_at_27 16]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact Nat.zero_le _
  · decide
  · decide
  · decide
  · decide
  · decide

/-- **★ THE BOARD CONJUNCT IS TRIVIAL FOR THIS PROGRAM** — `compileK` allocates nothing, so the
residency is zero and the patch bound holds for ANY device, including one with no patches at all.

Recorded so the positive theorem is not read as stronger than it is.  Strengthening it means
compiling through `Board.compileB`, whose `board_of_compileB` gives a genuine residency. -/
theorem board_conjunct_is_trivial_here :
    Residency.progBoardPatches tinyEnv tinyShor = 0 := by
  refine Residency.noAlloc_board_zero tinyEnv _ ?_
  rw [tinyShor]
  simp [ShorIndexed.shorI, ShorIndexed.modExpI, ShorIndexed.modMulAt, ShorIndexed.modAddAt,
        ShorIndexed.toffoliAt, ShorIndexed.iqftI, ShorIndexed.rotationAt, Compile.compileK,
        Compile.compileStmt, Compile.tBlock, Compile.surgeryBlock, QECStmt.merge,
        Residency.touchesBoard]

/-! ## §3b. ★★ THE BOARD CONJUNCT, MADE TO BITE.

`tinyShor` allocates nothing, so its patch conjunct held for any device.  Recompiling the SAME source
through `Board.compileB` adds the register prologue, and the conjunct becomes a real bound.

⚠ The layout stays `flatLayout`: `Feasible` does not check corridor ADEQUACY (that is
`Routing.RouterOK`, a separate obligation), and `parametricBus`'s symbolic width leaves the tile
column irreducible.  The board here comes from the register prologue, not from the layout. -/

/-- A four-patch register file: row 1, one tile each. -/
def tinyRegFile : Board.RegFile := { row := .lit 1, width := .lit 1, count := .lit 4 }

/-- The same Vanilla Shor source, compiled WITH a board. -/
def tinyShorB : QECProg :=
  Board.compileB tinyRegFile ShorD25.flatLayout (.lit 27) ShorIndexed.shorI

/-- **★★ THIS PROGRAM HOLDS FOUR PATCHES.**  Not zero — the prologue allocates them, so the patch
conjunct now has content. -/
theorem tinyShorB_board : Residency.progBoardPatches tinyEnv tinyShorB = 4 := by
  refine Board.board_of_compileB tinyRegFile ShorD25.flatLayout (.lit 27) ShorIndexed.shorI
    tinyEnv 3 (by simp [tinyRegFile, IdxExpr.eval_lit, IdxExpr.eval_var, IdxExpr.eval_add, IdxExpr.eval_sub, IdxExpr.eval_mul, IdxExpr.eval_pow, IdxExpr.eval_div, IdxExpr.eval_mod, IdxExpr.eval_arr, IdxExpr.eval_tableMax, IdxExpr.eval_ifLt, IdxExpr.eval_recBand]) ?_
  simp [ShorIndexed.shorI, ShorIndexed.modExpI, ShorIndexed.modMulAt, ShorIndexed.modAddAt,
        ShorIndexed.toffoliAt, ShorIndexed.iqftI, ShorIndexed.rotationAt, Compile.compileK,
        Compile.compileStmt, Compile.tBlock, Compile.surgeryBlock, QECStmt.merge,
        Residency.touchesBoard]

/-- **★★ AND THE PATCH BOUND NOW BINDS.**  A device with three patch slots CANNOT host it, while
`shorMachine`'s 64 can — so the conjunct discriminates the device instead of holding vacuously. -/
theorem patch_bound_binds :
    Residency.progBoardPatches tinyEnv tinyShorB ≤ shorMachine.maxPatches
      ∧ ¬ (Residency.progBoardPatches tinyEnv tinyShorB ≤ 3) := by
  rw [tinyShorB_board]
  exact ⟨by decide, by decide⟩

/-- **★★ THE POSITIVE THEOREM, WITH A LIVE BOARD.**  Same six conjuncts, but the patch bound is now
discharged from a residency of FOUR rather than from `Nat.zero_le`. -/
theorem shor_is_feasible_with_board :
    Feasible shorMachine shorHW ge2021Syscalls tinyEnv 27
      (SyndromeLoad.loadOf 16 (Codes.Surface.rotatedSurface 27)) 4000000 tinyShorB := by
  rw [SyndromeLoad.load_at_27 16]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [tinyShorB_board]; decide
  · decide
  · decide
  · decide
  · decide
  · decide

/-! ## §4. ★★ WHAT THE POSITIVE THEOREM REQUIRED — the disclosure.

The gap is not a negative claim.  It is the list of parameters `shor_is_feasible` had to fix, and the
observation that GE2021's cost model has no field for most of them. -/

/-- **★★ THE SYNDROME SERVICE THE PROOF NEEDED**, read off the code object: a 16-patch board of
`d = 27` rotated patches generates 11 648 checks per round, and `Feasible` required the decoder to
retire all of them.

GE2021's `Parameters` has no such field: its entire classical model is `reaction_time = 10 µs`.  So
this requirement cannot be checked — or violated — inside the paper's model.  That is the disclosure,
stated as a fact about our proof rather than as a claim about the paper's machine. -/
theorem required_service :
    SyndromeLoad.loadOf 16 (Codes.Surface.rotatedSurface 27) = 11648
      ∧ shorHW.decoderService = 11648
      ∧ shorHW.syndromeBandwidth = 11648 := by
  refine ⟨?_, rfl, rfl⟩
  rw [SyndromeLoad.load_at_27 16]

/-- **★★ AND THE REQUIREMENT SCALES WITH THE BOARD** — stated positively: a board of `W` patches
requires `728 W` checks of service per round.  So "the decoder must grow with the machine" is a
theorem about what is needed, not a claim that anything is impossible. -/
theorem required_service_scales (W : Nat) :
    SyndromeLoad.loadOf W (Codes.Surface.rotatedSurface 27) = 728 * W :=
  SyndromeLoad.load_at_27 W

/-- **★ THE FACTORY AND ROUTING REQUIREMENTS**, likewise: 91 tiles of factory (GE2021's 13 × 7) and
one corridor at a time — the latter a limit of our own reference monitor, not of the machine. -/
theorem required_factory_and_routing :
    ge2021Syscalls.magicTiles .cczState = 91 ∧ shorHW.routingBandwidth = 1 := ⟨rfl, rfl⟩

/-! ## §5. THE GATE. -/

#verify_clean toffoli_cost_law
#verify_clean toffoli_latency_is_per_seam
#verify_clean perSeamTotal_eq
#verify_clean hours_2048_one_ccz
#verify_clean hours_2048_eight_t
#verify_clean omission_factor
#verify_clean tiny_columns
#verify_clean shor_is_feasible
#verify_clean board_conjunct_is_trivial_here
#verify_clean tinyShorB_board
#verify_clean patch_bound_binds
#verify_clean shor_is_feasible_with_board
#verify_clean required_service
#verify_clean required_service_scales
#verify_clean required_factory_and_routing

end FormalRV.QEC.Kernel.ShorFeasible
