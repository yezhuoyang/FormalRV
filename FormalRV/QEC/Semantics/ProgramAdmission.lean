/-
  FormalRV.QEC.Semantics.ProgramAdmission
  ───────────────────────────────────────
  **★★★ ADMISSION DRIVEN BY THE PROGRAM — AND PROOF THAT THE SYSTEM PARAMETERS BITE.**

  ## ⚠ THE VACUITY THIS MODULE EXISTS TO REMOVE

  `PPMContract.admit` takes a `Workload` record.  Every `Workload` in the repository —
  `shorWorkload`, `workload315`, `scaffoldingWorkload` — was written by hand.  So the admission
  test had never seen a compiled program, and the "every axis is binding" theorems showed only
  that `admit` is sensitive to numbers a human typed.  That is not a system model constraining a
  circuit; it is arithmetic with a plausible name.

  The columns to fix it already existed and were simply never joined to `admit`:
  `progCycles`, `progSyscallLatency`, `progMagic`, `progFactoryTiles`, `progPeakTiles` — all read
  off the `QECProg` AST — and `SyscallSpec`, which carries exactly the parameters a system-level
  claim needs:

      requestLatency / releaseLatency   routing corridor setup and teardown
      decodeLatency  : rounds → cycles  decoder reaction
      magicLatency   : kind → n → cycles  factory service time
      magicTiles     : kind → tiles     factory footprint

  §1 performs the join.  §3 then answers the question that matters: **does changing a system
  parameter change which circuits are allowed?**  Seven theorems, one per parameter, each holding
  the program fixed and moving exactly one knob until admission flips — and §4 holds the machine
  fixed and moves the PROGRAM, which is the direction that shows the machine restricts what may be
  compiled.

  No `sorry`, no `axiom`, no `native_decide`.
-/
import FormalRV.QEC.Syscall.PPMContract
import FormalRV.QEC.Semantics.SyscallInsertion
import FormalRV.Verifier.ProofGate

namespace FormalRV.QEC.Semantics.PA

open FormalRV.QEC.Parametric
open FormalRV.QEC.Kernel
open FormalRV.QEC.Kernel.Resource
open FormalRV.QEC.Syscall

/-! ## §1. ★★★ THE JOIN — every column read off the program. -/

/-- **THE WORKLOAD A PROGRAM DEMANDS.**  Nothing here is typed by hand: cycles are surgery cycles
plus system-call latency, the ancilla peak includes the factory bank's footprint, and the magic
column is the program's own draws. -/
def workloadOfProg (S : SyscallSpec) (env : String → Nat) (checks : Nat) (p : QECProg) : Workload :=
  { cycles             := progCycles env p + progSyscallLatency S env p
    peakAncilla        := progPeakTiles env p + progFactoryTiles S p
    peakChecksPerRound := checks
    magicStates        := progMagic env p }

/-- **ADMISSION OF A PROGRAM.**  `admit`, fed by the AST rather than by assertion. -/
def admitProg (M : Device) (S : SyscallSpec) (env : String → Nat) (checks mf dl : Nat)
    (p : QECProg) : Bool :=
  admit M (workloadOfProg S env checks p) mf dl

/-! ## §2. A concrete machine, a non-degenerate spec, and a program. -/

/-- A spec that charges for everything — it satisfies `SyscallSpecOK`, so it is not the degenerate
"free syscalls" spec that would make the whole column vacuous. -/
def S0 : SyscallSpec :=
  { name := "demo"
    requestLatency := 1
    releaseLatency := 1
    decodeLatency := fun r => r
    magicLatency := fun _ n => 2 * n
    magicTiles := fun _ => 5 }

/-- **★ THE SPEC IS NON-DEGENERATE** — the anti-degeneracy structure the kernel defines precisely
to rule out a cost model that charges nothing. -/
private theorem S0_magic_pos (k : MagicKind) (n : Nat) (h : 0 < n) :
    0 < S0.magicLatency k n := by
  have : S0.magicLatency k n = 2 * n := rfl
  omega

private theorem S0_factory_pos (k : MagicKind) : 0 < S0.magicTiles k := by
  have : S0.magicTiles k = 5 := rfl
  omega

theorem S0_ok : SyscallSpecOK S0 where
  decode_pos := fun _ h => h
  magic_pos := S0_magic_pos
  factory_pos := S0_factory_pos

def M0 : Device :=
  { name := "demo board", maxPatches := 10, maxCells := 20
    factoryCount := 2, decoderChecksPerRound := 12 }

/-- A program with one of each system call: extract, decode, a magic draw, a corridor teardown. -/
def demoProg (rounds tcount : Nat) : QECProg :=
  .seq (.stmt (.extract (.lit rounds)))
    (.seq (.stmt (.decode (.lit rounds)))
      (.seq (.stmt (.magic MagicKind.tState (.lit tcount)))
            (.stmt .release)))

def env0 : String → Nat := fun _ => 0

/-- **★ THE COLUMNS ARE READ OFF THE AST.**  Not asserted: each is what the program demands. -/
theorem demoProg_columns :
    (workloadOfProg S0 env0 12 (demoProg 10 4)).cycles = 29
    ∧ (workloadOfProg S0 env0 12 (demoProg 10 4)).peakAncilla = 5
    ∧ (workloadOfProg S0 env0 12 (demoProg 10 4)).magicStates = 4 := by
  refine ⟨by decide, by decide, by decide⟩

/-- The baseline: this program is admitted on this machine. -/
theorem baseline_admitted : admitProg M0 S0 env0 12 1 30 (demoProg 10 4) = true := by decide

/-! ## §3. ★★★ EVERY SYSTEM PARAMETER BITES.

Each theorem holds the PROGRAM fixed and moves exactly one knob.  If any of these failed to flip,
that parameter would be decoration. -/

/-- **1 · DECODER LATENCY.**  Doubling the reaction time per round pushes the runtime past the
deadline — the compiled circuit is no longer admissible. -/
theorem decode_latency_bites :
    admitProg M0 { S0 with decodeLatency := fun r => 2 * r } env0 12 1 30 (demoProg 10 4)
      = false := by decide

/-- **2 · MAGIC-FACTORY SERVICE TIME.**  A slower factory does the same. -/
theorem magic_latency_bites :
    admitProg M0 { S0 with magicLatency := fun _ n => 4 * n } env0 12 1 30 (demoProg 10 4)
      = false := by decide

/-- **3 · ROUTING TEARDOWN LATENCY.**  Corridor release is on the critical path too. -/
theorem release_latency_bites :
    admitProg M0 { S0 with releaseLatency := 5 } env0 12 1 30 (demoProg 10 4) = false := by decide

/-- **4 · FACTORY FOOTPRINT.**  A bank that occupies more tiles overruns the floor — a SPACE
refusal caused by a magic parameter, which a cycle-only model cannot see. -/
theorem factory_tiles_bites :
    admitProg M0 { S0 with magicTiles := fun _ => 25 } env0 12 1 30 (demoProg 10 4)
      = false := by decide

/-- **5 · SYNDROME BANDWIDTH.**  One check per round fewer than the program presents. -/
theorem decoder_bandwidth_bites :
    admitProg { M0 with decoderChecksPerRound := 11 } S0 env0 12 1 30 (demoProg 10 4)
      = false := by decide

/-- **6 · NUMBER OF FACTORIES.**  With none, the magic axis refuses. -/
theorem factory_count_bites :
    admitProg { M0 with factoryCount := 0 } S0 env0 12 1 30 (demoProg 10 4) = false := by decide

/-- **7 · FLOOR SIZE.**  The space axis, moved on the machine side. -/
theorem floor_size_bites :
    admitProg { M0 with maxCells := 4 } S0 env0 12 1 30 (demoProg 10 4) = false := by decide

/-- **8 · DEADLINE.**  One cycle short. -/
theorem deadline_bites :
    admitProg M0 S0 env0 12 1 28 (demoProg 10 4) = false := by decide

/-! ## §4. ★★★ THE DIRECTION THAT MATTERS: THE MACHINE RESTRICTS THE CIRCUIT.

§3 moves the machine.  Here the machine and spec are FIXED and the PROGRAM changes — so the
system model is deciding which compiled circuits are allowed to run, which is the whole point of
an admission layer. -/

/-- **★★★ SAME MACHINE, TWO CIRCUITS: ONE ADMITTED, ONE REFUSED.**  Four magic states fit; twenty
do not, because the factory's service time puts the run past the deadline.  The compiled circuit
is constrained by the system parameters, not merely measured by them. -/
theorem machine_restricts_the_circuit :
    admitProg M0 S0 env0 12 1 30 (demoProg 10 4) = true
    ∧ admitProg M0 S0 env0 12 1 30 (demoProg 10 20) = false := by
  refine ⟨by decide, by decide⟩

/-- ...and on the syndrome axis: more extraction rounds, same machine, refused. -/
theorem more_rounds_refused :
    admitProg M0 S0 env0 12 1 30 (demoProg 4 4) = true
    ∧ admitProg M0 S0 env0 12 1 30 (demoProg 40 4) = false := by
  refine ⟨by decide, by decide⟩

/-- **★★ AND THE PROTECTED LOOP IS PRICED THE SAME WAY** — the syscall pass's decode calls enter
the runtime through `decodeLatency`, so inserting the system calls has a cost the admission layer
charges for.  Safety is not free. -/
theorem syscall_insertion_costs :
    (workloadOfProg S0 env0 12 (SI.protectedRound (.lit 10) .skip)).cycles
      > (workloadOfProg S0 env0 12 (QECProg.skip)).cycles := by decide

/-! ## §5. ★ THE DEGENERATE SPEC, FOR CONTRAST.

`SyscallSpecOK` exists because a spec charging nothing admits everything.  Exhibiting it makes the
non-degeneracy of `S0` meaningful rather than decorative. -/

def Sfree : SyscallSpec :=
  { name := "free"
    requestLatency := 0, releaseLatency := 0
    decodeLatency := fun _ => 0
    magicLatency := fun _ _ => 0
    magicTiles := fun _ => 0 }

/-- **⚠ THE FREE SPEC ADMITS WHAT THE HONEST ONE REFUSES** — and it fails `SyscallSpecOK`, which
is exactly why that structure is in the kernel. -/
theorem free_spec_admits_more :
    admitProg M0 Sfree env0 12 1 30 (demoProg 10 20) = true
    ∧ admitProg M0 S0 env0 12 1 30 (demoProg 10 20) = false := by
  refine ⟨by decide, by decide⟩

theorem free_spec_is_degenerate : ¬ SyscallSpecOK Sfree := by
  intro h
  have := h.factory_pos MagicKind.tState
  simp [Sfree] at this

/-! ## §6. THE GATE. -/

#verify_clean S0_ok
#verify_clean demoProg_columns
#verify_clean baseline_admitted
#verify_clean decode_latency_bites
#verify_clean magic_latency_bites
#verify_clean release_latency_bites
#verify_clean factory_tiles_bites
#verify_clean decoder_bandwidth_bites
#verify_clean factory_count_bites
#verify_clean floor_size_bites
#verify_clean deadline_bites
#verify_clean machine_restricts_the_circuit
#verify_clean more_rounds_refused
#verify_clean syscall_insertion_costs
#verify_clean free_spec_admits_more
#verify_clean free_spec_is_degenerate

end FormalRV.QEC.Semantics.PA
