/-
  FormalRV.QEC.Kernel.DeviceContract
  ──────────────────────────────────
  **THE HARDWARE CONTRACT AND THE FEASIBILITY TEST — program-agnostic.**

  Nothing in this module mentions Shor.  It takes an arbitrary compiled `QECProg` and a machine, and
  says whether the machine can run it and for how long.  That is deliberate: a second program (a
  Gidney-2021 lowering, say) plugs into `Feasible` and `wallClockNs` without touching either.

  ## ⚠ WHICH CONSTANTS ARE GIDNEY'S AND WHICH ARE OURS

  From `Library/1905.09749` (`anc/estimate_costs.py`, read directly):

      cycleTimeNs        1000 ns  (1 µs surface-code cycle)          — GE2021
      reactionNs        10000 ns  (10 µs)                            — GE2021
      patch footprint    2(d+1)² physical qubits per logical patch   — GE2021
      d = 27 at n = 2048, p = 1e-3                                   — GE2021 (its search's choice)
      CCZ factory        13 × 7 logical tiles, depth 5 (× d rounds)  — GE2021

  NOT in the paper, and therefore OURS:

      syndromeBandwidth  checks/cycle the readout link can carry
      decoderService     checks/cycle the decoder can retire
      routingBandwidth   corridors open at once

  ⚠ STRONGER THAN "the paper is silent": an exhaustive read of `main.tex` and `estimate_costs.py`
  finds NO decoder-throughput model and NO syndrome-bandwidth model AT ALL.  The entire classical
  decoding stack is compressed into the single `reaction_time = 10 µs` scalar, defined as "the time
  it takes the classical control system to trigger a logical measurement, collect and error-correct
  the result, and decide on which measurement basis to use for the next set of measurements".  There
  is no per-round decoding latency, no throughput in syndrome-bits/s, no backlog bound, and no claim
  that decoding keeps up with the 1 µs cycle.  `Parameters` has no measurement-time field either:
  physical measurement is folded into the cycle, logical measurement into the reaction.

  So these three fields are not a refinement of the paper's model — they are the ONLY place such a
  model exists in either development, and any conclusion drawn from them is ours to defend.

  Two further silent assumptions of the paper, recorded because they bound what our numbers can mean:
  reaction time is held CONSTANT as the code distance varies (the paper calls this out as a
  limitation), and the topological-error scaling `0.1·(100p)^((d+1)/2)` is an assumed law borrowed
  from Fowler et al. — it presupposes a decoder good enough to realise that scaling without ever
  specifying one.

  ## ⚠ THE CYCLE MODEL

  `d` rounds per merge — the owner's choice.  GE2021 instead charges a 10 µs reaction per dependent
  measurement layer and has NO rounds-per-merge constant at all; that model gives a ~20× shorter
  runtime.  `reactionNs` is carried here so the alternative is expressible, and `reaction_model_is_faster`
  records the discrepancy rather than hiding it.

  ## ⚠ WHAT THIS IS NOT

  There is no error budget: `d` is an INPUT, not the output of an optimisation.  GE2021 brute-forces
  six parameters against a total-error ceiling; fault tolerance is out of scope here by the owner's
  ruling, so `d` arrives as a hypothesis and any distance-adequacy claim would be someone else's.

  No `sorry`, no `axiom`, no `native_decide`.  Every theorem `#verify_clean`-gated in §5.
-/
import FormalRV.QEC.Kernel.Audit
import FormalRV.QEC.Kernel.Residency
import FormalRV.Verifier.ProofGate

namespace FormalRV.QEC.Kernel.DeviceContract

open FormalRV.QEC.Parametric
open FormalRV.QEC.Kernel
open FormalRV.QEC.Kernel.Audit
open FormalRV.QEC.Kernel.Resource

/-! ## §1. The hardware contract. -/

/-- **THE HARDWARE.**  Times in nanoseconds so every quantity is a `Nat`. -/
structure Hardware where
  name : String
  /-- One surface-code cycle.  GE2021: 1000 ns. -/
  cycleTimeNs : Nat
  /-- Reaction latency — carried for the alternative clock, unused by the `d`-rounds model.
  GE2021: 10000 ns. -/
  reactionNs : Nat
  /-- ⚠ OURS, not GE2021's: stabilizer checks per cycle the readout link can carry. -/
  syndromeBandwidth : Nat
  /-- ⚠ OURS: checks per cycle the decoder can retire.  Below this the decoder falls behind. -/
  decoderService : Nat
  /-- ⚠ OURS: routing corridors that may be open simultaneously. -/
  routingBandwidth : Nat

/-- Anti-degeneracy: a hardware record with a zero cycle time makes every runtime zero. -/
structure HardwareOK (H : Hardware) : Prop where
  cycle_pos   : 0 < H.cycleTimeNs
  service_pos : 0 < H.decoderService
  band_pos    : 0 < H.syndromeBandwidth
  routing_pos : 0 < H.routingBandwidth

/-- **GIDNEY–EKERÅ 2021's MACHINE**, with our three system assumptions attached.

`syndromeBandwidth` and `decoderService` are set to `ge2021Board.decoderChecksPerRound = 4 000 000`,
the figure the repo's `Device` already carries.  ⚠ That constant is itself UNJUSTIFIED — it is a repo
number with no derivation from GE2021 or from hardware, so any claim of the form "the load exceeds it
by k×" is a claim about OUR arbitrary constant, not about the paper.  What is defensible is the LOAD
(derived from board and distance) and the observation that the paper bounds it nowhere; `routingBandwidth = 1` because `ResourceKernel.canRequest`
admits ONE grant at a time — so this field records a limitation of our monitor, not of the paper. -/
def ge2021HW : Hardware :=
  { name := "GE2021 (1 µs cycle, 10 µs reaction) + our system assumptions"
    cycleTimeNs := 1000
    reactionNs := 10000
    syndromeBandwidth := 4000000
    decoderService := 4000000
    routingBandwidth := 1 }

theorem ge2021HW_ok : HardwareOK ge2021HW := ⟨by decide, by decide, by decide, by decide⟩

/-! ## §2. ★★ WALL CLOCK. -/

/-- **RUNTIME IN NANOSECONDS.**  `d` rounds per merge is already inside `SysReport.totalCycles`
(extraction cycles plus syscall latency); this converts cycles to time. -/
def wallClockNs (H : Hardware) (r : SysReport) : Nat := r.totalCycles * H.cycleTimeNs

/-- Runtime in whole hours. -/
def wallClockHours (H : Hardware) (r : SysReport) : Nat :=
  wallClockNs H r / 3600000000000

/-- **★ THE CLOCK READS THE PROGRAM.**  A program with more cycles takes strictly longer, on any
hardware with a positive cycle time — so `wallClockNs` is not a constant. -/
theorem wallClock_reads_cycles (H : Hardware) (hH : HardwareOK H) (r₁ r₂ : SysReport)
    (h : r₁.totalCycles < r₂.totalCycles) :
    wallClockNs H r₁ < wallClockNs H r₂ := by
  simp only [wallClockNs]
  exact Nat.mul_lt_mul_of_lt_of_le h (Nat.le_refl _) hH.cycle_pos

/-- **★★ THE REACTION-LIMITED MODEL WOULD BE FASTER**, at GE2021's own constants: a merge costs `d`
cycles of 1 µs here, against one 10 µs reaction there — so at `d = 27` our clock is 2.7× slower per
merge, before any other difference.  Recorded as arithmetic so the modelling choice is visible in the
theorem list rather than only in a header. -/
theorem reaction_model_is_faster :
    27 * ge2021HW.cycleTimeNs = 27000 ∧ ge2021HW.reactionNs = 10000 := ⟨rfl, rfl⟩

/-! ## §3. ★★ FEASIBILITY — every column gated, not just two. -/

/-- **CAN THIS MACHINE RUN THIS PROGRAM?**

⚠ `Audit.auditFits` gates only `tilesPeak` and `totalCycles`.  It computes `magicStates` and
`factoryTiles` and never tests them, and it never looks at the board or the decoder.  This is the
complete test:

* the board fits, in patches AND in cells;
* the factory bank fits;
* the syndrome load per cycle is within both the link and the decoder;
* the run finishes inside the time budget.

`Feasible` is stated over an ARBITRARY `QECProg`, so a different program plugs in unchanged.

⚠ **THIS IS THE SPACE-AND-TIME TEST, NOT THE COMPLETE ONE.**  It charges ONE factory through
`Resource.progFactoryTiles` and never reads the factory COUNT, so a bank of any size passes.
`FactoryModel.FeasibleWithBank` is the complete test, and
`FactoryModel.old_test_is_strictly_weaker` exhibits a machine and program where this one passes and
that one fails.  Kept because `Sensitivity`'s per-parameter flips are stated against it and remain
valid; read the name as `FeasibleOnSpaceAndTime`. -/
def Feasible (M : Device) (H : Hardware) (S : SyscallSpec) (env : String → Nat)
    (d : Nat) (checksPerCycle : Nat) (budgetNs : Nat) (p : QECProg) : Prop :=
  let r := audit S env d p
  Residency.progBoardPatches env p ≤ M.maxPatches
    ∧ r.tilesPeak ≤ M.maxCells
    ∧ r.factoryTiles ≤ M.maxCells
    ∧ checksPerCycle ≤ H.syndromeBandwidth
    ∧ checksPerCycle ≤ H.decoderService
    ∧ wallClockNs H r ≤ budgetNs

/-- **★ FEASIBILITY IS REFUTABLE.**  A board with no patches cannot host a program that allocates
one — so `Feasible` is not satisfied by everything. -/
theorem feasible_rejects_empty_board (H : Hardware) (S : SyscallSpec) (env : String → Nat)
    (d cpc budget : Nat) :
    ¬ Feasible ⟨"none", 0, 0, 0, 0⟩ H S env d cpc budget
        (.seq (.stmt (.alloc Residency.slot)) (.stmt .free)) := by
  rintro ⟨hb, -⟩
  have h1 : Residency.progBoardPatches env
      (.seq (.stmt (.alloc Residency.slot)) (.stmt .free)) = 1 := rfl
  rw [h1] at hb
  exact absurd hb (by decide)

/-- **★ AND IT IS SATISFIABLE** — the empty program fits any machine with a nonzero budget, so the
predicate is not vacuously false either. -/
theorem feasible_accepts_skip (M : Device) (H : Hardware) (S : SyscallSpec) (env : String → Nat)
    (d cpc : Nat) (hcpc₁ : cpc ≤ H.syndromeBandwidth) (hcpc₂ : cpc ≤ H.decoderService)
    (hfac : (0 : Nat) ≤ M.maxCells) :
    Feasible M H S env d cpc 0 .skip := by
  refine ⟨by simp [Residency.progBoardPatches, Residency.progLedger, Residency.Ledger.boardPatches,
                   Residency.Ledger.id], ?_, ?_, hcpc₁, hcpc₂, ?_⟩ <;>
    simp [audit, wallClockNs, Resource.progPeakTiles, Resource.progFactoryTiles,
          Resource.progCycles, Resource.progSyscallLatency]

/-- **★★ THE DECODER GATE BINDS.**  A syndrome load above the decoder's service rate is infeasible —
the conjunct `Audit.auditFits` does not have, on a machine that would otherwise pass. -/
theorem decoder_gate_binds (M : Device) (S : SyscallSpec) (env : String → Nat) (d budget : Nat)
    (p : QECProg) :
    ¬ Feasible M ge2021HW S env d 4000001 budget p := by
  rintro ⟨-, -, -, -, hsvc, -⟩
  exact absurd hsvc (by decide)

/-! ## §4. ★ THE SYSCALL SPEC, CALIBRATED.

⚠ `demoSyscalls` has `decodeLatency := fun r => r + 10`, which GROWS with the number of rounds
submitted.  Both papers' reaction time is a CONSTANT regardless of syndrome volume.  This spec fixes
the shape. -/

/-- **GE2021-CALIBRATED SYSCALL COSTS**, in surface-code cycles (1 µs each).

`decodeLatency` is the constant 10 — GE2021's 10 µs reaction, in cycles — rather than a function of
the round count.  `magicLatency` is the factory period: a CCZ takes `depth 5 × d` rounds, so at
`d = 27` one magic state is ready every 135 cycles; we charge 135 per draw. -/
def ge2021Syscalls : SyscallSpec :=
  { name := "GE2021-calibrated"
    requestLatency := 1
    releaseLatency := 1
    decodeLatency := fun _ => 10
    magicLatency := fun k n => match k with | .tState => 135 * n | .cczState => 135 * n
    magicTiles := fun k => match k with | .tState => 91 | .cczState => 91 }

theorem ge2021Syscalls_ok : SyscallSpecOK ge2021Syscalls where
  decode_pos := fun _ _ => by simp [ge2021Syscalls]
  magic_pos := fun k n hn => by cases k <;> (simp only [ge2021Syscalls]; omega)
  factory_pos := fun k => by cases k <;> simp [ge2021Syscalls]

/-- **★★ THE DECODE LATENCY IS NOW CONSTANT** — it does not grow with the rounds submitted, which is
what both papers model and what `demoSyscalls` got wrong. -/
theorem decode_latency_is_constant (r₁ r₂ : Nat) :
    ge2021Syscalls.decodeLatency r₁ = ge2021Syscalls.decodeLatency r₂ := rfl

/-- ...and `demoSyscalls` really did grow, so the correction is attributable. -/
theorem demo_decode_latency_grew : demoSyscalls.decodeLatency 0 ≠ demoSyscalls.decodeLatency 1 := by
  decide

/-- **★ THE FACTORY FOOTPRINT IS GE2021's.**  A CCZ factory is 13 × 7 = 91 logical tiles at
`d₁ = 15, d₂ = 27`, against `demoSyscalls`' arbitrary 4. -/
theorem factory_footprint_is_the_papers :
    ge2021Syscalls.magicTiles .cczState = 91 ∧ 13 * 7 = 91 := ⟨rfl, rfl⟩

/-! ## §5. THE GATE. -/

#verify_clean ge2021HW_ok
#verify_clean wallClock_reads_cycles
#verify_clean reaction_model_is_faster
#verify_clean feasible_rejects_empty_board
#verify_clean feasible_accepts_skip
#verify_clean decoder_gate_binds
#verify_clean ge2021Syscalls_ok
#verify_clean decode_latency_is_constant
#verify_clean demo_decode_latency_grew
#verify_clean factory_footprint_is_the_papers

end FormalRV.QEC.Kernel.DeviceContract
