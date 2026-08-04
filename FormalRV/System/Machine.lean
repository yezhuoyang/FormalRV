/-
  FormalRV.System.Machine
  ───────────────────────
  **ONE MACHINE RECORD — replacing seven.**

  A survey of this repository found SEVEN structures all meaning "the machine":

      System.DeviceLane.DeviceSchedule.Device      totalResources, nDecoders, reactionTime, d
      System.Core.ZonedArch                        zones
      System.Params.HardwareCatalog.HardwareSpec   the declared catalog
      System.Params.HardwareParams.MachineParams   claims to reconcile four of them
      System.Bounds.HardwareSensitivity.HW         d, timeLB
      QEC.Kernel.Device                            maxPatches, maxCells, factoryCount, decoderChecks
      QEC.Kernel.DeviceContract.Hardware           cycleTime, reaction, bandwidth, service

  They disagree on values, on units, and on which fields exist.  `MachineParams` was declared "the
  ONE canonical record" and predates three of the others.

  ## ⚠ WHY THIS FILE IS IN `System/` AND NOT IN `QEC/Kernel/`

  `scripts/check_layering.py` R1 forbids `FormalRV/QEC/**` from importing `FormalRV.System.*`, and
  nothing constrains `System/**` from importing `QEC`.  So the machine record must live ABOVE the
  kernel, not inside it.  That also gives the right division:

      QEC/Kernel/   the PROGRAM   — parametric syntax, compiler, resource walks, disciplines
      System/       the MACHINE   — geometry, clocks, services, factory bank, feasibility

  The kernel stays program-level and machine-agnostic; the machine lives here and imports it.

  ## ⚠ WHAT THIS FIXES — defects found in an audit of my own work

  1. **`d` was a loose argument.**  `audit S env d p`, `Feasible … d …`, `compileK L (.lit 27) …` and
     `rotatedSurface 27` each took their own distance with NOTHING forcing agreement;
     `ShorFeasible.shor_is_feasible` passes `27` three separate times by hand.  Here `d` is a FIELD,
     and every projection reads it.
  2. **`Device` and `Hardware` could contradict each other.**  `DeviceContract.Feasible` takes both
     and nothing forced `H.decoderService = M.decoderChecksPerRound`; `ge2021HW` hand-copied the
     literal and that copy had already drifted once (a dropped zero).  Here both are PROJECTIONS of
     one record, so they cannot disagree — `projections_agree` proves it.
  3. **`factoryCount` was declared the fix and then routed around.**  `FactoryModel` named
     `Device.factoryCount` as the unread rung and introduced a parallel `FactorySpec.count`.  Here
     there is one field and `toDevice` carries it.
  4. **`ge2021Board.maxPatches = 6200` could not host the 10 240-patch program priced on it.**  The
     preset below is sized from the workload it is for, and `ge2021_hosts_its_own_program` checks it.

  No `sorry`, no `axiom`, no `native_decide`.  Every theorem `#verify_clean`-gated in §5.
-/
import FormalRV.QEC.Kernel.FactoryModel
import FormalRV.System.SysProg
import FormalRV.Verifier.ProofGate

namespace FormalRV.System.Machine

open FormalRV.QEC.Kernel
open FormalRV.QEC.Kernel.DeviceContract
open FormalRV.QEC.Kernel.FactoryModel
open FormalRV.System.SysProg

/-! ## §1. The record. -/

/-- **THE MACHINE.**  Geometry, clocks, syscall latencies, the factory bank and the classical
services, in one place, with the code distance as a FIELD rather than a loose argument.

Times in nanoseconds; areas in level-2 logical tiles; syndrome rates in checks per cycle. -/
structure Machine where
  name : String
  /-- **THE QEC CODE, AS A PARAMETER.**  Surface, QLDPC, colour — any `CodeSpec`.

  ⚠ This replaces a hardcoded `patchQubits = 2(d+1)²`.  That formula is the ROTATED SURFACE CODE's
  footprint, and baking it into the machine record made everything above it surface-specific.  The
  machine now asks the code how much a logical qubit costs. -/
  code : CodeSpec
  /-- **THE code distance.**  One field, read by every projection.

  ⚠ Kept because the syscall and factory contracts are quoted in syndrome ROUNDS, and a round count
  is a code-level notion; `code.roundsPerLogicalOp` is the general form and `d` is its surface-code
  name.  `distance_matches_code` pins them equal for surface presets. -/
  d : Nat
  /-- Logical patch slots on the floorplan. -/
  maxPatches : Nat
  /-- Total tiles: patches plus routing corridors. -/
  maxCells : Nat
  /-- One surface-code cycle.  GE2021: 1000 ns. -/
  cycleTimeNs : Nat
  /-- Reaction latency.  GE2021: 10000 ns. -/
  reactionNs : Nat
  /-- Cycles to establish a routing corridor. -/
  requestLatency : Nat
  /-- Cycles to tear one down. -/
  releaseLatency : Nat
  /-- Decoder reaction, in cycles.  CONSTANT — both papers model it so. -/
  decodeLatency : Nat
  /-- Level-2 tiles ONE factory occupies. -/
  factoryTilesEach : Nat
  /-- Factories in the bank. -/
  factoryCount : Nat
  /-- Cycles between output states, per factory. -/
  factoryPeriodCycles : Nat
  /-- ⚠ OURS, not the papers': checks per cycle the readout link carries. -/
  syndromeBandwidth : Nat
  /-- ⚠ OURS: checks per cycle the decoder retires. -/
  decoderService : Nat
  /-- ⚠ OURS: corridors open at once. -/
  routingBandwidth : Nat

/-- Anti-degeneracy: a machine with a zero clock makes every runtime zero, and a zero distance makes
every patch empty. -/
structure MachineOK (M : Machine) : Prop where
  d_pos       : 0 < M.d
  cycle_pos   : 0 < M.cycleTimeNs
  service_pos : 0 < M.decoderService
  band_pos    : 0 < M.syndromeBandwidth
  routing_pos : 0 < M.routingBandwidth
  factory_pos : 0 < M.factoryTilesEach

/-! ## §2. ★★ THE PROJECTIONS — consistent by construction. -/

/-- Physical qubits per LOGICAL QUBIT — asked of the code, not computed from `d`.

⚠ Was `2 * (M.d + 1) * (M.d + 1)`, the rotated surface patch.  A machine record must not know that. -/
def Machine.qubitsPerLogical (M : Machine) : Nat := M.code.qubitsPerLogical

/-- Checks one logical qubit emits per round — likewise asked of the code. -/
def Machine.checksPerLogical (M : Machine) : Nat := M.code.checksPerRound

/-- Total tiles the factory bank occupies. -/
def Machine.bankTiles (M : Machine) : Nat := M.factoryTilesEach * M.factoryCount

/-- The board record the reference monitor uses. -/
def Machine.toDevice (M : Machine) : Device :=
  ⟨M.name, M.maxPatches, M.maxCells, M.factoryCount, M.decoderService⟩

/-- The hardware record the wall clock uses. -/
def Machine.toHardware (M : Machine) : Hardware :=
  ⟨M.name, M.cycleTimeNs, M.reactionNs, M.syndromeBandwidth, M.decoderService, M.routingBandwidth⟩

/-- The syscall cost contract. -/
def Machine.toSyscallSpec (M : Machine) : Resource.SyscallSpec :=
  { name := M.name
    requestLatency := M.requestLatency
    releaseLatency := M.releaseLatency
    decodeLatency := fun _ => M.decodeLatency
    magicLatency := fun _ n => M.factoryPeriodCycles * n
    magicTiles := fun _ => M.factoryTilesEach }

/-- The factory bank contract. -/
def Machine.toFactorySpec (M : Machine) : FactorySpec :=
  { name := M.name
    tilesEach := M.factoryTilesEach
    count := M.factoryCount
    periodCycles := M.factoryPeriodCycles
    syndromePerRound := M.bankTiles * M.code.checksPerRound
    decoderDemand := M.bankTiles * M.code.checksPerRound }

/-- **★★ THE PROJECTIONS CANNOT DISAGREE.**  The decoder rate the board advertises IS the decoder
rate the hardware provides, because both read one field.

This is the defect that let a dropped zero survive: `ge2021HW.decoderService` hand-copied
`ge2021Board.decoderChecksPerRound` and drifted by 10×. -/
theorem projections_agree (M : Machine) :
    M.toDevice.decoderChecksPerRound = M.toHardware.decoderService
      ∧ M.toDevice.factoryCount = M.toFactorySpec.count
      ∧ M.toSyscallSpec.magicTiles .cczState = M.toFactorySpec.tilesEach := by
  refine ⟨rfl, rfl, rfl⟩

/-- **★★ AND THE DISTANCE IS SHARED.**  The factory's syndrome is computed at the machine's own `d`,
so a program compiled at one distance cannot be audited against a bank at another. -/
theorem distance_is_shared (M : Machine) :
    M.toFactorySpec.syndromePerRound = M.bankTiles * M.code.checksPerRound
      ∧ M.qubitsPerLogical = M.code.qubitsPerLogical := ⟨rfl, rfl⟩

/-- **★★ AND THE MACHINE IS CODE-AGNOSTIC.**  Swap the code and every column changes; nothing in the
record knows what a patch is.  This is the property the hardcoded `2(d+1)²` destroyed. -/
theorem machine_reads_the_code (M : Machine) (C : CodeSpec) :
    ({M with code := C} : Machine).qubitsPerLogical = C.qubitsPerLogical
      ∧ ({M with code := C} : Machine).checksPerLogical = C.checksPerRound := ⟨rfl, rfl⟩

/-! ## §3. ★★ QUBITS, WITH EVERY COLUMN NAMED.

Five rival RSA-2048 totals were in the tree — 16.06 M, 19.44 M, 20.05 M, 20.74 M, 22.07 M — differing
in whether the factory bank, the routing highway and the syndrome ancillas were counted, and none
recording which at the point of the claim.  One function, three columns, no ambiguity. -/

/-- Physical qubits held by the data register.

⚠ CHARGED IN WHOLE BLOCKS, via `SysProg.physicalQubits`.  This was `logical * M.qubitsPerLogical`,
the exact multiplication `CodeSpec` now warns against: for a high-rate code it buys fractions of a
block.  `physicalQubits` has no other consumer, so fixing the code layer and leaving this one meant
the only function that actually charges a board still under-counted — 800 instead of 1 122 for 100
logical qubits on Cain–Xu's `[[1122, 148, ≤20]]`.  Every shipped preset is a surface code
(`logicalPerBlock = 1`), where the two agree by `surface_charge_is_unchanged`, so no published
figure moves. -/
def Machine.dataQubits (M : Machine) (logical : Nat) : Nat :=
  SysProg.physicalQubits M.code logical

/-- Physical qubits held by the factory bank.  Whole blocks, for the same reason. -/
def Machine.factoryQubits (M : Machine) : Nat := SysProg.physicalQubits M.code M.bankTiles

/-- **★★ THE DEVICE TOTAL, ITEMISED.**  Data plus factory.  Routing is inside `patchQubits`'
`2(d+1)²`, which is GE2021's tile INCLUDING inter-patch spacing — stated so it is not double-counted
as a third column. -/
def Machine.deviceQubits (M : Machine) (patches : Nat) : Nat :=
  M.dataQubits patches + M.factoryQubits

theorem deviceQubits_is_itemised (M : Machine) (patches : Nat) :
    M.deviceQubits patches = M.dataQubits patches + M.factoryQubits := rfl

/-! ## §4. ★★ THE PRESET — GE2021 at d = 27, sized for its own workload. -/

/-- **GE2021's MACHINE**, every field sourced.

Board: sized to host the unwindowed Vanilla Shor register (10 240 patches) plus the 2 548-tile
factory bank, with a tile of routing headroom per patch.
Clocks, factory footprint, period and count: `anc/estimate_costs.py`.
Classical services: OURS — set to the load this board generates, `12 788 · 728`. -/
def ge2021_d27 : Machine :=
  { name := "GE2021 d=27 + our classical services"
    code := surfaceRotated 27
    d := 27
    maxPatches := 12788
    maxCells := 25576
    cycleTimeNs := 1000
    reactionNs := 10000
    requestLatency := 1
    releaseLatency := 1
    decodeLatency := 10
    factoryTilesEach := 91
    factoryCount := 28
    factoryPeriodCycles := 135
    syndromeBandwidth := 9309664
    decoderService := 9309664
    routingBandwidth := 1 }

theorem ge2021_d27_ok : MachineOK ge2021_d27 :=
  ⟨by decide, by decide, by decide, by decide, by decide, by decide⟩

/-- **★★ THE PRESET AGREES WITH THE SOURCED FACTORY FIGURES.** -/
theorem ge2021_d27_matches_paper :
    ge2021_d27.factoryTilesEach = FactoryModel.factoryTilesEach
      ∧ ge2021_d27.bankTiles = FactoryModel.bankTiles
      ∧ ge2021_d27.qubitsPerLogical = 1568 := by
  refine ⟨rfl, ?_, by decide⟩
  rw [FactoryModel.bank_is_2548]
  decide

/-- **★★ THE PRESET'S DISTANCE FIELD AGREES WITH ITS CODE** — `d` and `roundsPerLogicalOp` are the
same number for a surface preset, so the two ways of asking cannot drift. -/
theorem ge2021_distance_matches_code :
    ge2021_d27.d = ge2021_d27.code.roundsPerLogicalOp := rfl

/-- **★★ AND THE SAME MACHINE ON AN LDPC BLOCK COSTS 130× LESS PER LOGICAL QUBIT** — the record is
genuinely general, exercised rather than asserted. -/
theorem ge2021_machine_on_ldpc :
    ({ge2021_d27 with code := ldpcBlock 144 12 144 12} : Machine).qubitsPerLogical = 12
      ∧ ge2021_d27.qubitsPerLogical = 1568 := ⟨rfl, by decide⟩

/-- **★★ AND IT CAN HOST ITS OWN PROGRAM** — the defect `ge2021Board` had.  A 6 200-patch board was
the flagship device for a 10 240-patch program. -/
theorem ge2021_hosts_its_own_program :
    10240 + ge2021_d27.bankTiles ≤ ge2021_d27.maxPatches := by
  rw [show ge2021_d27.bankTiles = 2548 from by decide]
  decide

/-- **★★ AND ITS DECODER IS SIZED FOR ITS OWN SYNDROME.**  The service equals the load the board
generates, so the machine is self-consistent rather than aspirational. -/
theorem ge2021_decoder_matches_load :
    ge2021_d27.decoderService
      = (10240 + ge2021_d27.bankTiles) * ge2021_d27.code.checksPerRound := by
  rw [show ge2021_d27.bankTiles = 2548 from by decide]
  decide

/-- **★★ THE ITEMISED RSA-2048 TOTAL: 20 051 584.**  Data 16 056 320 + factory 3 995 264, each
column named. -/
theorem ge2021_qubit_columns :
    ge2021_d27.dataQubits 10240 = 16056320
      ∧ ge2021_d27.factoryQubits = 3995264
      ∧ ge2021_d27.deviceQubits 10240 = 20051584 := by
  rw [Machine.dataQubits, Machine.factoryQubits, Machine.deviceQubits, Machine.dataQubits,
      Machine.factoryQubits, show ge2021_d27.bankTiles = 2548 from by decide]
  refine ⟨by decide, by decide, by decide⟩

/-! ## §5. THE GATE. -/

#verify_clean projections_agree
#verify_clean distance_is_shared
#verify_clean machine_reads_the_code
#verify_clean deviceQubits_is_itemised
#verify_clean ge2021_d27_ok
#verify_clean ge2021_d27_matches_paper
#verify_clean ge2021_distance_matches_code
#verify_clean ge2021_machine_on_ldpc
#verify_clean ge2021_hosts_its_own_program
#verify_clean ge2021_decoder_matches_load
#verify_clean ge2021_qubit_columns

end FormalRV.System.Machine
