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

  `scripts/checks/check_layering.py` R1 forbids `FormalRV/QEC/**` from importing `FormalRV.System.*`, and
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
  /-- One surface-code cycle.  GE2021: 1000 ns.

  ⚠⚠ STORED, BUT IT MUST EQUAL `derivedCycleNs` — a cycle is a CONSEQUENCE of the atomic latencies
  below, not an independent knob.  `cycle_is_derived` pins the two together for every preset; the
  field survives only because 40+ modules read it. -/
  cycleTimeNs : Nat
  /-- **ATOMIC HARDWARE LATENCIES, IN NANOSECONDS** — what a device datasheet actually quotes, and
  what the cycle is built from. -/
  gate1qNs : Nat := 25
  gate2qNs : Nat := 50
  measureNs : Nat := 550
  resetNs : Nat := 250
  /-- **ROUTING LATENCY — CONSTANT IN THE OPERAND COUNT.**

  ⚠⚠ THIS CONTRADICTS `Compile.routeHold d n = d + 3*n`, WHICH IS AFFINE IN THE OPERAND COUNT, and
  the contradiction is deliberate: the model is that bringing a group together costs a fixed average
  time whatever its size.  `Compile.route_hold_grows_with_arity` pins the affine form and is now a
  statement about a DIFFERENT model — reconciled where the timing is computed, not here. -/
  routeLatencyNs : Nat := 1000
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

  /-- **★★★ THE CONTROL LIMIT: how many gates the hardware can drive AT ONCE.**

  ⚠⚠ THIS IS NOT A QUBIT COUNT AND NOT A DECODER COUNT.  A device may hold ten thousand patches and
  still be able to fire only `k` gates in one instant, because the waveform generators, the AOD
  channels or the control lines are finite — the classical CONTROL PLANE is a resource in its own
  right.  Every system-layer model in this repo priced SPACE (patches) and SERVICE (decoders,
  factories) and assumed control was infinite; a schedule firing 900 CNOTs in one instant passed
  every check.

  ★ IT IS THE CONSTRAINT THAT MAKES A GREEDY SCHEDULE WAIT.  With it unbounded, maximal parallelism
  is "start everything at once" and the schedule carries no information. -/
  maxParallelGates : Nat

/-- Anti-degeneracy: a machine with a zero clock makes every runtime zero, and a zero distance makes
every patch empty. -/
structure MachineOK (M : Machine) : Prop where
  d_pos       : 0 < M.d
  cycle_pos   : 0 < M.cycleTimeNs
  service_pos : 0 < M.decoderService
  band_pos    : 0 < M.syndromeBandwidth
  routing_pos : 0 < M.routingBandwidth
  /-- ⚠ A ZERO CONTROL LIMIT ADMITS NO SCHEDULE AT ALL — not even a serial one. -/
  gates_pos   : 0 < M.maxParallelGates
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
    routingBandwidth := 1
    -- ⚠ GE2021 QUOTES NO CONTROL LIMIT.  `12788` is its own patch count — ONE GATE PER PATCH, the
    --   weakest bound that is not a fiction.  Deliberately not `0` (infeasible) and deliberately
    --   not a number chosen to make a listing pass.
    maxParallelGates := 12788 }

theorem ge2021_d27_ok : MachineOK ge2021_d27 :=
  ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩

/-! ### ★★★ THE ATOMIC HARDWARE PARAMETERS — and the CYCLE DERIVED FROM THEM.

⚠⚠⚠ **A SURFACE-CODE CYCLE IS NOT A SYSTEM PARAMETER.**  I had `cycle_ns` as a declared tunable, and
that is backwards: a cycle is one round of syndrome extraction, so its duration is a CONSEQUENCE of
how long the machine's gates, measurement and reset take.  Declaring it lets a listing assert a cycle
duration its own gate times contradict, and nothing would catch that.

★ THE DERIVATION ALREADY EXISTED IN THIS TREE AND I DELETED IT.  `System/Decoder/
SyndromeMeasurementLatency.lean` — retired earlier in this session as a SUPERSEDED module — carried

    surfaceCycleTime tGate tMeasure tReset gateLayers = gateLayers * tGate + tMeasure + tReset

with the note *"One syndrome round = `gateLayers` CNOT layers + a qubit MEASUREMENT + an ancilla
RESET"*.  That is the right formula and it is restored here, in the record the checker actually
reads, rather than in a module nothing imported.

⚠ `gateLayers = 4` IS A PROPERTY OF THE CODE, NOT OF THE MACHINE — the standard surface syndrome
round is four CNOT layers, one per corner of a weight-4 check.  It is therefore a constant here and
not a declarable knob; a code with a different check weight would need its own. -/

/-- CNOT layers in one surface-code syndrome round.  ★ Four — one per corner of a weight-4 check. -/
def surfaceGateLayers : Nat := 4

/-- **THE CYCLE, DERIVED.**  `gateLayers × t_2q + t_measure + t_reset`, in nanoseconds. -/
def Machine.derivedCycleNs (M : Machine) : Nat :=
  surfaceGateLayers * M.gate2qNs + M.measureNs + M.resetNs

/-- **★★ A SMALL `d = 3` SURFACE DEVICE — the machine the `.qec` EXERCISES target.**

⚠⚠ **ITS NUMBERS ARE NOT DERIVED FROM ANY LISTING, AND THAT IS THE ENTIRE POINT.**  The system-layer
obligation is `demand ≤ supply`; if the supply were computed from the demand the check would be an
equality by construction and would refuse nothing.  So this is a DECLARED TARGET, fixed here, and
the listings are held to it — not the other way round.

★ It is chosen round and generous, so that a listing failing to fit is a real finding rather than an
artefact of a tight preset.  `Grover` at `n=4` holds 1 297 qubits live against 4 096, and needs
1 206 888 µs against 2 000 000 — both pass with room, and `Pins` carries the boundary at which each
flips, so "passes" and "cannot fail" are distinguishable.

⚠ `routingBandwidth := 4`, not `1` as GE2021's preset has it: every extraction check opens one
corridor and the exercises route continuously.  A supply of `1` would be met only by a schedule that
never routes two checks at once — which is what the SERIAL corpus does, so the check would pass for
the wrong reason. -/
def surface_d3 : Machine :=
  { name := "surface d=3 exercise device"
    code := surfaceRotated 3
    d := 3
    maxPatches := 4096
    maxCells := 8192
    cycleTimeNs := 1000
    reactionNs := 10000
    requestLatency := 1
    releaseLatency := 1
    decodeLatency := 3
    factoryTilesEach := 91
    factoryCount := 1
    factoryPeriodCycles := 135
    syndromeBandwidth := 1024
    decoderService := 8
    routingBandwidth := 4
    -- ⚠ FOUR, SMALL ON PURPOSE.  A limit no listing can reach refuses nothing;
    --   `ParallelExtraction_d3` fires four CNOTs at once and sits exactly on it.
    maxParallelGates := 4 }

theorem surface_d3_ok : MachineOK surface_d3 :=
  ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩

/-- **★ THE SAME DEVICE WITH A FACTORY BANK** — four factories rather than one.

⚠⚠ IT EXISTS BECAUSE ONE SPEC COLUMN COULD NOT OTHERWISE BE EXERCISED.  `peak_factories` is a peak
over CONCURRENT `request_magic` windows, and on a device with a single factory no schedule can ever
peak above one — so the column would be vacuous on every listing whatever the schedule did.  A
second preset is what lets a listing draw four at once and be CHECKED for it.

★ AND IT IS A SECOND MACHINE, NOT A LOOSENED FIRST.  `surface_d3` keeps `factoryCount := 1`, so the
listings that target it are still held to one — a preset widened to accommodate a test is a preset
that stops refusing anything. -/
def surface_d3_bank : Machine :=
  { surface_d3 with name := "surface d=3 exercise device, 4-factory bank", factoryCount := 4 }

theorem surface_d3_bank_ok : MachineOK surface_d3_bank :=
  ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩

/-- **★★★ THE STORED CYCLE *IS* THE DERIVED ONE — on every preset.**

⚠⚠ THIS IS THE CHECK THAT MAKES THE ATOMIC PARAMETERS LOAD-BEARING.  Without it `cycleTimeNs` and
the gate/measure/reset latencies are two independent knobs, and a preset can quote a cycle its own
hardware contradicts — the same two-rails shape as the factory count declared twice.

★ THE DIRECTION OF FIT MATTERS.  The 1000 ns cycle is SOURCED (GE2021; `ftq_vm cycle_ns = 1000`), so
the atomic latencies are chosen CONSISTENT WITH IT — `4 × 50 + 550 + 250 = 1000` — rather than the
cycle being recomputed to match invented gate times.  ⚠ My first defaults gave 910 and would have
silently re-timed every listing by 9%. -/
theorem cycle_is_derived :
    ge2021_d27.cycleTimeNs = ge2021_d27.derivedCycleNs
      ∧ surface_d3.cycleTimeNs = surface_d3.derivedCycleNs
      ∧ surface_d3_bank.cycleTimeNs = surface_d3_bank.derivedCycleNs := by
  -- ⚠ `decide`, not `rfl`: `derivedCycleNs` multiplies through DEFAULT-VALUED record fields, which
  --   `rfl` will not unfold on its own.
  refine ⟨by decide, by decide, by decide⟩

/-- ⚠ THE TWO PRESETS DIFFER IN EXACTLY ONE FIELD, pinned — so "the bank preset" cannot quietly
become a different device in some other respect. -/
theorem surface_d3_bank_differs_only_in_factories :
    surface_d3_bank.factoryCount = 4 ∧ surface_d3.factoryCount = 1
      ∧ surface_d3_bank.maxPatches = surface_d3.maxPatches
      ∧ surface_d3_bank.decoderService = surface_d3.decoderService
      ∧ surface_d3_bank.syndromeBandwidth = surface_d3.syndromeBandwidth
      ∧ surface_d3_bank.routingBandwidth = surface_d3.routingBandwidth
      -- ★ THE CONTROL PLANE IS SHARED TOO.  A bank of four factories does not buy gate
      --   parallelism, and a reader who assumes the `_bank` preset is "surface_d3 but bigger"
      --   would price a schedule against a limit it does not have.
      ∧ surface_d3_bank.maxParallelGates = surface_d3.maxParallelGates := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- **★ THE PRESET'S DISTANCE AGREES WITH ITS CODE** — the same control `ge2021_d27` carries, so the
two ways of asking a preset for its distance cannot drift. -/
theorem surface_d3_distance_agrees :
    surface_d3.d = surface_d3.code.roundsPerLogicalOp ∧ surface_d3.code.qubitsPerBlock = 32 := by
  refine ⟨rfl, by decide⟩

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
-- ⚠⚠ THESE FIVE WERE UNGATED WHILE THE HEADER AT §0 CLAIMED "Every theorem `#verify_clean`-gated
--   in §5".  A file that says it is gated and is not is worse than one that says nothing: the
--   claim is what a reader checks INSTEAD of the list.
#verify_clean surface_d3_ok
#verify_clean surface_d3_bank_ok
#verify_clean cycle_is_derived
#verify_clean surface_d3_bank_differs_only_in_factories
#verify_clean surface_d3_distance_agrees
#verify_clean ge2021_d27_ok
#verify_clean ge2021_d27_matches_paper
#verify_clean ge2021_distance_matches_code
#verify_clean ge2021_machine_on_ldpc
#verify_clean ge2021_hosts_its_own_program
#verify_clean ge2021_decoder_matches_load
#verify_clean ge2021_qubit_columns

end FormalRV.System.Machine
