import FormalRV.QEC.Kernel.FactoryModel
import FormalRV.System.SysProg
import FormalRV.Verifier.ProofGate

/-!
# One machine record for the system layer

This module defines `Machine`, one record for the whole machine, with the well-formedness predicate
`MachineOK`. Its projections to the device, hardware, syscall and factory views (`Machine.toDevice`,
`Machine.toHardware`, `Machine.toSyscallSpec`, `Machine.toFactorySpec`) agree by construction
(`projections_agree`), and its qubit count is itemised by column (`deviceQubits_is_itemised`). The
presets are `ge2021_d27`, GE2021 at distance 27 sized for its own workload, and the small
`surface_d3` and `surface_d3_bank`, with the cycle time derived from atomic hardware parameters
(`cycle_is_derived`).

## Placement

The record lives in `FormalRV/System/`, above the QEC kernel, because
rule R1 of `compiler/tools/import_rules.ml` forbids `FormalRV/QEC/**` from importing
`FormalRV.System.*`. The kernel `FormalRV/QEC/Kernel/` holds the program (parametric syntax,
compiler, resource walks, disciplines) and stays machine-agnostic; `FormalRV/System/` holds the
machine (geometry, clocks, services, factory bank, feasibility) and imports the kernel.

## Design

The projections read the QEC code from the field `code` and take no code parameter as an argument.
The device and hardware views are projections of one record, so the decoder rate the device
advertises is the one the hardware provides (`projections_agree`), and the factory count is one
field that `Machine.toDevice` carries. A preset is sized from the workload it is for:
`ge2021_hosts_its_own_program` checks that `ge2021_d27` hosts the 10,240-patch program priced on it
together with its factory bank. Every theorem is `#verify_clean`-gated in §5.
-/

namespace FormalRV.System.Machine

open FormalRV.QEC.Kernel
open FormalRV.QEC.Kernel.DeviceContract
open FormalRV.QEC.Kernel.FactoryModel
open FormalRV.System.SysProg

/-! ## §1. The record. -/

/-- **The machine.**  Geometry, clocks, syscall latencies, the factory bank and the classical
services, in one place, with the code distance as a field rather than a loose argument.

Times in nanoseconds; areas in level-2 logical tiles; syndrome rates in checks per cycle. -/
structure Machine where
  name : String
  /-- **The QEC code, as a parameter.**  Surface, QLDPC, colour — any `CodeSpec`.

  The code says how many physical qubits a logical qubit costs. For the rotated surface code this is
  `2(d+1)²`. -/
  code : CodeSpec
  /-- The code distance. The projections below do not read this field: they read `code`, whose
  `roundsPerLogicalOp` is the general form of the distance. `ge2021_distance_matches_code` shows
  that the two agree for the GE2021 preset. -/
  d : Nat
  /-- Logical patch slots on the floorplan. -/
  maxPatches : Nat
  /-- Total tiles: patches plus routing corridors. -/
  maxCells : Nat
  /-- One surface-code cycle.  GE2021: 1000 ns.

  It must equal `derivedCycleNs`, which is computed from the atomic latencies below.
  `cycle_is_derived` shows this for the three presets. -/
  cycleTimeNs : Nat
  /-- **Atomic hardware latencies, in nanoseconds** — what a device datasheet actually quotes, and
  what the cycle is built from. -/
  gate1qNs : Nat := 25
  gate2qNs : Nat := 50
  measureNs : Nat := 550
  resetNs : Nat := 250
  /-- **Routing latency — constant in the operand count.**

  Bringing a group of qubits together costs a fixed average time in this model, whatever the size of
  the group. `Compile.routeHold d n = d + 3*n` belongs to a different model, in which the cost grows
  with the number of qubits. -/
  routeLatencyNs : Nat := 1000
  /-- Reaction latency.  GE2021: 10000 ns. -/
  reactionNs : Nat
  /-- Cycles to establish a routing corridor. -/
  requestLatency : Nat
  /-- Cycles to tear one down. -/
  releaseLatency : Nat
  /-- Decoder reaction, in cycles.  Constant — both papers model it so. -/
  decodeLatency : Nat
  /-- Level-2 tiles one factory occupies. -/
  factoryTilesEach : Nat
  /-- Factories in the bank. -/
  factoryCount : Nat
  /-- Cycles between output states, per factory. -/
  factoryPeriodCycles : Nat
  /-- An assumption of this model, not from a paper: checks per cycle the readout link carries. -/
  syndromeBandwidth : Nat
  /-- An assumption of this model: checks per cycle the decoder processes. -/
  decoderService : Nat
  /-- An assumption of this model: routing corridors open at once. -/
  routingBandwidth : Nat

  /-- **The control limit: how many gates the hardware can drive at once.**

  A device may hold ten thousand patches and still drive only `k` gates at one instant, because
  waveform generators, AOD channels or control lines are finite.

  This limit makes a greedy schedule wait. -/
  maxParallelGates : Nat

/-- Anti-degeneracy: a machine with a zero clock makes every runtime zero, and a zero distance makes
every patch empty. -/
structure MachineOK (M : Machine) : Prop where
  d_pos       : 0 < M.d
  cycle_pos   : 0 < M.cycleTimeNs
  service_pos : 0 < M.decoderService
  band_pos    : 0 < M.syndromeBandwidth
  routing_pos : 0 < M.routingBandwidth
  /-- A zero control limit admits no schedule at all — not even a serial one. -/
  gates_pos   : 0 < M.maxParallelGates
  factory_pos : 0 < M.factoryTilesEach

/-! ## §2. The projections — consistent by construction. -/

/-- Physical qubits per logical qubit — asked of the code, not computed from `d`. -/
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

/-- **The projections cannot disagree.**  The decoder rate the board advertises is the decoder
rate the hardware provides, because both read one field. -/
theorem projections_agree (M : Machine) :
    M.toDevice.decoderChecksPerRound = M.toHardware.decoderService
      ∧ M.toDevice.factoryCount = M.toFactorySpec.count
      ∧ M.toSyscallSpec.magicTiles .cczState = M.toFactorySpec.tilesEach := by
  refine ⟨rfl, rfl, rfl⟩

/-- The syndrome of the factory bank and the cost of a logical qubit are read from the code of the
machine. -/
theorem distance_is_shared (M : Machine) :
    M.toFactorySpec.syndromePerRound = M.bankTiles * M.code.checksPerRound
      ∧ M.qubitsPerLogical = M.code.qubitsPerLogical := ⟨rfl, rfl⟩

/-- **And the machine is code-agnostic.**  Swap the code and every column changes; nothing in the
record depends on a particular code. -/
theorem machine_reads_the_code (M : Machine) (C : CodeSpec) :
    ({M with code := C} : Machine).qubitsPerLogical = C.qubitsPerLogical
      ∧ ({M with code := C} : Machine).checksPerLogical = C.checksPerRound := ⟨rfl, rfl⟩

/-! ## §3. Qubits, with every column named.

The device total is the sum of a data column and a factory column, so a figure can say which of them
it includes. -/

/-- Physical qubits held by the data register.

Charged in whole blocks, via `SysProg.physicalQubits`. For a code with `logicalPerBlock = 1`, as in
every preset here, this equals `logical * M.qubitsPerLogical`. -/
def Machine.dataQubits (M : Machine) (logical : Nat) : Nat :=
  SysProg.physicalQubits M.code logical

/-- Physical qubits held by the factory bank.  Whole blocks, for the same reason. -/
def Machine.factoryQubits (M : Machine) : Nat := SysProg.physicalQubits M.code M.bankTiles

/-- **The device total, itemised.**  Data plus factory.  Routing is not a separate column: the
GE2021 tile of `2(d+1)²` qubits includes the spacing between patches. -/
def Machine.deviceQubits (M : Machine) (patches : Nat) : Nat :=
  M.dataQubits patches + M.factoryQubits

theorem deviceQubits_is_itemised (M : Machine) (patches : Nat) :
    M.deviceQubits patches = M.dataQubits patches + M.factoryQubits := rfl

/-! ## §4. The preset — GE2021 at d = 27, sized for its own workload. -/

/-- **GE2021's machine**, every field sourced.

Board: sized to host the unwindowed textbook Shor register (10 240 patches) plus the 2 548-tile
factory bank, with a tile of routing headroom per patch.
Clocks, factory footprint, period and count: `anc/estimate_costs.py`.
Classical services are an assumption of this model, set to the load of this board, `12 788 ·
728`. -/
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
    -- GE2021 states no control limit. `12788` is the patch count of the board, which allows one
    -- gate per patch.
    maxParallelGates := 12788 }

theorem ge2021_d27_ok : MachineOK ge2021_d27 :=
  ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩

/-! ### The surface-code cycle, derived from the atomic hardware parameters.

A cycle is one round of syndrome extraction: `surfaceGateLayers` layers of CNOTs, a measurement and
an ancilla reset. Its duration is

    surfaceGateLayers * gate2qNs + measureNs + resetNs

`surfaceGateLayers = 4` belongs to the code and not to the machine: the standard surface-code round
has four CNOT layers, one per corner of a weight-4 check. A code with another check weight needs its
own number. -/

/-- CNOT layers in one surface-code syndrome round.  Four — one per corner of a weight-4 check. -/
def surfaceGateLayers : Nat := 4

/-- The duration of one surface-code cycle in nanoseconds, from the gate, measurement and reset
latencies. -/
def Machine.derivedCycleNs (M : Machine) : Nat :=
  surfaceGateLayers * M.gate2qNs + M.measureNs + M.resetNs

/-- **A small `d = 3` surface device — the machine the `.qec` exercises target.**

Its numbers are chosen independently of any listing. If the supply were computed from the demand of
a listing, the check `demand ≤ supply` could not fail.

`routingBandwidth` is `4`, so that several extraction checks can route at once. In the GE2021 preset
it is `1`. -/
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
    -- Small, so that a parallel listing can reach the limit.
    maxParallelGates := 4 }

theorem surface_d3_ok : MachineOK surface_d3 :=
  ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩

/-- **The same device with a factory bank** — four factories rather than one.

`peak_factories` counts the `request_magic` windows open at once. On a device with one factory a
schedule that fits never exceeds one, so this preset is needed to check a listing that draws four
states at once. -/

def surface_d3_bank : Machine :=
  { surface_d3 with name := "surface d=3 exercise device, 4-factory bank", factoryCount := 4 }

theorem surface_d3_bank_ok : MachineOK surface_d3_bank :=
  ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩

/-- The stored cycle equals the derived one for the three presets.

The cycle of 1000 ns is from GE2021. The gate, measurement and reset latencies are chosen to agree
with it: `4 × 50 + 550 + 250 = 1000`. -/
theorem cycle_is_derived :
    ge2021_d27.cycleTimeNs = ge2021_d27.derivedCycleNs
      ∧ surface_d3.cycleTimeNs = surface_d3.derivedCycleNs
      ∧ surface_d3_bank.cycleTimeNs = surface_d3_bank.derivedCycleNs := by
  -- `rfl` does not unfold the default values of the record fields, so `decide` is used.
  refine ⟨by decide, by decide, by decide⟩

/-- The two presets have 4 factories and 1 factory, and they agree on patches, decoder service,
bandwidths and the gate limit. -/
theorem surface_d3_bank_differs_only_in_factories :
    surface_d3_bank.factoryCount = 4 ∧ surface_d3.factoryCount = 1
      ∧ surface_d3_bank.maxPatches = surface_d3.maxPatches
      ∧ surface_d3_bank.decoderService = surface_d3.decoderService
      ∧ surface_d3_bank.syndromeBandwidth = surface_d3.syndromeBandwidth
      ∧ surface_d3_bank.routingBandwidth = surface_d3.routingBandwidth
      -- More factories do not raise the limit on parallel gates.
      ∧ surface_d3_bank.maxParallelGates = surface_d3.maxParallelGates := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- The distance of the preset equals the rounds per logical operation of its code, and one patch
costs 32 qubits. -/
theorem surface_d3_distance_agrees :
    surface_d3.d = surface_d3.code.roundsPerLogicalOp ∧ surface_d3.code.qubitsPerBlock = 32 := by
  refine ⟨rfl, by decide⟩

/-- **The preset agrees with the sourced factory figures.** -/
theorem ge2021_d27_matches_paper :
    ge2021_d27.factoryTilesEach = FactoryModel.factoryTilesEach
      ∧ ge2021_d27.bankTiles = FactoryModel.bankTiles
      ∧ ge2021_d27.qubitsPerLogical = 1568 := by
  refine ⟨rfl, ?_, by decide⟩
  rw [FactoryModel.bank_is_2548]
  decide

/-- **The preset's distance field agrees with its code** — `d` and `roundsPerLogicalOp` are the same
number for this preset. -/
theorem ge2021_distance_matches_code :
    ge2021_d27.d = ge2021_d27.code.roundsPerLogicalOp := rfl

/-- With the `[[144, 12]]` block code the same machine costs 12 physical qubits per logical qubit,
and with the surface code 1568. -/
theorem ge2021_machine_on_ldpc :
    ({ge2021_d27 with code := ldpcBlock 144 12 144 12} : Machine).qubitsPerLogical = 12
      ∧ ge2021_d27.qubitsPerLogical = 1568 := ⟨rfl, by decide⟩

/-- The board of the preset holds the 10 240-patch program and the factory bank. -/
theorem ge2021_hosts_its_own_program :
    10240 + ge2021_d27.bankTiles ≤ ge2021_d27.maxPatches := by
  rw [show ge2021_d27.bankTiles = 2548 from by decide]
  decide

/-- The decoder service of the preset equals the number of checks per round of the 10 240 data
patches and the factory bank. -/
theorem ge2021_decoder_matches_load :
    ge2021_d27.decoderService
      = (10240 + ge2021_d27.bankTiles) * ge2021_d27.code.checksPerRound := by
  rw [show ge2021_d27.bankTiles = 2548 from by decide]
  decide

/-- **The itemised RSA-2048 total: 20 051 584.**  Data 16 056 320 + factory 3 995 264, each
column named. -/
theorem ge2021_qubit_columns :
    ge2021_d27.dataQubits 10240 = 16056320
      ∧ ge2021_d27.factoryQubits = 3995264
      ∧ ge2021_d27.deviceQubits 10240 = 20051584 := by
  rw [Machine.dataQubits, Machine.factoryQubits, Machine.deviceQubits, Machine.dataQubits,
      Machine.factoryQubits, show ge2021_d27.bankTiles = 2548 from by decide]
  refine ⟨by decide, by decide, by decide⟩

/-! ## §5. The gate. -/

#verify_clean projections_agree
#verify_clean distance_is_shared
#verify_clean machine_reads_the_code
#verify_clean deviceQubits_is_itemised
-- The presets.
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
