/-
  FormalRV.System.Compose.QECDeviceTotals
  ---------------------------------------
  **The PRICED half of the QEC board layer: turning a placed, routed logical
  program into a whole-DEVICE qubit total — data + magic factory + derived
  routing — and reproducing the GE2021 `22 071 129`.**

  ## Why this file exists (layering)

  `scripts/check_layering.py` R1 says: QEC is the DEMAND side (a syntactic object
  over virtual qubits, logical-cycle time only) and may not import
  `FormalRV.System.*`; hardware mapping, wallclock and system calls are the
  SUPPLY side.  Three QEC files were violating that by pricing a device in place:

    * `QEC/LogicalLayout/DerivedRoutingBridge.lean` — imported
      `System.Magic.MagicScheduleComplete` directly (the hard R1 edge);
    * `QEC/LogicalLayout/PlacedGadgetRouting.lean` — used `deviceQubits`,
      `factoryQubitShare`, `ccz_spec_qianxu`, `rsa2048_magic_budget` through it;
    * `QEC/LogicalLayout/Threader.lean` §3 — reserved factory COLUMNS from the
      same device accounting.

  System legitimately composes QEC demand with hardware, so the priced
  declarations were moved HERE, verbatim.  **No statement was weakened and no
  proof was changed**: the definitions are the same definitions, the theorems are
  the same theorems (`placeRoutedProgram`, `progDeviceQubits_eq_rsa2048`,
  `windowed_rsa2048_device_qubits_derived`, `windowed_rsa2048_schedule_ok_derived`,
  …), and the endpoint is still the concrete `22 071 129` with NO free
  `routingQubits` parameter.  What changed is only which side of the boundary
  they sit on.

  The purely-geometric inputs they consume stay in QEC and are imported:
  `perPatch27`, `rsa2048_logical_patches`, `rsa2048_routing_qubits` (the
  equal-area highway derived from `FixedBoard`), `progPatches`, `progCCZ`,
  `progDataQubits`, `progRoutingQubits`, `progPlaced_verified`,
  `serial_no_conflict`.

  NAMESPACE NOTE: unlike the QEC-side files, these declarations are re-homed into
  `FormalRV.System.QECDeviceTotals` rather than keeping `FormalRV.QEC.Geometry` /
  `FormalRV.QEC.Threader`.  Nothing outside the moved block referenced them (they
  were leaves), so this costs no churn and keeps the namespace honest about which
  layer prices a device.
-/
import FormalRV.QEC.LogicalLayout.Threader
import FormalRV.System.Magic.MagicScheduleComplete

namespace FormalRV.System.QECDeviceTotals

open FormalRV.QEC.Gidney21
open FormalRV.PPM.Prog
open FormalRV.QEC.Geometry
open FormalRV.System.MagicScheduleComplete
open FormalRV.System.MagicStateReadiness
open FormalRV.System.Architecture
open FormalRV.System.RoutingResourceModel

/-! ## §1. The RSA-2048 logical width, read off the data total. -/

/-- The data total IS `#patches · perPatch` — the width is honestly recovered.
(Was `QEC.Geometry.rsa2048_data_factored`.) -/
theorem rsa2048_data_factored :
    rsa2048_data_qubits = rsa2048_logical_patches * perPatch27 := by
  unfold rsa2048_data_qubits rsa2048_logical_patches perPatch27; norm_num

/-- **The derived routing equals the data area** — a dedicated equal-area
highway, the honest `2x` serial upper bound (not `0`, not an oracle). -/
theorem rsa2048_routing_eq_data :
    rsa2048_routing_qubits = rsa2048_data_qubits := by
  rw [rsa2048_routing_qubits_value, rsa2048_data_qubits]

/-! ## §2. The headline device total, with routing DERIVED (no free oracle). -/

/-- **★ RSA-2048 whole-device qubit total with DERIVED routing ★.**  The free
`routingQubits` of `windowed_rsa2048_device_schedule_ok` is INSTANTIATED with
the fixed-board derived value: data + factory + equal-area highway =
`9 633 792 + 2 803 545 + 9 633 792 = 22 071 129`.  No free parameter remains —
the routing tax is pinned to the layout. -/
theorem windowed_rsa2048_device_qubits_derived :
    deviceQubits rsa2048_data_qubits rsa2048_factory_qubits rsa2048_routing_qubits
      = 22071129 := by
  rw [rsa2048_routing_qubits_value, deviceQubits, rsa2048_data_qubits,
      rsa2048_factory_qubits_value]

/-- **The full device-schedule bundle holds at the DERIVED routing.**  Reusing
the System theorem with `routingQubits := rsa2048_routing_qubits`: the waiting
schedule respects readiness, the runtime is magic-limited, AND the device
budget is `data + factory + derived-routing` — now a fixed number. -/
theorem windowed_rsa2048_schedule_ok_derived (logicalDepthUs : Nat)
    (h_magic_limited :
      logicalDepthUs ≤ deliveryLatency ccz_spec_qianxu 15
        + magicSupplyTimeUs rsa2048_magic_budget 1 ccz_spec_qianxu) :
    respectsReadiness (waitingSchedule rsa2048_factories ccz_spec_qianxu 15)
        rsa2048_magic_budget rsa2048_factories ccz_spec_qianxu 15 = true
    ∧ circuitRuntimeUs logicalDepthUs rsa2048_magic_budget 1 ccz_spec_qianxu 15
        = deliveryLatency ccz_spec_qianxu 15
          + magicSupplyTimeUs rsa2048_magic_budget 1 ccz_spec_qianxu
    ∧ deviceQubits rsa2048_data_qubits rsa2048_factory_qubits rsa2048_routing_qubits
        = 22071129 :=
  ⟨(windowed_rsa2048_device_schedule_ok rsa2048_routing_qubits logicalDepthUs
      h_magic_limited).1,
   (windowed_rsa2048_device_schedule_ok rsa2048_routing_qubits logicalDepthUs
      h_magic_limited).2.1,
   windowed_rsa2048_device_qubits_derived⟩

/-! ## §3. The per-program device-qubit count — data + factory + DERIVED routing. -/

/-- Magic-factory qubits from the program's CCZ count (8-hour budget, CCZ spec). -/
def progFactoryQubits (prog : PPMProg) : Nat :=
  factoryQubitShare (progCCZ prog) 28800000000 ccz_spec_qianxu

/-- **★ The whole device-qubit count for a routed program — NO free oracle ★** —
data + factory + DERIVED routing, via the System `deviceQubits` decomposition. -/
def progDeviceQubits (perPatch : Nat) (prog : PPMProg) : Nat :=
  deviceQubits (progDataQubits perPatch prog) (progFactoryQubits prog)
               (progRoutingQubits perPatch prog)

/-! ## §4. THE PLACEMENT THEOREM and the SCALE endpoint. -/

/-- **★ A ROUTED SHOR PROGRAM, PLACED ON THE HARDWARE ★.**  Simultaneously:
(a) every emitted gadget is verified lattice surgery; (b) the serial schedule is
conflict-free BY CONSTRUCTION (distinct clocks never overlap, so the derived
routing fabric is always available); (c) the device-qubit count decomposes
EXACTLY as data + factory + derived-routing.  Real placement, real (derived)
routing, real resource count — no free parameter. -/
theorem placeRoutedProgram (perPatch : Nat) (prog : PPMProg) :
    (∀ g ∈ progPlaced prog, ScheduleImplementsSpec (gadgetFor g.kind) = true)
    ∧ (∀ W i1 j1 i2 j2 c1 c2 : Nat, c1 ≠ c2 →
         conflict (serialSurgeryOp W i1 j1 c1) (serialSurgeryOp W i2 j2 c2) = false)
    ∧ progDeviceQubits perPatch prog
        = progDataQubits perPatch prog + progFactoryQubits prog
          + progRoutingQubits perPatch prog :=
  ⟨progPlaced_verified prog,
   fun W i1 j1 i2 j2 c1 c2 h => serial_no_conflict W i1 j1 i2 j2 c1 c2 h,
   rfl⟩

/-- **★ THE SAME FORMULAS REPRODUCE THE GE2021 20M-QUBIT TOTAL ★.**  Any routed
program at the RSA-2048 logical width (`6144` patches) and magic budget
(`rsa2048_magic_budget` Toffolis), priced at the d=27 per-patch size (`1568`),
has device-qubit count exactly `22 071 129` — the Gidney-Ekerå number — via the
SAME `progDeviceQubits` definition used on a small adder.  The two scale
hypotheses are the interface to the windowed-Shor sizing. -/
theorem progDeviceQubits_eq_rsa2048 (prog : PPMProg)
    (hp : progPatches prog = 6144) (hk : progCCZ prog = rsa2048_magic_budget) :
    progDeviceQubits perPatch27 prog = 22071129 := by
  unfold progDeviceQubits progDataQubits progRoutingQubits progFactoryQubits
  rw [hp, hk]
  decide

/-! ## §5. MILESTONE — a real Cuccaro adder, placed on a small board. -/

/-- **★ THE CUCCARO ADDER, PLACED AND COUNTED ★** — the real lowered adder's
device-qubit count decomposes exactly as data + factory + derived routing on the
fixed d=27 board.  (Per-gadget verified + serial-conflict-free come from
`placeRoutedProgram`.)  Real arithmetic → placed → derived-routed → counted. -/
theorem adderBoard_decomposes :
    progDeviceQubits perPatch27 adderPPM
      = progDataQubits perPatch27 adderPPM + progFactoryQubits adderPPM
        + progRoutingQubits perPatch27 adderPPM := rfl

-- The concrete small-board number for the real adder:
#eval progDeviceQubits perPatch27 adderPPM    -- device-qubit count on the d=27 board

/-! ## §6. T-FACTORY RESERVATION — the GE2021 method, wired in.

  The magic-state factories are sized by the EXISTING GE2021 accounting
  (`progFactoryQubits` = `factoryQubitShare (progCCZ …) 8h ccz_spec_qianxu`).  We
  reserve a contiguous block of FACTORY COLUMNS to the right of the data block:
  `factoryColumns = ⌈factoryQubits / perPatch⌉`.  These are PHYSICAL-only — they
  carry no logical worldline, so they do NOT enter the chain's logical width `W`
  (kept strictly separate, per the chainOK footprint constraint).  The full
  device-qubit count is the already-verified `progDeviceQubits` (data + factory +
  routing); the board is partitioned data `[0, dataCols)` ∥ factory
  `[dataCols, dataCols+factoryColumns)`.  (Was `QEC.Threader` §3.) -/

/-- Reserved factory columns = ⌈factory qubits / per-patch size⌉ (GE2021). -/
def factoryColumns (prog : PPMProg) : Nat :=
  (progFactoryQubits prog + perPatch27 - 1) / perPatch27

/-- The physical board column count: data patches + reserved factory columns.
(The routing highway is the separate `y=1` row, already accounted by
`progRoutingQubits`.) -/
def boardCols (prog : PPMProg) : Nat := progPatches prog + factoryColumns prog

/-- The factory region starts exactly where the data block ends — disjoint by
construction. -/
theorem factory_region_after_data (prog : PPMProg) :
    progPatches prog ≤ boardCols prog := Nat.le_add_right _ _

/-- The full device-qubit count is the verified GE2021 total (data + factory +
routing) — the threader RESERVES the factory via this same accounting, it does
not re-derive it. -/
theorem threader_device_count (prog : PPMProg) :
    progDeviceQubits perPatch27 prog
      = progDataQubits perPatch27 prog + progFactoryQubits prog
        + progRoutingQubits perPatch27 prog := rfl

-- Factory reservation on the real adder:
#eval factoryColumns adderPPM                 -- reserved factory columns
#eval boardCols adderPPM                       -- data + factory columns

end FormalRV.System.QECDeviceTotals
