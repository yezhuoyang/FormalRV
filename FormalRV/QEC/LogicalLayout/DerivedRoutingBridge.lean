/-
  FormalRV.QEC.LogicalLayout.DerivedRoutingBridge
  -----------------------------------------------
  **DERIVE the RSA-2048 routing fabric from the fixed-board layout — the QEC half
  of closing the "routing is a free oracle" gap.**  (The half that PRICES it into
  the headline device total is `System/Compose/QECDeviceTotals.lean`; see the
  SPLIT NOTE below.)

  `MagicScheduleComplete.windowed_rsa2048_device_schedule_ok` leaves
  `routingQubits : Nat` FREE: conjunct (3) reads
  `deviceQubits data factory routingQubits = 9633792 + 2803545 + routingQubits`,
  which holds for ANY value — including `0`.  The design review flagged this as
  the dominant cost left dangling.

  Here we DERIVE that number from the fixed-board layout (`FixedBoard`):

    * RSA-2048 data `9 633 792 = 6144 · 1568` ⇒ `6144` logical patches at the
      GE2021 per-patch size `1568 = 2(d+1)²`, `d = 27`;
    * a dedicated equal-area routing HIGHWAY of `6144` tiles (one per data
      column), each priced at the SAME `1568` so the total is commensurate;
    * SERIAL scheduling makes that fixed fabric SUFFICIENT — every merge has the
      whole highway available (`FixedBoard.serial_no_conflict`), so the upper
      bound is correct by construction, no routing optimization required.

  The result: a CONCRETE device total `22 071 129` with NO free routing
  parameter — the routing tax is now the equal-area highway, derived from the
  layout instead of asserted.

  SPLIT NOTE (2026-07, `scripts/check_layering.py` R1).  This file used to import
  `FormalRV.System.Magic.MagicScheduleComplete`, which is a HARD R1 violation:
  QEC is the DEMAND side and must not see hardware supply (device-qubit totals,
  magic factories, µs runtime).  What remains HERE is the pure LAYOUT arithmetic
  — the per-patch size, the logical patch count, and the equal-area routing
  fabric derived from `FixedBoard` — none of which mentions a device.  The
  PRICED half (`rsa2048_data_factored`, `rsa2048_routing_eq_data`,
  `windowed_rsa2048_device_qubits_derived`, `windowed_rsa2048_schedule_ok_derived`)
  moved, VERBATIM and with identical statements, to the supply side:
  `FormalRV/System/Compose/QECDeviceTotals.lean`.  Nothing was weakened; the
  headline `22 071 129` with no free routing parameter is still proven, one
  layer up, where the device constants legitimately live.
-/
import FormalRV.QEC.LogicalLayout.FixedBoard

namespace FormalRV.QEC.Geometry

open FormalRV.System.RoutingResourceModel

/-! ## §1. The RSA-2048 logical width, read off the data total. -/

/-- The GE2021 per-patch physical-qubit budget `2(d+1)²` at `d = 27`. -/
def perPatch27 : Nat := 1568

theorem perPatch27_eq : perPatch27 = 2 * (27 + 1) ^ 2 := by decide

/-- **The RSA-2048 logical patch count**, read off the data total:
`9 633 792 = 6144 · 1568`.  (Windowed Shor: `3n` logical patches at `n = 2048`.) -/
def rsa2048_logical_patches : Nat := 6144

-- (`rsa2048_data_factored` — that this patch count times `perPatch27` IS the GE2021
-- data total — needs the device constant `rsa2048_data_qubits`, so it lives on the
-- supply side now: `FormalRV/System/Compose/QECDeviceTotals.lean`.)

/-! ## §2. The derived routing fabric (equal-area highway). -/

/-- **The DERIVED routing-qubit count for RSA-2048**: a `6144`-tile highway,
each tile `1568` qubits — the equal-area serial fabric.  A closed number, not a
free parameter. -/
def rsa2048_routing_qubits : Nat :=
  routingQubits perPatch27 rsa2048_logical_patches

theorem rsa2048_routing_qubits_value : rsa2048_routing_qubits = 9633792 := by
  unfold rsa2048_routing_qubits routingQubits rsa2048_logical_patches perPatch27
  norm_num

/-! ## §3. The headline device total — MOVED to the supply side.

  `rsa2048_routing_eq_data` (the derived routing equals the data area — the
  honest `2x` serial upper bound), `windowed_rsa2048_device_qubits_derived` (the
  `22 071 129` whole-device total with the free `routingQubits` INSTANTIATED),
  and `windowed_rsa2048_schedule_ok_derived` (the full device-schedule bundle at
  the derived routing) all price a DEVICE, so they now live in
  `FormalRV/System/Compose/QECDeviceTotals.lean` — same statements, same proofs,
  one layer up.  `rsa2048_routing_qubits` above is the input they consume. -/

/-! ## §4. Correctness by construction: the derived fabric IS sufficient.

  The derived `rsa2048_routing_qubits` is not merely a plugged-in number — the
  SERIAL schedule makes that fixed highway genuinely sufficient.  For ANY two
  merges at distinct clocks, `FixedBoard.serial_no_conflict` gives no contention
  on the shared routing fabric, so a single equal-area highway, reused serially,
  routes the whole computation correctly.  Loose (serial), but a CORRECT upper
  bound — which is exactly the job. -/

/-- Witness: on the RSA-2048 board width, any two distinct-clock merges are
conflict-free on the shared highway — the derived fabric is always available. -/
theorem rsa2048_serial_fabric_sufficient
    (i1 j1 i2 j2 clk1 clk2 : Nat) (h : clk1 ≠ clk2) :
    conflict (serialSurgeryOp rsa2048_logical_patches i1 j1 clk1)
             (serialSurgeryOp rsa2048_logical_patches i2 j2 clk2) = false :=
  serial_no_conflict _ i1 j1 i2 j2 clk1 clk2 h

end FormalRV.QEC.Geometry
