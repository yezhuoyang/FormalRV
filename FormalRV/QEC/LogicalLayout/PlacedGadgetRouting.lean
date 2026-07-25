/-
  FormalRV.QEC.LogicalLayout.PlacedGadgetRouting
  ----------------------------------------------
  **THE GADGET → HARDWARE BRIDGE — placing a routed Shor program on the actual
  d=27 surface-code board, deriving the routing, and counting the device qubits,
  scaling to the Gidney-Ekerå 20-million-qubit machine.**

  We have a routed program: a real Shor arithmetic circuit (Cuccaro adder,
  modular multiplier, modexp) lowered to PPM and routed by `progGadgets`/
  `progPlaced` to a list of VERIFIED lattice-surgery gadgets, each carrying the
  logical qubits it acts on (`PlacedGadget`).  This file places that program on
  the hardware:

    * `progMerges` — each gadget's seam pairs (a weight-k join → its `k-1` seams);
    * `progBoard` — the fixed d=27 board (`FixedBoard.place`) sized to the
      program's logical width;
    * the routing is DERIVED from the placement (`Geometry.channelVolume` /
      `routingQubits`), NOT a free oracle — real lattice-surgery routing;
    * `progDeviceQubits` — data + factory + routing via the System `deviceQubits`
      decomposition, with the magic-factory share from the program's CCZ count.

  The SAME definitions, instantiated at `6144` patches / RSA-2048 / d=27,
  reproduce the GE2021 device total `22 071 129` (`progDeviceQubits_eq_rsa2048`)
  — small board for an adder now, 20M-qubit board for 2048-bit Shor, one set of
  formulas.

  SCOPE (honest): this is placement + DERIVED routing + per-gadget verification +
  resource count.  It is NOT (and does not claim) the composed-semantic guarantee
  that the welded channels realize the program's logical map — that is the
  orthogonal, still-open flow-composition layer.  The routing here is a verified
  resource ceiling on the real architecture.

  SPLIT NOTE (2026-07, `scripts/check_layering.py` R1).  This file used to reach
  the System device constants (`deviceQubits`, `factoryQubitShare`,
  `ccz_spec_qianxu`, `rsa2048_magic_budget`) transitively through
  `DerivedRoutingBridge`, i.e. the QEC demand layer was pricing a device.  What
  stays HERE is placement + DERIVED routing + the counts that need no hardware
  (`progMerges`, `progBoard`, `progPatches`, `progCCZ`, `progDataQubits`,
  `progRoutingQubits`, `progRoutingVolume'`).  The MAGIC-FACTORY share and the
  whole-device total (`progFactoryQubits`, `progDeviceQubits`,
  `placeRoutedProgram`, `progDeviceQubits_eq_rsa2048`, `adderBoard_decomposes`)
  moved VERBATIM to `FormalRV/System/Compose/QECDeviceTotals.lean`.  No statement
  changed; the GE2021 `22 071 129` endpoint is still proven, one layer up.
-/
import FormalRV.QEC.LogicalLayout.DerivedRoutingBridge
import FormalRV.QEC.Gidney21.GadgetToLaS
import FormalRV.QEC.Gidney21.CuccaroAdderDemo

namespace FormalRV.QEC.Geometry

open FormalRV.QEC.Gidney21
open FormalRV.PPM.Prog
open FormalRV.System.RoutingResourceModel

/-! ## §1. Gadget → seam merge-pairs, and the board. -/

/-- The seam merge-pairs of one placed gadget: a weight-`k` joint measurement is
a chain of `k-1` adjacent seams `[(q₀,q₁),(q₁,q₂),…]`; weight ≤ 1 (readouts) and
single-patch gadgets contribute none.  Driven purely by `g.qubits` (the ordered
factor qubits), matching the chain-of-I-seams `mergeZ3LaS`/`mergeZ4LaS` boxes. -/
def gadgetMerges (g : PlacedGadget) : List (Nat × Nat) :=
  match g.qubits with
  | []        => []
  | [_]       => []
  | q :: rest => (q :: rest).zip rest

/-- All seam merge-pairs of a whole routed program. -/
def progMerges (prog : PPMProg) : List (Nat × Nat) :=
  (progPlaced prog).flatMap gadgetMerges

/-- Logical patches the program needs = its qubit width (an upper bound on the
distinct-qubit count; exact for the dense arithmetic lowerings). -/
def progPatches (prog : PPMProg) : Nat := PPMProg.width prog

/-- The fixed single-row d=27 board sized to the program's logical width, with
the patches placed at `(i, 0)` (`FixedBoard.place`). -/
def progBoard (prog : PPMProg) : Board :=
  { width := PPMProg.width prog, place := place }

/-! ## §2. The CCZ/Toffoli magic COUNT (the share `progPlaced` does not carry).
  A pure count over the program syntax; converting it into factory QUBITS needs
  the hardware spec, so `progFactoryQubits` lives on the supply side. -/

/-- CCZ/Toffoli magic count of one statement (`useCCZ`/`useT` produce no merge,
so they are counted here for the factory share). -/
def stmtCCZ : PPMStmt → Nat
  | .useCCZ _ _ _ => 1
  | .useT _       => 1
  | _             => 0

def progCCZ (prog : PPMProg) : Nat := (prog.map stmtCCZ).sum

/-! ## §3. The hardware-free qubit counts — data area and DERIVED routing fabric. -/

/-- Data qubits = patches × per-patch physical size. -/
def progDataQubits (perPatch : Nat) (prog : PPMProg) : Nat := progPatches prog * perPatch

/-- DERIVED routing fabric (equal-area serial highway, `FixedBoard.routingQubits`). -/
def progRoutingQubits (perPatch : Nat) (prog : PPMProg) : Nat :=
  routingQubits perPatch (progPatches prog)

-- (`progFactoryQubits` — the magic-factory share — and `progDeviceQubits` — the whole
-- device total — need the System device constants, so they live on the supply side:
-- `FormalRV/System/Compose/QECDeviceTotals.lean`.)

/-- The routing SPACE-TIME volume of the program under the board placement
(`Geometry.progRoutingVolume`). -/
def progRoutingVolume' (prog : PPMProg) (d : Nat) : Nat :=
  progRoutingVolume (progBoard prog) (progMerges prog) d

/-! ## §4. THE PLACEMENT THEOREM and the SCALE endpoint — hardware half MOVED.

  `placeRoutedProgram` (verified gadgets ∧ serial conflict-freedom ∧ the
  device-qubit decomposition) and `progDeviceQubits_eq_rsa2048` (the GE2021
  `22 071 129` endpoint) both mention the whole-DEVICE total, so they moved to
  `FormalRV/System/Compose/QECDeviceTotals.lean`.  The two purely-QEC facts they
  are built from — `progPlaced_verified` and `FixedBoard.serial_no_conflict` —
  are unchanged and still live below this line. -/

/-! ## §5. MILESTONE — a real Cuccaro adder, placed on a small board. -/

/-- The Cuccaro adder's seam merge-pairs (derived from its routed gadgets). -/
def adderMerges : List (Nat × Nat) := progMerges adderPPM

-- The concrete small-board numbers for the real adder (the device-qubit count is
-- `#eval`-ed alongside its theorem in `System/Compose/QECDeviceTotals.lean`):
#eval progPatches adderPPM                    -- logical patches (board width)
#eval adderMerges.length                      -- routing seams

/-! ## §6. TIGHTENING — the routing is GADGET-GROUNDED, per actual seam. -/

/-- On the fixed single-row board (`place i = ⟨i,0⟩`), the Manhattan separation
of two patches is just `|i − j|`. -/
theorem place_manhattan (i j : Nat) :
    manhattan (place i) (place j) = (max i j - min i j) := by
  unfold manhattan place; simp

/-- **★ THE PROGRAM'S ROUTING SPACE-TIME IS DERIVED PER GADGET-SEAM ★** — it is
exactly the sum, over every gadget's seam `(q,q')`, of the channel volume
`(|q−q'| + 2)·d` between the placed patches.  So the routing is grounded in the
ACTUAL gadget placements (a spread merge pays more, an adjacent one pays `3d`),
not a generic per-patch number. -/
theorem progRouting_per_seam (prog : PPMProg) (d : Nat) :
    progRoutingVolume' prog d
      = ((progMerges prog).map
          (fun p => (manhattan (place p.1) (place p.2) + 2) * d)).sum := by
  unfold progRoutingVolume' progRoutingVolume progBoard
  simp only [channelVolume_eq]

-- The real adder's routing space-time, derived from its actual gadget seams:
#eval progRoutingVolume' adderPPM 27

end FormalRV.QEC.Geometry
