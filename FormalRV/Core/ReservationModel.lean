/-
  FormalRV.Core.ReservationModel — the ARCHITECTURE-AGNOSTIC core of routing &
  scheduling as physical-resource RESERVATION.

  ## Why this is a `Core` leaf and not a `System` module

  This is the SHARED primitive used by BOTH sides of the fault-tolerant stack:

    * the DEMAND side (`FormalRV/QEC/LogicalLayout/Geometry.lean` and friends)
      places logical patches on a board and needs the conflict algebra to derive
      routing contention from the placement;
    * the SUPPLY side (`FormalRV/System/DeviceLane/*`) instantiates it with
      concrete hardware lanes.

  Everything here is Nat/List only, with ZERO imports, and mentions NONE of the
  supply-side concepts the QEC/System boundary exists to keep apart: no
  wallclock (µs), no `SysCall`, no device-qubit totals, no magic factories.
  `begin_t`/`dur_t` are abstract clock ticks — the "logical-cycle time only"
  that the QEC demand layer is allowed to talk about.  It therefore sits in
  `FormalRV/Core/` (the "shared primitives, Lean 4 core only" layer), which lets
  `scripts/check_layering.py` R1 (QEC must not import `FormalRV.System.*`) hold
  with NO exception list.

  The genuinely architecture-specific material — movement/transit corridors, the
  magic-readiness wait law, and the physical-mobility distinction between
  neutral-atom transport and surface-code lattice surgery (hardware slots /
  `Placement`) — stays in `FormalRV/System/DeviceLane/RoutingResourceModel.lean`,
  which imports this file and re-exports it.

  NAMESPACE NOTE: declarations deliberately stay in
  `namespace FormalRV.System.RoutingResourceModel` so that every fully-qualified
  name is preserved across the split and no consumer had to change.  (Same
  convention as `System/Core/CodedLayout.lean` and
  `System/Core/ScheduleCombinators.lean`, whose namespaces also differ from their
  paths.)

  ## The general concept (learned from, but not specific to, Litinski 1808.02892)

  We deliberately do NOT introduce `Tile`, patch geometry, or any surface-code-specific type.
  Instead we extract the GENERAL lesson that every fault-tolerant architecture shares:

    * A logical operation RESERVES a footprint of physical RESOURCES — its `operands` plus a
      `routing` region used to connect/mediate them — for a time window.
    * ROUTING IS A RESERVATION, not a free side-effect: the routing region occupies real
      resources for the operation's duration.
    * Two operations CONFLICT iff they overlap in time AND their reserved footprints share a
      resource.  (Surface code: ancilla-tile PATHS overlap.  Neutral atom: transit CORRIDORS
      overlap.  Same rule.)
    * `routingQubits` is a general cost primitive — the SIZE of the reserved routing list, the
      same list the exclusivity check reads (with a duplicates caveat; see §3).
-/

namespace FormalRV.System.RoutingResourceModel

/-! ## §1. Abstract resources and reserved operations. -/

/-- An abstract physical resource unit: a qubit, a site, a tile-qubit — the granularity is the
    architecture's choice; the laws below are agnostic to it. -/
abbrev Resource := Nat

/-- A scheduled operation reserves a footprint of resources — `operands` (the data resources it
    acts on) plus `routing` (the region reserved to connect/mediate them) — during the window
    `[begin_t, begin_t + dur_t)`. -/
structure ResOp where
  operands : List Resource
  routing  : List Resource
  begin_t  : Nat
  dur_t    : Nat
  deriving Repr

/-- The full reserved footprint: operands together with the routing region. -/
def ResOp.footprint (op : ResOp) : List Resource := op.operands ++ op.routing

/-- **`routingQubits`** — the general routing cost = the length of the routing list (duplicates
    counted; see the limitation noted at `routingQubits_is_reserved`). -/
def ResOp.routingQubits (op : ResOp) : Nat := op.routing.length

/-! ## §2. The general conflict / exclusivity rule. -/

/-- Two operations overlap in time iff their windows intersect. -/
def timeOverlap (a b : ResOp) : Bool :=
  decide (a.begin_t < b.begin_t + b.dur_t) && decide (b.begin_t < a.begin_t + a.dur_t)

/-- Two resource lists share a unit. -/
def overlap (s t : List Resource) : Bool := s.any (fun r => t.contains r)

/-- **General conflict.**  Two operations conflict iff they overlap in time AND their reserved
    footprints (operands + routing) share a resource.  This one rule subsumes surface-code
    ancilla-path overlap and neutral-atom corridor overlap. -/
def conflict (a b : ResOp) : Bool := timeOverlap a b && overlap a.footprint b.footprint

/-- A schedule is VALID iff no two distinct operations conflict (footprint-exclusivity). -/
def scheduleValid (ops : List ResOp) : Bool :=
  let n := ops.length
  (List.range n).all (fun i => (List.range n).all (fun j =>
    if decide (i < j) then
      match ops[i]?, ops[j]? with
      | some a, some b => ! conflict a b
      | _, _ => true
    else true))

/-- Disjoint-in-time operations never conflict — you can always serialize (wait). -/
theorem no_conflict_if_disjoint_time (a b : ResOp) (h : timeOverlap a b = false) :
    conflict a b = false := by
  unfold conflict; rw [h]; rfl

/-- Footprint-disjoint operations never conflict — they run in parallel in different regions. -/
theorem no_conflict_if_disjoint_footprint (a b : ResOp)
    (h : overlap a.footprint b.footprint = false) : conflict a b = false := by
  unfold conflict; rw [h, Bool.and_false]

/-! ## §3. `routingQubits` counts the reserved routing list. -/

/-- Length accounting: `footprint.length = operands.length + routingQubits` (this is just
    `List.length_append`).  LIMITATION: footprints are LISTS with duplicates allowed, so an op can
    inflate `routingQubits` (e.g. one resource id repeated 100 times reports cost 100) while the
    exclusivity check (`overlap`) sees only that single resource.  The count is tied to the
    reserved list, not to the number of DISTINCT resources reserved. -/
theorem routingQubits_is_reserved (op : ResOp) :
    op.footprint.length = op.operands.length + op.routingQubits := by
  unfold ResOp.footprint ResOp.routingQubits; rw [List.length_append]

/-! ## §4. Subsumption of the old operand-only exclusivity. -/

/-- With no routing reservation (`routing = []`), conflict reduces to OPERAND overlap — exactly the
    old `exclusivity_ok`/`syscall_acts_on` behaviour (which named only operands).  So the general
    model agrees with the old one when routing is empty and catches MORE conflicts when routing is
    present.  This is the precise sense in which the general model REFINES the existing one. -/
theorem conflict_no_routing (a b : ResOp) (ha : a.routing = []) (hb : b.routing = []) :
    conflict a b = (timeOverlap a b && overlap a.operands b.operands) := by
  unfold conflict ResOp.footprint
  rw [ha, hb, List.append_nil, List.append_nil]

/-! ## §5. Consistency with Litinski surface-code lattice surgery. -/

/-- A surface-code lattice-surgery Pauli-product measurement, AS AN INSTANCE of the general model:
    `operands` = the operand patch resources, `routing` = the ANCILLA-PATH resources it occupies
    for 1 clock.  No surface-code-specific type — resources are abstract ids; the ancilla path is
    just the list of resources the surgery reserves. -/
def latticeSurgeryOp (patch ancillaPath : List Resource) (clk : Nat) : ResOp :=
  { operands := patch, routing := ancillaPath, begin_t := clk, dur_t := 1 }

/-- **★ Consistency with the paper ★.**  For two simultaneous lattice-surgery PPMs, the general
    `conflict` is EXACTLY "their footprints (operand patches + ancilla paths) overlap" — i.e.
    Litinski's rule that two PPMs conflict iff their ancilla paths overlap (parallelproducts.tex
    §parallel products).  The general model thus faithfully captures surface-code surgery
    scheduling, with NO tile/patch type. -/
theorem litinski_simultaneous_conflict (patch1 path1 patch2 path2 : List Resource) (clk : Nat) :
    conflict (latticeSurgeryOp patch1 path1 clk) (latticeSurgeryOp patch2 path2 clk)
      = overlap (patch1 ++ path1) (patch2 ++ path2) := by
  unfold conflict latticeSurgeryOp timeOverlap ResOp.footprint
  have h : clk < clk + 1 := Nat.lt_succ_self clk
  simp [h]

/-- By construction (`rfl`): `latticeSurgeryOp` stores `ancillaPath` in the `routing` field, so
    its `routingQubits` is the ancilla-path length.  Definitional glue, not a derived fact. -/
theorem litinski_routingQubits (patch ancillaPath : List Resource) (clk : Nat) :
    (latticeSurgeryOp patch ancillaPath clk).routingQubits = ancillaPath.length := rfl

end FormalRV.System.RoutingResourceModel
