/-
  FormalRV.System.RoutingResourceModel — the ARCHITECTURE-SPECIFIC half of the routing &
  scheduling reservation model: movement-based (neutral-atom / trapped-ion) transit, the
  magic-readiness wait law, and the physical-mobility distinction between transport and
  surface-code lattice surgery.

  SPLIT NOTE (2026-07, `scripts/check_layering.py` R1).  The architecture-AGNOSTIC core of this
  model — abstract `Resource`/`ResOp`, `conflict`/`scheduleValid`, `routingQubits`, and the
  Litinski lattice-surgery instance (§1-§5) — now lives in `FormalRV/Core/ReservationModel.lean`
  and is re-exported by the `import` below, so every fully-qualified name is UNCHANGED and every
  consumer of this module still sees the whole API.

  The reason for the split: the QEC layer is the DEMAND side and must not import
  `FormalRV.System.*` (R1), yet `QEC/LogicalLayout/Geometry.lean` legitimately needs the abstract
  conflict algebra to derive routing contention from a board placement.  That algebra is
  zero-import, Nat/List-only and mentions no supply-side concept (no µs wallclock, no `SysCall`,
  no device-qubit totals, no magic factories), so it is a shared `Core` primitive, not hardware.
  What genuinely IS architecture/hardware — corridors, hardware slots, physical mobility — stays
  HERE, on the supply side.

  ## What this file still contains

    * §6 movement-based routing (neutral atom / trapped ion): a transit reserves a CORRIDOR, and
      the general conflict rule becomes corridor exclusivity.
    * §7 a demonstration that shared ROUTING conflicts even with disjoint OPERANDS — the conflict
      the old operand-only model (`syscall_acts_on` on named qubits) could not see.
    * §8 the architecture-agnostic wait law (no operation before its inputs are ready), which
      subsumes the magic-state readiness law.
    * §9 what DISTINGUISHES the architectures: PHYSICAL MOBILITY.  Transport relocates a qubit's
      hardware slot; lattice surgery leaves the physical placement invariant.

  Self-contained (Nat/List only).
-/
import FormalRV.Core.ReservationModel

namespace FormalRV.System.RoutingResourceModel

/-! ## §6. Consistency with movement-based (neutral-atom / trapped-ion) routing. -/

/-- A qubit transit, AS AN INSTANCE of the general model: `operands` = source & destination
    resources, `routing` = the transit-corridor resources it occupies while moving. -/
def transitOp (src dst : Resource) (corridor : List Resource) (begin_t dur_t : Nat) : ResOp :=
  { operands := [src, dst], routing := corridor, begin_t := begin_t, dur_t := dur_t }

/-- For movement-based routing, the general conflict captures corridor/endpoint exclusivity: two
    transits conflict iff (overlapping in time and) their corridors or endpoints share a resource.
    The same general rule serves shuttling architectures. -/
theorem transit_conflict_is_corridor_overlap
    (s1 d1 s2 d2 : Resource) (c1 c2 : List Resource) (b dur : Nat) :
    conflict (transitOp s1 d1 c1 b dur) (transitOp s2 d2 c2 b dur)
      = (decide (0 < dur) && overlap ([s1, d1] ++ c1) ([s2, d2] ++ c2)) := by
  unfold conflict transitOp timeOverlap ResOp.footprint
  by_cases hd : 0 < dur
  · rw [decide_eq_true (by omega : b < b + dur), Bool.and_self, decide_eq_true hd, Bool.true_and]
  · have : dur = 0 := by omega
    subst this; simp [overlap]

/-! ## §7. Demonstration: shared ROUTING conflicts even with disjoint OPERANDS. -/

/-- Operation `gA` acts on operands `{0,2}` and routes through resource `1`. -/
def gA : ResOp := { operands := [0, 2], routing := [1], begin_t := 0, dur_t := 1 }
/-- Operation `gC` acts on DISJOINT operands `{10,12}` but routes through the SAME resource `1`. -/
def gC : ResOp := { operands := [10, 12], routing := [1], begin_t := 0, dur_t := 1 }

/-- **The general lesson, demonstrated.**  `gA` and `gC` share NO operand, yet they conflict
    because their routing regions share resource `1` — the conflict the old operand-only model
    (`syscall_acts_on` on named qubits) could not see.  This is architecture-agnostic: `1` could be
    an ancilla tile (surface code) or a corridor site (neutral atom). -/
theorem shared_routing_conflicts : conflict gA gC = true := by decide

/-- The same pair is admissible once serialized — `gC` WAITS for `gA` (next window): different
    time windows ⇒ no shared-resource conflict. -/
theorem shared_routing_ok_when_serialized :
    scheduleValid [gA, { gC with begin_t := 1 }] = true := by decide

/-- And disjoint-routing operations run in parallel. -/
theorem disjoint_routing_parallel_ok :
    scheduleValid [gA, { gC with routing := [99] }] = true := by decide

/-! ## §8. Architecture-agnostic wait law (no operation before its inputs are ready). -/

/-- An operation is READY to start at `t` iff all its input-producing operations have completed by
    `t` (their end times `≤ t`).  This is the general produce-before-consume dependency — magic
    states, ancilla preparation, prior measurement outcomes alike. -/
def readyAt (inputEnds : List Nat) (t : Nat) : Bool := inputEnds.all (fun e => decide (e ≤ t))

/-- **Wait law.**  If any input completes after `t`, the operation is not ready at `t` — it must
    wait.  Architecture-agnostic (subsumes the magic-state readiness law). -/
theorem must_wait_for_inputs (inputEnds : List Nat) (t e : Nat) (he : e ∈ inputEnds) (hlt : t < e) :
    readyAt inputEnds t = false := by
  unfold readyAt
  rw [List.all_eq_false]
  exact ⟨e, he, by simp [Nat.not_le.mpr hlt]⟩

/-! ## §9. What DISTINGUISHES the architectures: physical mobility.

    §1–§8 treat neutral-atom transport and surface-code lattice surgery IDENTICALLY for
    conflict / latency / throughput — correctly, since both reserve a footprint for a duration.
    But they differ PHYSICALLY, and the model must say so:

      * A neutral atom (or trapped ion) PHYSICALLY MOVES through the system, so routing RELOCATES
        the qubit — its hardware slot changes.
      * A superconducting / surface-code device has qubits bolted to the hardware, so "routing a
        logical qubit" is done by LATTICE SURGERY (a measurement through transient ancilla) with
        NO physical qubit ever moving.

    We capture the difference as the PERSISTENT effect on the physical placement: transport
    changes it; surgery leaves it invariant.  Conflict/latency/throughput remain shared (they
    depend only on the reservation, not the kind). -/

/-- Which logical qubit (if any) physically occupies each resource (hardware slot); `none` = free. -/
abbrev Placement := Resource → Option Nat

/-- Point update of a placement. -/
def Placement.set (p : Placement) (r : Resource) (v : Option Nat) : Placement :=
  fun x => if x = r then v else p x

/-- The two routing paradigms, distinguished by their PERSISTENT effect on physical placement.
    `transport q src dst` = a MOBILE architecture (neutral atom / ion) physically relocates the
    qubit holding logical `q` from hardware slot `src` to `dst`.  `surgery` = a STATIC architecture
    (superconducting / surface-code lattice surgery): the operation is measurement-mediated through
    transient ancilla and NO physical qubit moves. -/
inductive RoutingKind where
  | transport (q src dst : Resource)
  | surgery
  deriving DecidableEq, Repr

/-- The persistent placement effect.  Transport frees the source slot and occupies the destination;
    surgery leaves the physical placement unchanged. -/
def RoutingKind.applyPlacement : RoutingKind → Placement → Placement
  | .transport q src dst, p => (p.set src none).set dst (some q)
  | .surgery, p => p

/-- A routed operation pairs a transient RESERVATION (→ latency/conflict/throughput, SHARED across
    architectures) with a routing KIND (→ persistent placement, DIFFERENT across architectures). -/
structure RoutedOp where
  reservation : ResOp
  kind        : RoutingKind

/-- Conflict between routed ops is computed from their RESERVATIONS alone. -/
def routedConflict (a b : RoutedOp) : Bool := conflict a.reservation b.reservation

/-- **Conflict is kind-blind — by construction (`rfl`).**  `routedConflict` reads only the
    reservations, so changing the routing kind (transport ↔ surgery) cannot change it.  This
    records the DESIGN DECISION that scheduling treats neutral-atom and surface-code routing
    identically; it is definitional, not a derived fact. -/
theorem routedConflict_ignores_kind (a b : RoutedOp) (k : RoutingKind) :
    routedConflict { a with kind := k } b = routedConflict a b := rfl

/-- **★ Surgery preserves physical placement ★** — surface-code lattice surgery moves no physical
    qubit (the logical operation is measurement-mediated; the transient ancilla is freed).  This is
    the formal mark of a STATIC (superconducting) architecture. -/
theorem surgery_preserves_placement (p : Placement) :
    RoutingKind.surgery.applyPlacement p = p := rfl

/-- **★ Transport relocates a physical qubit ★** — a neutral atom / ion physically travels, so the
    operand's hardware slot CHANGES (source freed, destination occupied). -/
theorem transport_relocates (q src dst : Resource) (p : Placement) (h : dst ≠ src) :
    (RoutingKind.transport q src dst).applyPlacement p dst = some q
    ∧ (RoutingKind.transport q src dst).applyPlacement p src = none := by
  unfold RoutingKind.applyPlacement Placement.set
  exact ⟨by simp, by simp [Ne.symm h]⟩

/-- **★ The crisp distinction ★.**  When the source held `q` and the destination was free
    (`src ≠ dst`), a TRANSPORT genuinely CHANGES the physical placement, whereas SURGERY leaves it
    fixed.  So the two architecture classes — identical in conflict / latency / throughput — differ
    exactly in their physical mobility: neutral atoms move, surface-code qubits do not. -/
theorem transport_changes_but_surgery_preserves
    (q src dst : Resource) (p : Placement) (h : dst ≠ src) (hq : p src = some q) (hfree : p dst = none) :
    (RoutingKind.transport q src dst).applyPlacement p ≠ p
    ∧ RoutingKind.surgery.applyPlacement p = p := by
  refine ⟨fun heq => ?_, rfl⟩
  have hd : (RoutingKind.transport q src dst).applyPlacement p dst = some q :=
    (transport_relocates q src dst p h).1
  rw [heq, hfree] at hd
  simp at hd

end FormalRV.System.RoutingResourceModel
