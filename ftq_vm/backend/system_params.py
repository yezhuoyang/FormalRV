"""`SystemParams` — THE single declaration of a machine.  Everything else is derived.

WHY THIS EXISTS
---------------
The system-level parameters lived in TWO Python records that described different computers:

    parametric.Machine       29 fields — space, time, ownership, capacities
    reaction.ReactionModel    8 fields — the classical control loop

and the same physical quantity appeared in both, converted by hand.  That is this repository's
most expensive recurring defect, and the register is long:

  * a **894x** decoder discrepancy — `ReactionModel.decoder_checks_per_s` (the plant ONE merge's
    reaction gets) against `Machine.decoder_service` (what the WHOLE board must retire), equated
    by unit arithmetic alone;
  * **140 vs 135** on the factory latency — `factory_period x factory_count` re-multiplying a
    quantity that had been divided and rounded, printed beside the declared 135;
  * **1404 vs 728** checks per patch per round, in Lean and Python respectively;
  * a `request_magic` duration that was the bank's DELIVERY PERIOD used as a wire hold.

So: one frozen record, and every quantity that is computable is a `@property` rather than a field.
`Machine` and `ReactionModel` are built FROM this record and are documented as derived views.

WHAT IS DECLARED AND WHAT IS DERIVED
------------------------------------
Declared (a field below)          Derived (a property below)
--------------------------------  --------------------------------------------------
qubits_per_block   n              qubits_per_logical    = ceil(n / k)
logical_per_block  k              checks_per_round      = ceil(checks_per_block / k)
checks_per_block                  op_rounds             = rounds_per_logical_op or distance
factory_latency                   factory_period        = ceil(factory_latency / factory_count)
factory_count
link_bits_per_s                   syndrome_bandwidth    = link/bits_per_check/cycle x readout_lanes
readout_lanes
decoder_throughput                decoder_service       = decoder_throughput x decoder_instances
decoder_instances
trigger/propagation/decide_ns     reaction              = the `reaction.Reaction` breakdown
assumed_reaction_ns               resolve_cycles        = ceil(reaction_ns / cycle_ns), per opcode
derive_reaction

⚠ `None` MEANS NOT DECLARED, AND THAT IS NOT THE SAME AS INFINITE.  An undeclared CAPACITY skips
its check; an undeclared DEMAND term is charged as zero.  The rule is one-sided and is stated in
`docs/design/SYSTEM_MODEL_ASSUMPTIONS.md` A8 rather than hidden here.

⚠ EVERY FIELD BELOW MUST BIND.  `tests/test_parameter_sensitivity.py` perturbs each one alone and
requires some reported figure to move or some fault to appear or disappear.  A field that survives
perturbation with every output identical is INERT, and an inert field is worse than a missing one:
it reads as a knob and is a decoration.  Five fields were exactly that before this module existed —
`syndrome_bandwidth`, `decoder_service`, `decoder_throughput`, `routing_channels` and
`factory_success` — and the modelling decision that made each of them bind is recorded at the field.
"""

from __future__ import annotations

import math
from dataclasses import dataclass, replace
from typing import Any

from .factory_geometry import ccz_latency_cycles, ccz_tiles

#: The eight opcodes, in the order `parametric.OPERANDS` declares them.
OPCODES = ("gate1q", "gate2q", "measure", "transit", "request_ancilla", "request_magic",
           "decode_syndrome", "pauli_frame_update")

#: Operations whose OUTCOME is not available when their hold ends — the ones the control-loop
#: reaction delays.  An `adaptive` successor on one of their wires must wait (`ReactionViolation`).
RESOLVING_OPS = ("request_magic", "measure", "gate2q", "transit")


def _ceil_div(a: int, b: int) -> int:
    return -(-a // b)


@dataclass(frozen=True)
class SystemParams:
    """One machine, declared once.  Frozen and hashable: `dataclasses.replace` is how you perturb
    it, and `.machine` / `.reaction_model` are the only ways to reach a `Machine` or a
    `ReactionModel` that this repository ships."""

    name: str

    # ── TIMING ───────────────────────────────────────────────────────────────
    #: Nanoseconds in one surface-code (or code-surgery) cycle.  Every duration below is in CYCLES;
    #: this is the only place cycles become seconds.  ⚠ The unit belongs with the magnitude — see
    #: `docs/design/SYSTEM_LAYER_DESIGN.md` §1.2 on the `12000 us` / `135 cycles` confusion the `Time` type exists
    #: to prevent.
    cycle_ns: int
    #: `((opcode, cycles), ...)` — how long each opcode HOLDS its wires.  Ordered pairs rather than a
    #: dict so the record stays hashable and `replace` works.
    #:
    #: ⚠ HOLD, NOT HOLD-PLUS-REACTION.  `request_magic` holds `d + 2`; the reaction is a DEPENDENCY
    #: (`resolve_cycles`) and the distillation latency is the BANK's (`factory_latency`).  Folding
    #: any of them in here was the D3 double-count: the bank size was spent twice and the permitted
    #: sustained rate came out 3.07x the bank's real one at F = 28.
    op_cycles: tuple
    #: `((opcode, cycles), ...)`, or `None` to DERIVE from the control loop.  Every shipped preset
    #: leaves this `None`; it exists so a test or a fuzzer can declare an outcome latency that is
    #: not a reaction time, which is the only case the derivation cannot express.
    resolve_cycles: tuple | None = None

    # ── SPACE ────────────────────────────────────────────────────────────────
    #: The DEVICE's physical qubit count.  `None` = no device declared, so `BoardOverflow` is off.
    physical_qubits: int | None = None
    #: `n` — physical qubits ONE code block costs.  For a surface patch this is `2(d+1)^2`,
    #: "including the spacing" (GE2021 main.tex:996), which is why it exceeds the `2d^2-1` of a bare
    #: rotated patch by 111 at d = 27.
    qubits_per_block: int = 1
    #: `k` — logical qubits ONE block hosts.  1 for a surface patch; 148 for Cain-Xu's lp_20^{3,5}.
    #: ⚠ A BLOCK IS ALLOCATED WHOLE.  You cannot buy 5/12 of a [[144,12,12]] block, so `physical_for`
    #: rounds the block count UP.  With `k = 1` that is the plain multiplication every surface preset
    #: has always done, byte for byte.
    logical_per_block: int = 1
    #: Whole logical tiles of routing / fixup / adder area between the register and the bank.
    #: ⚠ 26% of GE2021's headline board (main.tex:804, anc/estimate_costs.py:244-260) and NOT the
    #: intra-tile margin already inside `2(d+1)^2`.
    routing_tiles: int | None = None

    # ── CODE ─────────────────────────────────────────────────────────────────
    distance: int | None = None
    #: Stabiliser checks ONE BLOCK emits per round — `n - k` for a block code, `d^2 - 1` for a
    #: rotated surface patch.  ⚠ DECLARED, never reconstructed as `k x checks_per_round`: that
    #: reconstruction inverts a ceiling and over-charges 6% at [[1122, 148]].
    #:
    #: ⚠ AND THE VALUE IS OURS, NOT THE PAPERS'.  `grep -ic 'syndrome|decoder|readout'` returns 0 on
    #: both Gidney papers.  728 is `SyndromeLoad.patchChecks_rotated27`, proved off the rotated
    #: surface `CSSCode` in this repository.
    checks_per_block: int = 0
    #: Rounds a MEASURED logical operation must run for its outcome to carry the code's distance.
    #: `None` falls back to `distance`, which is the SURFACE-CODE INSTANCE of the requirement, not
    #: the requirement — the general condition is `r = Theta(d)` and the constant belongs to the
    #: gadget.  Cain-Xu 2026 costs qLDPC surgery at `tau_s ~= 2 d_p/3` = 14 cycles at `d_p = 20`.
    rounds_per_logical_op: int | None = None
    #: ⚠ **CYCLES A `route` TAKES: THE LATENCY BEFORE A JOINT OPERATION IS PERMITTED.**
    #:
    #: One mechanism-free number, deliberately. On neutral atoms and trapped ions it is physical
    #: transport (AOD rearrangement / QCCD shuttling); on superconducting hardware, where nothing
    #: moves, it absorbs the entire SWAP network needed to make the operands adjacent. The VM never
    #: learns which, and it must not: a cost that depends on HOW depends on WHERE, and a
    #: position-dependent cost cannot be lifted from a loop body to `R` trips — which is the only
    #: reason the summarizer prices RSA-2048 instead of enumerating 10^11 events.
    #:
    #: ⚠ `None` = NOT DECLARED, and that is NOT the same as free. A machine that has not said what
    #: routing costs makes no claim about it, and `check_colocation` says nothing rather than
    #: inventing a number — the same rule every capacity in this file follows.
    #: The affine term. `None` = NOT DECLARED, which is not the same as free.
    routing_latency_base: int | None = None
    #: ⚠ THE SLOPE, AND IT IS THE POINT.  Bringing `n` qubits mutually together is not the same job
    #: as bringing two, so a route costs `base + per_qubit x n`. A flat cost would make
    #: `route [q0..q99]` as cheap as `route [q0, q1]`. `0` recovers a flat latency, declared rather
    #: than assumed.
    routing_latency_per_qubit: int = 0
    #: ⚠ **WHAT IT COSTS TO MAKE AN ANCILLA FRESH**: `base + per_qubit x n`.  QEC recycles ancilla —
    #: a syndrome round measures one, destroying its state, and the next round needs it reset and
    #: back in position — so this is paid once per check per round, more often than anything else in
    #: the machine.  `None` = NOT DECLARED, and `check_allocation` then enforces nothing.
    alloc_latency_base: int | None = None
    alloc_latency_per_qubit: int = 0
    #: Rounds of syndrome a patch may accumulate before a decode is overdue.
    max_undecoded_rounds: int | None = None

    # ── DECODING: the readout link ───────────────────────────────────────────
    #: Readout bandwidth of ONE lane, in bits per second.
    #:
    #: ⚠⚠ THIS WAS ONE OF THE FIVE INERT PARAMETERS, and the reason was that `syndrome_bandwidth`
    #: was `None` on every PRICING preset — declared only on `ge2021-d27-derived`, which no reported
    #: figure runs on.  `SyndromeOverflow` therefore could not fire on any configuration a number was
    #: produced from, while the derived reaction figures were quoted as findings against papers whose
    #: classical side was never sized.
    #:
    #: It binds now because the pricing presets declare a link.  See `readout_lanes` for the value
    #: and for the finding that declaring it produces.
    link_bits_per_s: int | None = None
    #: Bits shipped per syndrome check.  1 is a LOWER bound — a real link ships framing too — so the
    #: implied link requirement below is a floor.
    bits_per_check: int = 1
    #: How many independent readout lanes of `link_bits_per_s` the DEVICE has.
    #:
    #: ⚠⚠ THE MODELLING DECISION, STATED RATHER THAN SLIPPED IN.  GE2021 defends its 10 us reaction
    #: time with a deliberately generous control loop — 100 Gbit/s readout, 10^10 checks/s decoding —
    #: declared ONCE for the whole machine.  At a 1 us cycle that one lane carries 100,000
    #: checks/cycle, and the headline board of 12,276 tiles produces `12,276 x 728 = 8,936,928`.
    #: So the paper's own board needs `ceil(8,936,928 / 100,000) = 90` such lanes, and its own text
    #: declares one.
    #:
    #: The pricing presets therefore declare **90 lanes** and `ge2021-d27-derived` declares **1**.
    #: Neither is a device capability anyone has demonstrated; the 90 is what GE2021's own board
    #: REQUIRES, computed from the board `anc/estimate_costs.py` lays out, and the 1 is the posture
    #: the paper actually takes.  Both are attackable, and the gap between them IS the finding:
    #: `ge2021-d27-derived` overflows and the pricing presets run at 83.6% of a link 90x the one the
    #: paper describes.
    #:
    #: ⚠ THIS IS NOT "THE VALUE THAT KEEPS THE RUN GREEN".  It is the board's own demand; that
    #: vanilla Shor's 10,338 patches fit under GE2021's 12,276 is a measured 83.6%, not a
    #: construction — a program allocating more patches than GE2021's board faults, and the 28-factory
    #: preset's own 15,989-tile layout is 1.30x over it.
    #:
    #: ⚠ AND IT REPLACES `ReactionModel.board_plant_multiple`, which was one unnamed number doing the
    #: job of these two.  The link and the decoder do NOT scale together — 90 against 894 — so a
    #: single multiple could not express both, and shipping it at 1 was the assumption that produced
    #: the "89x over" headline.
    readout_lanes: int | None = None

    # ── DECODING: the decoder plant ──────────────────────────────────────────
    #: Checks per cycle ONE decoder instance retires.  GE2021's generous 10^10 checks/s is 10,000 at
    #: a 1 us cycle, and that is what every surface preset declares for one instance.
    #:
    #: ⚠⚠ INERT BEFORE THIS MODULE: it had four references and all four were REPORTING.  Nothing
    #: read it to decide anything, because `decoder_service` was declared independently — two models
    #: of one plant, which is exactly how the 894x confusion happened.  It is now the DECLARED input
    #: and `decoder_service` is derived from it.
    decoder_throughput: int | None = None
    #: How many decoder instances the DEVICE has.  ⚠ THE DECODER COUNT WAS NOT A PARAMETER AT ALL —
    #: `diagnose.py` printed "instances needed" from `required / throughput` and nothing declared how
    #: many there were, so the comparison had one side.
    #:
    #: The pricing presets declare **894**: `ceil(8,936,928 / 10,000)`, the instances GE2021's own
    #: headline board needs at its own generous per-instance rate.  That number is not new — the
    #: `board_plant_multiple` comment already quoted "894x at d = 27" as the gap between the two
    #: decoder notions.  It was the instance count all along, and now it is declared as one.
    decoder_instances: int | None = None
    #: Backlog the decoder pool may carry, in checks.
    #:
    #: ⚠⚠ INERT BEFORE THIS MODULE, AND SUBTLY SO: `DecoderOverflow` fired on `arrivals > service`
    #: alone and used the queue ONLY IN ITS MESSAGE — which said "the backlog ... passes the queue of
    #: Q at cycle Q // rate + 1" while faulting regardless of whether the run ever reached that
    #: cycle.  The check contradicted its own sentence.  It now honours the horizon: a run that ends
    #: before the backlog passes the queue is not an overflow, so the queue decides something.
    decoder_queue: int | None = None

    # ── MAGIC ────────────────────────────────────────────────────────────────
    factory_count: int | None = None
    #: Cycles ONE factory takes to deliver ONE state.  ⚠ THE DECLARED INPUT; `factory_period` is
    #: DERIVED as `ceil(latency / count)` and is NOT a field, because storing both is how
    #: `ceil(135/28) x 28 = 140 != 135` came to be printed beside the declared 135.  A quantity that
    #: was divided and re-multiplied is not a measurement.
    factory_latency: int | None = None
    #: Logical tiles ONE factory occupies.  ⚠ 91 at d = 27 is `logical_factory_dimensions(15, 27)`
    #: = 13 x 7, NOT the 15 x 8 = 120 of main.tex:801 — the paper disowns that layout at :928-932.
    factory_tiles_each: int | None = None
    #: States already banked at t = 0 (the warm start), and the buffer depth.
    factory_initial: int | None = None
    factory_capacity: int | None = None
    #: Per-attempt distillation success probability, as `num / den`.
    #:
    #: ⚠⚠ INERT BEFORE THIS MODULE: BOTH halves were `None` on every preset, and
    #: `effective_factory_period` needs both — so perturbing either one alone changed nothing and
    #: every figure ran at `p = 1` without saying so.  The shipped presets now DECLARE `1/1`, which
    #: is the same physics and a different epistemic state: the assumption "a factory that never
    #: discards" is written down, and moving either half moves the delivery interval.
    #:
    #: ⚠ THE MODEL IS A MEAN RATE, `ceil(period x den / num)` = `ceil(period / p)` — the expected
    #: attempts-to-success — and NOT the pessimistic `period x ceil(1/p)`.  At p = 9/10 and
    #: period = 135 that is 150 against 270; they agree only when `1/p` is an integer.  A mean-rate
    #: model is OPTIMISTIC relative to the pessimistic one, and variance is not modelled at all.
    #: The repo's legacy engine (`ftq_vm/backend/factory.py`) implements the pessimistic contract.
    factory_success_num: int | None = None
    factory_success_den: int | None = None

    # ── ROUTING ──────────────────────────────────────────────────────────────
    #: Lattice-surgery corridors that may be open at once.
    #:
    #: ⚠⚠ INERT BEFORE THIS MODULE FOR A DIFFERENT REASON: it was declared but UNREACHABLE.  It
    #: counted `transit` operations and not one of the seventeen checked-in listings contains a
    #: single `transit`, so `RoutingCongestion` could not fire on any shipped artifact.
    #:
    #: ⚠ THE FIX IS OPTION (b) OF THE TWO AVAILABLE, AND THIS IS THE PLAIN STATEMENT OF IT.  Routing
    #: is now charged as a CONTENDED RESOURCE THAT THE EXISTING OPERATIONS CONSUME, rather than
    #: modelled as transport the schedule would have to emit.  `parametric.routing_load` charges one
    #: corridor to every `transit`, and to every `gate2q` / `measure` / `request_magic` that names
    #: MORE THAN ONE SITE — because a multi-patch operation is a lattice-surgery merge and a merge
    #: needs a corridor joining its patches, while a single-patch measurement is transversal and
    #: `decode_syndrome` / `request_ancilla` / `pauli_frame_update` are classical or local.
    #:
    #: What this does NOT do is model transport: no operation MOVES a patch unless the program says
    #: `transit`, and none of the shipped listings does.  Whether a corridor can REACH a given patch
    #: is not expressible in this IR at all (`ResourceKernel.canMerge` says as much about its own
    #: reaching conjunct) and stays out of scope.  This is a COUNT, and it is a count of merges
    #: rather than a count of moves.
    routing_channels: int | None = None

    # ── THE CONTROL LOOP ─────────────────────────────────────────────────────
    #: Constants of the apparatus: the control system issues the measurement, the signal propagates
    #: both ways, and classical logic picks the next basis.  Kept as separate fields so that none of
    #: them can hide inside a headline — `propagation_ns` once was declared, documented as kept
    #: separate for exactly that reason, and then dropped from the total.
    trigger_ns: int | None = None
    propagation_ns: int | None = None
    decide_ns: int | None = None
    #: Patches whose syndrome one logical measurement outcome depends on.  ⚠ OURS AND A FLOOR: 2
    #: counts the two DATA patches of a merge and excludes the highway tile, in the direction that
    #: flatters the papers.  At 3 every reaction figure moves ~1.458x.
    patches_per_merge: int = 2
    #: What the PAPERS assume the reaction time is (GE2021 L75, G25 L91).  `None` for a machine whose
    #: source states none — Cain-Xu 2026 does not, and inventing one would be the same error as
    #: inventing a decoder capacity.
    assumed_reaction_ns: int | None = None
    #: Does this machine's outcome latency come from its own control loop, or from the assumed
    #: constant?  `False` reproduces the papers' posture and is what the pricing presets declare;
    #: `True` makes the runtime a function of the classical system.
    derive_reaction: bool = False

    # ── derived: the code ────────────────────────────────────────────────────

    @property
    def qubits_per_logical(self) -> int:
        """Reporting only — the BOARD is charged in whole blocks by `parametric.physical_for`."""
        return _ceil_div(self.qubits_per_block, self.logical_per_block)

    @property
    def checks_per_round(self) -> int:
        """Reporting only — SYNDROME is charged in whole blocks by `parametric.checks_for`."""
        return _ceil_div(self.checks_per_block, self.logical_per_block)

    @property
    def op_rounds(self) -> int | None:
        return (self.rounds_per_logical_op if self.rounds_per_logical_op is not None
                else self.distance)

    # ── derived: classical service ───────────────────────────────────────────

    @property
    def checks_per_lane(self) -> int | None:
        """Checks per CYCLE one readout lane carries.  Pure unit arithmetic on the declared link."""
        if self.link_bits_per_s is None:
            return None
        return int(self.link_bits_per_s / self.bits_per_check * self.cycle_ns * 1e-9)

    @property
    def syndrome_bandwidth(self) -> int | None:
        """Checks per cycle the whole readout plant carries.  `None` = NOT DECLARED."""
        per_lane = self.checks_per_lane
        if per_lane is None or self.readout_lanes is None:
            return None
        return per_lane * self.readout_lanes

    @property
    def decoder_service(self) -> int | None:
        """Checks per cycle the whole decoder plant retires — `throughput x instances`.

        ⚠ THE RELATION THE TASK NAMES IS ITS INVERSE: `instances = ceil(service / throughput)`.
        Declaring throughput and count and deriving the service is the same relation read in the
        direction you actually buy hardware, and it is what makes "more decoders must never make a
        schedule worse" a statement about a declared parameter."""
        if self.decoder_throughput is None or self.decoder_instances is None:
            return None
        return self.decoder_throughput * self.decoder_instances

    # ── derived: magic ───────────────────────────────────────────────────────

    @property
    def factory_period(self) -> int | None:
        """Cycles between deliveries from the WHOLE bank.  `ceil(latency / count)`, derived.

        ⚠ An undeclared bank has no period, and that is deliberate: `factory_count = None` means the
        capacity is NOT DECLARED, so the supply ledger has nothing to enforce."""
        if self.factory_latency is None or not self.factory_count:
            return None
        return _ceil_div(self.factory_latency, self.factory_count)

    # ── derived: the control loop ────────────────────────────────────────────

    @property
    def reaction_model(self):
        """This machine's control loop as a `reaction.ReactionModel`, or `None` if undeclared.

        ⚠ THE RATES ARE PER-MERGE / PER-INSTANCE, NOT BOARD-WIDE.  `derive` divides ONE merge's
        syndrome by them; the board's plant is `readout_lanes` and `decoder_instances` times larger.
        Those two numbers used to be one unnamed `board_plant_multiple` shipping at 1."""
        if (self.trigger_ns is None or self.link_bits_per_s is None
                or self.decoder_throughput is None):
            return None
        from .reaction import ReactionModel
        return ReactionModel(
            trigger_ns=self.trigger_ns,
            transit_ns=self.propagation_ns or 0,
            decide_ns=self.decide_ns or 0,
            link_bits_per_s=self.link_bits_per_s,
            decoder_checks_per_s=int(self.decoder_throughput * 1e9 / self.cycle_ns),
            bits_per_check=self.bits_per_check,
            patches_per_merge=self.patches_per_merge,
        )

    @property
    def derived_reaction(self):
        """The `reaction.Reaction` breakdown this machine's own control loop implies."""
        rm = self.reaction_model
        if rm is None or self.distance is None:
            return None
        from .reaction import derive
        return derive(rm, self.distance, self.checks_per_round)

    @property
    def reaction_ns(self) -> int | None:
        """What an outcome on THIS machine actually costs, in ns.

        Derived from the control loop when `derive_reaction`, otherwise the papers' assumed
        constant.  `None` on a machine that declares neither — Cain-Xu — which is why
        `ReactionViolation` cannot fire there, a real loss of coverage reported as one."""
        if self.derive_reaction:
            r = self.derived_reaction
            return None if r is None else int(math.ceil(r.total_ns))
        return self.assumed_reaction_ns

    @property
    def effective_resolve(self) -> dict:
        """`{opcode: cycles}` — how long after an op's hold its OUTCOME becomes usable."""
        if self.resolve_cycles is not None:
            return dict(self.resolve_cycles)
        ns = self.reaction_ns
        if ns is None:
            return {}
        rc = max(1, _ceil_div(int(ns), self.cycle_ns))
        return {k: rc for k in RESOLVING_OPS}

    # ── the derived views ────────────────────────────────────────────────────

    @property
    def machine(self):
        """This declaration as a `parametric.Machine` — the view BOTH engines read.

        ⚠ `Machine` IS A DERIVED VIEW, NOT A SECOND DECLARATION.  It keeps its field names so that
        every consumer, every test and both engines are untouched, and `Machine.params` points back
        here.  Every shipped preset is built through this property; a `Machine` constructed by hand
        (tests, `difftest`'s older shapes) carries `params = None` and says so."""
        return _machine_of(self)

    def replace(self, **kw: Any) -> "SystemParams":
        """Perturb one field.  The sensitivity test's only mutation."""
        return replace(self, **kw)


#: Machines are derived repeatedly (every `preset()` call) and building one is pure, so the result
#: is memoised on the frozen record.  Not a `cached_property`: the dataclass is frozen.
_MACHINE_CACHE: dict = {}


def _machine_of(sp: SystemParams):
    hit = _MACHINE_CACHE.get(sp)
    if hit is not None:
        return hit
    from .parametric import Machine
    M = Machine(
        name=sp.name,
        qubits_per_logical=sp.qubits_per_logical,
        checks_per_round=sp.checks_per_round,
        cycle_ns=sp.cycle_ns,
        durations=dict(sp.op_cycles),
        # ⚠ ROUTE'S DURATION IS NOT IN THE TABLE: it depends on how many qubits the
        # CALL names, so it is computed per-op by `Machine.dur_of` from these two.
        routing_latency_base=sp.routing_latency_base,
        routing_latency_per_qubit=sp.routing_latency_per_qubit,
        alloc_latency_base=sp.alloc_latency_base,
        alloc_latency_per_qubit=sp.alloc_latency_per_qubit,
        syndrome_bandwidth=sp.syndrome_bandwidth,
        decoder_service=sp.decoder_service,
        decoder_queue=sp.decoder_queue,
        physical_qubits=sp.physical_qubits,
        factory_count=sp.factory_count,
        factory_tiles_each=sp.factory_tiles_each,
        routing_tiles=sp.routing_tiles,
        decoder_throughput=sp.decoder_throughput,
        distance=sp.distance,
        rounds_per_logical_op=sp.rounds_per_logical_op,
        # ⚠ `k = 1` IS NOT `None`.  `physical_for`/`checks_for` branch on falsiness, and the block
        # form at k = 1 is the plain multiplication — identical, byte for byte, on every surface
        # preset.  `None` is kept for a hand-built `Machine` that declares no block structure.
        logical_per_block=sp.logical_per_block if sp.logical_per_block != 1 else None,
        qubits_per_block=sp.qubits_per_block if sp.logical_per_block != 1 else None,
        checks_per_block=sp.checks_per_block if sp.logical_per_block != 1 else None,
        routing_channels=sp.routing_channels,
        reaction=sp.reaction_model,
        assumed_reaction_ns=sp.assumed_reaction_ns,
        factory_period=sp.factory_period,
        factory_initial=sp.factory_initial,
        factory_capacity=sp.factory_capacity,
        factory_latency=sp.factory_latency,
        factory_success_num=sp.factory_success_num,
        factory_success_den=sp.factory_success_den,
        max_undecoded_rounds=sp.max_undecoded_rounds,
        resolve_extra=sp.effective_resolve or None,
        params=sp,
    )
    _MACHINE_CACHE[sp] = M
    return M


# ─────────────────────────────────────────────────────────────────────────────
# Constructors — a preset is a FUNCTION of the code, not a second set of numbers
# ─────────────────────────────────────────────────────────────────────────────


#: A deliberately GENEROUS classical control loop, so the criticism cannot be blamed on pessimism.
#: 100 Gbit/s off-chip readout and 10^10 checks/s of decoding are both well beyond anything
#: demonstrated; the latencies are order-of-magnitude figures for room-temperature electronics
#: beside a dilution refrigerator.  ⚠ ONE lane and ONE instance is the PAPERS' posture, declared
#: once for the whole machine — see `readout_lanes`.
GENEROUS_LINK_BITS_PER_S = 100_000_000_000
GENEROUS_DECODER_THROUGHPUT = 10_000          # checks/cycle at a 1 us cycle = 10^10 checks/s
GENEROUS_TRIGGER_NS = 100
GENEROUS_PROPAGATION_NS = 200
GENEROUS_DECIDE_NS = 100

#: GE2021's assumed control-system reaction time (main.tex:75; G25 L91, L1223).
ASSUMED_REACTION_NS = 10_000


def _unused_with_route(hold: dict, routing_latency: "int | None") -> dict:
    """The duration table with `route` DERIVED from the declared routing latency.

    ⚠ THIS IS APPLIED WHERE THE `Machine` IS BUILT, NOT WHERE THE PRESET IS.  Baking it into
    `op_cycles` at construction stored the same quantity twice: `dataclasses.replace(sp,
    routing_latency=…)` then moved the declaration while leaving the derived table stale, so the
    parameter read as INERT.  `test_every_declared_parameter_binds` caught it, which is what that
    test is for.  One declaration, one derivation.

    Absent when undeclared, so `check_colocation` skips — rather than defaulting to 0, which would
    be a zero-duration occupancy and exactly the cheat `ZeroDuration` exists to block."""
    if routing_latency is None:
        return hold
    return {**hold, "route": routing_latency}


def surface_holds(d: int) -> dict:
    """GE2021's block structure, in cycles — HOLD TIME ONLY, and the ONE definition of it.

    ⚠ THERE WERE TWO.  `parametric._durations` built this table and so did the preset constructor,
    which is the same shape as every other two-models-of-one-quantity defect in this file's header —
    `roundtrip.py`'s harness reads one and every priced figure reads the other, so a change to either
    would have made the round-trip test check a machine the VM does not ship.  `_durations` now calls
    this.

    The other two costs live where they can be ENFORCED instead of hidden inside an occupancy:

        the REACTION      `resolve_cycles` — a dependency, not an occupancy.  The wires are free;
                          what is not yet available is the OUTCOME.  `ReactionViolation`.
        the DISTILLATION  `factory_latency` — a bank of `F` delivers one state every
                          `ceil(latency / F)`, and a consumer that outruns it hits `MagicNotReady`.

    ⚠ THE DOCSTRING THIS REPLACES DESCRIBED `d + 12 + 135 = 174`, a formula deleted from its own body
    two refactors earlier, and `causality.py` restated it as the REASON `request_magic` is
    self-decoding.  A comment that outlives its code becomes evidence for a claim the code does not
    support.

    ⚠ THIS MUST MATCH `ShorSchedule.blockCyclesF` IN LEAN.  Nothing derives one from the other across
    the language boundary — but every listing CARRIES the compiler's table in its `# holds` header
    and `check_provenance` compares them entry by entry, which is how seam 2 stopped being a
    promise."""
    return {
        "gate1q": 1,
        "gate2q": d,
        "measure": d,
        "transit": d,
        "request_ancilla": 1,
        # ⚠ D3.  `d + 2` — the merge and the release, and NOTHING ELSE.  This was once
        # `d + 2 + reaction + ceil(135/F)`, which spent the bank size TWICE: `check_factories`
        # separately permitted F concurrent requests, so the permitted sustained rate came out 3.07x
        # the bank's real one at F = 28.
        "request_magic": d + 2,
        "decode_syndrome": d,
        "pauli_frame_update": 1,
    }


def surface(d: int, name: str, *, factories: int = 1, derive_reaction: bool = False,
            routing_latency_base: "int | None" = None,
            routing_latency_per_qubit: int = 0,
            alloc_latency_base: "int | None" = None,
            alloc_latency_per_qubit: int = 0,
            board_tiles: int | None = None, declare_plant: bool = True,
            **over) -> SystemParams:
    """A surface-code machine at level-2 distance `d`.

    `derive_reaction=False` reproduces the papers' posture on the REACTION TIME: assumed, not
    derived.  `True` derives it from the declared loop, at which point the runtime becomes a
    function of the classical system.

    `board_tiles` is the DEVICE's board, in level-2 tiles, and it is what the readout and decoder
    plant are SIZED FOR: `lanes = ceil(board_tiles x checks_per_round / checks_per_lane)` and
    `instances = ceil(board_tiles x checks_per_round / decoder_throughput)`.  `None` reproduces the
    papers' posture on the PLANT — one lane and one decoder instance declared once for the whole
    machine — which is the configuration that overflows.

    `declare_plant=False` declares no readout, decoder or routing capacity at all: the
    `unconstrained` preset, which exists so a program can be priced with every gate off.

    ⚠ EVERY GEOMETRY NUMBER FOLLOWS `d`, INCLUDING THE PLANT.  The two hardcodes this replaced
    (135 cycles of factory latency, 91 tiles of factory area) are the d = 27 ROW of GE2021's own
    `logical_factory_dimensions`, and they move in OPPOSITE directions as `d` grows — a larger `d`
    makes the factory slower AND smaller relative to a level-2 tile.  `d51-derived` shipped with the
    d = 27 latency, which a d = 27-only check could not see.  The lane and instance counts carry the
    same hazard, so they are computed from `d` here rather than written as the d = 27 values 90
    and 894."""
    hold = surface_holds(d)
    cycle_ns, ppm = 1000, 2
    plant: dict = {}
    if declare_plant:
        plant = dict(
            link_bits_per_s=GENEROUS_LINK_BITS_PER_S,
            decoder_throughput=GENEROUS_DECODER_THROUGHPUT,
            # One merge's syndrome may sit in the pool: `d rounds x checks x patches_per_merge`.
            decoder_queue=d * (d * d - 1) * ppm,
            trigger_ns=GENEROUS_TRIGGER_NS,
            propagation_ns=GENEROUS_PROPAGATION_NS,
            decide_ns=GENEROUS_DECIDE_NS,
        )
    else:
        # ⚠ THE CONTROL LOOP IS STILL DECLARED — it is the DEVICE's plant that is not.  Without the
        # loop there would be no reaction time at all, and `unconstrained` is a d = 27 machine that
        # reacts; what it declines to declare is how much readout and decoding the board has.
        plant = dict(
            link_bits_per_s=GENEROUS_LINK_BITS_PER_S,
            decoder_throughput=GENEROUS_DECODER_THROUGHPUT,
            trigger_ns=GENEROUS_TRIGGER_NS,
            propagation_ns=GENEROUS_PROPAGATION_NS,
            decide_ns=GENEROUS_DECIDE_NS,
        )
    base = dict(
        name=name,
        cycle_ns=cycle_ns,
        op_cycles=tuple(sorted(hold.items())),
        routing_latency_base=routing_latency_base,
        routing_latency_per_qubit=routing_latency_per_qubit,
        alloc_latency_base=alloc_latency_base,
        alloc_latency_per_qubit=alloc_latency_per_qubit,
        qubits_per_block=2 * (d + 1) * (d + 1),
        logical_per_block=1,
        checks_per_block=d * d - 1,
        distance=d,
        # ⚠ A CHECK NO PRESET ENABLES IS A CLAIM, NOT A CHECK.  `max_undecoded_rounds` shipped as
        # `None` everywhere while `causality.py` claimed "1000 merges, never decoded" was a fault.
        max_undecoded_rounds=d,
        factory_count=factories,
        factory_latency=ccz_latency_cycles(d),
        factory_tiles_each=ccz_tiles(d),
        factory_initial=factories,
        factory_capacity=factories,
        # ⚠ p = 1 DECLARED, NOT ABSENT.  The shipped figures assume a factory that never discards,
        # and GE2021 has no retry model to be faithful to (`anc/estimate_costs.py` prices
        # distillation as an INFIDELITY, with no attempts factor anywhere).  Declaring 1/1 says so
        # and makes the knob live: move either half and the delivery interval moves.
        factory_success_num=1,
        factory_success_den=1,
        # ⚠ ONE CORRIDOR PER FACTORY.  In GE2021's layout the routing region's job is to carry the
        # bank's outputs into the register, so the bank size is the sourced number for how many
        # merges may be in flight at once.  Lean pins the same quantity at 1
        # (`Machine.routingBandwidth`, `SystemGaps.routing_is_serial`), which is this preset's value
        # at F = 1.  ⚠ A COUNT, NOT A GEOMETRY.
        routing_channels=factories if declare_plant else None,
        patches_per_merge=ppm,
        assumed_reaction_ns=ASSUMED_REACTION_NS,
        derive_reaction=derive_reaction,
        **plant,
    )
    base.update(over)
    sp = SystemParams(**base)
    if not declare_plant or board_tiles is None or "readout_lanes" in over:
        # `board_tiles = None` is the papers' posture: ONE lane and ONE instance declared for the
        # whole machine.  That is the configuration `ge2021-d27-derived` prices, and it overflows.
        return sp if not declare_plant else replace(
            sp, readout_lanes=sp.readout_lanes or 1, decoder_instances=sp.decoder_instances or 1)
    # ⚠ THE COUNTS ARE COMPUTED FROM `sp`'s OWN DERIVED RATES, not from the module constants again.
    # Writing `int(GENEROUS_LINK_BITS_PER_S * cycle_ns * 1e-9)` here would be a SECOND copy of
    # `checks_per_lane`, silently wrong the moment a preset overrides `bits_per_check` or `cycle_ns`
    # — the same shape as every other quantity this module exists to compute once.
    demand = board_tiles * sp.checks_per_round
    return replace(sp,
                   readout_lanes=max(1, _ceil_div(demand, sp.checks_per_lane)),
                   decoder_instances=max(1, _ceil_div(demand, sp.decoder_throughput)))


def qldpc(name: str, *, n: int, k: int, d: int, rounds: int, cycle_ns: int,
          check_rows: int, routing_latency_base: "int | None" = None,
          routing_latency_per_qubit: int = 0, alloc_latency_base: "int | None" = None,
          alloc_latency_per_qubit: int = 0, **over) -> SystemParams:
    """A high-rate qLDPC machine: ONE code block hosting `k` logical qubits in `n` physical.

    ⚠ NOTHING HERE IS SURFACE-SPECIFIC, AND THAT IS THE POINT.  Until such a preset existed, a check
    that read `distance` where it meant ROUNDS PER LOGICAL OPERATION could not be told apart from a
    correct one — and `MergeTooShort` was exactly that check, rejecting Cain-Xu 2026's own shipped,
    costed architecture as unsound.

    Footprint follows the source paper's own convention: data qubits plus one basis of stabiliser
    ancillas, `N = n + floor((n-k)/2)`.

    ⚠ IT DECLARES NO CONTROL LOOP, DELIBERATELY.  `grep -ic reaction` on this machine's source paper
    returns 0: its logic is Pauli-product measurement with a tracked Clifford frame, and it states no
    control-loop latency, no readout link and no decoder rate anywhere.  Inventing one would be the
    same error as inventing a decoder capacity — and it means `ReactionViolation` CANNOT FIRE on
    this machine, which is a real loss of coverage recorded here rather than discovered later."""
    N = n + (n - k) // 2
    hold = {"gate1q": 1, "gate2q": rounds, "measure": rounds, "transit": rounds,
            "request_ancilla": 1, "request_magic": rounds,
            "decode_syndrome": rounds, "pauli_frame_update": 1}
    base = dict(
        name=name,
        cycle_ns=cycle_ns,
        op_cycles=tuple(sorted(hold.items())),
        routing_latency_base=routing_latency_base,
        routing_latency_per_qubit=routing_latency_per_qubit,
        alloc_latency_base=alloc_latency_base,
        alloc_latency_per_qubit=alloc_latency_per_qubit,
        qubits_per_block=N,
        logical_per_block=k,
        # ⚠ ROWS, NOT RANK.  This read `n - k` with the comment "every stabiliser generator,
        # measured every round".  `n - k` is the number of INDEPENDENT generators; a lifted product
        # has REDUNDANT rows, and a redundant check is still measured, still shipped over the
        # readout link, and still consumed by the decoder — in qLDPC the redundancy is the point
        # (it is what single-shot / meta-check decoding uses).  So `n - k` is the right number for
        # counting logical qubits and the WRONG number for the decoder's input.
        #
        # `Codes.LiftedProduct.LPCheckCount.patchChecks_liftedProduct` proves the row count of any
        # lifted product is `2·rA·nA·ℓ`, and instantiates it at the four shipped seeds:
        # lpproc 990, lp16 1890, lp20 3150, lp24 3822 — against the 974 / 1866 / 3126 / 3798 this
        # used to declare.  Every qLDPC preset therefore under-declared the decoder's input by
        # 16 or 24 parities per block per round (1.6% / 1.3%), in the flattering direction.
        checks_per_block=check_rows,
        distance=d,
        rounds_per_logical_op=rounds,
        max_undecoded_rounds=rounds,
        # ⚠ THE WIDTH-2 GREEDY PPM SCHEDULER IS THIS REPO'S OWN, AND SO IS THIS NUMBER.  Cain-Xu's
        # architecture measures Pauli products in parallel; the greedy scheduler verified here
        # schedules them two wide, and `shor_lp_ppm_parallel.sysprog` peaks at exactly two
        # concurrent multi-patch measurements.  Declared so the gate is live on the one non-surface
        # machine too; the paper states no corridor count and this is labelled as ours.
        routing_channels=2,
    )
    base.update(over)
    return SystemParams(**base)


# ─────────────────────────────────────────────────────────────────────────────
# The shipped machines
# ─────────────────────────────────────────────────────────────────────────────
#
# ⚠ THE NUMBERS COME FROM THE PAPER'S OWN COST SCRIPT, NOT ITS PROSE.  Running
# `Library/1905.09749/source/anc/estimate_costs.py` at the RSA-2048 headline gives d1 = 15, d2 = 27,
# 2 pieces of 99 x 62 = 12,276 level-2 tiles, of which 2,548 are distillation (28 x 91) and 3,194
# are routing/fixup/adder, at 1568 physical per tile = 19,248,768 physical.  `crosscheck_scale`
# RUNS that script and compares all eight board terms.

PRESETS: dict = {
    # THE paper machine: 14 factories per piece across 2 pieces (main.tex:800-806).
    "ge2021-d27": surface(27, "GE2021 d=27, 28 factories (headline run)", factories=28,
                          board_tiles=12_276, physical_qubits=19_248_768,
                          factory_tiles_each=91, routing_tiles=3_194),
    # The serial schedule in isolation.  No device is declared, because a 1-factory machine is not
    # the machine the 20M headline describes and pairing them hands every program a free pass.
    # ⚠ ITS CLASSICAL PLANT IS STILL SIZED FOR GE2021's BOARD — this is the preset every reported
    # figure is produced on, and a link nobody declared is a `SyndromeOverflow` that cannot fire.
    "ge2021-d27-1factory": surface(27, "d=27, 1 factory (serial schedule, no device declared)",
                                   factories=1, board_tiles=12_276, factory_tiles_each=91),
    # ⚠ THE PAPERS' OWN POSTURE, PRICED: one readout lane and one decoder instance for the whole
    # board, and the reaction time derived from them.  It OVERFLOWS both, and that is the finding,
    # not a bug.
    "ge2021-d27-derived": surface(27, "GE2021 d=27, reaction DERIVED", factories=28,
                                  derive_reaction=True, physical_qubits=19_248_768,
                                  factory_tiles_each=91, routing_tiles=3_194),
    # ⚠ `ge2021-d15` DELETED.  15 is GE2021's LEVEL-1 distance — the distance of the 15-to-1
    # sub-blocks INSIDE a factory — not a board distance, and feeding it to a surface constructor
    # paired a 512-qubit tile with a 20M device, a 3.2x slack that disabled `BoardOverflow`.
    "d51-derived": surface(51, "surface d=51, reaction DERIVED (no device declared)", factories=1,
                           derive_reaction=True),
    # ⚠ A CHECK NO PRESET ENABLES IS A CLAIM, NOT A CHECK.  `routing_latency` is undeclared on
    # every preset above, because neither source paper states one: GE2021 and Gidney 2025 cost
    # lattice surgery and never ask what it costs to bring two patches together, and Cain-Xu states
    # a surgery length but no transport time.  So this preset exists to make `NotColocated`
    # reachable on a MACHINE rather than only in a directed test.
    #
    # ⚠ THE NUMBER IS OURS AND IS LABELLED AS SUCH.  `d` cycles is the ONE defensible choice we can
    # make without inventing hardware: it says bringing two patches together costs the same as one
    # logical operation on them.  It is not sourced from either paper and must not be quoted as if
    # it were.  Move it and every joint operation's earliest legal start moves with it.
    # ⚠ THE SYSTEM-LATENCY PRESET.  Declares BOTH costs the papers leave silent: what it takes to
    # bring qubits together, and what it takes to make an ancilla fresh.  Both numbers are OURS and
    # neither is sourced — GE2021 and Gidney 2025 price lattice surgery and never ask either
    # question.  `d` cycles is the one defensible anchor available: a reset that carries the code's
    # distance costs what one logical operation costs.  Move them and every schedule moves.
    "ge2021-d27-routed": surface(27, "GE2021 d=27, with DECLARED routing and allocation costs (ours)",
                                 routing_latency_base=27, routing_latency_per_qubit=3,
                                 alloc_latency_base=27, alloc_latency_per_qubit=1),
    # ⚠ THE HEADLINE BOARD **WITH** THE LATENCY MODELS DECLARED.  `ge2021-d27-routed` declares
    # routing and allocation but inherits the bare surface link (100k checks/cy) and one factory;
    # `ge2021-d27` declares the 20M-qubit board and its 9M-check link but leaves routing and
    # allocation silent.  So NEITHER could run a listing that emits `alloc_ancilla`/`route` on the
    # machine the reported figures are for: on the first it overflows the link, on the second it
    # raises `ZeroDuration`.  This preset is the intersection, and it exists so a COMPLETE
    # system-call listing has a machine to run on.
    #
    # ⚠ THE LATENCY NUMBERS ARE THE REPO'S OWN, carried over verbatim from `ge2021-d27-routed`;
    # neither GE2021 nor Gidney 2025 states a transport or reset time.  Everything else (board
    # tiles, physical count, factory geometry, link) is the paper machine.
    "ge2021-d27-routed-board": surface(
        27, "GE2021 d=27 headline board, WITH declared routing + allocation costs (ours)",
        factories=28, board_tiles=12_276, physical_qubits=19_248_768,
        factory_tiles_each=91, routing_tiles=3_194,
        routing_latency_base=27, routing_latency_per_qubit=3,
        alloc_latency_base=27, alloc_latency_per_qubit=1),
    "unconstrained": surface(27, "unconstrained d=27 (no declared capacity)", factories=1,
                             declare_plant=False, factory_count=None),
    # ⚠ THE ONLY NON-SURFACE MACHINE, AND IT EXISTS TO FALSIFY A LAW THE VM USED TO ENFORCE.
    # Cain-Xu 2026, Library/2603.28627/source/main.tex.  Sourced values:
    #   processor code lp_20^{3,5} = [[1122, 148, <=20]]           (:59, macro `\lpprocparams`)
    #   surgery gadget tau_s ~= 2 d_p/3 = 14 cycles at d_p = 20    (:279, :489, :586, :766)
    #   stabiliser measurement cycle 1 ms, NOT GE2021's 1 us       (:177)
    "cainxu-lp-d20": qldpc("Cain-Xu 2026 lp_20^{3,5} processor block, d_p=20",
                           n=1122, k=148, d=20, rounds=14, cycle_ns=1_000_000,
                           check_rows=990),     # LPCheckCount.patchChecks_lpproc
    # ── THE THREE MEMORY CODES (main.tex:326-370, Extended Data Table `tab:all_codes`) ─────────
    # ⚠ (n, k) ARE NOT TRANSCRIBED HERE — they are DERIVED.  `.recycle_design/
    # validate_cainxu_lp_codes.py` builds LP(A, A†) from the paper's seed matrices, checks
    # Hx·Hz^T = 0 over GF(2), and computes k = n − rank(Hx) − rank(Hz), obtaining 744 / 1224 /
    # 1480 — matching the paper in all three cases.  Before that script, NO LP code in this repo
    # had either its CSS condition checked or its k derived; `Instances.lean` checked only `n`,
    # which follows from the construction by arithmetic and could not have been wrong.
    #
    # ⚠ `rounds` is ⌈2d/3⌉, the same surgery-length convention the d=20 processor entry uses
    # (main.tex:279).  It is a CONVENTION carried from the processor, not a measured number for
    # these blocks — the paper benchmarks surgery on the processor and factory codes, not on the
    # memory codes, because memory logicals are teleported to the processor to be operated on.
    #
    # ⚠ d IS AN UPPER BOUND FROM A RANDOMIZED DECODER SEARCH (main.tex:307, ≥25,000 BP-OSD
    # trials), not a proved distance.  Nothing in this repo verifies it and nothing may quote it
    # as verified.
    "cainxu-lp-mem-d16": qldpc("Cain-Xu 2026 lp_16^{3,7} small memory block, d=16",
                               n=2610, k=744, d=16, rounds=11, cycle_ns=1_000_000,
                               check_rows=1890),   # LPCheckCount.patchChecks_lp16
    "cainxu-lp-mem-d20": qldpc("Cain-Xu 2026 lp_20^{3,7} medium memory block, d=20",
                               n=4350, k=1224, d=20, rounds=14, cycle_ns=1_000_000,
                               check_rows=3150),   # LPCheckCount.patchChecks_lp20
    "cainxu-lp-mem-d24": qldpc("Cain-Xu 2026 lp_24^{3,7} large memory block, d=24",
                               n=5278, k=1480, d=24, rounds=16, cycle_ns=1_000_000,
                               check_rows=3822),   # LPCheckCount.patchChecks_lp24
}
