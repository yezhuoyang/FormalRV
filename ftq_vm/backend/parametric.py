"""Parametric front end for FTQ-VM — an INDEPENDENT resource oracle.

WHY THIS EXISTS
---------------
The Lean side (``FormalRV/System/``) proves resource facts about a parametric program by
*symbolic* reasoning: a loop body is checked once and lifted to every trip by a periodicity
argument.  That argument could be wrong, and a wrong-but-well-typed Lean proof still passes
Lean.

This module is the adversary.  It **expands the program and simulates it**, event by event,
with no periodicity shortcut and no knowledge of any theorem.  If the Lean lifting is unsound,
the two will disagree at some trip count and this module will say so.

Deliberately independent:

  * it does not import anything from the Lean tree, nor read any proved constant;
  * it re-derives every number from the simulation alone;
  * where the Lean side reasons about "the body", this reasons about every trip.

That is the whole point.  An oracle that reused the lifting could not refute it.

WHAT IT MODELS
--------------
Space, time, ownership, and finite classical service.  Nothing semantic: it never learns what
a gate does or what a qubit is for.

  * ownership   — a qubit may have at most one owner at any instant
  * space       — peak simultaneously-live qubits
  * time        — total wall clock, in cycles
  * syndrome    — every live logical qubit emits ``checks_per_round`` checks each cycle
  * decoder     — a finite service; if arrivals outrun it the backlog grows without bound

RUNTIME ERRORS
--------------
``VMError`` is raised, naming the fault and where it happened:

  ResourceConflict      two owners of one qubit at one instant
  ZeroDuration          an operation of length 0 (the classic way to hide a conflict)
  SyndromeOverflow      per-cycle syndrome exceeds the readout link
  DecoderOverflow       decoder backlog exceeds its queue

Exit codes follow the existing CLI: 0 pass, 1 violation.
"""

from __future__ import annotations

from dataclasses import dataclass, field
from typing import Iterator

from .expr import Expr


class VMError(Exception):
    """A runtime resource fault.  Carries the kind and the offending detail.

    ⚠ THE KIND IS VALIDATED AGAINST A CLOSED REGISTRY (`faults.FaultKind`).  It used to be a free
    string, and fault-kind equality is `difftest`'s primary assertion — when both engines fault,
    that comparison is the whole test.  A typo in one engine turned every such case into a
    MISMATCH; the SAME typo in both made them agree on a fault no document lists.  An unregistered
    kind is now a loud `ValueError` at the raise site."""

    def __init__(self, kind: str, detail: str) -> None:
        from .faults import check_kind
        super().__init__(f"{kind}: {detail}")
        self.kind = check_kind(kind)
        self.detail = detail


# ─────────────────────────────────────────────────────────────────────────────
# The parametric program.  Mirrors the Lean `SysProg` shape, written here from
# the specification rather than transcribed from the Lean source.
# ─────────────────────────────────────────────────────────────────────────────


#: Which operands each opcode ACCEPTS, and which it REQUIRES.
#: ⚠ S5 — THIS TABLE LIVED IN THE PARSER, SO ONLY PARSED PROGRAMS WERE CHECKED.  `Op` is
#: constructed directly by `difftest` and by every hand-built test program, and those bypassed it
#: entirely — which is how a `request_magic` with NO `factory=` operand was constructible at all,
#: and that shape is exactly what let the `MagicNotReady` engine disagreement stay reachable while
#: the grammar forbade it.  A program the printer could never emit and the parser would reject
#: should not be constructible either.  The table now lives with the type and the parser imports it.
OPERANDS = {
    "gate1q": ({"gate"}, set()), "gate2q": ({"gate"}, set()),
    "measure": ({"basis"}, set()), "transit": ({"channel"}, set()),
    "request_ancilla": (set(), set()),
    "request_magic": ({"factory"}, {"factory"}),
    "decode_syndrome": ({"rounds"}, {"rounds"}),
    "pauli_frame_update": (set(), set()),
}
#: Accepted on any opcode.
UNIVERSAL_OPERANDS = {"adaptive"}


@dataclass(frozen=True)
class Op:
    """One system call.

    ⚠ `params` EXISTS BECAUSE IT WAS MISSING.  The parser used to read `rounds=27` and
    `factory=0` and throw them away, so `rounds=27` and `rounds=999999` produced identical ops and
    no check could ever see the difference.  Lean carries these operands
    (`SysOpKind.decodeSyndrome (rounds : IdxExpr)`) and prints them; discarding them made the
    round trip lossy.  They now survive, and `decode_syndrome`'s round count is CHECKED."""

    kind: str
    qubits: tuple  # ints, Expr, or callables env -> int
    at: object  # int, Expr, or callable env -> int
    logical: bool = False  # does this bring a logical qubit online?
    params: tuple = ()  # (name, value) pairs; value is an Expr or an int

    def __post_init__(self) -> None:
        """⚠ VALIDATE THE OPERANDS AT CONSTRUCTION, not only at parse.

        Three of this session's defects were shape bugs of this representation — `adaptive=0` read
        as presence in one engine and value in the other, an unbound operand name skipping
        `free_names`, and `decode_syndrome` with no `rounds=` retiring an unchecked count.  Two of
        the three are only REACHABLE through a directly-constructed `Op`.  Duplicates are rejected
        for the same reason: `params` is an ordered tuple and every consumer does a linear scan that
        returns the FIRST match, so a duplicate is a value that silently depends on scan order."""
        if self.kind not in OPERANDS:
            raise VMError("BadProgram", f"unknown opcode {self.kind!r}")
        accepted, required = OPERANDS[self.kind]
        names = [k for k, _v in self.params]
        dupes = {n for n in names if names.count(n) > 1}
        if dupes:
            raise VMError("BadProgram",
                          f"{self.kind} names operand(s) {sorted(dupes)} more than once; every "
                          f"consumer linear-scans and takes the first, so the value would depend "
                          f"on scan order")
        bad = set(names) - accepted - UNIVERSAL_OPERANDS
        if bad:
            raise VMError("BadProgram",
                          f"{self.kind} has no operand(s) {sorted(bad)}; it accepts "
                          f"{sorted(accepted | UNIVERSAL_OPERANDS) or 'none'}")
        missing = required - set(names)
        if missing:
            raise VMError("BadProgram",
                          f"{self.kind} needs operand(s) {sorted(missing)}: without them the check "
                          f"they feed is skipped, not relaxed")

    def param(self, name: str, env: dict, default=None):
        for k, v in self.params:
            if k == name:
                return _ev(v, env)
        return default


@dataclass(frozen=True)
class Loop:
    var: str
    lo: object
    hi: object
    period: object  # int, or callable env -> int (a parsed listing gives the latter)
    body: tuple


def _ev(x, env: dict) -> int:
    """Evaluate an index/time slot.

    Accepts an `expr.Expr` (what the parser now builds), a bare int, or a legacy callable.  The
    callable branch is kept only so hand-built test programs keep working; `summary.py` REFUSES it,
    because an opaque closure cannot be asked for its coefficient on a loop variable."""
    if isinstance(x, Expr):
        return x.eval(env)
    return x(env) if callable(x) else int(x)


@dataclass
class Machine:
    """Preset system parameters.  Durations live HERE, never in the program."""

    name: str
    qubits_per_logical: int
    #: ⚠ THIS MODEL IS OURS, NOT THE PAPERS'.  `grep -ic syndrome|decoder|readout` returns ZERO on
    #: both main.tex files: GE2021 and G25 have no syndrome, decoder or readout model at all — they
    #: ASSUME a 10 us reaction time and never ask what the classical side must move to deliver it.
    #: So nothing here can be validated against them, and it must not be presented as if it could.
    #:
    #: The VALUE is grounded elsewhere: `SyndromeLoad.patchChecks_rotated27 = 728` is proved off the
    #: real `CSSCode`'s parity-check matrices, not from a formula.
    #:
    #: ⚠ TILE vs PATCH IS NOT A DEFECT.  Space charges 2(d+1)^2 = 1568 physical per tile; a
    #: distance-d rotated patch is 2d^2-1 = 1457.  The 111-qubit difference is the SPACING between
    #: logical qubits — main.tex:996 says 2(d+1)^2 is "including the spacing" — and spacing qubits
    #: are not stabiliser measure qubits, so they are provisioned and emit nothing.  Correct.
    #:
    #: ⚠ A RIVAL DEFINITION EXISTS IN THIS REPO: `ResourceLayers.rotatedPhys.checksPerRound`
    #: = k(d^2-1) + 1, which adds the merge's own seam check.  `SyndromeLoad` proves they differ by
    #: exactly 1 for the whole board — negligible against 7.5e6 — but both were live without the
    #: relationship written down.  We use the patch count; this is the record of that choice.
    checks_per_round: int
    cycle_ns: int
    durations: dict  # op kind -> cycles

    # ── DECLARED CAPACITIES.  `None` means NOT DECLARED, and that is not the same as infinite. ──
    #
    # ⚠ These used to default to 10**9 / 10**12 "to be generous".  That was a mistake with teeth:
    # the diagnostic then printed `decoder utilisation 0.0003%`, a percentage whose denominator was
    # invented here.  A capacity nobody has sourced must read as UNDECLARED, so the report says so
    # and skips the ratio, rather than manufacturing a reassuring number.
    syndrome_bandwidth: int | None = None   # checks per cycle the readout link can carry
    decoder_service: int | None = None      # checks per cycle the decoder pool can retire
    decoder_queue: int | None = None        # max backlog, in checks
    physical_qubits: int | None = None      # the DEVICE's physical qubit count
    factory_count: int | None = None        # magic-state factories in the bank
    #: ⚠ D1.  A factory is never NAMED by an op, so counting only the program's sites made a bank
    #: of 1 and a bank of 28 cost the same board.  Both papers put the bank on the board.
    #:
    #: ⚠⚠ CITE THE HEADLINE RUN, NOT SECTION 6.  main.tex:801 says the factory is 15 x 8 = 120
    #: tiles — but that is the d1 = 17 ILLUSTRATIVE layout, and the paper DISOWNS it at :928-932
    #: ("we have been sloppily rounding ... estimate_costs.py realizes that the level 1 code
    #: distance ... can be reduced from 17 to 15").  The headline run has d1 = 15, and
    #: `logical_factory_dimensions(15, 27)` returns 13 x 7 = 91.  I "corrected" 91 to 120 on the
    #: strength of :801 and was wrong; 91 is right.
    factory_tiles_each: int | None = None   # logical tiles ONE factory occupies

    #: ⚠ S11.  GE2021's board is NOT data + factories.  At the headline config it is 6,534 register
    #: + 2,548 factory + 3,194 routing hallways, AutoCCZ fixup boxes, adder area and factory gaps —
    #: 26% of the board (main.tex:804, anc/estimate_costs.py:244-260).  Those are WHOLE logical
    #: tiles multiplied by 1568 each, not the intra-tile margin already inside 2(d+1)^2.
    routing_tiles: int | None = None
    decoder_throughput: int | None = None   # checks/cycle ONE decoder instance can retire
    distance: int | None = None             # code distance, so the reaction time can be derived
    #: ⚠ ROUNDS PER LOGICAL OPERATION IS NOT THE CODE DISTANCE.  `r = d` is the SURFACE-CODE
    #: INSTANCE of the fault-tolerance requirement, not the requirement.  The general condition is
    #: `r = Θ(d)`, and the constant belongs to the GADGET, not to the code.  Cain–Xu 2026 costs
    #: qLDPC code surgery at `τ_s ≈ 2·d_p/3` (Library/2603.28627/source/main.tex:279, :489, :586,
    #: :766) — 14 cycles at `d_p = 20` — and `MergeTooShort` rejected that paper's own SHIPPED,
    #: COSTED architecture, not merely the speculative 1-cycle variant it labels future work (:238).
    #: Their stated criterion is `τ_s = Θ(d)` (:435, condition iii); the VM hard-coded the constant 1.
    #: Lean has had the general knob all along as `CodeSpec.roundsPerLogicalOp`
    #: (FormalRV/System/SysProg.lean); the Python reached past it to `distance`.
    #: `None` DEFAULTS TO `distance`, so every surface preset is unchanged, byte for byte.
    rounds_per_logical_op: int | None = None
    #: ⚠ THE BLOCK, NOT THE LOGICAL QUBIT, IS WHAT GETS ALLOCATED.  A surface patch hosts one
    #: logical qubit, so per-block and per-logical coincide and the distinction is invisible — which
    #: is how `physical_for` came to be a plain multiplication.  For a high-rate code it is not
    #: invisible: `[[1122, 148, ≤20]]` charged 100 logical qubits 800 physical where one WHOLE block
    #: costs 1,122, a 28.7% under-count in the flattering direction.  Lean's `CodeSpec` was fixed
    #: first and the Python was not, so the defect stayed live on the only non-surface preset.
    #: `None` on both means "one logical qubit per block", i.e. every surface preset, unchanged.
    logical_per_block: int | None = None    # k — logical qubits ONE block hosts
    qubits_per_block: int | None = None     # n — physical qubits ONE block costs
    #: Stabiliser checks ONE block emits per round — `n − k`.  ⚠ DECLARED, not reconstructed from
    #: `k × checks_per_round`: that reconstruction inverts a ceiling and does not close.  At
    #: `[[1122, 148]]` it gives `148 × ⌈974/148⌉ = 1036` against a true 974, a 6% over-charge — safe
    #: in direction but not exact, and an inexact figure presented as exact is how the `⌈135/28⌉×28`
    #: factory-latency error happened.
    checks_per_block: int | None = None
    #: ⚠ D3.  ROUTING WAS AREA AND SYNDROME, NEVER CONTENTION.  The Lean side already declares the
    #: capacity — `Machine.routingBandwidth` ("corridors open at once", FormalRV/System/Machine.lean),
    #: pinned to 1 by `SystemGaps.routing_is_serial` — and the VM had no counterpart, so the two
    #: halves of the machine described different computers on this axis too.
    #: ⚠ IT IS A COUNT, NOT A GEOMETRY.  Whether corridor X can reach patch Y is not expressible in
    #: this IR at all; `ResourceKernel.canMerge`'s own docstring says the reaching conjunct "is
    #: precisely what a positive routing NUMBER cannot express".  That half stays out of scope.
    routing_channels: int | None = None     # logical qubits that may be in transit at once
    #: The control loop.  `None` = the paper's posture: reaction time ASSUMED, not derived.
    reaction: object | None = None          # a `reaction.ReactionModel`
    assumed_reaction_ns: int | None = None  # what the schedule was built assuming
    # ── CAUSALITY.  `None` disables the corresponding check. ──
    #: A factory bank runs CONTINUOUSLY, banking states before any syscall asks for one.  Declaring
    #: a period makes `request_magic` consume from that buffer instead of conjuring a state.
    factory_period: int | None = None      # cycles between deliveries, whole bank
    factory_initial: int | None = None     # states already banked at t = 0 (the warm start)
    factory_capacity: int | None = None    # buffer depth; production stalls when full
    #: ⚠ C5.  Cycles ONE factory takes to make ONE state — DECLARED, because it cannot be recovered
    #: from `factory_period × factory_count`: the period is `⌈latency / F⌉` and the rounding does not
    #: invert.  At F = 28, `⌈135/28⌉ × 28 = 140 ≠ 135`, a 3.7% inflation of the Little's-law sizing
    #: the diagnostic prints.  A quantity that was divided and re-multiplied is not a measurement.
    factory_latency: int | None = None     # cycles ONE factory takes to deliver ONE state
    #: ⚠ DISTILLATION IS PROBABILISTIC.  A factory run either produces a state or is discarded;
    #: `factory_success = num/den` is the per-attempt success probability.  The repo's LEGACY
    #: engine modelled this (`ftq_vm/backend/factory.py`: attempts / successes / retries /
    #: `--factory-mode conservative`) and the parametric engine dropped it — a regression, since a
    #: deterministic bank is strictly optimistic.
    #:
    #: Modelled as a MEAN RATE, deterministically: the effective delivery interval is
    #: `ceil(period * den / num)` = `ceil(period / p)`, the expected attempts-to-success.
    #: Deterministic, so both engines stay comparable and `difftest` still means something.
    #:
    #: ⚠ THIS IS NOT CONSERVATIVE, and it was described as such here and in the design document.
    #: The gloss said "every `ceil(1/p)`-th attempt is assumed to succeed", whose contract is
    #: `period * ceil(1/p)` — a genuinely pessimistic model, and a DIFFERENT number: at p = 9/10 and
    #: period = 135 that is 270, where this returns 150.  They agree only when `1/p` is an integer.
    #: A mean-rate model is optimistic relative to it, so "a schedule that passes would also pass on
    #: average" — which this comment used to claim — is backwards.
    #: ⚠ It does NOT model variance either: a real bank has runs of bad luck this cannot see.  The
    #: repo's LEGACY engine (`factory.py`) implements the pessimistic contract; this does not.
    factory_success_num: int | None = None
    factory_success_den: int | None = None
    #: How many rounds of syndrome a patch may accumulate before a decode is overdue.
    max_undecoded_rounds: int | None = None
    #: ⚠ HOLD vs RESOLVE.  `durations[kind]` is how long an op OCCUPIES its wires.  Its outcome is
    #: not available until `resolve_extra[kind]` cycles later — the reaction: collect, decode,
    #: decide.  Conflating the two is what made a reaction-limited schedule INEXPRESSIBLE: the only
    #: way to order two ops was to have one hold a wire the other wanted, so an operation that must
    #: PRECEDE another without HOLDING its wires could not be written at all.
    #:
    #: Shortening the hold alone would just make the VM more permissive.  What earns it is the
    #: `adaptive` marker below: an op whose measurement BASIS depends on a previous outcome must
    #: wait for that outcome to resolve, and `ReactionViolation` enforces it.  An op whose
    #: correction is a Pauli-frame rewrite (G25 L1515) waits only for the wire.
    resolve_extra: dict | None = None

    @property
    def op_rounds(self) -> "int | None":
        """Syndrome rounds a MEASURED logical operation must run for its outcome to carry the code's
        distance.  Falls back to `distance` when the machine does not say otherwise — which is what
        every surface preset means, and what every surface preset relies on."""
        return (self.rounds_per_logical_op if self.rounds_per_logical_op is not None
                else self.distance)

    def resolve(self, kind: str) -> int:
        """Cycles after an op ENDS before its outcome is usable."""
        return (self.resolve_extra or {}).get(kind, 0)

    def dur(self, kind: str) -> int:
        d = self.durations.get(kind, 0)
        if d <= 0:
            raise VMError("ZeroDuration", f"op kind {kind!r} has duration {d}")
        return d

    @staticmethod
    def from_dict(d: dict) -> "Machine":
        """Load a machine from JSON.  Every field is required — there is no default hardware.

        A missing field is an error rather than a zero, because a zero-cost operation is precisely
        the cheat the VM exists to block: an op of duration 0 owns its qubits for no time and so
        conflicts with nothing."""
        required = ["name", "qubits_per_logical", "checks_per_round", "cycle_ns", "durations"]
        missing = [f for f in required if f not in d]
        if missing:
            raise VMError("BadMachine", f"missing field(s): {', '.join(missing)}")
        return Machine(**{f: d[f] for f in Machine.__annotations__ if f in d})


#: Cycles ONE CCZ factory takes to deliver ONE state.  DERIVED, not transcribed: GE2021's own
#: `anc/estimate_costs.py:logical_factory_dimensions` returns 13 × 7 × depth 5 at (d1=15, d2=27),
#: and `board_logical_dimensions` sets `ccz_time = depth · cycle_time · code_distance` = 135 µs
#: = 135 cycles at a 1 µs cycle.  ⚠ THIS IS THE ONE PLACE THE LATENCY IS WRITTEN DOWN; the bank's
#: delivery PERIOD is derived from it, never the other way round — see `Machine.factory_latency`.
CCZ_FACTORY_CYCLES = 135


def _durations(d: int, factories: int = 1, reaction_cycles: int = 10) -> dict:
    """GE2021's block structure, in cycles — HOLD time only.

    `request_magic` holds its data wires for the merge and the release: `d + 2`, so 29 at d = 27.
    That is all this dict says.  The other two costs live where they can be enforced instead of
    hidden inside an occupancy:

        the REACTION      `Machine.resolve_extra` — a dependency, not an occupancy.  The wires are
                          free; what is not yet available is the OUTCOME.  `ReactionViolation`.
        the DISTILLATION  `Machine.factory_period` — a bank of `F` delivers one state every
                          `ceil(135 / F)` cycles, and a consumer that outruns it hits
                          `MagicNotReady`.  A warm bank means the state already exists.

    ⚠ THE DOCSTRING USED TO DESCRIBE `d + 12 + 135 = 174`, a formula deleted from the body below
    two refactors ago, and `causality.py` restated it as the REASON `request_magic` is
    self-decoding.  A comment that outlives its code becomes evidence for a claim the code does not
    support; both are corrected.  `reaction_cycles` is likewise a leftover — it is accepted and not
    read, kept only so the call sites do not have to change.

    ⚠ THIS MUST MATCH `ShorSchedule.blockCyclesF` IN LEAN, and nothing checks that it does — it is
    maintained by hand across a language boundary.  It is the same quantity seen from two sides: the
    program schedules blocks that far apart, the machine says they occupy their wires that long.  If
    they disagree the VM raises ResourceConflict, which is what happened the first time a
    28-factory program was run on a 1-factory machine."""
    return {
        "gate1q": 1,
        "gate2q": d,
        "measure": d,
        "transit": d,
        "request_ancilla": 1,
        # ⚠ D3.  This used to be `d + 2 + reaction + ceil(135/F)` — the factory latency divided
        # by the bank size — while `check_factories` SEPARATELY permitted F concurrent requests.
        # F was spent twice, and the permitted sustained rate came out 3.07x the bank's real one
        # at F = 28.  A consumer holds its DATA wires for the merge and the reaction; it does not
        # hold them while a state is being distilled, because with a warm bank the state already
        # exists.  The 135 belongs to `factory_period`, where the supply ledger can enforce it.
        "request_magic": d + 2,
        "decode_syndrome": d,
        "pauli_frame_update": 1,
    }


def _surface(d: int, name: str, factories: int = 1, reaction=None, **caps) -> "Machine":
    """A surface-code machine.

    `reaction=None` reproduces the papers' posture: a reaction time ASSUMED at 10 us.  Passing a
    `ReactionModel` derives it instead, from the declared readout bandwidth and decoder
    throughput — at which point the runtime becomes a function of the classical system."""
    cpr = d * d - 1
    assumed = 10_000
    if reaction is None:
        rc = assumed // 1000
    else:
        # ⚠ C1 — THE TWO HALVES OF THE MACHINE USED TO DESCRIBE DIFFERENT COMPUTERS.  A preset that
        # declares a control loop derived its reaction time from `link_bits_per_s` and
        # `decoder_checks_per_s`, while `syndrome_bandwidth` and `decoder_service` — the fields the
        # BOARD check reads — stayed `None` on every shipped preset.  So `SyndromeOverflow` and
        # `DecoderOverflow` could not fire on any checked-in configuration, and the derived reaction
        # figures were quoted as findings against the papers by a machine that never had to carry
        # the syndrome it was shipping.  One `ReactionModel` now feeds both sides.
        #
        # ⚠ THE CONSEQUENCE IS THAT `ge2021-d27-derived` NOW OVERFLOWS, and that is the finding, not
        # a bug: a deliberately generous 100 Gbit/s link carries 100,000 checks/cycle, and the
        # headline board produces 11,639,992.  The pricing presets do not declare a control loop —
        # that is the papers' own posture, in which the classical system is assumed and never sized.
        from .reaction import classical_service, derive
        r = derive(reaction, d, cpr)
        rc = max(1, -(-int(r.total_ns) // 1000))
        link, dec = classical_service(reaction, 1000)
        caps.setdefault("syndrome_bandwidth", link)
        caps.setdefault("decoder_service", dec)
        caps.setdefault("decoder_queue", r.checks)   # one merge's syndrome may sit in the pool
    return Machine(
        name=name,
        qubits_per_logical=2 * (d + 1) * (d + 1),
        checks_per_round=cpr,
        cycle_ns=1000,
        durations=_durations(d, factories, rc),
        factory_count=caps.pop("factory_count", factories),
        distance=d,
        # ⚠ The reaction is a DEPENDENCY, not an occupancy.  Declared here so the split is live on
        # every shipped preset rather than being a capability nothing enables.
        resolve_extra={"request_magic": rc, "measure": rc, "gate2q": rc, "transit": rc},
        # ⚠ A CHECK NO PRESET ENABLES IS A CLAIM, NOT A CHECK.  `max_undecoded_rounds` shipped as
        # `None` on every preset, so `causality.py`'s docstring said "1000 merges, never decoded"
        # was a fault while `--machine ge2021-d27` accepted exactly that.  The audit caught it.
        # `d` is the physically motivated value: a patch may carry at most one merge's worth of
        # syndrome before someone has to decode it.
        max_undecoded_rounds=caps.pop("max_undecoded_rounds", d),
        # ⚠ D3a / D5.  `check_magic_supply` returned immediately unless a period was declared, and
        # no preset declared one — so the whole supply ledger was dead code.  135 cycles is the
        # CCZ factory depth; a bank of F delivers one every ceil(135/F).
        factory_latency=caps.pop("factory_latency", CCZ_FACTORY_CYCLES),
        factory_period=caps.pop("factory_period", -(-CCZ_FACTORY_CYCLES // factories)),
        factory_initial=caps.pop("factory_initial", factories),
        factory_capacity=caps.pop("factory_capacity", factories),
        reaction=reaction,
        assumed_reaction_ns=assumed,
        **caps,
    )


def _qldpc(name: str, *, n: int, k: int, d: int, rounds: int, cycle_ns: int, **caps) -> "Machine":
    """A high-rate qLDPC machine: ONE code block hosting `k` logical qubits in `n` physical.

    ⚠ NOTHING HERE IS SURFACE-SPECIFIC, AND THAT IS THE POINT.  Until this existed every preset in
    this file was `_surface`, so a check that read `distance` where it meant `rounds per logical
    operation` could not be told apart from a correct one — and one such check (`MergeTooShort`)
    was wrong for exactly that reason.  `qubits_per_logical` here is the block's own footprint over
    its rate, not `2(d+1)²`; `rounds` is the surgery gadget's own length, not `d`.

    Footprint follows the source paper's own convention: data qubits plus one basis of stabiliser
    ancillas, `N = n + ⌊(n−k)/2⌋`, per logical qubit rounded UP so the board is never under-charged.

    ⚠ THE SYNDROME RATE IS OURS, NOT THE PAPER'S — exactly the posture assumption A1 records for
    `_surface`.  Cain–Xu states no readout or decoder rate model; we charge all `n − k` stabiliser
    generators every round."""
    N = n + (n - k) // 2
    return Machine(
        name=name,
        #: ⚠ REPORTING ONLY — the board is charged in whole blocks by `physical_for`.
        qubits_per_logical=-(-N // k),
        logical_per_block=k,
        qubits_per_block=N,
        checks_per_block=n - k,     # every stabiliser generator, measured every round
        checks_per_round=-(-(n - k) // k),
        cycle_ns=cycle_ns,
        durations={"gate1q": 1, "gate2q": rounds, "measure": rounds, "transit": rounds,
                   "request_ancilla": 1, "request_magic": rounds,
                   "decode_syndrome": rounds, "pauli_frame_update": 1},
        distance=d,
        rounds_per_logical_op=rounds,
        max_undecoded_rounds=caps.pop("max_undecoded_rounds", rounds),
        # ⚠ NO `resolve_extra` AND NO `assumed_reaction_ns`, DELIBERATELY.  `grep -ic reaction` on
        # this machine's source paper returns 0: its logic is Pauli-product measurement with a
        # tracked Clifford frame, and it states no control-loop latency anywhere.  Inventing one
        # would be the same error as inventing a decoder capacity.
        # ⚠ AND IT MEANS `ReactionViolation` CANNOT FIRE ON THIS MACHINE.  That is a real loss of
        # coverage, recorded here rather than discovered later — a check no preset enables is a
        # claim, and so is a check a preset silently disables.
        **caps,
    )


def _generous():
    """`reaction.GENEROUS`, fetched at call time.

    ⚠ S6.  This was `__import__("ftq_vm.backend.reaction", fromlist=["GENEROUS"]).GENEROUS`, written
    INLINE INSIDE THE `PRESETS` DICT LITERAL — twice — to dodge an import cycle created by building
    the presets eagerly at module import.  A one-line function removes the hack and names the reason;
    the cycle itself goes away once `parallel -> summary -> parametric` stops being a chain."""
    from .reaction import GENEROUS
    return GENEROUS


#: Named hardware.
#:
#: ⚠ THE NUMBERS COME FROM THE PAPER'S OWN COST SCRIPT, not from its prose.  Running
#: `Library/1905.09749/source/anc/estimate_costs.py` at the RSA-2048 headline gives
#: d1 = 15, d2 = 27, 2 pieces of 99 x 62 = 12,276 level-2 tiles, of which 2,548 are distillation
#: (28 factories x 91) and 3,194 are routing/fixup/adder, at 1568 physical per tile =
#: 19,248,768 physical.  The title's "20 million" is that figure rounded, and pairing the rounded
#: number with a board check hands every program a 3.9% free pass.
GE2021_TILES_TOTAL = 12_276
GE2021_TILES_REGISTER = 6_534
GE2021_TILES_FACTORY = 2_548
GE2021_TILES_ROUTING = 3_194
GE2021_PHYSICAL_EXACT = 19_248_768
GE2021_PHYSICAL_HEADLINE = 20_000_000

PRESETS: dict = {
    # THE paper machine: 14 factories per piece across 2 pieces (main.tex:800-806).
    # ⚠ The default used to declare ONE factory beside a 28-factory device capacity, so the board
    # was under-charged by 2,457 tiles = 3.85M physical — 19.3% of the device — on the preset every
    # checked-in listing runs against.
    "ge2021-d27": _surface(27, "GE2021 d=27, 28 factories (headline run)",
                           factories=28, physical_qubits=GE2021_PHYSICAL_EXACT,
                           factory_tiles_each=91, routing_tiles=GE2021_TILES_ROUTING),
    # The serial schedule in isolation.  No device is declared, because a 1-factory machine is not
    # the machine the 20M headline describes and pairing them is how S8 happened.
    "ge2021-d27-1factory": _surface(27, "d=27, 1 factory (serial schedule, no device declared)",
                                    factories=1, factory_tiles_each=91),
    "ge2021-d27-derived": _surface(27, "GE2021 d=27, reaction DERIVED", factories=28,
                                   reaction=_generous(),
                                   physical_qubits=GE2021_PHYSICAL_EXACT,
                                   factory_tiles_each=91, routing_tiles=GE2021_TILES_ROUTING),
    # ⚠ `ge2021-d15` DELETED.  15 is GE2021's LEVEL-1 distance — the distance of the 15-to-1
    # sub-blocks inside a factory — not a board distance.  Feeding it to `_surface` set
    # qubits_per_logical = 512 and every merge to 15 rounds, then paired that with a 20M device,
    # giving a 3.2x slack that disabled BoardOverflow.  A level-1 distance is not a machine.
    "d51-derived": _surface(51, "surface d=51, reaction DERIVED (no device declared)", factories=1,
                            reaction=_generous(),
                            factory_tiles_each=91),
    "unconstrained": _surface(27, "unconstrained d=27 (no declared capacity)", factories=1,
                              factory_count=None),
    # ⚠ THE ONLY NON-SURFACE MACHINE HERE, AND IT EXISTS TO FALSIFY A LAW THE VM USED TO ENFORCE.
    # Cain–Xu 2026, Library/2603.28627/source/main.tex.  Sourced values:
    #   processor code lp_20^{3,5} = [[1122, 148, <=20]]           (:59, macro `\lpprocparams`)
    #   surgery gadget tau_s ~= 2*d_p/3 = 14 cycles at d_p = 20    (:279, :489, :586, :766)
    #   stabiliser measurement cycle 1 ms, NOT GE2021's 1 us       (:177)
    # `MergeTooShort` rejected this machine's own costed surgery length as unsound until
    # `rounds_per_logical_op` existed.  Note what it does NOT declare: no readout link, no decoder
    # service, no reaction — the paper states none, and `grep -ic reaction` on it returns 0.
    "cainxu-lp-d20": _qldpc("Cain-Xu 2026 lp_20^{3,5} processor block, d_p=20",
                            n=1122, k=148, d=20, rounds=14, cycle_ns=1_000_000),
}


def preset(name: str) -> "Machine":
    if name not in PRESETS:
        raise VMError("BadMachine", f"unknown machine {name!r}; have {', '.join(PRESETS)}")
    return PRESETS[name]


# ─────────────────────────────────────────────────────────────────────────────
# Expansion — every trip, no shortcut.
# ─────────────────────────────────────────────────────────────────────────────


@dataclass(frozen=True)
class Event:
    kind: str
    qubits: tuple
    start: int
    end: int
    logical: bool
    params: tuple = ()
    resolved: int = 0        # when this op's OUTCOME becomes usable (>= end)

    def param(self, name: str, default=None):
        for k, v in self.params:
            if k == name:
                return v
        return default


def expand(prog, M: Machine, env: dict | None = None, base: int = 0) -> Iterator[Event]:
    """Flatten a parametric program into concrete events.

    NO periodicity reasoning: trip ``i`` is emitted because it exists, not because trip 0 was
    checked.  This is what makes the oracle independent.
    """
    env = dict(env or {})
    for item in prog:
        if isinstance(item, Op):
            start = base + _ev(item.at, env)
            d = M.dur(item.kind)
            yield Event(item.kind, tuple(_ev(q, env) for q in item.qubits), start, start + d,
                        item.logical,
                        tuple((k, _ev(v, env)) for k, v in item.params),
                        start + d + M.resolve(item.kind))
        elif isinstance(item, Loop):
            lo, hi = _ev(item.lo, env), _ev(item.hi, env)
            period = _ev(item.period, env)
            for i in range(lo, hi):
                env2 = dict(env)
                env2[item.var] = i
                yield from expand(item.body, M, env2, base + i * period)
        else:  # pragma: no cover
            raise VMError("BadProgram", f"unknown node {item!r}")


# ─────────────────────────────────────────────────────────────────────────────
# The simulation.
# ─────────────────────────────────────────────────────────────────────────────


@dataclass
class Report:
    # ⚠ TWO DIFFERENT SPACE QUANTITIES.  A cross-check against Lean found them conflated:
    #   peak_qubits     — max SIMULTANEOUSLY live.  The right figure if sites are recycled.
    #   distinct_qubits — total sites NAMED.        The right figure if each must be provisioned.
    # They differ whenever a program names more sites than it ever holds at once.
    peak_qubits: int = 0
    distinct_qubits: int = 0
    total_cycles: int = 0
    events: int = 0
    syscalls: int = 0
    peak_syndrome_per_cycle: int = 0
    # ⚠ `peak_decoder_backlog` REMOVED.  It was a literal `0` in BOTH engines — never computed,
    # `parametric`'s local was dead, `summary`'s recurrence unreachable — and printed beside genuine
    # figures as "peak decoder backlog 0 checks".  Because both engines hardcoded the same constant,
    # `difftest`'s field-by-field agreement certified it, which is the shared-physics blind spot in
    # its most literal form.  It was also printed on presets where `decoder_service` is undeclared,
    # i.e. where nothing had been checked at all.
    #
    # Nothing replaces it because under this model there is nothing to report: the IR has no
    # alloc/free, so the allocated set and hence the syndrome load are CONSTANT, and a constant
    # arrival rate against a constant service either never backlogs or diverges without bound.  The
    # divergent case is `DecoderOverflow`.  A peak backlog only becomes a meaningful quantity once
    # the load varies over time, which needs alloc/free in the IR.
    peak_live_logical: int = 0
    # ── system-level concurrency, per operation kind ─────────────────────────
    # `peak_by_kind['request_magic']` is how many magic-state factories must run AT ONCE; on the
    # Shor schedule it is 1, which is the whole reason that schedule is slow.  A single aggregate
    # occupancy number cannot say that, so the counters are kept per kind.
    peak_by_kind: dict = field(default_factory=dict)
    events_by_kind: dict = field(default_factory=dict)
    #: Integral of live-qubit count over time, in qubit-cycles.  Multiplied by `checks_per_round`
    #: this is the TOTAL syndrome volume the run produces — the number that says whether the
    #: classical side can even store what the quantum side emits.
    qubit_cycles: int = 0


SYSCALLS = {"request_ancilla", "request_magic", "decode_syndrome"}


def run(prog, M: Machine, env: dict | None = None) -> Report:
    """Execute and profile.  Raises ``VMError`` on the first fault."""
    check_provenance(M, prog)          # ⚠ A7: before anything else, is this listing even for us?
    events = list(expand(prog, M, env))
    if not events:
        return Report()

    # ── aliasing: one op may not name the same site twice ────────────────────
    #    A three-input gate whose second and third inputs evaluate to the same wire is a band
    #    overflow in the compiler, not a legal operation.  Caught here rather than as a confusing
    #    self-conflict below — and caught at all only because the VM evaluates the index
    #    expressions instead of trusting the band names.
    for e in events:
        if len(set(e.qubits)) != len(e.qubits):
            raise VMError(
                "AliasedSites",
                f"{e.kind} at cycle {e.start} names {sorted(e.qubits)} — a site appears twice, "
                f"so two of its operands are the same physical wire",
            )

    # ── ownership: a sweep over per-qubit intervals ──────────────────────────
    by_qubit: dict[int, list[tuple[int, int, str]]] = {}
    for e in events:
        for q in e.qubits:
            by_qubit.setdefault(q, []).append((e.start, e.end, e.kind))
    for q, iv in by_qubit.items():
        iv.sort()
        for (s1, e1, k1), (s2, e2, k2) in zip(iv, iv[1:]):
            if s2 < e1:
                raise VMError(
                    "ResourceConflict",
                    f"qubit {q} held by {k1} over [{s1},{e1}) and by {k2} over [{s2},{e2})",
                )

    check_board(M, len(by_qubit))

    # ── CAUSALITY: does the data each operation needs actually exist? ────────
    _check_factory_ownership(M, events)
    from .causality import check as _causality_check
    _causality_check(M, events)

    horizon = max(e.end for e in events)

    # ── occupancy: a boundary sweep ──────────────────────────────────────────
    #
    # ⚠ THIS REPLACED A PER-CYCLE SCAN, AND THE REASON MATTERS.  The first version sampled every
    # cycle and rescanned every event at each one: O(cycles x events).  At an RSA-2048 trip count
    # that is 5.7M cycles x 32,760 events and the VM simply never returns — the oracle was useless
    # at exactly the scale it was built to check.
    #
    # The fix is NOT a periodicity shortcut.  Every event is still expanded; occupancy is merely
    # piecewise constant between event boundaries, so the boundaries are the only places anything
    # can change.  The sweep is exact, and the cross-check and round-trip agree with the old loop
    # on every case they both complete.
    delta: dict[int, dict[int, int]] = {}  # time -> qubit -> +1 / -1
    logical_delta: dict[int, int] = {}
    kind_delta: dict[str, dict[int, int]] = {}
    events_by_kind: dict[str, int] = {}
    for e in events:
        events_by_kind[e.kind] = events_by_kind.get(e.kind, 0) + 1
        kd = kind_delta.setdefault(e.kind, {})
        kd[e.start] = kd.get(e.start, 0) + 1
        kd[e.end] = kd.get(e.end, 0) - 1
    for e in events:
        for q in e.qubits:
            delta.setdefault(e.start, {})[q] = delta.setdefault(e.start, {}).get(q, 0) + 1
            delta.setdefault(e.end, {})[q] = delta.setdefault(e.end, {}).get(q, 0) - 1
        if e.logical:
            logical_delta[e.start] = logical_delta.get(e.start, 0) + 1
            logical_delta[e.end] = logical_delta.get(e.end, 0) - 1

    marks = sorted(delta)
    held: dict[int, int] = {}  # qubit -> how many events currently hold it (0 or 1 after the
    #                            conflict check above, but counted so the sweep stands alone)
    live_count = 0
    live_logical = 0
    peak_q = peak_logical = peak_syn = 0

    for t in marks:
        for q, dq in delta[t].items():
            before = held.get(q, 0)
            after = before + dq
            held[q] = after
            if before == 0 and after > 0:
                live_count += 1
            elif before > 0 and after == 0:
                live_count -= 1
        live_logical += logical_delta.get(t, 0)
        peak_q = max(peak_q, live_count)
        peak_logical = max(peak_logical, live_logical)

    # ── ⚠ D2.  SYNDROME IS CHARGED ON EVERY ALLOCATED PATCH, NOT ONLY BUSY ONES. ────────────
    #
    # This used to be `live_count * checks_per_round`, where "live" meant held by an operation at
    # that instant.  A surface-code patch is not like that: it is measured every round whether or
    # not an op names it, or it silently accumulates errors.  GE2021 budgets logical error over
    # patches KEPT for the whole computation (L902, L911-913), not over busy ones.
    #
    # On RSA-2048 Shor the difference was 2,912 vs 7,459,816 checks/cycle — a factor of 2,562 —
    # and because BOTH engines shared the same wrong model, `difftest` structurally could not see
    # it.  It took reading the paper.
    #
    # There is no alloc/free in the IR, so the allocated set is constant and so is the load.  That
    # collapses the decoder analysis from a segment integration to one comparison.
    patches = allocated_patches(M, len(by_qubit))
    peak_syn = checks_for(M, patches)       # ⚠ N1: whole blocks, not per-logical
    if M.syndrome_bandwidth is not None and peak_syn > M.syndrome_bandwidth:
        raise VMError(
            "SyndromeOverflow",
            f"{peak_syn:,} checks/cycle over all {patches:,} allocated patches exceeds the link "
            f"capacity of {M.syndrome_bandwidth:,}")

    S = M.decoder_service
    if S is not None and peak_syn > S:
        rate = peak_syn - S
        Q = M.decoder_queue if M.decoder_queue is not None else 0
        raise VMError(
            "DecoderOverflow",
            f"{peak_syn:,} checks/cycle arrive against a service of {S:,}; the backlog grows by "
            f"{rate:,} per cycle and passes the queue of {Q:,} at cycle {Q // rate + 1:,}")

    peak_by_kind: dict[str, int] = {}
    for kind, kd in kind_delta.items():
        live = pk = 0
        for _t, dv in sorted(kd.items()):
            live += dv
            pk = max(pk, live)
        peak_by_kind[kind] = pk

    check_factories(M, peak_by_kind)

    return Report(
        qubit_cycles=sum(len(e.qubits) * (e.end - e.start) for e in events),
        peak_by_kind=peak_by_kind,
        events_by_kind=events_by_kind,
        peak_qubits=peak_q,
        distinct_qubits=len(by_qubit),
        total_cycles=horizon,
        events=len(events),
        syscalls=sum(1 for e in events if e.kind in SYSCALLS),
        peak_syndrome_per_cycle=peak_syn,
        peak_live_logical=peak_logical,
    )


def effective_factory_period(M: "Machine") -> "int | None":
    """Delivery interval after retries.  `None` if no bank is declared."""
    if M.factory_period is None:
        return None
    num, den = M.factory_success_num, M.factory_success_den
    if num is None or den is None or num <= 0:
        return M.factory_period
    return -(-(M.factory_period * den) // num)


def bank_tiles(M: "Machine") -> int:
    """Logical tiles the magic-state bank occupies.  Zero only if nothing is declared."""
    if M.factory_count is None or M.factory_tiles_each is None:
        return 0
    return M.factory_count * M.factory_tiles_each


def allocated_patches(M: "Machine", distinct: int) -> int:
    """Every logical patch that EXISTS, program sites plus the factory bank.

    ⚠ There is no alloc/free in the IR, so a named site exists for the whole run.  This is the
    figure that must be charged for board AND for syndrome — an idle patch is still measured every
    round or it silently accumulates errors.

    Three terms, because GE2021's board has three: the program's own patches, the distillation
    bank, and the routing/fixup area between them."""
    return distinct + bank_tiles(M) + (M.routing_tiles or 0)


def physical_for(M: "Machine", tiles: int) -> int:
    """Physical qubits `tiles` logical qubits cost, IN WHOLE BLOCKS.

    ⚠ This was `tiles * M.qubits_per_logical` everywhere, which is right only when a block hosts one
    logical qubit.  A block code is allocated whole — you cannot buy 5/12 of a `[[144,12,12]]` block
    — and rounding is UP so the board is never under-charged.  Mirrors Lean's
    `SysProg.physicalQubits`; for every surface preset (`logical_per_block = None`) the two agree
    exactly, which is why no shipped figure moves."""
    k, n = M.logical_per_block, M.qubits_per_block
    if not k or not n:
        return tiles * M.qubits_per_logical
    return -(-tiles // k) * n


def checks_for(M: "Machine", tiles: int) -> int:
    """Syndrome checks per round that `tiles` logical qubits cause, IN WHOLE BLOCKS.

    ⚠ N1 — THE BLOCK FIX LANDED ON SPACE AND NOT ON SYNDROME, and syndrome is the quantity the
    classical-service findings are built from.  `peak_syn` was `allocated_patches × checks_per_round`
    with `checks_per_round` a PER-LOGICAL figure (`⌈(n−k)/k⌉` = 7 on the shipped qLDPC preset).  But
    a `[[1122, 148]]` block measures all `n − k` = 974 stabiliser generators every round whether the
    program uses 1 of its logical qubits or 148.  Measured under-charge: **139× at one logical qubit
    used**, 27.8× at five, and it is NON-MONOTONE — 0.9× (over) at exactly 148, then 1.9× under at
    149.  Same shape as the round-1 busy-only-vs-allocated defect (2,562×), one level up, and in the
    same flattering direction.

    Reads the DECLARED `checks_per_block`; falls back to `k × checks_per_round` only when a block is
    declared without one, and that fallback is an over-charge, not an identity — it inverts a
    ceiling.  For every surface preset (`logical_per_block = None`) this is the old expression,
    unchanged."""
    k = M.logical_per_block
    if not k:
        return tiles * M.checks_per_round
    per_block = M.checks_per_block or (k * M.checks_per_round)
    return -(-tiles // k) * per_block


# ⚠ THESE NAMES ARE A SHARED INTERFACE, AND THE `_` PREFIX SAID THE OPPOSITE.
# `summary.py` imports the board/factory checks from here and `parallel.py` imports the analysis
# helpers from `summary.py`.  Sharing them is the DESIGN — it is what keeps the fault ORDER
# identical between the two engines, which is the premise of `difftest`'s fault-kind comparison.
# Marking them private was the bug: everywhere else in this codebase the `_` prefix is load-bearing
# documentation meaning "internal, may change freely", and here it claimed exactly the opposite of
# what the design intends.  A reader would reasonably have "cleaned up" a cross-engine invariant.
# ⚠ A full checks.py / analysis.py split is the remaining step; the names are public first because
# that is the part that was actively misleading.


def check_board(M: "Machine", distinct: int) -> None:
    """⚠ CHECKED EARLY, AND DELIBERATELY.  A board that cannot hold the program is a more
    fundamental fault than anything about its schedule, and it depends only on the site count.
    Running it late meant the wide-magic-band variant refused with an internal profile limit
    instead of saying the obvious thing: it does not fit the device."""
    if M.physical_qubits is not None:
        tiles = allocated_patches(M, distinct)
        need = physical_for(M, tiles)
        if need > M.physical_qubits:
            raise VMError(
                "BoardOverflow",
                f"{distinct:,} program patches + {bank_tiles(M):,} factory tiles = {tiles:,} "
                f"logical = {need:,} physical, but the device has {M.physical_qubits:,}"
                + (f" ({M.qubits_per_logical:,} per logical qubit)" if not M.logical_per_block else
                   f" (⌈{tiles:,}/{M.logical_per_block}⌉ whole blocks of "
                   f"{M.qubits_per_block:,})"))


def check_provenance(M: "Machine", prog) -> None:
    """⚠ A7.  A LISTING COMPILED FOR ONE MACHINE MUST NOT BE PRICED ON ANOTHER.

    A schedule's literals — block spacing, loop periods — are computed at a particular distance,
    reaction and bank size.  Nothing recorded which, so `shor_full.sysprog` (emitted at d=27,
    react=10, F=1) ran against a d=51 machine and was priced without complaint.  `MergeTooShort`
    cannot catch it: `request_magic` leaves no measurement record, so the distance never enters.

    Only fields the listing actually declares are checked, and a listing with no header is not
    checked at all — which is stated rather than silent, because a hand-written listing is in scope
    by design and cannot be expected to carry provenance it never had.

    ⚠ AND IT IS DELIBERATELY ASYMMETRIC ON THE BANK SIZE.  A mismatched DISTANCE is wrong in both
    directions: the merge lengths and the periods are both computed from `d`, so neither machine's
    schedule describes the other.  A mismatched FACTORY COUNT is not.  A listing compiled for FEWER
    factories spaces its draws further apart than the bank requires — conservative, still correct,
    and rejecting it would repeat exactly the over-strictness that made `MergeTooShort` refuse a
    published architecture.  Only the unsafe direction faults, and the safe one is already covered:
    a listing compiled for MORE factories than the bank has draws faster than it can deliver, which
    the supply ledger catches as `MagicNotReady`."""
    # ⚠ SEAM 2, CLOSED.  The compiler derives its periods from `Compile.opHold`; this VM checks
    # ownership against `Machine.durations`.  Both documents recorded that the two are "maintained
    # by hand across a language boundary" and that "nothing checks that they agree" — a promise,
    # not a check.  The listing now CARRIES the compiler's table and this compares it entry by
    # entry.  It found a real defect on its first run, in the Lean half: `opHold .pauliFrameUpdate`
    # was 0, a zero-duration occupancy, which is exactly the cheat `VM.Occ.OK` forbids.
    holds = getattr(prog, "holds", None)
    if holds:
        for kind, want in sorted(holds.items()):
            have = M.durations.get(kind)
            if have is not None and have != want:
                raise VMError(
                    "ScheduleMismatch",
                    f"this listing was compiled with `{kind}` holding {want} cycles but the machine "
                    f"declares {have}; the period the compiler derived and the occupancy this VM "
                    f"checks are then computed from different duration models")

    prov = getattr(prog, "provenance", None)
    if not prov:
        return
    want_d, have_d = prov.get("d"), M.distance
    if want_d is not None and have_d is not None and want_d != have_d:
        raise VMError(
            "ScheduleMismatch",
            f"this listing was compiled at d={want_d} but the machine declares d={have_d}; its "
            f"merge lengths and loop periods are literals computed at d={want_d} and do not "
            f"describe this machine")
    want_f, have_f = prov.get("factories"), M.factory_count
    if want_f is not None and have_f is not None and want_f > have_f:
        raise VMError(
            "ScheduleMismatch",
            f"this listing was compiled for a bank of {want_f} factories but the machine declares "
            f"{have_f}; its draws are spaced for a bank that delivers faster than this one")


def _check_factory_ownership(M: "Machine", events) -> None:
    """⚠ D4.  `factory=N` was parsed and then consumed by nothing, so three simultaneous
    `request_magic factory=0` were accepted — while the analogous `[q[0], q[0]]` is caught as
    `AliasedSites`.  GE2021's factories are POSITIONS: "14 ... laid out into 2 rows of 7"
    (L800-802).  Same ownership sweep, different namespace.

    ⚠ A8.  DOUBLE-BOOKING WAS CHECKED; MEMBERSHIP WAS NOT.  `request_magic factory=999` against a
    machine declaring one factory passed BOTH engines — the operand named a position the bank does
    not have, and nothing objected.  The compiled listing names `factory=0..7` while the preset it
    is priced on declares `factory_count = 1`, so this was live on a shipped artifact, not a
    hypothetical.  An index out of the declared range is now `FactoryOutOfRange`.  Undeclared
    `factory_count` still means NOT DECLARED and skips the check, as for every capacity."""
    by_factory: dict = {}
    for e in events:
        f = e.param("factory")
        if f is None:
            continue
        # ⚠ N6.  THE INTERVAL IS THE CONSUMER'S HOLD, NOT THE POSITION'S OCCUPANCY, and those are
        # different quantities.  A `request_magic` holds its WIRES for `d + 2` = 29 cycles, but the
        # factory that made the state is busy for a whole delivery period (135 at F = 1).  So three
        # draws on `factory=0` at cycles 0/40/80 are accepted here — one position serving three
        # requests inside a single delivery period — and only the aggregate supply ledger notices,
        # and only when the warm start is small enough to bite.
        #
        # Deliberately NOT tightened to `factory_period`: that would be a second, independent rate
        # model beside `check_magic_supply`, and two models of the same quantity is how the 894x
        # decoder confusion happened.  The ledger is the rate authority; this check is about
        # POSITIONS, and that is now what it says it is rather than implying it enforces the rate.
        if M.factory_count is not None and not 0 <= f < M.factory_count:
            raise VMError(
                "FactoryOutOfRange",
                f"{e.kind} at cycle {e.start} names factory {f}, but the bank declares "
                f"{M.factory_count:,} factories (valid indices 0..{M.factory_count - 1})")
        by_factory.setdefault(f, []).append((e.start, e.end))
    for f, iv in by_factory.items():
        iv.sort()
        for (s1, e1), (s2, e2) in zip(iv, iv[1:]):
            if s2 < e1:
                raise VMError(
                    "FactoryConflict",
                    f"factory {f} is held over [{s1},{e1}) and again over [{s2},{e2}); a factory "
                    f"is one position and cannot serve two OVERLAPPING requests. ⚠ This is the "
                    f"consumer's hold, not the delivery period — the RATE is the supply ledger's "
                    f"job, not this check's")


def check_factories(M: "Machine", peak_by_kind: dict) -> None:
    # ⚠ `FactoryStarved` DELETED — it became UNREACHABLE when A8 added the membership check, and an
    # unreachable check is a claim, not a check.  It compared peak concurrent `request_magic`
    # against `factory_count`.  Now: every `request_magic` must carry a `factory=` operand (the
    # grammar requires it); `_check_factory_ownership` rejects an index outside `[0, factory_count)`
    # as `FactoryOutOfRange`; and it rejects two CONCURRENT requests naming the same index as
    # `FactoryConflict`.  So at any instant the concurrent requests carry DISTINCT indices drawn
    # from a set of size `factory_count` — hence their count is at most `factory_count`, and the
    # old comparison can never be violated.  Verified: on a 2-factory bank, indices (0,1,2) give
    # `FactoryOutOfRange` and (0,1,0) give `FactoryConflict`; there is no third case.
    # Both guards are gated on `factory_count is not None`, so an undeclared bank still checks
    # nothing and nothing is silently gained.
    # ⚠ D3.  THE SAME SHAPE, ONE NAMESPACE OVER.  Routing was charged as AREA (it enters
    # `allocated_patches`, hence the board and the syndrome rate) and never as CONTENTION — yet in
    # GE2021's layout the routing region is the contended thing.  `peak_by_kind['transit']` is
    # concurrent transit ops in BOTH engines and `difftest` already compares `peak_by_kind` field by
    # field, so this needs no new arithmetic and cannot make them disagree.  It lives in this SHARED
    # function on purpose: `summary` imports it and both engines call it last, so the fault ORDER
    # difftest also compares stays identical.
    #
    # ⚠ WHAT THIS DOES NOT CHECK: whether a corridor can REACH a given patch.  That is geometry and
    # this IR has no notion of a route — `ResourceKernel.canMerge` says as much about its own
    # reaching conjunct.  A count is checkable; a geometry is not, and the difference is stated
    # rather than blurred.
    if M.routing_channels is not None:
        want = peak_by_kind.get("transit", 0)
        if want > M.routing_channels:
            raise VMError(
                "RoutingCongestion",
                f"{want:,} logical qubits are in transit at once but the machine declares "
                f"{M.routing_channels:,} routing channel(s)")


def free_names(prog, bound: frozenset = frozenset()) -> set:
    """Every parameter the program reads that no enclosing loop binds.

    ⚠ WHY THIS EXISTS.  `Expr.eval` returns 0 for an unbound name, deliberately, because Lean's
    `IdxExpr.eval` does — if they disagreed the cross-check would be meaningless.  But a silent 0 in
    an INDEX is a wrong answer wearing a right answer's clothes: it collapses a whole band onto
    offset zero.  That is not hypothetical.  `roundtrip.py` bound `N` but not `A`, so the magic band
    `q[R + T + A + k]` silently became `q[R + T + k]` and landed on top of the work band.
    Reporting a fault beats reproducing Lean's shrug."""
    out: set = set()
    for item in prog:
        if isinstance(item, Op):
            for q in item.qubits:
                if isinstance(q, Expr):
                    out |= q.vars() - bound
            if isinstance(item.at, Expr):
                out |= item.at.vars() - bound
            # ⚠ THE OPERANDS COUNT TOO, and leaving them out was not cosmetic.  `adaptive=ZZ` with
            # `ZZ` unbound reads 0, which SILENTLY TURNS OFF the reaction check for that op; the
            # expander then passed a program the summarizer faulted.  `rounds=ZZ` reads 0 the same
            # way and makes `decode_syndrome` retire an unchecked count.
            for _k, v in item.params:
                if isinstance(v, Expr):
                    out |= v.vars() - bound
        elif isinstance(item, Loop):
            for e in (item.lo, item.hi, item.period):
                if isinstance(e, Expr):
                    out |= e.vars() - bound
            out |= free_names(item.body, bound | {item.var})
    return out
