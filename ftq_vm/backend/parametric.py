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
  DecoderOverflow       the decoder backlog passes its queue INSIDE the program's horizon
  RoutingCongestion     more lattice-surgery corridors open at once than the machine declares

Exit codes follow the existing CLI: 0 pass, 1 violation.

⚠ THE MACHINE IS NOT DECLARED HERE.  `Machine` is a DERIVED VIEW of `system_params.SystemParams`,
which is the single declaration; `preset()` looks one up and derives it.  Twenty-nine fields used to
live in this file beside eight more in `reaction.py`, with the same physical quantities in both and
converted by hand — the 894x decoder discrepancy, the 140-vs-135 factory latency and the
delivery-period-as-wire-hold all came out of that.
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
    #: ⚠ SUPERSEDED BY `alloc_ancilla`, AND IT WAS A STUB.  `request_ancilla` cost ONE cycle on
    #: every preset, was emitted by nothing, appeared as an OP in none of the seventeen listings
    #: (the grep hits are all `# holds` header lines), and enforced nothing — six places in this
    #: codebase say "the IR has no alloc/free". A free, unenforced allocation is not a model of
    #: allocation. Kept parseable so a legacy listing gives a pointed error rather than
    #: "unknown opcode".
    "request_ancilla": (set(), set()),
    #: **ALLOCATE FRESH ANCILLA.** Reset to a known state and bring into position — the operation a
    #: QEC schedule performs constantly, because ancilla are recycled rather than provisioned once.
    #: Costs `alloc_latency_base + alloc_latency_per_qubit x n`, and is REQUIRED: on a machine that
    #: declares what allocation costs, touching a qubit that is not currently fresh is a fault.
    "alloc_ancilla": (set(), set()),
    "request_magic": ({"factory"}, {"factory"}),
    "decode_syndrome": ({"rounds"}, {"rounds"}),
    "pauli_frame_update": (set(), set()),
    #: ⚠ THE VIRTUAL ROUTING SYSCALL.  "Bring these qubits together so a joint operation on them is
    #: permitted."  It is deliberately MECHANISM-FREE: the VM never learns whether the hardware
    #: shuttles atoms, transports ions, or synthesises a SWAP chain, and it must not, because the
    #: moment a cost depends on HOW, it depends on WHERE, and a position-dependent cost cannot be
    #: lifted over a loop.  That lifting is the only reason the summarizer can price RSA-2048.
    #:
    #: On neutral atoms / trapped ions this is physical transport.  On superconducting hardware,
    #: where nothing moves, it absorbs the entire SWAP network that would be needed to make the
    #: operands adjacent.  One opcode, every architecture, no geometry.
    "route": (set(), set()),
}
#: Accepted on any opcode.
UNIVERSAL_OPERANDS = {"adaptive"}


@dataclass(frozen=True)
class Band:
    """A contiguous run of CLASSICAL MEASUREMENT RECORDS, named in the program text.

    ⚠ THIS EXISTS BECAUSE THE AST HAD NO SYNDROME BIT IN IT AT ALL.  `SysOp` carried
    `qubits : List IdxExpr` and `decodeSyndrome (rounds : IdxExpr)` — a set of wires and a round
    COUNT.  Neither is data.  So every statement the VM made about what a decoder ingests was
    reconstructed from MACHINE parameters (`rounds x patches x checks_per_round`), and a
    reconstruction is not a verification: it reports the number the model assumes, whatever the
    program actually does.  `peak_syndrome_per_cycle` had the same shape one level up — it is
    `allocated_patches x checks_per_round`, board AREA, and it is provably invariant to the decode
    ops (8x swing in decoder input, bit-identical figure).

    A band is `base ..< base + len` in one record namespace.  `len` is an `Expr` read from the
    LISTING, so the decoder's input size is a syntactic property of the program: an instruction that
    names two records transmits two bits, and one that names none transmits none — whatever the code
    distance is.  Nothing here consults `Machine`.
    """

    base: object          # Expr | int — first record index
    length: object        # Expr | int — HOW MANY records.  The bit count, syntactically.

    def bits(self, env: dict) -> int:
        n = _ev(self.length, env)
        if n < 0:
            raise VMError("BadProgram", f"record band has negative length {n}")
        return n

    def pretty(self) -> str:
        b = self.base.pretty() if isinstance(self.base, Expr) else str(self.base)
        n = self.length.pretty() if isinstance(self.length, Expr) else str(self.length)
        return f"s[{b}:{n}]"


@dataclass(frozen=True)
class Op:
    """One system call.

    ⚠ `params` EXISTS BECAUSE IT WAS MISSING.  The parser used to read `rounds=27` and
    `factory=0` and throw them away, so `rounds=27` and `rounds=999999` produced identical ops and
    no check could ever see the difference.  Lean carries these operands
    (`SysOpKind.decodeSyndrome (rounds : IdxExpr)`) and prints them; discarding them made the
    round trip lossy.  They now survive, and `decode_syndrome`'s round count is CHECKED.

    ⚠ `writes` / `reads` ARE THE SYNDROME DATA, AND THEY ARE OPERANDS.  An operation that extracts
    syndrome DECLARES the records it produces (`-> [s[b:n]]`); a decode DECLARES the records it
    consumes (`<- [s[b:n]]`).  The decoder's input size is the total declared length of `reads` —
    read off the AST and never reconstructed from the code distance.  An op that declares neither
    moves no classical data, and the checker says so instead of imputing a volume to it."""

    kind: str
    qubits: tuple  # ints, Expr, or callables env -> int
    at: object  # int, Expr, or callable env -> int
    logical: bool = False  # does this bring a logical qubit online?
    params: tuple = ()  # (name, value) pairs; value is an Expr or an int
    writes: tuple = ()  # Band... — measurement records this op PRODUCES
    reads: tuple = ()   # Band... — measurement records this op CONSUMES
    #: ⚠ QUBITS THIS OP DESTROYS, NAMED.  A lattice-surgery merge consumes its ANCILLA and leaves
    #: its DATA patches intact, and no rule keyed on the OPCODE can tell those apart — `measure`
    #: does both at once.  The blanket rule this replaces (`ALLOC_CONSUMING = {"measure"}`) made
    #: every data patch stale after every merge, so a correct schedule would have had to re-prepare
    #: its data register mid-computation.  Which operand dies is a property of the program, so the
    #: program says it.
    consumes: tuple = ()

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
    """The DERIVED VIEW of a `system_params.SystemParams` that both engines read.

    ⚠ THIS IS NOT WHERE PARAMETERS ARE DECLARED, AND IT USED TO BE.  Twenty-nine fields lived here
    and eight more lived in `reaction.ReactionModel`, with the same physical quantities appearing in
    both and converted by hand — which produced a 894x decoder discrepancy, a 140-vs-135 factory
    latency and a `request_magic` duration that was the bank's delivery period.  `SystemParams` is
    now the single declaration; every shipped preset is `SystemParams.machine`, and `params` points
    back at the record this was derived from.

    A `Machine` built directly (the fault-table tests, `crosscheck_shor`, `roundtrip`) carries
    `params = None`.  That is deliberate: those construct a machine to exercise ONE check, and
    forcing them through a full declaration would test the declaration rather than the check.
    `tests/test_parameter_sensitivity.py` guards the other direction — it perturbs `SystemParams`
    and requires every field to move something.

    Durations live HERE, never in the program."""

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
    #: ⚠ THE ROUTING COST MODEL, as an affine function of the GROUP SIZE: `base + per_qubit x n`.
    #: `base is None` means NOT DECLARED, and a `route` on such a machine is `ZeroDuration`.
    routing_latency_base: int | None = None
    routing_latency_per_qubit: int = 0
    #: ⚠ WHAT IT COSTS TO MAKE AN ANCILLA FRESH: `base + per_qubit x n`.  Reset is per qubit, so the
    #: slope is where most of it lives.  `None` = NOT DECLARED, and the allocation discipline is
    #: then not enforced — a machine that has not said what a reset costs is not claiming it is
    #: free, it is declining to model it.
    alloc_latency_base: int | None = None
    alloc_latency_per_qubit: int = 0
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
    #: The `SystemParams` this view was derived from, or `None` for a hand-built machine.
    #: ⚠ NOT A PARAMETER.  It is a back-reference, so a report can name the declaration a figure
    #: came from and `check_layering`-style guards can tell a derived machine from an ad-hoc one.
    params: object | None = None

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

    def dur_of(self, kind: str, sites: int) -> int:
        """Cycles an operation occupies, given HOW MANY qubits it names.

        ⚠ EVERY OPCODE BUT `route` IGNORES `sites`, AND `route` MUST NOT.  Bringing `n` qubits
        together is not the same job as bringing two: the cost of the transport (atoms, ions) or of
        the SWAP network that makes them mutually adjacent (superconducting) grows with the size of
        the group.  Modelling it as a constant would make `route [q0..q99]` as cheap as
        `route [q0, q1]`, which is the kind of free lunch this VM exists to refuse.

        The shape is affine and DECLARED — `base + per_qubit x n` — so a machine states its routing
        cost model rather than inheriting ours.  `per_qubit = 0` recovers a flat latency."""
        if kind == "alloc_ancilla":
            base = self.alloc_latency_base
            if base is None:
                raise VMError(
                    "ZeroDuration",
                    "this listing allocates ancilla, but the machine declares no allocation cost "
                    "model (`alloc_latency_base` is None); a reset of no duration would be free")
            return base + self.alloc_latency_per_qubit * sites
        if kind == "route":
            base = self.routing_latency_base
            if base is None:
                # ⚠ RAISE, DO NOT RETURN 0.  Returning 0 bypassed the guard `dur` applies to every
                # other opcode, so a `route` on a machine that declares no routing cost was accepted
                # as a FREE, ZERO-LENGTH operation — an interval that overlaps nothing, which is
                # precisely the cheat `ZeroDuration` exists to block.  Caught by
                # `test_undeclared_routing_latency_declares_nothing`.
                raise VMError(
                    "ZeroDuration",
                    "this listing routes, but the machine declares no routing cost model "
                    "(`routing_latency_base` is None); a route of no duration would be a free move")
            return base + self.routing_latency_per_qubit * sites
        return self.dur(kind)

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


#: Cycles ONE CCZ factory takes to deliver ONE state AT THE GE2021 HEADLINE DISTANCE.
#:
#: ⚠ THIS IS A d = 27 VALUE, NOT A CONSTANT, AND IT WAS USED AT EVERY DISTANCE.  It is
#: `logical_factory_dimensions` evaluated at (d1, d2) = (15, 27): `depth(5) × d(27) = 135`.  The
#: latency grows LINEARLY with `d` — 255 at d = 51, 505 at d = 101 — so a distance sweep built on
#: this constant is wrong by up to 3.7×, and `d51-derived` shipped with the d = 27 value.
#: `factory_geometry.ccz_latency_cycles(d)` is the real quantity; this name is kept only because
#: the d = 27 figure appears throughout the documents and in `crosscheck_shor`/`roundtrip`.
CCZ_FACTORY_CYCLES = 135


def _durations(d: int, factories: int = 1, reaction_cycles: int = 10) -> dict:
    """The shipped surface-code hold table.  ⚠ A FORWARDER, NOT A SECOND DEFINITION.

    This function used to BUILD the table while `_surface` built it again, so `roundtrip.py`'s
    harness and every priced figure read two copies of one quantity — the defect class this whole
    refactor exists to remove.  The definition is `system_params.surface_holds`; this name survives
    only because `roundtrip.py` calls it, and `factories` / `reaction_cycles` survive only so that
    call does not have to change.  Neither is read: the bank size lives in `factory_latency` and the
    reaction in `resolve_cycles`, where each can be enforced instead of hiding inside an occupancy."""
    from .system_params import surface_holds
    return surface_holds(d)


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


def preset(name: str) -> "Machine":
    """The named machine, as the DERIVED VIEW of its one declaration.

    ⚠ THE PRESETS MOVED TO `system_params.py` AND THE CONSTRUCTORS WENT WITH THEM.  `_surface` and
    `_qldpc` used to build a `Machine` directly from a distance, which meant every quantity a preset
    needed had to be a `Machine` field — including four (`factory_period`, `syndrome_bandwidth`,
    `decoder_service`, `qubits_per_logical`) that are computable from others and so could drift
    away from them.  They are `@property`s of `SystemParams` now, and this function is a lookup."""
    from .system_params import PRESETS
    if name not in PRESETS:
        raise VMError("BadMachine", f"unknown machine {name!r}; have {', '.join(PRESETS)}")
    return PRESETS[name].machine


def preset_params(name: str):
    """The named machine's DECLARATION, for anything that must perturb a parameter rather than
    read a derived view — `tests/test_parameter_sensitivity.py` and the diagnostic."""
    from .system_params import PRESETS
    if name not in PRESETS:
        raise VMError("BadMachine", f"unknown machine {name!r}; have {', '.join(PRESETS)}")
    return PRESETS[name]


def preset_names() -> list:
    from .system_params import PRESETS
    return list(PRESETS)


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
    #: ⚠ THE CLASSICAL DATA THIS EVENT MOVES, evaluated from the bands the LISTING declares.
    #: Not reconstructed from `checks_per_round`: an event that declares no bands moves no bits.
    write_bits: int = 0      # parity bits PRODUCED
    read_bits: int = 0       # parity bits HANDED TO A DECODER
    consumes: tuple = ()     # wires this op DESTROYS, evaluated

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
            d = M.dur_of(item.kind, len(item.qubits))
            yield Event(item.kind, tuple(_ev(q, env) for q in item.qubits), start, start + d,
                        item.logical,
                        tuple((k, _ev(v, env)) for k, v in item.params),
                        start + d + M.resolve(item.kind),
                        sum(b.bits(env) for b in item.writes),
                        sum(b.bits(env) for b in item.reads),
                        tuple(_ev(q, env) for q in item.consumes))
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
    #: ⚠ PARITY BITS THE PROGRAM ACTUALLY HANDS ITS DECODERS, summed over every `<- [s[b:n]]` the
    #: listing declares.  This is the field whose ABSENCE was the defect: `peak_syndrome_per_cycle`
    #: is `allocated_patches x checks_per_round`, board AREA, and is provably invariant to the
    #: decode ops (measured: an 8x swing in decoder input left it bit-identical).  A program that
    #: declares no record bands reports ZERO here — the honest answer, and the one that makes the
    #: gap against `syndrome_produced_bits` visible instead of imputed.
    decoded_parity_bits: int = 0
    #: Parity bits the program's own extraction instructions declare they PRODUCE.  Same rule.
    extracted_parity_bits: int = 0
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
    #: Peak concurrent lattice-surgery corridors (`routing_load`).  ⚠ REPORTED, not only checked:
    #: `routing_channels` was previously reachable ONLY through a fault, so a listing that used no
    #: routing and a listing that used all of it produced identical reports.  A capacity whose
    #: DEMAND is never printed cannot be sized against, and `difftest` compares this field by field.
    peak_routing: int = 0


#: ⚠ `route` AND `alloc_ancilla` ARE DELIBERATELY ABSENT.  This set is what the reported
#: "syscalls" figure counts, and it means CALLS THAT DRAW FROM A SUPPLY — a magic state, a
#: patch, a decode.  A route draws nothing; a reset returns a wire the program already owns.
#: Counting them here would silently redefine a headline number (297,700,515,840) rather than
#: move it, and would break `Compile.schedStmt_syscalls`, which equates this walk to the
#: lowering's MAGIC count.  Their cost is charged as LATENCY, which is where it belongs.
SYSCALLS = {"request_ancilla", "request_magic", "decode_syndrome"}

#: Opcodes that can occupy a lattice-surgery corridor.  `gate1q` and `pauli_frame_update` are
#: single-patch or classical; `decode_syndrome` is classical; `request_ancilla` provisions a patch
#: rather than joining two.
ROUTING_MERGE_KINDS = frozenset({"gate2q", "measure", "request_magic", "transit", "route"})


#: Operations that physically touch their operands, and therefore need them to exist in a known
#: state.  `decode_syndrome` and `pauli_frame_update` are classical bookkeeping on records already
#: produced, so they are excluded: a decode of a consumed ancilla's syndrome is exactly what a
#: recycling schedule does.
#: ⚠ `request_ancilla` IS IN THIS SET DESPITE BEING RETIRED, and that is the point: it is
#: `logical=True`, it holds a wire, and it lands in `distinct_qubits` and hence in the board
#: area — so leaving it out let a listing provision arbitrarily many logical qubits, be
#: CHARGED for their area, and never pay the reset latency. Found by an adversarial sweep.
NEEDS_ALLOCATION = frozenset({"gate1q", "gate2q", "measure", "transit", "request_magic",
                              "route", "request_ancilla"})

#: ⚠ RETIRED, AND THE REASON IS PHYSICS.  This was `{"measure"}`: any measure made ALL its operands
#: stale.  That is right for the ancilla of a lattice-surgery merge and WRONG for its data patches,
#: which survive — so a schedule that merged twice on the same data would have been forced to
#: re-prepare its own register, destroying the computation it was carrying.  The opcode cannot carry
#: that distinction because one `measure` does both at once.  Replaced by the per-op `consumes`
#: operand: the program names the wires it destroys.  Kept as an empty set so any stale reference
#: fails loudly rather than silently re-acquiring the old behaviour.
ALLOC_CONSUMING = frozenset()

#: Operations that act JOINTLY on their operands and therefore require them to have been brought
#: together first.  `measure` of several patches is a lattice-surgery merge; `request_magic` joins a
#: data patch to a magic state.  Single-site operations are local by definition and need no route.
NEEDS_COLOCATION = frozenset({"gate2q", "measure", "request_magic", "transit"})


def route_key(qubits) -> tuple:
    """The ZONE a route establishes: the group of qubits it brings mutually together.

    ⚠ A ROUTE LICENSES EVERY SUBSET OF ITS GROUP, NOT ONLY THE WHOLE GROUP.  An earlier version
    keyed on the exact operand set, so `route [A, B, C]` did not permit `gate2q [A, B]` — which is
    backwards: bringing three qubits together is MORE work than bringing two, and it would be
    strange for the more expensive call to license less.  A route pays once to make a group mutually
    operable; any joint operation inside that group is then allowed, and the cost of the group's
    size is charged in the route's own latency (`Machine.dur_of`).

    Membership is what is tracked, not this tuple: a later route naming `A` moves A into a NEW zone
    and leaves B and C in the old one, so `gate2q [B, C]` still works and `gate2q [A, B]` does not.
    Order is irrelevant, so the key is sorted."""
    return tuple(sorted(qubits))


def routing_load(kind: str, sites: int) -> int:
    """Routing channels one operation occupies WHILE IT RUNS.

    ⚠⚠ D3 / N4 — `routing_channels` WAS DECLARED AND UNREACHABLE, which is the same defect class as
    a check no preset enables.  It counted `transit` operations, and not one of the seventeen
    checked-in listings contains a single `transit`: the Shor listings are entirely `request_magic`
    and the Cain-Xu ones entirely `measure` / `decode_syndrome`.  So `RoutingCongestion` was
    differentially tested (48 agreements in 25,000 `late` cases) and could not fire on any shipped
    artifact — tested code that no reported figure depended on.

    ⚠ THE FIX CHARGES ROUTING TO THE OPERATIONS THAT ALREADY EXIST, rather than modelling transport
    the schedule would have to emit.  Say which of the two you did, plainly: THIS IS THE SECOND.  A
    lattice-surgery merge joins patches through the routing region, so an operation that names MORE
    THAN ONE SITE occupies a corridor for its duration; a `transit` occupies one even alone, because
    moving a patch IS using the region.  A single-patch `measure` is transversal, and
    `decode_syndrome`, `request_ancilla` and `pauli_frame_update` are classical or local.

    ⚠ WHAT THIS STILL DOES NOT MODEL, so it is not mistaken for transport: no operation MOVES a
    patch unless the program says `transit`, and none of the shipped listings does.  Whether a
    corridor can REACH a given patch is not expressible in this IR at all — `ResourceKernel.canMerge`
    says as much about its own reaching conjunct — and stays out of scope.  This is a COUNT of
    concurrent merges, not a geometry, and not a route.

    ⚠ ONE CORRIDOR PER OPERATION, NOT PER PATCH PAIR.  A `k`-patch merge arguably needs `k-1`
    corridor segments; that is geometry again, and inventing a second rate model beside this one is
    how the 894x decoder confusion happened.  The count is stated, not tuned."""
    if kind == "transit":
        return 1
    return 1 if (kind in ROUTING_MERGE_KINDS and sites > 1) else 0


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
    route_delta: dict[int, int] = {}
    events_by_kind: dict[str, int] = {}
    for e in events:
        events_by_kind[e.kind] = events_by_kind.get(e.kind, 0) + 1
        kd = kind_delta.setdefault(e.kind, {})
        kd[e.start] = kd.get(e.start, 0) + 1
        kd[e.end] = kd.get(e.end, 0) - 1
        w = routing_load(e.kind, len(e.qubits))
        if w:
            route_delta[e.start] = route_delta.get(e.start, 0) + w
            route_delta[e.end] = route_delta.get(e.end, 0) - w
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

    check_decoder(M, peak_syn, horizon)

    peak_by_kind: dict[str, int] = {}
    for kind, kd in kind_delta.items():
        live = pk = 0
        for _t, dv in sorted(kd.items()):
            live += dv
            pk = max(pk, live)
        peak_by_kind[kind] = pk

    live = peak_route = 0
    for _t, dv in sorted(route_delta.items()):
        live += dv
        peak_route = max(peak_route, live)

    check_routing(M, peak_route)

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
        decoded_parity_bits=sum(e.read_bits for e in events),
        extracted_parity_bits=sum(e.write_bits for e in events),
        peak_live_logical=peak_logical,
        peak_routing=peak_route,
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


# ─────────────────────────────────────────────────────────────────────────────────────────────────
# THE DECODE PAYLOAD.
#
# ⚠ WHY THIS EXISTS: `rounds=` WAS A LEDGER ENTRY, NOT DATA.
#
# `decode_syndrome rounds=r` named a round count and a set of wires.  `causality.check_syndrome_flow`
# checked that `r` equalled the accumulated backlog — a consistency check on a COUNTER.  What no
# check ever looked at is how many parity bits that decode actually has to ingest, so a listing could
# declare `rounds=27` on a distance-27 machine and nothing noticed that the implied volume (27 rounds
# x every stabiliser x every patch) was never carried anywhere.
#
# Two volumes already existed and NEITHER was attached to the opcode:
#   * `checks_for(M, allocated_patches)` — a board-wide per-CYCLE rate (`SyndromeOverflow`);
#   * `reaction.derive(...).checks` — a per-merge volume, used to DERIVE the response time.
# The second is the dangerous one: every adaptive operation in the program waits `resolve_cycles`
# for an outcome, and `resolve_cycles` is computed from an ASSUMED decode shape
# (`distance` rounds x `patches_per_merge` patches).  A program whose decodes are bigger than that
# assumption has a response time the model understates, and until now that was unobservable.
#
# ⚠ AND IT IS DELIBERATELY IN THE SHARED SYNTACTIC PASS.  The payload depends only on `rounds` and
# `len(qubits)`, both of which are properties of the SOURCE, not of an execution.  Putting it here —
# beside `check_provenance`, called by `run` and `summarize` alike — means the expander and the
# summarizer run the same code on the same input and cannot disagree about it.  Every previous
# check that lived twice diverged at least once.
# ─────────────────────────────────────────────────────────────────────────────────────────────────

def decode_input_bits(op: "Op", env: dict) -> int:
    """Parity bits this instruction hands the decoder: THE TOTAL LENGTH OF ITS DECLARED BANDS.

    ⚠ THIS REPLACED A RECONSTRUCTION, AND THE DIFFERENCE IS THE WHOLE POINT.  The previous version
    computed `rounds x checks_for(M, len(op.qubits))` — it reached into the MACHINE for
    `checks_per_round` and multiplied.  That is "assume a decoder takes d^2 - 1 bits per patch per
    round", which is an assumption about the code wearing the costume of a measurement: it reports
    the model's number no matter what the program does, and it would report the same number for a
    program that transmits nothing.

    An instruction that names two records transmits two bits.  One that names none transmits none.
    Nothing below consults `Machine`."""
    return sum(b.bits(env) for b in op.reads)


def extraction_output_bits(op: "Op", env: dict) -> int:
    """Parity bits this instruction PRODUCES — the total declared length of `writes`.  Same rule."""
    return sum(b.bits(env) for b in op.writes)


def walk_ops(prog):
    """Every `Op` in the program, loop bodies included, in source order."""
    for item in prog:
        if isinstance(item, Op):
            yield item
        elif isinstance(item, Loop):
            yield from walk_ops(item.body)


def required_records(M: "Machine", rounds: int, patches: int) -> int:
    """What a `rounds`-round merge over `patches` patches OUGHT to produce for THIS code.

    ⚠ THIS IS A SPECIFICATION, NOT A MEASUREMENT, AND IT IS ONLY EVER USED AS THE RIGHT-HAND SIDE OF
    A COMPARISON.  The program DECLARES how many records it extracts (`-> [s[b:n]]`); this says how
    many the declared code has generators for; `check_extraction_complete` compares them and FAILS
    when they differ.  That is verification — a falsifiable claim about the listing.  Using this
    value *in place of* a declaration would be the assumption the rule forbids.

    Code-general: `checks_for` reads the block structure, so a `[[1122, 148]]` lifted-product block
    is charged all `n - k` = 974 of its generators, not a surface `d^2 - 1`."""
    return rounds * checks_for(M, patches)


def check_extraction_complete(M: "Machine", prog, env: dict) -> None:
    """⚠ IS THE DECLARED SYNDROME COMPLETE FOR THE CODE THE MACHINE DECLARES?

    Fires when an operation declares a record band whose length is not the number of parity bits the
    code actually has generators for — an extraction that measures fewer stabilizers than the code
    has, or a decode handed less than a full merge. Both are silent under-charges of the classical
    system, and both are invisible to a model that reconstructs the volume instead of reading it.

    Skipped when the op declares NO bands: an instruction that moves no classical data is not
    thereby claiming to move a complete one.  That is not a loophole, it is what makes the
    `decoded_parity_bits` figure honest — a program with no record declarations reports ZERO bits
    delivered, loudly, instead of being credited with the volume the code would have produced."""
    if not M.checks_per_round:
        return
    for op in walk_ops(prog):
        # Whichever side the instruction declares: an extraction is judged on what it PRODUCES, a
        # decode on what it is HANDED.  An op declaring neither moves no classical data and is not
        # claiming to move a complete merge.
        bands = op.writes or op.reads
        declared = sum(b.bits(env) for b in bands)
        if not declared:
            continue
        rounds = op.param("rounds", env, default=None)
        if rounds is None:
            continue
        want = required_records(M, rounds, len(op.qubits))
        if declared != want:
            raise VMError(
                "ExtractionIncomplete",
                f"{op.kind} declares {declared:,} syndrome records for {rounds} round(s) over "
                f"{len(op.qubits)} patch(es), but the declared code has "
                f"{M.checks_per_round:,} generators per patch per round, so a complete extraction "
                f"is {want:,} records; {'under' if declared < want else 'over'}-declared by "
                f"{abs(want - declared):,}")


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


def check_decoder(M: "Machine", peak_syn: int, horizon: int) -> None:
    """The decoder plant, as a QUEUE rather than a comparison.

    ⚠⚠ `decoder_queue` WAS DECLARED AND INERT, AND SUBTLY SO.  The gate fired on
    `arrivals > service` alone and used the queue ONLY IN ITS MESSAGE — which read "the backlog
    grows by R per cycle and passes the queue of Q at cycle Q // R + 1" while faulting whether or
    not the run ever reached that cycle.  The check contradicted its own sentence, and perturbing
    `decoder_queue` changed a string and nothing else.

    It now honours the horizon.  With a constant arrival rate against a constant service the backlog
    is `rate x t`, so it passes `Q` at cycle `Q // rate + 1`; a program that ENDS before that cycle
    has not overflowed anything.  That is what a buffer is for, and it is what makes the queue a
    parameter rather than a decoration.

    ⚠ THIS IS A REAL WEAKENING AND IT IS DELIBERATE.  A machine with an enormous queue now accepts
    an over-subscribed decoder for a short run — which is true of real hardware and was previously
    reported as a fault.  What it costs is stated: `DecoderOverflow` is no longer a statement about
    the machine alone, it is a statement about the machine AND the program's length, so the same
    machine can pass a short listing and fail a long one.  `decoder_queue = None` reads as a queue
    of zero and reproduces the old behaviour exactly.

    ⚠ AND IT MAKES THE FAULT DEPEND ON `total_cycles`, WHICH THE TWO ENGINES DERIVE DIFFERENTLY —
    the expander from `max(e.end)`, the summarizer from `max(bounds_of(start) + dur)`.  `difftest`
    already compares that field on every non-faulting case, so a divergence is caught rather than
    hidden; it is now caught as a fault disagreement too, which is strictly louder."""
    S = M.decoder_service
    if S is None or peak_syn <= S:
        return
    rate = peak_syn - S
    Q = M.decoder_queue if M.decoder_queue is not None else 0
    breach = Q // rate + 1
    if breach > horizon:
        return
    raise VMError(
        "DecoderOverflow",
        f"{peak_syn:,} checks/cycle arrive against a service of {S:,}; the backlog grows by "
        f"{rate:,} per cycle and passes the queue of {Q:,} at cycle {breach:,}, inside the "
        f"program's {horizon:,} cycles")


def check_routing(M: "Machine", peak_routing: int) -> None:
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
    # GE2021's layout the routing region is the contended thing.  It lives in this SHARED function
    # on purpose: `summary` imports it and both engines call it last, so the fault ORDER difftest
    # also compares stays identical.
    #
    # ⚠ AND IT COUNTED ONLY `transit`, WHICH NO SHIPPED LISTING CONTAINS.  See `routing_load` for
    # what the demand is now and why: a merge occupies a corridor, and every listing is merges.
    #
    # ⚠ WHAT THIS DOES NOT CHECK: whether a corridor can REACH a given patch.  That is geometry and
    # this IR has no notion of a route — `ResourceKernel.canMerge` says as much about its own
    # reaching conjunct.  A count is checkable; a geometry is not, and the difference is stated
    # rather than blurred.
    if M.routing_channels is not None and peak_routing > M.routing_channels:
        raise VMError(
            "RoutingCongestion",
            f"{peak_routing:,} lattice-surgery corridors are open at once but the machine declares "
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
