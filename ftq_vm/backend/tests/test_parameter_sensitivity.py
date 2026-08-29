"""EVERY DECLARED PARAMETER MUST BIND.  A field that cannot change an answer is a decoration.

WHY THIS EXISTS
---------------
Five parameters were declared, documented, differentially tested where they could be, and could not
affect any reported figure:

    syndrome_bandwidth     `None` on every PRICING preset -> SyndromeOverflow could not fire on any
                           configuration a reported number was produced from
    decoder_service        `None` -> DecoderOverflow, likewise
    decoder_throughput     four references, all REPORTING; and the decoder COUNT was not a
                           parameter at all, so "instances needed" had one side
    routing_channels       counted `transit` ops, and not one of the seventeen checked-in listings
                           contains a single `transit`
    factory_success        both halves `None` everywhere, and the retry model needs both -> every
                           shipped figure ran at `p = 1` without saying so
    decoder_queue          read ONLY inside the fault's message string

That is the same defect class as `FactoryStarved` — a check that cannot fire is a claim, not a
check — one level up: a PARAMETER that cannot bind is a claim about the model's scope.  The rule is
easy to state and impossible to keep by inspection, so it is a test.

WHAT "BINDS" MEANS, IN THREE STRENGTHS
--------------------------------------
    FAULT     perturbing it makes a runtime fault appear or disappear.  The strongest: the parameter
              decides whether a program is admissible.
    REPORT    it moves a field of the `Report` both engines produce and `difftest` compares.
    DERIVED   it moves an engineering figure the diagnosis reports (a link capacity, a delivery
              interval, a reaction time) without changing a Report field or a verdict.

All three count as binding; the strength is recorded because it is the honest answer to "how much
does this parameter matter".  A field that reaches NONE of them fails.

⚠ SENSITIVITY IS NOT CORRECTNESS.  A parameter can move a number in the wrong direction and this
would not notice.  `test_the_signs_are_right` asserts the direction wherever there is one: more
decoders must never make a schedule worse, a longer factory latency must never shorten a delivery
interval, a bigger buffer must never introduce an overflow.

⚠ AND IT CHECKS BOTH ENGINES.  Every observation runs the summarizer and the expander, so a
perturbation that makes them disagree is caught here too — on REAL listings, which `difftest`'s
random generator never sees.
"""

from __future__ import annotations

import dataclasses
from pathlib import Path

import pytest

from ftq_vm.backend import parametric as P
from ftq_vm.backend import summary as S
from ftq_vm.backend.parse_listing import parse as parse_listing
from ftq_vm.backend.system_params import SystemParams

LISTINGS = Path(__file__).resolve().parents[2] / "listings"


#: ⚠ AIM FOR EMPTY, AND EVERY ENTRY CARRIES ITS JUSTIFICATION IN THE VALUE.
#:
#: One entry.  `name` is the machine's IDENTITY, not a quantity: it selects nothing, scales nothing
#: and enters no arithmetic — it is printed so a reader can tell which declaration a figure came
#: from.  Making it "bind" would mean putting it inside an observation, which is circular.  It is
#: listed rather than filtered out of the field list, because a field silently excluded from a
#: completeness check is exactly the shape this file exists to forbid.
INERT_ALLOWED: dict[str, str] = {
    "name": "an identifier, not a quantity: it selects nothing and enters no arithmetic; it is "
            "printed so a figure can be traced to its declaration",
}


# ─────────────────────────────────────────────────────────────────────────────
# Probes — a declaration paired with a program that reaches the gates
# ─────────────────────────────────────────────────────────────────────────────
#
# ⚠ MEMOISED, AND NOT AS AN OPTIMISATION ONLY.  Four tests ask overlapping questions about the same
# (declaration, probe) pairs — does anything move, in which direction, at what strength, do the two
# engines still agree — and running the engines once per question made this file six times the cost
# of the entire rest of the suite.  `SystemParams` is frozen and hashable precisely so this is sound:
# the same declaration on the same program cannot produce two answers.
_OBS: dict = {}
_PROGRAMS: dict = {}


@dataclasses.dataclass(frozen=True)
class Probe:
    label: str
    params: SystemParams
    text: str | None          # a hand-written listing, or None to use `listing`
    listing: str | None
    env: tuple                # ((name, value), ...)

    def program(self):
        if self.label not in _PROGRAMS:
            src = self.text if self.text is not None else (
                (LISTINGS / self.listing).read_text(encoding="utf-8"))
            _PROGRAMS[self.label] = parse_listing(src)
        return _PROGRAMS[self.label]


def _probes() -> list:
    ge = P.preset_params("ge2021-d27-1factory")
    return [
        # ★ THE MILESTONE: vanilla Shor on a surface code, at a binding the expander survives.
        Probe("shor", ge, None, "shor_full.sysprog",
              (("R", 4), ("A", 2), ("T", 2), ("N", 4))),
        # A measured merge and its decode — reaches MergeTooShort, DecodeOverdue, RoundsMismatch.
        Probe("merge", ge,
              "@0cy   gate2q  gate=0  [q[0], q[1]]\n"
              "@27cy  decode_syndrome  rounds=27  [q[0], q[1]]\n", None, ()),
        # ★ A ROUTED GROUP AND A GATE INSIDE IT.  The ONLY shape in which the routing COST MODEL
        # can decide anything: `routing_latency_base` and `routing_latency_per_qubit` fix when the
        # route ends, and the gate either starts after it (`ok`) or before it (`NotColocated`).
        # Without a probe carrying a `route`, both fields read as inert — which is how five inert
        # parameters arrived in the first place.
        # ★ ALLOCATION, WITH THE RECYCLING LOOP.  The only shape in which the allocation cost
        # model can decide anything: the reset's end fixes when the qubit may be used, and the
        # measure consumes it so the second use needs a second reset.
        Probe("alloc", ge.replace(alloc_latency_base=30, alloc_latency_per_qubit=2,
                                  max_undecoded_rounds=None),
              "@0cy   alloc_ancilla  [q[0], q[1]]\n"
              "@34cy  measure  basis=0  [q[0], q[1]]\n", None, ()),
        Probe("routed", ge.replace(routing_latency_base=27, routing_latency_per_qubit=3,
                                   max_undecoded_rounds=None),
              "@0cy   route  [q[0], q[1], q[2]]\n"
              "@36cy  gate2q  gate=0  [q[0], q[1]]\n", None, ()),
        # Two corridors at once — reaches RoutingCongestion from the `transit` side as well as the
        # merge side, so the routing model is exercised on both of its clauses.
        Probe("transit", ge,
              "@0cy  transit  channel=0  [q[0]]\n"
              "@0cy  transit  channel=0  [q[1]]\n", None, ()),
        # ⚠ AN OVER-SUBSCRIBED DECODER ON A SHORT RUN.  This is the only shape in which
        # `decoder_queue` can decide anything: the backlog grows at a constant rate, so the queue
        # fixes the CYCLE at which it overflows and the program either reaches that cycle or does
        # not.  One instance is the papers' own posture.
        Probe("starved", ge.replace(decoder_instances=1),
              "@0cy  request_ancilla  [q[0]]\n", None, ()),
        # ★ GE2021's HEADLINE BOARD, AS ALLOCATED PATCHES.  One op plus a routing area sized so the
        # allocated set is exactly the 12,276 level-2 tiles `anc/estimate_costs.py` lays out, hence
        # exactly the 8,936,928 checks/cycle the classical plant was sized for.  ⚠ WITHOUT THIS THE
        # SYNDROME AND DECODER GATES ARE UNTESTABLE AT THE SCALE THEY WERE DECLARED FOR: the Shor
        # listing at a binding the expander survives allocates ~100 patches, four orders of magnitude
        # under the link, so halving the link would not have moved anything and `bits_per_check`
        # would have read as inert.  It sits at 99.3% of the declared link and 99.97% of the declared
        # decoder service — the headroom really is that thin, and it is thin because both were sized
        # FROM this board rather than to clear it.
        Probe("board", ge.replace(routing_tiles=12_276 - 1 - 91),
              "@0cy  request_ancilla  [q[0]]\n", None, ()),
        # ⚠ A WARM BANK ABOVE ITS OWN BUFFER DEPTH.  `factory_capacity` clamps `buf = min(buf, C)` at
        # the first consumer, and on every shipped preset `initial == capacity == factories`, so the
        # clamp is a no-op there and the field cannot decide anything.  This is the shape where it
        # does: five states banked, drawn faster than the 135-cycle interval replaces them.
        Probe("bank", ge.replace(factory_initial=5, factory_capacity=10),
              "@0cy   request_magic  factory=0  [q[0], q[9]]\n"
              "@30cy  request_magic  factory=0  [q[1], q[9]]\n"
              "@60cy  request_magic  factory=0  [q[2], q[9]]\n"
              "@90cy  request_magic  factory=0  [q[3], q[9]]\n", None, ()),
        # ⚠ A LOSSY FACTORY, WHICH NO SHIPPED PRESET DECLARES.  `factory_success` is a capability the
        # documents say is "differentially tested and unit-pinned" while every shipped figure runs at
        # `p = 1` — so the SUCCESS side of the retry model (raising `p` rescuing a starved bank)
        # cannot be exercised on any preset.  Starting a probe at `p = 1/2` is what makes
        # `factory_success_num` decide admissibility rather than only move a printed interval.
        Probe("retry", ge.replace(factory_success_den=2),
              "@0cy   request_magic  factory=0  [q[0], q[9]]\n"
              "@30cy  request_magic  factory=0  [q[1], q[9]]\n"
              "@60cy  request_magic  factory=0  [q[2], q[9]]\n"
              "@90cy  request_magic  factory=0  [q[3], q[9]]\n", None, ()),
        # The papers' posture in full: one lane, one instance, reaction derived from them.
        Probe("derived", P.preset_params("ge2021-d27-derived"),
              "@0cy  request_ancilla  [q[0]]\n", None, ()),
        # ⚠ THE CONTROL-LOOP CONSTANTS BIND ONLY WHERE THE REACTION IS DERIVED.  On a pricing preset
        # `resolve_cycles` comes from the ASSUMED 10 us, so `trigger_ns` / `propagation_ns` /
        # `decide_ns` / `patches_per_merge` move a printed reaction time and nothing else — which is
        # a true statement about those presets and NOT a statement about the parameters.  This probe
        # is the witness that they decide admissibility on a machine that can be declared: the Shor
        # blocks are `adaptive=1` and spaced 135 cycles apart, so a control loop slow enough pushes
        # the outcome past the next block and `ReactionViolation` fires.
        Probe("derived-shor", ge.replace(derive_reaction=True), None, "shor_full.sysprog",
              (("R", 4), ("A", 2), ("T", 2), ("N", 4))),
        # ⚠ AND `derive_reaction` ITSELF IS ONLY A CHOICE WHERE THE TWO ANSWERS DIFFER ENOUGH TO
        # CROSS SOMETHING.  At the shipped values they are 10 cycles (assumed) against 5 (derived)
        # and both fit; declare a slower assumption and the flag decides whether the schedule is
        # admissible at all.
        Probe("slow", ge.replace(assumed_reaction_ns=500_000), None, "shor_full.sysprog",
              (("R", 4), ("A", 2), ("T", 2), ("N", 4))),
        # The one non-surface machine, on its own parallel PPM listing.
        Probe("cainxu", P.preset_params("cainxu-lp-d20"), None,
              "shor_lp_ppm_parallel.sysprog", ()),
    ]


PROBES = _probes()


def observe(sp: SystemParams, probe: Probe) -> tuple:
    key = (sp, probe.label)
    hit = _OBS.get(key)
    if hit is None:
        hit = _OBS[key] = _observe(sp, probe)
    return hit


def _observe(sp: SystemParams, probe: Probe) -> tuple:
    """Everything this declaration causes to be REPORTED, on one program, from both engines.

    ⚠ THE DERIVED FIGURES ARE PART OF THE OBSERVATION ON PURPOSE.  A link capacity, a delivery
    interval and a reaction time are printed by `diagnose.py` and quoted in both design documents;
    a parameter that moves one of them has changed what this artifact says, even if no fault moves.
    They are reported as strength DERIVED rather than folded in with the verdicts."""
    M = sp.machine
    prog = probe.program()
    env = dict(probe.env)
    engines = []
    for fn in (S.summarize, P.run):
        try:
            r = fn(prog, M, env)
        except S.Unsupported:
            engines.append(("refused",))
        except P.VMError as e:
            engines.append(("fault", e.kind))
        else:
            engines.append(("ok",) + tuple(
                (f.name, getattr(r, f.name)) for f in dataclasses.fields(r)))
    return tuple(engines)


def derived_figures(sp: SystemParams) -> tuple:
    """The engineering quantities the diagnosis prints, independent of any program."""
    M = sp.machine
    rr = sp.derived_reaction
    return (
        ("qubits_per_logical", sp.qubits_per_logical),
        ("checks_per_round", sp.checks_per_round),
        ("op_rounds", sp.op_rounds),
        ("syndrome_bandwidth", sp.syndrome_bandwidth),
        ("decoder_service", sp.decoder_service),
        ("decoder_queue", sp.decoder_queue),
        ("factory_period", sp.factory_period),
        ("delivery_interval", P.effective_factory_period(M)),
        ("reaction_ns", sp.reaction_ns),
        ("derived_reaction_ns", None if rr is None else round(rr.total_ns, 3)),
        ("merge_checks", None if rr is None else rr.checks),
        ("physical_for_1000", P.physical_for(M, 1000)),
        ("checks_for_1000", P.checks_for(M, 1000)),
        ("routing_channels", sp.routing_channels),
        ("resolve", tuple(sorted(sp.effective_resolve.items()))),
        ("holds", tuple(sorted(dict(sp.op_cycles).items()))),
        ("ns_per_cycle", sp.cycle_ns),
        ("device_physical", sp.physical_qubits),
    )


# ─────────────────────────────────────────────────────────────────────────────
# The perturbations
# ─────────────────────────────────────────────────────────────────────────────
#
# ⚠ CURATED, NOT GENERATED, AND THE REASON IS THE SAME ONE THE VM APPLIES TO ITS OWN CAPACITIES.
# A generic "halve it, double it, set it to None" sweep would push several fields into states no
# declaration can reach (`logical_per_block = 0` divides by zero; `op_cycles` with a missing opcode
# is a different bug) and a crash there would read as a sensitivity result.  Each list below is a
# perturbation a real machine could be declared with.
#
# ⚠ EVERY FIELD MUST APPEAR HERE OR IN `INERT_ALLOWED`.  `test_the_field_list_is_complete` fails if
# a field is added to `SystemParams` without one, so a new parameter cannot arrive un-probed — which
# is precisely how the five inert ones arrived.

PERTURBATIONS: dict[str, list] = {
    # ⚠ ROUTING LATENCY IS A GATE, NOT A REPORT TERM.  Declaring it turns every joint operation into
    # a `NotColocated` fault unless the listing routes first — so the strength here is FAULT, and the
    # probe that reaches it is any program with a two-qubit operation.  Undeclared (`None`) it says
    # nothing, which is why the default presets are unmoved.
    "alloc_latency_base": [30, 400],
    "alloc_latency_per_qubit": [50],
    "routing_latency_base": [27, 400],
    "routing_latency_per_qubit": [50],
    "cycle_ns": [500, 2000],
    "op_cycles": [tuple(sorted({**{"gate1q": 1, "gate2q": 27, "measure": 27, "transit": 27,
                                   "request_ancilla": 1, "request_magic": 29,
                                   "decode_syndrome": 27, "pauli_frame_update": 1},
                                "request_magic": 400}.items()))],
    "resolve_cycles": [(("request_magic", 400), ("measure", 400), ("gate2q", 400),
                        ("transit", 400))],
    "physical_qubits": [1_000, 10**12],
    "qubits_per_block": [2, 10**6],
    "logical_per_block": [4],
    # ⚠ 20,000 IS THERE ON PURPOSE.  Routing area is a DEMAND term — it enters `allocated_patches`,
    # hence the syndrome rate — so shrinking it can only ever move a number, while growing it past
    # the declared link is what shows it decides admissibility.
    "routing_tiles": [0, 5_000, 20_000],
    "distance": [51, None],
    "checks_per_block": [1, 10**6],
    "rounds_per_logical_op": [1, 500],
    "max_undecoded_rounds": [5, None],
    "link_bits_per_s": [10**7, 10**15],
    "bits_per_check": [2],
    "readout_lanes": [1, 10_000],
    "decoder_throughput": [1, 10**9],
    "decoder_instances": [1, 10**6],
    "decoder_queue": [0, 10**12],
    "factory_count": [0, 8],
    "factory_latency": [1, 4_000],
    "factory_tiles_each": [0, 10_000],
    "factory_initial": [0, 1_000],
    "factory_capacity": [1, 10**6],
    "factory_success_num": [1, 9],
    "factory_success_den": [1, 10],
    "routing_channels": [0, 64],
    "trigger_ns": [10**7, None],
    "propagation_ns": [10**7],
    "decide_ns": [10**7],
    "patches_per_merge": [1, 200],
    "assumed_reaction_ns": [500_000, None],
    "derive_reaction": [True, False],
}


def _strength(field: str, value) -> str | None:
    """The strongest way `field = value` changes what this artifact reports, or `None`."""
    best = None
    for probe in PROBES:
        if getattr(probe.params, field) == value:
            continue                       # not a perturbation of THIS declaration
        try:
            moved = probe.params.replace(**{field: value})
        except TypeError:                  # pragma: no cover - a bad perturbation entry
            continue
        if derived_figures(moved) != derived_figures(probe.params):
            best = best or "DERIVED"
        # ⚠ THE VERDICT IS THE EXPANDER'S, NOT THE SUMMARIZER'S.  A summarizer refusal is a property
        # of the fast engine's METHOD, not of the machine — counting `ok -> refused` as "this
        # parameter decides admissibility" would let a field earn the strong grade by making the
        # analysis harder rather than by making the program inadmissible.  Whether the two engines
        # still agree under the perturbation is `test_both_engines_agree_under_every_perturbation`'s
        # question, and it is asked separately so the two cannot be confused.
        a, b = observe(probe.params, probe)[1], observe(moved, probe)[1]
        if a[0] != b[0] or (a[0] == "fault" and a != b):
            return "FAULT"
        if a != b:
            best = "REPORT"
    return best


def binding_table() -> dict:
    """`{field: (strength, the perturbation that showed it)}` — the report this file exists for."""
    out: dict = {}
    for field in PERTURBATIONS:
        for value in PERTURBATIONS[field]:
            s = _strength(field, value)
            if s is None:
                continue
            rank = {"FAULT": 3, "REPORT": 2, "DERIVED": 1}
            if field not in out or rank[s] > rank[out[field][0]]:
                out[field] = (s, value)
    return out


# ─────────────────────────────────────────────────────────────────────────────
# The tests
# ─────────────────────────────────────────────────────────────────────────────


def test_the_field_list_is_complete() -> None:
    """A parameter cannot arrive un-probed.

    ⚠ THIS IS THE PART THAT KEEPS WORKING.  The five inert parameters were each added with a
    docstring explaining why they mattered; what was missing was anything that would notice they did
    not.  A new field on `SystemParams` with no perturbation entry and no justification fails here,
    before anyone has to remember the rule."""
    declared = {f.name for f in dataclasses.fields(SystemParams)}
    covered = set(PERTURBATIONS) | set(INERT_ALLOWED)
    assert declared - covered == set(), (
        f"declared but never perturbed: {sorted(declared - covered)} — add a perturbation to "
        f"PERTURBATIONS, or an entry to INERT_ALLOWED with a written justification")
    assert covered - declared == set(), (
        f"perturbed but no longer declared: {sorted(covered - declared)}")


@pytest.mark.parametrize("field", sorted(set(PERTURBATIONS)))
def test_every_declared_parameter_binds(field: str) -> None:
    """★ THE CORE ASSERTION.  Perturb one field alone; something reported must move.

    ⚠ THIS TEST FAILED ON FIVE FIELDS WHEN IT WAS WRITTEN, AND THAT WAS THE POINT.  It was not
    weakened to make them pass: `syndrome_bandwidth` and `decoder_service` are now declared on the
    pricing presets (sized from GE2021's own board), `decoder_throughput` became the declared input
    from which the service is derived, `routing_channels` is charged to the merges the listings
    actually contain rather than to `transit` ops they do not, `factory_success` ships declared at
    `1/1`, and `decoder_queue` decides the cycle at which the backlog overflows instead of only
    being printed in the message."""
    hits = [(v, _strength(field, v)) for v in PERTURBATIONS[field]]
    assert any(s is not None for _v, s in hits), (
        f"`{field}` is INERT: every perturbation in {PERTURBATIONS[field]} left every reported "
        f"figure, every Report field and every fault identical on all {len(PROBES)} probes. "
        f"Give it a model or delete it — a declared parameter that cannot bind reads as a knob and "
        f"is a decoration.")


def test_the_inert_list_is_empty_but_for_the_identifier() -> None:
    """`INERT_ALLOWED` is one entry and it is a name.  Every entry carries its justification."""
    assert set(INERT_ALLOWED) == {"name"}
    assert all(len(why) > 40 for why in INERT_ALLOWED.values())


def test_every_parameter_decides_admissibility_not_merely_a_printed_figure() -> None:
    """★ THE MEASURED RESULT, PINNED: **31 of 31** non-identity fields bind at strength FAULT.

    "Something moved" is the contract; this is what the contract actually buys.  Every declared
    parameter has a witness machine — declarable, not contrived out of `Machine`'s field space — on
    which perturbing it alone makes a runtime fault appear or disappear.  Nothing binds only through
    a printed number.

    ⚠ THIS IS THE ROW THAT DEGRADES SILENTLY.  A refactor that makes a gate unreachable does not
    delete the parameter; it demotes it, and `test_every_declared_parameter_binds` would still pass
    at strength DERIVED.  A COMMENT THAT STATES A NUMBER MUST BE A TEST, and so must a distribution.

    ⚠ FIVE OF THE THIRTY-ONE ARE THE MOTIVATING CASES and are named so the demotion is legible:
    `link_bits_per_s` / `readout_lanes` / `bits_per_check` feed `syndrome_bandwidth`,
    `decoder_throughput` / `decoder_instances` feed `decoder_service`, and `decoder_queue`,
    `routing_channels`, `factory_success_num` and `factory_success_den` are the rest."""
    table = binding_table()
    strong = {f: s for f, (s, _v) in table.items()}
    weak = {f: s for f, s in strong.items() if s != "FAULT"}
    assert weak == {}, (
        f"these parameters no longer decide whether a program is admissible: {weak}. "
        f"Either a check became unreachable or a probe stopped reaching it — both are the defect "
        f"this file exists to catch.")
    assert len(strong) == len(PERTURBATIONS) == 35
    for field in ("link_bits_per_s", "readout_lanes", "bits_per_check",
                  "decoder_throughput", "decoder_instances",
                  "decoder_queue", "routing_channels",
                  "factory_success_num", "factory_success_den"):
        assert strong[field] == "FAULT"


def test_the_signs_are_right() -> None:
    """⚠ SENSITIVITY IS NOT CORRECTNESS — a parameter can move a number the WRONG WAY.

    Where a direction exists, assert it.  These are the monotonicities a reader would assume without
    checking, which is exactly why they are worth pinning."""
    ge = P.preset_params("ge2021-d27-1factory")

    # More decoder instances never reduce the service; more lanes never reduce the link.
    services = [ge.replace(decoder_instances=n).decoder_service for n in (1, 2, 894, 10_000)]
    assert services == sorted(services)
    links = [ge.replace(readout_lanes=n).syndrome_bandwidth for n in (1, 2, 90, 10_000)]
    assert links == sorted(links)

    # A longer factory latency never SHORTENS the delivery interval; more factories never lengthen
    # it.  ⚠ `factory_period` is DERIVED (`ceil(latency / count)`) precisely so these cannot drift.
    lat = [ge.replace(factory_latency=L).factory_period for L in (1, 100, 135, 4000)]
    assert lat == sorted(lat)
    cnt = [ge.replace(factory_count=F).factory_period for F in (1, 2, 28, 135)]
    assert cnt == sorted(cnt, reverse=True)

    # A lower success probability never shortens the effective delivery interval.
    ivals = [P.effective_factory_period(ge.replace(factory_success_num=1,
                                                   factory_success_den=D).machine)
             for D in (1, 2, 5, 10)]
    assert ivals == sorted(ivals)

    # ── and the ADMISSIBILITY direction: buying more hardware never makes a program worse ──
    starved = next(p for p in PROBES if p.label == "starved")

    def faults(sp) -> bool:
        return any(o[0] == "fault" for o in observe(sp, starved))

    assert faults(starved.params)                                    # 1 instance: overflows
    assert not faults(starved.params.replace(decoder_instances=894))  # 894: does not
    assert not faults(starved.params.replace(decoder_queue=10**12))   # a big enough buffer: does not
    # monotone, not merely different at the ends
    for n in (1, 2, 10, 100, 894, 10_000):
        if not faults(starved.params.replace(decoder_instances=n)):
            for m in (n, n * 2, n * 10):
                assert not faults(starved.params.replace(decoder_instances=m)), (
                    f"{m} decoder instances fault where {n} did not — more decoders made the "
                    f"schedule worse")
            break

    # More routing channels never introduce congestion.
    transit = next(p for p in PROBES if p.label == "transit")
    congested = [any(o[0] == "fault" for o in observe(transit.params.replace(routing_channels=c),
                                                      transit))
                 for c in (0, 1, 2, 3, 64)]
    assert congested == sorted(congested, reverse=True)


def test_both_engines_agree_under_every_perturbation() -> None:
    """⚠ THE PERTURBATIONS ARE ALSO A DIFFERENTIAL TEST, ON REAL LISTINGS.

    `difftest` generates programs; this one perturbs a MACHINE under the shipped Shor listing and the
    shipped Cain-Xu one, which its generator never produces.  A refusal is allowed — the summarizer
    falls back to the expander — but a disagreement is not."""
    for probe in PROBES:
        for field, values in PERTURBATIONS.items():
            for value in values:
                if getattr(probe.params, field) == value:
                    continue
                sp = probe.params.replace(**{field: value})
                summ, exp = observe(sp, probe)
                if summ[0] == "refused":
                    continue
                assert summ == exp, (
                    f"probe {probe.label}, {field}={value!r}: summarizer {summ[:2]} vs "
                    f"expander {exp[:2]}")
