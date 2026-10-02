"""Every runtime fault of the parametric VM, as a regression, on BOTH engines.

WHY THIS EXISTS
---------------
The 188 tests that preceded this file exercise the LEGACY engine (`simulator.py`, `loader.py`,
`factory.py`).  Not one of them imports `parametric`, `summary`, `causality` or `parse_listing`, so
the entire parametric VM — the thing that prices the RSA-2048 listing — had exactly one automated
check, `difftest`, and `difftest` compares two engines to each other.  A fault both engines fail to
raise is invisible to it, and so is a fault whose table entry was written by hand and never re-run.

⚠ RANDOM GENERATION CANNOT COVER THIS TABLE, and that is a fact about the checks, not a gap in the
generator.  The checks run in a fixed order — alias, conflict, board, distance, syndrome, reaction,
magic — and the early ones are far more likely to fire on a random program, so they MASK the later
ones.  `ReactionViolation` is the sharpest case: its window `[a.start, a.start + a.dur + resolve)`
strictly CONTAINS the conflict window `[a.start, a.start + a.dur)`, so almost every random reaction
violation is also a resource conflict and is reported as one.  Over 2000 random cases it fires zero
times.  Directed cases are the only way to hold it.

Each test below asserts three things: the fault fires, it fires with the right KIND, and both
engines agree about it.  A check that no test can trigger is a claim, not a check.
"""

from __future__ import annotations

import dataclasses

import pytest

from ftq_vm.backend import parametric as P
from ftq_vm.backend import summary as S
from ftq_vm.backend.parse_listing import ParseError
from ftq_vm.backend.expr import Lit, Mul, Var
from ftq_vm.backend.parse_listing import parse as parse_listing


def _machine(**over) -> P.Machine:
    """A permissive base machine: every optional gate off unless a test turns it on."""
    base = dict(
        name="test", qubits_per_logical=1, checks_per_round=1, cycle_ns=1000,
        durations={"gate1q": 1, "gate2q": 27, "measure": 27, "transit": 27,
                   "request_ancilla": 1, "request_magic": 29, "decode_syndrome": 27,
                   "pauli_frame_update": 1},
        distance=None, max_undecoded_rounds=None,
    )
    base.update(over)
    return P.Machine(**base)


def _both(text: str, M: P.Machine, env: dict | None = None):
    """`(summarizer outcome, expander outcome)`, each as `('ok'|'fault'|'refused', detail)`."""
    prog = parse_listing(text)
    env = env or {}

    def outcome(fn):
        try:
            return ("ok", fn(prog, M, env))
        except S.Unsupported as e:
            return ("refused", str(e))
        except P.VMError as e:
            return ("fault", e.kind)

    return outcome(S.summarize), outcome(P.run)


def expect_fault(text: str, M: P.Machine, kind: str, env: dict | None = None) -> None:
    """Both engines raise `kind`.  A refusal by the summarizer is allowed — it falls back — but
    the expander must still raise, and it must be the fault we claim."""
    a, b = _both(text, M, env)
    assert b == ("fault", kind), f"expander gave {b}, expected fault {kind}"
    assert a in (("fault", kind),) or a[0] == "refused", f"summarizer gave {a}"


def expect_ok(text: str, M: P.Machine, env: dict | None = None) -> None:
    a, b = _both(text, M, env)
    assert b[0] == "ok", f"expander gave {b}"
    assert a[0] in ("ok", "refused"), f"summarizer gave {a}"
    if a[0] == "ok":
        assert a[1] == b[1], "engines returned different reports"


# ─────────────────────────────────────────────────────────────────────────────
# Ownership and space
# ─────────────────────────────────────────────────────────────────────────────


def test_resource_conflict() -> None:
    expect_fault("@0cy  gate2q  gate=0  [q[0], q[1]]\n"
                 "@5cy  gate2q  gate=0  [q[1], q[2]]\n", _machine(), "ResourceConflict")


def test_aliased_sites() -> None:
    expect_fault("@0cy  gate2q  gate=0  [q[3], q[3]]\n", _machine(), "AliasedSites")


def test_board_overflow_compares_physical_against_physical() -> None:
    """⚠ The denominator is the DEVICE's physical qubit count, not a logical one."""
    M = _machine(qubits_per_logical=1568, physical_qubits=1000)
    expect_fault("@0cy  request_ancilla  [q[0]]\n", M, "BoardOverflow")
    expect_ok("@0cy  request_ancilla  [q[0]]\n", _machine(qubits_per_logical=1568,
                                                          physical_qubits=10_000))


def test_board_charges_bank_and_routing_not_just_program_sites() -> None:
    """One site, but 1 factory of 4 tiles and 7 routing tiles = 12 patches, not 1."""
    M = _machine(qubits_per_logical=1, physical_qubits=11,
                 factory_count=1, factory_tiles_each=4, routing_tiles=7)
    expect_fault("@0cy  request_ancilla  [q[0]]\n", M, "BoardOverflow")
    expect_ok("@0cy  request_ancilla  [q[0]]\n", dataclasses.replace(M, physical_qubits=12))


def test_zero_duration() -> None:
    M = _machine(durations={**_machine().durations, "gate1q": 0})
    expect_fault("@0cy  gate1q  gate=0  [q[0]]\n", M, "ZeroDuration")


# ─────────────────────────────────────────────────────────────────────────────
# Classical service — the gates no shipped preset used to enable
# ─────────────────────────────────────────────────────────────────────────────


def test_syndrome_overflow() -> None:
    M = _machine(checks_per_round=728, syndrome_bandwidth=1)
    expect_fault("@0cy  request_ancilla  [q[0]]\n", M, "SyndromeOverflow")


def test_decoder_overflow() -> None:
    M = _machine(checks_per_round=728, syndrome_bandwidth=10**9,
                 decoder_service=1, decoder_queue=10)
    expect_fault("@0cy  request_ancilla  [q[0]]\n", M, "DecoderOverflow")


def test_syndrome_is_charged_on_allocated_patches_not_held_ones() -> None:
    """⚠ Assumption A2, as a test: an idle patch still emits syndrome every round.

    The rate is `allocated_patches x checks_per_round`, so adding a factory bank raises it even
    though no operation ever names a bank tile."""
    held = _machine(checks_per_round=1, syndrome_bandwidth=10**9)
    r = S.summarize(parse_listing("@0cy  request_ancilla  [q[0]]\n"), held, {})
    assert r.peak_syndrome_per_cycle == 1
    banked = dataclasses.replace(held, factory_count=2, factory_tiles_each=4, routing_tiles=3)
    r2 = S.summarize(parse_listing("@0cy  request_ancilla  [q[0]]\n"), banked, {})
    assert r2.peak_syndrome_per_cycle == 1 + 2 * 4 + 3


def test_a_preset_that_declares_a_control_loop_declares_the_same_link_to_both_halves() -> None:
    """⚠ REGRESSION: the two halves of the machine used to describe different computers.

    A preset with a `ReactionModel` derived its reaction time from `link_bits_per_s` and
    `decoder_checks_per_s`, while `syndrome_bandwidth` and `decoder_service` — the fields the BOARD
    check reads — stayed `None`, so `SyndromeOverflow` and `DecoderOverflow` could not fire on any
    checked-in configuration.  One declaration now feeds both sides."""
    from ftq_vm.backend.reaction import GENEROUS, classical_service
    M = P.preset("ge2021-d27-derived")
    per_lane, per_instance = classical_service(GENEROUS, M.cycle_ns)
    sp = P.preset_params("ge2021-d27-derived")
    # `-derived` is the PAPERS' posture: one lane, one instance, for the whole board.
    assert (sp.readout_lanes, sp.decoder_instances) == (1, 1)
    assert M.syndrome_bandwidth == per_lane
    assert M.decoder_service == per_instance


def test_every_pricing_preset_declares_a_readout_link_and_a_decoder_plant() -> None:
    """★ THE FIRST OF THE FIVE INERT PARAMETERS, AS A REGRESSION.

    ⚠ `syndrome_bandwidth`, `decoder_service`, `decoder_throughput` and the decoder COUNT were all
    `None` (or absent) on every PRICING preset, so `SyndromeOverflow` and `DecoderOverflow` could
    not fire on any configuration a reported figure was produced from.  A capacity that only exists
    on a preset nothing is priced on is a claim, not a check.

    The pricing presets now size their plant from GE2021's own board: `12,276 tiles x 728 checks =
    8,936,928` checks/cycle, against 100,000 per generous readout lane and 10,000 per generous
    decoder instance.  That is 90 lanes and 894 instances — and the paper declares ONE control
    loop, which is what `ge2021-d27-derived` prices and why it overflows."""
    demand = P.GE2021_TILES_TOTAL * 728
    assert demand == 8_936_928
    for name in ("ge2021-d27", "ge2021-d27-1factory"):
        sp = P.preset_params(name)
        assert (sp.readout_lanes, sp.decoder_instances) == (90, 894)
        assert sp.readout_lanes == -(-demand // 100_000)
        assert sp.decoder_instances == -(-demand // 10_000)
        M = sp.machine
        assert M.syndrome_bandwidth == 9_000_000 >= demand
        assert M.decoder_service == 8_940_000 >= demand
        assert M.decoder_queue == 27 * 728 * 2 == 39_312   # one merge's syndrome
    # ⚠ AND THE LINK IS NOT SIZED TO KEEP THE RUN GREEN.  Vanilla Shor's 10,338 allocated patches
    # come in UNDER GE2021's own 12,276-tile board, at 84%; the 28-factory layout's own 15,989
    # tiles are 1.30x OVER the link that board demands, so the gate has teeth on a real listing.
    assert 10_338 * 728 / 9_000_000 < 0.85
    assert 15_989 * 728 > 9_000_000


def test_the_generous_classical_system_cannot_carry_the_ge2021_board() -> None:
    """★ THE FINDING, as a check rather than a sentence.

    GE2021 assumes a 10 us reaction time and never asks what the classical side must move.  A
    deliberately generous 100 Gbit/s link carries 100,000 checks/cycle at a 1 us cycle; the
    headline board produces 12,276 tiles x 728 checks = 8,936,928 per cycle.  Declaring the control
    loop is what turns that gap from prose into a fault."""
    from ftq_vm.backend.parametric import GE2021_TILES_TOTAL
    M = P.preset("ge2021-d27-derived")
    required = GE2021_TILES_TOTAL * M.checks_per_round
    assert required > M.syndrome_bandwidth
    assert required // M.syndrome_bandwidth >= 89        # ~89x over a generous link
    assert required > M.decoder_service


def test_the_d3_claim_is_conditional_on_fixed_classical_hardware() -> None:
    """⚠ THE PUBLISHED 'd=51 → 29.57 µs, 3.0× over' DOES NOT SURVIVE PER-AREA CLASSICAL RATES.

    `derive` divides a growing syndrome volume by rates declared once for the whole machine, so the
    d³ is a statement about a quantum device growing beside a classical system that does not.  Buy
    readout and decoding per physical qubit instead — which is how they would be built — and d=51
    lands *under* the assumed 10 µs.  The d=27 and d=101 conclusions survive both readings; the
    d=51 one does not, and the documents now say so."""
    from ftq_vm.backend.reaction import GENEROUS, area_scaled, derive
    assert abs(derive(area_scaled(GENEROUS, 27, 27), 27, 728).total_ns - 4724.3) < 1
    assert derive(area_scaled(GENEROUS, 51, 27), 51, 2600).total_ns < 10_000      # 8,858.2
    assert derive(area_scaled(GENEROUS, 101, 27), 101, 10_200).total_ns > 10_000  # 17,478.9
    # the fixed-hardware reading is unchanged — this adds a reading, it does not replace one
    assert derive(GENEROUS, 51, 2600).total_ns > 10_000


def test_the_plant_size_is_two_named_counts_not_one_unnamed_multiple() -> None:
    """⚠ `board_plant_multiple` IS GONE, AND WHAT REPLACED IT IS TWO NUMBERS, NOT ONE.

    It said "how much larger the board-wide plant is than one merge's slice", shipped at 1, and
    produced the '89× over' headline by asserting the two are the same size.  Two things were wrong
    with it.  It could not express the board at all — the readout and decoder plants do NOT scale
    together: GE2021's headline board needs **90** lanes and **894** instances at the same generous
    per-unit rates, and one multiple cannot be both.  And it lived on the reaction model while the
    quantity it multiplied is a property of the DEVICE.

    `classical_service` now returns the per-unit rates and nothing else; the counts are declared."""
    from ftq_vm.backend.reaction import GENEROUS, ReactionModel, classical_service
    assert not hasattr(GENEROUS, "board_plant_multiple")
    assert "board_plant_multiple" not in ReactionModel.__dataclass_fields__
    assert classical_service(GENEROUS, 1000) == (100_000, 10_000)   # PER LANE, PER INSTANCE
    demand = P.GE2021_TILES_TOTAL * 728
    # the two counts the one multiple was standing in for, and they differ by 10x
    assert -(-demand // 100_000) == 90
    assert -(-demand // 10_000) == 894
    sp = P.preset_params("ge2021-d27")
    assert sp.syndrome_bandwidth == 100_000 * sp.readout_lanes
    assert sp.decoder_service == 10_000 * sp.decoder_instances


def test_the_factory_latency_is_declared_not_reconstructed() -> None:
    """⚠ `period × count` does not invert `⌈latency / count⌉`: ⌈135/28⌉×28 = 140 ≠ 135."""
    for name in ("ge2021-d27", "ge2021-d27-1factory"):
        M = P.preset(name)
        assert M.factory_latency == P.CCZ_FACTORY_CYCLES == 135
    F28 = P.preset("ge2021-d27")
    assert F28.factory_period * F28.factory_count == 140      # the reconstruction, wrong
    assert F28.factory_latency == 135                          # the declaration, right


def test_the_reaction_derivation_includes_every_declared_term() -> None:
    """⚠ REGRESSION: `transit_ns` was declared, documented as kept separate so it "cannot hide
    inside a headline", and then omitted from the total and from `parts()` — which dropped it from
    the headline.  Both quoted directions moved the way that flattered the papers."""
    from ftq_vm.backend.reaction import GENEROUS, derive
    r = derive(GENEROUS, 27, 27 * 27 - 1)
    assert r.total_ns == sum(v for _n, v in r.parts())
    assert r.transit_ns == GENEROUS.transit_ns
    assert abs(r.total_ns - 4724) < 1                     # 4.72 us, not the 4.52 once quoted
    # The claim that survives: defensible at d = 27, and it fails as d grows.
    assert derive(GENEROUS, 27, 27 * 27 - 1).total_ns < 10_000
    assert derive(GENEROUS, 51, 51 * 51 - 1).total_ns > 10_000


# ─────────────────────────────────────────────────────────────────────────────
# Causality: syndrome records and decode obligations
# ─────────────────────────────────────────────────────────────────────────────


def test_merge_too_short() -> None:
    M = _machine(distance=27, durations={**_machine().durations, "gate2q": 1})
    expect_fault("@0cy  gate2q  gate=0  [q[0], q[1]]\n", M, "MergeTooShort")


def test_rounds_per_logical_op_is_not_the_code_distance() -> None:
    """★ E2 REGRESSION — the VM rejected a REAL PUBLISHED ARCHITECTURE as unsound.

    `r = d` is the surface-code instance of the fault-tolerance requirement, not the requirement;
    the general condition is `r = Θ(d)` and the constant belongs to the gadget.  Cain–Xu 2026 costs
    qLDPC code surgery at `τ_s ≈ 2·d_p/3` = 14 cycles at `d_p = 20`
    (Library/2603.28627/source/main.tex:279, :489, :586, :766) — and `MergeTooShort` refused that
    paper's own SHIPPED, COSTED architecture, not merely the ~1-cycle variant it labels future work.
    A VM that refuses a published machine is not being conservative, it is being wrong."""
    surgery = ("@0cy   gate2q  gate=0  [q[0], q[1]]\n"
               "@14cy  decode_syndrome  rounds=14  [q[0], q[1]]\n")
    expect_ok(surgery, P.preset("cainxu-lp-d20"))
    # and the surface reading is untouched: the same 14-cycle merge on a d=27 machine still faults
    expect_fault("@0cy  gate2q  gate=0  [q[0], q[1]]\n",
                 _machine(distance=27, rounds_per_logical_op=None,
                          durations={**_machine().durations, "gate2q": 14}), "MergeTooShort")


def test_a_machine_may_declare_a_gadget_shorter_than_its_distance() -> None:
    """The ~1-cycle single-shot surgery Cain–Xu points at (main.tex:238) must be *expressible*."""
    M = _machine(distance=20, rounds_per_logical_op=1,
                 durations={**_machine().durations, "gate2q": 1})
    expect_ok("@0cy  gate2q  gate=0  [q[0], q[1]]\n", M)


def test_routing_is_a_contended_resource_not_only_an_area() -> None:
    """⚠ D3.  `routing_tiles` entered the board and the syndrome rate and nothing else, so two
    operations wanting the same hallway was not a fault the VM could express — while in GE2021's
    layout the routing region is the contended thing.  Lean already declared the capacity
    (`Machine.routingBandwidth`, pinned to 1 by `SystemGaps.routing_is_serial`); the VM had no
    counterpart.  This is a COUNT, not a geometry: whether a corridor can reach a patch stays out
    of scope, because the IR has no notion of a route."""
    two = ("@0cy  transit  channel=0  [q[0]]\n"
           "@0cy  transit  channel=0  [q[1]]\n")
    expect_fault(two, _machine(routing_channels=1), "RoutingCongestion")
    expect_ok(two, _machine(routing_channels=2))
    expect_ok(two, _machine())            # undeclared => the gate is inactive, as for every capacity


def test_a_merge_occupies_a_corridor_and_a_single_patch_measurement_does_not() -> None:
    """★ N4 — THE GATE WAS DECLARED AND UNREACHABLE.  It counted `transit` operations, and not one
    of the seventeen checked-in listings contains a single `transit`: the Shor listings are entirely
    `request_magic` and the Cain–Xu ones entirely `measure` / `decode_syndrome`.  So
    `RoutingCongestion` was differentially tested and could not fire on any shipped artifact.

    A multi-patch operation is a lattice-surgery merge and a merge joins its patches through the
    routing region; a single-patch measurement is transversal.  ⚠ THE NEGATIVE HALF IS THE POINT:
    without it "charge routing to everything" would pass the same test and mean nothing."""
    merges = ("@0cy  measure  basis=0  [q[0], q[1]]\n"
              "@0cy  measure  basis=0  [q[2], q[3]]\n")
    expect_fault(merges, _machine(routing_channels=1), "RoutingCongestion")
    expect_ok(merges, _machine(routing_channels=2))
    # ...and two SINGLE-patch measurements at the same instant occupy nothing
    singles = ("@0cy  measure  basis=0  [q[0]]\n"
               "@0cy  measure  basis=0  [q[1]]\n")
    expect_ok(singles, _machine(routing_channels=0))
    # nor do the classical opcodes, however many sites they name
    expect_ok("@0cy   gate2q  gate=0  [q[0], q[1]]\n"
              "@27cy  decode_syndrome  rounds=27  [q[0], q[1]]\n",
              _machine(routing_channels=1))


def test_routing_congestion_fires_on_a_shipped_listing() -> None:
    """★ AND IT REACHES THE ARTIFACT, WHICH IS WHAT "UNREACHABLE" MEANT.

    `shor_full.sysprog` peaks at ONE corridor — its `request_magic` blocks are serial — so the
    1-factory preset's declared single channel is exactly at the boundary: one fewer and the shipped
    Shor listing is rejected.  A check whose capacity has never been binding on a real program is
    the thing this repository keeps calling a claim."""
    import pathlib
    root = pathlib.Path(__file__).resolve().parents[2] / "listings"
    prog = parse_listing((root / "shor_full.sysprog").read_text(encoding="utf-8"))
    env = {"R": 4, "A": 2, "T": 2, "N": 4}
    M = P.preset("ge2021-d27-1factory")
    assert M.routing_channels == 1
    assert P.run(prog, M, env).peak_routing == 1
    assert S.summarize(prog, M, env).peak_routing == 1
    with pytest.raises(P.VMError) as e:
        P.run(prog, dataclasses.replace(M, routing_channels=0), env)
    assert e.value.kind == "RoutingCongestion"


def test_the_decoder_queue_decides_when_not_merely_whether() -> None:
    """★ `decoder_queue` WAS READ ONLY INSIDE THE FAULT'S MESSAGE.

    The gate fired on `arrivals > service` alone while its own text said "the backlog grows by R per
    cycle and passes the queue of Q at cycle Q // R + 1" — so the queue named a cycle the check did
    not consult, and perturbing it changed a string.  With a constant arrival rate the backlog is
    `rate x t`, so a program that ENDS before that cycle has not overflowed anything.

    ⚠ THIS IS A REAL WEAKENING and the negative control below is what makes it visible: the same
    machine now accepts a short program and rejects a long one."""
    # 728 arriving, 1 retired: the backlog grows by 727 a cycle.
    short = _machine(checks_per_round=728, syndrome_bandwidth=10**9,
                     decoder_service=1, decoder_queue=10**6)
    # a 1-cycle program: the queue absorbs 1,375 cycles of backlog, so nothing overflows
    expect_ok("@0cy  request_ancilla  [q[0]]\n", short)
    assert 10**6 // 727 + 1 == 1376
    # the SAME machine, a program that runs past cycle 1,376
    long_prog = ("@0cy     request_ancilla  [q[0]]\n"
                 "@2000cy  request_ancilla  [q[0]]\n")
    expect_fault(long_prog, short, "DecoderOverflow")
    # and `None` reads as a queue of ZERO, which is exactly the old behaviour
    expect_fault("@0cy  request_ancilla  [q[0]]\n",
                 dataclasses.replace(short, decoder_queue=None), "DecoderOverflow")


def test_decode_of_nothing() -> None:
    expect_fault("@0cy  decode_syndrome  rounds=1  [q[0]]\n", _machine(), "DecodeOfNothing")


def test_rounds_mismatch() -> None:
    expect_fault("@0cy   gate2q  gate=0  [q[0], q[1]]\n"
                 "@27cy  decode_syndrome  rounds=999  [q[0], q[1]]\n",
                 _machine(), "RoundsMismatch")


def test_decoder_input_is_the_declared_bands_not_the_code_distance() -> None:
    """⚠ THE RULE: anything not in the AST cannot be part of the verification.

    An instruction that names two records transmits two bits — at ANY code distance.  The previous
    implementation returned `rounds x patches x checks_per_round`, which is the same number whatever
    the listing says, i.e. a restatement of the machine rather than a reading of the program."""
    b = P.Band(base=Lit(0), length=Lit(2))
    op = P.Op("decode_syndrome", (0, 1), 0, params=(("rounds", Lit(27)),), reads=(b,))
    assert P.decode_input_bits(op, {}) == 2
    # the SAME instruction on a d=51 machine still transmits two bits
    assert P.decode_input_bits(op, {}) == 2


def test_an_op_that_declares_no_records_transmits_nothing() -> None:
    """The honest zero.  A program with no record declarations must report NO bits delivered, rather
    than being credited with the volume its code would have produced — that credit is exactly what
    made the old figure invariant to the program."""
    op = P.Op("decode_syndrome", (0, 1), 0, params=(("rounds", Lit(27)),))
    assert P.decode_input_bits(op, {}) == 0


def test_band_length_is_symbolic_and_read_from_the_program() -> None:
    """The count may be an expression over loop variables; it is still syntactic."""
    b = P.Band(base=Lit(0), length=Mul(Var("R"), Lit(728)))
    op = P.Op("decode_syndrome", (0,), 0, params=(("rounds", Lit(1)),), reads=(b,))
    assert P.decode_input_bits(op, {"R": 27}) == 19_656
    assert P.decode_input_bits(op, {"R": 1}) == 728


def test_extraction_incomplete_fires_on_an_under_declared_extraction() -> None:
    """⚠ WHERE THE CODE LEGITIMATELY ENTERS: as the RIGHT-HAND SIDE of a comparison.

    The program DECLARES how many records it extracts; `required_records` says how many generators
    the declared code has; they are compared and it FAILS.  That is falsifiable.  Using the
    right-hand side *instead of* the declaration is the assumption the rule forbids."""
    M = _machine(checks_per_round=728)
    good = P.Op("decode_syndrome", (0, 1), 0, params=(("rounds", Lit(27)),),
                reads=(P.Band(Lit(0), Lit(27 * 2 * 728)),))
    P.check_extraction_complete(M, [good], {})            # complete: accepted
    bad = P.Op("decode_syndrome", (0, 1), 0, params=(("rounds", Lit(27)),),
               reads=(P.Band(Lit(0), Lit(27 * 2 * 728 - 1)),))
    with pytest.raises(P.VMError) as ei:
        P.check_extraction_complete(M, [bad], {})
    assert ei.value.kind == "ExtractionIncomplete"


def test_required_records_is_code_general_not_surface_specific() -> None:
    """The spec side reads the BLOCK structure, so a [[1122,148]] lifted-product block is charged
    all 974 of its generators — not a surface `d^2 - 1`."""
    surf = _machine(checks_per_round=728)
    assert P.required_records(surf, 27, 2) == 39_312
    lp = _machine(checks_per_round=7, logical_per_block=148, checks_per_block=974)
    assert P.required_records(lp, 1, 1) == 974          # one block, all n-k generators
    assert P.required_records(lp, 1, 148) == 974        # still ONE block
    assert P.required_records(lp, 1, 149) == 2 * 974    # spills to a second block


def test_decode_overdue() -> None:
    expect_fault("@0cy  gate2q  gate=0  [q[0], q[1]]\n",
                 _machine(max_undecoded_rounds=5), "DecodeOverdue")


def test_a_correct_merge_then_decode_passes() -> None:
    """The negative control.  Without it, every test above could be passing for the wrong reason."""
    expect_ok("@0cy   gate2q  gate=0  [q[0], q[1]]\n"
              "@27cy  decode_syndrome  rounds=27  [q[0], q[1]]\n",
              _machine(distance=27, max_undecoded_rounds=27))


# ─────────────────────────────────────────────────────────────────────────────
# Reaction — unreachable by random generation, see the module docstring
# ─────────────────────────────────────────────────────────────────────────────


def _reaction_machine(**over) -> P.Machine:
    return _machine(resolve_extra={"measure": 10}, **over)


def test_reaction_violation() -> None:
    """`b` starts after `a` RELEASES the wire but before `a`'s outcome RESOLVES.

    ⚠ The gap between 27 and 37 is the entire content of the check.  Start `b` before 27 and this
    is an ordinary `ResourceConflict`, which is why random programs never reach here."""
    expect_fault("@0cy   measure  basis=0  [q[0]]\n"
                 "@30cy  measure  basis=0  adaptive=1  [q[0]]\n",
                 _reaction_machine(), "ReactionViolation")


def test_reaction_satisfied_at_the_resolve_boundary() -> None:
    """One cycle later is legal — the boundary is `start + dur + resolve`, exclusive."""
    expect_ok("@0cy   measure  basis=0  [q[0]]\n"
              "@37cy  measure  basis=0  adaptive=1  [q[0]]\n", _reaction_machine())


def test_adaptive_zero_is_not_adaptive() -> None:
    """⚠ REGRESSION: the two engines read this marker differently.

    `causality.check_reaction` tested the VALUE; `summary` tested only that the key was present.
    So `adaptive=0` — which the grammar accepts, the operand being an arbitrary expression — was a
    `ReactionViolation` in the fast engine and clean in the reference."""
    a, b = _both("@0cy   measure  basis=0  [q[0]]\n"
                 "@30cy  measure  basis=0  adaptive=0  [q[0]]\n", _reaction_machine())
    assert b[0] == "ok", f"expander gave {b}"
    assert a[0] == "ok", f"summarizer gave {a} — it is reading the key, not the value"
    assert a[1] == b[1]


def test_an_unmarked_op_is_pauli_frame_corrected() -> None:
    expect_ok("@0cy   measure  basis=0  [q[0]]\n"
              "@30cy  measure  basis=0  [q[0]]\n", _reaction_machine())


# ─────────────────────────────────────────────────────────────────────────────
# Magic-state provenance
# ─────────────────────────────────────────────────────────────────────────────


def test_magic_not_ready() -> None:
    M = _machine(factory_count=4, factory_period=1000, factory_initial=1)
    expect_fault("@0cy    request_magic  factory=0  [q[0]]\n"
                 "@100cy  request_magic  factory=1  [q[1]]\n", M, "MagicNotReady")


def test_factory_conflict() -> None:
    M = _machine(factory_count=4, factory_period=1, factory_initial=100)
    expect_fault("@0cy   request_magic  factory=0  [q[0]]\n"
                 "@10cy  request_magic  factory=0  [q[1]]\n", M, "FactoryConflict")


def test_factory_index_must_be_in_the_declared_bank() -> None:
    """★ A8 REGRESSION — double-booking was checked; MEMBERSHIP was not.

    `request_magic factory=999` against a machine declaring one factory passed BOTH engines.  This
    was live on shipped artifacts, not hypothetical: every compiled and hand-written listing named
    `factory=0..7` while being priced on `ge2021-d27-1factory`, which declares one.  The eight
    blocks of a Toffoli are SERIAL, so one factory really does serve them — the labels were wrong,
    not the bank.  Both emitters now use `k % F`."""
    M = _machine(factory_count=1, factory_period=1, factory_initial=100)
    expect_fault("@0cy  request_magic  factory=999  [q[0]]\n", M, "FactoryOutOfRange")
    expect_ok("@0cy  request_magic  factory=0  [q[0]]\n", M)
    # undeclared bank => not checked, as for every capacity
    expect_ok("@0cy  request_magic  factory=999  [q[0]]\n",
              _machine(factory_period=1, factory_initial=100))


def test_exceeding_the_bank_is_now_impossible_rather_than_a_separate_fault() -> None:
    """⚠ `FactoryStarved` was DELETED because A8 made it unreachable, and an unreachable check is a
    claim, not a check.

    Every `request_magic` must carry `factory=`; an index outside `[0, F)` is `FactoryOutOfRange`;
    two concurrent requests on one index are `FactoryConflict`.  So concurrent requests carry
    distinct indices from a set of size `F`, and their count cannot exceed `F`.  There is no third
    case, and this test is the enumeration of that argument."""
    M = _machine(factory_count=2, factory_period=1, factory_initial=100)
    three = "@0cy  request_magic  factory={}  [q[0]]\n@0cy  request_magic  factory={}  [q[1]]\n@0cy  request_magic  factory={}  [q[2]]\n"
    expect_fault(three.format(0, 1, 2), M, "FactoryOutOfRange")   # an index outside the bank
    expect_fault(three.format(0, 1, 0), M, "FactoryConflict")     # or a repeat
    assert not hasattr(P, "FactoryStarved")


def test_warm_bank_delivers_before_the_first_request() -> None:
    """The bank runs continuously; a request at cycle 5000 draws on 5 states already made."""
    M = _machine(factory_count=4, factory_period=1000, factory_initial=0)
    expect_ok("@5000cy  request_magic  factory=0  [q[0]]\n", M)


def test_distillation_failure_stretches_the_delivery_interval() -> None:
    """`factory_success` is the MEAN attempts-to-success, not a worst case."""
    M = _machine(factory_count=4, factory_period=100,
                 factory_success_num=1, factory_success_den=2)
    assert P.effective_factory_period(M) == 200
    M2 = dataclasses.replace(M, factory_success_num=9, factory_success_den=10)
    assert P.effective_factory_period(M2) == 112       # ceil(100 / 0.9), a mean not a bound


# ─────────────────────────────────────────────────────────────────────────────
# Front end
# ─────────────────────────────────────────────────────────────────────────────


def test_unknown_opcode_is_a_parse_error() -> None:
    with pytest.raises(ParseError):
        parse_listing("@0cy  teleport  [q[0]]\n")


def test_an_operand_the_opcode_does_not_accept() -> None:
    with pytest.raises(ParseError):
        parse_listing("@0cy  gate1q  rounds=3  [q[0]]\n")


def test_required_operands_are_required() -> None:
    """⚠ REGRESSION: an optional operand is not a weaker check, it is NO check.

    `decode_syndrome [q[0]]` used to parse, and then retired the accumulated rounds unchallenged
    on both engines because `RoundsMismatch` is guarded on the operand being present."""
    with pytest.raises(ParseError):
        parse_listing("@0cy  decode_syndrome  [q[0]]\n")
    with pytest.raises(ParseError):
        parse_listing("@0cy  request_magic  [q[0]]\n")


def test_a_listing_records_the_machine_its_literals_were_computed_for() -> None:
    """★ A7 REGRESSION — a d=27 schedule was accepted and priced as a d=51 schedule.

    A schedule's block spacing and loop periods are LITERALS (135 and 1080 in `shor_full.sysprog`
    are `blockCyclesF 27 1` and `toffoliCycles 27`).  Nothing in the printed text recorded which
    machine they were computed for, so the same text ran against another distance without
    complaint.  `MergeTooShort` cannot catch it: `request_magic` leaves no measurement record, so
    the distance never enters.  Same class as the `12000`-vs-`135` bug the `Time` type exists to
    prevent — the unit travelled with the magnitude and the distance did not."""
    import pathlib
    root = pathlib.Path(__file__).resolve().parents[2] / "listings"
    prog = parse_listing((root / "shor_full.sysprog").read_text())
    assert prog.provenance == {"d": 27, "react": 10, "factories": 1}
    env = {"R": 8, "A": 4, "T": 4, "N": 8}
    expect_ok_env = P.preset("ge2021-d27-1factory")
    P.run(prog, expect_ok_env, env)                       # its own machine: fine
    d51 = dataclasses.replace(expect_ok_env, distance=51)
    for engine in (P.run, S.summarize):
        try:
            engine(prog, d51, env)
            raise AssertionError(f"{engine.__name__} priced a d=27 schedule on a d=51 machine")
        except P.VMError as e:
            assert e.kind == "ScheduleMismatch", e.kind


def test_the_provenance_check_is_asymmetric_on_the_bank_size() -> None:
    """⚠ A schedule built for FEWER factories is conservative, not wrong — rejecting it would
    repeat the over-strictness that made `MergeTooShort` refuse a published architecture.  Only the
    unsafe direction faults, and it is the one the supply ledger would otherwise have to catch."""
    import pathlib
    root = pathlib.Path(__file__).resolve().parents[2] / "listings"
    env = {"R": 8, "A": 4, "T": 4, "N": 8}
    f1 = parse_listing((root / "shor_full.sysprog").read_text())
    f28 = parse_listing((root / "shor_full_28factories.sysprog").read_text())
    P.run(f1, P.preset("ge2021-d27"), env)                # F=1 listing on a 28-bank: allowed
    try:
        P.run(f28, P.preset("ge2021-d27-1factory"), env)  # F=28 listing on a 1-bank: not
        raise AssertionError("a 28-factory schedule was priced on a 1-factory bank")
    except P.VMError as e:
        assert e.kind == "ScheduleMismatch", e.kind


def test_a_listing_without_provenance_is_not_checked_and_that_is_stated() -> None:
    """A hand-written listing is in scope by design and cannot carry provenance it never had."""
    prog = parse_listing("@0cy  gate1q  gate=0  [q[0]]\n")
    assert prog.provenance is None
    expect_ok("@0cy  gate1q  gate=0  [q[0]]\n", _machine(distance=27))


def test_a_site_must_be_named_as_a_qubit() -> None:
    with pytest.raises(ParseError):
        parse_listing("@0cy  gate1q  gate=0  [7]\n")


def test_unbound_parameters_are_reported_including_in_operands() -> None:
    """⚠ REGRESSION: `free_names` walked indices and start times but not OPERANDS.

    An unbound name reads 0, exactly as Lean's `IdxExpr.eval` does — so `adaptive=ZZ` silently
    switched the reaction obligation OFF, and `rounds=ZZ` silently made a decode retire an
    unchecked count."""
    prog = parse_listing("@0cy  measure  basis=0  adaptive=ZZ  [q[YY]]\n")
    assert P.free_names(prog) == {"ZZ", "YY"}


def test_a_non_surface_machine_is_shipped_and_is_not_a_surface_code() -> None:
    """★ E1 — until this preset existed, every machine in the file was `_surface`.

    That is why a check reading `distance` where it meant `rounds per logical operation` could not
    be told apart from a correct one.  Values are Cain–Xu 2026's own: processor code
    lp₂₀^{3,5} = [[1122, 148, ≤20]] (main.tex:59), surgery `τ_s ≈ 2d_p/3` = 14 cycles (:279 &c.),
    and a **1 ms** stabiliser cycle (:177) — a thousand times GE2021's."""
    M = P.preset("cainxu-lp-d20")
    assert M.cycle_ns == 1_000_000                 # 1 ms, not GE2021's 1 us
    assert M.rounds_per_logical_op == 14 and M.distance == 20
    assert M.qubits_per_logical != 2 * (M.distance + 1) ** 2   # NOT the surface formula
    assert M.checks_per_round != M.distance ** 2 - 1          # NOT the surface formula
    # a high-rate block code is cheap per logical qubit, which is the whole point of the family
    assert M.qubits_per_logical < P.preset("ge2021-d27").qubits_per_logical // 100


def test_a_machine_with_no_declared_reaction_diagnoses_instead_of_crashing() -> None:
    """⚠ E5 — `f"{None:,}"` RAISES, and every preset declared a 10 µs reaction, so the reporting
    layer had never met a machine that declares none.  The first one took it down with a
    `TypeError`.  `grep -ic reaction` on Cain–Xu 2026 returns 0: its logic is Pauli-product
    measurement with a tracked Clifford frame and it states no control-loop latency anywhere.
    No declared reaction is not a zero reaction — and it does mean `ReactionViolation` cannot fire
    on such a machine, which is a real loss of coverage and is reported as one."""
    from ftq_vm.backend.diagnose import diagnose
    M = P.preset("cainxu-lp-d20")
    assert M.resolve_extra is None and M.assumed_reaction_ns is None
    prog = parse_listing("@0cy   gate2q  gate=0  [q[0], q[1]]\n"
                         "@14cy  decode_syndrome  rounds=14  [q[0], q[1]]\n")
    rows = diagnose(P.run(prog, M, {}), M, {}).rows
    assert any(r[0] == "REACTION" and r[2] == "NOT DECLARED" for r in rows)


def test_a_loop_variable_is_not_free_in_its_own_body() -> None:
    prog = parse_listing("for i in 0 ..< 4 every 8cy:\n  @0cy  gate1q  gate=0  [q[i]]\n")
    assert P.free_names(prog) == set()


# ─────────────────────────────────────────────────────────────────────────────
# The summarizer's contract: exact, or refuse
# ─────────────────────────────────────────────────────────────────────────────


def test_shadowed_loop_variable_is_refused_not_answered() -> None:
    """⚠ REGRESSION, and the worst kind: this was a silent UNDER-count.

    The iteration space is keyed by variable name, so an inner `for t in 0 ..< t` re-bound `t`
    while the bound constraint `t <= t - 1` collapsed the domain to empty.  The summarizer returned
    `events = 0` for a program the expander expands to 3 — no fault, no refusal, just a smaller
    number, which is the direction that flatters a resource claim."""
    text = ("for t in 0 ..< 3 every 50cy:\n"
            "  for t in 0 ..< t every 5cy:\n"
            "    @0cy  request_ancilla  [q[t]]\n")
    M = _machine()
    with pytest.raises(S.Unsupported):
        S.summarize(parse_listing(text), M, {})
    assert P.run(parse_listing(text), M, {}).events == 3


def test_the_unshadowed_control_is_priced_exactly() -> None:
    """The attributable negative control: same nest, distinct names, both engines agree."""
    text = ("for s in 0 ..< 3 every 50cy:\n"
            "  for t in 0 ..< s every 5cy:\n"
            "    @0cy  request_ancilla  [q[t]]\n")
    expect_ok(text, _machine())
    assert S.summarize(parse_listing(text), _machine(), {}).events == 3


def test_a_triangular_nest_is_summed_not_enumerated() -> None:
    """The IQFT's shape.  `sum_{i<R} i = R(R-1)/2` — at R = 100000 the expander cannot be run."""
    # ⚠ The outer period must dominate the inner loop's whole span, or the trips overlap in time
    # and the profile is materialised instead of compressed — so it is `2*R`, not a constant.
    text = ("for i in 0 ..< R every 2*Rcy:\n"
            "  for k in 0 ..< i every 2cy:\n"
            "    @0cy  gate1q  gate=0  [q[k]]\n")
    r = S.summarize(parse_listing(text), _machine(), {"R": 100_000})
    assert r.events == 100_000 * 99_999 // 2


def test_a_range_that_can_change_sign_is_refused() -> None:
    text = ("for i in 0 ..< 5 every 40cy:\n"
            "  for k in i - 2 ..< 3 every 4cy:\n"
            "    @0cy  gate1q  gate=0  [q[k]]\n")
    with pytest.raises(S.Unsupported):
        S.summarize(parse_listing(text), _machine(), {})


# ─────────────────────────────────────────────────────────────────────────────
# ⚠★★★★★★ THE PARALLEL-PPM AUDIT BOUNDARY, PINNED ON BOTH ENGINES.
#
# `docs/design/SYSTEM_MODEL_ASSUMPTIONS.md` §4: the VM is "deliberately blind to what a gate does".  These
# four tests turn that sentence into a regression, on the one question a parallel-PPM claim rests
# on: may two surgery merges share a time window?
#
# There is no merge syscall.  On the shipped path a merge is a `.measure`: `schedStmt`
# (`FormalRV/System/Compile.lean:366,371`) emits `kind := .measure 0` — the LITERAL 0 — for both
# its `.meas` and `.measSel` arms, and `SysOpKind.measure` holds only that one `Nat`.  (The same
# holds for `gate2q`; the opcode is not what erases the axis — no opcode has a field for one.)
#
# So the commuting layer `Z0Z4 || Z2Z4` and the ANTICOMMUTING layer `Z0Z4 || X2X4` are THE SAME
# LISTING.  The Lean rail proves it in `FormalRV/System/PPMBridge.lean` (`good_and_bad_emit_the_same_trace`,
# `onesite_admits_an_anticommuting_pair`, and `measure_occ_depends_only_on_qubits`
# which proves it GENERALLY rather than per-instance); this is the other rail.
# ─────────────────────────────────────────────────────────────────────────────

#: `Z0Z4 || Z2Z4` — commutes (same kind on the shared wire 4).  Physically co-measurable.
#: `Z0Z4 || X2X4` — ANTICOMMUTES.  Physically impossible in one merge.
#: Both name the same sites, because a site list has no kind.
_LAYER_FULL_SUPPORT = ("@0cy  measure  basis=0  [q[0], q[4]]\n"
                       "@0cy  measure  basis=0  [q[2], q[4]]\n")

#: A one-site PROXY for `Compile.cczOps`-style under-naming (`cczOps` names `[q, m]` — one data
#: wire per block, not the full support; `docs/design/SYSTEM_MODEL_ASSUMPTIONS.md` §1, seam 5).  A PROXY, not
#: `cczOps` itself — nothing here claims to have run `cczOps`.
_LAYER_UNDER_NAMED = ("@0cy  measure  basis=0  [q[0]]\n"
                      "@0cy  measure  basis=0  [q[2]]\n")


def _commutes(p: list, q: list) -> bool:
    """GF(2) commutation of two sparse Pauli products, as `PauliRotation.commF` computes it:
    they commute iff the number of shared wires carrying DIFFERENT kinds is even."""
    kq = dict(q)
    return sum(1 for w, k in p if w in kq and kq[w] != k) % 2 == 0


def _lower(*products: list) -> str:
    """The lowering under test: one merge per product, all in one window, naming the full support.
    ⚠ THE KIND IS DROPPED HERE — that is not a shortcut in the test, `SysOpKind.measure` carries a single
    `basis : Nat` that `schedStmt` hard-codes to 0.  There is no field for a per-wire Pauli axis."""
    return "".join("@0cy  measure  basis=0  [" + ", ".join(f"q[{w}]" for w, _ in prod) + "]\n"
                   for prod in products)


def test_a_sound_and_an_unsound_ppm_layer_lower_to_the_same_listing() -> None:
    """⚠ THE FINDING IS NOT THAT THE VM IS PERMISSIVE — IT IS THAT THE VM IS NOT BEING ASKED.

    Two DIFFERENT layers, separated by the commutation relation, lowered by the SAME function to
    the SAME text.  Commutation is not under-checked by this IR; it is absent from it, so no
    verdict either engine returns can separate them — there is only one program.
    """
    zz, xx = [(0, "Z"), (4, "Z")], [(2, "X"), (4, "X")]
    zz2 = [(2, "Z"), (4, "Z")]

    # The two layers are genuinely different: one is co-measurable, the other is not.
    assert _commutes(zz, zz2) is True
    assert _commutes(zz, xx) is False

    # And the lowering sends them to the same listing.
    assert _lower(zz, zz2) == _lower(zz, xx) == _LAYER_FULL_SUPPORT


def test_full_support_naming_refuses_the_anticommuting_layer() -> None:
    """★★★★ The conservative direction, and it is a THEOREM, not a coincidence:
    anticommuting products cannot have disjoint support (`PPMBridge.commF_of_disjoint_support`),
    so naming the full support makes `ResourceConflict` fire on every unsound co-scheduled pair.

    ⚠ It fires on the COMMUTING layer too — same listing — so this is a conservative proxy for
    commutation and provably not a faithful one.
    """
    expect_fault(_LAYER_FULL_SUPPORT, _machine(), "ResourceConflict")


def test_undernamed_anticommuting_merges_are_accepted_and_priced() -> None:
    """⚠★★★★★★ THE GAP, PINNED.  Under the shipped `cczOps` naming the shared patch is never
    named, so ownership cannot fire and a physically impossible surgery layer is admitted — and
    costed — by both engines.

    Seam 5 (one data wire per block vs three) is therefore an AUDIT question, not only the 1.92x
    occupancy question §1 records it as.  If the lowering is ever changed to name the full support
    this test must be updated; that is the point of pinning it.
    """
    expect_ok(_LAYER_UNDER_NAMED, _machine())


def test_disjoint_merges_do_layer_in_parallel() -> None:
    """★★★ The attributable negative control.  Genuinely disjoint merges are accepted, so the
    refusal above is attributable to the shared patch and not to a VM that refuses every width-2
    layer.  Without this, `test_full_support_naming_refuses...` proves nothing.
    """
    expect_ok("@0cy  measure  basis=0  [q[0], q[1]]\n"
              "@0cy  measure  basis=0  [q[2], q[3]]\n", _machine())


# -----------------------------------------------------------------------------
# Qubit routing, as a LATENCY rather than a geometry
# -----------------------------------------------------------------------------


def _routed(base_lat: int = 40, per_qubit: int = 0, **over) -> P.Machine:
    """A machine that DECLARES its routing cost model: `base + per_qubit x n`."""
    return dataclasses.replace(_machine(), routing_latency_base=base_lat,
                               routing_latency_per_qubit=per_qubit, **over)


def test_a_joint_operation_needs_its_operands_brought_together() -> None:
    """The model, as a test.  A two-qubit gate on arbitrary qubits is free on no hardware: on atoms
    and ions they must be transported; on superconducting hardware a SWAP network must make them
    adjacent.  One mechanism-free latency covers both, and the VM never learns which."""
    expect_fault("@0cy  gate2q  gate=0  [q[0], q[1]]\n", _routed(), "NotColocated")


def test_a_completed_route_licenses_the_gate() -> None:
    """The attributable half - the check must fire on the ABSENCE of a route, not on joint ops."""
    expect_ok("@0cy   route  [q[0], q[1]]\n"
              "@40cy  gate2q  gate=0  [q[0], q[1]]\n", _routed())


def test_routing_is_order_independent() -> None:
    """`route [B, A]` brings the same group together as `route [A, B]`: a route establishes a SET."""
    expect_ok("@0cy   route  [q[1], q[0]]\n"
              "@40cy  gate2q  gate=0  [q[0], q[1]]\n", _routed())


def test_a_route_to_a_new_partner_dissolves_the_old_group() -> None:
    """THE STATEFUL PART, and the reason the summarizer refuses.  Routing A to C moves A away from
    B, so a later joint operation on A and B needs a fresh route.  A model that only asked "was
    there ever a route" would accept this."""
    expect_fault("@0cy    route  [q[0], q[1]]\n"
                 "@40cy   route  [q[0], q[2]]\n"
                 "@200cy  gate2q  gate=0  [q[0], q[1]]\n", _routed(), "NotColocated")


def test_a_route_does_not_license_a_qubit_outside_its_group() -> None:
    expect_fault("@0cy   route  [q[0], q[1]]\n"
                 "@40cy  gate2q  gate=0  [q[0], q[2]]\n", _routed(), "NotColocated")


def test_a_route_licenses_every_pair_inside_its_group() -> None:
    """★ A GROUP ROUTE PAYS ONCE AND LICENSES THE WHOLE GROUP.

    `route [A, B, C]` makes A, B and C mutually operable, so any pair among them may interact.  An
    earlier version keyed on the EXACT operand set and rejected `gate2q [A, B]` after
    `route [A, B, C]` — backwards, since the three-qubit call is the more expensive one and would
    then have licensed less than a two-qubit call."""
    for a, b in ((0, 1), (1, 2), (0, 2)):
        expect_ok("@0cy   route  [q[0], q[1], q[2]]\n"
                  f"@40cy  gate2q  gate=0  [q[{a}], q[{b}]]\n", _routed())


def test_membership_is_per_qubit_so_a_reroute_moves_only_that_qubit() -> None:
    """★ Routing A elsewhere leaves B and C together.  A model that dissolved the whole group would
    force a needless re-route; one that kept A in it would permit an impossible gate."""
    prog = ("@0cy    route  [q[0], q[1], q[2]]\n"
            "@40cy   route  [q[0], q[9]]\n")
    expect_ok(prog + "@300cy  gate2q  gate=0  [q[1], q[2]]\n", _routed())
    expect_fault(prog + "@300cy  gate2q  gate=0  [q[0], q[1]]\n", _routed(), "NotColocated")


def test_the_routing_latency_grows_with_the_group_size() -> None:
    """★ THE COST MODEL IS AFFINE IN THE GROUP SIZE, AND DECLARED.

    Bringing `n` qubits mutually together is not the job of bringing two.  A flat latency would make
    `route [q0..q99]` as cheap as `route [q0, q1]` — a free lunch, and the exact shape of under-charge
    this VM exists to refuse.  `per_qubit = 0` recovers a flat cost, declared rather than assumed."""
    M = _routed(base_lat=27, per_qubit=3)
    for n in (2, 3, 5, 10):
        assert M.dur_of("route", n) == 27 + 3 * n
    assert _routed(base_lat=27, per_qubit=0).dur_of("route", 50) == 27   # flat is expressible


def test_single_qubit_operations_need_no_route() -> None:
    """Local by definition.  If this failed, the check would be charging routing to operations that
    join nothing."""
    expect_ok("@0cy  gate1q  gate=0  [q[0]]\n", _routed())


def test_undeclared_routing_latency_declares_nothing() -> None:
    """`None` MEANS NOT DECLARED, NOT FREE.  A machine that has not said what routing costs makes no
    claim about it, so the check is silent - and a listing that tries to `route` anyway is rejected
    as `ZeroDuration` rather than being handed a free move."""
    plain = _machine()
    assert plain.routing_latency_base is None
    expect_ok("@0cy  gate2q  gate=0  [q[0], q[1]]\n", plain)
    expect_fault("@0cy  route  [q[0], q[1]]\n", plain, "ZeroDuration")


def test_the_routing_latency_binds() -> None:
    """Move the declared latency and the earliest legal start of every joint operation moves with
    it - the parameter is live, not a decoration."""
    for lat in (10, 40, 100):
        M = _routed(lat)
        expect_ok("@0cy   route  [q[0], q[1]]\n"
                  "@" + str(lat) + "cy  gate2q  gate=0  [q[0], q[1]]\n", M)
        expect_fault("@0cy  gate2q  gate=0  [q[0], q[1]]\n", M, "NotColocated")


def test_the_routed_preset_makes_the_check_reachable_on_a_machine() -> None:
    """A check no preset enables is a claim.  `ge2021-d27-routed` declares one."""
    M = P.preset("ge2021-d27-routed")
    assert (M.routing_latency_base, M.routing_latency_per_qubit) == (27, 3)
    assert M.dur_of("route", 4) == 27 + 3 * 4
    assert P.preset("ge2021-d27").routing_latency_base is None


# -----------------------------------------------------------------------------
# Ancilla allocation: the recycling loop, with a real latency
# -----------------------------------------------------------------------------


def _alloc(base_lat: int = 30, per_qubit: int = 0, **over) -> P.Machine:
    """A machine that DECLARES what a reset costs.  Routing left undeclared so the two disciplines
    are exercised independently."""
    return dataclasses.replace(_machine(), alloc_latency_base=base_lat,
                               alloc_latency_per_qubit=per_qubit, **over)


def test_a_qubit_must_be_allocated_before_it_is_used() -> None:
    expect_fault("@0cy  gate1q  gate=0  [q[0]]\n", _alloc(), "NotAllocated")


def test_allocation_licenses_use() -> None:
    expect_ok("@0cy   alloc_ancilla  [q[0]]\n"
              "@30cy  gate1q  gate=0  [q[0]]\n", _alloc())


def test_a_consumed_ancilla_needs_a_fresh_reset_before_reuse() -> None:
    """★ THE RECYCLING LOOP, NOW KEYED ON WHAT THE PROGRAM SAYS IT DESTROYS.

    QEC does not provision ancilla once; a merge consumes one and the next round needs it reset.
    Charging that once instead of once-per-round is a large silent under-charge."""
    consumed = ("@0cy   alloc_ancilla  [q[0], q[1]]\n"
                "@30cy  measure  basis=0  [q[0], q[1]]  consumes [q[1]]\n")
    expect_fault(consumed + "@200cy  gate1q  gate=0  [q[1]]\n", _alloc(), "NotAllocated")
    expect_ok(consumed + "@200cy  alloc_ancilla  [q[1]]\n"
                         "@300cy  gate1q  gate=0  [q[1]]\n", _alloc())


def test_a_merge_does_not_destroy_its_data_patches() -> None:
    """★★ THE CASE THE OPCODE-KEYED RULE GOT WRONG, AND THE REASON IT WAS RETIRED.

    `ALLOC_CONSUMING = {"measure"}` made EVERY operand of a merge stale, data patches included — so
    a schedule that merged twice on the same register would have been forced to re-prepare its own
    data mid-computation, destroying the state it was carrying. A lattice-surgery merge consumes its
    ANCILLA and leaves its DATA intact, and one `measure` does both at once, so no rule keyed on the
    opcode can express it. The program names the wires it destroys."""
    survives = ("@0cy    alloc_ancilla  [q[0], q[1]]\n"
                "@30cy   measure  basis=0  [q[0], q[1]]  consumes [q[1]]\n"
                "@200cy  gate1q  gate=0  [q[0]]\n")
    expect_ok(survives, _alloc())
    # two merges on one data register, each burning its own ancilla
    expect_ok("@0cy    alloc_ancilla  [q[0], q[1], q[2]]\n"
              "@31cy   measure  basis=0  [q[0], q[1]]  consumes [q[1]]\n"
              "@200cy  measure  basis=0  [q[0], q[2]]  consumes [q[2]]\n", _alloc())


def test_an_op_with_no_consumes_clause_destroys_nothing() -> None:
    """The honest default. Consumption is stated, never inferred — so a merge that says nothing
    leaves every operand usable, and the check cannot quietly invent a reset obligation."""
    expect_ok("@0cy    alloc_ancilla  [q[0], q[1]]\n"
              "@30cy   measure  basis=0  [q[0], q[1]]\n"
              "@200cy  gate1q  gate=0  [q[1]]\n", _alloc())


def test_classical_bookkeeping_does_not_require_a_fresh_qubit() -> None:
    """⚠ THE `measure` CONSUMES, NOT THE DECODE.  `decode_syndrome` names the same wires but is
    classical work on records already produced.  Requiring freshness there would forbid decoding a
    consumed ancilla's syndrome — exactly what a recycling schedule must do."""
    prog = parse_listing("@0cy   alloc_ancilla  [q[0], q[1]]\n"
                         "@30cy  measure  basis=0  [q[0], q[1]]\n"
                         "@57cy  decode_syndrome  rounds=27  [q[0], q[1]]\n")
    P.run(prog, _alloc(), {})            # no NotAllocated


def test_the_allocation_latency_grows_with_the_number_of_ancilla() -> None:
    """Reset is per qubit, so the slope is where most of the cost lives."""
    M = _alloc(base_lat=27, per_qubit=1)
    for n in (1, 2, 5, 20):
        assert M.dur_of("alloc_ancilla", n) == 27 + n
    assert _alloc(base_lat=27, per_qubit=0).dur_of("alloc_ancilla", 50) == 27


def test_undeclared_allocation_cost_enforces_nothing() -> None:
    """`None` = NOT DECLARED.  A machine that has not said what a reset costs is declining to model
    allocation, not claiming it is free — and a listing that allocates anyway is `ZeroDuration`
    rather than being handed a free reset."""
    plain = _machine()
    assert plain.alloc_latency_base is None
    expect_ok("@0cy  gate1q  gate=0  [q[0]]\n", plain)
    expect_fault("@0cy  alloc_ancilla  [q[0]]\n", plain, "ZeroDuration")


def test_allocation_and_routing_are_independent_disciplines() -> None:
    """Both declared: a qubit must be fresh AND its group brought together."""
    M = dataclasses.replace(_machine(), alloc_latency_base=30,
                            routing_latency_base=40, routing_latency_per_qubit=0)
    expect_fault("@0cy   alloc_ancilla  [q[0], q[1]]\n"
                 "@30cy  gate2q  gate=0  [q[0], q[1]]\n", M, "NotColocated")
    expect_ok("@0cy    alloc_ancilla  [q[0], q[1]]\n"
              "@30cy   route  [q[0], q[1]]\n"
              "@70cy   gate2q  gate=0  [q[0], q[1]]\n", M)
