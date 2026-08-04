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
    checked-in configuration.  One model now feeds both sides."""
    from ftq_vm.backend.reaction import GENEROUS, classical_service
    M = P.preset("ge2021-d27-derived")
    link, dec = classical_service(GENEROUS, M.cycle_ns)
    assert M.syndrome_bandwidth == link
    assert M.decoder_service == dec
    # And the pricing presets deliberately declare neither: that is the papers' own posture, in
    # which the classical system is assumed and never sized.
    assert P.preset("ge2021-d27-1factory").syndrome_bandwidth is None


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


def test_the_board_plant_multiple_is_what_produces_the_89x_finding() -> None:
    """⚠ The '89× over' rests on equating a PER-MERGE rate with a BOARD-WIDE one.

    `derive` reads the declared rates as the plant one merge's reaction gets; `classical_service`
    turns the same numbers into a steady-state board rate.  Left at 1 — as shipped — that asserts
    the board's whole plant is no bigger than one merge's slice.  Declaring it is the point; the
    figure is unchanged, but it is no longer produced by an assumption nobody wrote down."""
    from ftq_vm.backend.reaction import GENEROUS, classical_service
    assert GENEROUS.board_plant_multiple == 1
    assert classical_service(GENEROUS, 1000) == (100_000, 10_000)
    bigger = dataclasses.replace(GENEROUS, board_plant_multiple=1000)
    assert classical_service(bigger, 1000) == (100_000_000, 10_000_000)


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


def test_decode_of_nothing() -> None:
    expect_fault("@0cy  decode_syndrome  rounds=1  [q[0]]\n", _machine(), "DecodeOfNothing")


def test_rounds_mismatch() -> None:
    expect_fault("@0cy   gate2q  gate=0  [q[0], q[1]]\n"
                 "@27cy  decode_syndrome  rounds=999  [q[0], q[1]]\n",
                 _machine(), "RoundsMismatch")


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
# `SYSTEM_MODEL_ASSUMPTIONS.md` §4: the VM is "deliberately blind to what a gate does".  These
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
#: wire per block, not the full support; `SYSTEM_MODEL_ASSUMPTIONS.md` §1, seam 5).  A PROXY, not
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
