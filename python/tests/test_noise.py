"""The noise model of a compile: its places, what the faults there do, and the bounds."""

import json
import math
import re

import pytest
from test_rewriting import shared, teleport

from formalrv import Prog, machines, surface
from formalrv.noise import HARDWARE, THEOREMS

pytestmark = pytest.mark.usefixtures("toolchain")


@pytest.fixture(scope="module")
def noise():
    return {
        make: make().compile(machines.EXAMPLE).noise(1e-4, 1e-3, 1e-6)
        for make in (teleport, shared)
    }


def on(noise, statement: str) -> list:
    """The places that a line of the source became."""
    text = [line.strip() for line in noise.layers["prog"].split("\n")]
    return [one for one in noise.locations if one.source == (text.index(statement) + 1,)]


def test_every_measurement_and_state_is_a_place(noise):
    for one in noise.values():
        text = one.layers["qppm"].split("\n")
        places = [n for n, line in enumerate(text, 1) if re.match(r"\s+(prepare|measure) ", line)]
        assert sorted(place.line for place in one.locations) == places
        assert all(place.source for place in one.locations)


def test_the_counts_follow_loops_and_calls(noise):
    one = noise[shared]
    assert one.count("magic") == 1  # the T†
    assert {place.times for place in on(one, "CX(i, i + 1)")} == {2}
    assert one.count("logical") == sum(
        place.times for place in one.locations if place.kind == "logical"
    )


def test_a_wrong_outcome_of_the_last_measurement(noise):
    """It is the correction of teleportation that then goes wrong: X on the target."""
    [place] = on(noise[teleport], "measure 1 ↦ c[0]")
    [(trip, faults)] = place.faults
    wrong = next(fault for fault in faults if fault.what.startswith("c["))
    assert not trip
    assert (wrong.wrong, wrong.error) == ((wrong.what,), ("X q[2]",))
    assert not wrong.harmless


def test_a_stabilizer_of_the_state_does_no_harm(noise):
    """Y|Y+⟩ = |Y+⟩."""
    for place in noise[teleport].locations:
        if str(place.what) == "|Y+⟩":
            [(_, faults)] = place.faults
            by = {fault.what[0]: fault for fault in faults}
            assert by["Y"].harmless
            assert (by["X"].wrong, by["X"].error) == (by["Z"].wrong, by["Z"].error)


def test_the_faults_of_each_turn_of_a_loop(noise):
    place = on(noise[shared], "CX(i, i + 1)")[0]
    assert [trip for trip, _ in place.faults] == [{"i": 0}, {"i": 1}]


def test_the_bounds(noise):
    one = noise[teleport]
    counts = {kind: count for kind, (count, _) in one.terms.items()}
    assert (counts["logical"], counts["magic"]) == (26, 0)
    assert one.most and counts["idle"] > 0
    assert one.loss == pytest.approx(26e-4 + counts["idle"] * 1e-6)
    assert one.success_at_least == pytest.approx(math.exp(-one.budget))
    assert one.success - one.loss <= one.success_at_least < 1


def test_what_is_not_counted_is_said():
    one = teleport().compile().noise()
    assert one.count("idle") is None
    assert "Not in these sums, as they were not counted: rounds of a block" in str(one)
    assert "No physical circuit" in str(one)
    with pytest.raises(ValueError, match="round of error correction"):
        _ = one.round


def test_the_rounds_of_blocks_are_bounded_from_above(noise):
    """Three blocks of program qubits are there all the time, so no fewer rounds than these."""
    done = teleport().compile(machines.EXAMPLE)
    [length] = {int(one["span_ns"]) for one in done.verdict.report["maintenance_rounds"]}
    least = 3 * done.verdict.report["runtime_upper_bound_ns"] // length
    assert least <= noise[teleport].blocks


@pytest.mark.parametrize("hardware", HARDWARE)
def test_the_round_on_each_hardware(hardware):
    done = teleport().compile(machines.EXAMPLE)
    one = done.noise(hardware=hardware).round
    assert one.summary["listing"] == "round.sysprog"  # without the folder on this computer
    assert one.summary["profile"] == hardware
    assert one.moments[-1]["time"] <= one.summary["duration_ns"]
    names = {item["name"] for moment in one.moments for item in moment["items"]}
    assert "CX" in names and names & {"DEPOLARIZE1", "PAULI_CHANNEL_1"}
    marks = [x for moment in one.moments for x in moment["items"] if x["origin"]]
    assert sum(one.faults.values()) == pytest.approx(
        sum(mark["probability"] * len(mark["targets"]) for mark in marks)
    )


def test_a_constant_of_the_profile():
    done = teleport().compile(machines.EXAMPLE)
    small, large = (sum(done.noise(p=p).round.faults.values()) for p in (0.001, 0.002))
    assert large == pytest.approx(2 * small, rel=0.02)
    with pytest.raises(ValueError, match="no constant q; it has p"):
        done.noise(q=0.1)
    with pytest.raises(ValueError, match="si1000, p=2: line 8: flip evaluates to 4, not a prob"):
        done.noise(p=2)
    with pytest.raises(ValueError, match="si1000, p=0: profile si1000: the idle rule has no"):
        done.noise(p=0)
    for value in ("0.1", None, math.nan):
        with pytest.raises(TypeError, match=f"p = {value!r} is not a number"):
            done.noise(p=value)


def test_a_profile_that_is_none():
    done = teleport().compile(machines.EXAMPLE)
    with pytest.raises(ValueError, match="no noise profile 'si100': write si1000, uniform_dep"):
        done.noise(hardware="si100")


def test_wrong_rates_are_refused():
    with pytest.raises(ValueError, match="magic = 1.5"):
        teleport().compile().noise(magic=1.5)


def test_a_synthesised_rotation_has_its_expression():
    prog = Prog()
    prog.code(surface(d=3))

    @prog.program
    def turn():
        prog.wires(q=1)
        prog.rz(0, 4)

    one = prog.compile().noise()
    [place] = [place for place in one.locations if place.kind == "synthesis"]
    assert place.charge and "synthesised rotations" in str(one)


def test_comments_and_the_page(noise):
    one = noise[teleport].annotate("In short.", locations={2: "Why it <matters>."})
    assert "AI comment: Why it <matters>." in str(one)
    with pytest.raises(ValueError, match="no location 99"):
        one.annotate(locations={99: ""})
    state = json.loads(json.dumps(one._state()))
    assert state["locations"][1]["comment"] == "Why it <matters>."
    assert state["round"]["moments"] and "<math>" in state["locations"][0]["what"]
    assert "Why it <matters>." in one.page()


def test_the_theorems_exist(lean):
    assert all(theorem.standard for theorem in lean.look_up(*THEOREMS.values()))
