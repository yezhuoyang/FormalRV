"""The steps of a compile: what the compiler reports, followed through all layers."""

import re

import pytest
from programs import joint_measurement, two_t_states

from formalrv import IDENTITY, Prog, c, examples, surface
from formalrv.correspondence import Mismatch, operations_of, pairs_of, units_of
from formalrv.rewriting import RULES, STAGES

pytestmark = pytest.mark.usefixtures("toolchain")


def teleport() -> Prog:
    prog = Prog()
    prog.code(surface(d=3))

    @prog.program
    def teleport():
        prog.wires(q=3, c=2)
        prog.h(1)
        prog.cx(1, 2)
        prog.cx(0, 1)
        prog.h(0)
        prog.measure(1, into=c[0])
        prog.measure(0, into=c[1])
        with prog.when(c[0]):
            prog.x(2)
        with prog.when(c[1]):
            prog.z(2)

    return prog


def shared() -> Prog:
    """A gadget, a loop, a T† and a gate under a condition."""
    prog = Prog()
    prog.code(surface(d=3))

    @prog.gadget
    def pair(a, b):
        prog.wires(q=2)
        prog.h(a)
        prog.cx(a, b)

    @prog.program
    def demo():
        prog.wires(q=3, c=1)
        prog.call(pair, 0, 1, at=IDENTITY)
        with prog.loop(0, 2) as i:
            prog.z(i)
            prog.cx(i, i + 1)
        prog.rz(2, 2)
        prog.measure(2, into=c[0])
        with prog.when(c[0]):
            prog.h(1)

    return prog


@pytest.fixture(scope="module")
def done():
    from formalrv import machines

    return {make: make().compile(machines.EXAMPLE) for make in (teleport, shared)}


def replayed(body) -> list[str]:
    """The program after all steps of the front end."""
    rows = list(body.rows)
    for step in body.steps:
        if step.parts:
            break
        at = next(n for n, row in enumerate(rows) if row.id in step.takes)
        rest = [row for row in rows if row.id not in step.takes]
        rows = [*rest[:at], *step.gives, *rest[at:]]
    return ["  " * row.depth + row.text for row in rows]


@pytest.mark.parametrize("make", [teleport, shared])
def test_the_steps_lead_from_the_source_to_the_next_layer(done, make):
    layers = done[make].trace["layers"]
    for body in done[make].rewriting.bodies:
        first, last = body.places["qppm"]
        lines = layers["qppm"].split("\n")[first:last]
        assert replayed(body) == [line[2:] for line in lines if line.strip()]


@pytest.mark.parametrize("make", [teleport, shared])
def test_every_step_goes_back_to_a_line(done, make):
    source = done[make].trace["layers"]["prog"].split("\n")
    for body in done[make].rewriting.bodies:
        assert {step.stage for step in body.steps} >= {"dictionary", "select", "qec", "sysprog"}
        for step in body.steps:
            assert step.source and step.stage in STAGES
            assert all(re.search(r"\(|measure|when", source[n - 1]) for n in step.source)


def test_teleportation(done):
    text = str(done[teleport].rewriting)
    assert re.search(r"\(2\)  CX_\S+  ⟶  R_Z_1X_2\(π/4\)\sR_Z_1\(−π/4\)\sR_X_2\(−π/4\)", text)
    assert "R_Z_1(π/4) · R_Z_1(−π/4)  ⟶  1    [Cancel; lines 4, 5]" in text
    steps = done[teleport].rewriting.bodies[0].steps
    assert [str(one) for one in steps[6].past] == ["R_Z_1X_2(π/4)"]
    last = steps[-1]
    assert str(last.after) == "1 line of .sysprog, from 3,175,625 ns" and last.source == (13,)


def test_a_small_turn_takes_a_magic_state(done):
    steps = done[shared].rewriting.bodies[0].steps
    [turn] = [step for step in steps if step.rule == "inject"]
    assert str(turn.before) == "R_Z_2(−π/8)" and "|T⟩" in str(turn.after)


def test_a_program_that_starts_lower_has_the_lower_steps(machine):
    rewriting = joint_measurement().compile(machine).rewriting
    assert {step.stage for body in rewriting.bodies for step in body.steps} == {"qec", "sysprog"}
    assert two_t_states().compile(machine).rewriting is None


def test_layers_that_differ_are_not_linked(done):
    layers = dict(done[teleport].trace["layers"])
    layers["qec"] = re.sub(r"(frame on \S+) X", r"\1 Z", layers["qec"], count=1)
    read = [
        operations_of(name, next(iter(units_of(layers[name]).values())).inside, set())
        for name in ("qppm", "qec")
    ]
    with pytest.raises(Mismatch, match="the update at line"):
        list(pairs_of(*read))


def test_comments_are_marked(done):
    told = done[shared].rewriting.annotate(
        "A Bell pair first.", steps={1: "Z is a frame.", "pair:2": "Share the bit."}
    )
    text = str(told)
    assert text.startswith("In short (AI comment): A Bell pair first.")
    assert "AI comment: Z is a frame." in text and "AI comment: Share the bit." in text
    assert "AI comment" not in str(done[shared].rewriting)
    assert "Share the bit." in told.page()
    with pytest.raises(ValueError, match="no step 99"):
        told.annotate(steps={99: "?"})


@pytest.mark.parametrize("name", dir(examples))
def test_every_example_has_steps_or_none(name, machine):
    example = getattr(examples, name)
    if example.layer == "prog":
        done = example.compile(machine)
        assert done.rewriting and done.rewriting.bodies[0].steps


def test_the_theorems_exist(lean):
    names = {rule.theorem for rule in RULES.values() if rule.theorem}
    assert all(theorem.standard for theorem in lean.look_up(*names))
