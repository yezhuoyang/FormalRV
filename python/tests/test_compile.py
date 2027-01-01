"""The builders' programs through the compiler and the resource VM."""

import inspect
import re
from dataclasses import replace

import pytest
from programs import (
    bell,
    bell_blocks,
    deutsch_jozsa,
    joint_measurement,
    move,
    read_z,
    reset,
    timed,
    two_t_states,
)

from formalrv import IDENTITY, CompileError, Prog, examples
from formalrv.examples import RECORDS

pytestmark = pytest.mark.usefixtures("toolchain")


def test_reset_costs_what_the_example_states(machine):
    done = reset().compile(machine)
    assert (done.verdict.status, done.verdict.qubits) == ("RESOURCE_VALIDATED", 18)
    assert done.verdict.seconds == pytest.approx(36875e-9)


def test_parameters_are_set_by_the_point(machine):
    prog, n, a = deutsch_jozsa()
    small = prog.compile(machine, point={n: 2, a: 1}).verdict
    large = prog.compile(machine, point={n: 4, a: 5}).verdict
    assert small.valid and large.valid
    assert small.qubits < large.qubits


def test_a_size_that_is_missing_or_not_used_is_told(machine):
    prog, n, a = deutsch_jozsa()
    d = Prog().param.d
    done = prog.compile(machine, point={n: 2, a: 1, d: 9})
    assert done.verdict.valid
    assert "\n  note: the size `d` has a value and the program does not use it" in str(done)
    with pytest.raises(CompileError, match=re.escape("point={prog.param.n: 4}")):
        prog.compile(machine, point={a: 1})
    with pytest.raises(TypeError, match=re.escape("write point={prog.param.n: 4}")):
        prog.compile(machine, point=4)


@pytest.mark.parametrize("program", [joint_measurement, read_z])
def test_lower_layers_compile(program, machine):
    assert program().compile(machine).verdict.valid


def test_a_listing_is_replayed_as_written(machine):
    verdict = bell(machine).compile(machine).verdict
    assert verdict.valid and verdict.qubits == 2


def test_a_listing_keeps_its_machine(machine):
    """A listing is timed for one machine; that another one is not used is told."""
    listing = reset().compile(machine).sys
    assert "note: " not in str(listing.compile(machine))
    done = listing.compile(replace(machine, classical_data_bandwidth=1))
    assert done.verdict.valid
    assert "note: the `.sysprog` states its own machine" in str(done)


def test_a_gadget_on_blocks_costs_what_the_compiled_program_costs(machine):
    by_hand = two_t_states().compile(machine).verdict
    compiled = joint_measurement().compile(machine).verdict
    assert by_hand.valid and compiled.valid
    assert (by_hand.qubits, by_hand.seconds) == (compiled.qubits, compiled.seconds)


def test_a_transversal_gate_must_preserve_the_code(machine):
    verdict = bell_blocks("cx").compile(machine).verdict
    assert (verdict.valid, verdict.qubits) == (True, 26)
    with pytest.raises(CompileError, match="does not preserve the checks"):
        bell_blocks("cz").compile(machine)


def test_a_stored_record_controls_a_frame(machine):
    machine = replace(machine, classical_data_bandwidth=160)
    assert move().compile(machine).verdict.valid


def test_a_timed_gadget_a_factory_and_a_parity(machine):
    machine = replace(machine, classical_data_bandwidth=1024, max_parallel_gates=3)
    verdict = timed(machine).compile(machine).verdict
    assert (verdict.status, verdict.qubits) == ("RESOURCE_VALIDATED", 831)
    assert verdict.seconds == pytest.approx(147125e-9)


def test_without_a_machine_the_compilation_ends_at_codes():
    done = reset().compile()
    assert done.qec is not None and done.sys is None and done.verdict is None


def test_the_compiler_is_the_checker():
    prog = Prog()

    @prog.gadget
    def swap(a):
        prog.wires(q=2)
        with prog.loop(0, 2) as i:
            prog.cx(i, i)

    @prog.program
    def bad():
        prog.wires(q=2)
        prog.x(0)
        prog.call(swap, 0, at=IDENTITY)
        prog.cx(1, 1)

    start = inspect.currentframe().f_code.co_firstlineno
    with pytest.raises(CompileError) as refused:
        prog.compile()
    assert str(refused.value).split("\n") == [
        f"swap (test_compile.py, line {start + 7}): `CX` has two identical operands `i`",
        f"bad (test_compile.py, line {start + 14}): `CX` has two identical operands `1`",
    ]


def test_every_pass_of_a_compile_is_kept(machine):
    done = reset().compile(machine)
    passes = [[step["id"] for step in stage["passes"]] for stage in done.trace["stages"]]
    assert passes == [["P3", "P4", "P5", "P6"], [], ["P2", "P4", "P5"], []]
    assert done._repr_html_().startswith('<iframe srcdoc="')


@pytest.mark.parametrize("name", RECORDS)
def test_every_example_compiles_on_its_machine(name):
    done = getattr(examples, name).compile()
    if name == "narrow_link":
        assert "classical_data_bandwidth, which is 64" in done.trace["diagnostics"][0]["message"]
    else:
        assert done.verdict.valid


def test_a_refusal_carries_the_stages_up_to_it():
    prog = Prog()

    @prog.program
    def bad():
        prog.wires(q=1)
        prog.cx(0, 0)

    with pytest.raises(CompileError) as refused:
        prog.compile()
    result = refused.value.compilation.trace["result"]
    assert (result["status"], result["failedStage"]) == ("COMPILE_FAILED", "prog-qppm")
