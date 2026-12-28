"""What Lean says about a program; needs a checkout with a built library."""

import os

import pytest
from programs import deutsch_jozsa

from formalrv import Lean, LeanError, Prog, Qppm, dim

HOME = os.environ.get("FORMALRV_HOME")


@pytest.fixture(scope="module")
def lean():
    try:
        return Lean()
    except Exception as missing:
        pytest.skip(str(missing))


def test_a_program_with_sizes(lean):
    prog, n, a = deutsch_jozsa()
    found = lean.check(prog, point={n: 4, a: 5})
    assert found.cost["clifford"] == 16 and found.cost["meas"] == 4
    assert found.resource_row.kind == "theorem" and found.resource_row.standard
    assert found.specification.kind == "definition"


def test_a_wrong_cost_is_refused(lean):
    prog = Prog()

    @prog.program
    def flip():
        prog.wires(q=1)
        prog.x(0)

    @prog.spec(flip)
    def _():
        prog.requires(dim >= 1)
        prog.resource(toffoli=0, t=0, clifford=2, rot=0, meas=0)

    with pytest.raises(LeanError, match="its gates are clifford: 1"):
        lean.check(prog)


def test_a_theorem_of_the_library(lean):
    theorem = lean.FormalRV.Examples.MeasureReset.reset_lands_in_zero()
    assert theorem.standard
    assert "hoare_meas" in theorem.source


def test_every_size_needs_a_value(lean):
    prog, n, _ = deutsch_jozsa()
    with pytest.raises(ValueError, match="no value for a"):
        lean.check(prog, point={n: 4})


def test_only_programs_are_checked(lean):
    with pytest.raises(TypeError, match="source layer"):
        lean.check(Qppm())
