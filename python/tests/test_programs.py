"""Programs at the edges of the language: each goes through every stage, and a wrong one is told why."""

import os
import re
import subprocess
from dataclasses import replace
from pathlib import Path

import pytest

from formalrv import machines
from formalrv.compilation import compile_text

PROGRAMS = sorted(Path(__file__).with_name("programs").glob("*.prog"))
FIRST = int(os.environ.get("FORMALRV_SEED", 1))
COUNT = int(os.environ.get("FORMALRV_PROGRAMS", 12))


def compiled(text, machine=machines.EXAMPLE, inputs=""):
    return compile_text("prog", text, machine=machine.source(), inputs=inputs).trace


def is_validated(trace):
    assert trace["diagnostics"] == []
    assert trace["result"]["status"] == "RESOURCE_VALIDATED"


@pytest.mark.parametrize("path", PROGRAMS, ids=lambda path: path.stem)
def test_a_program_reaches_its_verdict(toolchain, path):
    is_validated(compiled(path.read_text(encoding="utf-8")))


def test_loops_are_written_out_when_a_stage_refuses_them(toolchain):
    text = Path(__file__).with_name("programs").joinpath("condition_on_a_bit.prog").read_text("utf-8")
    trace = compiled(text)
    is_validated(trace)
    names = [stage["id"] for stage in trace["stages"]]
    assert names == ["prog-qppm", "qppm-qec", "qec-sysprog", "vm"]
    assert "written out" in trace["stages"][1]["log"]
    assert "for " in trace["layers"]["qppm"]
    assert "for " not in trace["layers"]["qec"]


def test_the_message_is_the_one_for_the_program_with_its_loops(toolchain):
    small = replace(machines.EXAMPLE, qubits=10).source()
    text = "code surface d=3\n\nprogram main[q: 3]:\n  for 0 ≤ i < 3:\n    X(i)\n"
    trace = compile_text("prog", text, machine=small).trace
    assert trace["result"]["status"] != "RESOURCE_VALIDATED"
    assert all("written out" not in stage["log"] for stage in trace["stages"])


@pytest.fixture(scope="session")
def random_program():
    """The generator of `compiler/test/fuzz`, once it is built."""
    generator = Path(__file__).parents[2] / "compiler/_build/default/test/fuzz/fuzz.exe"
    if not generator.is_file():
        pytest.skip("no generator of random programs: dune build --root compiler ./test/fuzz")

    def program(seed):
        command = [generator, "--seed", str(seed), "--count", "1", "--show"]
        return subprocess.run(command, capture_output=True, encoding="utf-8", check=True).stdout

    return program


@pytest.mark.parametrize("seed", range(FIRST, FIRST + COUNT))
def test_a_random_program_reaches_its_verdict(toolchain, random_program, seed):
    is_validated(compiled(random_program(seed)))


@pytest.mark.parametrize(
    ("code", "block"), [("surface d=4", 16), ("surface d=5", 25), ("steane", 7), ("steane d=3", 7)]
)
def test_a_program_compiles_for_another_code(toolchain, code, block):
    text = f"code {code}\n\nprogram main[q: 2, c: 1]:\n  Rz(0, 2)\n  CX(0, 1)\n  measure 0 ↦ c[0]\n"
    is_validated(compiled(text, machine=machines.example(block)))
    if block != 9:
        refused = compiled(text)["diagnostics"][0]["message"]
        assert f"is {block} qubits and the machine's factory delivers 9" in refused


BODY = "code surface d=3\n\nprogram main[q: 2, c: 2]:\n"
REFUSED = {
    "a wire outside the register": (BODY + "  CX(0, 5)\n", 4, "wire `5` is outside"),
    "a slot outside the register": (BODY + "  measure 0 ↦ c[7]\n", 4, "record slot `7` is outside"),
    "one wire twice": (BODY + "  CX(1, 1)\n", 4, "two identical operands"),
    "an unknown gate": (BODY + "  X(0)\n  Y(0)\n", 5, "`Y` is not a gate"),
    "an indentation by a tab": (BODY + "\tX(0)\n", 4, "indent with spaces"),
    "a body that is missing": (BODY, 3, "statement"),
    "a second program": (BODY + "  X(0)\n\nprogram other[q: 1]:\n  X(0)\n", 6, "a file has one"),
    "an unknown code": (BODY.replace("surface", "toric") + "  X(0)\n", 1, "unknown code `toric`"),
    "a code of distance one": (BODY.replace("d=3", "d=1") + "  X(0)\n", 1, "distance"),
    "a parameter hidden from a callee": (
        "params n\nwitness n=2\nmap id()(i) = i\n\ngadget last[q: n]():\n  X(n - 1)\n\n"
        "gadget twice[q: n](n):\n  last() @ id()\n\nprogram main[q: n]:\n  twice(1) @ id()\n",
        8,
        "give the formal another name",
    ),
    "a parameter without a value": (
        "params n\n\nprogram main[q: n]:\n  X(0)\n",
        None,
        "`n` has no value",
    ),
}


@pytest.mark.parametrize("name", REFUSED)
def test_a_wrong_program_is_told_why(toolchain, name):
    text, line, message = REFUSED[name]
    trace = compiled(text)
    assert trace["result"]["status"] == "COMPILE_FAILED"
    first = trace["diagnostics"][0]
    assert message in first["message"]
    assert first["line"] == line
    assert not re.search(r"Fatal|Not_found|Failure|exited with status", first["message"])


def test_a_file_without_a_program_ends_at_qppm(toolchain):
    trace = compiled("gadget flip[q: 1]():\n  X(0)\n")
    assert trace["result"]["status"] == "NEEDS_PROGRAM"
    assert "qppm" in trace["layers"] and "qec" not in trace["layers"]


def test_windows_line_ends_are_line_ends(toolchain):
    text = BODY + "  H(0)\n  CX(0, 1)\n"
    assert compiled(text.replace("\n", "\r\n"))["layers"]["qppm"] == compiled(text)["layers"]["qppm"]
