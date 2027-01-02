"""Mistakes of a person who writes a program in Python: each is told what is wrong and where."""

import copy
import math
import pickle
import re
import traceback

import pytest

import formalrv as frv
from formalrv import CompileError, Document, c, machines


def program(write, *, q=3, records=2, distance=3):
    """A program whose statements `write` records."""
    prog = frv.Prog()
    prog.code(frv.surface(distance))

    @prog.program
    def main():
        prog.wires(q=q, c=records)
        write(prog)

    return prog


def conditional(prog, record):
    with prog.when(record):
        prog.x(0)


def branch(prog, condition):
    with prog.if_(condition):
        prog.x(0)


def loop(prog, low, high):
    with prog.loop(low, high) as i:
        prog.x(i)


def toffolis(prog, number):
    with prog.loop(0, number):
        prog.ccx(0, 1, 2)


def twice(prog):
    prog.measure(0, into=c[0])
    prog.x(1)
    prog.measure(1, into=c[0])


def python_loop(prog):
    for i in prog.loop(0, 3):
        prog.x(i)


@pytest.mark.parametrize(
    ("write", "error", "message"),
    [
        (lambda prog: prog.x(-1), ValueError, "-1 is negative"),
        (lambda prog: prog.x(1.5), TypeError, "1.5 is not exact"),
        (lambda prog: prog.x(2.0), TypeError, "2.0 is a float, which Python rounds; write 2"),
        (lambda prog: prog.x("a"), TypeError, "'a' is a Python string"),
        (lambda prog: prog.x(None), TypeError, "None is not a number"),
        (lambda prog: prog.rz(0, 0.5), TypeError, "k is an index: 0 is Z"),
        (lambda prog: prog.rz(0, -1), ValueError, "-1 is negative"),
        (lambda prog: prog.rz(0, frv.pi / 4), TypeError, "k is an index: 0 is Z"),
        (lambda prog: prog.rz(0, frv.angle(3)), TypeError, "k is an index: 0 is Z"),
        (lambda prog: prog.x(c[0]), TypeError, "c[0] is not a wire or a size"),
        (lambda prog: prog.x(frv.q[0:2]), TypeError, "q[0, 2) is not a wire or a size"),
        (lambda prog: conditional(prog, c[0] == 1), TypeError, "write c[0]"),
        (lambda prog: branch(prog, c[0] == 1), TypeError, "`with prog.when(c[0]):`; if_() is"),
        (lambda prog: bool(c[0]), TypeError, "`with prog.when(c[0]):` on a record"),
        (lambda prog: prog.call(prog), TypeError, "<Prog: a .prog program of 2 lines> is not"),
        (lambda prog: prog.measure(0, into=1), TypeError, "write c[0]"),
        (lambda prog: prog.measure(0, into=c[-1]), ValueError, "-1 is negative"),
        (lambda prog: conditional(prog, 0), TypeError, "write c[0]"),
        (lambda prog: conditional(prog, c), TypeError, "write c[0]"),
        (lambda prog: loop(prog, 0, -1), ValueError, "-1 is negative"),
        (lambda prog: prog.wires(q=4), SyntaxError, "main has its wires already"),
        (lambda prog: None, SyntaxError, "main has no statements"),
        (python_loop, TypeError, "write `with prog.loop"),
        (lambda prog: (prog.when(c[0]), prog.x(0)), SyntaxError, "write `with prog.when"),
        (lambda prog: (prog.x(0), prog.loop(0, 3)), SyntaxError, "write `with prog.loop"),
    ],
)
def test_a_statement_that_is_none(write, error, message):
    with pytest.raises(error, match=re.escape(message)):
        program(write)


@pytest.mark.parametrize(
    ("write", "message"),
    [
        (lambda prog: prog.cx(1, 1), "two identical operands"),
        (lambda prog: prog.x(3), "wire `3` is outside the declared register of 3"),
        (lambda prog: loop(prog, 0, 4), "wire `i` is outside the declared register of 3"),
        (lambda prog: prog.measure(0, into=c[5]), "record slot `5` is outside"),
    ],
)
def test_the_compiler_refuses_and_names_the_line(toolchain, write, message):
    prog = program(write)
    with pytest.raises(CompileError, match=re.escape(message)) as refused:
        prog.compile(machines.EXAMPLE)
    assert str(refused.value).startswith("main (test_mistakes.py, line ")


@pytest.mark.parametrize("code", ["surface", 3])
def test_a_code_that_is_none(code):
    with pytest.raises(TypeError, match=re.escape(f"{code!r} is not a code; write code=frv.surf")):
        program(lambda prog: prog.x(0)).compile(machines.EXAMPLE, code=code)


def test_a_machine_for_another_distance(toolchain):
    prog = program(lambda prog: prog.rz(0, 3), distance=4)
    with pytest.raises(CompileError, match=re.escape("`frv.machines.example(d * d)` is the")):
        prog.compile(machines.EXAMPLE)
    assert prog.compile(machines.example(4 * 4)).verdict.valid


@pytest.mark.parametrize("distance", [2, 5, 11])
def test_the_example_machine_for_another_distance(toolchain, distance):
    """A merge at distance 11 needs more qubits in a microsecond than `EXAMPLE` delivers, and one at
    distance 2 as many bits as it has."""

    def write(prog):
        prog.h(0)
        prog.cx(0, 1)
        prog.rz(1, 3)

    done = program(write, distance=distance).compile(machines.example(distance**2))
    assert done.verdict.valid


def test_the_example_machine_for_distance_3():
    assert machines.example(9) == machines.EXAMPLE


def test_a_number_above_the_largest(toolchain):
    with pytest.raises(CompileError, match=r"1000000000000 \* \d+ overflows: the largest number"):
        program(lambda prog: toffolis(prog, 10**12)).compile(machines.EXAMPLE)


def test_a_line_is_named_once(toolchain):
    with pytest.raises(CompileError, match=r"^line 1: `program main\[q: 1\]:` begins no part"):
        Document("qppm", "program main[q: 1]:\n  H(0)\n").compile()


def test_of_two_writes_the_second_is_named(toolchain):
    with pytest.raises(CompileError, match="`0` is written twice") as refused:
        program(twice).compile(machines.EXAMPLE)
    second = twice.__code__.co_firstlineno + 3
    assert str(refused.value).startswith(f"main (test_mistakes.py, line {second}): ")


@pytest.mark.parametrize("distance", [1, 0, -3])
def test_a_distance_below_two(distance):
    with pytest.raises(ValueError, match="at least 2"):
        frv.surface(distance)


@pytest.mark.parametrize("distance", ["3", 3.0, True])
def test_a_distance_that_is_no_number(distance):
    with pytest.raises(TypeError, match="whole number"):
        frv.surface(distance)


def test_a_block_after_with_is_a_block():
    def write(prog):
        prog.measure(0, into=c[0])
        with prog.when(c[0]), prog.loop(0, 2) as i:
            prog.x(i)

    text = program(write).source()
    assert "  when c[0]:\n    for 0 ≤ i < 2:\n      X(i)\n" in text


def test_a_program_that_stops_with_an_error_can_be_written_again():
    prog = frv.Prog()
    with pytest.raises(ZeroDivisionError):

        @prog.program
        def first():
            prog.wires(q=1)
            prog.loop(0, 1)
            prog.x(1 // 0)

    @prog.program
    def main():
        prog.wires(q=1)
        prog.x(0)

    assert prog.source() == "program main[q: 1]:\n  X(0)\n"


@pytest.fixture
def layer():
    """A program with a gadget `flip` and a size `n`."""
    prog = frv.Prog()
    n = prog.param.n

    @prog.gadget
    def flip(a):
        prog.wires(q=2)
        prog.x(a)

    @prog.program
    def main():
        prog.wires(q=n + 1)
        with prog.loop(0, n) as i:
            prog.call(flip, 0, at=frv.shift(i))

    return prog


def test_a_call_without_a_placement_leaves_the_wires_where_they_are(layer):
    flip = layer.units["flip"]

    @layer.gadget
    def again(a):
        layer.wires(q=2)
        layer.call(flip, a)
        layer.uncompute(flip, a)

    assert "  flip(a) @ id()\n  uncompute flip(a) @ id()\n" in layer.source()


def test_a_gadget_is_not_a_python_function(layer):
    with pytest.raises(TypeError, match=re.escape("write prog.call(flip, 0)")):
        layer.units["flip"](0)


def test_a_size_without_a_value(toolchain, layer):
    with pytest.raises(CompileError, match=re.escape("point={prog.param.n: 4}")):
        layer.compile(machines.EXAMPLE)
    assert layer.compile(machines.EXAMPLE, point={layer.param.n: 2}).verdict.valid


@pytest.mark.parametrize(
    ("point", "error", "message"),
    [
        ({"n": 2}, TypeError, "such as prog.param.n"),
        ({frv.num(1): -1}, ValueError, "-1 is negative"),
    ],
)
def test_a_point_that_is_none(layer, point, error, message):
    with pytest.raises(error, match=message):
        layer.compile(machines.EXAMPLE, point=point)


def test_a_size_above_every_number(toolchain, layer):
    with pytest.raises(CompileError, match="`n` is above the largest number"):
        layer.compile(machines.EXAMPLE, point={layer.param.n: 10**30})


@pytest.mark.parametrize(
    ("text", "message"),
    [
        ("program main[q: 1]\n  X(0)\n", "line 1: a header ends with `:`"),
        ("program main[q: 1]:\n\tX(0)\n", "line 2: a tab in the indentation"),
        ("program main[q: 1]:\n  Y(0)\n", "line 2: `Y` is not a gate"),
        ("hello world\n", "line 1: `hello world` begins neither"),
    ],
)
def test_a_text_with_a_mistake(toolchain, text, message):
    with pytest.raises(CompileError, match=re.escape(message)):
        Document("prog", text).compile(machines.EXAMPLE)


def test_a_file_from_an_editor_on_windows(toolchain, tmp_path):
    file = tmp_path / "main.prog"
    file.write_bytes(b"\xef\xbb\xbfprogram main[q: 1]:\r\n  X(0)\r\n")
    assert Document.read(file).compile(machines.EXAMPLE).verdict.valid


def test_a_layer_that_is_none():
    with pytest.raises(ValueError, match="'text' is not a layer"):
        Document("text", "")


def test_a_def_that_is_none(layer):
    with pytest.raises(TypeError, match="decorate a `def`"):
        layer.program(lambda: None)
    with pytest.raises(TypeError, match="`a=1` of flip: a formal is a name alone"):

        @layer.gadget
        def flip(a=1):
            layer.x(a)

    with pytest.raises(TypeError, match="'flip' is not a gadget"):
        layer.spec("flip")


def test_a_machine_that_is_none(layer):
    with pytest.raises(TypeError, match="start from frv.machines.EXAMPLE"):
        layer.compile("my machine")


def test_a_record_that_nothing_has_written_is_noted(toolchain):
    done = program(lambda prog: conditional(prog, c[0])).compile(machines.EXAMPLE)
    assert done.verdict.valid
    assert "note: a record is read that no measurement has written" in str(done)


@pytest.mark.parametrize(
    ("owner", "name", "message"),
    [
        (frv, "compile", "formalrv has no `compile`: write prog.compile(...), of a program"),
        (frv, "Machin", "formalrv has no `Machin`: did you mean `Machine`?"),
        (frv.Prog(), "hh", "a .prog program has no `hh`: did you mean `h`?"),
        (frv.Prog(), "cnot", "a .prog program has no `cnot`: write cx"),
        (frv.Prog(), "repeat", "a .prog program has no `repeat`: write loop"),
        (frv.Prog(), "range", "a .prog program has no `range`: write loop"),
        (frv.Qppm(), "mesure", "a .qppm program has no `mesure`: did you mean `measure`?"),
        (Document("qec", ""), "compil", "a .qec program has no `compil`: did you mean `compile`?"),
        (frv.Qppm(), "xyz", "a .qppm program has no `xyz`"),
    ],
)
def test_a_name_that_is_none(owner, name, message):
    with pytest.raises(AttributeError) as refused:
        getattr(owner, name)
    shown = "".join(traceback.format_exception_only(refused.value))
    assert shown == f"AttributeError: {message}\n"  # without a second guess by Python


def test_a_program_can_be_copied():
    prog = program(lambda prog: prog.x(0))
    assert copy.deepcopy(prog).source() == prog.source()
    assert pickle.loads(pickle.dumps(Document("prog", "X(0)"))).source() == "X(0)"


def test_python_spellings_of_arithmetic():
    n = frv.Prog().param.n
    spelled = [1 << n, n << 2, n & 1, 1 & n, (n >> 3) & 7, frv.num(6) << 1, list(range(frv.num(2)))]
    assert [str(one) for one in spelled] == [
        "2^n",
        "n*2^2",
        "n % 2",
        "n % 2",
        "(n >> 3) % 8",
        "6*2^1",
        "[0, 1]",
    ]


def test_a_wire_is_a_number_or_a_place_of_the_register():
    numbers = pytest.importorskip("numpy")
    prog = program(lambda prog: (prog.cx(frv.q[0], 1), prog.x(numbers.int64(2))))
    assert prog.units["main"].lines == ["  CX(0, 1)", "  X(2)"]


@pytest.mark.parametrize(
    ("mistake", "error", "message"),
    [
        (lambda n: range(n), TypeError, "write `with prog.loop(0, n) as i:` for a range"),
        (lambda n: math.log2(n), TypeError, "compute with functions of formalrv"),
        (lambda n: n & 2, TypeError, "bit k of x is (x >> k) % 2"),
        (lambda n: 2 & n, TypeError, "bit k of x is (x >> k) % 2"),
        (lambda n: n & (1 == 1), TypeError, "(x & 1) == 1"),
        (lambda n: n & (n < 3), TypeError, "(a < b) & (b < n)"),
        (lambda n: c[0] & c[1], TypeError, "`&` joins conditions"),
        (lambda n: max(n, 1), TypeError, "use max_() and min_()"),
    ],
)
def test_a_size_has_no_value_in_python(mistake, error, message):
    with pytest.raises(error, match=re.escape(message)):
        mistake(frv.Prog().param.n)


def test_a_size_is_not_set_in_the_program():
    prog = frv.Prog()
    with pytest.raises(AttributeError, match=re.escape("point={prog.param.n: 4}")):
        prog.param.n = 4
