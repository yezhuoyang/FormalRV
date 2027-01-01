"""What the builders write."""

from fractions import Fraction
from pathlib import Path

import pytest
from programs import deutsch_jozsa, joint_measurement, reset, timed, two_t_states

from formalrv import (
    IDENTITY,
    Prog,
    Sys,
    c,
    dim,
    every,
    iff,
    implies,
    ket,
    max_,
    num,
    omega,
    plus,
    pr,
    product,
    q,
    shift,
    sqrt,
    total,
)

EXAMPLES = Path(__file__).parents[2] / "FormalRV" / "Examples"


def variables(*names):
    prog = Prog()
    return [getattr(prog.param, name) for name in names]


def words(text):
    return "".join(text.split())


@pytest.mark.skipif(not EXAMPLES.is_dir(), reason="needs the FormalRV repository")
def test_reset_is_the_stored_example():
    stored = (EXAMPLES / "MeasureReset" / "reset.prog").read_text(encoding="utf-8")
    assert words(str(reset())) == words(stored)


def test_arithmetic_keeps_its_grouping():
    a, b, k = variables("a", "b", "k")
    assert str(a - (b - k)) == "a - (b - k)"
    assert str((a - b) - k) == "a - b - k"
    assert str(3 * a + b // 2) == "3*a + b // 2"
    assert str(2 * (a + b)) == "2*(a + b)"
    assert str(2 ** (k + 1)) == "2^(k + 1)"
    assert str((a >> k) % 2) == "(a >> k) % 2"
    assert str(-a * b) == "-a*b"
    assert str(a ^ b) == "a ⊕ b"
    assert str(max_(a, b, k) + 1) == "max(a, max(b, k)) + 1"
    assert str(num(Fraction(1, 2)) * a) == "1 / 2*a"


def test_propositions():
    a, b = variables("a", "b")
    assert str((0 < a) & (a <= b)) == "0 < a ∧ a ≤ b"
    assert str(((a < b) | (b < a)) & (a != b)) == "(a < b ∨ b < a) ∧ a ≠ b"
    assert str(~(a == b)) == "¬ a = b"
    assert str(implies(a < b, iff(a == 0, b == 1))) == "a < b → (a = 0 ↔ b = 1)"
    assert str(every(a, lambda i: i < b)) == "∀ i < a . i < b"


def test_states():
    n, x = variables("n", "x")
    assert str(ket(x, q[0:n]) * plus(q[n])) == "|x⟩_q[0, n) ⊗ |+⟩_q[n]"
    assert str(ket(x, q[1 : 3 * n : 3])) == "|x⟩_q[1, 3*n : 3)"
    uniform = total(2**n, lambda y: (omega(x * y, 2**n) / sqrt(2**n)) * ket(y, q[0:n]))
    assert str(uniform) == "Σ y < 2^n . ω(x*y, 2^n) / sqrt (2^n) * |y⟩_q[0, n)"
    assert str(product(n, lambda j: ket(0, q[j]))) == "⊗ j < n . |0⟩_q[j]"


def test_nested_loops_get_different_variables():
    prog = Prog()

    @prog.gadget
    def grid(i, w):
        prog.wires(q=w * w)
        with prog.loop(0, w) as a:
            with prog.loop_down(w) as b:
                prog.h(a * w + b + i)

    assert str(prog) == (
        "gadget grid[q: w*w](i, w):\n  for 0 ≤ j < w:\n    for w > k ≥ 0:\n      H(j*w + k + i)\n"
    )


def test_recursion_and_branches():
    prog = Prog()

    @prog.define_recursive(lambda x: 0)
    def ones(ones, k, x):
        return ones(k, x) + (x >> k) % 2

    @prog.gadget
    def pick(a):
        prog.wires(q=2)
        with prog.if_(a == 0):
            prog.x(0)
        with prog.else_():
            prog.z(1)

    text = str(prog)
    assert "define ones(0, x) = 0\ndefine ones(k+1, x) = ones(k, x) + (x >> k) % 2" in text
    assert "  if a = 0:\n    X(0)\n  else:\n    Z(1)\n" in text


def test_other_layers(toolchain):
    assert "  for 0 <= i < 2:\n    use_port(i, i, 2*i) @ id()\n" in str(joint_measurement())
    blocks = str(two_t_states())
    assert "gadget use_port[LogicData: 2, c: 72, ancilla: 86](wire, rv_database, " in blocks
    assert "  frame on c[10,12) Z[LogicData[rv_database + wire][0]]\n" in blocks
    assert "    use_port(i, 0, i*86, i, i*72, i*12, LogicData, LogicalAncilla)\n" in blocks
    assert "djOracle" not in str(deutsch_jozsa()[0])


def test_gadgets_of_a_listing(machine):
    listing = str(timed(machine))
    assert "gadget flip[data: 3, ancilla: 0, c: 4, syndrome: 0](k) spans 75 ns:\n" in listing
    assert "  for 0 <= i < 3 every 0 ns:\n    @0 ns  H  data[i]\n" in listing

    sys = Sys(machine)
    with pytest.raises(TypeError, match="declares its duration"):

        @sys.gadget
        def no_duration():
            sys.registers(data=1)


@pytest.mark.parametrize(
    ("mistake", "message"),
    [
        (lambda a, prog: num("n"), "Python string"),
        (lambda a, prog: num(0.5), "not exact"),
        (lambda a, prog: num(True), "write 1 or 0"),
        (lambda a, prog: bool(a < 3), "no truth value"),
        (lambda a, prog: ket(0, 3), "not a band of qubit wires"),
        (lambda a, prog: ket(0, q[0]) * 2, "on its left"),
        (lambda a, prog: prog.measure(0, into=q[0]), "not a record slot"),
        (lambda a, prog: prog.call(max_, at=None), "not a gadget"),
    ],
)
def test_mistakes_are_named(mistake, message):
    prog = Prog()
    with pytest.raises(TypeError, match=message):
        mistake(prog.param.a, prog)


def test_statements_need_a_unit():
    prog = Prog()
    with pytest.raises(SyntaxError, match="inside a gadget or a program"):
        prog.x(0)
    with pytest.raises(SyntaxError, match="does not declare its bands"):

        @prog.gadget
        def empty():
            prog.x(0)

    with pytest.raises(NameError, match="reserved"):

        @prog.gadget
        def bad(q):
            prog.wires(q=1)


def specified(claims):
    """The lines of a specification of a one-qubit program that measures."""
    prog = Prog()

    @prog.program
    def coin():
        prog.wires(q=1, c=2)
        prog.h(0)
        prog.measure(0, into=c[0])

    @prog.spec(coin)
    def _():
        claims(prog)

    return [line.strip() for line in str(prog).split("spec coin:\n")[1].splitlines()]


def test_optional_clauses():
    def claims(prog):
        prog.requires(dim >= 1)
        prog.ensures(ket(0, q[0]), within=Fraction(1, 8))
        prog.outcomes(pr((c[0] == 0) | (c[1] == 0)) >= Fraction(1, 2))

    assert specified(claims) == [
        "requires 1 ≤ dim",
        "ensures {{ |0⟩_q[0] }} within ||.|| <= 1 / 8",
        "outcomes Pr[(c[0] = 0 ∨ c[1] = 0)] ≥ 1 / 2",
    ]


@pytest.mark.parametrize(
    "claims, message",
    [
        (lambda p: p.ensures(ket(0, q[0])), "needs requires"),
        (lambda p: (p.requires(dim >= 1), p.given(c[0] == 0)), "follows an ensures"),
        (lambda p: (p.ensures(ket(0, q[0]), within=1), p.given(c[0] == 0)), "error budget"),
        (lambda p: p.assumes(None), "not a quantum state"),
        (lambda p: p.outcomes(c[0] == 0), "not an outcome claim"),
    ],
)
def test_specifications_the_reader_would_refuse(claims, message):
    with pytest.raises((SyntaxError, TypeError), match=message):
        specified(claims)


def test_the_standard_placements_are_declared():
    prog = Prog()

    @prog.gadget
    def flip(k):
        prog.wires(q=2)
        prog.cx(0, k)

    @prog.program
    def main():
        prog.wires(q=4)
        prog.call(flip, 1, at=IDENTITY)
        prog.uncompute(flip, 1, at=shift(2))

    text = str(prog)
    assert "map id()(i) = i\nmap shift(base)(i) = base + i\n" in text
    assert "  flip(1) @ id()\n  uncompute flip(1) @ shift(2)\n" in text

    other = Prog()

    @other.map
    def id():
        return lambda i: i + 1

    with pytest.raises(NameError, match="its own map id"):

        @other.program
        def one():
            other.wires(q=2)
            other.call(flip, 1, at=IDENTITY)
