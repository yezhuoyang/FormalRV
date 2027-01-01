"""Variables of loops, sums and specifications: each keeps its own name in the source text."""

import pytest

import formalrv as frv
from formalrv import c, every, ket, num, product, q, some, total


def written(layer, write, **bands):
    """The statements of a program whose body `write` records."""

    @layer.program
    def main():
        layer.wires(**(bands or {"q": 9, "c": 40}))
        write()

    return layer.units["main"].lines


def test_the_variable_of_a_sum_is_not_that_of_the_loop_around_it():
    qppm = frv.Qppm()

    def write():
        with qppm.loop(0, 3) as row:
            qppm.parity(4, lambda i: (c[i + 4 * row], i < 2), into=c[30 + row])

    assert written(qppm, write) == [
        "  for 0 <= i < 3:",
        "    parity c[30 + i] <- ⊕ i1 < 4 . (c[i1 + 4*i] ∧ i1 < 2)",
    ]


def test_the_variable_of_a_guard_is_not_that_of_the_loop_around_it():
    prog = frv.Prog()

    def write():
        with prog.loop(0, 3) as row:
            with prog.when_parity(4, lambda i: (c[i + 4 * row], i < row)):
                prog.x(row)

    assert written(prog, write)[1] == "    when ⊕ i1 < 4 . (c[i1 + 4*i] ∧ i1 < i):"


@pytest.mark.parametrize(
    ("term", "text"),
    [
        (lambda i: total(3, lambda i1: i1 * i), "Σ i1 < 3 . i1*i"),
        (lambda k: total(3, lambda i: i * k), "Σ i1 < 3 . i1*i"),
        (lambda k: total(k, lambda i: i), "Σ i1 < i . i1"),
        (lambda k: product(3, lambda i: i + k), "Π i1 < 3 . i1 + i"),
        (lambda k: every(3, lambda i: i < k), "∀ i1 < 3 . i1 < i"),
        (lambda k: some(3, lambda i: i < k), "∃ i1 < 3 . i1 < i"),
        (lambda k: total(2, lambda i: total(2, lambda i: i + k)), "Σ i2 < 2 . Σ i1 < 2 . i1 + i"),
        (lambda k: total(3, lambda i: i), "Σ i < 3 . i"),
        (lambda k: total(3, lambda c: c), "Σ c1 < 3 . c1"),  # `c` is the register of records
    ],
)
def test_a_binder_gets_another_name_where_its_own_is_taken(term, text):
    assert term(frv.Prog().param.i).text == text


def test_a_size_named_inside_a_loop_is_not_the_variable_of_the_loop():
    prog = frv.Prog()

    def write():
        with prog.loop(0, 3):
            prog.x(prog.param.i)

    with pytest.raises(NameError, match="`i` is a formal of the gadget or the variable of a loop"):
        written(prog, write)


def test_a_size_named_before_a_loop_keeps_its_name():
    prog = frv.Prog()
    i = prog.param.i

    def write():
        with prog.loop(0, 3) as k:
            prog.cx(k, i)

    assert written(prog, write) == ["  for 0 ≤ j < 3:", "    CX(j, i)"]


def test_a_size_with_the_name_of_a_formal_is_refused_inside_the_gadget():
    prog = frv.Prog()
    size = prog.param.n

    with pytest.raises(NameError, match="rename the formal"):

        @prog.gadget
        def flip(n):
            prog.wires(q=size)
            prog.x(prog.param.n)

    @prog.gadget
    def flip(n):
        prog.wires(q=5)
        prog.x(n)

    assert prog.param.n is size


@pytest.mark.parametrize("name", ["a", "n", "ones"])
def test_a_variable_of_a_specification_has_a_name_of_its_own(name):
    prog = frv.Prog()
    prog.define_recursive(lambda x: 0)(lambda_of_two(prog))
    prog.param.n

    @prog.gadget
    def flip(a):
        prog.wires(q=5)
        prog.x(a)

    with pytest.raises(NameError, match=f"`{name}` means something else already"):

        @prog.spec(flip)
        def _():
            prog.forall(**{name: 4})


def lambda_of_two(prog):
    def ones(ones, k, x):
        return ones(k, x) + 1

    return ones


def test_the_variables_of_a_specification():
    prog = frv.Prog()

    @prog.program
    def main():
        prog.wires(q=5)
        prog.x(0)

    @prog.spec(main)
    def _():
        x, y = prog.forall(x=4, y=2)
        prog.requires(y < 2)
        prog.assumes(ket(x, q[0:2]) * total(2, lambda x: ket(x + y, q[2:5])))

    assert prog.units["main"].spec == [
        "  ∀ x < 4 . ∀ y < 2 .",
        "  requires y < 2",
        "  assumes {{ |x⟩_q[0, 2) ⊗ (Σ x < 2 . |x + y⟩_q[2, 5)) }}",
    ]


def test_a_binder_takes_one_variable():
    with pytest.raises(TypeError, match="a function of one variable"):
        total(num(3), lambda i, j: i)
