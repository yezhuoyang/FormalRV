"""What each layer has: a statement of another layer is refused where it is written."""

import re

import pytest
from programs import bell, read_z

import formalrv as frv
from formalrv import X, c, data, logic, machines

ONLY = {  # a statement, and the layers that have it
    "map": "prog",
    "use": "prog",
    "control": "prog",
    "if_": "prog",
    "when_parity": "prog",
    "wires": "prog qppm",
    "define": "prog qppm",
    "array": "prog qppm",
    "loop_down": "prog qppm",
    "requires": "prog qppm",
    "ensures": "prog qppm",
    "registers": "qec sysprog",
    "merge": "qec",
    "spec": "prog qppm sysprog",
    "resource": "prog qppm sysprog",
    "param": "prog qppm qec sysprog",
    "loop": "prog qppm qec sysprog",
    "when": "prog qppm qec sysprog",
    "call": "prog qppm qec sysprog",
}


def empty(layer):
    makers = {"prog": frv.Prog, "qppm": frv.Qppm}
    makers |= {
        "qec": lambda: frv.Qec(frv.surface(d=3)),
        "sysprog": lambda: frv.Sys(frv.machines.EXAMPLE),
    }
    return makers[layer]()


@pytest.mark.parametrize("layer", ["prog", "qppm", "qec", "sysprog"])
@pytest.mark.parametrize("name", ONLY)
def test_a_layer_has_the_statements_of_its_language(layer, name):
    source = empty(layer)
    assert (name in dir(source)) == (layer in ONLY[name].split())
    if name not in dir(source):
        with pytest.raises(AttributeError, match=f"a .{layer} program has no `{name}`"):
            getattr(source, name)


@pytest.mark.parametrize("layer", ["qec", "sysprog"])
def test_registers_are_declared_where_wires_are_asked_for(layer):
    with pytest.raises(AttributeError, match="has no `wires`: write registers"):
        empty(layer).wires(q=1)


def frames(end, point=None):
    """A `.qec` program with a loop up to `end`, a number or the name of a size."""
    qec = frv.Qec(frv.surface(d=3))
    size = getattr(qec.param, end) if isinstance(end, str) else end

    @qec.program
    def main():
        qec.registers(blocks=2, c=3)
        qec.prepare(frv.ZERO, into=logic[0])
        with qec.loop(0, size) as block:
            qec.frame(X(logic[block]), on=c[0:3])

    return qec.compile(machines.EXAMPLE, point=point and {qec.param.n: point})


def flips(end, point=None):
    """A `.sysprog` program with a loop up to `end` and a guard."""
    sys = frv.Sys(machines.EXAMPLE)
    size = getattr(sys.param, end) if isinstance(end, str) else end

    @sys.program
    def main():
        sys.registers(data=3, c=4)
        sys.measure_z(data[0], into=c[0], at=100)
        sys.decode(c[0:1], rounds=1, at=1000)
        with sys.loop(0, size, every=100):
            sys.x(data[1], at=20000)
        with sys.when(c[0]):
            sys.frame(X(data[1]), at=21000)

    @sys.spec(main)
    def _():
        sys.resource(qubits=3, runtime=30000)

    return sys.compile(point=point and {sys.param.n: point})


@pytest.mark.parametrize("program", [frames, flips])
def test_a_size_of_a_lower_layer(toolchain, program):
    assert program(2).verdict.valid
    assert program("n", point=2).verdict.valid
    with pytest.raises(frv.CompileError, match=re.escape("point={prog.param.n: 4}")):
        program("n")


def test_a_listing_without_resources_is_told_to_state_them(toolchain):
    sys = frv.Sys(machines.EXAMPLE)

    @sys.program
    def main():
        sys.registers(data=1)
        sys.x(data[0], at=0)

    [refusal] = sys.compile().trace["diagnostics"]
    assert "sys.resource(qubits=2, runtime=2175)" in refusal["message"]
    with pytest.raises(TypeError, match="state runtime: the resource VM checks"):
        sys.spec(main)(lambda: sys.resource(qubits=1))


def test_a_unit_declares_its_registers_once():
    sys = frv.Sys(machines.EXAMPLE)
    with pytest.raises(SyntaxError, match="registers.* belongs inside a gadget or a program"):
        sys.registers(data=1)
    with pytest.raises(SyntaxError, match="main has its registers already"):

        @sys.program
        def main():
            sys.registers(data=1)
            sys.registers(data=1)


@pytest.mark.parametrize("layer", [read_z(), bell(machines.EXAMPLE)], ids=["qec", "sysprog"])
def test_a_missing_declaration_names_the_statement_of_the_layer(layer):
    with pytest.raises(SyntaxError, match=re.escape(f"begin it with {layer.declares}")):

        @layer.program
        def empty():
            pass
