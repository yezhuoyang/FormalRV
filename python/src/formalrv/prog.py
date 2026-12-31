"""`Prog`: algorithms written gate by gate (the `.prog` language).

prog = Prog()

@prog.gadget
def maj(a, b, carry):
    prog.wires(q=max_(a, b, carry) + 1)
    prog.cx(carry, b)
    prog.cx(carry, a)
    prog.ccx(a, b, carry)
"""

from __future__ import annotations

from .expr import Band
from .source import IDENTITY, Placement, Source, Unit, invocation, natural, slot


class Prog(Source):
    """One `.prog` source file: quantum circuits on wires, with records and classical control."""

    layer = "prog"
    needs_requires = True
    resources = (
        "toffoli",
        "t",
        "clifford",
        "rot",
        "meas",
        "depth",
        "toffdepth",
        "width",
        "ops",
        "qubits",
    )
    elsewhere = Source.elsewhere | {
        "ccnot": "ccx",
        "cnot": "cx",
        "hadamard": "h",
        "reset": "measure(wire, c[k]), then x(wire) in `with prog.when(c[k]):`",
        "s": "z(wire), then rz(wire, 1)",
        "sdg": "rz(wire, 1)",
        "swap": "cx(a, b), cx(b, a), then cx(a, b)",
        "t": "z(wire), rz(wire, 1), then rz(wire, 2)",
        "tdg": "rz(wire, 2)",
        "toffoli": "ccx",
        "y": "z(wire), then x(wire), which is Y up to a phase",
    }

    def x(self, wire) -> None:
        """Flip `wire`."""
        self._gate("X", wire)

    def z(self, wire) -> None:
        """Phase flip on `wire`."""
        self._gate("Z", wire)

    def h(self, wire) -> None:
        """Hadamard on `wire`."""
        self._gate("H", wire)

    def rz(self, wire, k) -> None:
        """The rotation `diag(1, exp(-2πi / 2^(k+1)))` on `wire`; `k` is an index, not an angle."""
        if isinstance(k, float):
            raise TypeError(f"{k} is an angle; k is an index: 0 is Z, 1 is S†, 2 is T†")
        self._gate("Rz", wire, k)

    def cx(self, control, target) -> None:
        """Flip `target` where `control` is 1."""
        self._gate("CX", control, target)

    def cz(self, a, b) -> None:
        """Phase flip where `a` and `b` are both 1."""
        self._gate("CZ", a, b)

    def ccx(self, control1, control2, target) -> None:
        """Flip `target` where both controls are 1."""
        self._gate("CCX", control1, control2, target)

    def _gate(self, name: str, *args) -> None:
        self._say(f"{name}({', '.join(natural(a).text for a in args)})")

    def measure(self, wire, into: Band) -> None:
        """Measure `wire` in the Z basis and write the outcome to the record slot `into`."""
        self._say(f"measure {natural(wire).text} ↦ {slot(into)}")

    def call(self, gadget: Unit, *args, at: Placement = IDENTITY) -> None:
        """Run a gadget, with its wires placed by the map `at`."""
        self._declare(at)
        super().call(gadget, *args, at=at)

    def uncompute(self, gadget: Unit, *args, at: Placement = IDENTITY) -> None:
        """Run the inverse of a gadget; the other languages have no such statement."""
        self._declare(at)
        self._say("uncompute " + invocation(gadget, args, at))

    def _declare(self, at: Placement) -> None:
        """Declare the map of `IDENTITY` or `shift`, which `.prog` does not have built in."""
        if isinstance(at, Placement) and at.declaration is not None:
            name = at.text.partition("(")[0]
            if self._maps.setdefault(name, at.declaration) != at.declaration:
                raise NameError(
                    f"this program has its own map {name}; place the call with that one"
                )
