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

import re
from collections.abc import Callable, Iterator
from dataclasses import dataclass
from pathlib import Path

from .algorithm import IDENTITY, Algorithm, Placement, invocation
from .expr import TENSOR, Band, Prop, bind, num, prop
from .pauli import Angle
from .source import Unit, natural, opens_block, slot


@dataclass(frozen=True)
class Map:
    """A declared wire map; calling it gives a `Placement`."""

    name: str
    arity: int

    def __call__(self, *args) -> Placement:
        """The placement at `args`."""
        if len(args) != self.arity:
            raise TypeError(f"map {self.name} takes {self.arity} argument(s), got {len(args)}")
        return Placement(f"{self.name}({', '.join(num(a).text for a in args)})")


class Prog(Algorithm):
    """One `.prog` source file: quantum circuits on wires, with records and classical control."""

    layer = "prog"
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
    elsewhere = {
        **Algorithm.elsewhere,
        "ccnot": "ccx",
        "cnot": "cx",
        "hadamard": "h",
        "registers": "wires",
        "reset": "measure(wire, c[k]), then x(wire) in `with prog.when(c[k]):`",
        "s": "z(wire), then rz(wire, 1)",
        "sdg": "rz(wire, 1)",
        "swap": "cx(a, b), cx(b, a), then cx(a, b)",
        "t": "z(wire), rz(wire, 1), then rz(wire, 2)",
        "tdg": "rz(wire, 2)",
        "toffoli": "ccx",
        "y": "z(wire), then x(wire), which is Y up to a phase",
    }

    def __init__(self) -> None:
        super().__init__()
        self._uses: list[Path] = []
        self._maps: dict[str, str] = {}
        self._branch: tuple[Unit | None, int, int] | None = None  # where the last if_() ended

    # The header of the file.

    def use(self, path: Path) -> None:
        """Make the gadgets and definitions of another source file visible."""
        self._uses.append(path)

    def map(self, function: Callable) -> Map:
        """Declare a wire map.

        The function returns the image of a callee wire, as a function of that wire, or a list
        with one image for each wire:

            @prog.map
            def shift(base):
                return lambda i: base + i
        """
        name, formals, image = self._applied(function)
        if callable(image):
            wire, place = bind(image)
            text = f"map {name}({', '.join(formals)})({wire}) = {num(place).text}"
        else:
            entries = ", ".join(num(e).text for e in image)
            text = f"map {name}({', '.join(formals)}) = [{entries}]"
        self._maps[name] = text
        return Map(name, len(formals))

    def _preamble(self) -> list[str]:
        return [f"use {path.as_posix()}" for path in self._uses] + super()._preamble()

    def _definitions(self) -> list[str]:
        return [*self._maps.values(), *super()._definitions()]

    # Gates and measurements.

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
        if isinstance(k, float | Angle) or re.search(r"\bpi\b", num(k).text):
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

    # Blocks.

    @opens_block
    def control(self, wire) -> Iterator[None]:
        """Control every gate of the block on `wire`."""
        with self._nested(f"ctrl {natural(wire).text}"):
            yield

    @opens_block
    def when(self, record: Band) -> Iterator[None]:
        """Run the block where the record slot holds 1."""
        with self._nested(f"when {slot(record)}"):
            yield

    @opens_block
    def when_parity(self, bound, term: Callable) -> Iterator[None]:
        """Run the block where an odd number of the selected record slots hold 1.

        `term` takes `v < bound` and returns a slot and the condition that selects it.
        """
        v, (record, mask) = bind(term, num(bound))
        guard = f"⊕ {v} < {num(bound).within(TENSOR)} . ({slot(record)} ∧ {prop(mask).text})"
        with self._nested(f"when {guard}"):
            yield

    @opens_block
    def if_(self, condition: Prop) -> Iterator[None]:
        """Keep the block where `condition`, known at compile time, holds."""
        if re.search(r"\bc\[", prop(condition).text):
            raise TypeError(
                f"`{condition}` is about a record, which is known when the program runs: write "
                "`with prog.when(c[0]):`; if_() is decided when the program is compiled"
            )
        with self._nested(f"if {prop(condition).text}"):
            yield
        self._branch = self._here()

    @opens_block
    def else_(self) -> Iterator[None]:
        """Keep the block where the condition of the preceding `if_` fails."""
        if self._branch is None or self._branch != self._here():
            raise SyntaxError("else_() must directly follow the block of an if_()")
        with self._nested("else"):
            yield

    def _here(self) -> tuple[Unit | None, int, int]:
        """The place of the next statement: its unit, its line and its depth."""
        return self._unit, len(self._block or ()), self._depth

    # Calls.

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
