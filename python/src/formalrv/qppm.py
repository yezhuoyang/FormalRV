"""`Qppm`: algorithms written as Pauli-product measurements (the `.qppm` language).

qppm = Qppm()

@qppm.program
def reset():
    qppm.wires(q=1, c=1)
    qppm.measure(Z(q[0]), into=c[0])
    with qppm.when(c[0]):
        qppm.frame(X(q[0]))
"""

from __future__ import annotations

from collections.abc import Callable
from dataclasses import dataclass

from .expr import TENSOR, Band, Num, num, prop, variable_of
from .pauli import Angle, Pauli
from .source import Placement, Source, Unit, slot

RECORDS = ("c", "m")


@dataclass(frozen=True)
class Magic:
    """A resource state that a factory or a preparation delivers."""

    text: str


T_STATE = Magic("|T>")
CCZ_STATE = Magic("|CCZ>")
AUTO_CCZ_STATE = Magic("|AutoCCZ>")
Y_STATE = Magic("|Y+>")

# The two placements of a call: its wires stay, or move up by an offset.
IDENTITY = Placement("id()")


def shift(offset) -> Placement:
    """The placement that moves every wire of a call up by `offset`."""
    return Placement(f"shift({num(offset).text})")


class Qppm(Source):
    """One `.qppm` source file: joint Pauli measurements, Pauli frames and resource states."""

    layer = "qppm"
    needs_requires = True
    resources = ("meas", "frame", "magicT", "synthEps", "bound")
    at_most, at_least = "<=", ">="

    def measure(self, product: Pauli, into: Band) -> None:
        """Measure a Pauli product and write the outcome to the record slot `into`."""
        self._say(f"measure {_pauli(product)} -> {slot(into, RECORDS)}")

    def frame(self, product: Pauli) -> None:
        """Apply a Pauli product by updating the Pauli frame."""
        self._say(f"frame {_pauli(product)}")

    def prepare(self, state: Magic, into: Band) -> None:
        """Place a resource state on an ancilla qubit."""
        if not isinstance(state, Magic):
            raise TypeError(f"{state!r} is not a resource state, such as T_STATE")
        self._say(f"prepare {state.text} -> {_ancilla(into)}")

    def rotate(self, product: Pauli, by: Angle) -> None:
        """Rotate about a Pauli product by an exact angle."""
        self._say(f"rot {_pauli(product)} by {by.text}")

    def rotate_with_magic(
        self, product: Pauli, by: Angle, *, states, ancilla: Band, records: Band
    ) -> None:
        """Rotate about a Pauli product with `states` resource states on the band `ancilla`."""
        self._say(
            f"ppmrot({by.text}) {_pauli(product)} with {num(states).text} magic states "
            f"{_compact(ancilla)} {_compact(records)}"
        )

    def parity(self, bound, term: Callable, into: Band) -> None:
        """Write the parity of the selected records to `into`.

        `term` takes `v < bound` and returns a slot and the condition that selects it.
        """
        v = variable_of(term)
        record, mask = term(Num(v))
        self._say(
            f"parity {slot(into, RECORDS)} <- ⊕ {v} < {num(bound).within(TENSOR)} . "
            f"({slot(record, RECORDS)} ∧ {prop(mask).text})"
        )

    def when(self, record: Band):
        """Run the block where the record slot holds 1."""
        return self._nested(f"when {slot(record, RECORDS)}")

    def when_not(self, record: Band):
        """Run the block where the record slot holds 0."""
        return self._nested(f"when !{slot(record, RECORDS)}")

    def shifted(self, offset):
        """Move every wire of the block up by `offset`."""
        return self._nested(f"@ shift({num(offset).text})")

    def _needs_wires(self, unit: Unit) -> bool:
        return unit.kind == "program"

    def _title(self, unit: Unit) -> str:
        return unit.name if unit.kind == "gadget" else "program"

    def _head(self, unit: Unit) -> str:
        if unit.kind == "gadget":
            return f"gadget {unit.name}({', '.join(unit.formals)})"
        records = "0" if unit.records is None else unit.records.text
        return f"program[q: {unit.wires.text}, c: {records}]"


def _pauli(product: Pauli) -> str:
    if not isinstance(product, Pauli):
        raise TypeError(f"{product!r} is not a Pauli product; write X(q[0]) * Z(q[1])")
    return product.text


def _ancilla(place: Band) -> str:
    if not isinstance(place, Band) or place.sigil != "anc" or place.index is None:
        raise TypeError(f"{place!r} is not an ancilla qubit; write anc[0]")
    return place.text


def _compact(band: Band) -> str:
    return band.text.replace(", ", ",")
