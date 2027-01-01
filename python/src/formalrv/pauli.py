"""Pauli products and rotation angles."""

from __future__ import annotations

from dataclasses import dataclass
from typing import Any

from .expr import ATOM, Band, num
from .source import slot


class Pauli:
    """A product of Pauli operators on single qubits: `X(q[0]) * Z(anc[0])`."""

    __slots__ = ("factors",)

    def __init__(self, factors: tuple[str, ...]):
        self.factors = factors

    def __mul__(self, other: Pauli) -> Pauli:
        if not isinstance(other, Pauli):
            raise TypeError(f"{other!r} is not a Pauli operator")
        return Pauli(self.factors + other.factors)

    @property
    def text(self) -> str:
        """The product as source text."""
        return " ".join(self.factors)

    def __repr__(self) -> str:
        return self.text


QUBITS = ("q", "anc", "data", "ancilla")


@dataclass(frozen=True)
class Logical:
    """One logical qubit of a code block."""

    block: str
    qubit: str

    @property
    def text(self) -> str:
        """The logical qubit as it is written, such as `LogicData[0][0]`."""
        return f"{self.block}[{self.qubit}]"


class Blocks:
    """The encoded blocks of a program: `logic[b]` is logical qubit 0 of block `b`.

    `logic[b, j]` is its logical qubit `j`, and `logic[0:2]` is the band of blocks 0 and 1.
    """

    def __init__(self, name: str):
        self.name = name

    def __getitem__(self, index) -> Logical | Band:
        if isinstance(index, slice):
            return Band(self.name, index)
        block, qubit = index if isinstance(index, tuple) else (index, 0)
        return Logical(f"{self.name}[{num(block).text}]", num(qubit).text)


logic = Blocks("LogicData")
logic_ancilla = Blocks("LogicalAncilla")


def _letter(name: str):
    def factor(place: Band | Logical, when: Band | None = None) -> Pauli:
        if isinstance(place, Logical):
            return Pauli((f"{name}[{place.text}]",))
        if not isinstance(place, Band) or place.sigil not in QUBITS or place.index is None:
            raise TypeError(f"{place!r} is not a qubit; write q[0], anc[0] or logic[0]")
        selected = "" if when is None else "^" + slot(when, ("c", "m"))
        return Pauli((f"{name} {place.text}{selected}",))

    factor.__name__ = factor.__qualname__ = name
    factor.__doc__ = f"The Pauli {name} on one qubit; with `when`, present where the record is 1."
    return factor


X, Y, Z = _letter("X"), _letter("Y"), _letter("Z")


@dataclass(frozen=True)
class Angle:
    """The angle `π / 2^exponent`, or its negative."""

    exponent: Any
    negative: bool = False

    def __neg__(self) -> Angle:
        return Angle(self.exponent, not self.negative)

    @property
    def text(self) -> str:
        """The angle as source text."""
        return f"{'-' if self.negative else ''}pi/2^{num(self.exponent).within(ATOM)}"

    def __repr__(self) -> str:
        return self.text


def angle(exponent) -> Angle:
    """The angle `π / 2^exponent`: `angle(3)` is π/8."""
    return Angle(exponent)
