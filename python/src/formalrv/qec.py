"""`Qec`: programs on encoded blocks, by lattice surgery (the `.qec` language).

qec = Qec(surface(d=3))

@qec.program
def read_z():
    qec.registers(blocks=1, c=6, ancilla=31)
    qec.alloc(ancilla[0:1])
    qec.prepare(PLUS, into=ancilla[0:1])
    qec.alloc(ancilla[1:7])
    seam = qec.merge(Z(logic[0]), link=ancilla[0:1], checks=ancilla[1:7], into=c[0:6])
    qec.extract(seam, rounds=3, using=ancilla[7:31], into=syndrome[0:24])
    qec.decode(syndrome[0:24], rounds=3)
    qec.decode(c[0:6], rounds=3)
    qec.split(seam)
    qec.frame(X(logic[0]), on=c[4:6])
"""

from __future__ import annotations

from dataclasses import dataclass

from .expr import Band, num
from .pauli import Pauli
from .source import Code, Source, Unit


@dataclass(frozen=True)
class State:
    """A state that a block or a physical ancilla is prepared in."""

    text: str


ZERO, PLUS, Y_PLUS = State("|0>"), State("|+>"), State("|Y+>")


@dataclass(frozen=True)
class Seam:
    """The merged code of one lattice-surgery measurement."""

    name: str
    product: Pauli


class Qec(Source):
    """One `.qec` source file: code blocks, merges, syndrome extraction, decoding and frames."""

    layer = "qec"
    at_most, at_least = "<=", ">="

    def __init__(self, code: Code) -> None:
        super().__init__()
        self.chosen_code = code
        self._seams = 0
        self._factors = 1

    def registers(self, *, blocks, c, ancilla, logical_ancilla=0) -> None:
        """Declare the code blocks, record slots and physical ancillas the program uses."""
        self.wires(q=blocks, c=c)
        self._unit.extra = {"ancilla": num(ancilla), "logical_ancilla": num(logical_ancilla)}

    def alloc(self, band: Band) -> None:
        """Bring a band of fresh ancillas online."""
        self._say(f"alloc {_band(band)}")

    def prepare(self, state: State, into: Band) -> None:
        """Prepare a freshly allocated band in a known state."""
        self._say(f"prepare {state.text} -> {_band(into)}")

    def merge(
        self, product: Pauli, *, link: Band, checks: Band, into: Band, proved: bool = False
    ) -> Seam:
        """Merge the blocks of a logical Pauli product, which measures it; returns the seam.

        The compiler checks that the factors commute; `proved` records that this is known.
        """
        factors = len(product.factors)
        self._factors = max(self._factors, factors)
        seam = Seam(f"LogicDataMerged{self._seams}", product)
        self._seams += 1
        self._say(
            f"merged{factors} {seam.name} = merge {product.text} with {_band(link)} "
            f"checks {_band(checks)} -> {_band(into)} "
            f"commuting={'proved' if proved or factors == 1 else 'required'}"
        )
        return seam

    def extract(self, seam: Seam, *, rounds, using: Band, into: Band) -> None:
        """Measure the checks of the merged code for some rounds."""
        self._say(
            f"extract {seam.name}[0][0] rounds={num(rounds).text} using {_band(using)} "
            f"-> {_band(into)}"
        )

    def decode(self, records: Band, *, rounds) -> None:
        """Decode a band of records."""
        self._say(f"decode rounds={num(rounds).text} {_band(records)}")

    def split(self, seam: Seam) -> None:
        """Separate the merged blocks again."""
        self._say(f"{seam.product.text} = split {seam.name}")

    def frame(self, product: Pauli, on: Band | None = None) -> None:
        """Update the Pauli frame, on the parity of the records `on` when they are given."""
        condition = "" if on is None else f"on {_band(on)} "
        self._say(f"frame {condition}{product.text}")

    def _preamble(self) -> list[str]:
        from .toolchain import code_definitions

        return [code_definitions(self.chosen_code, self._factors)]

    def _head(self, unit: Unit) -> str:
        code = "Surface" if self.chosen_code.family == "surface" else self.chosen_code.family
        blocks, spare = unit.wires.text, unit.extra["logical_ancilla"].text
        return (
            f"program[LogicData: {blocks}, c: {unit.records.text}, "
            f"ancilla: {unit.extra['ancilla'].text}] "
            f"({code}[{blocks}] LogicData, {code}[{spare}] LogicalAncilla)"
        )


def _band(band: Band) -> str:
    if not isinstance(band, Band):
        raise TypeError(f"{band!r} is not a register band; write ancilla[0:6]")
    return f"{band.sigil}[{band.low.text},{band.high.text})"
