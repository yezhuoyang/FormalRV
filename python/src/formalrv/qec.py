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

Not covered: several products in one merge, surgery systems of high-rate codes, transversal gates on
chosen logical qubits of a block, and cat-state measurements.
"""

from __future__ import annotations

import re
from collections.abc import Callable, Iterator
from dataclasses import dataclass

from .codes import Code
from .expr import TENSOR, Band, Num, bind, num
from .pauli import Angle, Logical, Pauli
from .qppm import Magic
from .source import Source, Unit, natural, opens_block, slot

# A gadget numbers its registers from 0.  These formals, which every gadget has, are the places
# where a call puts them.
PLACES = {
    "blocks": "rv_database",
    "ancilla": "rv_ancillabase",
    "logical_ancilla": "rv_logicalancillabase",
    "syndrome": "rv_synbase",
    "records": "rv_recbase",
}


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


@dataclass(frozen=True)
class Stored:
    """A source record that keeps the outcome of a logical measurement."""

    text: str


class Qec(Source):
    """One `.qec` source file: code blocks, merges, syndrome extraction, decoding and frames."""

    layer = "qec"
    elsewhere = {**Source.elsewhere, "wires": "registers", "cnot": "cx"}
    declares = "registers(blocks=...)"
    at_most, division = "<=", "/"

    def __init__(self, code: Code) -> None:
        super().__init__()
        self.chosen_code = code
        self._seams = 0
        self._factors = 1

    def registers(self, *, blocks, c=0, ancilla=0, logical_ancilla=0) -> None:
        """Declare the code blocks, record slots and ancillas the unit uses."""
        unit = self._bands(LogicData=blocks, c=c, ancilla=ancilla)
        unit.extra = {"logical_ancilla": natural(logical_ancilla)}

    def alloc(self, band: Band) -> None:
        """Bring a band of fresh ancillas, or of ancilla blocks, online."""
        self._say(f"alloc {_band(band)}")

    def prepare(self, state: State, into: Band | Logical) -> None:
        """Prepare a freshly allocated band, or one logical qubit, in a known state."""
        if not isinstance(state, State):
            raise TypeError(f"{state!r} is not a state, such as PLUS; magic() takes T_STATE")
        target = into.text if isinstance(into, Logical) else _band(into)
        self._say(f"prepare {state.text} -> {target}")

    def magic(self, state: Magic, into: Band) -> None:
        """Take a state from a factory and place it on freshly allocated ancilla blocks."""
        if not isinstance(state, Magic):
            raise TypeError(f"{state!r} is not a factory state, such as T_STATE")
        self._say(f"1 magic {state.text} -> {_band(into)}")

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

    def cx(self, control: Logical, target: Logical) -> None:
        """CX on every logical qubit of two blocks, by a CX between each pair of their qubits."""
        self._transversal("CX", control, target)

    def cz(self, a: Logical, b: Logical) -> None:
        """CZ on every logical qubit of two blocks, applied transversally."""
        self._transversal("CZ", a, b)

    def h(self, block: Logical) -> None:
        """Hadamard on every logical qubit of a block, applied transversally."""
        self._transversal("H", block)

    def s(self, block: Logical) -> None:
        """S on every logical qubit of a block, applied transversally."""
        self._transversal("S", block)

    def sdg(self, block: Logical) -> None:
        """The inverse of S on every logical qubit of a block, applied transversally."""
        self._transversal("Sdg", block)

    def _transversal(self, gate: str, *blocks: Logical) -> None:
        for block in blocks:
            if not isinstance(block, Logical) or block.qubit != "0":
                raise TypeError(f"{gate} acts on whole blocks; write logic[0], not {block!r}")
        self._say(f"transversal {gate} {' '.join(block.block for block in blocks)}")

    def extract(self, code: Seam | Logical, *, rounds, using: Band, into: Band) -> None:
        """Measure the checks of a merged code, or of one block, for some rounds."""
        place = code.text if isinstance(code, Logical) else f"{code.name}[0][0]"
        self._say(
            f"extract {place} rounds={num(rounds).text} using {_band(using)} -> {_band(into)}"
        )

    def decode(self, records: Band, *, rounds) -> None:
        """Decode a band of records."""
        self._say(f"decode rounds={num(rounds).text} {_band(records)}")

    def split(self, seam: Seam) -> None:
        """Separate the merged blocks again."""
        self._say(f"{seam.product.text} = split {seam.name}")

    def frame(self, product: Pauli, on: Band | Stored | None = None) -> None:
        """Update the Pauli frame, on the parity of the records `on` when they are given."""
        condition = "" if on is None else f"on {_records(on)} "
        self._say(f"frame {condition}{product.text}")

    def measure(self, product: Pauli, into: Band) -> None:
        """Read one logical qubit by measuring every qubit of its block."""
        if len(product.factors) != 1:
            raise TypeError(f"measure() reads one logical qubit; merge() measures {product.text}")
        self._say(f"measure {product.text} -> {_band(into)}")

    def rotate_with_magic(
        self, product: Pauli, by: Angle, *, states, rounds, ancilla: Band, records: Band
    ) -> None:
        """Rotate about a logical Pauli product with `states` magic states."""
        self._say(
            f"ppmrot({by.text}) {product.text} with {num(states).text} magic states "
            f"rounds={num(rounds).text} {_band(ancilla)} {_band(records)} "
            f"requires=commuting_factors(P) commuting="
            f"{'proved' if len(product.factors) == 1 else 'required'}"
        )

    # Records of the source program.

    def store(self, records: Band, into: Band) -> Stored:
        """Keep the parity of `records` in the source record `into`; returns the stored record."""
        kept = self.stored(into)
        self._say(f"{kept.text} <- {_band(records)}")
        return kept

    def stored(self, record: Band) -> Stored:
        """The outcome that a `store` put in the source record `record`."""
        return Stored(f"source {slot(record, ('c', 'm'))}")

    def parity(self, bound, term: Callable, into: Band) -> None:
        """Write the parity of the selected stored records to `into`.

        `term` takes `v < bound` and returns a stored record and a number: the record is read where
        it is 1 and left out where it is 0.
        """
        v, (record, mask) = bind(term, num(bound))
        self._say(
            f"parity {_band(into)} <- ⊕ {v} < {num(bound).within(TENSOR)} . "
            f"({_records(record)} ∧ {num(mask).within(TENSOR)})"
        )

    # Blocks.

    @opens_block
    def loop(self, low, high) -> Iterator[Num]:
        """Repeat the block for `low ≤ v < high`; the block receives `v`."""
        with self._counted(low, high) as v:
            yield v

    @opens_block
    def when(self, records: Band | Stored) -> Iterator[None]:
        """Run the block where the parity of the records is 1."""
        with self._nested(f"when {_records(records)}"):
            yield

    @opens_block
    def when_not(self, records: Band | Stored) -> Iterator[None]:
        """Run the block where the parity of the records is 0."""
        with self._nested(f"when ¬{_records(records)}"):
            yield

    # Gadgets.

    def call(
        self, gadget: Unit, *args, blocks=0, ancilla=0, logical_ancilla=0, syndrome=0, records=0
    ) -> None:
        """Run a gadget; the keywords say where each of its registers starts in the caller's."""
        if not isinstance(gadget, Unit) or gadget.kind != "gadget":
            raise TypeError(f"{gadget!r} is not a gadget")
        if len(args) != len(gadget.formals):
            raise TypeError(
                f"{gadget.name} takes ({', '.join(gadget.formals)}), got {len(args)} argument(s)"
            )
        if self._unit is not None and self._unit.kind == "gadget":
            blocks = Num(PLACES["blocks"]) + num(blocks)
        places = (*args, blocks, ancilla, logical_ancilla, syndrome, records)
        listed = ", ".join(num(place).text for place in places)
        self._say(f"{gadget.name}({listed}, LogicData, LogicalAncilla)")

    def _say(self, text: str) -> list[str]:
        if self._unit is not None and self._unit.kind == "gadget":
            text = _moved(text)
        return super()._say(text)

    def _preamble(self) -> list[str]:
        from .toolchain import code_definitions

        return [*super()._preamble(), code_definitions(self.chosen_code, self._factors)]

    def _head(self, unit: Unit) -> str:
        code = "Surface" if self.chosen_code.family == "surface" else self.chosen_code.family
        blocks, spare = unit.bands["LogicData"].text, unit.extra["logical_ancilla"].text
        registers = f"{code}[{blocks}] LogicData, {code}[{spare}] LogicalAncilla"
        if unit.kind == "program":
            return f"program[{unit.sizes()}] ({registers})"
        formals = ", ".join((*unit.formals, *PLACES.values(), registers))
        return f"gadget {unit.name}[{unit.sizes()}]({formals})"


def _moved(text: str) -> str:
    """The statement of a gadget with its block numbers counted from the gadget's first block."""

    def move(match: re.Match) -> str:
        block = f"({match[1]})" if " - " in match[1] else match[1]
        return f"LogicData[{PLACES['blocks']} + {block}]"

    return re.sub(r"\bLogicData\[((?:[^\[\],]|\[[^\[\]]*\])*)\]", move, text)


def _band(band: Band) -> str:
    if not isinstance(band, Band):
        raise TypeError(f"{band!r} is not a register band; write ancilla[0:6]")
    return f"{band.sigil}[{band.low.text},{band.high.text})"


def _records(place: Band | Stored) -> str:
    return place.text if isinstance(place, Stored) else _band(place)
