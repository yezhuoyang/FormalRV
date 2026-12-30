"""`Sys`: timed physical operations and system calls on a machine (the `.sysprog` language).

    sys = Sys(machine)

    @sys.program
    def bell():
        sys.registers(data=2, c=2)
        sys.h(data[0], at=0)
        sys.cnot(data[0], data[1], at=25)
        sys.measure_z(data[0], into=c[0], at=75)
        sys.measure_z(data[1], into=c[1], at=75)

Times are in nanoseconds from the start of the enclosing block.  A gate or a measurement acts
on one qubit; a loop with `every=0` runs it on several at the same time.

Not covered: streamed decoding, background maintenance and synthesised rotations.
"""

from __future__ import annotations

from collections.abc import Callable, Iterator
from contextlib import contextmanager

from .expr import TENSOR, Band, Num, num, variable_of
from .machine import Machine
from .pauli import Pauli
from .qppm import Magic
from .source import Source, Unit

# What a contract may bound, and in which unit.
BOUNDS = {
    "qubits": "total",
    "runtime": "ns",
    "gates": "total",
    "factories": "total",
    "decoders": "total",
    "classical_data_bandwidth": "bits/us",
    "qubit_routing_bandwidth": "qubits/us",
    "ancilla_bandwidth": "qubits/us",
}


class Sys(Source):
    """One `.sysprog` source file: every operation carries its start time."""

    layer = "sysprog"
    resources = tuple(BOUNDS)
    at_most, at_least, division = "<=", ">=", "/"

    def __init__(self, machine: Machine) -> None:
        super().__init__()
        self.machine = machine

    def registers(self, *, data, ancilla=0, c=0, syndrome=0, duration=None) -> None:
        """Declare the physical qubits and record bits the unit uses.

        A gadget also declares its `duration` in nanoseconds, the time a call takes.
        """
        self.wires(q=data, c=c)
        if (duration is None) == (self._unit.kind == "gadget"):
            raise TypeError("a gadget declares its duration, and a program does not")
        self._unit.extra = {"ancilla": num(ancilla), "syndrome": num(syndrome)}
        if duration is not None:
            self._unit.extra["duration"] = num(duration)

    def _at(self, at, text: str) -> None:
        self._say(f"@{num(at).text} ns  {text}")

    # Gates and measurements.

    def h(self, qubit: Band, *, at) -> None:
        """Hadamard."""
        self._at(at, f"H  {_site(qubit)}")

    def x(self, qubit: Band, *, at) -> None:
        """Pauli X."""
        self._at(at, f"X  {_site(qubit)}")

    def y(self, qubit: Band, *, at) -> None:
        """Pauli Y."""
        self._at(at, f"Y  {_site(qubit)}")

    def z(self, qubit: Band, *, at) -> None:
        """Pauli Z."""
        self._at(at, f"Z  {_site(qubit)}")

    def s(self, qubit: Band, *, at) -> None:
        """Phase gate, diag(1, i)."""
        self._at(at, f"S  {_site(qubit)}")

    def sdg(self, qubit: Band, *, at) -> None:
        """Inverse phase gate, diag(1, -i)."""
        self._at(at, f"Sdg  {_site(qubit)}")

    def cnot(self, control: Band, target: Band, *, at) -> None:
        """Flip `target` where `control` is 1."""
        self._at(at, f"CNOT  {_site(control)}, {_site(target)}")

    def cy(self, control: Band, target: Band, *, at) -> None:
        """Pauli Y on `target` where `control` is 1."""
        self._at(at, f"CY  {_site(control)}, {_site(target)}")

    def cz(self, a: Band, b: Band, *, at) -> None:
        """Phase flip where both qubits are 1."""
        self._at(at, f"CZ  {_site(a)}, {_site(b)}")

    def measure_x(self, qubit: Band, *, into: Band, at) -> None:
        """Measure in the X basis."""
        self._at(at, f"measure  basis=X  {_site(qubit)}  -> {_site(into)}")

    def measure_z(self, qubit: Band, *, into: Band, at) -> None:
        """Measure in the Z basis."""
        self._at(at, f"measure  basis=Z  {_site(qubit)}  -> {_site(into)}")

    # System calls.

    def request_ancilla(self, band: Band, *, at) -> None:
        """Ask the machine for fresh ancillas."""
        self._at(at, f"request_ancilla  count={_length(band)}  {_site(band)}")

    def release_ancilla(self, band: Band, *, at) -> None:
        """Give ancillas back to the machine."""
        self._at(at, f"release_ancilla  count={_length(band)}  {_site(band)}")

    def request_magic(self, state: Magic, *, into: Band, workspace: Band, at) -> None:
        """Ask a factory for a state on the ancillas `into`.

        The request also takes the band `workspace`, the room the factory works in; release it
        when the state is ready.
        """
        if not isinstance(state, Magic):
            raise TypeError(f"{state!r} is not a factory state, such as T_STATE")
        text = f"{_site(into)} request_magic  state={state.text}  with {_site(workspace)}"
        self._at(at, text)

    def route(self, *sites: Band, at) -> None:
        """Bring qubits next to each other."""
        self._at(at, f"route  {', '.join(_site(s) for s in sites)}")

    def decode(self, records: Band, *, rounds, at) -> None:
        """Send records to a decoder."""
        self._at(at, f"{_site(records)} -> decode_syndrome  rounds={num(rounds).text}")

    def frame(self, product: Pauli, *, on: Band | None = None, at) -> None:
        """Update the Pauli frame, on the parity of the decoded records `on` when they are given."""
        records = "" if on is None else f"{_site(on)} -> "
        self._at(at, f"{records}pauli_frame_update  {', '.join(product.factors)}")

    def parity(self, bound, term: Callable, *, into: Band, at) -> None:
        """Write the parity of the selected records to `into`.

        `term` takes `v < bound` and returns a record slot, which moves up with `v`, and a number:
        the slot is read where it is 1 and left out where it is 0.
        """
        v = variable_of(term)
        record, mask = term(Num(v))
        count = num(bound).within(TENSOR)
        first, last = term(num(0))[0], term(num(bound) - 1)[0]
        read = _site(Band(record.sigil, slice(first.low, last.high)))
        self._at(
            at,
            f"{read} -> parity  bits={count}  "
            f"⊕ {v} < {count} . ({_site(record)} ∧ {num(mask).within(TENSOR)})  -> {_site(into)}",
        )

    def call(self, gadget: Unit, *args, at) -> None:
        """Run a gadget from the time `at`."""
        if len(args) != len(gadget.formals):
            raise TypeError(f"{gadget.name} takes ({', '.join(gadget.formals)})")
        self._at(at, f"call {gadget.name}({', '.join(num(a).text for a in args)})")

    @contextmanager
    def loop(self, low, high, *, every) -> Iterator[Num]:
        """Repeat the block for `low ≤ v < high`, one round every `every` nanoseconds."""
        with self._variable() as v:
            head = (
                f"for {num(low).within(TENSOR)} <= {v.text} < {num(high).within(TENSOR)} "
                f"every {num(every).text} ns"
            )
            with self._nested(head):
                yield v

    def resource(self, **bounds) -> None:
        """What the unit may use at most: `resource(qubits=18, runtime=36875)`."""
        super().resource(**{k: Num(f"{num(v).text} {BOUNDS.get(k)}") for k, v in bounds.items()})

    def _title(self, unit: Unit) -> str:
        return "program" if unit.kind == "program" else unit.name

    def _preamble(self) -> list[str]:
        return [self.machine.source().rstrip()]

    def _head(self, unit: Unit) -> str:
        bands = (
            f"[data: {unit.wires.text}, ancilla: {unit.extra['ancilla'].text}, "
            f"c: {unit.records.text}, syndrome: {unit.extra['syndrome'].text}]"
        )
        if unit.kind == "program":
            return f"program{bands}"
        duration = unit.extra["duration"].text
        return f"gadget {unit.name}{bands}({', '.join(unit.formals)}) spans {duration} ns"


def _length(band: Band) -> str:
    return (band.high - band.low).text


def _site(band: Band) -> str:
    """The band in this language's own form, whose upper end is included."""
    if not isinstance(band, Band):
        raise TypeError(f"{band!r} is not a register band; write data[0] or c[0:6]")
    if band.index is not None:
        return f"{band.sigil}[{band.index.text}]"
    return f"{band.sigil}[{band.low.text}:{(band.high - 1).text}]"
