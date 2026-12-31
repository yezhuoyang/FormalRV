"""The program of a triple, written in the language `.prog`, so that it can be drawn.

The commands come from the theorem itself, and every command knows its lines.  That is how a step of
a proof and a gate of the drawing find each other.
"""

from __future__ import annotations

import re
from collections.abc import Iterator, Mapping
from contextlib import contextmanager

from .notation import write

_CORE = "FormalRV.Core."
_LIBRARY = "FormalRV."
_GATES = {"CNOT": "CX"}
_HEAD = 2  # the lines before the first command


class Listing:
    """Collects the lines of a program while a proof is walked."""

    def __init__(self, data: Mapping):
        command = data["judgment"].get("args", [{}] * 3)[1]
        named = command["const"] if "const" in command and not command["args"] else data["name"]
        self._name = named.rpartition(".")[2]
        self._variables = [one["name"] for one in data["given"] if not one["hypothesis"]]
        self._dim = _dimension(data)
        self._body: list[str] = []
        self._depth = 1
        self._records = 0

    @property
    def position(self) -> int:
        """The number of the next line."""
        return _HEAD + len(self._body) + 1

    @property
    def text(self) -> str:
        """The whole program."""
        records = f", c: {self._records}" if self._records else ""
        sizes = [v for v in self._variables if re.search(rf"\b{re.escape(v)}\b", self._numbers())]
        head = "params " + ", ".join(sizes) if sizes else ""
        name = re.sub(r"\W", "_", self._name)
        return "\n".join([head, f"program {name}[q: {self._dim}{records}]:", *self._body]) + "\n"

    def _numbers(self) -> str:
        return " ".join([self._dim, *self._body])

    def _say(self, text: str) -> int:
        self._body.append("  " * self._depth + text)
        return self.position - 1

    @contextmanager
    def block(self, outcome: int | None = None) -> Iterator[None]:
        """The lines inside a loop or a branch."""
        self._depth += 1
        try:
            yield
        finally:
            self._depth -= 1

    def measure(self, wire: dict) -> tuple[int, int]:
        """A measurement, and the head of what runs on outcome 1."""
        first = self._say(f"measure {_expression(wire)} ↦ c[{self._records}]")
        last = self._say(f"when c[{self._records}]:")
        self._records += 1
        return first, last

    def otherwise(self, command: dict) -> tuple[int, int] | None:
        """The head of what runs on outcome 0; nothing when that is `skip`."""
        if command.get("const") == _CORE + "Com.cskip":
            return None
        line = self._say(f"when ¬ c[{self._records - 1}]:")
        return line, line

    def record(self, wire: dict, record: dict) -> tuple[int, int]:
        """A measurement into a record."""
        line = self._say(f"measure {_expression(wire)} ↦ c[{_expression(record)}]")
        self._records = max(self._records, record.get("num", 0) + 1)
        return line, line

    def when(self, record: dict) -> tuple[int, int]:
        """The head of what runs when a record holds 1."""
        line = self._say(f"when c[{_expression(record)}]:")
        return line, line

    def loop(self, name: str, bound: dict) -> tuple[int, int]:
        """The head of a counted loop."""
        line = self._say(f"for 0 ≤ {name} < {_expression(bound)}:")
        return line, line

    def command(self, command: dict) -> tuple[int, int] | None:
        """All lines of a command that the proof takes in one step."""
        first = self.position
        self._write(command)
        return (first, self.position - 1) if self.position > first else None

    def _write(self, term: dict) -> None:
        name, args = term.get("const", ""), term.get("args", [])
        match name.removeprefix(_CORE).removeprefix(_LIBRARY), args:
            case "Com.cskip", _:
                return
            case "Com.embedU", [circuit]:
                self._write(circuit)
            case (("Com.useq" | "UCom.seq" | "UCom.useq"), [one, two]):
                self._write(one)
                self._write(two)
            case "Com.meas", [wire, one, zero]:
                self.measure(wire)
                with self.block():
                    self._write(one)
                if self.otherwise(zero):
                    with self.block():
                        self._write(zero)
            case "QParamSpec.Hoare.measureInto", [wire, record]:
                self.record(wire, record)
            case "QParamSpec.Hoare.onRecord", [record, body]:
                self.when(record)
                with self.block():
                    self._write(body)
            case "QParamSpec.Hoare.phase", [wire, {"num": 0}]:
                self._say(f"Z({_expression(wire)})")
            case "QParamSpec.Hoare.phase", [wire, turn]:
                self._say(f"Rz({_expression(wire)}, {_expression(turn)})")
            case "QParamSpec.Hoare.cphase", [control, wire, {"num": 0}]:
                self._say(f"CZ({_expression(control)}, {_expression(wire)})")
            case "QParamSpec.Hoare.cphase", [control, wire, turn]:
                self._say(f"ctrl {_expression(control)}:")
                self._say(f"  Rz({_expression(wire)}, {_expression(turn)})")
            case "List.foldl", [{"body": {"fun": count, "body": body}}, _, items] if _is_loop(
                items
            ):
                self.loop(count, items["args"][0])
                with self.block():
                    self._write(body["args"][1])
            case _:
                short = name.rpartition(".")[2] or str(write(term))
                shown = ", ".join(_expression(arg) for arg in args if _is_number(arg))
                self._say(f"{_GATES.get(short, short)}({shown})")


def _is_loop(items: dict) -> bool:
    return items.get("const") == "List.range"


def _is_number(term: dict) -> bool:
    """Whether an operand can stand in a program: functions and lists cannot."""
    return "fun" not in term and "List" not in str(term.get("const", ""))


def _expression(term: dict) -> str:
    text = str(write(term)).replace("∸", "-").replace("−", "-").replace("·", "*")
    return text.replace("⌊", "(").replace("⌋", ")")


def _dimension(data: Mapping) -> str:
    """The number of wires: an argument of the kets, or the variable `dim`."""

    def find(term) -> str | None:
        if isinstance(term, list):
            return next((found for one in term if (found := find(one))), None)
        if isinstance(term, dict):
            if term.get("const", "").endswith("Hoare.kets"):
                *_, qubits = term["args"]
                return _expression(qubits if len(term["args"]) > 3 else term["args"][0])
            return next((found for one in term.values() if (found := find(one))), None)
        return None

    return find(data["judgment"]) or "dim"
