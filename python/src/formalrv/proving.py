"""What a program does to a state, proved by Lean: the text behind `Lean.prove`.

The states are Python objects (`formalrv.dirac`).  Lean reads the `.prog` source itself, turns it
into a command of its Hoare logic and proves that the command means the same as the program
(`FormalRV/QParamSpec/Hoare/KetProgram.lean`).  The tactic `kets` then proves the triple.
"""

from __future__ import annotations

import ast
import math
import operator
import re
from collections.abc import Callable, Mapping, Sequence
from dataclasses import dataclass
from types import EllipsisType

from .dirac import State

# A state on the qubits when the records hold 0, or one state for every value of the records.
Claim = State | Mapping

KET_PROGRAM = """
open FormalRV.QParamSpec.Hoare FormalRV.Core

namespace Notebook

/-- The sizes. -/
abbrev point : VarEnv := [{point}]

/-- The circuit at these sizes, with its calls expanded. -/
abbrev circuit : Circ := elabAt gadgets [] {depth} point program

ket_program {name} : {wires} := circuit at point

/-- The state in which `{name}` ends, as Lean calculates it. -/
theorem {name}_calculated{symbols} :
    {{{{ {start} }}}} {name} {{{{ kets_after% ({start}) {name} }}}} := by
  kets
"""

CLAIM = """
/-- The program `{name}` takes the state at its start to the state at its end. -/
theorem {name}_correct{symbols} :
    {{{{ {start} }}}} {name} {{{{ {end} }}}} := by
  kets{via}

/-- The same about the program in the source language, by its own lowering. -/
theorem {name}_program{symbols} :
    Does (Circ.toBaseCom [] {wires} circuit point 0) ({start}) ({end}) :=
  .of {name}_is_program ({name}_correct{names})
"""


@dataclass(frozen=True)
class Statement:
    """The start, the end and the states between, for a program on given wires."""

    name: str
    qubits: int
    records: int
    start: State
    end: Claim | None = None
    steps: Sequence[Claim | EllipsisType | None] = ()

    def __post_init__(self) -> None:
        if not isinstance(self.start, State):
            raise TypeError("the start is one state, such as ket(0, 0)")
        for claim in (self.start, self.end, *self.steps):
            for _, state in self.kets(claim):
                if state.wires != self.qubits:
                    raise ValueError(
                        f"{self.name} has {self.qubits} qubit(s), and {state} has {state.wires}"
                    )

    def kets(self, claim: Claim | EllipsisType | None) -> list[tuple[str, State]]:
        """The states of a claim, each with the bits of the records."""
        if claim is None or claim is ...:
            return []
        if isinstance(claim, State):
            return [("0" * self.records, claim)]
        found = []
        for key, state in claim.items():
            bits = "".join(map(str, key if isinstance(key, tuple) else (key,)))
            if len(bits) != self.records or set(bits) - {"0", "1"}:
                raise ValueError(
                    f"{self.name} has {self.records} record(s); {key!r} does not give their bits"
                )
            if not isinstance(state, State):
                raise TypeError(f"{state!r} is not a state")
            found.append((bits, state))
        return found

    def lean(self, claim: Claim | EllipsisType | None) -> str:
        """The assertion in Lean."""
        kets = self.kets(claim)
        if not kets:
            return "_"
        return f"Ensemble [{', '.join(state.lean(bits) for bits, state in kets)}]"

    def text(self, claim: Claim | EllipsisType | None) -> str:
        """The assertion as a person reads it."""
        kets = sorted(self.kets(claim), key=lambda one: one[0])
        named = [
            f"c = {bits} : |ψ⟩ = {state}" if bits else f"|ψ⟩ = {state}" for bits, state in kets
        ]
        return " ;  ".join(named)

    def source(self, sizes: Mapping[str, int], depth: int) -> str:
        """The definitions and theorems, to stand after the program itself."""
        claims = (self.start, self.end, *self.steps)
        states = [state for claim in claims for _, state in self.kets(claim)]
        symbols = dict.fromkeys(name for state in states for name in state.symbols())
        names = "".join(f" «{name}»" for name in symbols)
        fields = {
            "name": self.name,
            "point": ", ".join(f'("{size}", {value})' for size, value in sizes.items()),
            "depth": depth,
            "wires": self.qubits + self.records,
            "symbols": f" ({names.strip()} : ℂ)" if names else "",
            "names": names,
            "start": self.lean(self.start),
        }
        text = KET_PROGRAM.format(**fields)
        if self.end is not None or self.steps:
            steps = [self.lean(step) for step in self.steps]
            via = f" via [{', '.join(steps)}]" if any(step != "_" for step in steps) else ""
            end = self.lean(self.end)
            if self.end is None:
                end = f"kets_after% ({fields['start']}) {self.name}"
            text += CLAIM.format(**fields, end=end, via=via)
        return text + "\nend Notebook\n"


def main_program(source: str, name: str, sizes: Mapping[str, int]) -> tuple[int, int]:
    """How many qubits and records the program `name` of a source has at these sizes."""
    named = "" if name == "program" else f" {re.escape(name)}"
    head = re.search(rf"(?m)^program{named}\[(.*)\]:", source)
    if head is None:
        raise ValueError(f"the source has no program {name}")
    fields = dict(re.findall(r"(\w+): (.*?)(?=, \w+: |$)", head[1]))
    return tuple(evaluate(fields.get(band, "0"), sizes) for band in "qc")  # type: ignore[return-value]


_SIGNS = {
    ast.Add: operator.add,
    ast.Sub: lambda a, b: max(0, a - b),  # the sizes are natural numbers
    ast.Mult: operator.mul,
    ast.FloorDiv: operator.floordiv,
    ast.Mod: operator.mod,
    ast.Pow: operator.pow,
}
_FUNCTIONS: dict[str, Callable[..., int]] = {
    "max": max,
    "min": min,
    "ilog2": lambda n: max(0, n.bit_length() - 1),
    "isqrt": math.isqrt,
}


def evaluate(text: str, sizes: Mapping[str, int]) -> int:
    """The value of a size of a program, such as `2*n + 1`."""

    def value(node: ast.expr) -> int:
        match node:
            case ast.Constant(value=int(number)):
                return number
            case ast.Name(id=name) if name in sizes:
                return sizes[name]
            case ast.BinOp(left=left, op=sign, right=right) if type(sign) in _SIGNS:
                return _SIGNS[type(sign)](value(left), value(right))
            case ast.Call(func=ast.Name(id=name), args=args) if name in _FUNCTIONS:
                return _FUNCTIONS[name](*map(value, args))
        raise ValueError(f"the size `{text}` has no value at the point {dict(sizes)}")

    return value(ast.parse(text.replace("^", "**"), mode="eval").body)
