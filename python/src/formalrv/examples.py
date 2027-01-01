"""The Explorer's example programs, by name: `examples.bell_pair`.

`examples.bell_pair` in a notebook cell draws it, `examples.bell_pair.compile()` compiles it on its
own machine, and `examples.bell_pair.explore()` opens it in the Explorer.  `dir(examples)` lists the
names.
"""

from __future__ import annotations

import json
from collections.abc import Mapping
from typing import TYPE_CHECKING

from .codes import Code
from .compilation import Compilation, chosen_code, compile_text, inputs_of
from .document import Document
from .machine import machine_source
from .machines import PRESETS
from .web import source

if TYPE_CHECKING:
    from .explorer import Explorer

MACHINES = {name: machine for name, machine, _, _ in PRESETS}
RECORDS = {record["id"]: record for record in json.loads(source("/examples.json"))}


def machine_text(record: dict) -> str:
    """The machine of an example as text; a listing declares its own."""
    machine = MACHINES.get(record["machine"])
    return machine.source() if machine else ""


class Example(Document):
    """One example: a program with a machine and sizes that suit it."""

    def __init__(self, record: dict):
        super().__init__(record["layer"], record["text"])
        self.title: str = record["title"]
        self.about: str = record["about"]
        self.machine = MACHINES.get(record["machine"])
        self.inputs: str = record["inputs"]

    def compile(
        self, machine=None, *, code: Code | None = None, point: Mapping | None = None
    ) -> Compilation:
        """Compile the example, on its own machine and at its own sizes unless others are given."""
        chosen = machine or self.machine
        return compile_text(
            self.layer,
            self.source(),
            machine=machine_source(chosen) if chosen else "",
            inputs=self._inputs(point),
            **chosen_code(code),
        )

    def explore(self, machine=None, *, point: Mapping | None = None) -> Explorer:
        """Open the example in the live Explorer."""
        from .explorer import Explorer

        return Explorer(self, machine or self.machine, inputs=self._inputs(point))

    def _inputs(self, point: Mapping | None) -> str:
        return self.inputs if point is None else inputs_of(point)


def __getattr__(name: str) -> Example:
    if name not in RECORDS:
        raise AttributeError(f"no example is called {name}; dir(examples) lists them")
    return Example(RECORDS[name])


def __dir__() -> list[str]:
    return sorted(RECORDS)
