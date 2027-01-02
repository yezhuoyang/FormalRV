"""What the four languages share: units, blocks, loops, parameters and resource claims.

A `Source` records statements and writes them out.  A decorated Python function names a gadget or
a program, its parameters are the gadget's formals, and its body records statements in order.  The
calls only record: the compiler reads the resulting source and decides whether it is a program, so
Python holds no second copy of a language's rules.
"""

from __future__ import annotations

import contextlib
import inspect
import sys
from collections.abc import Callable, Iterator, Mapping
from contextlib import AbstractContextManager, contextmanager
from dataclasses import dataclass, field
from functools import wraps
from pathlib import Path
from types import FrameType
from typing import Any, ClassVar, ParamSpec, TypeVar, cast

from .document import Document
from .expr import TENSOR, Band, Num, num
from .names import Names, declared

INDENT = "  "
LOOP_NAMES = "ijkluvw"
Parameters = ParamSpec("Parameters")
Bound = TypeVar("Bound")


@dataclass(eq=False)
class Unit:
    """A gadget or a program: its name, formals, registers, statements and specification."""

    kind: str
    name: str
    formals: tuple[str, ...]
    bands: dict[str, Num] = field(default_factory=dict)  # the size of each register
    lines: list[str] = field(default_factory=list)
    places: list[str] = field(default_factory=list)  # where Python wrote each of the lines
    spec: list[str] = field(default_factory=list)
    extra: dict[str, Num] = field(default_factory=dict)
    origin: str = ""

    def __call__(self, *args) -> None:
        """A gadget runs where the program calls it."""
        listed = ", ".join([self.name, *map(str, args)])
        raise TypeError(f"{self.name} is a {self.kind} of the program: write prog.call({listed})")

    def sizes(self) -> str:
        """The registers as the first line of the unit declares them."""
        return ", ".join(f"{name}: {size.text}" for name, size in self.bands.items())


class Block(AbstractContextManager):
    """A block of the program, which `with` opens and closes."""

    def __init__(self, source: Source, name: str, opened: AbstractContextManager):
        self.source, self.name, self.opened = source, name, opened
        source.unopened = name

    def __enter__(self):
        self.source.unopened = None
        return self.opened.__enter__()

    def __exit__(self, *error):
        return self.opened.__exit__(*error)

    def __iter__(self):
        raise TypeError(
            f"{self.name}() opens a block of the program: write `with prog.{self.name}(…) as i:`, "
            "or `for i in range(…):` to write the statements out, one trip after the other"
        )


def opens_block(
    method: Callable[Parameters, Iterator[Bound]],
) -> Callable[Parameters, AbstractContextManager[Bound]]:
    """Make a generator method of a source one that opens a block of the program."""
    opened = contextmanager(method)

    @wraps(method)
    def write(
        *args: Parameters.args, **choices: Parameters.kwargs
    ) -> AbstractContextManager[Bound]:
        source = cast("Source", args[0])
        source.every_block_is_open()
        return Block(source, method.__name__, opened(*args, **choices))

    return write


class Source(Document):
    """One source file, built statement by statement."""

    elsewhere: ClassVar[Mapping[str, str]] = dict.fromkeys(
        ("for_", "range", "repeat", "while_"), "loop"
    )
    declares = "wires(q=...)"  # how a unit declares its registers
    at_most = "≤"
    at_least = "≥"
    division = "//"

    def __init__(self) -> None:
        self.param = Names(Num, self._hidden)
        self.units: dict[str, Unit] = {}
        self.unopened: str | None = None  # the block that was written without `with`
        self._unit: Unit | None = None
        self._block: list[str] | None = None
        self._depth = 0
        self._scope: list[str] = []  # the formals and the loop variables at this place

    def _hidden(self) -> list[str]:
        """The names that mean a formal or a loop variable here, and so no parameter."""
        return self._scope

    def _declared(self) -> set[str]:
        """The names of the whole file, which no loop variable may take."""
        return set(self.param)

    # Units.

    def gadget(self, function: Callable) -> Unit:
        """Record a gadget; the parameters of the function are its formals."""
        __tracebackhide__ = True  # a notebook shows the user's lines of a traceback, not these
        return self._record("gadget", function)

    def program(self, function: Callable) -> Unit:
        """Record a program, which has no formals."""
        __tracebackhide__ = True
        return self._record("program", function)

    def _record(self, kind: str, function: Callable) -> Unit:
        __tracebackhide__ = True
        if self._unit is not None:
            raise SyntaxError(f"{function.__name__} is written inside {self._unit.name}")
        name, formals = declared(function)
        if kind == "program" and formals:
            raise TypeError(f"program {name} takes no formals; use prog.param for its sizes")
        code = function.__code__
        unit = Unit(kind, name, formals)
        unit.origin = place_in_python(code.co_filename, code.co_firstlineno)
        self._unit, self._block, self._depth, self._scope = unit, unit.lines, 1, list(formals)
        try:
            function(*(Num(v) for v in formals))
            self.every_block_is_open()
        finally:
            self._unit = self._block = self.unopened = None
            self._scope = []
        if not unit.bands and self._needs_bands(unit):
            raise SyntaxError(f"{name} does not declare its bands; begin it with {self.declares}")
        if not unit.lines:
            raise SyntaxError(f"{name} has no statements")
        self.units[name] = unit
        return unit

    def _needs_bands(self, unit: Unit) -> bool:
        return True

    def _bands(self, **sizes: Any) -> Unit:
        """Declare the registers of the unit that is being written."""
        unit = self._unit
        if unit is None or self._block is None:
            raise SyntaxError(f"{self.declares} belongs inside a gadget or a program")
        if unit.bands:
            raise SyntaxError(f"{unit.name} has its {self.declares.partition('(')[0]} already")
        unit.bands = {name: natural(size) for name, size in sizes.items()}
        return unit

    def _say(self, text: str) -> list[str]:
        """Write a statement; returns the lines of the unit."""
        if self._block is None or self._unit is None:
            raise SyntaxError(f"`{text}` belongs inside a gadget or a program")
        self.every_block_is_open()
        self._block.append(INDENT * self._depth + text)
        self._unit.places.append(self._caller())
        return self._block

    def _caller(self) -> str:
        """Where the user wrote the statement: the first frame that is not part of this class."""
        frame: FrameType | None = sys._getframe(1)
        ours = (__file__, contextlib.__file__)
        while frame and (frame.f_locals.get("self") is self or frame.f_code.co_filename in ours):
            frame = frame.f_back
        return place_in_python(frame.f_code.co_filename, frame.f_lineno) if frame else ""

    def place_of(self, line: int) -> str | None:
        """The place in Python of a line of the source text, if a statement or a unit wrote it."""
        heads = {self._head(unit) + ":": unit for unit in self.units.values()}
        above = self.source().split("\n")[:line]
        for back, text in enumerate(reversed(above)):
            if unit := heads.get(text):
                places = [unit.origin, *unit.places]
                return f"{unit.name} ({places[back]})" if back < len(places) else None
        return None

    # Blocks.

    def every_block_is_open(self) -> None:
        """Refuse a block that was written without `with`: its statements would be lost."""
        if name := self.unopened:
            self.unopened = None
            raise SyntaxError(f"{name}() opens a block: write `with prog.{name}(…):`")

    @contextmanager
    def _nested(self, head: str) -> Iterator[None]:
        block = self._say(head + ":")
        start = len(block)
        self._depth += 1
        try:
            yield
        finally:
            self._depth -= 1
        if len(block) == start:
            raise SyntaxError(f"the block `{head}:` is empty")

    @contextmanager
    def _counted(self, low, high, tail: str = "") -> Iterator[Num]:
        """A loop for `low ≤ v < high`; the block receives `v`."""
        with self._variable() as v:
            first, end = natural(low).within(TENSOR), natural(high).within(TENSOR)
            with self._nested(f"for {first} {self.at_most} {v.text} < {end}{tail}"):
                yield v

    @contextmanager
    def _variable(self) -> Iterator[Num]:
        taken = self._declared().union(self._scope)
        name = next((n for n in LOOP_NAMES if n not in taken), None)
        if name is None:
            name = next(f"i{k}" for k in range(1, 1000) if f"i{k}" not in taken)
        self._scope.append(name)
        try:
            yield Num(name)
        finally:
            self._scope.pop()

    # The source text.

    def _preamble(self) -> list[str]:
        """The lines above the first unit."""
        return [f"params {', '.join(self.param)}"] if list(self.param) else []

    def source(self) -> str:
        """The source text."""
        header = self._preamble()
        blocks = ["\n".join(header)] if header else []
        for unit in self.units.values():
            blocks.append("\n".join([self._head(unit) + ":", *unit.lines]))
            if unit.spec:
                blocks.append("\n".join([f"spec {self._name_in_spec(unit)}:", *unit.spec]))
        return "\n\n".join(blocks).replace(" // ", f" {self.division} ") + "\n"

    def _name_in_spec(self, unit: Unit) -> str:
        """The name a specification uses for the unit."""
        return unit.name

    def _head(self, unit: Unit) -> str:
        """The first line of the unit, without its colon."""
        formals = f"({', '.join(unit.formals)})" if unit.kind == "gadget" else ""
        return f"{unit.kind} {unit.name}[{unit.sizes()}]{formals}"


class Specified(Source):
    """A source whose units have specifications."""

    resources: ClassVar[tuple[str, ...]]  # what a specification may bound

    def spec(self, unit: Unit) -> Callable[[Callable], Unit]:
        """Record the specification of `unit`.

        The parameters of the decorated function are formals of the unit, chosen by name.
        """

        if not isinstance(unit, Unit):
            raise TypeError(f"{unit!r} is not a gadget or a program; write the name of its `def`")

        def record(function: Callable) -> Unit:
            __tracebackhide__ = True
            wanted = list(inspect.signature(function).parameters)
            unknown = [v for v in wanted if v not in unit.formals]
            if unknown:
                raise TypeError(f"{unknown[0]} is not a formal of {unit.name}")
            unit.spec = []
            self._unit, self._block, self._scope = unit, None, list(unit.formals)
            try:
                function(*(Num(v) for v in wanted))
            finally:
                self._unit, self._scope = None, []
            self._is_complete(unit)
            return unit

        return record

    def _is_complete(self, unit: Unit) -> None:
        """Refuse a specification that lacks what the language asks for."""

    def _claim(self, text: str) -> None:
        if self._unit is None or self._block is not None:
            raise SyntaxError(f"`{text}` belongs inside a specification")
        self._unit.spec.append(INDENT + text)

    def resource(self, **counts) -> None:
        """The cost, by key: `resource(toffoli=2*n, clifford=0, …)`."""
        unknown = [k for k in counts if k not in self.resources]
        if unknown:
            known = ", ".join(self.resources)
            raise TypeError(f"{unknown[0]} is not a resource; choose from {known}")
        body = ", ".join(f"{k}: {num(v).within(TENSOR)}" for k, v in counts.items())
        self._claim(f"resource {{ {body} }}")


def place_in_python(file: str, line: int) -> str:
    """A line of a Python file or of a notebook cell, as an error message names it."""
    name = Path(file).name
    if "IPython" in sys.modules and (shell := sys.modules["IPython"].get_ipython()):
        if cell := shell.compile.format_code_name(file):
            name = " ".join(cell)
    return f"{name}, line {line}"


def natural(value: Any) -> Num:
    """`value` as a wire, a size or another number that counts from 0; `q[i]` is wire `i`."""
    if isinstance(value, Band):
        if value.sigil != "q" or value.index is None:
            raise TypeError(f"{value} is not a wire or a size; write a wire as 0 or q[0]")
        value = value.index
    number = num(value)
    if number.text.startswith("-"):
        raise ValueError(f"{number.text} is negative; wires, records and sizes count from 0")
    return number


def slot(place: Any, registers: tuple[str, ...] = ("c",)) -> str:
    """The text of one record slot."""
    if not isinstance(place, Band) or place.sigil not in registers or place.index is None:
        raise TypeError(f"{place!r} is not a record slot; write {registers[-1]}[0]")
    natural(place.index)
    return place.text
