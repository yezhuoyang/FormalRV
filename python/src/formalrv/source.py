"""What the four languages share: names, units, blocks, calls and specifications.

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
from typing import Any, ClassVar, ParamSpec, TypeVar

from .document import Document
from .expr import (
    TENSOR,
    Array,
    Assertion,
    Band,
    Claim,
    Function,
    Ket,
    Num,
    Prop,
    num,
    prop,
    variable_of,
)
from .names import Names, check_name, declared

INDENT = "  "
LOOP_NAMES = "ijkluvw"
Parameters = ParamSpec("Parameters")
Bound = TypeVar("Bound")


@dataclass(frozen=True)
class Code:
    """An error-correcting code family at one distance."""

    family: str
    distance: int


def surface(d: int) -> Code:
    """The rotated surface code of distance `d`."""
    if isinstance(d, bool) or not isinstance(d, int):
        raise TypeError(f"a distance is a whole number, not {d!r}")
    if d < 2:
        raise ValueError(f"the surface code has a distance of at least 2, not {d}")
    return Code("surface", d)


@dataclass(eq=False)
class Unit:
    """A gadget or a program: its name, formals, declared bands, statements and specification."""

    kind: str
    name: str
    formals: tuple[str, ...]
    wires: Num | None = None
    records: Num | None = None
    lines: list[str] = field(default_factory=list)
    places: list[str] = field(default_factory=list)  # where Python wrote each of the lines
    spec: list[str] = field(default_factory=list)
    extra: dict[str, Num] = field(default_factory=dict)
    origin: str = ""

    def __call__(self, *args) -> None:
        """A gadget runs where the program calls it."""
        listed = ", ".join([self.name, *map(str, args)])
        raise TypeError(f"{self.name} is a {self.kind} of the program: write prog.call({listed})")


@dataclass(frozen=True)
class Placement:
    """A wire map applied to its parameters, ready to stand after `@`.

    `declaration` is the line that declares the map where the language does not have it built in.
    """

    text: str
    declaration: str | None = None


# The two placements every program has: the wires of a call stay, or move up by an offset.
IDENTITY = Placement("id()", "map id()(i) = i")


def shift(offset) -> Placement:
    """The placement that moves every wire of a call up by `offset`."""
    return Placement(f"shift({natural(offset).text})", "map shift(base)(i) = base + i")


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
    def write(self, *args, **choices):
        self.every_block_is_open()
        return Block(self, method.__name__, opened(self, *args, **choices))

    return write


class Source(Document):
    """One source file, built statement by statement."""

    resources: tuple[str, ...]
    elsewhere: ClassVar[Mapping[str, str]] = {"for_": "loop", "repeat": "loop", "while_": "loop"}
    needs_requires = False
    at_most = "≤"
    at_least = "≥"
    division = "//"

    def __init__(self) -> None:
        self.param = Names(Num)
        self.array = Names(Array)
        self.amp = Names(lambda name: Function(name, 1))
        self.units: dict[str, Unit] = {}
        self._uses: list[Path] = []
        self.chosen_code: Code | None = None
        self._maps: dict[str, str] = {}
        self._defines: dict[str, list[str]] = {}
        self._unit: Unit | None = None
        self._block: list[str] | None = None
        self._depth = 0
        self._scope: list[str] = []
        self._branch: tuple[int, int] | None = None
        self.unopened: str | None = None  # the block that was written without `with`

    # The header of the file.

    def code(self, code: Code) -> None:
        """Choose the error-correcting code."""
        self.chosen_code = code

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
        name, formals, image = _apply(function)
        if callable(image):
            wire = variable_of(image)
            text = f"map {name}({', '.join(formals)})({wire}) = {num(image(Num(wire))).text}"
        else:
            entries = ", ".join(num(e).text for e in image)
            text = f"map {name}({', '.join(formals)}) = [{entries}]"
        self._maps[name] = text
        return Map(name, len(formals))

    def define(self, function: Callable) -> Function:
        """Declare a function for specifications: `define f(x, …) = e`."""
        name, formals, value = _apply(function)
        self._defines[name] = [f"define {name}({', '.join(formals)}) = {_value(value).text}"]
        return Function(name, len(formals))

    def define_recursive(self, base: Callable) -> Callable[[Callable], Function]:
        """Declare a function by recursion on its first argument.

        `base` gives the value at 0.  The decorated function gives the value at `k + 1`; its
        first parameter is the function itself:

            @prog.define_recursive(lambda x: 0)
            def ones(ones, k, x):
                return ones(k, x) + bit(x, k)
        """

        def declare(step: Callable) -> Function:
            name, (_, first, *rest) = declared(step)
            function = Function(name, 1 + len(rest))
            names = [Num(v) for v in rest]
            at_zero = _value(base(*names))
            at_next = _value(step(function, Num(first), *names))
            tail = "".join(f", {v}" for v in rest)
            self._defines[name] = [
                f"define {name}(0{tail}) = {at_zero.text}",
                f"define {name}({first}+1{tail}) = {at_next.text}",
            ]
            return function

        return declare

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
        origin = place_in_python(code.co_filename, code.co_firstlineno)
        unit = Unit(kind, name, formals, origin=origin)
        self._unit, self._block, self._depth, self._scope = unit, unit.lines, 1, list(formals)
        try:
            function(*(Num(v) for v in formals))
            self.every_block_is_open()
        finally:
            self._unit = self._block = self._branch = self.unopened = None
        if unit.wires is None and self._needs_wires(unit):
            raise SyntaxError(f"{name} does not declare its bands; begin it with wires(q=...)")
        if not unit.lines:
            raise SyntaxError(f"{name} has no statements")
        self.units[name] = unit
        return unit

    def _needs_wires(self, unit: Unit) -> bool:
        return True

    def wires(self, q, c=None) -> None:
        """Declare how many qubit wires and record slots the unit uses."""
        unit = self._unit
        if unit is None:
            raise SyntaxError("wires() belongs inside a gadget or a program")
        if unit.wires is not None:
            raise SyntaxError(f"{unit.name} has its wires already")
        unit.wires = natural(q)
        unit.records = None if c is None else natural(c)

    def _say(self, text: str) -> None:
        if self._block is None or self._unit is None:
            raise SyntaxError(f"`{text}` belongs inside a gadget or a program")
        self.every_block_is_open()
        self._branch = None
        self._block.append(INDENT * self._depth + text)
        self._unit.places.append(self._caller())

    def _caller(self) -> str:
        """Where the user wrote the statement: the first frame that is not part of this class."""
        frame, ours = sys._getframe(1), (__file__, contextlib.__file__)
        while frame.f_locals.get("self") is self or frame.f_code.co_filename in ours:
            frame = frame.f_back
        return place_in_python(frame.f_code.co_filename, frame.f_lineno)

    def place_of(self, line: int) -> str | None:
        """The place in Python of a line of the source text, if a statement or a unit wrote it."""
        heads = {self._head(unit) + ":": unit for unit in self.units.values()}
        above = self.source().split("\n")[:line]
        for back, text in enumerate(reversed(above)):
            if unit := heads.get(text):
                places = [unit.origin, *unit.places]
                return f"{unit.name} ({places[back]})" if back < len(places) else None
        return None

    # Calls.

    def call(self, gadget: Unit, *args, at: Placement = IDENTITY) -> None:
        """Run a gadget, with its wires placed by the map `at`."""
        self._say(invocation(gadget, args, at))

    # Blocks.

    def every_block_is_open(self) -> None:
        """Refuse a block that was written without `with`: its statements would be lost."""
        if name := self.unopened:
            self.unopened = None
            raise SyntaxError(f"{name}() opens a block: write `with prog.{name}(…):`")

    @contextmanager
    def _nested(self, head: str) -> Iterator[None]:
        self._say(head + ":")
        block, start = self._block, len(self._block)
        self._depth += 1
        try:
            yield
        finally:
            self._depth -= 1
        if len(block) == start:
            raise SyntaxError(f"the block `{head}:` is empty")
        self._branch = None

    @opens_block
    def loop(self, low, high, *, headfirst: bool = False) -> Iterator[Num]:
        """Repeat the block for `low ≤ v < high`; the block receives `v`."""
        with self._variable() as v:
            tail = " headfirst" if headfirst else ""
            first, end = natural(low).within(TENSOR), natural(high).within(TENSOR)
            head = f"for {first} {self.at_most} {v.text} < {end}{tail}"
            with self._nested(head):
                yield v

    @opens_block
    def loop_down(self, high) -> Iterator[Num]:
        """Repeat the block for `v = high - 1, …, 0`; the block receives `v`."""
        end = natural(high).within(TENSOR)
        with self._variable() as v:
            with self._nested(f"for {end} > {v.text} {self.at_least} 0"):
                yield v

    @contextmanager
    def _variable(self) -> Iterator[Num]:
        taken = {*self._scope, *self.param, *self.array}
        name = next((n for n in LOOP_NAMES if n not in taken), None)
        if name is None:
            name = next(f"i{k}" for k in range(1, 1000) if f"i{k}" not in taken)
        self._scope.append(name)
        try:
            yield Num(name)
        finally:
            self._scope.pop()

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
        v = variable_of(term)
        record, mask = term(Num(v))
        guard = f"⊕ {v} < {num(bound).within(TENSOR)} . ({slot(record)} ∧ {prop(mask).text})"
        with self._nested(f"when {guard}"):
            yield

    @opens_block
    def if_(self, condition: Prop) -> Iterator[None]:
        """Keep the block where `condition`, known at compile time, holds."""
        with self._nested(f"if {prop(condition).text}"):
            yield
        self._branch = (id(self._block), self._depth)

    @opens_block
    def else_(self) -> Iterator[None]:
        """Keep the block where the condition of the preceding `if_` fails."""
        if self._branch != (id(self._block), self._depth):
            raise SyntaxError("else_() must directly follow the block of an if_()")
        with self._nested("else"):
            yield

    # Specifications.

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
            self._unit, self._block = unit, None
            try:
                function(*(Num(v) for v in wanted))
            finally:
                self._unit = None
            if self.needs_requires and not any("requires " in line for line in unit.spec):
                raise SyntaxError(f"the specification of {unit.name} needs requires(...)")
            return unit

        return record

    def _claim(self, text: str) -> None:
        if self._unit is None or self._block is not None:
            raise SyntaxError(f"`{text}` belongs inside a specification")
        self._unit.spec.append(INDENT + text)

    def forall(self, **bounds) -> Any:
        """Bind variables for the whole specification: `x, y = prog.forall(x=2**n, y=2**n)`."""
        if not bounds:
            raise TypeError("forall needs a variable, such as forall(x=2**n)")
        self._claim(
            " ".join(f"∀ {check_name(v)} < {num(b).within(TENSOR)} ." for v, b in bounds.items())
        )
        variables = tuple(Num(v) for v in bounds)
        return variables[0] if len(variables) == 1 else variables

    def requires(self, *conditions: Prop) -> None:
        """What the parameters and earlier records must satisfy."""
        self._claim("requires " + _conjunction(conditions))

    def assumes(self, state: Ket | Assertion) -> None:
        """The quantum state before the unit."""
        self._claim("assumes " + _assertion(state))

    def ensures(self, state: Ket | Assertion, *, within=None) -> None:
        """The quantum state after the unit, up to an error of `within` in trace norm."""
        budget = "" if within is None else f" within ||.|| <= {num(within).text}"
        self._claim("ensures " + _assertion(state) + budget)

    def given(self, record: Prop) -> None:
        """Restrict the exact `ensures` just written to the outcomes with this record."""
        claims = self._unit.spec if self._unit is not None and self._unit.spec else [""]
        last = claims[-1].strip()
        if not last.startswith("ensures ") or " within ||.|| " in last:
            raise SyntaxError("given() directly follows an ensures() without an error budget")
        self._claim("given " + prop(record).text)

    def outcomes(self, *claims: Claim) -> None:
        """What the measurement outcomes satisfy, such as `pr(c[0] == 0) >= 1/2`."""
        for claim in claims:
            if not isinstance(claim, Claim):
                raise TypeError(f"{claim!r} is not an outcome claim; compare pr(event) to a number")
        self._claim("outcomes " + (_conjunction(claims) if claims else "none"))

    def resource(self, **counts) -> None:
        """The cost, by key: `resource(toffoli=2*n, clifford=0, …)`."""
        unknown = [k for k in counts if k not in self.resources]
        if unknown:
            known = ", ".join(self.resources)
            raise TypeError(f"{unknown[0]} is not a resource; choose from {known}")
        body = ", ".join(f"{k}: {num(v).within(TENSOR)}" for k, v in counts.items())
        self._claim(f"resource {{ {body} }}")

    # The source text.

    def _preamble(self) -> list[str]:
        """The lines above the first unit."""
        header = [f"use {path.as_posix()}" for path in self._uses]
        if self.chosen_code is not None:
            header.append(f"code {self.chosen_code.family} d={self.chosen_code.distance}")
        for word, names in (("params", self.param), ("arrays", self.array), ("amps", self.amp)):
            if list(names):
                header.append(f"{word} {', '.join(names)}")
        header.extend(self._maps.values())
        header.extend(line for lines in self._defines.values() for line in lines)
        return header

    def source(self) -> str:
        """The source text."""
        header = self._preamble()
        blocks = ["\n".join(header)] if header else []
        for unit in self.units.values():
            blocks.append("\n".join([self._head(unit) + ":", *unit.lines]))
            if unit.spec:
                blocks.append("\n".join([f"spec {self._title(unit)}:", *unit.spec]))
        return "\n\n".join(blocks).replace(" // ", f" {self.division} ") + "\n"

    def _title(self, unit: Unit) -> str:
        """The name a specification uses for the unit."""
        return unit.name

    def _head(self, unit: Unit) -> str:
        """The first line of the unit, without its colon."""
        bands = f"q: {unit.wires.text}"
        if unit.records is not None:
            bands += f", c: {unit.records.text}"
        formals = f"({', '.join(unit.formals)})" if unit.kind == "gadget" else ""
        return f"{unit.kind} {unit.name}[{bands}]{formals}"


def place_in_python(file: str, line: int) -> str:
    """A line of a Python file or of a notebook cell, as an error message names it."""
    name = Path(file).name
    if "IPython" in sys.modules and (shell := sys.modules["IPython"].get_ipython()):
        if cell := shell.compile.format_code_name(file):
            name = " ".join(cell)
    return f"{name}, line {line}"


def _apply(function: Callable) -> tuple[str, tuple[str, ...], Any]:
    """The name and parameters of a function, and its value at variables of those names."""
    name, formals = declared(function)
    return name, formals, function(*(Num(v) for v in formals))


def _value(value: Any) -> Num | Prop:
    return value if isinstance(value, Prop) else num(value)


def natural(value: Any) -> Num:
    """`value` as a wire, a size or another number that counts from 0."""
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


def invocation(gadget: Unit, args: tuple, at: Placement) -> str:
    """A call as it is written: the gadget, its arguments and its placement."""
    if not isinstance(gadget, Unit) or gadget.kind != "gadget":
        raise TypeError(f"{gadget!r} is not a gadget")
    if not isinstance(at, Placement):
        raise TypeError("`at` is a placement: a map applied to its parameters, such as at=shift(3)")
    if len(args) != len(gadget.formals):
        raise TypeError(
            f"{gadget.name} takes ({', '.join(gadget.formals)}), got {len(args)} argument(s)"
        )
    return f"{gadget.name}({', '.join(natural(a).text for a in args)}) @ {at.text}"


def _conjunction(parts: tuple) -> str:
    if not parts:
        raise TypeError("write at least one condition")
    result = prop(parts[-1])
    for part in reversed(parts[:-1]):
        result = prop(part) & result
    return result.text


def _assertion(state: Any) -> str:
    if not isinstance(state, (Ket, Assertion)):
        raise TypeError(f"{state!r} is not a quantum state; write ket(value, q[0:n])")
    return f"{{{{ {state.text} }}}}"
