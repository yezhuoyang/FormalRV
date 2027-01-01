"""What `Prog` and `Qppm` share: wires, definitions, placed calls and quantum specifications."""

from __future__ import annotations

from collections.abc import Callable, Iterator
from dataclasses import dataclass
from typing import Any

from .codes import Code
from .expr import TENSOR, Array, Assertion, Claim, Function, Ket, Num, Prop, num, prop
from .names import Names, check_name, declared
from .source import Specified, Unit, natural, opens_block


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


class Algorithm(Specified):
    """A program on logical qubits, with its definitions and its specifications."""

    def __init__(self) -> None:
        super().__init__()
        self.array = Names(Array, self._hidden)
        self.amp = Names(_amplitudes, self._hidden)
        self.chosen_code: Code | None = None
        self._defines: dict[str, list[str]] = {}

    def _declared(self) -> set[str]:
        return super()._declared().union(self.array, self.amp, self._defines)

    # The header of the file.

    def code(self, code: Code) -> None:
        """Choose the error-correcting code."""
        self.chosen_code = code

    def define(self, function: Callable) -> Function:
        """Declare a function for specifications: `define f(x, …) = e`."""
        name, formals, value = self._applied(function)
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

    def _applied(self, function: Callable) -> tuple[str, tuple[str, ...], Any]:
        """The name and parameters of a function, and its value at variables of those names."""
        name, formals = declared(function)
        outside, self._scope = self._scope, [*self._scope, *formals]
        try:
            return name, formals, function(*(Num(v) for v in formals))
        finally:
            self._scope = outside

    # Units.

    def wires(self, q, c=None) -> None:
        """Declare how many qubit wires and record slots the unit uses."""
        self._bands(**({"q": q} if c is None else {"q": q, "c": c}))

    def call(self, gadget: Unit, *args, at: Placement = IDENTITY) -> None:
        """Run a gadget, with its wires placed by the map `at`."""
        self._say(invocation(gadget, args, at))

    @opens_block
    def loop(self, low, high, *, headfirst: bool = False) -> Iterator[Num]:
        """Repeat the block for `low ≤ v < high`; the block receives `v`."""
        with self._counted(low, high, " headfirst" if headfirst else "") as v:
            yield v

    @opens_block
    def loop_down(self, high) -> Iterator[Num]:
        """Repeat the block for `v = high - 1, …, 0`; the block receives `v`."""
        end = natural(high).within(TENSOR)
        with self._variable() as v:
            with self._nested(f"for {end} > {v.text} {self.at_least} 0"):
                yield v

    # Specifications.

    def _is_complete(self, unit: Unit) -> None:
        if not any("requires " in line for line in unit.spec):
            raise SyntaxError(f"the specification of {unit.name} needs requires(...)")

    def forall(self, **bounds) -> Any:
        """Bind variables for the whole specification: `x, y = prog.forall(x=2**n, y=2**n)`."""
        if not bounds:
            raise TypeError("forall needs a variable, such as forall(x=2**n)")
        taken = self._declared().union(self._scope)
        for name in bounds:
            if check_name(name) in taken:
                raise NameError(f"`{name}` means something else already; rename this variable")
        self._claim(" ".join(f"∀ {v} < {num(b).within(TENSOR)} ." for v, b in bounds.items()))
        self._scope += [*bounds]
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

    # The source text.

    def _preamble(self) -> list[str]:
        header = super()._preamble()
        if self.chosen_code is not None:
            header.insert(0, f"code {self.chosen_code.family} d={self.chosen_code.distance}")
        for word, names in (("arrays", self.array), ("amps", self.amp)):
            if list(names):
                header.append(f"{word} {', '.join(names)}")
        return header + self._definitions()

    def _definitions(self) -> list[str]:
        return [line for lines in self._defines.values() for line in lines]


def _amplitudes(name: str) -> Function:
    return Function(name, 1)


def invocation(gadget: Unit, args: tuple, at: Placement) -> str:
    """A call as it is written: the gadget, its arguments and its placement."""
    if not isinstance(gadget, Unit) or gadget.kind != "gadget":
        raise TypeError(f"{repr(gadget).splitlines()[0]} is not a gadget")
    if not isinstance(at, Placement):
        raise TypeError("`at` is a placement: a map applied to its parameters, such as at=shift(3)")
    if len(args) != len(gadget.formals):
        raise TypeError(
            f"{gadget.name} takes ({', '.join(gadget.formals)}), got {len(args)} argument(s)"
        )
    return f"{gadget.name}({', '.join(natural(a).text for a in args)}) @ {at.text}"


def _value(value: Any) -> Num | Prop:
    return value if isinstance(value, Prop) else num(value)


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
