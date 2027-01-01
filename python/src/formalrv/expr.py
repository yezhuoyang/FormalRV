"""Arithmetic, logic and quantum states, written with Python operators.

An expression is a value of one of four sorts: a number (`Num`), a proposition (`Prop`), a
quantum state (`Ket`) or a register band (`Band`).  Each one knows its source text and how
tightly its outermost operator binds, so parentheses appear only where the grammar needs them.
"""

from __future__ import annotations

import inspect
import re
from collections.abc import Callable, Iterable
from fractions import Fraction
from numbers import Integral
from typing import Any

# Binding strength of the outermost operator, tightest first (GRAMMAR.md, section 3).
ATOM, POWER, NEGATE, TIMES, PLUS, SHIFT, XOR, TENSOR = 1, 2, 3, 4, 5, 6, 7, 8
COMPARE, NOT, AND, OR, IMPLIES, IFF, BINDER = 9, 10, 11, 12, 13, 14, 15


# Names that mean a register or a keyword in the languages.
RESERVED = frozenset("q c t ctrl dim".split())

# Arithmetic on two literals is carried out, so that `data[0:6]` can print its last wire.
FOLDED = {" + ": int.__add__, " - ": int.__sub__, "*": int.__mul__}


class Term:
    """A piece of source text together with the strength of its outermost operator."""

    __slots__ = ("text", "level")

    def __init__(self, text: str, level: int = ATOM):
        self.text = text
        self.level = level

    def within(self, level: int) -> str:
        """The text as an operand of an operator that accepts operands up to `level`."""
        return self.text if self.level <= level else f"({self.text})"

    def __repr__(self) -> str:
        return self.text

    def __bool__(self) -> bool:
        raise TypeError(
            f"`{self.text}` is symbolic and has no truth value in Python; combine propositions "
            "with & | ~, write a two-sided bound as (a <= x) & (x < b), use max_() and min_() for "
            "max() and min(), and branch with a block: `with prog.if_(n > 2):` on a size, "
            "`with prog.when(c[0]):` on a record"
        )

    __hash__ = object.__hash__


class Num(Term):
    """A number: a literal, a name, or arithmetic on them."""

    __slots__ = ()

    def _infix(self, op: str, other: Any, level: int, *, swap: bool = False) -> Num:
        left, right = (num(other), self) if swap else (self, num(other))
        if left.text.isdigit() and right.text.isdigit() and op in FOLDED:
            return num(FOLDED[op](int(left.text), int(right.text)))
        return Num(f"{left.within(level)}{op}{right.within(level - 1)}", level)

    def __add__(self, other):
        return self._infix(" + ", other, PLUS)

    def __radd__(self, other):
        return self._infix(" + ", other, PLUS, swap=True)

    def __sub__(self, other):
        return self._infix(" - ", other, PLUS)

    def __rsub__(self, other):
        return self._infix(" - ", other, PLUS, swap=True)

    def __mul__(self, other):
        if isinstance(other, Ket):
            return NotImplemented
        return self._infix("*", other, TIMES)

    def __rmul__(self, other):
        return self._infix("*", other, TIMES, swap=True)

    def __truediv__(self, other):
        return self._infix(" / ", other, TIMES)

    def __rtruediv__(self, other):
        return self._infix(" / ", other, TIMES, swap=True)

    def __floordiv__(self, other):
        return self._infix(" // ", other, TIMES)

    def __rfloordiv__(self, other):
        return self._infix(" // ", other, TIMES, swap=True)

    def __mod__(self, other):
        return self._infix(" % ", other, TIMES)

    def __rmod__(self, other):
        return self._infix(" % ", other, TIMES, swap=True)

    def __rshift__(self, other):
        return self._infix(" >> ", other, SHIFT)

    def __rrshift__(self, other):
        return self._infix(" >> ", other, SHIFT, swap=True)

    def __lshift__(self, other):
        power = 2 ** num(other)
        return power if self.text == "1" else self * power

    def __rlshift__(self, other):
        return num(other) << self

    def __and__(self, other):
        """The low bits of a number, for a mask of ones: `x & 1` is `x % 2`."""
        if isinstance(other, bool | Prop):
            raise TypeError(
                "`&` binds tighter than == and < in Python: put parentheses around each side, "
                "such as (x & 1) == 1 and (a < b) & (b < n)"
            )
        mask = num(other).text
        if mask.isdigit() and int(mask) & (int(mask) + 1) == 0:
            return self % (int(mask) + 1)
        raise TypeError(
            f"`&` joins conditions, such as (a < b) & (b < n), or takes the low bits of a number, "
            f"such as x & 1, and not `{self.text} & {mask}`; bit k of x is (x >> k) % 2"
        )

    def __rand__(self, other):
        return self & other

    def __index__(self) -> int:
        """The value of a numeral; a name has none in Python."""
        if self.text.isdigit():
            return int(self.text)
        raise TypeError(
            f"`{self.text}` has no value in Python, it gets one at the compile: write "
            f"`with prog.loop(0, {self.text}) as i:` for a range, and compute with functions of "
            "formalrv"
        )

    def __xor__(self, other):
        return self._infix(" ⊕ ", other, XOR)

    def __rxor__(self, other):
        return self._infix(" ⊕ ", other, XOR, swap=True)

    def __pow__(self, other):
        return Num(f"{self.within(ATOM)}^{num(other).within(POWER)}", POWER)

    def __rpow__(self, other):
        return num(other) ** self

    def __neg__(self):
        return Num(f"-{self.within(POWER)}", NEGATE)

    def _compare(self, op: str, other: Any) -> Prop:
        return Prop(f"{self.within(TENSOR)} {op} {num(other).within(TENSOR)}", COMPARE)

    def __eq__(self, other):
        return self._compare("=", other)

    def __ne__(self, other):
        return self._compare("≠", other)

    def __lt__(self, other):
        return self._compare("<", other)

    def __le__(self, other):
        return self._compare("≤", other)

    # Python evaluates `0 < n` as `n > 0`, so both are written the first way.
    def __gt__(self, other):
        return num(other) < self

    def __ge__(self, other):
        return num(other) <= self

    __hash__ = object.__hash__


class Prop(Term):
    """A proposition: a comparison, or `&`, `|`, `~` of propositions."""

    __slots__ = ()

    def __and__(self, other):
        return Prop(f"{self.within(NOT)} ∧ {prop(other).within(AND)}", AND)

    def __rand__(self, other):
        return prop(other) & self

    def __or__(self, other):
        return Prop(f"{self.within(AND)} ∨ {prop(other).within(OR)}", OR)

    def __invert__(self):
        return Prop(f"¬ {self.within(NOT)}", NOT)


class Array(Term):
    """An array parameter; `T[e]` is the entry at `e`."""

    __slots__ = ()

    def __getitem__(self, index) -> Num:
        return Num(f"{self.text}[{num(index).text}]")


class Function(Term):
    """A name that is applied to numbers: a definition or an amplitude family."""

    __slots__ = ("arity",)

    def __init__(self, name: str, arity: int):
        super().__init__(name)
        self.arity = arity

    def __call__(self, *args) -> Num:
        """The value at `args`."""
        if len(args) != self.arity:
            raise TypeError(f"{self.text} takes {self.arity} argument(s), got {len(args)}")
        return call(self.text, *args)


class Band(Num):
    """Wires or record slots: one, a range `lo:hi`, or a strided range `lo:hi:step`.

    A band of record slots is also the number it holds, with the first slot as the lowest bit.
    """

    __slots__ = ("sigil", "index", "low", "high")

    def __init__(self, sigil: str, index):
        self.sigil = sigil
        if isinstance(index, slice):
            if index.stop is None:
                raise TypeError(f"{sigil}[lo:hi] needs its upper end")
            self.low, self.high = num(0 if index.start is None else index.start), num(index.stop)
            text = f"{self.low.text}, {self.high.text}"
            if index.step is not None:
                text += f" : {num(index.step).text}"
            super().__init__(f"{sigil}[{text})")
            self.index = None
        else:
            self.index = self.low = num(index)
            self.high = self.index + 1
            super().__init__(f"{sigil}[{self.index.text}]")


class Register:
    """A register of qubits (`q`, `anc`, `data`, `ancilla`) or records (`c`, `m`, `syndrome`)."""

    def __init__(self, sigil: str):
        self._sigil = sigil

    def __getitem__(self, index) -> Band:
        return Band(self._sigil, index)

    def __repr__(self) -> str:
        return self._sigil


class Ket(Term):
    """A quantum state on named wires.

    `*` between two states on disjoint wires is their tensor product, a number times a state
    scales it, and `+` superposes.
    """

    __slots__ = ()

    def __mul__(self, other):
        if not isinstance(other, Ket):
            raise TypeError("write the coefficient of a state on its left: 2 * ket(...)")
        return Ket(f"{self.within(TENSOR)} ⊗ {other.within(TIMES)}", TENSOR)

    def __truediv__(self, scale):
        return (1 / num(scale)) * self

    def __rmul__(self, other):
        return Ket(f"{num(other).within(TIMES)} * {self.within(NEGATE)}", TIMES)

    def __add__(self, other):
        if not isinstance(other, Ket):
            raise TypeError("a state can only be added to a state")
        return Ket(f"{self.within(PLUS)} + {other.within(TIMES)}", PLUS)

    def __and__(self, other):
        return Assertion(f"{self.text} ∧ {prop(other).text}")


class Assertion(Term):
    """A state together with an equation about the records."""

    __slots__ = ()

    def __and__(self, other):
        return Assertion(f"{self.text} ∧ {prop(other).text}")


# Conversions from Python values.


def num(value: Any) -> Num:
    """`value` as a number of the language."""
    if isinstance(value, Num):
        return value
    if isinstance(value, bool):
        raise TypeError("True and False are not numbers of the language; write 1 or 0")
    if isinstance(value, Integral):  # also those of numpy
        value = int(value)
        return Num(str(value)) if value >= 0 else -Num(str(-value))
    if isinstance(value, Fraction):
        return num(value.numerator) / num(value.denominator)
    if isinstance(value, float):
        if value.is_integer():
            raise TypeError(f"{value} is a float, which Python rounds; write {int(value)}")
        raise TypeError(f"{value} is not exact; write a quotient such as num(1) / 1000")
    if isinstance(value, str):
        raise TypeError(
            f"{value!r} is a Python string; use the object that stands for the name, such as "
            "prog.param.n"
        )
    raise TypeError(f"{value!r} is not a number of the language")


def prop(value: Any) -> Prop:
    """`value` as a proposition of the language."""
    if isinstance(value, Prop):
        return value
    raise TypeError(f"{value!r} is not a proposition; write a comparison such as a < b")


def call(name: str, *args) -> Num:
    """`name(args…)`."""
    return Num(f"{name}({', '.join(num(a).text for a in args)})")


# Functions of the numeric tower.  `sqrt` and `log2` are real, `isqrt` and `ilog2` are integers.


def max_(*args) -> Num:
    """The largest argument."""
    return _fold("max", args)


def min_(*args) -> Num:
    """The smallest argument."""
    return _fold("min", args)


def _fold(name: str, args: Iterable) -> Num:
    values = [num(a) for a in args]
    if not values:
        raise TypeError(f"{name} needs at least one argument")
    result = values.pop()
    while values:
        result = call(name, values.pop(), result)
    return result


def _leaf(name: str, doc: str) -> Callable[[Any], Num]:
    def apply(x) -> Num:
        return Num(f"{name} {num(x).within(ATOM)}", NEGATE)

    apply.__name__ = apply.__qualname__ = name
    apply.__doc__ = doc
    return apply


sqrt = _leaf("sqrt", "The real square root.")
log2 = _leaf("log2", "The real logarithm to base 2.")
exp = _leaf("exp", "The real exponential.")
sin = _leaf("sin", "The sine.")
cos = _leaf("cos", "The cosine.")
isqrt = _leaf("isqrt", "The integer square root, rounded down.")
ilog2 = _leaf("ilog2", "The integer logarithm to base 2, rounded down.")
floor = _leaf("floor", "The largest integer not above the argument.")
pi = Num("pi")
iota = Num("ι")
dim = Num("dim")


def omega(k, n) -> Num:
    """The root of unity `exp(2πi·k/n)`."""
    return call("ω", k, n)


def ite(condition, then, otherwise) -> Num:
    """The number `then` where `condition` holds, and `otherwise` elsewhere."""
    return Num(
        f"if {prop(condition).text} then {num(then).text} else {num(otherwise).text}", BINDER
    )


def implies(a, b) -> Prop:
    """`a → b`."""
    return Prop(f"{prop(a).within(OR)} → {prop(b).within(IMPLIES)}", IMPLIES)


def iff(a, b) -> Prop:
    """`a ↔ b`."""
    return Prop(f"{prop(a).within(IMPLIES)} ↔ {prop(b).within(IMPLIES)}", IFF)


# Bounded binders.  The bound variable is the parameter of the function.


def bind(body: Callable, *outside: Any) -> tuple[str, Any]:
    """The variable of a binder, and the value of `body` at it.

    The variable has the name of the parameter of `body`.  It gets a number behind it where `body`,
    or one of the values `outside`, holds another variable with that name: a loop `as row` may be
    written with the variable `i`, and `lambda i: 4*row + i` then holds two of them.
    """
    names = list(inspect.signature(body).parameters)
    if len(names) != 1:
        raise TypeError("a binder takes a function of one variable, such as lambda i: ...")
    [name] = names
    others = set(_names_in(body(Num("•"))) + _names_in(outside)) | RESERVED
    fresh = [name, *(f"{name}{k}" for k in range(1, len(others) + 1))]
    variable = next(one for one in fresh if one not in others)
    return variable, body(Num(variable))


def _names_in(value: Any) -> list[str]:
    if isinstance(value, tuple):
        return [name for one in value for name in _names_in(one)]
    return re.findall(r"[^\W\d]\w*", getattr(value, "text", ""))


def total(bound, body: Callable):
    """The sum of `body(v)` over `v < bound`, of numbers or of states."""
    name, value = bind(body, num(bound))
    if not isinstance(value, Ket):
        value = num(value)
    sort = Ket if isinstance(value, Ket) else Num
    return sort(f"Σ {name} < {num(bound).within(TENSOR)} . {value.text}", BINDER)


def product(bound, body: Callable):
    """The product of `body(v)` over `v < bound`; of states, their tensor product."""
    name, value = bind(body, num(bound))
    if isinstance(value, Ket):
        return Ket(f"⊗ {name} < {num(bound).within(TENSOR)} . {value.text}", BINDER)
    return Num(f"Π {name} < {num(bound).within(TENSOR)} . {num(value).text}", BINDER)


def every(bound, body: Callable) -> Prop:
    """`body(v)` for every `v < bound`."""
    return _quantifier("∀", bound, body)


def some(bound, body: Callable) -> Prop:
    """`body(v)` for some `v < bound`."""
    return _quantifier("∃", bound, body)


def _quantifier(symbol: str, bound, body: Callable) -> Prop:
    name, value = bind(body, num(bound))
    return Prop(f"{symbol} {name} < {num(bound).within(TENSOR)} . {prop(value).text}", BINDER)


# Registers, states and probabilities.

q = Register("q")
c = Register("c")
anc = Register("anc")
m = Register("m")
data = Register("data")
ancilla = Register("ancilla")
syndrome = Register("syndrome")


def _wires(band) -> str:
    if not isinstance(band, Band) or band.sigil != "q":
        raise TypeError(f"{band!r} is not a band of qubit wires; write q[0] or q[0:n]")
    return band.text


def ket(value, wires) -> Ket:
    """The basis state that holds `value` on `wires`, lowest bit on the first wire."""
    return Ket(f"|{num(value).text}⟩_{_wires(wires)}")


def plus(wires) -> Ket:
    """The state `|+⟩` on every one of `wires`."""
    return Ket(f"|+⟩_{_wires(wires)}")


def minus(wires) -> Ket:
    """The state `|−⟩` on every one of `wires`."""
    return Ket(f"|−⟩_{_wires(wires)}")


class Claim(Prop):
    """A statement about the probability of an event."""

    __slots__ = ()


class Probability(Term):
    """The probability of an event; compared with a number it is a `Claim`."""

    __slots__ = ()

    # The language writes the probability on the left of every comparison.
    def _claim(self, relation: str, bound: Any) -> Claim:
        return Claim(f"{self.text} {relation} {num(bound).within(TENSOR)}", COMPARE)

    def __eq__(self, bound):
        return self._claim("=", bound)

    def __ne__(self, bound):
        return self._claim("≠", bound)

    def __lt__(self, bound):
        return self._claim("<", bound)

    def __le__(self, bound):
        return self._claim("≤", bound)

    def __gt__(self, bound):
        return self._claim(">", bound)

    def __ge__(self, bound):
        return self._claim("≥", bound)

    __hash__ = object.__hash__


def pr(event) -> Probability:
    """The probability of an event about the records."""
    return Probability(f"Pr[{prop(event).within(COMPARE)}]")
