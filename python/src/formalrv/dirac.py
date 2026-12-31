"""States written with kets, as on paper, for the proofs of `Lean.prove`.

    from formalrv.dirac import amp, ket, sqrt

    psi = amp.α * ket(0) + amp.β * ket(1)      # α|0⟩ + β|1⟩, for all α and β
    bell = (ket(0, 0) + ket(1, 1)) / sqrt(2)
    psi @ bell                                  # the three wires together

`@` is the tensor product, the first factor on the first wires.  Amplitudes are exact: whole
numbers and fractions, `i`, `ω = e^(iπ/4)`, `√2` and symbols, with `+`, `-`, `*` and `/`.
"""

from __future__ import annotations

from collections.abc import Iterable
from fractions import Fraction
from itertools import groupby

from .kets import ONE, Poly, superposition
from .names import Names

_I, _OMEGA = "i", "ω"


def _reduced(poly: Poly) -> Poly:
    """With `i² = -1` and `ω² = i`, and without zeros."""
    out: Poly = {}
    for monomial, number in poly.items():
        # i = ω², so every unit is a power of ω
        power = sum(2 if s == _I else 1 for s in monomial if s in (_I, _OMEGA)) % 8
        sign = -1 if power >= 4 else 1
        units = ((_I,) if power % 4 >= 2 else ()) + ((_OMEGA,) if power % 2 else ())
        symbols = tuple(s for s in monomial if s not in (_I, _OMEGA))
        key = tuple(sorted(symbols + units))
        out[key] = out.get(key, Fraction(0)) + sign * number
    return {monomial: number for monomial, number in out.items() if number}


def _product(one: Poly, two: Poly) -> Poly:
    out: Poly = {}
    for m, c in one.items():
        for n, d in two.items():
            key = tuple(sorted(m + n))
            out[key] = out.get(key, Fraction(0)) + c * d
    return _reduced(out)


# √2 = ω - iω
_ROOT: Poly = {(_OMEGA,): Fraction(1), (_I, _OMEGA): Fraction(-1)}


class Amplitude:
    """An exact amplitude `p / √2^k`, where `p` is a polynomial in symbols, `i` and `ω`."""

    __slots__ = ("poly", "power")

    def __init__(self, poly: Poly, power: int = 0):
        self.poly = poly
        self.power = power

    def _raised(self, power: int) -> Poly:
        """The polynomial over a higher power of √2."""
        poly, more = self.poly, power - self.power
        if more % 2:
            poly = _product(poly, _ROOT)
        return {m: c * 2 ** (more // 2) for m, c in poly.items()}

    def __add__(self, other) -> Amplitude:
        other = amplitude(other)
        power = max(self.power, other.power)
        total = dict(self._raised(power))
        for monomial, number in other._raised(power).items():
            total[monomial] = total.get(monomial, Fraction(0)) + number
        return Amplitude(_reduced(total), power)

    __radd__ = __add__

    def __neg__(self) -> Amplitude:
        return Amplitude({m: -c for m, c in self.poly.items()}, self.power)

    def __sub__(self, other) -> Amplitude:
        return self + -amplitude(other)

    def __rsub__(self, other) -> Amplitude:
        return -self + other

    def __mul__(self, other):
        if isinstance(other, State):
            return NotImplemented
        other = amplitude(other)
        return Amplitude(_product(self.poly, other.poly), self.power + other.power)

    __rmul__ = __mul__

    def __truediv__(self, other) -> Amplitude:
        return self * amplitude(other).inverse()

    def __rtruediv__(self, other) -> Amplitude:
        return amplitude(other) * self.inverse()

    def inverse(self) -> Amplitude:
        """`1/a`, for a number `a` times a power of √2."""
        if set(self.poly) != {ONE}:
            raise ValueError(f"cannot divide by {self}: divide by a number, or by sqrt(2)")
        more = self.power % 2  # √2^k = 2^((k + 1) / 2) / √2 for an odd k
        number = Fraction(2) ** ((self.power + more) // 2) / self.poly[ONE]
        return Amplitude({ONE: number}, more)

    def __eq__(self, other) -> bool:
        try:
            return not (self - other).poly
        except TypeError:
            return NotImplemented

    __hash__ = None  # type: ignore[assignment]

    def __str__(self) -> str:
        if not self.poly:
            return "0"
        return str(superposition(self.power, [(self.poly, "")])).replace("|⟩", "").strip() or "1"

    __repr__ = __str__


def amplitude(value) -> Amplitude:
    """A number as an amplitude."""
    if isinstance(value, Amplitude):
        return value
    if isinstance(value, bool) or not isinstance(value, int | Fraction):
        raise TypeError(
            f"{value!r} is not an exact amplitude: use whole numbers, fractions, sqrt(2), i and amp"
        )
    return Amplitude({ONE: Fraction(value)} if value else {})


def sqrt(number: int) -> Amplitude:
    """The square root of a power of 2."""
    power = number.bit_length() - 1
    if number < 1 or number != 1 << power:
        raise ValueError(f"sqrt({number}) is not a power of √2")
    if power % 2:
        return Amplitude({ONE: Fraction(2 ** ((power + 1) // 2))}, 1)
    return Amplitude({ONE: Fraction(2 ** (power // 2))})


i = Amplitude({(_I,): Fraction(1)})
omega = ω = Amplitude({(_OMEGA,): Fraction(1)})
amp = Names(lambda name: Amplitude({(name,): Fraction(1)}))  # type: ignore[arg-type, return-value]


class State:
    """A superposition of basis kets, all on the same number of wires."""

    __slots__ = ("terms", "wires")

    def __init__(self, wires: int, terms: dict[str, Amplitude]):
        self.wires = wires
        self.terms = {bits: a for bits, a in terms.items() if a.poly}

    def __add__(self, other: State) -> State:
        if not isinstance(other, State):
            return NotImplemented
        if other.wires != self.wires:
            raise ValueError(
                f"a state of {self.wires} wire(s) and one of {other.wires} cannot be added"
            )
        total = dict(self.terms)
        for bits, a in other.terms.items():
            total[bits] = total[bits] + a if bits in total else a
        return State(self.wires, total)

    def __neg__(self) -> State:
        return -1 * self

    def __sub__(self, other: State) -> State:
        return self + -other

    def __rmul__(self, scale) -> State:
        a = amplitude(scale)
        return State(self.wires, {bits: a * b for bits, b in self.terms.items()})

    __mul__ = __rmul__

    def __truediv__(self, scale) -> State:
        return amplitude(scale).inverse() * self

    def __matmul__(self, other: State) -> State:
        if not isinstance(other, State):
            return NotImplemented
        pairs = {b + d: x * y for b, x in self.terms.items() for d, y in other.terms.items()}
        return State(self.wires + other.wires, pairs)

    def __eq__(self, other) -> bool:
        if not isinstance(other, State):
            return NotImplemented
        return self.wires == other.wires and not (self - other).terms

    __hash__ = None  # type: ignore[assignment]

    def common(self) -> tuple[int, list[tuple[Poly, str]]]:
        """The state as `1/√2^k` times a sum with the least such `k`, and without halves."""
        terms = sorted(self.terms.items())
        power = max((a.power for _, a in terms), default=0)
        numbers = [c for _, a in terms for c in a._raised(power).values()]
        while any(number.denominator % 2 == 0 for number in numbers):
            power += 2
            numbers = [2 * number for number in numbers]
        while power >= 2 and numbers and all(number.numerator % 2 == 0 for number in numbers):
            power -= 2
            numbers = [number / 2 for number in numbers]
        return power, [(a._raised(power), bits) for bits, a in terms]

    def _layout(self):
        return superposition(*self.common())

    def __str__(self) -> str:
        return str(self._layout())

    __repr__ = __str__

    def _repr_latex_(self) -> str:
        return f"${self._layout().latex()}$"

    def lean(self, records: str = "") -> str:
        """The state in Lean, with the record wires behind it."""
        power, terms = self.common()
        pairs = ", ".join(f'({_lean(poly)}, bits!"{bits}{records}")' for poly, bits in terms)
        return f"kets {self.wires + len(records)} {power} [{pairs}]"

    def symbols(self) -> list[str]:
        """The names of the amplitudes, in the order in which they occur."""
        names = [s for _, poly in _polys(self) for m in poly for s in m if s not in (_I, _OMEGA)]
        return list(dict.fromkeys(names))


def _polys(state: State) -> Iterable[tuple[str, Poly]]:
    return ((bits, a.poly) for bits, a in state.terms.items())


def _lean(poly: Poly) -> str:
    """An amplitude as Lean's tactic writes it: a sum of number · units · symbols."""
    units = {_I: "Complex.I", _OMEGA: "omega"}
    out = ""
    for monomial, number in poly.items():
        symbols = [s for s in monomial if s not in units]
        factors = [units[s] for s in (_OMEGA, _I) if s in monomial]
        grouped = [" * ".join(group) for _, group in groupby(symbols)]
        whole, part = abs(number.numerator), number.denominator
        if part > 1:
            grouped = [f"(1 / {part} : ℂ)", *grouped]
        if whole > 1 or not (factors or grouped):
            factors = [str(whole), *factors]
        if grouped:
            inner = " * ".join(grouped)
            factors.append(f"({inner})" if len(grouped) > 1 or " " in inner else inner)
        sign = " - " if number < 0 else " + "
        text = " * ".join(factors)
        out = (f"-{text}" if number < 0 else text) if not out else out + sign + text
    return out or "0"


def ket(*bits: int) -> State:
    """The basis state with these bits: `ket(0, 1)` is `|01⟩`."""
    if not bits or any(bit not in (0, 1) for bit in bits):
        raise ValueError("a basis state is written with bits: ket(0, 1)")
    return State(len(bits), {"".join(map(str, bits)): amplitude(1)})


plus = (ket(0) + ket(1)) / sqrt(2)
minus = (ket(0) - ket(1)) / sqrt(2)

__all__ = ["Amplitude", "State", "amp", "i", "ket", "minus", "omega", "plus", "sqrt", "ω"]
