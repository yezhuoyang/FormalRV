"""Superpositions as a textbook writes them: factored into the states of groups of wires.

A superposition is a list of basis kets with exact coefficients, polynomials in the symbols of the
state (among them `i` and `ω`) with rational numbers.  Factoring is exact: the product that is
written multiplies out to the list that Lean has.
"""

from __future__ import annotations

from collections.abc import Callable
from fractions import Fraction
from math import gcd, lcm

from .mathematics import Fraction as Quotient
from .mathematics import Layout, Name, Number, Root, Row, Script, Sign, row

Monomial = tuple[str, ...]
Poly = dict[Monomial, Fraction]
Terms = list[tuple[Poly, str]]  # a coefficient and the bits of a basis ket

ONE: Monomial = ()


def polynomial(term: dict, name: Callable[[dict], str]) -> Poly:
    """The coefficient that a term stands for; `name` names what is not arithmetic."""
    match term:
        case {"num": number}:
            return _clean({ONE: Fraction(number)})
        case {"const": "Neg.neg", "args": [one]}:
            return {m: -c for m, c in polynomial(one, name).items()}
        case {"const": "HAdd.hAdd" | "HSub.hSub" as sign, "args": [one, two]}:
            total = dict(polynomial(one, name))
            for monomial, number in polynomial(two, name).items():
                signed = number if sign == "HAdd.hAdd" else -number
                total[monomial] = total.get(monomial, Fraction(0)) + signed
            return _clean(total)
        case {"const": "HMul.hMul", "args": [one, two]}:
            return times(polynomial(one, name), polynomial(two, name))
        case {"const": "HDiv.hDiv", "args": [one, two]}:
            below = polynomial(two, name)
            if set(below) == {ONE}:
                return {m: c / below[ONE] for m, c in polynomial(one, name).items()}
    return {(name(term),): Fraction(1)}


def _clean(poly: Poly) -> Poly:
    return {monomial: number for monomial, number in poly.items() if number}


def times(one: Poly, two: Poly) -> Poly:
    """The product of two coefficients."""
    out: Poly = {}
    for m, c in one.items():
        for n, d in two.items():
            monomial = tuple(sorted(m + n))
            out[monomial] = out.get(monomial, Fraction(0)) + c * d
    return _clean(out)


def _over(one: Poly, two: Poly) -> Poly | None:
    """The quotient, when `two` is a single monomial that divides `one`."""
    if len(two) != 1:
        return {ONE: Fraction(1)} if one == two else None
    [(low, number)] = two.items()
    out: Poly = {}
    for monomial, c in one.items():
        left = list(monomial)
        for symbol in low:
            if symbol not in left:
                return None
            left.remove(symbol)
        out[tuple(left)] = c / number
    return out


def _split(terms: Terms, at: int) -> tuple[Terms, Terms] | None:
    """The superposition as a product of one on the first `at` wires and one on the others."""
    table = {(bits[:at], bits[at:]): poly for poly, bits in terms}
    heads = list(dict.fromkeys(bits[:at] for _, bits in terms))
    tails = list(dict.fromkeys(bits[at:] for _, bits in terms))
    if len(heads) * len(tails) != len(table):
        return None
    corner = table[heads[0], tails[0]]
    # one of the two keeps the coefficient of the corner, the other one starts with 1
    column = [(table[h, tails[0]], h) for h in heads]
    line = [(table[heads[0], t], t) for t in tails]
    for left, right in ((column, _divided(line, corner)), (_divided(column, corner), line)):
        if left is None or right is None:
            continue
        if all(times(p, q) == table[h, t] for p, h in left for q, t in right):
            return left, right
    return None


def _divided(terms: Terms, by: Poly) -> Terms | None:
    """The superposition with every coefficient divided, if each can be."""
    out: Terms = []
    for poly, bits in terms:
        quotient = _over(poly, by)
        if quotient is None:
            return None
        out.append((quotient, bits))
    return out


def factors(terms: Terms) -> list[Terms]:
    """The factors of a superposition, from the first wire to the last."""
    out: list[Terms] = []
    while terms:
        wires = len(terms[0][1])
        for at in range(1, wires):
            parts = _split(terms, at)
            if parts:
                out.append(parts[0])
                terms = parts[1]
                break
        else:
            return [*out, terms]
    return out


def superposition(power: int, terms: Terms) -> Layout:
    """`1/√2^power` times a sum of basis kets."""
    if not terms:
        return Number("0")
    number, terms = _content(terms)
    product = factors(terms)
    if len(product) == 1 and len(terms) > 2:
        grouped = _by_symbol(terms)
        if grouped:
            return _scaled(power, number, grouped, brackets=("[", "]"))
    if len(product) == 1 and len(terms) > 1:
        return _scaled(power, number, _sum(terms))
    return _scaled(power, number, _product(product), brackets=None)


def _content(terms: Terms) -> tuple[Fraction, Terms]:
    """The number that all coefficients share, so that the others are whole and small."""
    numbers = [c for poly, _ in terms for c in poly.values()]
    share = Fraction(gcd(*(c.numerator for c in numbers)), lcm(*(c.denominator for c in numbers)))
    if all(c < 0 for c in numbers):
        share = -share
    return share, [({m: c / share for m, c in poly.items()}, bits) for poly, bits in terms]


def _by_symbol(terms: Terms) -> Layout | None:
    """`α ( … ) + β ( … )`, when every coefficient is a number times one symbol."""
    groups: dict[Monomial, Terms] = {}
    for poly, bits in terms:
        if len(poly) != 1:
            return None
        [(monomial, number)] = poly.items()
        groups.setdefault(monomial, []).append(({ONE: number}, bits))
    if len(groups) < 2 or len(groups) == len(terms):
        return None
    parts: list[Layout] = []
    for monomial, group in groups.items():
        sign, shown = _signed({monomial: Fraction(1)}, first=not parts)
        product = factors(group)
        body = _product(product)
        parts += [Sign(sign)] if sign else []
        parts += [*shown, body]
    return Row(tuple(parts))


def _product(parts: list[Terms]) -> Layout:
    """Factors side by side; neighbours that are basis kets share one ket."""
    out: list[Layout] = []
    coefficient: Poly = {ONE: Fraction(1)}
    bits = ""
    for part in parts:
        if len(part) == 1:
            coefficient = times(coefficient, part[0][0])
            bits += part[0][1]
            continue
        if bits:
            out.append(ket(bits))
            bits = ""
        out.append(row("(", _sum(part), ")"))
    if bits:
        out.append(ket(bits))
    sign, shown = _signed(coefficient, first=True)
    return Row((*([Sign(sign)] if sign else []), *shown, *out))


def _sum(terms: Terms) -> Layout:
    parts: list[Layout] = []
    for poly, bits in terms:
        sign, shown = _signed(poly, first=not parts)
        parts += [*([Sign(sign)] if sign else []), *shown, ket(bits)]
    return Row(tuple(parts))


def ket(bits: str) -> Layout:
    """`|bits⟩`."""
    return row("|", Number(bits), "⟩")


def _signed(poly: Poly, *, first: bool) -> tuple[str, list[Layout]]:
    """The sign between terms, and the coefficient without it; 1 is not written."""
    if len(poly) != 1:
        return ("" if first else " + "), [row("(", _written(poly), ")")]
    [(monomial, number)] = poly.items()
    sign = ("−" if first else " − ") if number < 0 else ("" if first else " + ")
    return sign, _monomial(monomial, abs(number), one=False)


def _written(poly: Poly) -> Layout:
    parts: list[Layout] = []
    for monomial, number in poly.items():
        sign, shown = _signed({monomial: number}, first=not parts)
        shown = shown or [Number("1")]
        parts += [*([Sign(sign)] if sign else []), *shown]
    return Row(tuple(parts))


def _monomial(monomial: Monomial, number: Fraction, *, one: bool) -> list[Layout]:
    out: list[Layout] = [_number(number)] if number != 1 or one else []
    for symbol in dict.fromkeys(monomial):
        count = monomial.count(symbol)
        base, power, high = symbol.partition("^")
        if power:  # a phase such as e^(−iπ/8)
            out += [Script(Name(base), high=Name(high.strip("()")))] * count
            continue
        name = Name(symbol)
        out.append(Script(name, high=Number(str(count))) if count > 1 else name)
    return out


def _number(number: Fraction) -> Layout:
    if number.denominator == 1:
        return Number(str(number.numerator))
    return Quotient(Number(str(number.numerator)), Number(str(number.denominator)))


def _scaled(power: int, number: Fraction, body: Layout, brackets=("(", ")")) -> Layout:
    """The body with the number and `1/√2^power` in front."""
    number /= 2 ** (power // 2)
    sign, number = ("−" if number < 0 else ""), abs(number)
    root = Root(Number("2"))
    if power % 2 and number.numerator % 2 == 0 and number.denominator == 1:
        front = [] if number == 2 else [Number(str(number.numerator // 2))]
        scale: Layout | None = Row((*front, root))
    elif power % 2:
        below = root if number.denominator == 1 else Row((Number(str(number.denominator)), root))
        scale = Quotient(Number(str(number.numerator)), below)
    else:
        scale = None if number == 1 else _number(number)
    if scale is None and not sign:
        return body
    held = row(brackets[0], body, brackets[1]) if brackets else body
    signs = [Sign(sign)] if sign else []
    return Row((*signs, *((scale, Sign(" ")) if scale else ()), held))
