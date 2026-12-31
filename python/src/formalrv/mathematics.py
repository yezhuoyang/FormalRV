"""Mathematics as a layout: printed as plain text, as LaTeX and as MathML."""

from __future__ import annotations

import html
import re
import unicodedata
from collections.abc import Iterator
from dataclasses import dataclass

_SMALL = str.maketrans("₀₁₂₃₄₅₆₇₈₉", "0123456789")
_LATEX = {
    "∀": r"\forall ",
    "∃": r"\exists ",
    "∈": r"\in ",
    "⊨": r"\models ",
    "⇒": r"\Rightarrow ",
    "⇔": r"\Leftrightarrow ",
    "∧": r"\wedge ",
    "∨": r"\vee ",
    "¬": r"\neg ",
    "≤": r"\le ",
    "≥": r"\ge ",
    "≠": r"\ne ",
    "·": r"\cdot ",
    "↦": r"\mapsto ",
    "→": r"\to ",
    "−": "-",
    "∸": r"\mathbin{\dot{-}}",
    "⌊": r"\lfloor ",
    "⌋": r"\rfloor ",
    "⟨": r"\langle ",
    "⟩": r"\rangle ",
    "⟦": r"[\![",
    "⟧": r"]\!]",
    "†": r"\dagger ",
    "∑": r"\sum ",
    "∏": r"\prod ",
    "ℕ": r"\mathbb{N}",
    "ℤ": r"\mathbb{Z}",
    "ℝ": r"\mathbb{R}",
    "ℂ": r"\mathbb{C}",
    "π": r"\pi ",
    "ρ": r"\rho ",
    "σ": r"\sigma ",
    "τ": r"\tau ",
    "ε": r"\varepsilon ",
    "δ": r"\delta ",
    "θ": r"\theta ",
    "φ": r"\varphi ",
    "ψ": r"\psi ",
    "α": r"\alpha ",
    "β": r"\beta ",
    "γ": r"\gamma ",
    "λ": r"\lambda ",
    "ω": r"\omega ",
    "Λ": r"\Lambda ",
    "{": r"\{",
    "}": r"\}",
    "‖": r"\|",
    "′": "'",
    "\u2009": r"\,",
    **{c: "\\" + c for c in "_%&#$"},
}


def _escaped(text: str) -> str:
    return "".join(_LATEX.get(c, c) for c in text)


class Layout:
    """A piece of mathematics. Its `str` is the plain text."""

    def latex(self) -> str:
        """For the mathematical mode of LaTeX, with the package amsmath."""
        raise NotImplementedError

    def mathml(self) -> str:
        """The elements inside `<math>`."""
        raise NotImplementedError


@dataclass(frozen=True)
class Name(Layout):
    """A variable or a named constant; digits below the line and primes stay with it."""

    text: str

    def __str__(self) -> str:
        return self.text

    def latex(self) -> str:
        """Letters stay letters, and a word is set as one name."""
        letter = unicodedata.normalize("NFD", self.text)
        if letter.endswith(_BAR):
            return rf"\bar{{{letter[:-1]}}}"
        stem, low, primes = re.fullmatch(r"(.*?)([₀-₉]*)(['′]*)", self.text, re.DOTALL).groups()
        known = _LATEX.get(stem)
        base = known or (stem if len(stem) == 1 else rf"\mathit{{{_escaped(stem)}}}")
        below = f"_{{{low.translate(_SMALL)}}}" if low else ""
        return base + below + "'" * len(primes)

    def mathml(self) -> str:
        """One identifier, with a bar above it if the letter has one."""
        letter = unicodedata.normalize("NFD", self.text)
        if letter.endswith(_BAR):
            return f'<mover accent="true"><mi>{letter[:-1]}</mi><mo stretchy="false">¯</mo></mover>'
        if found := re.fullmatch(r"(\w)([₀-₉]*)(['′]*)", self.text):
            stem, low, primes = found.groups()
            parts = [f"<mi>{stem}</mi>"]
            parts += [f"<mn>{low.translate(_SMALL)}</mn>"] if low else []
            parts += [f"<mo>{'′' * len(primes)}</mo>"] if primes else []
            kind = "msubsup" if low and primes else "msub" if low else "msup"
            return parts[0] if len(parts) == 1 else f"<{kind}>{''.join(parts)}</{kind}>"
        return f"<mi>{html.escape(self.text)}</mi>"


@dataclass(frozen=True)
class Number(Layout):
    """A numeral."""

    text: str

    def __str__(self) -> str:
        return self.text

    def latex(self) -> str:
        """The digits."""
        return self.text

    def mathml(self) -> str:
        """One number."""
        return f"<mn>{self.text}</mn>"


@dataclass(frozen=True)
class Sign(Layout):
    """A sign; spaces around it are part of the text."""

    text: str

    def __str__(self) -> str:
        return self.text

    def latex(self) -> str:
        """The command of the sign."""
        return _escaped(self.text.strip()) or r"\,"

    def mathml(self) -> str:
        """One operator, with the space that the text shows."""
        sign = html.escape(self.text.strip())
        if not sign:
            return f'<mspace width="{0.17 * len(self.text):.2f}em"></mspace>'
        before = "0.3em" if self.text.startswith(" ") else "0"
        after = "0.3em" if self.text.endswith(" ") else "0"
        return f'<mo stretchy="false" lspace="{before}" rspace="{after}">{sign}</mo>'


@dataclass(frozen=True)
class Word(Layout):
    """A word of the program or of the text."""

    text: str

    def __str__(self) -> str:
        return self.text

    def latex(self) -> str:
        """Upright and bold, with its spaces."""
        lead = r"\ " if self.text.startswith(" ") else ""
        tail = r"\ " if self.text.endswith(" ") else ""
        return rf"{lead}\mathbf{{{self.text.strip()}}}{tail}"

    def mathml(self) -> str:
        """A text whose spaces are kept."""
        text = html.escape(self.text).replace(" ", "\u00a0")
        return f'<mi class="word" mathvariant="normal">{text}</mi>'


@dataclass(frozen=True)
class Row(Layout):
    """Pieces side by side."""

    parts: tuple[Layout, ...]

    def __str__(self) -> str:
        return "".join(map(str, self.parts))

    def latex(self) -> str:
        """The pieces in turn."""
        return "".join(part.latex() for part in self.parts)

    def mathml(self) -> str:
        """One group."""
        return f"<mrow>{''.join(part.mathml() for part in self.parts)}</mrow>"


@dataclass(frozen=True)
class Script(Layout):
    """A piece with another one below or above the line."""

    base: Layout
    low: Layout | None = None
    high: Layout | None = None

    def __str__(self) -> str:
        text = str(self.base)
        for mark, small in (("_", self.low), ("^", self.high)):
            if small is not None:
                inner = str(small)
                if mark == "^" and inner == "†":
                    text += inner
                else:
                    text += mark + (inner if re.fullmatch(r"\w+", inner) else f"({inner})")
        return text

    def latex(self) -> str:
        """Sub- and superscript."""
        low = f"_{{{self.low.latex()}}}" if self.low else ""
        high = f"^{{{self.high.latex().strip()}}}" if self.high else ""
        return f"{{{self.base.latex()}}}{low}{high}"

    def mathml(self) -> str:
        """`msub`, `msup` or `msubsup`."""
        parts = [part.mathml() for part in (self.base, self.low, self.high) if part is not None]
        kind = "msubsup" if self.low and self.high else "msub" if self.low else "msup"
        return f"<{kind}>{''.join(parts)}</{kind}>"


@dataclass(frozen=True)
class Fraction(Layout):
    """A quotient."""

    top: Layout
    bottom: Layout

    def __str__(self) -> str:
        sides = [str(side) for side in (self.top, self.bottom)]
        simple = r"√?[\w.]+|\w\(\w+\)"
        return "/".join(s if re.fullmatch(simple, s) else f"({s})" for s in sides)

    def latex(self) -> str:
        """`frac`."""
        return rf"\frac{{{self.top.latex()}}}{{{self.bottom.latex()}}}"

    def mathml(self) -> str:
        """`mfrac`."""
        return f"<mfrac>{self.top.mathml()}{self.bottom.mathml()}</mfrac>"


@dataclass(frozen=True)
class Root(Layout):
    """A square root."""

    of: Layout

    def __str__(self) -> str:
        inner = str(self.of)
        return "√" + (inner if re.fullmatch(r"\w+", inner) else f"({inner})")

    def latex(self) -> str:
        """`sqrt`."""
        return rf"\sqrt{{{self.of.latex()}}}"

    def mathml(self) -> str:
        """`msqrt`."""
        return f"<msqrt>{self.of.mathml()}</msqrt>"


@dataclass(frozen=True)
class Marked(Layout):
    """A piece with a role, such as `keyword` or `gate`, which decides its colour on a page."""

    role: str
    inner: Layout

    def __str__(self) -> str:
        return str(self.inner)

    def latex(self) -> str:
        """The piece itself."""
        return self.inner.latex()

    def mathml(self) -> str:
        """A group with the role as its class."""
        return f'<mrow class="{self.role}">{self.inner.mathml()}</mrow>'


@dataclass(frozen=True)
class Rows(Layout):
    """Pieces under each other."""

    parts: tuple[Layout, ...]

    def __str__(self) -> str:
        return " ;  ".join(map(str, self.parts))

    def latex(self) -> str:
        """`gathered`."""
        inner = r" \\ ".join(part.latex() for part in self.parts)
        return rf"\begin{{gathered}}{inner}\end{{gathered}}"

    def mathml(self) -> str:
        """`mtable`, aligned on the left."""
        rows = "".join(f"<mtr><mtd>{part.mathml()}</mtd></mtr>" for part in self.parts)
        return f'<mtable columnalign="left" rowspacing="0.35em">{rows}</mtable>'


def row(*parts: Layout | str) -> Layout:
    """Pieces side by side; a text is a sign."""
    pieces = tuple(Sign(part) if isinstance(part, str) else part for part in parts)
    return pieces[0] if len(pieces) == 1 else Row(pieces)


def joined(parts: list[Layout], sign: str = ", ") -> Layout:
    """Pieces with a sign between them."""
    pieces: list[Layout] = []
    for part in parts:
        pieces += [Sign(sign), part] if pieces else [part]
    return Row(tuple(pieces))


def broken(layout: Layout) -> list[Layout]:
    """The pieces of a long line, to be set on several lines where the page is narrow.

    Outside brackets, a line may break before a relation, after a semicolon, and at a thin space or
    a gap of three spaces.
    """
    pieces: list[list[Layout]] = [[]]
    depth = 0
    for part, roles in _leaves(layout, ()):
        text = str(part) if isinstance(part, Sign) else ""
        if depth == 0 and text in _RELATIONS and pieces[-1]:
            pieces.append([])
        if text != "\u2009" or depth:
            piece = part
            for role in reversed(roles):
                piece = Marked(role, piece)
            pieces[-1].append(piece)
        depth += sum(map(text.count, "([{")) - sum(map(text.count, ")]}"))
        if depth == 0 and text in (" ; ", "\u2009", "   "):
            pieces.append([])
    return [Row(tuple(piece)) for piece in pieces if piece]


_BAR = "\u0304"  # over the letter before it
_RELATIONS = (" = ", " ≤ ", " < ", " ⇒ ", " ↦ ")


def _leaves(layout: Layout, roles: tuple[str, ...]) -> Iterator[tuple[Layout, tuple[str, ...]]]:
    """The parts of nested rows in turn, each with the roles around it."""
    if isinstance(layout, Row):
        for part in layout.parts:
            yield from _leaves(part, roles)
    elif isinstance(layout, Marked) and isinstance(layout.inner, Row):
        yield from _leaves(layout.inner, (*roles, layout.role))
    else:
        yield layout, roles


_PIECE = re.compile(
    r"\\(\w+)|([A-Za-zÀ-ž]+\u0304?[₀-₉]*′*|[α-ωΑ-Ω][₀-₉]*′*)|(\d+)|([_^{}])|( ?[^\s\w{}\\] ?|\s+)"
)


def read(text: str) -> Layout:
    r"""A formula from a short notation: `x^{2}`, `a_k`, `\frac{1}{2}`, `\sqrt{r}`, `\text{for}`.

    A single letter is a variable, a longer word is upright, and every other sign stands for itself.
    """
    layout, rest = _several(text)
    if rest:
        raise ValueError(f"the formula {text!r} has no use for {rest!r}")
    return layout


def _several(text: str) -> tuple[Layout, str]:
    parts: list[Layout] = []
    while text and text[0] != "}":
        if text[0] in "_^":
            small, rest = _one(text[1:].lstrip())
            base = parts.pop() if parts else Sign("")
            low, high = (small, None) if text[0] == "_" else (None, small)
            if isinstance(base, Script) and (base.low is None or base.high is None):
                base, low, high = base.base, base.low or low, base.high or high
            parts.append(Script(base, low, high))
        else:
            part, rest = _one(text)
            parts.append(part)
        text = rest
    return Row(tuple(parts)), text


def _one(text: str) -> tuple[Layout, str]:
    if text.startswith("{"):
        inner, rest = _several(text[1:])
        return inner, rest[1:]
    if text.startswith(r"\text{"):
        words, _, rest = text[6:].partition("}")
        return Word(words), rest
    found = _PIECE.match(text)
    if not found:
        raise ValueError(f"no formula begins with {text!r}")
    command, name, digits, _, sign = found.groups()
    rest = text[found.end() :]
    if command == "frac":
        top, rest = _one(rest)
        bottom, rest = _one(rest)
        return Fraction(top, bottom), rest
    if command == "sqrt":
        of, rest = _one(rest)
        return Root(of), rest
    if command:
        raise ValueError(f"unknown command \\{command}")
    if name:
        return (Name(name) if len(name.rstrip("₀₁₂₃₄₅₆₇₈₉′" + _BAR)) == 1 else Word(name)), rest
    return (Number(digits) if digits else Sign(sign)), rest
