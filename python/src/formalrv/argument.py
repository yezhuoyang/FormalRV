"""Long proofs, laid out for a reader: which theorems they have, and which rests on which.

`proofs.shor` is the correctness of Shor's algorithm, from the adder to the success probability;
`proofs.compiler` follows one program and its specification through the layers of a compile.
An argument is a Markdown file of `arguments/`, which puts theorems of the library in the order of a
textbook, with a formula and some words for each, beside the part of a program that it is about.
The JSON file with the same name is Lean's own record: the exact statements, their axioms, and the
theorems that each proof rests on, read from the proof terms.  `proofs.shor.check()` asks Lean about
all of it again; `record` writes the file anew after a change of an argument or of the library.
"""

from __future__ import annotations

import html
import json
import re
import textwrap
from collections.abc import Callable, Iterator, Mapping, Sequence
from dataclasses import dataclass, field, replace
from functools import cache
from importlib.resources import files
from pathlib import Path

from .correspondence import end_of, units_of
from .lean import Lean, LeanError, Theorem
from .mathematics import Layout, broken, read
from .web import Explained, page

FOLDER = "arguments"
SOURCES = "https://github.com/yezhuoyang/FormalRV/blob/"


@dataclass(frozen=True)
class Place:
    """A part of a program: a unit of one of its layers, and the lines meant there."""

    layer: str
    unit: str
    lines: tuple[int, ...] = ()


@dataclass(frozen=True)
class Fact:
    """A theorem in an argument."""

    number: int
    title: str
    theorem: str
    shows: Layout  # its content, written for a reader
    words: str
    part: int
    place: Place | None = None
    after: tuple[int, ...] = ()  # the facts of this argument that its proof uses
    record: Mapping = field(default_factory=dict, repr=False)  # what Lean says

    def __str__(self) -> str:
        rests = f"  from {', '.join(f'({n})' for n in self.after)}" if self.after else ""
        return f"({self.number}) {_plain(self.title)}: {self.shows}{rests}"


@dataclass(frozen=True)
class Part:
    """A section of an argument."""

    title: str
    words: str


@dataclass(frozen=True, repr=False)
class Argument(Explained):
    """A long proof: its claim, and the theorems that lead to it, each one checked by Lean.

    A notebook shows it beside the circuit; `print(argument)` gives its outline, and
    `print(argument[7])` one fact with the statement that Lean checked.
    """

    name: str
    title: str
    words: str
    given: tuple[Layout, ...]
    claim: Layout
    parts: tuple[Part, ...]
    facts: tuple[Fact, ...]
    open: tuple[str, ...]  # what the argument does not show
    units: Mapping[str, Mapping[str, str]] = field(repr=False)
    revision: str = ""  # of FormalRV, when Lean was asked
    summary: str = ""
    comments: Mapping[int, str] = field(default_factory=dict)
    # How to ask Lean again, for theorems that are not in the library.
    again: Callable[[Lean], list[Theorem]] | None = field(default=None, repr=False)

    def __getitem__(self, number: int) -> _Shown:
        if not 1 <= number <= len(self.facts):
            raise IndexError(f"the facts have the numbers 1 to {len(self.facts)}")
        return _Shown(self, self.facts[number - 1])

    def check(self, lean: Lean | None = None) -> Argument:
        """Ask Lean about every theorem again, in your own checkout of FormalRV.

        A statement, a set of axioms or a dependence that differs from the record is an error.
        """
        lean = lean or Lean()
        for fact, found in zip(self.facts, self._asked(lean), strict=True):
            now, then = recorded(found), dict(fact.record)
            for key in ("statement", "axioms", "uses"):
                if now[key] != then[key]:
                    raise LeanError(
                        f"({fact.number}) {fact.theorem}: Lean has another {key.rstrip('s')} than "
                        f"the record of {self.revision[:9]}:\n{now[key]}\ninstead of\n{then[key]}"
                    )
        return replace(self, revision="")

    def _asked(self, lean: Lean) -> list[Theorem]:
        if self.again:
            return self.again(lean)
        return lean.look_up(*(fact.theorem for fact in self.facts))

    def annotate(self, summary: str = "", steps: Mapping[int, str] | None = None) -> Argument:
        """The same with comments, for facts by their numbers; the page marks them as such."""
        steps = steps or {}
        if unknown := set(steps) - {fact.number for fact in self.facts}:
            raise ValueError(f"there is no fact {', '.join(map(str, sorted(unknown)))}")
        comments = {**self.comments, **steps}
        return replace(self, summary=summary or self.summary, comments=comments)

    @property
    def holds(self) -> str:
        """What Lean says about all of it, in words."""
        others = {axiom for fact in self.facts for axiom in fact.record["axioms"]}
        others -= {"propext", "Classical.choice", "Quot.sound"}
        when = f"recorded with FormalRV {self.revision[:9]}" if self.revision else "asked just now"
        rest = f"assuming {', '.join(sorted(others))}" if others else "with no axioms of its own"
        return f"{len(self.facts)} theorems checked by Lean, {rest} ({when})"

    def __str__(self) -> str:
        out = [self.title, "", *textwrap.wrap(_plain(self.words), 100), ""]
        if self.summary:
            out[1:1] = ["", f"In short (AI comment): {self.summary}"]
        out += [f"Given   {self.given[0]}", *(f"        {one}" for one in self.given[1:])]
        out += [f"Claim   {self.claim}"]
        for number, part in enumerate(self.parts):
            out += ["", _plain(part.title)]
            for fact in self.facts:
                if fact.part == number:
                    out.append(f"  {fact}")
                    if comment := self.comments.get(fact.number):
                        out.append(f"      AI comment: {comment}")
        out += ["", "Not shown here:", *(f"  - {_plain(one)}" for one in self.open), "", self.holds]
        return "\n".join(out)

    __repr__ = __str__

    @property
    def _title(self) -> str:
        return self.title[0].lower() + self.title[1:]

    def page(self) -> str:
        """The interactive page, as a web page that needs no other file."""
        return page("argument", self._state())

    def _state(self) -> dict:
        return {
            "title": self.title,
            "words": _prose(self.words),
            "given": [_math(one) for one in self.given],
            "claim": _math(self.claim),
            "parts": [
                {"title": _prose(part.title), "words": _prose(part.words)} for part in self.parts
            ],
            "facts": [
                vars(fact)
                | {
                    "title": _prose(fact.title),
                    "name": _plain(fact.title),
                    "words": _prose(fact.words),
                    "shows": _math(fact.shows),
                    "place": fact.place and vars(fact.place),
                    "comment": self.comments.get(fact.number, ""),
                    "link": (place := fact.record["place"])
                    and f"{SOURCES}{self.revision or 'main'}/{place}",
                }
                for fact in self.facts
            ],
            "open": [_prose(one) for one in self.open],
            "units": self.units,
            "summary": self.summary,
            "holds": self.holds,
        }


class _Shown:
    """One fact, printed with the statement that Lean checked."""

    def __init__(self, argument: Argument, fact: Fact):
        self.argument, self.fact = argument, fact

    def __getattr__(self, name: str):
        return getattr(self.fact, name)

    def __str__(self) -> str:
        fact, found = self.fact, self.fact.record
        used = [f"  used by {n}" for n in self._users()]
        out = [
            str(fact),
            "",
            *textwrap.wrap(_plain(fact.words), 100),
            "",
            f"theorem {found['statement']}",
        ]
        out += ["", f"axioms: {', '.join(found['axioms']) or 'none'}"]
        out += [found["place"]] * bool(found["place"]) + used
        if comment := self.argument.comments.get(fact.number):
            out += ["", f"AI comment: {comment}"]
        return "\n".join(out)

    __repr__ = __str__

    def _users(self) -> Iterator[str]:
        for other in self.argument.facts:
            if self.fact.number in other.after:
                yield f"({other.number}) {_plain(other.title)}"


def recorded(found: Theorem) -> dict:
    """What Lean says about a theorem, as an argument keeps it."""
    return {
        "statement": found.statement,
        "axioms": sorted(found.axioms),
        "uses": list(found.uses),
        "place": found.place,
    }


# ── Words with formulas ───────────────────────────────────────────────────────────────────────────

_INSET = re.compile(r"`([^`]+)`|\$([^$]+)\$")  # `code` and $formula$ in the middle of a sentence


def _math(layout: Layout) -> str:
    """The formula for a page, whose lines may break."""
    return "<wbr>".join(f"<math>{piece.mathml()}</math>" for piece in broken(layout))


def _plain(words: str) -> str:
    """A sentence for a terminal."""
    return _INSET.sub(lambda found: found[1] or str(read(found[2])), words)


def _prose(words: str) -> str:
    """A sentence for a page."""
    out, at = [], 0
    for found in _INSET.finditer(words):
        out.append(html.escape(words[at : found.start()], quote=False))
        out.append(f"<code>{html.escape(found[1])}</code>" if found[1] else _math(read(found[2])))
        at = found.end()
    return "".join(out) + html.escape(words[at:], quote=False)


# ── Reading the Markdown ──────────────────────────────────────────────────────────────────────────


def _fields(text: str, *names: str) -> tuple[dict[str, list[str]], str]:
    """The lines `name: value` of a section, and its other text as one paragraph."""
    found: dict[str, list[str]] = {name: [] for name in names}
    words = []
    for line in text.strip().split("\n"):
        name, _, value = line.partition(": ")
        if name in found:
            found[name].append(value.strip().strip("`"))
        else:
            words.append(line)
    return found, " ".join(" ".join(words).split())


def _place(text: str, units: Mapping[str, Mapping[str, str]]) -> Place:
    """`prog shor | nparH(m, 0)`: the layer, the unit, and what the lines meant begin with."""
    where, *lines = (piece.strip() for piece in text.split(" | "))
    layer, unit = where.split()
    if unit not in units.get(layer, {}):
        raise ValueError(f"the record has no unit {unit} of the .{layer}")
    body = [line.strip() for line in units[layer][unit].split("\n")]
    numbers = [n for start in lines for n, line in enumerate(body, 1) if line.startswith(start)]
    if len(numbers) < len(lines):
        raise ValueError(f"{unit} has no line that begins with one of {lines}")
    return Place(layer, unit, tuple(numbers))


def _sections(text: str) -> tuple[dict, list[tuple[str, str]], list[dict]]:
    """The head of an argument, its parts, and its facts, as written."""
    head, *sections = re.split(r"(?m)^## ", text)
    title, _, rest = head.partition("\n")
    fields, words = _fields(rest, "program", "given", "claim", "open")
    parts, facts = [], []
    for number, section in enumerate(sections):
        opening, *steps = re.split(r"(?m)^### ", section)
        name, _, about = opening.partition("\n")
        parts.append((name.strip(), " ".join(about.split())))
        for step in steps:
            name, _, about = step.partition("\n")
            own, said = _fields(about, "theorem", "shows", "at")
            facts.append(
                {
                    "title": name.strip(),
                    "theorem": own["theorem"][0],
                    "shows": own["shows"][0],
                    "at": own["at"][0] if own["at"] else "",
                    "words": said,
                    "part": number,
                }
            )
    return fields | {"title": title.removeprefix("# ").strip(), "words": words}, parts, facts


def written(name: str) -> str:
    """A file of `arguments/`."""
    return files(__package__).joinpath(FOLDER, name).read_text(encoding="utf-8")


def assembled(name: str, text: str, record: Mapping) -> Argument:
    """An argument, from its Markdown and Lean's record of the theorems in it."""
    head, parts, sections = _sections(text)
    numbers = {one["theorem"]: number for number, one in enumerate(sections, 1)}
    facts = []
    for number, one in enumerate(sections, 1):
        found = record["theorems"][one["theorem"]]
        facts.append(
            Fact(
                number,
                one["title"],
                one["theorem"],
                read(one["shows"]),
                one["words"],
                one["part"],
                _place(one["at"], record["units"]) if one["at"] else None,
                tuple(sorted(numbers[used] for used in found["uses"])),
                found,
            )
        )
    return Argument(
        name,
        head["title"],
        head["words"],
        tuple(map(read, head["given"])),
        read(head["claim"][0]),
        tuple(Part(*part) for part in parts),
        tuple(facts),
        tuple(head["open"]),
        record["units"],
        record["revision"],
    )


def record(name: str, lean: Lean, revision: str) -> dict:
    """What the JSON file of an argument holds, asked of Lean and of the checkout anew."""
    head, _, facts = _sections(written(f"{name}.md"))
    units: dict[str, dict[str, str]] = {}
    for one in facts:
        if one["at"]:
            layer, unit = one["at"].split(" | ")[0].split()
            units.setdefault(layer, {})[unit] = _unit(lean.home, head["program"], layer, unit)
    found = lean.look_up(*(one["theorem"] for one in facts))
    theorems = {one["theorem"]: recorded(x) for one, x in zip(facts, found, strict=True)}
    return {"revision": revision, "units": units, "theorems": theorems}


def unit_text(text: str, unit: str) -> str:
    """The lines of a unit of a program; `program` is also the name of one without a name."""
    lines = text.split("\n")
    for (kind, name), line in units_of(text).items():
        if unit in (name, kind):
            return "\n".join(lines[line.first - 1 : end_of(line)])
    return ""


def _unit(home: Path, programs: Sequence[str], layer: str, unit: str) -> str:
    """The same for a unit of one of several programs of a checkout."""
    for one in programs:
        if not one.endswith(f".{layer}"):
            continue
        file = home / one
        pieces = [file]
        if file.is_dir():
            pieces = [file / name for name in (file / "sources").read_text("utf-8").split()]
        text = "".join(piece.read_text(encoding="utf-8") for piece in pieces)
        if found := unit_text(text, unit):
            return found
    raise ValueError(f"no .{layer} of this argument has a unit {unit}")


class Arguments:
    """The long proofs that come with FormalRV, by name: `proofs.shor`."""

    def __init__(self, *names: str):
        self._names = names

    def __dir__(self) -> list[str]:
        return [*self._names]

    def __iter__(self) -> Iterator[Argument]:
        return iter(_read(name) for name in self._names)

    def __getattr__(self, name: str) -> Argument:
        if name.startswith("_") or name not in self._names:
            raise AttributeError(f"there is no proof {name}; there are {', '.join(self._names)}")
        return _read(name)

    def __repr__(self) -> str:
        wide = max(map(len, self._names))
        return "\n".join(f"proofs.{name:<{wide}}  {_read(name).title}" for name in self._names)


@cache
def _read(name: str) -> Argument:
    return assembled(name, written(f"{name}.md"), json.loads(written(f"{name}.json")))


proofs = Arguments("shor", "shor_by_eigenvectors", "compiler")
