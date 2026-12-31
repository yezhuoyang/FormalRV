"""A Hoare proof of Lean, as mathematics that a person can read and review.

The proof comes from the term that Lean's kernel has checked, by fixed rules: Lean turns it into
data (`FormalRV/QParamSpec/Hoare/Derivation.lean`), and this module lays the data out as the program
with an assertion between its commands, as a derivation with inference bars, and as a page where
every step is linked to the circuit.
"""

from __future__ import annotations

import re
from collections.abc import Callable, Iterator, Mapping
from copy import copy
from dataclasses import dataclass, field, replace
from functools import cached_property
from pathlib import Path
from string import ascii_lowercase

from .listing import Listing
from .mathematics import Layout, Marked, Name, Word, joined, row
from .notation import (
    DIRAC,
    HOARE,
    NOTATION,
    among,
    assertion,
    braced,
    condition,
    keyword,
    loop,
    measurement,
    styled,
    with_records,
    write,
)

STYLES = (HOARE, DIRAC)
_TRIPLE = "FormalRV.QParamSpec.Hoare.Triple"
_RULES = _TRIPLE + "."
_PLAIN = {"FormalRV.Core.DensityMat", "FormalRV.QParamSpec.Hoare.Predicate"}

# What each rule is called, and what it says in words.
RULES = {
    "skip": ("Skip", "The command does nothing, so what held before it still holds."),
    "seq": (
        "Sequence",
        "The first command ends in a state that satisfies the middle assertion, and the second "
        "command starts from exactly that assertion. So the two proofs join.",
    ),
    "gate": (
        "Gate",
        "A gate U turns the state ρ into UρU†. So an assertion holds after the gate exactly when "
        "it holds, before the gate, of UρU†.",
    ),
    "unitary": (
        "Gate on kets",
        "The gate acts on every ket of the state. By linearity it acts on each basis ket in turn; "
        "equal kets are then collected.",
    ),
    "circuit": ("Circuit", "The gates of a circuit run one after the other."),
    "meas": (
        "Measurement",
        "Outcome 1 leaves the state projected on |1⟩, and outcome 0 the state projected on |0⟩. "
        "Each branch is proved on its own state. The result is the sum of the two, neither of "
        "them normalised, so that each still carries its probability.",
    ),
    "outcomes": (
        "Measurement of kets",
        "Each ket is projected on |1⟩ and on |0⟩ of the measured wire. The squared norm of a "
        "projected ket is the probability of that outcome. Both branches go on, and every sequence "
        "of outcomes keeps its own ket.",
    ),
    "measureInto": (
        "Measurement",
        "Each ket is projected on |1⟩ and on |0⟩ of the measured wire, and its record keeps the "
        "outcome. The squared norm of a projected ket is the probability of that outcome.",
    ),
    "onRecord": (
        "Condition",
        "The command runs on the kets whose record holds 1. The other kets stay as they are.",
    ),
    "conseq": (
        "Consequence",
        "What is known before may imply what the proof needs, and what the proof gives may imply "
        "what is claimed.",
    ),
    "range": (
        "Loop",
        "The invariant holds before the loop. One turn takes it from k to k + 1. So after n turns "
        "it holds at n.",
    ),
    "forRange": (
        "Loop",
        "The invariant holds at the first index. One turn moves it one index on. So it holds at "
        "the last.",
    ),
    "loop": (
        "Loop",
        "The precondition gives the invariant, every turn keeps it, and at the end it gives the "
        "postcondition.",
    ),
    "exactState": ("Exact state", "The command takes one known state to another known state."),
    "frame": ("Frame", "An assertion that the command does not disturb is carried along."),
    "existsPre": ("Case", "The triple holds for every possible value, so it holds for some value."),
    "forallPost": ("For all", "The triple holds for each value, so it holds for all of them."),
    "of_eval_eq": ("Same meaning", "Two commands with the same meaning satisfy the same triples."),
}
_OTHER = {
    "hypothesis": ("Assumption", "The theorem assumes this triple."),
    "rewrite": ("Rewriting", "The triple is the one below it, up to equations."),
    "meaning": (
        "Definition",
        "The triple is proved from what it means: every state that satisfies the precondition is "
        "followed through the command.",
    ),
    "cases": ("Calculation", "Each ket is calculated."),
    "lean": ("Lean", "Lean proves this fact from the theorems named here."),
    "intro": ("For all", "The fact is proved for all values of the variables."),
    "below": ("Derived below", "The lines under it derive this triple."),
}


def rule_text(rule: str) -> tuple[str, str]:
    """The name of a rule and what it says; a theorem has its own name."""
    name = rule.removeprefix(_RULES)
    if rule.startswith(_RULES):
        words = name.replace("_", " ")
        return RULES.get(name, (words[0].upper() + words[1:], ""))
    return _OTHER.get(rule, (short(rule), ""))


def short(name: str) -> str:
    """The last part of a name of Lean."""
    return name.rpartition(".")[2]


@dataclass(frozen=True)
class Reason:
    """Why a line holds: a rule or a theorem, and the numbers of the facts it takes."""

    rule: str
    theorems: tuple[str, ...] = ()
    facts: tuple[str, ...] = ()

    def __str__(self) -> str:
        named = rule_text(self.rule)[0]
        if self.rule == "lean":
            text = "by " + (", ".join(map(short, self.theorems)) or "calculation")
        elif self.rule == "cases":
            text = "by calculation"
        elif self.rule == "below":
            text = "derived below"
        elif self.rule in _OTHER or self.rule.startswith(_RULES):
            text = f"[{named}]"
        else:
            text = f"by {named}"
        return text + "".join(f" ({number})" for number in self.facts)


@dataclass(frozen=True)
class Line:
    """One line of a proof: an assertion, a piece of the program, or a fact that a rule needs."""

    kind: str  # "assertion", "program" or "fact"
    forms: Mapping[str, Layout]  # one for each style
    depth: int = 0
    number: str = ""  # "3" for a step, "3a" for a fact that it needs
    reason: Reason | None = None
    source: tuple[int, int] | None = None  # the lines of the listing
    step: Mapping = field(default_factory=dict, repr=False)

    def __str__(self) -> str:
        return str(self.forms[HOARE])


@dataclass(frozen=True)
class Part:
    """Several steps seen as one, with the states before the first and after the last of them."""

    title: str
    before: Line
    after: Line
    steps: tuple[Line, ...]

    @property
    def number(self) -> str:
        """`1–3`, or `4` for a part of one step."""
        first, last = self.steps[0].number, self.steps[-1].number
        return first if first == last else f"{first}–{last}"

    @property
    def source(self) -> tuple[int, int] | None:
        """The lines of the listing."""
        places = [line.source for line in self.steps if line.source]
        return (min(a for a, _ in places), max(b for _, b in places)) if places else None


def _forms(make: Callable[[], Layout]) -> dict[str, Layout]:
    return {style: styled(style, make) for style in STYLES}


class Proof:
    """The proof of one theorem of Lean, laid out for a reader.

    A notebook shows the interactive page; `print(proof)` gives text, `proof.latex` the outline for
    a paper, and `proof.show()` opens the page in a browser.  `proof.lemmas` holds the proofs of
    the triples that it uses.

    `proof.explain()` asks your own AI agent about it, in a notebook.  The agent answers with
    `proof.annotate`: words of its own beside the steps, and an overview in which several steps are
    one.  The formulas always come from Lean.
    """

    def __init__(
        self,
        data: Mapping,
        holds: str = "",
        comments: Mapping | None = None,
        qubits: int | None = None,
        lean: str = "",
    ):
        """`qubits` tells where the records of a program begin; `lean` is the text of the theorem."""
        self._data = data if qubits is None else with_records(data, qubits)
        self.name: str = data["name"]
        self.holds = holds
        self.lean = lean
        self.comments = dict(comments or {})
        self.summary = ""
        self.parts: tuple[Part, ...] = ()

    @property
    def doc(self) -> str:
        """What the author wrote about the theorem, in the words of the Lean file."""
        return _plain(self._data.get("doc"))

    @cached_property
    def given(self) -> Layout | None:
        """The variables and the hypotheses."""
        return given(self._data)

    @cached_property
    def statement(self) -> Layout:
        """What the theorem says."""
        return write(self._data["judgment"])

    @cached_property
    def _outline(self) -> _Outline:
        return _Outline(self._data)

    @property
    def lines(self) -> tuple[Line, ...]:
        """The program with its assertions, and below it the facts, numbered."""
        return tuple(self._outline.lines)

    @property
    def program(self) -> str:
        """The program of the theorem, in the language `.prog`, for the drawing."""
        return self._outline.listing.text

    @cached_property
    def lemmas(self) -> tuple[Proof, ...]:
        """The triples that the proof rests on, each with its own proof, in the order of use."""
        found: dict[str, Proof] = {}

        def take(lines: tuple[Line, ...]) -> None:
            for line in lines:
                for name in line.reason.theorems if line.reason else ():
                    data = self._data["lemmas"].get(name)
                    if data and "proof" in data and name not in found:
                        found[name] = self._part(name, data)
                        take(found[name].lines)

        take(self.lines)
        return tuple(found.values())

    def _part(self, name: str, data: Mapping) -> Proof:
        shared = {key: self._data[key] for key in ("rules", "lemmas", "definitions")}
        return Proof({**shared, **data, "name": name}, self.holds, self.comments)

    # Words beside the proof

    def annotate(
        self,
        summary: str = "",
        steps: Mapping[int | str, str] | None = None,
        parts: Mapping[str, int | tuple[int, int]] | None = None,
    ) -> Proof:
        """The same proof with comments, which are marked as comments that Lean does not check.

        `summary` says what the proof shows, in a sentence or two.  `steps` gives words for steps by
        their numbers.  `parts` is a shorter version: titles with the first and the last step of
        each part.  The states between the parts are those of the proof.

            proof.annotate(
                "Measuring two qubits moves the state to the third.",
                steps={1: "H splits qubit 1 into two equal branches."},
                parts={"Share a Bell pair": (1, 2), "Measure": (3, 6), "Correct": (7, 8)},
            )
        """
        new = copy(self)
        new.__dict__.pop("lemmas", None)  # they carry the comments, too
        new.summary = summary or self.summary
        new.comments = {**self.comments}
        known = {proof.key(line) for proof in (self, *self.lemmas) for line in proof.lines}
        for number, words in (steps or {}).items():
            key = str(number) if ":" in str(number) else f"{short(self.name)}:{number}"
            if key not in known:
                numbers = ", ".join(line.number for line in self.lines if line.number)
                raise ValueError(f"the proof has no step {number}; its steps are {numbers}")
            new.comments[key] = words
        if parts:
            new.parts = tuple(self._grouped(parts))
        return new

    def _grouped(self, parts: Mapping[str, int | tuple[int, int]]) -> Iterator[Part]:
        lines = self.lines
        end = next((n for n, line in enumerate(lines) if line.kind == "fact"), len(lines))
        top = [n for n in range(end) if lines[n].number and not lines[n].depth]
        numbers = [lines[n].number for n in top]
        if not top:
            raise ValueError("this proof has no steps to group")

        def state(start: int, stop: int) -> Line:
            return [x for x in lines[start:stop] if x.kind == "assertion" and not x.depth][-1]

        at = 0
        for title, steps in parts.items():
            first, last = steps if isinstance(steps, tuple) else (steps, steps)
            wanted = numbers[at] if at < len(numbers) else "none"
            if str(first) != wanted or str(last) not in numbers[at:]:
                raise ValueError(
                    f"the parts cover the steps {', '.join(numbers)} in this order: "
                    f"{title!r} begins at {wanted} and ends at one of them"
                )
            start, at = top[at], numbers.index(str(last)) + 1
            stop = top[at] if at < len(top) else end
            inside = tuple(line for line in lines[start:stop] if line.number)
            yield Part(title, state(0, start), state(start, stop), inside)
        if at < len(numbers):
            raise ValueError(f"the steps from {numbers[at]} on are in no part")

    def explain(self, wish: str = "") -> None:
        """Ask your own AI agent about this proof; it works in the notebook, below the cell."""
        from .notebook import explain

        explain(self, wish)

    def theorem(self, name: str) -> tuple[Layout | None, Layout, str] | None:
        """A rule or a theorem that a line names: its hypotheses, its statement and its comment."""
        data = self._data["rules"].get(name) or self._data["lemmas"].get(name)
        if data is None:
            return None
        return given(data), write(data["judgment"]), _plain(data.get("doc"))

    @cached_property
    def notation(self) -> tuple[tuple[Layout, Layout], ...]:
        """What the signs of the proof stand for, from the definitions in Lean."""
        shown = set(_constants(self._data["judgment"])) | set(_constants(self._data["proof"]))
        found = []
        for name, data in self._data["definitions"].items():
            if name in shown and name in NOTATION and name not in _PLAIN and data:
                if all(_is_written(constant) for constant in _constants(data["meaning"])):
                    found.append((write(data["term"]), write(data["meaning"])))
        return tuple(found)

    # Printing

    def __str__(self) -> str:
        out = [f"Theorem {short(self.name)}. {self.doc}".rstrip(), ""]
        if self.given:
            given = str(self.given)
            out.append(f"  {given[0].upper()}{given[1:]}:")
        out.append(f"    {self.statement}")
        if self.summary:
            out += ["", f"In short (AI comment): {self.summary}"]
        if self.parts:
            wide = max(len(part.number) for part in self.parts) + 2
            out += [
                "",
                f"Overview.  {self.holds}".rstrip(),
                f"  {'':{wide}}  {self.parts[0].before}",
            ]
            for part in self.parts:
                number = f"({part.number})"
                out += [f"  {number:>{wide}}  {part.title}", f"  {'':{wide}}  {part.after}"]
        out += ["", f"Proof.  {self.holds}".rstrip(), *self._text()]
        for lemma in self.lemmas:
            out += ["", f"Lemma {short(lemma.name)}. {lemma.doc}".rstrip(), *lemma._text()]
        signs = {str(sign): what for part in (self, *self.lemmas) for sign, what in part.notation}
        if signs:
            wide = max(map(len, signs))
            out += ["", "Notation"]
            out += [f"  {sign:<{wide}}   means   {what}" for sign, what in signs.items()]
        return "\n".join(out)

    __repr__ = __str__

    def _text(self) -> Iterator[str]:
        bodies = ["    " * line.depth + str(line) for line in self.lines]
        wide = min(64, max(map(len, bodies), default=0))
        for line, body in zip(self.lines, bodies, strict=True):
            number = f"({line.number})" if line.number else ""
            reason = f"   {line.reason}" if line.reason else ""
            yield f"  {number:>4}  {body:<{wide if reason else 0}}{reason}"
            if comment := self.comments.get(self.key(line)):
                yield f"        {'    ' * line.depth}AI: {comment}"

    def key(self, line: Line) -> str:
        """The name of a numbered line, for comments on it."""
        return f"{short(self.name)}:{line.number}"

    @cached_property
    def latex(self) -> str:
        """The outline as an `array` for the mathematical mode, with the package amsmath."""
        rows = []
        for line in self.lines:
            number = f"({line.number})" if line.number else ""
            body = r"\quad " * line.depth + line.forms[HOARE].latex()
            reason = str(line.reason).replace("_", r"\_") if line.reason else ""
            rows.append(rf"{number} & {body} & \text{{{reason}}} \\")
        return "\n".join([r"\begin{array}{rll}", *rows, r"\end{array}"])

    def page(self) -> str:
        """The interactive page, as a web page that needs no other file."""
        from .proof_page import page_state
        from .web import page

        return page("proof", page_state(self))

    def show(self) -> Path:
        """Open the interactive page in a browser."""
        from .web import open_in_browser

        return open_in_browser(self.page(), f"proof-{short(self.name)}")

    def _repr_html_(self) -> str:
        """The interactive page inside a notebook."""
        from .web import frame

        return frame(760, srcdoc=self.page())


class _Outline:
    """Turns a derivation into lines, and its program into a listing."""

    def __init__(self, data: Mapping):
        step = data["proof"]
        self.number = 0
        self.waiting: list[tuple[str, dict]] = []
        self.listing = Listing(data)
        self.lines: list[Line] = []
        if _is_triple(step):
            self.lines = self.follow(step, 0)
        else:
            self.later("", step)
        while self.waiting:
            number, fact = self.waiting.pop(0)
            self.lines.append(self.fact(number, fact))
            if _is_triple(fact):
                self.lines += self.follow(fact, 1)

    def next(self) -> str:
        self.number += 1
        return str(self.number)

    def later(self, number: str, *steps: dict) -> tuple[str, ...]:
        """Numbers for the facts of a step, which are shown below the program."""
        numbers = tuple(number + letter for letter, _ in zip(ascii_lowercase, steps, strict=False))
        self.waiting += zip(numbers, steps, strict=True)
        return numbers

    def fact(self, number: str, step: dict) -> Line:
        judgment, rule = step["judgment"], step["rule"]
        uses = tuple(dict.fromkeys([*step["uses"], *_uses(step["premises"])]))
        if _is_triple(step):
            rule, uses = "below", ()
        return Line(
            "fact",
            _forms(lambda: write(judgment)),
            number=number,
            reason=Reason(rule, uses),
            step=step,
        )

    def follow(self, step: dict, depth: int) -> list[Line]:
        """The lines from the precondition of a triple to its postcondition."""
        before, command, after = step["judgment"]["args"]
        first = self.state(before, depth)
        last = self.state(after, depth)
        premises = step["premises"]

        def word(text: str, source: tuple[int, int] | None = None) -> Line:
            return Line("program", _forms(lambda: keyword(text)), depth, source=source)

        def headed(make, source: tuple[int, int] | None, *facts: dict) -> Line:
            number = self.next()
            reason = Reason(step["rule"], (), self.later(number, *facts))
            return Line("program", _forms(make), depth, number, reason, source, step)

        def implied(line: Line, fact: dict) -> Line:
            number = self.next()
            reason = Reason(step["rule"], (), self.later(number, fact))
            return replace(line, number=number, reason=reason, step={**line.step, **step})

        match step["rule"].removeprefix(_RULES), premises:
            case "seq" | "circuit", [one, two]:
                return self.follow(one, depth) + self.follow(two, depth)[1:]
            case "conseq", [enter, leave, inner]:
                body = self.follow(inner, depth)
                if not _is_trivial(enter):
                    body[0] = implied(body[0], enter)
                    body.insert(0, first)
                if not _is_trivial(leave):
                    body.append(implied(last, leave))
                return body
            case ("meas" | "outcomes") as rule, [*_]:
                if rule == "meas":
                    (one, zero, *facts) = premises
                else:
                    (*facts, one, zero) = premises
                wire = command["args"][0]
                source = self.listing.measure(wire)
                head = headed(lambda: row(*measurement(wire), keyword(" then")), source, *facts)
                with self.listing.block(outcome=1):
                    inner = self.follow(one, depth + 1)
                source = self.listing.otherwise(command["args"][2])
                with self.listing.block(outcome=0):
                    other = self.follow(zero, depth + 1)
                return [first, head, *inner, word("else", source), *other, word("end"), last]
            case "onRecord", [_, _, one]:
                record = command["args"][0]
                head = headed(lambda: row(*condition(record)), self.listing.when(record))
                with self.listing.block():
                    inner = self.follow(one, depth + 1)
                return [first, head, *inner, word("end"), last]
            case (("range" | "forRange"), [{"rule": "intro", "premises": [turn]}]):
                return [first, *self.turns(command, turn, headed, word, depth), last]
            case "loop", [enter, {"rule": "intro", "premises": [turn]}, leave]:
                return [first, *self.turns(command, turn, headed, word, depth, enter, leave), last]
        if step["rule"] == "rewrite" and premises and _reads_alike(step, premises[0]):
            return self.follow(premises[0], depth)
        number = self.next()
        start = self.listing.position
        if step["rule"] == "rewrite" and premises:
            # the program is shown as the premise writes it
            [inner] = premises
            inner_number = number + "a"
            body = self.follow(inner, depth + 1)
            source = (start, self.listing.position - 1)
            reason = Reason("rewrite", tuple(step["uses"]), (inner_number,))
            whole = _forms(lambda: write(command))
            line = Line("program", whole, depth, number, reason, source, step)
            same = Line(
                "fact",
                _forms(lambda: write(inner["judgment"])),
                depth,
                inner_number,
                Reason("below"),
                source,
                inner,
            )
            return [first, line, last, same, *body]
        source = self.listing.command(command)
        reason = Reason(step["rule"], tuple(_named(step)), self.later(number, *premises))
        line = Line("program", _forms(lambda: write(command)), depth, number, reason, source, step)
        return [first, line, last]

    def state(self, predicate: dict, depth: int) -> Line:
        forms = {
            HOARE: styled(HOARE, lambda: braced(predicate)),
            DIRAC: styled(DIRAC, lambda: Marked("assertion", assertion(predicate))),
        }
        return Line("assertion", forms, depth, step={"predicate": predicate})

    def turns(self, command, turn, headed, word, depth, *facts) -> list[Line]:
        """A counted loop with the assertions of one turn."""
        body, _, items = command["args"]
        name, bound = body["body"]["fun"], items["args"][0]
        source = self.listing.loop(name, bound)
        head = headed(lambda: row(*loop(name, bound), keyword(" do")), source, *facts)
        with self.listing.block():
            inner = self.follow(turn, depth + 1)
        return [head, *inner, word("end")]


def _named(step: dict) -> list[str]:
    """The theorem that a step applies, if it applies one."""
    rule = step["rule"]
    return [rule] if rule not in _OTHER and not rule.startswith(_RULES) else []


def _uses(steps: list[dict]) -> Iterator[str]:
    for step in steps:
        yield from step["uses"]
        yield from _uses(step["premises"])


def _plain(doc: str | None) -> str:
    return re.sub(r"\s+", " ", (doc or "").replace("**", "").replace("`", "")).strip()


def given(data: Mapping) -> Layout | None:
    """`for all x ∈ ℕ with x < n`."""
    groups: list[tuple[dict, list[Layout]]] = []
    facts: list[Layout] = []
    for one in data["given"]:
        if one["hypothesis"]:
            facts.append(write(one["type"]))
        elif groups and groups[-1][0] == one["type"]:
            groups[-1][1].append(Name(one["name"]))
        else:
            groups.append((one["type"], [Name(one["name"])]))
    parts: list[Layout] = []
    if groups:
        parts.append(row(Word("for all "), joined([among(names, kind) for kind, names in groups])))
    if facts:
        parts.append(row(Word(" with " if groups else "if "), joined(facts)))
    return row(*parts) if parts else None


def _is_triple(step: dict) -> bool:
    return step["judgment"].get("const") == _TRIPLE and step["rule"] != "lean"


def _reads_alike(one: dict, two: dict) -> bool:
    """Whether two steps prove what a reader sees as the same, such as a sum in another order."""
    return str(write(one["judgment"])) == str(write(two["judgment"]))


def _is_trivial(step: dict) -> bool:
    """Whether a consequence step changes nothing."""
    args = step["judgment"].get("args", [])
    return len(args) == 2 and args[0] == args[1]


def _is_written(name: str) -> bool:
    return name in NOTATION or not name.startswith("FormalRV.") or name in _PLAIN


def _constants(data) -> Iterator[str]:
    """The constants in a term or in a step."""
    if isinstance(data, list):
        for one in data:
            yield from _constants(one)
    elif isinstance(data, dict):
        if "const" in data:
            yield data["const"]
        for one in data.values():
            yield from _constants(one)


__all__ = ["Line", "Part", "Proof", "Reason", "given", "rule_text", "short"]
