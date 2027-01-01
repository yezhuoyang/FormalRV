"""How a compile rewrites a program, one rule at a time.

The front end reports its own steps: `formalrv-qppm --dump` writes `rewriting.json`, which says what
each gate became, which rotations met, and which lines of the `.qppm` each template wrote.  The
steps below the `.qppm` come from the listings themselves (`correspondence.py`).
"""

from __future__ import annotations

import re
from collections.abc import Iterator, Mapping, Sequence
from dataclasses import dataclass, field, replace
from itertools import groupby, islice

from .correspondence import (
    Line,
    Mismatch,
    Operation,
    end_of,
    operations_of,
    pairs_of,
    statements,
    units_of,
)
from .mathematics import Layout, Marked, Name, Number, Script, Sign, broken, joined, row
from .web import Explained, page

STAGES = {
    "dictionary": "Gates become Pauli rotations",
    "merge": "Rotations meet",
    "select": "Rotations become measurements",
    "qec": "Measurements become lattice surgery",
    "sysprog": "Surgery becomes timed system calls",
}


@dataclass(frozen=True)
class Rule:
    """A rewriting rule: its name, what it does, and the theorem of Lean about it."""

    title: str
    words: str
    theorem: str = ""


_MERGE = "FormalRV.QParamPPM.RotMergeSoundness."
_SURGERY = "FormalRV.Compile.Passes.QecSemantics.surgeryBlock_measures"
RULES = {
    "gate": Rule(
        "Gate dictionary",
        "Every gate is a product of rotations about Pauli operators, up to a global phase. A "
        "rotation about P by the angle θ is exp(−iθP).",
        "FormalRV.PauliRotation.gateRots_denote_applyNat",
    ),
    "merge": Rule(
        "Merge",
        "Two equal rotations add their angles.",
        _MERGE + "quantum_same",
    ),
    "cancel": Rule(
        "Cancel",
        "A rotation and its inverse are the identity.",
        _MERGE + "quantum_opposite",
    ),
    "phase": Rule("Global phase", "A half turn is −1, which no measurement can see."),
    "frame": Rule(
        "Pauli frame",
        "A rotation by π/2 is the Pauli operator itself. No operation is needed: a classical "
        "record, the Pauli frame, remembers it.",
    ),
    "quarter": Rule(
        "Quarter turn",
        "A rotation by π/4 is done by measurements. An ancilla starts in |Y+⟩, the product of P "
        "and its Z is measured, and then its X. The two outcomes say whether P has to be put "
        "into the Pauli frame.",
        "FormalRV.QParamPPM.GenericQuarterProduction.quarterCommand_channel",
    ),
    "inject": Rule(
        "Magic state",
        "A rotation by π/8 takes one |T⟩ state. The product of P and the Z of the ancilla is "
        "measured. One of the outcomes leaves a rotation by π/4 to correct, which is done when "
        "it occurs.",
        "FormalRV.QParamPPM.GenericTProduction.positive_channel",
    ),
    "synth": Rule(
        "Synthesis",
        "A smaller angle is approximated by a word of |T⟩ rotations and Clifford gates. The word "
        "is chosen later, and the program states the error that it may have.",
    ),
    "window": Rule(
        "Toffoli template",
        "The rotations of a Toffoli gate are done together, with one |CCZ⟩ state.",
    ),
    "state": Rule(
        "Ancilla state",
        "A code patch is allocated for the ancilla, and a factory delivers the state into it.",
    ),
    "measure": Rule(
        "Lattice surgery",
        "The product of the logical operators is measured by surgery: the patches are merged, "
        "the syndrome is extracted for d rounds and decoded, and the patches are split again. "
        "The parity of the new checks is the outcome.",
        _SURGERY,
    ),
    "update": Rule(
        "Frame update",
        "The Pauli operator goes into the classical record of its patch. No qubit is touched.",
    ),
    "gadget": Rule(
        "Measurement gadget",
        "The operations of the gadget are compiled one by one, in the same order.",
    ),
    "call": Rule("Call", "The gadget is compiled once, and the call stays a call."),
}
_SYSTEM = {
    "state": "Physical qubits are requested for the patch, and the call to the factory waits for "
    "the state.",
    "measure": "The merge becomes physical operations: the bridge qubits are prepared, the new "
    "checks are measured round by round with the rounds of the patches, and the decoder is "
    "called. Patches that wait get rounds of their own.",
    "update": "The decoder's answer is combined with the Pauli frame, one update for each patch.",
}


@dataclass(frozen=True)
class Row:
    """A line of the program between two rules."""

    id: int
    depth: int
    text: str
    source: tuple[int, ...] = ()


@dataclass(frozen=True)
class Part:
    """An operation of a gadget: what it is, and its lines in a layer and in the next."""

    rule: str
    what: Layout
    upper: tuple[int, int]
    lower: tuple[int, int]
    start: int | None = None  # in ns, on the machine


@dataclass(frozen=True)
class Step:
    """One use of a rule."""

    number: int
    stage: str
    rule: str
    before: Layout
    after: Layout
    words: str = ""  # what the rule did here
    past: tuple[Layout, ...] = ()  # the rotations between two that meet
    source: tuple[int, ...] = ()  # the lines of the source it goes back to
    takes: tuple[int, ...] = ()  # the rows that go
    gives: tuple[Row, ...] = ()  # the rows that come in the place of the first
    parts: tuple[Part, ...] = ()  # below the `.qppm`, the operations in turn
    comment: str = ""

    def __str__(self) -> str:
        return f"{self.before}  ⟶  {self.after}"


@dataclass(frozen=True)
class Body:
    """The program or one gadget, and the rules that rewrote it."""

    name: str
    kind: str
    head: str = ""
    rows: tuple[Row, ...] = ()
    steps: tuple[Step, ...] = ()
    places: Mapping[str, tuple[int, int]] = field(default_factory=dict)


@dataclass(frozen=True, repr=False)
class Rewriting(Explained):
    """Every step of a compile, body by body; the program comes first.

    A notebook shows the interactive page, and `print(done.rewriting)` gives text.
    `done.rewriting.explain()` asks your own AI agent about it, in a notebook; the agent answers
    with `annotate`.  The steps always come from the compiler.
    """

    bodies: tuple[Body, ...]
    layers: Mapping[str, str] = field(repr=False)
    summary: str = ""

    def __str__(self) -> str:
        out = [f"In short (AI comment): {self.summary}", ""] if self.summary else []
        for body in self.bodies:
            out.append(f"{body.kind} {body.name}")
            wide = len(str(len(body.steps))) + 2
            stage = ""
            for step in body.steps:
                if step.stage != stage:
                    stage = step.stage
                    out.append(f" {STAGES[stage]}")
                where = f"line{'s' * (len(step.source) > 1)} {', '.join(map(str, step.source))}"
                out.append(
                    f"  {f'({step.number})':>{wide}}  {step}    "
                    f"[{RULES[step.rule].title}{'; ' + where if step.source else ''}]"
                )
                if step.comment:
                    out.append(f"  {'':{wide}}  AI comment: {step.comment}")
            out.append("")
        return "\n".join(out).rstrip()

    __repr__ = __str__

    def page_state(self) -> dict:
        """What `web/page/rewriting.js` shows."""
        used = {step.rule for body in self.bodies for step in body.steps}
        used |= {part.rule for body in self.bodies for step in body.steps for part in step.parts}
        return {
            "summary": self.summary,
            "stages": STAGES,
            "rules": {key: vars(rule) for key, rule in RULES.items() if key in used},
            "bodies": [_body_state(body) for body in self.bodies],
            "layers": self.layers,
        }

    @property
    def _title(self) -> str:
        return f"compilation of {self.bodies[0].name or 'the program'}"

    def page(self) -> str:
        """The interactive page, as a web page that needs no other file."""
        return page("rewriting", self.page_state())

    def annotate(self, summary: str = "", steps: Mapping[int | str, str] | None = None):
        """The same steps with comments, which are marked as comments.

        `steps` gives words for steps of the program by their numbers, and for those of a gadget by
        its name and the number: `{4: "...", "adder:2": "..."}`.
        """
        words = {str(key): text for key, text in (steps or {}).items()}
        bodies = []
        for at, body in enumerate(self.bodies):
            told = []
            for step in body.steps:
                named = words.pop(f"{body.name}:{step.number}", "")
                plain = words.pop(str(step.number), "") if at == 0 else ""
                told.append(replace(step, comment=named or plain or step.comment))
            bodies.append(replace(body, steps=tuple(told)))
        if words:
            raise ValueError(f"there is no step {', '.join(words)} in this compile")
        return replace(self, bodies=tuple(bodies), summary=summary or self.summary)


def _body_state(body: Body) -> dict:
    return {
        "name": body.name,
        "kind": body.kind,
        "head": body.head,
        "places": body.places,
        "rows": [_row_state(one) for one in body.rows],
        "steps": [_step_state(step) for step in body.steps],
    }


def _row_state(one: Row) -> dict:
    return {"id": one.id, "depth": one.depth, "text": one.text}


def _step_state(step: Step) -> dict:
    return {
        "number": step.number,
        "stage": step.stage,
        "rule": step.rule,
        "before": _math(step.before),
        "after": _math(step.after),
        "words": step.words,
        "past": [_math(one) for one in step.past],
        "comment": step.comment,
        "source": step.source,
        "takes": step.takes,
        "gives": [_row_state(one) for one in step.gives],
        "parts": [
            {
                "rule": part.rule,
                "what": _math(part.what),
                "upper": part.upper,
                "lower": part.lower,
                "start": part.start,
                "words": (step.stage == "sysprog" and _SYSTEM.get(part.rule))
                or RULES[part.rule].words,
            }
            for part in step.parts
        ],
    }


def _math(layout: Layout) -> str:
    return " ".join(f"<math>{one.mathml()}</math>" for one in broken(layout))


# Mathematics

_PAULI = re.compile(r"([XYZ])\s+(\w+)\[([^\]]*)\]")


def _index(text: str) -> Layout:
    parts = [
        Number(one) if one.isdigit() else Name(one) if one[0].isalpha() else Sign(one)
        for one in re.findall(r"\d+|[^\W\d]\w*|\S", text)
    ]
    return parts[0] if len(parts) == 1 else row(*parts)


def _axis(text: str) -> Layout:
    """`Z q[0] X q[1]` as Z₀X₁; an ancilla's index is primed."""
    factors = []
    for letter, register, index in _PAULI.findall(text):
        place = _index(index)
        low = place if register == "q" else Name("anc")
        factors.append(Script(Marked("wire", Name(letter)), low=low))
    return row(*factors)


def _angle(negative: bool, depth: str) -> Layout:
    if depth.isdigit():
        size = 2 ** int(depth)
        plain = row(Name("π"), "/", Number(str(size))) if size > 1 else Name("π")
    else:
        plain = row(Name("π"), "/", Script(Number("2"), high=_index(depth)))
    return row("−", plain) if negative else plain


def _rotation(one: Mapping) -> Layout:
    """The rotation about a Pauli operator: R with the operator below it, and the angle."""
    angle = _angle(one["negative"], one["depth"])
    return row(Script(Name("R"), low=_axis(one["axis"])), "(", angle, ")")


def _rotation_text(one: Mapping) -> str:
    depth = one["depth"]
    power = depth if depth.isdigit() else f"({depth})"
    return f"rot {one['axis']} by {'-' * one['negative']}pi/2^{power}"


_GATE = re.compile(r"^(?:ctrl (.+?): )?(\w+)\((.*)\)$")
_TURNS = {"0": "Z", "1": "S", "2": "T"}  # `Rz(q, j)` is Z, S† and T† for these `j`


def _parts_of_gate(text: str) -> tuple[str, str, list[str]]:
    """The control of a gate, its name and its arguments."""
    [(control, name, inner)] = _GATE.findall(text)
    return control, name, _arguments(inner)


def _gate(text: str) -> Layout:
    """`CX(0, 1)` as CX₀,₁."""
    control, name, args = _parts_of_gate(text)
    turn: tuple[Layout | str, ...] = ()
    if name == "Rz" and not control and args[1] in _TURNS:
        dagger = Sign("†") if args[1] != "0" else None
        return Script(Marked("gate", Name(_TURNS[args[1]])), low=_index(args[0]), high=dagger)
    if name == "Rz":
        turn = ("(", _index(args.pop()), ")")
    wires = joined([_index(one) for one in ([control] if control else []) + args], ",")
    return row(Script(Marked("gate", Name(f"C{name}" if control else name)), low=wires), *turn)


def _arguments(text: str) -> list[str]:
    parts, depth, start = [], 0, 0
    for at, sign in enumerate(text):
        depth += (sign in "([{") - (sign in ")]}")
        if sign == "," and not depth:
            parts.append(text[start:at].strip())
            start = at + 1
    return [*parts, text[start:].strip()]


def _gate_row(text: str) -> str:
    """A gate as a statement that the drawings of `.qppm` know."""
    control, name, args = _parts_of_gate(text)
    if name == "Rz" and not control and args[1] in _TURNS:
        name, args = _TURNS[args[1]] + "dg" * (args[1] != "0"), args[:1]
    if name == "Rz" or control:
        wires = [f"q[{one}]" for one in ([control] if control else []) + args[:-1]]
        return f"{'C' * bool(control)}{name}({', '.join([*wires, args[-1]])})"
    return f"gate {name} {', '.join(f'q[{one}]' for one in args)}"


# The front end's own report


@dataclass(eq=False)
class _Origin:
    """The statement or the template that wrote some lines, as mathematics, and its source lines."""

    source: tuple[int, ...] = ()
    what: Layout | None = None


class _Front:
    """The steps of one body from its gates to the lines of the `.qppm`."""

    def __init__(self, report: Mapping, source: Line | None, target: Line, text: list[str]):
        self.steps: dict[str, list[Step]] = {"dictionary": [], "merge": [], "select": []}
        self.rows: list[Row] = []
        self.origin: dict[int, _Origin] = {}  # what a line of the `.qppm` goes back to
        self._ids = iter(range(1, 1_000_000))
        end = end_of(target)
        self._lines = iter([(n, text[n - 1]) for n in range(target.last + 1, end + 1)])
        numbers = statements(source) if source else []
        wanted = _count_statements(report["steps"])
        self._numbers = iter(numbers if len(numbers) == wanted else [None] * wanted)
        self.follow(report["steps"], 0)
        left = [line for _, line in self._lines if line.strip()]
        if left:
            raise Mismatch(f"no rule wrote {left[0].strip()!r}")

    def _taken(self, count: int, source: tuple[int, ...]) -> list[tuple[int, str]]:
        """The next lines of the `.qppm`."""
        out = list(islice(self._lines, count))
        if len(out) != count:
            raise Mismatch("the report has more lines than the program")
        origin = _Origin(source)
        self.origin.update((number, origin) for number, _ in out)
        return out

    def _source(self) -> tuple[int, ...]:
        number = next(self._numbers)
        return () if number is None else (number,)

    def _row(self, line: str, source: tuple[int, ...], *, deeper: int = 0) -> Row:
        depth = (len(line) - len(line.lstrip())) // 2 - 1 + deeper
        return Row(next(self._ids), depth, line.strip(), source)

    def follow(self, steps: Sequence[Mapping], depth: int) -> None:
        for step in steps:
            if "gates" in step:
                self.run(step, depth)
                continue
            source = self._source()
            if "body" in step and "else" in step and not _length([step]):
                self.follow([*step["body"], *step["else"]], depth + 1)
                continue
            self.rows += [self._row(line, source) for _, line in self._taken(step["lines"], source)]
            if "body" in step:
                self.follow(step["body"], depth + 1)
                if "else" in step:
                    if _length(step["body"]) and _length(step["else"]):
                        self.rows += [self._row(line, ()) for _, line in self._taken(1, ())]
                    self.follow(step["else"], depth + 1)

    def _step(self, stage: str, rule: str, before: Layout, after: Layout, **rest) -> None:
        self.steps[stage].append(Step(0, stage, rule, before, after, **rest))

    def run(self, run: Mapping, depth: int) -> None:
        """A stretch of gates between two measurements."""
        rows: dict[int, Row] = {}
        known: dict[int, Mapping] = {}
        for gate in run["gates"]:
            source = self._source()
            start = Row(next(self._ids), depth, _gate_row(gate["text"]), source)
            self.rows.append(start)
            for one in gate["rotations"]:
                known[one["id"]] = one
                rows[one["id"]] = Row(next(self._ids), depth, _rotation_text(one), source)
            made = [rows[one["id"]] for one in gate["rotations"]]
            self._step(
                "dictionary",
                "gate",
                _gate(gate["text"]),
                joined([_rotation(one) for one in gate["rotations"]], "\u2009"),
                source=source,
                takes=(start.id,),
                gives=tuple(made),
            )
        for meeting in run["meetings"]:
            pair = [rows[meeting["left"]], rows[meeting["right"]]]
            source = tuple(sorted({n for one in pair for n in one.source}))
            into = meeting["into"]
            after: Layout = Number("1")
            gives: tuple[Row, ...] = ()
            if into:
                known[into["id"]] = into
                rows[into["id"]] = Row(next(self._ids), depth, _rotation_text(into), source)
                after, gives = _rotation(into), (rows[into["id"]],)
            self._step(
                "merge",
                "merge" if into else "cancel",
                row(_rotation(known[meeting["left"]]), " · ", _rotation(known[meeting["right"]])),
                after,
                past=tuple(_rotation(known[one]) for one in meeting["past"]),
                source=source,
                takes=tuple(one.id for one in pair),
                gives=gives,
            )
        whole = tuple(sorted({n for one in rows.values() for n in one.source}))
        together = tuple(one.id for one in rows.values())
        for choice in run["choices"]:
            of = choice["of"]
            source = rows[of].source if of else whole
            lines = self._taken(choice["lines"], source)
            if of is None:
                # Templates for several rotations: the report does not say which took which.
                takes, together = together, ()
                before: Layout = Name("Toffoli")
            else:
                takes, before = (rows[of].id,), _rotation(known[of])
            rule = choice["rule"]
            work = _template(rule, known.get(of), [line.strip() for _, line in lines])
            if lines:
                self.origin[lines[0][0]].what = work
            self._step(
                "select",
                rule if rule in RULES else "quarter" if rule == "quarter-x" else "window",
                before,
                work,
                words=_cost(choice),
                source=source,
                takes=takes,
                gives=tuple(self._row(line, source) for _, line in lines),
            )


def _count_statements(steps: Sequence[Mapping]) -> int:
    total = 0
    for step in steps:
        if "gates" in step:
            total += len(step["gates"])
        else:
            total += 1 + _count_statements([*step.get("body", ()), *step.get("else", ())])
    return total


def _length(steps: Sequence[Mapping]) -> int:
    """The lines of the `.qppm` that some steps wrote; an `if` prints no arm that is empty."""
    total = 0
    for step in steps:
        if "gates" in step:
            total += sum(choice["lines"] for choice in step["choices"])
        elif "else" in step:
            yes, no = _length(step["body"]), _length(step["else"])
            total += 2 + yes + no if yes and no else 1 + yes + no if yes or no else 0
        else:
            total += step["lines"] + _length(step.get("body", ()))
    return total


def _cost(choice: Mapping) -> str:
    if not choice["ancillas"]:
        return ""
    states = f"{choice['ancillas']} ancilla{'s' * (choice['ancillas'] > 1)}"
    return f"It is given {states} and {choice['records']} records of its own."


def _template(rule: str, rotation: Mapping | None, lines: list[str]) -> Layout:
    """What the template does, in the order of time."""
    if rule == "phase":
        return Number("1")
    if rotation is None or rule == "synth":
        return Sign(f"{len(lines)} statement{'s' * (len(lines) != 1)}")
    if rule == "frame":
        return row(_axis(rotation["axis"]), " in the frame")
    parts: list[Layout] = []
    for line in lines:
        if line.startswith("prepare "):
            ket = line.removeprefix("prepare ").partition(" -> ")[0]
            parts.append(row(Marked("ket", Sign(ket.replace(">", "⟩")))))
        elif line.startswith("measure "):
            parts.append(row(Script(Name("M"), low=_axis(_measured(line)))))
    return joined(parts[:3], " ; ") if parts else Sign("nothing")


def _measured(line: str) -> str:
    """The operator that a statement measures; the ancilla's own index says nothing here."""
    return re.sub(r"anc\[[^\]]*\]", "anc[]", line[len("measure ") :].rsplit(" -> ", 1)[0])


# All of it


def read_rewriting(trace: Mapping) -> Rewriting | None:
    """The steps of a compile, from its record; None for a program that has none."""
    layers = trace["layers"]
    if "qppm" not in layers:
        return None
    reports = (stage.get("rewriting") for stage in trace["stages"])
    report: Sequence[Mapping] = next(filter(None, reports), ())
    sources = units_of(layers["prog"]) if "prog" in layers else {}
    targets = {layer: units_of(text) for layer, text in layers.items() if layer != "prog"}
    names = {name for _, name in targets["qppm"]}
    told = {}
    for one in report:
        kind, _, name = one["name"].rpartition(" ")
        told[kind or "gadget", name] = one
    bodies = []
    for (kind, name), target in targets["qppm"].items():
        # The compiled program has no name; the source's one is kept.
        own = (kind, name)
        if kind == "program":
            own = next((one for one in told if one[0] == kind), own)
        front = None
        if own in told:
            source = sources.get(own) or sources.get((kind, ""))
            front = _Front(told[own], source, target, layers["qppm"].split("\n"))
        steps = [step for part in front.steps.values() for step in part] if front else []
        units = {layer: found.get((kind, name)) for layer, found in targets.items()}
        steps += _lower(layers, units, names, front.origin if front else {})
        bodies.append(
            Body(
                "" if own[1] == "program" else own[1],
                kind,
                target.text,
                tuple(front.rows) if front else (),
                tuple(replace(step, number=n) for n, step in enumerate(steps, 1)),
                {layer: (one.first, end_of(one)) for layer, one in units.items() if one},
            )
        )
    bodies.sort(key=lambda body: body.kind != "program")
    if not any(body.steps for body in bodies):
        return None
    return Rewriting(tuple(bodies), layers)


def _lower(
    layers: Mapping[str, str],
    units: Mapping[str, Line | None],
    names: set[str],
    origin: Mapping[int, _Origin],
) -> Iterator[Step]:
    """The steps from `.qppm` to `.qec` and on to `.sysprog`: one for each template."""
    above = "qppm"
    known: dict[int, tuple[Layout, _Origin]] = {}
    text = layers[above].split("\n")
    for below in ("qec", "sysprog"):
        one, other = units.get(above), units.get(below)
        if not one or not other:
            return
        try:
            operations = [
                operations_of(layer, unit.inside, names)
                for layer, unit in ((above, one), (below, other))
            ]
            pairs = [pair for pair in pairs_of(*operations) if pair[0].kind != "block"]
        except Mismatch:
            return
        if above == "qppm":
            known = {
                one.first: (_operation(one, text), origin.get(one.last) or _Origin())
                for one, _ in pairs
            }
        lines = layers[below].split("\n")
        for _, group in groupby(pairs, key=lambda pair: id(known[pair[0].first][1])):
            parts = tuple(
                Part(
                    one.kind,
                    known[one.first][0],
                    (one.first, one.last),
                    (other.first, other.last),
                    _start(lines[other.first - 1]),
                )
                for one, other in group
            )
            whence = known[parts[0].upper[0]][1]
            yield Step(
                0,
                below,
                parts[0].rule if len(parts) == 1 else "gadget",
                whence.what or joined([part.what for part in parts], " ; "),
                _spent(parts, below),
                source=whence.source,
                parts=parts,
            )
        known, above = {other.first: known[one.first] for one, other in pairs}, below


def _operation(one: Operation, text: Sequence[str]) -> Layout:
    """An operation of a `.qppm`."""
    return statement(text[(one.last if one.kind == "update" else one.first) - 1])


def statement(line: str) -> Layout:
    """A statement of a `.qppm` as mathematics."""
    text = line.strip()
    if state := re.match(r"prepare \|(.*?)>", text):
        return Marked("ket", Sign(f"|{state[1]}⟩"))
    if text.startswith("measure "):
        return row(Script(Name("M"), low=_axis(_measured(text))))
    if text.startswith("frame "):
        return row(_axis(text), " in the frame")
    return Sign(text.split(" @")[0])


def _start(line: str) -> int | None:
    """The time that a system call states, if it is a number."""
    said = re.match(r"\s*@(\d+) ns", line)
    return int(said[1]) if said else None


def _spent(parts: Sequence[Part], layer: str) -> Layout:
    count = sum(part.lower[1] - part.lower[0] + 1 for part in parts)
    said = f"{count} line{'s' * (count != 1)} of .{layer}"
    starts = [part.start for part in parts if part.start is not None]
    return Sign(said + (f", from {min(starts):,} ns" if starts else ""))
