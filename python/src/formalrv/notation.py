"""How a term of Lean is written as mathematics.

The terms are the data of `FormalRV/QParamSpec/Hoare/Derivation.lean`. A constant that has no
notation here is written as a function with its arguments, so nothing of a statement is left out.

There are two styles: `HOARE`, with assertions between braces as in a textbook on programming
languages, and `DIRAC`, with states and projectors as in a textbook on quantum computing.
"""

from __future__ import annotations

from collections.abc import Callable
from contextvars import ContextVar
from itertools import pairwise

from .kets import ket, polynomial, superposition
from .mathematics import (
    Fraction,
    Layout,
    Marked,
    Name,
    Number,
    Root,
    Row,
    Rows,
    Script,
    Sign,
    Word,
    joined,
    row,
)

HOARE, DIRAC = "hoare", "dirac"
_style: ContextVar[str] = ContextVar("style", default=HOARE)

# How tightly the outermost sign of a layout binds; an argument that binds less gets parentheses.
OPEN, IMPLIES, OR, AND, NOT, RELATION, SUM, PRODUCT, POWER, CLOSED = range(10)
Written = tuple[Layout, int]

_CORE = "FormalRV.Core."
_HOARE = "FormalRV.QParamSpec.Hoare."
_SETS = {"Nat": "ℕ", "Int": "ℤ", "Real": "ℝ", "Complex": "ℂ", "Rat": "ℚ"}
_WORDS = {"True": "true", "False": "false", "Bool.true": "true", "Bool.false": "false"}
_INFIX = {
    "LT.lt": ("<", RELATION),
    "LE.le": ("≤", RELATION),
    "GT.gt": (">", RELATION),
    "GE.ge": ("≥", RELATION),
    "Eq": ("=", RELATION),
    "Ne": ("≠", RELATION),
    "Membership.mem": ("∈", RELATION),
    "And": ("∧", AND),
    "Or": ("∨", OR),
    "Iff": ("⇔", IMPLIES),
    "HAdd.hAdd": ("+", SUM),
    "HAppend.hAppend": ("++", SUM),
    "HMod.hMod": ("mod", PRODUCT),
}
_GATES = {
    f"{_CORE}BaseUCom.{gate}": gate.replace("DAG", "†")
    for gate in "H X Y Z S T SDAG TDAG CNOT CZ SWAP CCX CCZ".split()
}
_SAME = {
    *("Nat.cast", "Int.cast", "Rat.cast", "Real.ofReal", "Complex.ofReal", "Fin.val", "Fin.mk"),
}

NOTATION: dict[str, Callable[..., Written]] = {}


def notation(*names: str):
    """The writer of these constants; it gets their arguments."""

    def keep(writer):
        for name in names:
            NOTATION[name] = writer
        return writer

    return keep


def write(term: dict) -> Layout:
    """A term as mathematics."""
    return _write(term)[0]


def styled(style: str, make: Callable[[], Layout]) -> Layout:
    """What `make` writes, in one of the two styles."""
    token = _style.set(style)
    try:
        return make()
    finally:
        _style.reset(token)


def _inside(term: dict, least: int) -> Layout:
    """A term in a place that needs a binding of at least `least`."""
    layout, binds = _write(term)
    return layout if binds >= least else row("(", layout, ")")


def _call(head: Layout, args: list[dict]) -> Written:
    if not args:
        return head, CLOSED
    return row(head, "(", joined([write(arg) for arg in args]), ")"), CLOSED


def _write(term: dict) -> Written:
    match term:
        case {"var": name}:
            return Name(name), CLOSED
        case {"num": number}:
            return Number(str(number)), CLOSED
        case {"str": text}:
            return Word(f"“{text}”"), CLOSED
        case {"apply": head, "args": args}:
            return _call(_inside(head, CLOSED), args)
        case {"fun": _, "body": _}:
            names, body = [], term
            while "fun" in body:
                names.append(Name(body["fun"]))
                body = body["body"]
            return row(joined(names), " ↦ ", write(body)), OPEN
        case {"all": _, "type": _, "body": _}:
            return _for_all("∀", term), OPEN
        case {"if": condition, "then": result}:
            return row(_inside(condition, OR), " ⇒ ", _inside(result, IMPLIES)), IMPLIES
        case {"from": source, "to": target}:
            return row(_inside(source, OR), " → ", _inside(target, IMPLIES)), IMPLIES
        case {"const": name, "args": args}:
            return _constant(name, args, term.get("on", ""))
    raise ValueError(f"not a term: {term}")


def _for_all(sign: str, term: dict) -> Layout:
    """A quantifier over as many variables as follow each other."""
    groups: list[tuple[dict, list[Layout]]] = []
    while "all" in term:
        if groups and groups[-1][0] == term["type"]:
            groups[-1][1].append(Name(term["all"]))
        else:
            groups.append((term["type"], [Name(term["all"])]))
        term = term["body"]
    bound = [among(names, kind) for kind, names in groups]
    return row(sign, joined(bound), ". ", write(term))


def among(names: list[Layout], kind: dict) -> Layout:
    """Variables and what they range over; a state is known by its letter."""
    if kind.get("const") == _CORE + "DensityMat":
        return joined(names)
    return row(joined(names), " ∈ " if kind.get("const") in _SETS else " : ", write(kind))


def _constant(name: str, args: list[dict], on: str) -> Written:
    if name in _SAME and len(args) == 1:
        return _write(args[0])
    if name in NOTATION:
        written = NOTATION[name](*args) if _fits(NOTATION[name], args) else None
        if written:
            return written
    if name in _GATES and args:
        gate = Script(Name(_GATES[name]), joined([write(arg) for arg in args], ","))
        return Marked("gate", gate), CLOSED
    if name in _INFIX and len(args) == 2:
        sign, binds = _INFIX[name]
        left, right = args if name != "Membership.mem" else reversed(args)
        return row(_inside(left, binds), f" {sign} ", _inside(right, binds + 1)), binds
    if name == "HMul.hMul" and len(args) == 2:
        sign = "\u2009" if on == "matrix" else " · "
        return row(_inside(args[0], PRODUCT), sign, _inside(args[1], POWER)), PRODUCT
    if name == "HSub.hSub" and len(args) == 2:
        sign = " ∸ " if on == "Nat" else " − "
        return row(_inside(args[0], SUM), sign, _inside(args[1], PRODUCT)), SUM
    if name == "HDiv.hDiv" and len(args) == 2:
        quotient = Fraction(write(args[0]), write(args[1]))
        return (row("⌊", quotient, "⌋"), CLOSED) if on in ("Nat", "Int") else (quotient, POWER)
    if name in _SETS and not args:
        return Name(_SETS[name]), CLOSED
    if name in _WORDS and not args:
        return Word(_WORDS[name]), CLOSED
    short = Name(name.rpartition(".")[2])
    return _call(short, args)


def _fits(writer: Callable, args: list[dict]) -> bool:
    count = writer.__code__.co_argcount
    return len(args) in (count, count - len(writer.__defaults__ or ()))


@notation("HPow.hPow")
def _power(base: dict, exponent: dict) -> Written:
    return Script(_inside(base, CLOSED), high=write(exponent)), POWER


@notation("HSMul.hSMul")
def _scaled(number: dict, term: dict) -> Written:
    return row(_inside(number, PRODUCT), "\u2009", _inside(term, POWER)), PRODUCT


@notation("Real.sqrt")
def _root(term: dict) -> Written:
    return Root(write(term)), CLOSED


@notation("List.sum")
def _list_sum(items: dict) -> Written | None:
    match items:
        case {"const": "List.map", "args": [{"fun": name, "body": body}, of]}:
            under = row(Name(name), " ∈ ", write(of))
            return row(Script(Sign("∑"), under), "\u2009", _inside(body, PRODUCT)), SUM
    return None


@notation("Prod.fst")
def _first(pair: dict) -> Written:
    return Script(_inside(pair, CLOSED), Number("1")), CLOSED


@notation("Prod.snd")
def _second(pair: dict) -> Written:
    return Script(_inside(pair, CLOSED), Number("2")), CLOSED


@notation("Neg.neg")
def _minus(term: dict) -> Written:
    return row("−", _inside(term, PRODUCT)), SUM


@notation("Not")
def _not(term: dict) -> Written:
    return row("¬", _inside(term, NOT)), NOT


@notation("Exists")
def _exists(body: dict) -> Written:
    if "fun" not in body:
        return row("∃ ", write(body)), OPEN
    return row("∃", Name(body["fun"]), ". ", write(body["body"])), OPEN


@notation("Matrix.conjTranspose", "Star.star")
def _dagger(term: dict) -> Written:
    return Script(_inside(term, CLOSED), high=Sign("†")), POWER


@notation("ite")
def _choice(condition: dict, yes: dict, no: dict) -> Written:
    words = Word("if "), write(condition), Word(" then "), write(yes), Word(" else "), write(no)
    return Row(words), OPEN


@notation("Prod.mk")
def _pair(first: dict, second: dict) -> Written:
    return row("(", write(first), ", ", write(second), ")"), CLOSED


@notation("List.nil")
def _empty() -> Written:
    return row("[ ]"), CLOSED


@notation("List.cons")
def _list(first: dict, rest: dict) -> Written:
    items = [write(first)]
    while rest.get("const") == "List.cons":
        items.append(write(rest["args"][0]))
        rest = rest["args"][1]
    if rest.get("const") == "List.nil":
        return row("[", joined(items), "]"), CLOSED
    return row(joined(items, " :: "), " :: ", _inside(rest, SUM)), SUM


@notation("List.length")
def _length(items: dict) -> Written:
    return row("|", write(items), "|"), CLOSED


@notation("Norm.norm")
def _norm(term: dict) -> Written:
    return row("‖", write(term), "‖"), CLOSED


def _bit(term: dict) -> Layout:
    known = {"Bool.true": Number("1"), "Bool.false": Number("0")}
    return known.get(term.get("const")) or write(term)


def _ket(bit: dict) -> Layout:
    return row("|", _bit(bit), "⟩")


@notation(_CORE + "BaseUCom.proj")
def _projector(wire: dict, dim: dict, bit: dict) -> Written:
    value = _bit(bit)
    return Script(row("|", value, "⟩⟨", value, "|"), write(wire)), CLOSED


@notation(_CORE + "uc_eval", _CORE + "BaseCom.c_eval")
def _meaning(command: dict, state: dict | None = None) -> Written:
    brackets = row("⟦", write(command), "⟧")
    return (row(brackets, "(", write(state), ")") if state else brackets), CLOSED


@notation("FormalRV.QParamPPM.MeasureResetCore.SuppAt")
def _wire_is(dim: dict, wire: dict, bit: dict, state: dict | None = None) -> Written:
    if _style.get() == DIRAC:
        shown = _inside(state, PRODUCT) if state else Name("ρ")
        projector = _projector(wire, dim, bit)[0]
        return row(projector, "\u2009", shown, "\u2009", projector, " = ", shown), RELATION
    said = row(_inside(wire, SUM), " = ", _ket(bit))
    return (row(_inside(state, SUM), " ⊨ ", said) if state else said), RELATION


def _items(term: dict) -> list[dict] | None:
    """The elements of a list that is written out."""
    out = []
    while term.get("const") == "List.cons":
        out.append(term["args"][0])
        term = term["args"][1]
    return out if term.get("const") == "List.nil" else None


@notation(_HOARE + "kets")
def _kets(dim: dict, power: dict, terms: dict, qubits: dict | None = None) -> Written | None:
    read = _state(power, terms, qubits)
    if read is None:
        return None
    state, records = read
    if not records:
        return state, SUM
    held = row("(", state, ")") if _is_sum(state) else state
    return row(held, "\u2009", Script(ket(records), low=Name("c"))), PRODUCT


def _is_sum(layout: Layout) -> bool:
    """Whether a plus or a minus stands outside all brackets."""
    depth = 0
    for before, sign in pairwise(str(layout)):
        depth += (before in "([") - (before in ")]")
        if depth == 0 and before == " " and sign in "+−":
            return True
    return False


def _state(power: dict, terms: dict, qubits: dict | None) -> tuple[Layout, str] | None:
    """A superposition of the qubits, and the bits that the records behind them hold."""
    pairs = _items(terms)
    if pairs is None or "num" not in power:
        return None
    found = []
    for pair in pairs:
        if pair.get("const") != "Prod.mk":
            return None
        coefficient, bits = pair["args"]
        word = _word(bits)
        if word is None:
            return None
        found.append((polynomial(coefficient, lambda term: str(write(term))), word))
    found.sort(key=lambda term: term[1])
    records = {word[qubits["num"] :] for _, word in found} if qubits else {""}
    if len(records) != 1:
        return superposition(power["num"], found), ""
    [held] = records
    split = [(poly, word[: len(word) - len(held)]) for poly, word in found]
    return superposition(power["num"], split), held


def _word(bits: dict) -> str | None:
    values = _items(bits)
    known = {"Bool.true": "1", "Bool.false": "0"}
    word = [known.get(value.get("const", "")) for value in values or []]
    return "".join(word) if values and all(word) else None  # type: ignore[arg-type]


@notation(_HOARE + "ket")
def _basis_ket(dim: dict, bits: dict) -> Written:
    word = _word(bits)
    return row("|", Number(word) if word else write(bits), "⟩"), CLOSED


@notation(_HOARE + "omega")
def _omega() -> Written:
    return Name("ω"), CLOSED


@notation("Complex.I")
def _imaginary() -> Written:
    return Name("i"), CLOSED


@notation(_HOARE + "Ensemble")
def _ensemble(states: dict, state: dict | None = None) -> Written | None:
    kets = _items(states)
    if kets is None:
        return None
    lines: list[tuple[str, Layout]] = []
    for n, one in enumerate(kets, 1):
        read = _state(*one["args"][1:3], one["args"][3] if len(one["args"]) > 3 else None)
        state_, records = read or (write(one), "")
        if records:  # the records tell the kets apart
            named = row(Name("c"), " = ", Number(records), " : ", "|", Name("ψ"), "⟩")
        elif len(kets) == 1:
            named = row("|", Name("ψ"), "⟩")
        else:
            named = row("|", Script(Name("ψ"), Number(str(n))), "⟩")
        lines.append((records, row(named, " = ", state_)))
    shown = [line for _, line in sorted(lines, key=lambda line: line[0])]
    if not shown:
        shown = [Word("no outcome is possible")]
    named = shown[0] if len(shown) == 1 else Rows(tuple(shown))
    return (row(_inside(state, SUM), " ⊨ ", named) if state else named), RELATION


@notation(_HOARE + "Takes")
def _takes(matrix: dict, before: dict, after: dict) -> Written:
    old, new = _items(before), _items(after)
    if old is None or new is None:
        return row(write(matrix), " : ", write(before), " ↦ ", write(after)), RELATION
    images: list[dict | None] = [*new] if len(new) == len(old) else []
    if not images:
        shown = joined([write(one) for one in new]) if new else Number("0")
        started = joined([write(one) for one in old])
        return row(write(matrix), " : ", started, " ↦ ", shown), RELATION
    if matrix.get("const") == _CORE + "uc_eval" and all(len(one["args"]) > 3 for one in old):
        # a gate leaves the records alone, so they are not written
        old, images = [_bare(one) for one in old], [_bare(one) for one in images]
    lines = [
        row(write(matrix), "\u2009", _inside(one, PRODUCT), " = ", write(two))
        for one, two in zip(old, images, strict=True)
    ]
    return (lines[0] if len(lines) == 1 else Rows(tuple(lines))), RELATION


def _bare(ket: dict) -> dict:
    """A ket without its records."""
    dim, power, terms, qubits = ket["args"]
    pairs = _items(terms) or []
    kept: dict = {"const": "List.nil", "args": []}
    for pair in reversed(pairs):
        coefficient, bits = pair["args"]
        word: dict = {"const": "List.nil", "args": []}
        for bit in reversed((_items(bits) or [])[: qubits["num"]]):
            word = {"const": "List.cons", "args": [bit, word]}
        shorter = {"const": "Prod.mk", "args": [coefficient, word]}
        kept = {"const": "List.cons", "args": [shorter, kept]}
    return {"const": ket["const"], "args": [dim, power, kept]}


@notation(_CORE + "Com.cskip")
def _skip() -> Written:
    return Marked("keyword", Word("skip")), CLOSED


@notation(_CORE + "Com.embedU")
def _gate(circuit: dict) -> Written:
    return _write(circuit)


@notation(_CORE + "Com.useq", _CORE + "UCom.useq")
def _sequence(first: dict, second: dict) -> Written:
    return row(_inside(first, SUM), " ; ", _inside(second, PRODUCT)), SUM


@notation(_CORE + "Com.meas")
def _measured(wire: dict, one: dict, zero: dict) -> Written:
    words = keyword(" then "), write(one), keyword(" else "), write(zero), keyword(" end")
    return Row((*measurement(wire), *words)), CLOSED


@notation(_HOARE + "measureInto")
def _recorded(wire: dict, record: dict) -> Written:
    measured = keyword("measure "), Marked("wire", _inside(wire, CLOSED))
    return Row((*measured, Sign(" ↦ "), slot(record))), CLOSED


@notation(_HOARE + "onRecord")
def _conditional(record: dict, command: dict) -> Written:
    return Row((*condition(record), write(command), keyword(" end"))), CLOSED


def slot(record: dict) -> Layout:
    """A record `c_j`."""
    return Marked("wire", Script(Name("c"), low=write(record)))


def condition(record: dict) -> tuple[Layout, ...]:
    """The head of a command that runs on outcome 1 of a record."""
    return keyword("when "), slot(record), keyword(" do ")


@notation(_HOARE + "phase")
def _phase(wire: dict, turn: dict) -> Written:
    return _turned({0: "Z", 1: "S†", 2: "T†"}, "Rz", [wire], turn)


@notation(_HOARE + "cphase")
def _controlled_phase(control: dict, wire: dict, turn: dict) -> Written:
    return _turned({0: "CZ"}, "CRz", [control, wire], turn)


def _turned(known: dict[int, str], other: str, wires: list[dict], turn: dict) -> Written:
    name = known.get(turn.get("num", -1))
    gate = Marked("gate", Script(Name(name or other), low=joined([write(w) for w in wires], ",")))
    return (gate if name else row(gate, "(", write(turn), ")")), CLOSED


@notation(_HOARE + "turn")
def _turn(index: dict) -> Written:
    below = (
        Number(str(2 ** index["num"])) if "num" in index else Script(Number("2"), high=write(index))
    )
    angle = row("−", Name("i"), Name("π"), "/", below)
    return Script(Name("e"), high=angle), POWER


@notation(_HOARE + "outcome")
def _outcome(wire: dict, record: dict, dim: dict, bit: dict) -> Written:
    written = row(slot(record), "≔", _bit(bit))
    return row(written, "\u2009", _projector(wire, dim, bit)[0]), CLOSED


def keyword(text: str) -> Layout:
    """A word of the programming language."""
    return Marked("keyword", Word(text))


def measurement(wire: dict) -> tuple[Layout, ...]:
    """The head of a measurement whose outcome decides what runs."""
    return (keyword("if measure "), Marked("wire", _inside(wire, CLOSED)))


@notation("List.foldl")
def _loop(step: dict, start: dict, items: dict) -> Written | None:
    match step, start, items:
        case (
            {"fun": before, "body": {"fun": count, "body": body}},
            {"const": skip},
            {"const": "List.range", "args": [bound]},
        ) if skip == _CORE + "Com.cskip":
            match body:
                case {"args": [{"var": first}, command]} if first == before:
                    head = loop(count, bound)
                    body = keyword(" do "), write(command), keyword(" end")
                    return Row((*head, *body)), CLOSED
    return None


def loop(count: str, bound: dict) -> tuple[Layout, ...]:
    """The head of a counted loop."""
    return (keyword("for "), Name(count), Sign(" < "), _inside(bound, SUM))


@notation(_HOARE + "Triple")
def _triple(before: dict, command: dict, after: dict) -> Written:
    return row(braced(before), "\u2009", write(command), "\u2009", braced(after)), OPEN


@notation(_HOARE + "Entails")
def _entails(first: dict, second: dict) -> Written:
    return row(_holds(first, OR), " ⇒ ", _holds(second, OR)), IMPLIES


def _holds(predicate: dict, least: int) -> Layout:
    """A predicate as something that is said of the state."""
    body = predicate["body"] if "fun" in predicate else predicate
    if _style.get() == DIRAC and body.get("const") == "True":
        return row(Word("any state "), Name("ρ"))
    return _inside(body, least)


def assertion(predicate: dict) -> Layout:
    """An assertion without its braces."""
    return _holds(predicate, OPEN)


def braced(predicate: dict) -> Layout:
    """A predicate as the assertion of a triple."""
    return Marked("assertion", row("{ ", _holds(predicate, OPEN), " }"))


def with_records(data, qubits: int):
    """The terms of a proof with the wires from `qubits` on read as the records `c_0`, `c_1`, …"""
    if isinstance(data, list):
        return [with_records(one, qubits) for one in data]
    if not isinstance(data, dict):
        return data
    fixed = ("rules", "definitions")  # these are about any program
    out = {key: one if key in fixed else with_records(one, qubits) for key, one in data.items()}
    args = out.get("args")
    place = _RECORD.get(out.get("const", ""))
    if place is not None and args and "num" in args[place]:
        args[place] = {"num": args[place]["num"] - qubits}
    if out.get("const") == _HOARE + "kets" and args:
        args.append({"num": qubits})
    return out


_RECORD = {_HOARE + "measureInto": 1, _HOARE + "onRecord": 0, _HOARE + "outcome": 1}
