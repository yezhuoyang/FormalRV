"""What the interactive page of a proof shows: `web/page/proof.js` draws it."""

from __future__ import annotations

import json
from collections.abc import Mapping
from typing import Any

from .mathematics import Layout, Marked, Name, Word, broken, row
from .notation import DIRAC, assertion, condition, loop, measurement, styled, write
from .proof import (
    _RULES,
    STYLES,
    Line,
    Part,
    Proof,
    _forms,
    _is_triple,
    _reads_alike,
    given,
    rule_text,
    short,
)

_LONG = 34  # a program longer than this is named by its lines inside a derivation


def page_state(proof: Proof) -> dict:
    """The proof and the lemmas that it uses, as the page reads them."""
    parts = [proof, *proof.lemmas]
    places = {part.name: at for at, part in enumerate(parts)}
    return {
        "holds": proof.holds,
        "summary": proof.summary,
        "overview": [_group(part) for part in proof.parts],
        "lean": proof.lean,
        "proofs": [_part(part, places) for part in parts],
    }


def _group(part: Part) -> dict:
    """A part of the overview: its title, and the states before and after it."""
    return {
        "number": part.number,
        "title": part.title,
        "source": part.source,
        "steps": [line.number for line in part.steps],
        "before": _both(part.before.forms),
        "after": _both(part.after.forms),
    }


def _part(proof: Proof, places: Mapping[str, int]) -> dict:
    names = _Names(proof)
    return {
        "name": short(proof.name),
        "full": proof.name,
        "doc": proof.doc,
        "given": _math(proof.given),
        "statement": _both(_forms(lambda: write(proof._data["judgment"]))),
        "program": proof.program,
        "lines": [_line(proof, line, places, names) for line in proof.lines],
        "tree": _Tree(proof, places, names).node(proof._data["proof"]),
        "names": [{"name": _math(name), **_both(forms)} for name, forms in names.shown()],
        "notation": [[_math(sign), _math(what)] for sign, what in proof.notation],
    }


def _math(layout: Layout | None) -> str:
    """The formula, as pieces between which the page may start a new line."""
    return " ".join(f"<math>{one.mathml()}</math>" for one in broken(layout)) if layout else ""


def _both(forms: Mapping[str, Layout]) -> dict[str, str]:
    return {style: _math(forms[style]) for style in STYLES}


class _Names:
    """Short names for the assertions of a proof: φ₀, φ₁, … in the order of the program."""

    def __init__(self, proof: Proof):
        self._numbers: dict[str, int] = {}
        self._forms: list[Mapping[str, Layout]] = []
        for line in proof.lines:
            if line.kind == "assertion":
                self.name(line.step["predicate"])

    def name(self, predicate: dict) -> Layout:
        key = json.dumps(predicate, sort_keys=True)
        if key not in self._numbers:
            self._numbers[key] = len(self._numbers)
            self._forms.append(_forms(lambda: assertion(predicate)))
        return self._sign(self._numbers[key])

    @staticmethod
    def _sign(number: int) -> Layout:
        digits = str(number).translate(str.maketrans("0123456789", "₀₁₂₃₄₅₆₇₈₉"))
        return Marked("assertion", Name("φ" + digits))

    def shown(self) -> list[tuple[Layout, Mapping[str, Layout]]]:
        """Each name with what it stands for."""
        return [(self._sign(at), forms) for at, forms in enumerate(self._forms)]


def _line(proof: Proof, line: Line, places: Mapping[str, int], names: _Names) -> dict:
    out: dict[str, Any] = {
        "kind": line.kind,
        "depth": line.depth,
        "number": line.number,
        **_both(line.forms),
        "source": line.source,
    }
    if line.kind == "assertion":
        out["name"] = _math(names.name(line.step["predicate"]))
    if line.reason:
        reason = line.reason
        title, words = rule_text(reason.rule)
        theorem = next((name for name in reason.theorems if name in places), None)
        out["reason"] = {
            "text": title,
            "kind": "rule" if reason.rule.startswith(_RULES) else reason.rule,
            "facts": reason.facts,
            "theorems": [short(name) for name in reason.theorems],
            "opens": places.get(theorem) if theorem else None,
        }
        out["note"] = _note(proof, line, title, words)
    return out


def _note(proof: Proof, line: Line, title: str, words: str) -> dict:
    """The card for a line: the rule, what it needs here, and the theorems of Lean behind it."""
    reason = line.reason
    assert reason is not None
    note: dict = {
        "title": title,
        "words": words,
        "lean": line.step.get("lean", ""),
        "comment": proof.comments.get(proof.key(line), ""),
    }
    schema = proof._data["rules"].get(reason.rule)
    if schema:
        note["schema"] = {
            "premises": [_math(write(one["type"])) for one in schema["given"] if one["hypothesis"]],
            "conclusion": _math(write(schema["judgment"])),
        }
        if not words:
            note["words"] = (proof.theorem(reason.rule) or ("", "", ""))[2]
    note["theorems"] = []
    for name in reason.theorems:
        found = proof.theorem(name)
        if found:
            variables, statement, doc = found
            note["theorems"].append(
                {
                    "name": short(name),
                    "doc": doc,
                    "given": _math(variables),
                    "statement": _math(statement),
                }
            )
    return note


class _Tree:
    """The derivation, as conclusions under the premises they follow from."""

    def __init__(self, proof: Proof, places: Mapping[str, int], names: _Names):
        self._names = names
        self._places = places
        self._program = short(proof.name)
        # the line of the outline that shows a step, by the identity of the step
        self._lines = {id(line.step): line for line in proof.lines if line.number}
        self._root = proof._data["proof"]

    def node(self, step: dict) -> dict:
        """One conclusion with its rule and its premises."""
        if step["rule"] == "intro" and _is_triple(step["premises"][0]):
            return {**self.node(step["premises"][0]), "side": _math(given(step))}
        if step["rule"] == "rewrite" and step["premises"]:
            [inner] = step["premises"]
            if _is_triple(inner) and _reads_alike(step, inner):
                if step is self._root:
                    self._root = inner
                return self.node(inner)
        line = self._lines.get(id(step))
        rule = step["rule"]
        title, _ = rule_text(rule)
        out: dict[str, Any] = {
            "number": line.number if line else "",
            "rule": title,
            "kind": "rule" if rule.startswith(_RULES) else rule,
            "opens": self._places.get(rule),
            "premises": [],
        }
        if not _is_triple(step):
            out.update(_both(_forms(lambda: write(step["judgment"]))))
            return out
        before, command, after = step["judgment"]["args"]
        out.update(_both({style: self._triple(style, step) for style in STYLES}))
        premises = step["premises"]
        if rule in (_RULES + "seq", _RULES + "circuit"):
            premises = [*self._flat(step)]
            out["rule"] = (
                "Sequence" if len(premises) == 2 else f"Sequence, {len(premises) - 1} times"
            )
        out["premises"] = [self.node(one) for one in premises]
        return out

    def _flat(self, step: dict) -> list[dict]:
        """The commands of a sequence as premises of one step."""
        if step["rule"] in (_RULES + "seq", _RULES + "circuit"):
            return [one for premise in step["premises"] for one in self._flat(premise)]
        return [step]

    def _triple(self, style: str, step: dict) -> Layout:
        before, command, after = step["judgment"]["args"]
        program = styled(style, lambda: write(command))
        if step is self._root:
            program = Word(self._program)
        elif len(str(program)) > _LONG:
            program = styled(style, lambda: self._head(step, command))
        start, end = self._names.name(before), self._names.name(after)
        if style == DIRAC:
            return row(start, "\u2009", Word(" —"), program, Word("→ "), "\u2009", end)
        return row("{ ", start, " }", "\u2009", program, "\u2009", "{ ", end, " }")

    @staticmethod
    def _head(step: dict, command: dict) -> Layout:
        """The first words of a long command."""
        match step["rule"].removeprefix(_RULES):
            case "meas" | "outcomes":
                return row(*measurement(command["args"][0]), Word(" …"))
            case "onRecord":
                return row(*condition(command["args"][0]), Word("…"))
            case "range" | "forRange" | "loop":
                body, _, items = command["args"]
                return row(*loop(body["body"]["fun"], items["args"][0]), Word(" …"))
        return Word("…")
