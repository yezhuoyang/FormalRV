"""Which operations of one layer are which operations of the next.

Below the `.qppm` the compiler keeps the order of the statements, so an operation is found again by
its place: the n-th measurement of a body is the n-th merge of its `.qec` and the n-th round block
of its `.sysprog`.  Where two layers do not match one by one, `pairs` refuses rather than guesses.
"""

from __future__ import annotations

import re
from collections.abc import Iterator, Sequence
from dataclasses import dataclass, field, replace


class Mismatch(Exception):
    """Two layers whose operations do not correspond one by one."""


# The rows of a program text


@dataclass
class Line:
    """A statement of a text, with the statements inside it."""

    first: int
    last: int
    depth: int
    text: str
    inside: list[Line] = field(default_factory=list)


def tree(text: str) -> list[Line]:
    """The statements of a text with the ones inside each, by indentation."""
    top: list[Line] = []
    stack: list[Line] = []
    open_ = 0
    for number, raw in enumerate(text.split("\n"), 1):
        body = raw.split("#")[0].rstrip() if "#" in raw else raw.rstrip()
        if not body.strip():
            continue
        brackets = sum(map(body.count, "([{")) - sum(map(body.count, ")]}"))
        half_open = len(re.findall(r"\[[^\[\]]*\)", body))  # `[a, b)` is a band
        if open_ > 0 and stack:
            stack[-1].text += " " + body.strip()
            stack[-1].last = number
            open_ += brackets
            continue
        open_ = 0 if half_open else brackets
        depth = len(body) - len(body.lstrip())
        while stack and stack[-1].depth >= depth:
            stack.pop()
        line = Line(number, number, depth, body.strip())
        (stack[-1].inside if stack else top).append(line)
        stack.append(line)
    return top


_HEAD = re.compile(r"(program|gadget)\s*([\w.]*)")


def units_of(text: str) -> dict[tuple[str, str], Line]:
    """The program and the gadgets of a text, by kind and name."""
    found = {}
    for line in tree(text):
        if head := _HEAD.match(line.text):
            found[head[1], head[2]] = line
    return found


def end_of(line: Line) -> int:
    """The last line of a statement and all inside it."""
    return max([line.last, *map(end_of, line.inside)])


def walk(lines: Sequence[Line]) -> Iterator[Line]:
    """Every statement, in the order of the text."""
    for line in lines:
        yield line
        yield from walk(line.inside)


def statements(unit: Line) -> list[int]:
    """The line of every statement in the order of the front end's report."""

    def follow(lines: Sequence[Line]) -> Iterator[int]:
        for line in lines:
            if line.text.startswith("ctrl "):
                # `ctrl a:` and the gate under it are one gate.
                yield from (inner.first for inner in walk(line.inside))
                continue
            if line.text != "else:":
                yield line.first
            yield from follow(line.inside)

    return list(follow(unit.inside))


# What one layer has in common with the next


@dataclass
class Operation:
    """Some lines of a layer that do one thing."""

    kind: str  # state, measure, update, block or call
    mark: str  # what must agree between the layers
    first: int
    last: int = 0
    inside: list[Operation] = field(default_factory=list)


def _letters(text: str) -> str:
    return "".join(re.findall(r"\b([XYZ])(?=[\s\[])", text))


def _block(line: Line) -> str:
    return line.text.split()[0]


def _in_qppm(lines: Sequence[Line], _names: set[str]) -> Iterator[tuple[int, Operation]]:
    for at, line in enumerate(lines):
        text = line.text
        if state := re.match(r"prepare \|(.*?)>", text):
            yield at, Operation("state", state[1], line.first)
        elif text.startswith("measure "):
            yield at, Operation("measure", _letters(text.rsplit(" -> ", 1)[0]), line.first)
        elif text.startswith("frame "):
            yield at, Operation("update", _letters(text), line.first)
        elif text.startswith("when ") and all(x.text.startswith("frame ") for x in line.inside):
            for inner in line.inside:
                yield at, Operation("update", _letters(inner.text), line.first, inner.last)
        elif text.startswith(("when ", "for ", "if ", "else:")):
            yield at, Operation("block", _block(line), line.first)
        elif call := re.match(r"(?:uncompute )?([\w.]+)\(", text):
            yield at, Operation("call", call[1], line.first)
        else:
            raise Mismatch(text)


def _in_qec(lines: Sequence[Line], names: set[str]) -> Iterator[tuple[int, Operation]]:
    for at, line in enumerate(lines):
        text = line.text
        before = at - 1 if at and lines[at - 1].text.startswith("alloc ") else at
        if state := re.match(r"(?:prepare|\S+ magic) \|(.*?)> -> LogicalAncilla", text):
            yield before, Operation("state", state[1], lines[before].first)
        elif re.match(r"prepare \|\+> -> ancilla", text):
            split = next((x for x in lines[at:] if "= split" in x.text), line)
            mark = _letters(split.text.split("= split")[0])
            yield before, Operation("measure", mark, lines[before].first)
        elif text.startswith("frame "):
            yield at, Operation("update", _letters(re.sub(r"^frame on \S+", "", text)), line.first)
        elif text.startswith(("when ", "for ", "if ", "else:")):
            yield at, Operation("block", _block(line), line.first)
        elif (call := re.match(r"(?:uncompute )?([\w.]+)\(", text)) and call[1] in names:
            yield at, Operation("call", call[1], line.first)


def _in_system(lines: Sequence[Line], names: set[str]) -> Iterator[tuple[int, Operation]]:
    for at, line in enumerate(lines):
        text = line.text
        asked = at - 1 if at and "request_ancilla" in lines[at - 1].text else at
        if state := re.search(r"request_magic\s+state=\|(.*?)>", text):
            yield asked, Operation("state", state[1], lines[asked].first)
        elif re.match(r"for .*\brv_plus\d+\b", text):
            yield asked, Operation("measure", "", lines[asked].first)
        elif re.search(r"pauli_frame_update\s+[XYZ]", text):
            yield at, Operation("update", _letters(text)[:1], line.first)
        elif text.startswith("when "):
            ready = at - 1 if at and lines[at - 1].text.endswith("pauli_frame_update") else at
            yield ready, Operation("block", "when", lines[ready].first)
        elif text.startswith(("if ", "else:")) or re.match(r"for (?!.*\brv_)", text):
            yield at, Operation("block", _block(line), line.first)
        elif (call := re.search(r"\bcall ([\w.]+)\(", text)) and call[1] in names:
            yield at, Operation("call", call[1], line.first)


_READERS = {"qppm": _in_qppm, "qec": _in_qec, "sysprog": _in_system}


def operations_of(layer: str, lines: Sequence[Line], names: set[str]) -> list[Operation]:
    """The operations at one level of a body; each lasts until the next one begins."""
    found = list(_READERS[layer](lines, names))
    for n, (at, one) in enumerate(found):
        stop = found[n + 1][0] if n + 1 < len(found) else len(lines)
        one.last = one.last or end_of(lines[max(stop - 1, at)])
        if one.kind == "block":
            inner = next(line for line in lines[at:] if line.inside)
            one.inside = operations_of(layer, inner.inside, names)
    return [one for _, one in found]


def pairs_of(
    above: Sequence[Operation], below: Sequence[Operation]
) -> Iterator[tuple[Operation, Operation]]:
    """The operations of two layers that correspond."""
    rest = list(below)
    for one in above:
        if not rest:
            raise Mismatch(f"nothing corresponds to the {one.kind} at line {one.first}")
        other = rest.pop(0)
        if one.kind == other.kind == "update":
            while len(other.mark) < len(one.mark) and rest and rest[0].kind == "update":
                more = rest.pop(0)
                other = replace(other, mark=other.mark + more.mark, last=more.last)
        marks = one.mark == other.mark or not other.mark
        if one.kind != other.kind or not marks:
            raise Mismatch(f"the {one.kind} at line {one.first} meets a {other.kind}")
        yield one, other
        if one.kind == "block":
            yield from pairs_of(one.inside, other.inside)
    if rest:
        raise Mismatch(f"nothing corresponds to line {rest[0].first}")
