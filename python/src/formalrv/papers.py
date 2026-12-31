"""The audited papers and the designs made from them: what the audits found, and the website's maps.

`papers` is a table of all of them.  `papers.gidney_2025` shows the audited program of that paper at
each layer, with what each operation costs and where the time goes; `designs.ionq_fixed` does so for
a design.  The numbers come with the package (`web/site/results.json`, a copy of those of
formalrv.org); the maps are pages of formalrv.org and need the network.
"""

from __future__ import annotations

import html
import json
import webbrowser
from collections.abc import Iterator, Mapping
from functools import cache
from itertools import compress

from .web import SITE_ADDRESS, frame, source

LAYERS = {
    "paper": "the paper's own model",
    "baseline": "the audited paper",
    "prog": ".prog",
    "qppm": ".qppm",
    "qec": ".qec",
    "system": ".sysprog",
}
UNITS = (("years", 365.25 * 86400), ("days", 86400), ("hours", 3600), ("minutes", 60))


@cache
def _results() -> dict:
    return json.loads(source("/results.json"))


def duration(seconds: float | None) -> str:
    """`583201` as `6.75 days`."""
    if seconds is None:
        return "not recorded"
    for unit, size in UNITS:
        if seconds >= size:
            value = seconds / size
            return f"{value:,.0f} {unit}" if value >= 1000 else f"{value:.3g} {unit}"
    return f"{seconds:.3g} seconds"


class Map:
    """One paper or design: what its audit found, and its map on formalrv.org."""

    def __init__(self, address: str, kind: str, identifier: str):
        self.address = address
        self._kind, self._identifier = kind, identifier

    @property
    def result(self) -> Mapping:
        """The numbers of the audit; a number that is not recorded is None."""
        return _results()[f"{self._kind}s"][self._identifier]

    @property
    def name(self) -> str:
        """The paper, and which of its machines."""
        return " · ".join(filter(None, (self.result["name"], self.result["variant"])))

    @property
    def expected(self) -> str:
        """The expected time until the problem is solved, on the schedule that was checked."""
        time = self.result["expected"]
        if time is None:
            return "not recorded"
        value, exponent = time["mantissa"], time["exponent"]
        number = f"{value} · 10^{exponent}" if exponent else f"{value:,}"
        return f"{number} {time['unit']}"

    @property
    def qubits(self) -> int | None:
        """The physical qubits at the peak of the schedule."""
        return self.result["qubits"]

    def show(self) -> None:
        """Open the map in a browser."""
        webbrowser.open(self.address)

    def __str__(self) -> str:
        found = self.result
        out = [f"{self.name}: {found['problem']}, {found['hardware']}"]
        if paper := found.get("paper"):
            stated = f"{paper['qubits']:,} qubits, {paper['time']} ({paper['basis']})"
            out += [f"  {paper['title']}, {paper['url']}", f"  the paper says  {stated}"]
        qubits = [f"{self.qubits:,} qubits"] if self.qubits else []
        time = [f"{self.expected} ({found['expected']['target']})"] if found["expected"] else []
        checked = ", ".join(qubits + time) or "no schedule for the whole machine yet"
        out.append(f"  the audit finds {checked}")
        times = {LAYERS[key]: time for key, time in found["stages"].items() if time is not None}
        if times:
            shown = "; ".join(f"{layer} {duration(time)}" for layer, time in times.items())
            out.append(f"  one run at each layer: {shown}")
        for words in ("runs", "summary", "caveat"):
            if words in found:
                out.append(f"  {words}: {found[words]}")
        out.append(f"  recorded {_results()['date']}, FormalRV {_results()['revision'][:9]}")
        out.append(f"  the map: {self.address}")
        return "\n".join(out)

    __repr__ = __str__

    def _repr_html_(self) -> str:
        return frame(760, src=self.address)


class Maps:
    """The maps of one page of the website, by name."""

    def __init__(self, page: str, kind: str, names: str):
        for name in names.split():
            identifier = name.replace("_", "-")
            address = f"{SITE_ADDRESS}{page}/?{kind}={identifier}"
            setattr(self, name, Map(address, kind, identifier))

    def __iter__(self) -> Iterator[Map]:
        return iter(vars(self).values())

    def _rows(self) -> list[tuple[str, ...]]:
        """The table with its head, without the columns that are empty."""
        head = ("name", "problem", "the paper says", "", "the audit finds", "", "one run")
        rows = [*self._found()]
        filled = [any(column) for column in zip(*rows, strict=True)]
        return [tuple(compress(row, filled)) for row in (head, *rows)]

    def _found(self) -> Iterator[tuple[str, ...]]:
        for name, one in vars(self).items():
            found = one.result
            paper = found.get("paper", {})
            yield (
                name,
                found["problem"],
                f"{paper['qubits']:,} qubits" if paper else "",
                paper.get("time", ""),
                f"{one.qubits:,} qubits" if one.qubits else "not recorded",
                one.expected,
                duration(found["stages"]["system"]),
            )

    def __repr__(self) -> str:
        rows = self._rows()
        wide = [max(map(len, column)) for column in zip(*rows, strict=True)]
        lines = ("  ".join(f"{x:<{w}}" for x, w in zip(row, wide, strict=True)) for row in rows)
        return "\n".join(line.rstrip() for line in lines)

    def _repr_html_(self) -> str:
        head, *rows = self._rows()

        def cells(tag: str, row: tuple[str, ...]) -> str:
            texts = (f'<{tag} style="text-align:left">{html.escape(x)}</{tag}>' for x in row)
            return f"<tr>{''.join(texts)}</tr>"

        body = "".join(cells("td", row) for row in rows)
        return f"<table><thead>{cells('th', head)}</thead><tbody>{body}</tbody></table>"


papers = Maps(
    "gap",
    "paper",
    "gidney_ekera_2021 gidney_2025 jacinto_2026 alice_bob_ldpc alice_bob_repetition pinnacle_2026 "
    "beverland_2022 zhou_2025 cain_xu_2026 ionq_2026",
)
designs = Maps(
    "codesign",
    "design",
    "ge2021_fixed gidney_2025_fixed cain_xu_fix_code cain_xu_smaller_code ionq_fixed",
)
