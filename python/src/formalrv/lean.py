"""Lean: what is proved about a program, and the theorems of the library.

This needs a FormalRV checkout whose Lean library is built.  It is the one given to `Lean`, or the
one named by the environment variable `FORMALRV_HOME`.
"""

from __future__ import annotations

import html
import json
import os
import re
import subprocess
import tempfile
from collections.abc import Mapping
from dataclasses import dataclass
from functools import cached_property
from pathlib import Path

from .document import Document
from .toolchain import ToolchainError

LIBRARY = Path(".lake/build/lib/lean")
STANDARD_AXIOMS = frozenset({"propext", "Classical.choice", "Quot.sound"})
RESULT = "formalrv:"

# Prints what is known about each name, one JSON object per name.
DESCRIBE = """
open Lean Elab Command in
run_meta do
  for n in [{names}] do
    let env ← getEnv
    let some info := env.find? n | throwError "{unknown}"
    let lines := (← findDeclarationRanges? n).map fun r => (r.range.pos.line, r.range.endPos.line)
    logInfo <| "{result}" ++ (Json.mkObj [
      ("name", toJson (toString n)),
      ("kind", toJson (if info matches .thmInfo _ then "theorem" else "definition")),
      ("statement", toJson ((← PrettyPrinter.ppSignature n).fmt.pretty 96)),
      ("doc", toJson (← findDocString? env n)),
      ("axioms", toJson ((← collectAxioms n).map toString)),
      ("lines", toJson lines)]).compress
"""

# States and proves what holds of one program.
PROGRAM = """
import FormalRV.QParamSpec.Cost.RowAtPoint
import FormalRV.QParamSpec.QParam.QParamFromProg
import FormalRV.QParamSpec.FromProg

open Lean FormalRV.QParam FormalRV.QParamSpec.QParamSpec.Meaning FormalRV.Shor.Program.GateLang

prog_def program from {path}
prog_env gadgets from {path}
"""

SPECIFICATION = """
qparmspec_def specification from {path} for {unit}
qparmspec_defs functions from {path}

/-- `{name}` meets its specification, at all sizes. This is a statement, not a proof. -/
def meets_specification : Prop :=
  specSat specification functions {depth} gadgets [] program {depth}
"""

COST = """
/-- The sizes. -/
abbrev point : VarEnv := [{point}]

/-- The circuit at these sizes, with its calls expanded. -/
abbrev circuit : Circ := elabAt gadgets [] {depth} point program

/-- The gates that `{name}` performs at these sizes. -/
theorem gate_count : Circ.cost? point [] circuit = cost_value% (Circ.cost? point [] circuit) := by
  rfl

run_meta logInfo <| "{result}" ++ match Circ.cost? point [] circuit with
  | some c => (Json.mkObj [("toffoli", toJson c.toff), ("t", toJson c.t),
      ("clifford", toJson c.cliff), ("rot", toJson c.rot), ("meas", toJson c.meas)]).compress
  | none => "null"
"""

ROW = """
/-- The `resource` line of `{name}` states its gates and its depth at these sizes. -/
theorem resource_row (dim : Nat) :
    (∀ cost, Circ.cost? point [] circuit = some cost →
      specCostOK specification functions {depth}
        (blockCtx specification functions {depth} dim point) cost) ∧
    specLayeringOK specification functions {depth}
      (blockCtx specification functions {depth} dim point) point [] circuit := by
  constructor
  · intro cost h
    rw [gate_count] at h
    obtain rfl := Option.some.inj h
    row_at_point specification functions
  · row_at_point specification functions
"""

# How deeply loops and calls may be nested when a program is unrolled.
DEPTH = 200


class LeanError(Exception):
    """Lean refused the program or does not know the name; the text is Lean's own message."""


@dataclass(frozen=True)
class Theorem:
    """A theorem or a definition, as Lean has it."""

    name: str
    statement: str
    doc: str | None
    axioms: tuple[str, ...]
    source: str
    kind: str = "theorem"

    @property
    def standard(self) -> bool:
        """Whether it rests on the three axioms of Lean's logic alone."""
        return STANDARD_AXIOMS.issuperset(self.axioms)

    def __str__(self) -> str:
        axioms = ", ".join(self.axioms) or "none"
        parts = [
            self.doc and self.doc.strip(),
            f"{self.kind} {self.statement}",
            f"axioms: {axioms}",
        ]
        return "\n\n".join(part for part in parts if part)

    __repr__ = __str__

    def _repr_html_(self) -> str:
        """The statement, with the proof folded away."""
        style = "white-space:pre-wrap;margin:.5em 0"
        axioms = html.escape(", ".join(self.axioms) or "none")
        return (
            f"<p>{html.escape(self.doc or '')}</p>"
            f'<pre style="{style}">{html.escape(f"{self.kind} {self.statement}")}</pre>'
            f'<details><summary>Lean source</summary><pre style="{style}">'
            f"{html.escape(self.source)}</pre></details><p>Axioms: {axioms}</p>"
        )


@dataclass(frozen=True)
class Reading:
    """What Lean finds in one program."""

    specification: Theorem | None = None
    gate_count: Theorem | None = None
    resource_row: Theorem | None = None
    cost: Mapping[str, int] | None = None

    def __repr__(self) -> str:
        facts = (self.specification, self.gate_count, self.resource_row)
        parts = [str(fact) for fact in facts if fact]
        return "\n\n".join(parts) or "Lean reads the program; it has no specification"


class Name:
    """A name of the library, spelled with attributes: `lean.FormalRV.Core`."""

    def __init__(self, lean: Lean, name: str):
        self._lean = lean
        self._name = name

    def __getattr__(self, part: str) -> Name:
        if part.startswith("_"):
            raise AttributeError(part)
        return Name(self._lean, f"{self._name}.{part}")

    def __call__(self) -> Theorem:
        """Look the name up."""
        return self._lean._look_up(self._name)

    def __repr__(self) -> str:
        return self._name


class Lean:
    """The Lean library of a FormalRV checkout.

    `lean.FormalRV.Examples.MeasureReset.reset_lands_in_zero()` is that theorem, and
    `lean.check(prog, point={n: 4})` states and proves facts about a program.
    """

    def __init__(self, home: Path | None = None):
        found = home or os.environ.get("FORMALRV_HOME")
        if not found:
            raise ToolchainError(
                "set FORMALRV_HOME to a FormalRV checkout with a built Lean library"
            )
        self.home = Path(found).resolve()
        if not (self.home / LIBRARY / "FormalRV").is_dir():
            raise ToolchainError(f"{self.home} has no built Lean library; run `lake build` there")

    def __getattr__(self, part: str) -> Name:
        if part.startswith("_") or not part[0].isupper():
            raise AttributeError(part)
        return Name(self, part)

    def check(self, program: Document, point: Mapping | None = None, unit=None) -> Reading:
        """Read a `.prog` with Lean and prove what it costs at the sizes in `point`.

        The result holds the statement that the program meets its specification, and proofs of its
        gate count and of the `resource` line at these sizes.  `unit` is the program to look at,
        for a source that has several.
        """
        if program.layer != "prog":
            raise TypeError("Lean checks the source layer; pass a Prog")
        sizes = {
            str(getattr(size, "text", size)): int(value) for size, value in (point or {}).items()
        }
        source = program.source()
        names = re.findall(r"(?m)^program (\w+)\[", source)
        name = getattr(unit, "name", None) or (names[-1] if names else "program")
        header = re.search(r"(?m)^params (.*)$", source)
        missing = [p for p in re.findall(r"\w+", header[1] if header else "") if p not in sizes]
        if missing and sizes:
            raise ValueError(f"point gives no value for {missing[0]}")
        specified = re.search(rf"(?m)^spec {name}:", source) is not None
        templates = [PROGRAM]
        if specified:
            templates.append(SPECIFICATION)
        if not missing:
            templates.append(COST)
        if specified and not missing:
            templates.append(ROW)
        with tempfile.TemporaryDirectory(prefix="formalrv-") as folder:
            path = program.write(Path(folder) / "main.prog").as_posix()
            text = "".join(templates).format(
                path=json.dumps(path),
                unit=json.dumps(name),
                name=name,
                point=", ".join(f'("{size}", {value})' for size, value in sizes.items()),
                depth=DEPTH,
                result=RESULT,
            )
            return self._check(text, name)

    def _check(self, text: str, name: str) -> Reading:
        stated = re.findall(r"(?m)^(?:theorem|def) (\w+)", text)
        results, errors = self._run(text + _describe(stated))
        costs = [r for r in results if r is None or "toffoli" in r]
        if costs == [None]:
            raise LeanError(f"{name} performs an operation that has no price")
        row = text.count("\n", 0, text.find("theorem resource_row"))
        if errors and costs and "resource_row" in stated and errors[0]["pos"]["line"] > row:
            counts = ", ".join(f"{key}: {value}" for key, value in costs[0].items())
            raise LeanError(
                f"the resource line of {name} does not state what it costs at these sizes; "
                f"its gates are {counts}\n{errors[0]['data'].strip()}"
            )
        _raise_first(errors)
        facts = {r["name"]: _theorem(r, text) for r in results if r and "name" in r}
        return Reading(
            specification=facts.get("meets_specification"),
            gate_count=facts.get("gate_count"),
            resource_row=facts.get("resource_row"),
            cost=costs[0] if costs else None,
        )

    def _look_up(self, name: str) -> Theorem:
        module = self._module_of(name)
        source = (self.home / (module.replace(".", "/") + ".lean")).read_text(encoding="utf-8")
        results, errors = self._run(f"import {module}\n" + _describe([name]))
        _raise_first(errors)
        return _theorem(results[0], source)

    @cached_property
    def _indexes(self) -> list[Path]:
        """The index file of every module of the library."""
        return sorted((self.home / LIBRARY / "FormalRV").rglob("*.ilean"))

    def _module_of(self, name: str) -> str:
        """The module that declares a name, by the index files Lean writes beside the library."""
        words = set(name.split("."))
        entry = json.dumps(name, ensure_ascii=False).encode() + b":["
        for index in sorted(self._indexes, key=lambda path: -len(words.intersection(path.parts))):
            if entry in index.read_bytes():
                return ".".join(index.relative_to(self.home / LIBRARY).with_suffix("").parts)
        raise LeanError(f"the library has no {name}")

    def _run(self, text: str) -> tuple[list, list]:
        """Elaborate a file in the checkout: the results it prints and the errors."""
        with tempfile.TemporaryDirectory(prefix="formalrv-") as folder:
            path = Path(folder) / "Query.lean"
            path.write_text(text, encoding="utf-8", newline="\n")
            done = subprocess.run(
                ["lake", "env", "lean", "--json", str(path)],
                capture_output=True,
                text=True,
                encoding="utf-8",
                errors="replace",
                cwd=self.home,
            )
        messages = [json.loads(line) for line in done.stdout.splitlines() if line.startswith("{")]
        errors = [message for message in messages if message["severity"] == "error"]
        if done.returncode and not errors:
            raise LeanError((done.stderr or done.stdout).strip())
        found = [m["data"] for m in messages if m["data"].startswith(RESULT)]
        return [json.loads(data[len(RESULT) :]) for data in found], errors


def _raise_first(errors: list) -> None:
    if errors:
        raise LeanError(errors[0]["data"].strip())


def _describe(names: list[str]) -> str:
    quoted = ", ".join("`" + name for name in names)
    unknown = "the library has no {n}"
    return (
        DESCRIBE.replace("{names}", quoted)
        .replace("{unknown}", unknown)
        .replace("{result}", RESULT)
    )


def _theorem(found: dict, source: str) -> Theorem:
    first, last = found["lines"] or (1, 0)
    text = "\n".join(source.splitlines()[first - 1 : last])
    return Theorem(
        name=found["name"],
        statement=found["statement"],
        doc=found["doc"],
        axioms=tuple(found["axioms"]),
        source=text,
        kind=found["kind"],
    )
