"""Lean: what is proved about a program, and the theorems of the library.

This needs a FormalRV checkout whose Lean library is built.  It is the one given to `Lean`, or the
one named by the environment variable `FORMALRV_HOME`.
"""

from __future__ import annotations

import html
import json
import os
import re
import shutil
import tempfile
from collections.abc import Mapping, Sequence
from dataclasses import dataclass, field, replace
from functools import cached_property
from pathlib import Path

from .dirac import State
from .document import Document
from .proof import Proof
from .proving import Claim, Statement, main_program
from .toolchain import ToolchainError, call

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

# Prints which of the names the statement or the proof of each one rests on, directly or through
# others of the library.
USES = """
open Lean in
run_meta do
  let env ← getEnv
  let all : NameSet := .ofList [{names}]
  let ours (n : Name) : Bool := (env.getModuleIdxFor? n).all fun i ↦
    (`FormalRV).isPrefixOf env.header.moduleNames[i.toNat]!
  for n in all do
    let mut seen : NameSet := {}
    let mut uses : Array Name := #[]
    let mut todo := [n]
    while !todo.isEmpty do
      let info? := env.find? todo.head!
      todo := todo.tail!
      let some info := info? | continue
      let value := (info.value? (allowOpaque := true)).elim #[] (·.getUsedConstants)
      for used in info.type.getUsedConstants ++ value do
        if used != n && !seen.contains used && ours used then
          seen := seen.insert used
          if all.contains used then uses := uses.push used else todo := used :: todo
    logInfo <| "{result}" ++ (Json.mkObj [
      ("name", toJson (toString n)), ("uses", toJson (uses.map toString))]).compress
"""

# Prints the proof of each name that is a triple of the Hoare logic, as data.
DERIVATION = "FormalRV.QParamSpec.Hoare.Derivation"
DERIVE = """
open Lean Meta in
run_meta do
  for n in [{names}] do
    let isTriple ← forallTelescope (← getConstInfo n).type fun _ body ↦
      return body.isAppOf `FormalRV.QParamSpec.Hoare.Triple
    if isTriple then
      logInfo <| "{result}" ++ (← FormalRV.QParamSpec.Hoare.Derivation.read n).compress
"""

# The modules that a statement about a program needs.
COST_IMPORTS = """
import FormalRV.QParamSpec.Cost.RowAtPoint
import FormalRV.QParamSpec.QParam.QParamFromProg
import FormalRV.QParamSpec.FromProg

open FormalRV.QParamSpec.Meaning
"""
KET_IMPORTS = f"""
import FormalRV.QParamSpec.Hoare.KetProgram
import {DERIVATION}
"""

# States and proves what holds of one program.
PROGRAM = """
open Lean FormalRV.QParam FormalRV.QParam.GateLang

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

# Prints the names of the theorems that a file states itself.
STATED = """
open Lean in
run_meta do
  let env ← getEnv
  let names := env.constants.map₂.foldl (init := #[]) fun names name info ↦
    if info matches .thmInfo _ then names.push name else names
  let mut placed := #[]
  for name in names do
    if let some range ← findDeclarationRanges? name then
      placed := placed.push (range.range.pos.line, toString name)
  let sorted := placed.qsort fun a b ↦ a.1 < b.1
  logInfo <| "{result}" ++ (json% {"theorems": $(sorted.map (·.2))}).compress
"""

# How deeply loops and calls may be nested when a program is unrolled.
DEPTH = 200


class LeanError(Exception):
    """Lean refused the program or does not know the name; the text is Lean's own message."""


class ClaimError(LeanError):
    """A program does not do what was claimed; `theorem` proves what it does."""

    def __init__(self, message: str, theorem: Theorem):
        super().__init__(message)
        self.theorem = theorem


@dataclass(frozen=True)
class Theorem:
    """A theorem or a definition, as Lean has it."""

    name: str
    statement: str
    doc: str | None
    axioms: tuple[str, ...]
    source: str
    kind: str = "theorem"
    derivation: Mapping | None = field(default=None, repr=False)
    qubits: int | None = None  # where the records of a program begin, for the proof
    uses: tuple[str, ...] = ()  # those looked up with it that it rests on
    place: str = ""  # its file and lines in the repository

    @property
    def holds(self) -> str:
        """What Lean's answer amounts to, in words."""
        if "sorryAx" in self.axioms:
            return "not proved: a step is missing"
        others = sorted(set(self.axioms) - STANDARD_AXIOMS)
        return "✓ checked by Lean" + (f", assuming {', '.join(others)}" if others else "")

    @cached_property
    def proof(self) -> Proof:
        """The proof as mathematics, for a theorem that is a triple of the Hoare logic."""
        if self.derivation is None:
            raise LeanError(
                f"{self.name} is not a triple of the Hoare logic; `source` holds its Lean proof"
            )
        axioms = ", ".join(self.axioms) or "none"
        text = f"{self.source}\n\n-- axioms: {axioms}"
        return Proof(self.derivation, self.holds, qubits=self.qubits, lean=text)

    @property
    def standard(self) -> bool:
        """Whether it rests on the three axioms of Lean's logic alone."""
        return STANDARD_AXIOMS.issuperset(self.axioms)

    def __str__(self) -> str:
        axioms = ", ".join(self.axioms) or "none"
        if self.derivation is not None:
            return f"{self.proof}\n\nAxioms: {axioms}"
        parts = [
            self.doc and self.doc.strip(),
            f"{self.kind} {self.statement}",
            f"axioms: {axioms}",
        ]
        return "\n\n".join(part for part in parts if part)

    __repr__ = __str__

    def _repr_html_(self) -> str:
        """The interactive proof; for other theorems the statement, with the proof folded away."""
        if self.derivation is not None:
            return self.proof._repr_html_()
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
        [theorem] = self._lean.look_up(self._name)
        return theorem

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
        source, name, sizes = _read(program, point, unit)
        missing = _missing(source, sizes)
        if missing and sizes:
            raise ValueError(f"point gives no value for {missing[0]}")
        specified = re.search(rf"(?m)^spec {name}:", source) is not None
        templates = [COST_IMPORTS, PROGRAM]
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

    def prove(
        self,
        program: Document,
        start: State,
        end: Claim | None = None,
        *,
        steps: Sequence = (),
        point: Mapping | None = None,
        unit=None,
    ) -> Theorem:
        """Prove what a program does to a state, for a known number of wires.

        `start` is the state of the qubits; the records hold 0.  `end` is the state at the end: one
        state, or a mapping from the values of the records to a state each, whose squared norm is
        the probability of these values.  Without `end`, Lean calculates it.  `steps` are the
        states after the first, the second, … command, where `...` leaves one out.

            lean.prove(bell, ket(0, 0), (ket(0, 0) + ket(1, 1)) / sqrt(2))

        A wrong claim raises `ClaimError`, which names the first wrong step and the true state.
        """
        source, name, sizes = _read(program, point, unit)
        missing = _missing(source, sizes)
        if missing:
            raise ValueError(f"point gives no value for {missing[0]}")
        qubits, records = main_program(source, name, sizes)
        statement = Statement(name, qubits, records, start, end, tuple(steps))
        with tempfile.TemporaryDirectory(prefix="formalrv-") as folder:
            path = json.dumps(program.write(Path(folder) / "main.prog").as_posix())
            text = KET_IMPORTS + PROGRAM.format(path=path) + statement.source(sizes, DEPTH)
            names = [f"Notebook.{n}" for n in re.findall(r"(?m)^theorem (\w+)", text)]
            results, errors = self._run(text + _describe(names, derive=True))
        facts = _theorems(results, text, qubits if records else None)
        calculated = facts.get(f"Notebook.{name}_calculated")
        claimed = facts.get(f"Notebook.{name}_correct")
        if errors and calculated and calculated.derivation:
            raise _refused(statement, errors[0]["data"], calculated)
        _raise_first(errors)
        found = claimed or calculated
        assert found is not None
        return found

    def theorems(self, text: str) -> list[Theorem]:
        """Check a piece of Lean, and return the theorems it proves.

        A text without an `import` line has the Hoare logic at hand, with its notation.
        """
        if not re.search(r"(?m)^import ", text):
            opened = "FormalRV.Core FormalRV.Core.BaseUCom FormalRV.QParamSpec.Hoare"
            text = f"{KET_IMPORTS}\nopen {opened}\n\nnamespace Notebook\n\n{text}\n\nend Notebook\n"
        elif DERIVATION not in text:
            text = f"import {DERIVATION}\n{text}"
        results, errors = self._run(text + STATED.replace("{result}", RESULT))
        _raise_first(errors)
        names = [name for result in results for name in result.get("theorems", [])]
        if not names:
            return []
        results, errors = self._run(text + _describe(names, derive=True))
        _raise_first(errors)
        return list(_theorems(results, text).values())

    def look_up(self, *names: str) -> list[Theorem]:
        """Theorems and definitions of the library by their full names, all in one run of Lean.

        `uses` then says which of them each one rests on, as Lean's proof terms have it.
        """
        modules = {name: self._module_of(name) for name in names}
        derive = self._is_built(DERIVATION)
        imports = sorted({*modules.values(), *[DERIVATION] * derive})
        text = "".join(f"import {module}\n" for module in imports)
        text += _describe(list(names), derive=derive, uses=len(names) > 1)
        results, errors = self._run(text)
        _raise_first(errors)
        used = _uses(results)
        lines = {one["name"]: one["lines"] for one in results if "statement" in one}
        found = []
        for name, module in modules.items():
            place = module.replace(".", "/") + ".lean"
            source = (self.home / place).read_text(encoding="utf-8")
            if lines[name]:
                place += "#L{}-L{}".format(*lines[name])
            one = _theorems(results, source)[name]
            found.append(replace(one, uses=used.get(name, ()), place=place))
        return found

    def accepted(self, text: str, *names: str) -> tuple[dict[str, Theorem], list, list]:
        """Check a file that states these theorems, where Lean may refuse some of them.

        The answer has the theorems that Lean accepts, everything else that the file printed, and
        the errors.  The theorems after one whose statement makes no sense are not looked at.
        """
        results, errors = self._run(text + _describe(list(names), uses=True))
        used = _uses(results)
        found = _theorems(results, text)
        held = {
            name: replace(one, uses=used.get(name, ()))
            for name, one in found.items()
            if "sorryAx" not in one.axioms
        }
        return held, results, errors

    def _check(self, text: str, name: str) -> Reading:
        stated = re.findall(r"(?m)^(?:theorem|def) (\w+)", text)
        results, errors = self._run(text + _describe(stated))
        if None in results:
            raise LeanError(f"{name} performs an operation that has no price")
        costs = [r for r in results if "toffoli" in r]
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

    @cached_property
    def _indexes(self) -> list[Path]:
        """The index file of every module of the library."""
        return sorted((self.home / LIBRARY / "FormalRV").rglob("*.ilean"))

    def _module_of(self, name: str) -> str:
        """The module that declares a name, by the index files Lean writes beside the library."""
        words = set(name.split("."))
        entry = json.dumps(name, ensure_ascii=False).encode() + b":["
        for index in sorted(self._indexes, key=lambda path: -len(words.intersection(path.parts))):
            module = index.relative_to(self.home / LIBRARY).with_suffix("")
            # The files of a module that was renamed or deleted stay in the build folder.
            if entry in index.read_bytes() and (self.home / f"{module}.lean").is_file():
                return ".".join(module.parts)
        raise LeanError(f"the library has no {name}")

    def _is_built(self, module: str) -> bool:
        return (self.home / LIBRARY / (module.replace(".", "/") + ".olean")).exists()

    @cached_property
    def _lean(self) -> tuple[str, dict[str, str]]:
        """Lean's program and the variables with which it finds the library.

        Lean is not started as `lake env lean`: on Windows that one would stay, with its memory,
        when Python is killed.
        """
        lake = shutil.which("lake")
        if not lake:
            raise ToolchainError("lake is not installed; see https://lean-lang.org/install/")
        done = call([lake, "env"], folder=self.home)
        known = dict(line.split("=", 1) for line in done.stdout.splitlines() if "=" in line)
        if done.returncode or "LEAN" not in known:
            raise LeanError((done.stderr or done.stdout).strip() or "`lake env` names no Lean")
        return known["LEAN"], {name: known[name] for name in ("LEAN_PATH", "LEAN_SYSROOT")}

    def _run(self, text: str) -> tuple[list, list]:
        """Elaborate a file in the checkout: the results it prints and the errors."""
        lean, variables = self._lean
        with tempfile.TemporaryDirectory(prefix="formalrv-") as folder:
            path = Path(folder) / "Query.lean"
            path.write_text(text, encoding="utf-8", newline="\n")
            done = call([lean, "--json", str(path)], folder=self.home, variables=variables)
        messages = [json.loads(line) for line in done.stdout.splitlines() if line.startswith("{")]
        errors = [message for message in messages if message["severity"] == "error"]
        if done.returncode and not errors:
            raise LeanError((done.stderr or done.stdout).strip())
        found = [m["data"] for m in messages if m["data"].startswith(RESULT)]
        return [json.loads(data[len(RESULT) :]) for data in found], errors


def _uses(results: list) -> dict[str, tuple[str, ...]]:
    """Which of the names that were asked about each one rests on."""
    return {one["name"]: tuple(sorted(one["uses"])) for one in results if one and "uses" in one}


def _raise_first(errors: list) -> None:
    if errors:
        raise LeanError(errors[0]["data"].strip())


def _read(program: Document, point: Mapping | None, unit) -> tuple[str, str, dict[str, int]]:
    """The source of a program, the name of its main unit, and the sizes by name."""
    if program.layer != "prog":
        raise TypeError("Lean checks the source layer; pass a Prog")
    sizes = {str(getattr(size, "text", size)): int(value) for size, value in (point or {}).items()}
    source = program.source()
    names = re.findall(r"(?m)^program (\w+)\[", source)
    return source, getattr(unit, "name", None) or (names[-1] if names else "program"), sizes


def _missing(source: str, sizes: Mapping[str, int]) -> list[str]:
    """The parameters of a source that have no size."""
    header = re.search(r"(?m)^params (.*)$", source)
    return [p for p in re.findall(r"\w+", header[1] if header else "") if p not in sizes]


def _refused(statement: Statement, message: str, calculated: Theorem) -> LeanError:
    """The error for a wrong claim, in the words of the program."""
    found = re.match(r"(?:after command (\d+)|at the end) the state is", message)
    if found is None:
        return LeanError(message.strip())
    lines = calculated.proof.lines
    commands = [n for n, line in enumerate(lines) if line.kind == "program" and not line.depth]
    commands = [n for n in commands if lines[n].number]
    if found[1]:
        step = int(found[1])
        claim, last = statement.steps[step - 1], len(lines)
        if step < len(commands):
            last = commands[step]
        place = f"after command {step}, {str(lines[commands[step - 1]])},"
    else:
        claim, last, place = statement.end, len(lines), "at the end"
    shown = [line for line in lines[:last] if line.kind == "assertion" and not line.depth][-1]
    truth = str(shown.forms["dirac"])
    return ClaimError(
        f"{place} the state of {statement.name} is\n  {truth}\nand not\n  {statement.text(claim)}",
        calculated,
    )


def _describe(names: list[str], *, derive: bool = False, uses: bool = False) -> str:
    quoted = ", ".join("`" + name for name in names)
    unknown = "the library has no {n}"
    return (
        (DESCRIBE + DERIVE * derive + USES * uses)
        .replace("{names}", quoted)
        .replace("{unknown}", unknown)
        .replace("{result}", RESULT)
    )


def _theorems(results: list, source: str, qubits: int | None = None) -> dict[str, Theorem]:
    """The theorems that were described, each with its derivation if it has one."""
    proofs = {one["name"]: one for one in results if one and "proof" in one}
    return {
        one["name"]: _theorem(one, source, proofs.get(one["name"]), qubits)
        for one in results
        if one and "statement" in one
    }


def _theorem(
    found: dict, source: str, derivation: Mapping | None = None, qubits: int | None = None
) -> Theorem:
    first, last = found["lines"] or (1, 0)
    text = "\n".join(source.splitlines()[first - 1 : last])
    return Theorem(
        name=found["name"],
        statement=found["statement"],
        doc=found["doc"],
        axioms=tuple(found["axioms"]),
        source=text,
        kind=found["kind"],
        derivation=derivation,
        qubits=qubits,
    )
