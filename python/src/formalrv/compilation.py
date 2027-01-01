"""A program compiled down the stack: every stage's output, every pass, and the VM's verdict.

The record of one compile is a *trace*, the format the website's Explorer shows.
"""

from __future__ import annotations

import json
import re
import shutil
import tempfile
from collections.abc import Mapping
from copy import deepcopy
from dataclasses import dataclass, field
from functools import cached_property
from pathlib import Path
from typing import TYPE_CHECKING, Any

from .codes import Code
from .document import Document
from .expr import num
from .machine import machine_source
from .rewriting import Rewriting, read_rewriting
from .source import Source, natural
from .toolchain import CompileError, run
from .web import Shown, page

if TYPE_CHECKING:
    from .argument import Argument
    from .lean import Lean
    from .noise import Noise

SYSTEM_OPTIONS = ",".join(
    (
        "derive-contracts,region-qubits,point-checks",  # contracts at the program's sizes
        "empty-ranges,presence-split,scaled-presences",  # loops cut where a condition changes
        "table-numbers,trip-clocks,monus-keys",  # clocks of loops whose trips take different times
        "split-parities",  # a parity in steps that the classical link carries
    )
)
LOOPS = ("loops-from-zero", "wires-in-range")  # loops and wires in a form that the listing keeps
WRITTEN_OUT = "The loops are written out, trip after trip: with them the compile stopped at\n{0}"
CODE_LINE = re.compile(r"^code\s+(\S+)(?:\s+d=(\d+))?\s*$", re.M)
PARAMS = re.compile(r"^params\s+(.*)$", re.M)
GIVEN = re.compile(r"^\s*(\w+)[^=\n]*=", re.M)  # the name of an input
PROGRAM = re.compile(r"^program\b", re.M)
WITNESS = re.compile(r"^witness\s+(.*)$", re.M)
COMPLAINT = re.compile(r"refused|error|exception|not |cannot|unknown|duplicate|unbound", re.I)
MISSING_VALUE = (
    "the size `{0}` has no value: give one, such as `{0} = 4`, with the inputs "
    "(in Python, `point={{prog.param.{0}: 4}}`)"
)
UNUSED = "the size `{0}` has a value and the program does not use it"
OWN_MACHINE = (
    "the `.sysprog` states its own machine and is checked on that one; the other machine, given "
    "here, is not used: compile the `.qec` for it"
)
MACHINE = re.compile(r"^machine \{[^}]*\}", re.M)
STAGE_TITLES = {
    "prog-qppm": ".prog → .qppm",
    "qppm-qec": ".qppm → .qec",
    "qec-sysprog": ".qec → .sysprog",
    "vm": "resource VM",
}
# What a tool says in few words, and how to repair it.
OTHER_CODE = "the machine is for another code"
IN_FULL = {
    OTHER_CODE: (
        f"{OTHER_CODE} (in Python, `frv.machines.example(d * d)` is the example machine for the "
        "surface code at distance d)"
    ),
    "missing spec program": (
        "the program states no resources, and the resource VM checks the run against them: write "
        "`spec program:` with a line such as `resource { qubits: 2 total, runtime: 2175 ns }` (in "
        "Python, `sys.resource(qubits=2, runtime=2175)` under `@sys.spec(...)`)"
    ),
}
# What the VM reports besides its verdict, and what each means.
FINDINGS = {
    "gate_without_route": "a gate acts on qubits that no route brought together",
    "read_before_decode": "a record is read before a decoder has written it",
    "read_unwritten": "a record is read that no measurement has written: it counts as 0",
    "syndrome_never_decoded": "a syndrome is never decoded",
    "record_overwrite": "a record is written twice",
    "record_rewritten_before_read": "a record is written again before anything reads it",
}


@dataclass(frozen=True)
class Verdict:
    """What the resource VM found when it replayed the listing on the machine."""

    report: Mapping

    @property
    def status(self) -> str:
        """The verdict in one word."""
        return self.report.get("status", "UNKNOWN")

    @property
    def valid(self) -> bool:
        """Whether every resource of the listing fits the machine."""
        return self.status == "RESOURCE_VALIDATED"

    @property
    def qubits(self) -> int | None:
        """The peak number of physical qubits."""
        return self.report.get("peak_qubits_upper_bound")

    @property
    def seconds(self) -> float | None:
        """The running time."""
        time = self.report.get("runtime_upper_bound_ns")
        return None if time is None else time / 1e9

    def __repr__(self) -> str:
        if self.valid:
            return f"{self.status}: {self.qubits} qubits, {self.seconds:g} s"
        return f"{self.status}: {self.report.get('message') or self.report.get('code') or ''}"


@dataclass(frozen=True, repr=False)
class Compilation(Shown):
    """One compile, from the source down to the last stage that ran.

    In a notebook it shows as the website's Explorer: every pass, what it changed, and the verdict.
    """

    trace: Mapping = field(repr=False)
    verdict: Verdict | None = None

    def __str__(self) -> str:
        """The verdict, what each layer came to, and what the schedule needs of the machine."""
        verdict = str(self.verdict or self.trace["result"]["status"])
        lengths = (
            f".{name} {len(text.splitlines())} lines" for name, text in self.trace["layers"].items()
        )
        out = [verdict, f"  {' → '.join(lengths)}"]
        if self.verdict and self.verdict.valid:
            has = self.verdict.report["machine"]
            needs = self.verdict.report["service_reservations"]
            peaks = {"qubits": self.verdict.qubits, **needs}
            used = (
                f"{name} {peak:,} of {has[name]['value']:,}"
                for name, peak in peaks.items()
                if name in has
            )
            out.append(f"  at the peak: {', '.join(used)}")
        for one in self.trace["diagnostics"]:
            stage = "note" if one["severity"] == "info" else STAGE_TITLES[one["stage"]]
            out.append(f"  {stage}: {one['message']}")
        for name, found in self.trace["result"].get("findings", {}).items():
            if found["count"]:
                out.append(f"  note: {FINDINGS[name]} (.sysprog, line {found['line']})")
        return "\n".join(out)

    __repr__ = __str__

    def _layer(self, name: str) -> Document | None:
        text = self.trace["layers"].get(name)
        return None if text is None else Document(name, text)

    @cached_property
    def rewriting(self) -> Rewriting | None:
        """Every rule the compiler used, from the first gate to the timed system calls."""
        return read_rewriting(self.trace)

    def check(self, lean: Lean | None = None) -> Argument:
        """Prove in Lean that the compiled files mean the program: no measurement tells them apart.

        Lean reads the `.prog`, the `.qppm` and the `.qec`, compares them with its own copy of the
        compiler's rules, and applies the theorems about these rules, at the sizes of the compile.
        The `.qec` is part of it for `surface(d=3)`.  A small program takes some ten seconds, an
        adder of a few bits about a minute.
        """
        from .certificate import certificate_of
        from .lean import Lean

        return certificate_of(self, lean or Lean())

    def noise(
        self,
        logical: float = 1e-6,
        magic: float = 1e-6,
        idle: float = 1e-6,
        *,
        success: float = 1,
        hardware: str | Path = "si1000",
        **constants: float,
    ) -> Noise:
        """Where this program can fail, what each fault does, and the success that is left.

        `logical`, `magic` and `idle` are the probabilities that a logical measurement, a magic
        state and one block in one round fail.  They are yours: the compiler does not know them.
        `success` is the success probability of the program without noise.  `hardware` is a noise
        profile for the physical circuit of one round (a name from `noise.HARDWARE`, or a `.noise`
        file), and the constants of the profile can be set by name, as in `p=0.002`.
        """
        from .noise import Rates, noise_of

        return noise_of(self, Rates(logical, magic, idle), success, hardware, constants)

    @property
    def prog(self) -> Document | None:
        """The algorithm."""
        return self._layer("prog")

    @property
    def qppm(self) -> Document | None:
        """The Pauli-product measurements."""
        return self._layer("qppm")

    @property
    def qec(self) -> Document | None:
        """The codes and the lattice surgery."""
        return self._layer("qec")

    @property
    def sys(self) -> Document | None:
        """The timed system calls."""
        return self._layer("sysprog")

    def page(self) -> str:
        """The steps as a web page that needs no other file."""
        told = self.rewriting and self.rewriting.page_state()
        return page("trace", {"trace": self.trace, "rewriting": told})


# How a stage names the line of its own input that it refuses.
LOCATED = re.compile(r"\.[\\/]program\.\w+:(\d+): (?:in `[^`]*`: )?(.+)")


def _message(log: str) -> str:
    """The line of a stage's output that says why it refused: its last complaint."""
    lines = [line.strip() for line in log.splitlines() if line.strip()]
    line = next(filter(COMPLAINT.search, reversed(lines)), lines[-1] if lines else "")
    return re.sub(r"^[\w ]+ refused: (?:error )?", "", line)


def _line_named(message: str, source: str) -> int | None:
    """The line of `source` that a refusal points at, by number or by the text it quotes."""
    if stated := re.search(r"\bline (\d+)\b", message):
        return int(stated[1])
    lines = source.split("\n")
    quoted = re.findall(r"\bGot: (.+)$", message)
    quoted += [text.split(": ")[-1] for text in re.findall(r'["`]([^"`\\]{3,})["`]', message)]
    quoted += re.findall(r"\b[A-Za-z_]\w*\[[^\]\s]+\]", message)
    for text in filter(None, map(str.strip, quoted)):
        for number, line in enumerate(lines, 1):
            if len(text) > 2 and text in line:
                return number
    return None


def _summary(report: Mapping) -> dict:
    """The parts of a VM report that the pages show."""
    keep = (
        "status code message line scope initial_data_qubits peak_qubits_upper_bound "
        "runtime_upper_bound_ns service_reservations dynamic_instruction_count dynamic_call_count"
    ).split()
    out = {key: report[key] for key in keep if key in report}
    out["machine"] = {
        key: amount["value"] if isinstance(amount, dict) else amount
        for key, amount in report.get("machine", {}).items()
    }
    counts = report.get("location", {}).get("opcode_counts", {})
    out["opcode_counts"] = {name: count for name, count in counts.items() if count}
    found = report.get("protocol_findings", {})
    out["findings"] = {
        name: {"count": found[name]["count"], "line": found[name].get("first_line")}
        for name in FINDINGS
        if isinstance(found.get(name), dict) and found[name].get("count") is not None
    }
    return out


class _Run:
    """The stages of one compile, run in a folder of their own."""

    def __init__(self, folder: Path, layer: str, text: str, machine: str, inputs: str, limit):
        self.folder, self.limit = folder, limit
        self.verdict: Verdict | None = None
        self.trace: dict[str, Any] = {
            "source": {"layer": layer, "text": text},
            "options": {"machine": machine, "inputs": inputs},
            "layers": {layer: text},
            "stages": [],
            "diagnostics": [],
            "result": {"ok": False, "status": "NOT_RUN", "failedStage": None},
        }
        for name, content in {layer: text, "machine": machine, "inputs": inputs}.items():
            self.file(name).write_text(content, encoding="utf-8", newline="\n")

    def file(self, name: str) -> Path:
        return self.folder / f"program.{name}"

    def stage(self, source: str, target: str | None, tool: str, *arguments) -> str | None:
        """Run one program; its output text, or None when it refused."""
        name = f"{source}-{target}" if target else "vm"
        done = run(tool, *arguments, limit=self.limit)
        log = (done.stdout + done.stderr).replace(str(self.folder), ".").strip()
        shown = " ".join([tool, *map(str, arguments)]).replace(str(self.folder), ".")
        self.record(name, tool, shown, log)
        if target is None:
            return done.stdout
        if done.returncode:
            for line, message in LOCATED.findall(log):
                self.refuse(source, message, line=int(line))
            if not self.trace["diagnostics"]:
                self.refuse(source, _message(log) or f"{tool} exited with status {done.returncode}")
            return None
        text = self.trace["layers"][target] = self.file(target).read_text(encoding="utf-8")
        return text

    def record(self, name: str, tool: str, command: str = "", log: str = "") -> None:
        """Add a stage, which a refusal may turn to failed."""
        stage = {"id": name, "tool": tool, "command": command, "status": "ok", "log": log}
        self.trace["stages"].append(stage | {"passes": []})

    def passes(self, folder: Path) -> None:
        """Record the passes the last stage printed: files such as `1_P4_merge.txt`."""
        for path in sorted(folder.glob("*.txt")):
            _, number, name = path.stem.split("_", 2)
            name = re.sub(r"__(.*?)_$", r" (\1)", name).replace("_", " ")
            text = path.read_text(encoding="utf-8")
            self.trace["stages"][-1]["passes"].append({"id": number, "name": name, "text": text})
        if (report := folder / "rewriting.json").exists():
            self.trace["stages"][-1]["rewriting"] = json.loads(report.read_text(encoding="utf-8"))

    def refuse(self, layer: str, message: str, *, line: int | None = None, code=None) -> None:
        """Record that the last stage refused the program of `layer`."""
        stage = self.trace["stages"][-1]
        stage["status"] = "failed"
        self.trace["result"] |= {
            "status": "COMPILE_FAILED",
            "failedStage": stage["id"],
            "code": code,
        }
        self.remark(stage["id"], message, layer=layer, line=line, code=code)

    def remark(
        self, stage: str, message: str, *, layer: str, line=None, code=None, severity="error"
    ) -> None:
        """Add a message about a stage, with the line of the layer that it names."""
        line = line or _line_named(message, self.trace["layers"][layer])
        message = message.replace(OTHER_CODE, IN_FULL[OTHER_CODE])
        one = {"stage": stage, "severity": severity, "code": code, "message": message}
        self.trace["diagnostics"].append(one | {"layer": layer, "line": line})

    def check(self, *arguments) -> None:
        """Replay the listing on its machine."""
        answer = self.stage("sysprog", None, "formalrv-vm", *arguments) or ""
        if not answer.lstrip().startswith("{"):
            log = self.trace["stages"][-1]["log"]
            self.refuse("sysprog", log or "the resource VM gave no answer")
            return
        report = json.loads(answer)
        self.verdict = Verdict(report)
        summary = _summary(report)
        self.trace["stages"][-1] |= {"log": "", "verdict": summary}
        if not self.verdict.valid:
            message = report.get("message") or f"the resource VM answered {self.verdict.status}"
            message = IN_FULL.get(message, message)
            self.refuse("sysprog", message, line=report.get("line"), code=report.get("code"))
        self.trace["result"] |= {
            "ok": self.verdict.valid,
            "status": self.verdict.status,
            "peakQubits": report.get("peak_qubits_upper_bound"),
            "runtimeNs": report.get("runtime_upper_bound_ns"),
            "services": summary.get("service_reservations"),
            "opcodes": summary["opcode_counts"],
            "findings": summary["findings"],
        }

    def sizes(self, layer: str) -> dict[str, str]:
        """The value of each parameter of a layer that has one, from the inputs or its `witness`."""
        text = self.trace["layers"][layer]
        names = ",".join(PARAMS.findall(text)).replace(" ", "").split(",")
        stated = " ".join(WITNESS.findall(text)) + "\n" + self.trace["options"]["inputs"]
        values = dict(re.findall(r"(\w+)\s*=\s*(\d+)", stated))
        return {name: values[name] for name in names if name in values}

    def unused(self) -> None:
        """Note the inputs that the program does not mention: a distance given as a size, a typo."""
        layer, text = self.trace["source"].values()
        words = set(re.findall(r"\w+", PARAMS.sub("", text)))
        for name in dict.fromkeys(GIVEN.findall(self.trace["options"]["inputs"])):
            if name not in words:
                stage = self.trace["stages"][0]["id"]
                self.remark(stage, UNUSED.format(name), layer=layer, severity="info")

    @staticmethod
    def open_parameters(inputs: list[str], listing: str) -> list[str]:
        """The parameters of a listing that neither its `witness` nor the inputs give a value."""
        stated = re.findall(r"(\w+)=", " ".join(WITNESS.findall(listing)))
        stated += [line.split("=")[0].strip() for line in inputs]
        names = re.findall(r"\w+", " ".join(PARAMS.findall(listing)))
        return [name for name in names if name not in stated]

    @classmethod
    def needed(cls, inputs: str, listing: str) -> list[str]:
        """The lines of the inputs that a listing asks for: its tables, and its open parameters."""
        asked = cls.open_parameters([], listing)
        lines = [line for line in inputs.splitlines() if line.strip()]
        return [line for line in lines if "[" in line or line.split("=")[0].strip() in asked]

    def all(self, code: str, distance: int) -> None:
        """Every stage from the source's layer on; stops at the first refusal."""
        if "prog" in self.trace["layers"] and not self.rewritten():
            return
        if "qppm" in self.trace["layers"]:
            self.from_measurements(code, distance)
        else:
            self.from_codes()

    def rewritten(self) -> bool:
        """`.prog` to `.qppm`, with the passes."""
        dump = self.folder / "prog-passes"
        paths = ("--source", self.file("prog"), "-o", self.file("qppm"), "--dump", dump)
        # `--canon` is the spelling of Lean's own compilation
        if self.stage("prog", "qppm", "formalrv-qppm", *paths, "--canon") is None:
            return False
        self.passes(dump)
        return True

    def from_measurements(self, code: str, distance: int) -> None:
        """The stages below `.qppm`.

        A program that one of them refuses is compiled again with its loops written out, trip after
        trip.  When that is refused too, the record is that of the program with its loops.
        """
        text = self.trace["layers"]["qppm"]
        if not PROGRAM.search(text):
            message = "no `program`: a gadget goes below .qppm with the program that calls it"
            self.remark("qppm-qec", message, layer="qppm")
            self.trace["result"]["status"] = "NEEDS_PROGRAM"
            return
        if named := CODE_LINE.search(text):
            code, distance = named[1], int(named[2] or 3)
        above = deepcopy(self.trace)
        if self.encoded(code, distance, *LOOPS):
            self.from_codes()
        if not self.trace["result"]["failedStage"]:
            return
        refused, verdict, self.trace = self.trace, self.verdict, above
        if self.encoded(code, distance, "written-out"):
            reason = refused["diagnostics"][0]["message"]
            self.trace["stages"][-1]["log"] = WRITTEN_OUT.format(reason)
            self.from_codes()
        if not self.trace["result"]["ok"]:
            self.trace, self.verdict = refused, verdict

    def encoded(self, code: str, distance: int, *loops: str) -> bool:
        """`.qppm` to `.qec`; `loops` are the passes that rewrite its loops."""
        choice = ["--code", code, "--distance", distance, "-o", self.file("qec")]
        choice += ["--closed-program"]  # the gadgets that the program calls
        for name in ("synth-rotations", *loops):  # small rotations as their Clifford+T words
            choice += ["--opt", name]
        for name, value in self.sizes("qppm").items():
            choice += ["--specialize", f"{name}={value}"]
        return self.stage("qppm", "qec", "formalrv-qec", self.file("qppm"), *choice) is not None

    def from_codes(self) -> None:
        """The stages below `.qec`: the listing, and its replay on the machine."""
        layers, options = self.trace["layers"], self.trace["options"]
        if "qec" in layers:
            if not options["machine"].strip():
                self.trace["result"]["status"] = "NEEDS_MACHINE"
                return
            dump = self.folder / "system-passes"
            shutil.rmtree(dump, ignore_errors=True)
            point = ("--machine", self.file("machine"), "--point", self.file("inputs"))
            choice = ("--opt", SYSTEM_OPTIONS, "--maintenance", "explicit")
            paths = (self.file("qec"), "-o", self.file("sysprog"), "--dump", dump)
            if self.stage("qec", "sysprog", "formalrv-sys", *paths, *point, *choice) is None:
                if missing := self.open_parameters(options["inputs"].splitlines(), layers["qec"]):
                    self.trace["diagnostics"] = []
                    self.refuse("qec", MISSING_VALUE.format(missing[0]))
                return
            self.passes(dump)
        given = self.needed(options["inputs"], layers["sysprog"])
        if missing := self.open_parameters(given, layers["sysprog"]):
            self.record("vm", "formalrv-vm")
            self.refuse("sysprog", MISSING_VALUE.format(missing[0]))
            return
        self.file("inputs").write_text("\n".join(given), encoding="utf-8", newline="\n")
        inputs = ("--inputs", self.file("inputs")) if given else ()
        self.check(
            self.file("sysprog"), "--json", "--validate-resources", "--exact-footprints", *inputs
        )
        stated, other = map(MACHINE.search, (layers["sysprog"], options["machine"]))
        if stated and other and stated[0].split() != other[0].split():
            self.remark("vm", OWN_MACHINE, layer="sysprog", severity="info")


def compile_text(
    layer: str,
    text: str,
    *,
    machine: str = "",
    inputs: str = "",
    code: str = "surface",
    distance: int = 3,
    limit: float | None = None,
) -> Compilation:
    """Compile a program text down the stack; a refusal is recorded in the trace.

    A `code` line of the program decides the code; `code` and `distance` are for a program without
    one.  Without a machine the compile stops at `.qec`.  `limit` is the time for each stage, in
    seconds.
    """
    with tempfile.TemporaryDirectory(prefix="formalrv-") as folder:
        run_ = _Run(Path(folder), layer, text, machine, inputs, limit)
        run_.all(code, distance)
        run_.unused()
    return Compilation(run_.trace, run_.verdict)


def inputs_of(point: Mapping | None) -> str:
    """The sizes `{n: 4, a: 5}` as the compiler and the VM read them."""
    given = {} if point is None else point
    if not isinstance(given, Mapping):
        raise TypeError(f"{point!r} gives no name its value: write point={{prog.param.n: 4}}")
    return "".join(f"{num(name).text}={natural(value).text}\n" for name, value in given.items())


def chosen_code(code: Code | None) -> dict[str, Any]:
    """A code as the choices of `compile_text`; none for the code of the program itself."""
    if code is None:
        return {}
    if not isinstance(code, Code):
        raise TypeError(f"{code!r} is not a code; write code=frv.surface(d=3)")
    return {"code": code.family, "distance": code.distance}


def compile_document(
    document: Document, *, machine, code: Code | None, point: Mapping | None
) -> Compilation:
    """Compile what Python wrote; a refusal by the compiler is raised, with its place in Python."""
    __tracebackhide__ = True
    done = compile_text(
        document.layer,
        document.source(),
        machine="" if machine is None else machine_source(machine),
        inputs=inputs_of(point),
        **chosen_code(code),
    )
    if done.trace["result"]["failedStage"] and done.verdict is None:
        refusals = [_placed(one, document) for one in done.trace["diagnostics"]]
        raise CompileError("\n".join(refusals), done)
    return done


def _placed(diagnostic: Mapping, document: Document) -> str:
    """The message of a refusal after the refused line, or the place in Python that wrote it."""
    message, line = diagnostic["message"], diagnostic["line"]
    if not (line and diagnostic["layer"] == document.layer):
        return message
    place = document.place_of(line) if isinstance(document, Source) else f"line {line}"
    return f"{place}: {message.removeprefix(f'line {line}: ')}" if place else message
