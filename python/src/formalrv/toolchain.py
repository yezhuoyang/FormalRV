"""The compiler and the resource VM, run as programs.

Each stage is one program.  It is looked for beside this package, then in the FormalRV checkout
named by the environment variable `FORMALRV_HOME`, then on `PATH`.
"""

from __future__ import annotations

import json
import os
import re
import shutil
import subprocess
import tempfile
from collections.abc import Mapping
from dataclasses import dataclass
from functools import cache
from pathlib import Path

from .document import Document
from .expr import Num
from .machine import Machine
from .source import Code, Unit

# The installed name of each stage, and where a checkout builds it.
STAGES = {
    "formalrv-qppm": "compiler/_build/default/bin/prepare_qppm",
    "formalrv-qec": "compiler/_build/default/bin/prepare_qec",
    "formalrv-sys": "compiler/_build/default/bin/qec_sys_staged",
    "formalrv-vm": "ftq_vm/ocaml/_build/default/resource_vm",
}
SYSTEM_OPTIONS = "derive-contracts,region-qubits"


class CompileError(Exception):
    """A stage refused the program; the text is the stage's own message."""


class ToolchainError(Exception):
    """A program of the toolchain is missing."""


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


@dataclass(frozen=True)
class Compilation:
    """The stages of one compilation, from the source down to the last one requested."""

    prog: Document | None = None
    qppm: Document | None = None
    qec: Document | None = None
    sys: Document | None = None
    verdict: Verdict | None = None


def locate(name: str) -> Path:
    """The program of one stage."""
    suffix = ".exe" if os.name == "nt" else ""
    candidates = [Path(__file__).parent / "bin" / (name + suffix)]
    if home := os.environ.get("FORMALRV_HOME"):
        candidates.append(Path(home) / (STAGES[name] + ".exe"))
    for candidate in candidates:
        if candidate.is_file():
            return candidate
    if found := shutil.which(name):
        return Path(found)
    raise ToolchainError(
        f"{name} is not installed; set FORMALRV_HOME to a built FormalRV checkout or put it on PATH"
    )


def _run(name: str, *arguments, accept_failure: bool = False) -> str:
    home = os.environ.get("FORMALRV_HOME")
    done = subprocess.run(
        [str(locate(name)), *map(str, arguments)],
        capture_output=True,
        text=True,
        encoding="utf-8",
        errors="replace",
        cwd=home or None,
    )
    if done.returncode and not accept_failure:
        raise CompileError((done.stderr or done.stdout).strip())
    return done.stdout


@cache
def code_definitions(code: Code, factors: int) -> str:
    """The `codes:` section for `code`, with merges of up to `factors` factors.

    The compiler writes it, so Python holds no copy of a code.
    """
    measured = "\n".join(
        f"  measure {' '.join(f'Z q[{i}]' for i in range(count))} -> c[{count}]"
        for count in range(1, factors + 1)
    )
    with tempfile.TemporaryDirectory(prefix="formalrv-") as folder:
        qppm, qec = Path(folder) / "codes.qppm", Path(folder) / "codes.qec"
        qppm.write_text(f"program[q: {factors}, c: {factors + 1}]:\n{measured}\n", "utf-8")
        _run("formalrv-qec", qppm, "--code", code.family, "--distance", code.distance, "-o", qec)
        text = qec.read_text("utf-8")
    return text[text.index("codes:") : text.index("\nprogram[")].rstrip()


def _explain(output: str, units: Mapping[str, Unit]) -> str:
    """A stage's message without its OCaml wrapping, and the Python place of the unit it names."""
    text = output.strip()
    if wrapped := re.search(r'\w\("(.*)"\)\s*$', text, re.S):
        text = _unescape(wrapped.group(1))
    text = re.sub(r"^error\s+", "", text)
    if named := re.match(r"\[(\w+)\]\s*", text):
        unit = units.get(named.group(1))
        place = f"{named.group(1)} ({unit.origin})" if unit else named.group(1)
        text = f"{place}: {text[named.end() :]}"
    return text


def _unescape(text: str) -> str:
    """The text of an OCaml string literal, whose other bytes are written in decimal."""
    data = re.sub(
        rb"\\(\d{3})", lambda byte: bytes([int(byte.group(1)) % 256]), text.encode("utf-8")
    )
    return data.decode("utf-8", errors="replace").replace('\\"', '"').replace("\\n", "\n")


def compile_document(
    document: Document,
    *,
    distance: int,
    family: str,
    machine: Machine | None,
    point: Mapping[Num, int],
) -> Compilation:
    """Compile down the stack; without a machine, stop at `.qec`."""
    try:
        return _compile(document, distance, family, machine, point)
    except CompileError as refusal:
        units = getattr(document, "units", {})
        raise CompileError(_explain(str(refusal), units)) from None


def _compile(
    document: Document,
    distance: int,
    family: str,
    machine: Machine | None,
    point: Mapping[Num, int],
) -> Compilation:
    stages: dict[str, Document] = {document.layer: document}
    with tempfile.TemporaryDirectory(prefix="formalrv-") as folder:
        file = {layer: Path(folder) / f"program.{layer}" for layer in ("prog", "qppm", "qec")}
        file["sys"], file["machine"] = Path(folder) / "program.sysprog", Path(folder) / "m.machine"
        inputs = Path(folder) / "point.inputs"
        document.write(file[document.layer])
        if document.layer == "prog":
            _run("formalrv-qppm", "--source", file["prog"], "-o", file["qppm"])
            stages["qppm"] = Document.read(file["qppm"])
        if document.layer in ("prog", "qppm"):
            _run(
                "formalrv-qec",
                file["qppm"],
                "--code",
                family,
                "--distance",
                distance,
                "-o",
                file["qec"],
            )
            stages["qec"] = Document.read(file["qec"])
        if machine is None:
            return Compilation(**stages)
        file["machine"].write_text(machine.source(), encoding="utf-8", newline="\n")
        inputs.write_text(
            "".join(f"{name.text}={value}\n" for name, value in point.items()),
            encoding="utf-8",
            newline="\n",
        )
        if document.layer != "sys":
            _run(
                "formalrv-sys",
                file["qec"],
                "--machine",
                file["machine"],
                "--opt",
                SYSTEM_OPTIONS,
                "--maintenance",
                "explicit",
                "--point",
                inputs,
                "-o",
                file["sys"],
            )
            stages["sys"] = Document.read(file["sys"])
        output = _run(
            "formalrv-vm",
            file["sys"],
            "--json",
            "--validate-resources",
            *(("--inputs", inputs) if point else ()),
            accept_failure=True,
        )
    return Compilation(**stages, verdict=Verdict(json.loads(output)))
