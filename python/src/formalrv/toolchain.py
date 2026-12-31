"""The compiler and the resource VM, run as programs.

Each stage is one program.  It is looked for beside this package, then in the FormalRV checkout
named by the environment variable `FORMALRV_HOME`, then on `PATH`.
"""

from __future__ import annotations

import os
import shutil
import subprocess
import tempfile
from functools import cache
from pathlib import Path

from .source import Code

# The installed name of each stage, and where a checkout builds it.
STAGES = {
    "formalrv-qppm": "compiler/_build/default/bin/prepare_qppm",
    "formalrv-qec": "compiler/_build/default/bin/prepare_qec",
    "formalrv-sys": "compiler/_build/default/bin/qec_sys_staged",
    "formalrv-vm": "ftq_vm/ocaml/_build/default/resource_vm",
    "formalrv-noise": "compiler/_build/default/bin/sys_stim",
}


class CompileError(Exception):
    """A stage refused the program; the text is the stage's own message.

    `compilation` holds the stages up to the refusal, to be shown.
    """

    def __init__(self, message: str, compilation=None):
        super().__init__(message)
        self.compilation = compilation


class ToolchainError(Exception):
    """A program of the toolchain is missing."""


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


def run(name: str, *arguments, limit: float | None = None) -> subprocess.CompletedProcess[str]:
    """Run the program of one stage and return what it printed; `limit` is in seconds."""
    try:
        return subprocess.run(
            [str(locate(name)), *map(str, arguments)],
            capture_output=True,
            text=True,
            encoding="utf-8",
            errors="replace",
            cwd=os.environ.get("FORMALRV_HOME") or None,
            timeout=limit,
        )
    except subprocess.TimeoutExpired:
        message = f"{name} did not finish within {limit:g} s"
        return subprocess.CompletedProcess(name, 1, "", message)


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
        choice = ("--code", code.family, "--distance", code.distance, "-o", qec)
        done = run("formalrv-qec", qppm, *choice)
        if done.returncode:
            raise CompileError((done.stderr or done.stdout).strip())
        text = qec.read_text("utf-8")
    return text[text.index("codes:") : text.index("\nprogram[")].rstrip()
