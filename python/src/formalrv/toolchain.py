"""The compiler and the resource VM, run as programs.

Each stage is one program.  It is looked for beside this package, then in the FormalRV checkout
named by the environment variable `FORMALRV_HOME`, then on `PATH`.
"""

from __future__ import annotations

import os
import shutil
import subprocess
import tempfile
import time
from collections.abc import Mapping, Sequence
from functools import cache
from pathlib import Path

from .codes import Code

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


def call(
    command: Sequence[str],
    *,
    folder: str | Path | None = None,
    variables: Mapping[str, str] | None = None,
    limit: float | None = None,
) -> subprocess.CompletedProcess[str]:
    """Run a program to its end and return what it printed. An interrupt ends the program too.

    `variables` are added to those of the environment, and `limit` is in seconds.
    """
    start = time.monotonic()
    with (
        tempfile.TemporaryFile("w+", encoding="utf-8", errors="replace") as out,
        tempfile.TemporaryFile("w+", encoding="utf-8", errors="replace") as err,
    ):
        process = subprocess.Popen(
            command,
            stdin=subprocess.DEVNULL,
            stdout=out,
            stderr=err,
            cwd=folder,
            env={**os.environ, **(variables or {})},
            creationflags=getattr(subprocess, "CREATE_NO_WINDOW", 0),
        )
        try:
            # Not `communicate` or `wait`: on Windows, before Python 3.12, they keep an interrupt
            # back until the program ends.
            while process.poll() is None:
                if limit is not None and time.monotonic() - start > limit:
                    raise subprocess.TimeoutExpired(command, limit)
                time.sleep(0.02)
        except BaseException:
            process.kill()
            process.wait()
            raise
        out.seek(0)
        err.seek(0)
        return subprocess.CompletedProcess(command, process.returncode, out.read(), err.read())


def run(name: str, *arguments, limit: float | None = None) -> subprocess.CompletedProcess[str]:
    """Run the program of one stage and return what it printed; `limit` is in seconds."""
    command = [str(locate(name)), *map(str, arguments)]
    try:
        return call(command, folder=os.environ.get("FORMALRV_HOME") or None, limit=limit)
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
