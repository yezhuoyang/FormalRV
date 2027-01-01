"""The programs that the package starts: their output, their limit, and an interrupt."""

import signal
import subprocess
import sys
import threading
import time

import pytest

from formalrv import Lean, ToolchainError, toolchain

SLEEP = [sys.executable, "-c", "import time; print('here', flush=True); time.sleep(60)"]


@pytest.fixture
def started(monkeypatch):
    """The processes that the package starts."""
    processes = []

    class Popen(subprocess.Popen):
        def __init__(self, *arguments, **options):
            super().__init__(*arguments, **options)
            processes.append(self)

    monkeypatch.setattr(subprocess, "Popen", Popen)
    return processes


def test_what_a_program_prints():
    code = (
        "import os, sys; print('⟩' * 300_000); print(os.environ['ONE'], file=sys.stderr); exit(3)"
    )
    utf8 = {"ONE": "1", "PYTHONIOENCODING": "utf-8"}
    done = toolchain.call([sys.executable, "-c", code], variables=utf8)
    assert (done.returncode, done.stdout, done.stderr) == (3, "⟩" * 300_000 + "\n", "1\n")


def test_a_program_that_takes_too_long(started):
    with pytest.raises(subprocess.TimeoutExpired):
        toolchain.call(SLEEP, limit=0.5)
    assert started[0].poll() is not None


def test_an_interrupt_ends_the_program_at_once(started):
    def interrupt():
        while not started:
            time.sleep(0.01)
        time.sleep(0.5)
        signal.raise_signal(signal.SIGINT)

    begin = time.monotonic()
    threading.Thread(target=interrupt).start()
    with pytest.raises(KeyboardInterrupt):
        toolchain.call(SLEEP)
    assert time.monotonic() - begin < 30
    assert started[0].poll() is not None


def test_lean_without_lake(tmp_path, monkeypatch):
    (tmp_path / ".lake/build/lib/lean/FormalRV").mkdir(parents=True)
    monkeypatch.setenv("PATH", str(tmp_path))
    with pytest.raises(ToolchainError, match="lake is not installed; see https://lean-lang.org"):
        Lean(tmp_path)._run("")
