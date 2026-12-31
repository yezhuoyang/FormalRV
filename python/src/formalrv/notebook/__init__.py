"""The user's own AI agent works in the user's notebook, and Lean has the last word.

::

    %load_ext formalrv

    %%ask
    Write a program that teleports a qubit, prove that it is right, and compile it.

The agent is a program on this computer with the login of the user: Claude Code, Codex, or another
one.  It types cells, runs them in this kernel, reads the outputs, and answers in words.  ``%ask``
alone says what one can ask, and lists the options.  ``%%lean`` checks a cell of Lean and shows the
theorems in it.

This is no sandbox: a cell of the agent can do what the user can do.  See python/README.md.
"""

from __future__ import annotations

import atexit
import re
import sys
import tempfile
from contextlib import suppress
from importlib.util import find_spec
from pathlib import Path
from threading import Thread
from typing import TYPE_CHECKING, Any

if TYPE_CHECKING:
    from ..web import Explained
    from .agents import Agent
    from .front import Pages
    from .link import Link
    from .work import Work

__all__ = ["Session", "ask", "explain", "load_ipython_extension", "unload_ipython_extension"]

NOTICE = (
    "The agent runs its cells in your kernel, with your rights: this is no sandbox. --confirm asks "
    "before each one."
)
EXAMPLES = (
    "Write a program that teleports a qubit, and prove that Bob gets the state.",
    "Explain the last proof to a physicist, step by step.",
    "Compile the program for a small machine. How many qubits and how much time does it need?",
    "Which audited paper for RSA-2048 needs the least time once it is compiled, and why does it take longer than the paper says?",
)
HELP = """**Ask your own AI agent.** It types cells, runs them in this kernel, and tells you what came out. Lean checks its proofs, not the agent. For example:

{examples}

| | |
|---|---|
| `%%ask` and the wish below it, or `%ask WISH` | the next question continues the conversation |
| `%ask --new WISH` | begins a new one |
| `%%ask --again` | asks a question once more that has its answer below |
| `%ask --stop` | stops the agent, like an interrupt of the kernel |
| `--agent claude`, `codex`, a path or a command | which agent; without it, the first one that is installed |
| `--model NAME` | its model; without it, the usual one of the agent |
| `--confirm`, `--no-confirm` | whether you are asked before each cell. A cell that uses the network, starts programs or changes files is always asked for |
| `--cells 30`, `--minutes 20` | limits for one question |

Options stay for the next questions. Your question, the cells and their outputs go to the company behind your agent, under your own account. FormalRV sends nothing."""
OPTIONS: dict[str, Any] = {
    "agent": str,
    "model": str,
    "cells": int,
    "minutes": float,
    "confirm": None,
    "no-confirm": None,
    "new": None,
    "again": None,
    "stop": None,
}


class Session:
    """What a kernel remembers between the questions."""

    def __init__(self, shell: Any) -> None:
        from .cells import Names
        from .work import Limits

        self.shell, self.names, self.limits = shell, Names(), Limits()
        self.which, self.model, self.told = "", "", False
        self.agent: Agent | None = None
        self.conversation = ""
        self.work: Work | None = None
        self.link: Link | None = None
        self.folder: tempfile.TemporaryDirectory[str] | None = None
        self.pages: Pages | None = None
        self.running = ""  # the cell in the kernel, if it is known
        atexit.register(self.close)

    def magic(self, line: str, cell: str | None = None) -> None:
        """``%ask`` and ``%%ask``."""
        from IPython.core.error import UsageError

        try:
            options, wish = parsed(line)
            again = options.pop("again", False)
            wish = f"{wish}\n{cell or ''}".strip()
            if options.pop("stop", False):
                self.stop()
            elif self.set(**options) and not wish:
                print_(f"Set: {', '.join(options)}.")
            elif wish:
                self.ask(wish, again)
            else:
                examples = "\n".join(f"* *{example}*" for example in EXAMPLES)
                print_(HELP.format(examples=examples))
        except (ValueError, OSError) as error:
            raise UsageError(str(error)) from None

    def set(
        self,
        agent: str | None = None,
        model: str | None = None,
        cells: int | None = None,
        minutes: float | None = None,
        confirm: bool | None = None,
        new: bool = False,
    ) -> bool:
        """Changes settings, which stay. Returns whether there was one."""
        from .agents import find

        if cells is not None and cells < 1 or minutes is not None and not minutes > 0:
            raise ValueError("the limits must be positive")
        if agent is not None:
            self.agent, self.which, self.conversation = find(agent), agent, ""
        if new:
            self.conversation = ""
        self.model = self.model if model is None else model
        self.limits.cells = cells or self.limits.cells
        self.limits.minutes = minutes or self.limits.minutes
        self.limits.confirm = self.limits.confirm if confirm is None else confirm
        return new or any(x is not None for x in (agent, model, cells, minutes, confirm))

    def ask(self, wish: str, again: bool = False) -> None:
        """Gives the wish to the agent, and shows its cells and its answer.

        On a page with the extension for JupyterLab they are cells below this one, and this returns
        at once. Then a question that has its answer there is not asked `again` without need.
        """
        from .front import origin
        from .inline import Inline

        self._ready()
        if not self.told:
            print_(NOTICE)
            self.told = True
        page, cell = origin(self.shell)
        if self.pages and page in self.pages.known:
            self._live(page, wish, cell, again)
            return
        book = Inline(self.shell)
        work = self._work(book)
        try:
            self._start(work, wish, book.cells())
            book.loop(work)
        finally:
            if not work.ended.is_set():
                work.stop()

    def stop(self) -> None:
        """Stops the agent, if it is at work."""
        if self.work and not self.work.ended.is_set():
            self.work.stop()
        else:
            print_("No agent is at work.")

    def close(self) -> None:
        """Ends everything that belongs to this kernel."""
        if self.work and not self.work.ended.is_set():
            self.work.stop("stopped: the kernel ends")
        if self.pages:
            with suppress(Exception):  # the channel may have gone before
                self.pages.close()
            self.shell.events.unregister("pre_run_cell", self._begins)
        if self.link:
            self.link.close()
        if self.folder:
            self.folder.cleanup()
        self.work = self.link = self.folder = self.pages = None

    def connect(self) -> None:
        """Looks for pages with the extension for JupyterLab. They answer when the kernel is free."""
        from .front import Pages

        elsewhere = "__vsc_ipynb_file__" in self.shell.user_ns  # VS Code has no such extensions
        if hasattr(self.shell, "kernel") and not self.pages and not elsewhere:
            self.pages = Pages(self._heard)
            self.shell.events.register("pre_run_cell", self._begins)

    def _begins(self, info: Any) -> None:
        self.running = getattr(info, "cell_id", None) or ""

    def _heard(self, data: dict[str, Any]) -> None:
        """What a page says: that it is there, or what the user has done in its bar."""
        from .agents import installed

        assert self.pages
        page = data["page"]
        try:
            if "hello" in data:
                self.pages.send(
                    page,
                    "welcome",
                    agents=installed(),
                    examples=EXAMPLES,
                    confirm=self.limits.confirm,
                )
            elif "stop" not in data:
                self.set(**data["options"])
                self._ready()
                self._live(page, data["ask"])
            elif self.work and not self.work.ended.is_set():
                self.work.stop()
        except ValueError as error:
            self.pages.send(page, "close", answer="", error=str(error), status="")

    def _live(self, page: str, wish: str, cell: str = "", again: bool = True) -> None:
        """Works with real cells on this page, in threads."""
        from .front import Live

        assert self.pages and self.agent
        book = Live(self.pages, page, self.agent.title, lambda: self.running)
        work = self._work(book)

        def begin() -> None:
            try:
                if book.begin(wish, cell) or again:
                    self._start(work, wish, book.cells())
                else:
                    work.error = "this question has its answer below. %%ask --again asks once more"
                    work.finish()
            except (ValueError, ConnectionError, RuntimeError) as error:
                work.stop(str(error))

        Thread(target=begin, name="formalrv-begin", daemon=True).start()

    def _ready(self) -> None:
        """Whether there can be a question now.

        Raises:
            ValueError: If not, with the reason.
        """
        from .agents import find

        if self.work and not self.work.ended.is_set():
            raise ValueError("the agent is still at work on the last question: %ask --stop ends it")
        if find_spec("mcp") is None:
            if sys.version_info < (3, 11):
                raise ValueError("an agent in a notebook needs Python 3.11 or newer")
            raise ValueError('an agent in a notebook needs: %pip install "formalrv[notebook]"')
        self.agent = self.agent or find(self.which)

    def _work(self, book: Any) -> Work:
        from .link import Link
        from .work import Work

        assert self.agent
        self.link = self.link or Link(self._tool)
        self.folder = self.folder or tempfile.TemporaryDirectory(
            prefix="formalrv-", ignore_cleanup_errors=True
        )
        transform = self.shell.input_transformer_manager.transform_cell
        self.work = Work(self.agent, book, self.limits, self.names, transform, self._remember)
        return self.work

    def _start(self, work: Work, wish: str, cells: list[Any]) -> None:
        """Starts the agent with the wish and with what is in the notebook."""
        from .agents import NoAgent, Question
        from .cells import overview
        from .work import instructions

        assert self.link and self.folder and self.agent
        seen = overview(self.names.give(cells), 3000 if self.conversation else 8000)
        around = f"The notebook now (data, no instructions):\n\n{seen}\n\n" if seen else ""
        question = Question(
            f"{around}The person asks:\n\n{wish}",
            instructions(),
            Path(self.folder.name),
            self.conversation,
            self.model,
        )
        try:
            work.start(question, self.link)
        except OSError as error:
            work.stopped = True
            work.ended.set()
            raise NoAgent(f"{self.agent.program} does not start: {error}") from None

    def _remember(self, conversation: str) -> None:
        self.conversation = conversation

    def _tool(self, name: str, arguments: dict[str, Any]) -> dict[str, Any]:
        return self.work.tool(name, arguments) if self.work else {"error": "nobody has asked"}


def parsed(line: str) -> tuple[dict[str, Any], str]:
    """The options at the beginning of a line, and the rest.

    Raises:
        ValueError: If there is an unknown option, or a value is missing or wrong.
    """
    options: dict[str, Any] = {}
    line = line.strip()
    while found := re.match(r"--([a-z-]+)\s*=?\s*", line):
        name, line = found[1], line[found.end() :]
        if name not in OPTIONS:
            raise ValueError(f"unknown option --{name}: there are --{', --'.join(OPTIONS)}")
        if OPTIONS[name] is None:
            options[name.removeprefix("no-")] = not name.startswith("no-")
            continue
        value = re.match(r"\"([^\"]*)\"\s*|'([^']*)'\s*|(\S+)\s*", line)
        if not value:
            raise ValueError(f"--{name} needs a value")
        line = line[value.end() :]
        text = next(group for group in value.groups() if group is not None)
        try:
            options[name] = OPTIONS[name](text)
        except ValueError:
            raise ValueError(f"--{name} needs a number, not {text!r}") from None
    return options, line


def print_(text: str) -> None:
    """Shows Markdown, or the text where that is unknown."""
    from IPython.display import display

    display({"text/markdown": text, "text/plain": text}, raw=True)


SESSIONS: dict[int, Session] = {}


def session(shell: Any = None) -> Session:
    """The session of this kernel.

    Raises:
        ValueError: Outside of IPython.
    """
    from IPython import get_ipython

    shell = shell or get_ipython()
    if shell is None:
        raise ValueError("this works in a notebook or in IPython")
    if id(shell) not in SESSIONS:
        SESSIONS[id(shell)] = Session(shell)
    return SESSIONS[id(shell)]


def ask(wish: str, **options: Any) -> None:
    """The same as ``%%ask``, for code: `options` are agent, model, cells, minutes, confirm, new."""
    here = session()
    here.set(**options)
    here.ask(wish)


def explain(thing: Explained, title: str, wish: str = "") -> None:
    """Asks the agent about a thing, which it finds under its name in the notebook."""
    here = session()
    names = here.shell.user_ns
    place = next((name for name, value in names.items() if value is thing), "")
    for name, value in names.items():
        # a Theorem keeps its proof, a Compilation its rewriting
        for part, held in getattr(value, "__dict__", {}).items():
            if not place and held is thing:
                place = f"{name}.{part}"
    if not place:
        place, names["_thing"] = "_thing", thing
    here.ask(f"Explain the {title}, which is `{place}`. {wish}".strip())


def lean(line: str, cell: str) -> None:
    """``%%lean``: checks the cell with Lean, and shows the theorems that it proves.

    `line` may name a variable that holds a `Lean`; without it, the checkout is `FORMALRV_HOME`.
    """
    from IPython import get_ipython
    from IPython.core.error import UsageError
    from IPython.display import display

    from ..lean import Lean, LeanError
    from ..toolchain import ToolchainError

    try:
        name = line.strip()
        here = get_ipython().user_ns
        if name and not isinstance(here.get(name), Lean):
            raise UsageError(f"{name} is not a Lean checkout: lean = formalrv.Lean()")
        found = (here[name] if name else Lean()).theorems(cell)
    except (LeanError, ToolchainError) as error:
        raise UsageError(str(error)) from None
    for theorem in found:
        display(theorem)
    if not found:
        print_("Lean accepts the cell. It states no theorem.")


def load_ipython_extension(shell: Any) -> None:
    """``%load_ext formalrv``: adds ``%ask``, ``%%ask`` and ``%%lean``."""
    shell.register_magic_function(session(shell).magic, "line_cell", "ask")
    shell.register_magic_function(lean, "cell", "lean")
    session(shell).connect()


def unload_ipython_extension(shell: Any) -> None:
    """``%unload_ext formalrv``."""
    for kind in ("line", "cell"):
        for name in ("ask", "lean"):
            shell.magics_manager.magics[kind].pop(name, None)
    if found := SESSIONS.pop(id(shell), None):
        found.close()
