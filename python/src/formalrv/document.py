"""A program text of one layer: read, written, compiled and drawn."""

from __future__ import annotations

from collections.abc import Mapping
from pathlib import Path
from typing import TYPE_CHECKING, ClassVar

from .names import absent
from .web import Shown, page

if TYPE_CHECKING:
    from .codes import Code
    from .compilation import Compilation
    from .explorer import Explorer

LAYERS = ("prog", "qppm", "qec", "sysprog")
SHORT = 60  # lines of a program that are shown with its name


class Document(Shown):
    """The text of a program at one layer."""

    layer: str
    elsewhere: ClassVar[Mapping[str, str]] = {}  # what stands here for a name that other tools use
    _height = 560

    def __init__(self, layer: str, text: str):
        if layer not in LAYERS:
            raise ValueError(f"{layer!r} is not a layer; choose from {', '.join(LAYERS)}")
        self.layer = layer
        self._text = text

    @classmethod
    def read(cls, path: Path | str) -> Document:
        """The program in a file; its suffix names the layer."""
        path = Path(path)
        if path.suffix[1:] not in LAYERS:
            raise ValueError(f"{path.name} is not a .prog, .qppm, .qec or .sysprog file")
        return Document(path.suffix[1:], path.read_text(encoding="utf-8-sig"))

    def __getattr__(self, name: str):
        """Refuse a name that a program does not have, and say what was probably meant."""
        if name == "layer":  # a program that is being copied has no layer yet
            raise AttributeError(name)
        raise AttributeError(absent(name, f"a .{self.layer} program", dir(self), self.elsewhere))

    def source(self) -> str:
        """The program text."""
        return self._text

    def __str__(self) -> str:
        return self.source()

    def __repr__(self) -> str:
        """What it is, and the text if it is short."""
        text = self.source().rstrip()
        lines = len(text.splitlines())
        title = f"<{type(self).__name__}: a .{self.layer} program of {lines} lines>"
        return title if lines > SHORT else f"{title}\n{text}"

    def write(self, path: Path | str) -> Path:
        """Write the text to a file and return its path."""
        target = Path(path)
        target.write_text(self.source(), encoding="utf-8", newline="\n")
        return target

    def compile(
        self, machine=None, *, code: Code | None = None, point: Mapping | None = None
    ) -> Compilation:
        """Compile down the stack and check the result.

        Without a machine the compilation ends at codes and lattice surgery.  With one it goes on
        to timed system calls, and the resource VM replays them.  `point` gives the sizes:
        `prog.compile(machine, point={n: 4, a: 5})`.  A `code` line of the program decides the code;
        `code` is for a program without one.
        """
        from .compilation import compile_document

        __tracebackhide__ = True
        return compile_document(self, machine=machine, code=code, point=point)

    def explore(self, machine=None, *, point: Mapping | None = None) -> Explorer:
        """Open the program in the live Explorer: edit it, compile it, step through every pass.

        In a notebook the Explorer appears in the cell; elsewhere, `prog.explore(machine).show()`.
        """
        from .explorer import Explorer

        return Explorer(self, machine, point)

    @property
    def _title(self) -> str:
        return f"program {self.layer}"

    def page(self) -> str:
        """The drawing and the text, linked, as a web page that needs no other file."""
        return page("program", {"text": self.source(), "layer": self.layer})
