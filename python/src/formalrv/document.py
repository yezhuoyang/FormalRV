"""A program text of one layer: read, written, compiled and drawn."""

from __future__ import annotations

import html
from collections.abc import Mapping
from pathlib import Path

SUFFIXES = {".prog": "prog", ".qppm": "qppm", ".qec": "qec", ".sysprog": "sys"}


class Document:
    """The text of a program at one layer."""

    layer: str

    def __init__(self, layer: str, text: str):
        self.layer = layer
        self._text = text

    @classmethod
    def read(cls, path: Path | str) -> Document:
        """The program in a file; its suffix names the layer."""
        path = Path(path)
        if path.suffix not in SUFFIXES:
            raise ValueError(f"{path.name} is not a .prog, .qppm, .qec or .sysprog file")
        return Document(SUFFIXES[path.suffix], path.read_text(encoding="utf-8"))

    def source(self) -> str:
        """The program text."""
        return self._text

    def __str__(self) -> str:
        return self.source()

    def write(self, path: Path | str) -> Path:
        """Write the text to a file and return its path."""
        target = Path(path)
        target.write_text(self.source(), encoding="utf-8", newline="\n")
        return target

    def compile(self, machine=None, *, code=None, point: Mapping | None = None):
        """Compile down the stack and check the result.

        Without a machine the compilation ends at codes and lattice surgery.  With one it goes on
        to timed system calls, and the resource VM replays them.  `point` gives the sizes:
        `prog.compile(machine, point={n: 4, a: 5})`.
        """
        from .toolchain import compile_document

        code = code or getattr(self, "chosen_code", None)
        family, distance = ("surface", 3) if code is None else (code.family, code.distance)
        return compile_document(
            self, distance=distance, family=family, machine=machine, point=dict(point or {})
        )

    def show(self) -> Path:
        """Draw the program and open the drawing in a browser."""
        import tempfile
        import webbrowser

        target = Path(tempfile.mkdtemp(prefix="formalrv-")) / f"program-{self.layer}.html"
        target.write_text(self.page(), encoding="utf-8", newline="\n")
        webbrowser.open(target.as_uri())
        return target

    def page(self) -> str:
        """The drawing as a web page that needs no other file."""
        from .draw import page

        return page(self.source(), self.layer)

    def _repr_html_(self) -> str:
        """The drawing inside a notebook."""
        return (
            f'<iframe srcdoc="{html.escape(self.page())}" '
            'style="width:100%;height:480px;border:0"></iframe>'
        )
