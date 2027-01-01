"""The live Explorer: edit a program of any layer, compile it, and step through every pass.

The page is the website's.  Here the Python session behind it compiles: in a notebook through a
widget (`pip install "formalrv[notebook]"`), elsewhere through a server on this computer that only
the page with its secret address can reach.
"""

from __future__ import annotations

import json
import secrets
import sys
import webbrowser
from collections.abc import Mapping
from functools import cached_property
from http.server import BaseHTTPRequestHandler, ThreadingHTTPServer
from importlib.util import find_spec
from threading import Thread

from . import examples, machines, web
from .compilation import Compilation, compile_text, inputs_of
from .document import LAYERS, Document
from .machine import Machine, machine_source
from .toolchain import ToolchainError

STAGE_SECONDS = 120
LARGEST_PROGRAM = 1_000_000


class Explorer:
    """The Explorer on one program; `program` and `result` follow what happens on the page."""

    def __init__(
        self,
        document: Document,
        machine: Machine | None = None,
        point: Mapping | None = None,
        *,
        inputs: str = "",
    ):
        self._start = {
            "layer": document.layer,
            "text": document.source(),
            "machine": machine_source(machine or machines.EXAMPLE),
            "inputs": inputs or inputs_of(point),
        }
        self.program = Document(document.layer, document.source())
        self.result: Compilation | None = None

    def answer(self, request: Mapping):
        """Answer the page: `edit` reports the program on the screen, `compile` also compiles it."""
        layer, text = request["layer"], str(request["text"])
        if layer not in LAYERS:
            raise ValueError("not a program of one of the four layers")
        if len(text) > LARGEST_PROGRAM:
            raise ValueError(
                f"the program has {len(text):,} characters and the Explorer takes up to "
                f"{LARGEST_PROGRAM:,}; compile it with `Document.read(path).compile(machine)`"
            )
        self.program = Document(layer, text)
        if request["kind"] != "compile":
            return None
        try:
            self.result = compile_text(
                layer,
                text,
                machine=str(request["machine"]),
                inputs=str(request["inputs"]),
                limit=STAGE_SECONDS,
            )
        except ToolchainError as missing:
            return {"missing": str(missing)}
        return self.result.trace

    def reply(self, request: Mapping):
        """What the page is sent: the answer, or why there is none, so that it never waits."""
        try:
            return self.answer(request)
        except Exception as error:
            return {"missing": f"No answer from Python: {type(error).__name__}: {error}"}

    @cached_property
    def _page(self) -> str:
        state = {
            "start": self._start,
            "examples": [
                record | {"machine": examples.machine_text(record)}
                for record in examples.RECORDS.values()
            ],
            "machines": [
                {"id": name, "text": machine.source(), "title": title, "about": about}
                for name, machine, title, about in machines.PRESETS
            ],
        }
        return web.page("explorer", state, editor=True)

    @cached_property
    def _widget(self):
        import anywidget
        import traitlets

        class Widget(anywidget.AnyWidget):
            _esm = web.source("/page/widget.js")
            frame = traitlets.Unicode().tag(sync=True)

        def receive(widget, message, _buffers):
            widget.send({"id": message["id"], "reply": self.reply(message["request"])})

        widget = Widget(frame=web.frame(860, srcdoc=self._page))
        widget.on_msg(receive)
        return widget

    def _repr_mimebundle_(self, **options):
        if find_spec("anywidget") is None:
            return {
                "text/plain": 'The live Explorer needs a widget: pip install "formalrv[notebook]"',
            }
        return self._widget._repr_mimebundle_(**options)

    def show(self) -> None:
        """Open the Explorer in a browser.  A script waits here until it is stopped with Ctrl+C."""
        server = _Server(self)
        webbrowser.open(server.address)
        if not (hasattr(sys, "ps1") or "IPython" in sys.modules):
            print(f"The Explorer is at {server.address}. Stop it with Ctrl+C.")
            try:
                server.thread.join()
            except KeyboardInterrupt:
                server.shutdown()


class _Server(ThreadingHTTPServer):
    """A server for one Explorer: only this computer reaches it, under an address with a secret."""

    daemon_threads = True

    def __init__(self, explorer: Explorer):
        super().__init__(("127.0.0.1", 0), _Handler)
        self.explorer = explorer
        self.host = f"127.0.0.1:{self.server_port}"
        self.path = f"/{secrets.token_urlsafe(24)}/"
        self.address = f"http://{self.host}{self.path}"
        self.thread = Thread(target=self.serve_forever, daemon=True)
        self.thread.start()


class _Handler(BaseHTTPRequestHandler):
    server: _Server

    def _allowed(self) -> bool:
        ours = self.path == self.server.path and self.headers.get("Host") == self.server.host
        if not ours:
            self.send_error(404)
        return ours

    def _send(self, content: str, kind: str) -> None:
        body = content.encode("utf-8")
        self.send_response(200)
        self.send_header("Content-Type", f"{kind}; charset=utf-8")
        self.send_header("Content-Length", str(len(body)))
        self.send_header("Referrer-Policy", "no-referrer")
        self.end_headers()
        self.wfile.write(body)

    def do_GET(self) -> None:
        if self._allowed():
            self._send(self.server.explorer._page, "text/html")

    def do_POST(self) -> None:
        length = int(self.headers.get("Content-Length") or 0)
        if self._allowed():
            if length > 4 * LARGEST_PROGRAM:
                return self.send_error(413)
            try:
                request = json.loads(self.rfile.read(length))
            except ValueError:
                return self.send_error(400)
            answer = self.server.explorer.reply(request)
            self._send(json.dumps(answer, ensure_ascii=False), "application/json")

    def log_message(self, *arguments) -> None:
        """Print nothing for a request."""


def explore() -> Explorer:
    """The live Explorer on its first example; the others are in its menu."""
    first = examples.Example(next(iter(examples.RECORDS.values())))
    return first.explore()
