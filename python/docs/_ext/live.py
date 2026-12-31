"""The directive `live`: a cell of Python that runs while the site is built.

The cells of a page run in order, as in a notebook.  Below the cell stands what it shows: an
interactive page of the package in a frame, or its text.  Pages come out of the package itself, so
an example that no longer works fails the build.

Lean's answers are recorded in `recorded/`, because the site is built where the Lean library is not.
An answer is found by the text of its question.  With `FORMALRV_HOME` set to a checkout with a built
library, a question without an answer is asked and its answer is recorded; `FORMALRV_ASK_LEAN=1`
asks every question again.
"""

from __future__ import annotations

import ast
import contextlib
import gzip
import hashlib
import io
import json
import os
import re
from pathlib import Path

from docutils import nodes
from docutils.parsers.rst import directives
from sphinx.util.docutils import SphinxDirective

import formalrv.lean as lean
from formalrv.papers import Maps
from formalrv.web import Shown

RECORDED = Path(__file__).parents[1] / "recorded"
FILE = re.compile(r'"([^"]*formalrv-[^"/\\]*/([^"/]+))"')
PAGES = "_live"


class Live(nodes.General, nodes.Element):
    """An interactive page in a frame."""


def _question(text: str) -> str:
    """The question to Lean, with the files that it reads in place of their temporary addresses."""

    def content(match: re.Match) -> str:
        return json.dumps([match[2], Path(match[1]).read_text(encoding="utf-8")])

    return hashlib.sha256(FILE.sub(content, text).encode()).hexdigest()[:20]


def _recorded(key: str, ask):
    """The recorded answer; without one, that of `ask()`, which is recorded."""
    file = RECORDED / f"{key}.json.gz"
    asked = os.environ.get("FORMALRV_ASK_LEAN") == "1"
    if asked or not file.exists():
        if not os.environ.get("FORMALRV_HOME"):
            raise lean.LeanError(
                f"no recorded answer {key}: build once with FORMALRV_HOME set to a built checkout"
            )
        RECORDED.mkdir(exist_ok=True)
        text = json.dumps(ask(), ensure_ascii=False, separators=(",", ":"))
        file.write_bytes(gzip.compress(text.encode(), mtime=0))
    _recorded.used.add(file.name)
    return json.loads(gzip.decompress(file.read_bytes()))


_recorded.used = set()


# There is no agent behind a page of this site, so its button does not appear.
NO_AGENT = "<style>.pf-ask{display:none}</style>\n"


class RecordedLean(lean.Lean):
    """`Lean`, with recorded answers."""

    def __init__(self, home: Path | None = None):
        self.home = Path(__file__).resolve().parents[3]

    def _run(self, text: str) -> tuple[list, list]:
        ask = super()._run

        def answer() -> tuple[list, list]:
            results, errors = ask(text)
            return results, [{**error, "fileName": ""} for error in errors]

        return tuple(_recorded(_question(text), answer))

    def _is_built(self, module: str) -> bool:
        return True  # in the checkout that gave the answers

    def _module_of(self, name: str) -> str:
        ask = super()._module_of
        return _recorded(_question("module of " + name), lambda: ask(name))


def run(code: str, names: dict, place: str) -> tuple[str, object]:
    """Run a cell: what it prints, and the value of its last line."""
    tree = ast.parse(code, place)
    last = None
    if tree.body and isinstance(tree.body[-1], ast.Expr):
        last = ast.Expression(tree.body.pop().value)
    printed = io.StringIO()
    with contextlib.redirect_stdout(printed):
        exec(compile(tree, place, "exec"), names)
        value = eval(compile(last, place, "eval"), names) if last else None
    return printed.getvalue(), value


def shown_page(value: object) -> str | None:
    """The interactive page of a value, if it has one."""
    if isinstance(value, lean.Theorem) and value.derivation is not None:
        value = value.proof
    return value.page() if isinstance(value, Shown) else None


class LiveDirective(SphinxDirective):
    """`live`: run a cell, show it, and show what it gives."""

    has_content = True
    option_spec = {
        "height": directives.positive_int,  # of the frame, in pixels
        "label": directives.unchanged,  # what the frame shows
        "hide-code": directives.flag,
        "hide-output": directives.flag,
    }

    def run(self) -> list[nodes.Node]:
        """Run the cell among the names of its page."""
        code = "\n".join(self.content)
        document = self.env.docname
        names, count = self.env.temp_data.setdefault("live", ({"__name__": document}, [0]))
        count[0] += 1
        printed, value = run(code, names, f"{document}:{self.lineno}")
        found: list[nodes.Node] = []
        if "hide-code" not in self.options:
            block = nodes.literal_block(code, code, language="python")
            block["classes"].append("live-code")
            found.append(block)
        if "hide-output" in self.options:
            return found
        page = shown_page(value)
        if isinstance(value, Maps):
            table = f'<div class="live-table">{value._repr_html_()}</div>'
            found.append(nodes.raw("", table, format="html"))
            value = None
        if printed or (value is not None and page is None):
            text = printed + ("" if value is None or page else repr(value))
            output = nodes.literal_block(text, text.rstrip("\n"), language="none")
            output["classes"].append("live-text")
            found.append(output)
        if page:
            file = f"{document.replace('/', '-')}-{count[0]}.html"
            folder = Path(self.env.app.outdir) / PAGES
            folder.mkdir(exist_ok=True)
            (folder / file).write_text(page + NO_AGENT, encoding="utf-8", newline="\n")
            label = self.options.get("label", "Interactive view")
            found.append(Live(file=file, label=label, height=self.options.get("height", 620)))
        return found


def visit_live(self, node: Live) -> None:
    """The frame, with a link that opens the view on a page of its own."""
    up = "../" * self.builder.current_docname.count("/")
    address = f"{up}{PAGES}/{node['file']}"
    label = self.encode(node["label"])
    self.body.append(
        f'<figure class="live-view"><figcaption><span>{label}</span>'
        f'<a href="{address}" target="_blank" rel="noopener">Open full page</a></figcaption>'
        f'<iframe src="{address}" title="{label}" loading="lazy" '
        f'style="height:{node["height"]}px"></iframe></figure>'
    )
    raise nodes.SkipNode


def skip_live(self, node: Live) -> None:
    """Other formats have no frames."""
    raise nodes.SkipNode


def report_unused(app, error: Exception | None) -> None:
    """After a full build, delete the answers that no page asked for."""
    if error or len(app.env.all_docs) != len(getattr(app.env, "live_read", ())):
        return
    for file in RECORDED.glob("*.json.gz"):
        if file.name not in _recorded.used and os.environ.get("FORMALRV_HOME"):
            file.unlink()


def note_read(app, document: str, source: list[str]) -> None:
    """Count the pages that this build reads."""
    app.env.live_read = {*getattr(app.env, "live_read", ()), document}


def forget_read(app, env, added, changed, removed) -> list[str]:
    """Start the count of a new build."""
    env.live_read = set()
    return []


def setup(app) -> dict:
    """Register the directive, and give the pages the recorded answers of Lean."""
    lean.Lean = RecordedLean
    import formalrv

    formalrv.Lean = RecordedLean
    app.add_node(Live, html=(visit_live, None), latex=(skip_live, None), text=(skip_live, None))
    app.add_directive("live", LiveDirective)
    app.connect("env-get-outdated", forget_read)
    app.connect("source-read", note_read)
    app.connect("build-finished", report_unused)
    return {"version": "1", "parallel_read_safe": False}
