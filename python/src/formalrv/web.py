"""The program views of formalrv.org, as web pages that need no other file.

`web/site` holds the website's own modules, unchanged (`update_web.sh` copies them), so a program
looks the same in both places.  `web/page` holds one entry module for each page made here.
"""

from __future__ import annotations

import html
import json
import posixpath
import re
from functools import cache
from importlib.resources import files
from pathlib import Path

SITE_ADDRESS = "https://formalrv.org/"
EDITOR = "/assets/vendor/codemirror.js"
STYLES = ("styles.css", "diagram/diagram.css", "explore/explore.css")
# The style sheets of `web/page` that a page needs.
OWN_STYLES = {
    "argument": ("proof", "rewriting", "argument"),
    "noise": ("proof", "rewriting", "noise"),
    "proof": ("proof",),
    "rewriting": ("proof", "rewriting"),
    "trace": ("proof", "rewriting"),
}

IMPORT = re.compile(r"""^import\s*\{([^{}]*)\}\s*from\s*['"](.*?)['"];?""", re.M)
EXPORT = re.compile(r"^export (?=(?:const|function\*?) (\w+))", re.M)
EXPORT_LIST = re.compile(r"\bexport\s*\{([^{}]*)\};?\s*$", re.M)

# Stands for the editor library on a page without an editor: whatever is taken from it does nothing.
NO_EDITOR = (
    "(()=>{const none=new Proxy(function(){},"
    "{get:()=>none,apply:()=>none,construct:()=>none});return none;})()"
)

PAGE = """<!doctype html>
<html lang="en">
<head>
<meta charset="utf-8">
<meta name="viewport" content="width=device-width,initial-scale=1">
<base href="{address}" target="_blank">
<title>FormalRV</title>
<style>{style}</style>
</head>
<body class="{name}-page">
<script type="module">
const modules={{}};
{script}
modules['{entry}'].main(document.body,{state});
</script>
</body>
</html>
"""


def source(path: str) -> str:
    """The text of a file of `web/page` (an address under `/page/`) or of `web/site`."""
    folder = "web" if path.startswith("/page/") else "web/site"
    return files(__package__).joinpath(folder + path).read_text(encoding="utf-8")


def _pairs(names: str, *, inward: bool) -> str:
    """`a, b as c` of an import (`inward`) or an export list, as the fields of an object."""
    pairs = [entry.split(" as ") for entry in names.replace("\n", " ").split(",") if entry.strip()]
    fields = ((pair[0].strip(), pair[-1].strip()) for pair in pairs)
    return ",".join(f"{a}:{b}" if inward else f"{b}:{a}" for a, b in fields)


@cache
def _bundle(entry: str, editor: bool) -> str:
    """The module `entry` and all it imports, joined into one script.

    Notebook front ends refuse the scripts a page loads, so there is only this inline one.  Each
    module becomes a function that returns its exports.
    """
    scripts: dict[str, str] = {}

    def add(path: str) -> None:
        if path in scripts:
            return
        if path == EDITOR and not editor:
            scripts[path] = f"modules['{path}']={NO_EDITOR};"
            return
        fields = []

        def take(match: re.Match) -> str:
            origin = posixpath.normpath(posixpath.join(posixpath.dirname(path), match[2]))
            add(origin)
            return f"const {{{_pairs(match[1], inward=True)}}}=modules['{origin}'];"

        def give(match: re.Match) -> str:
            fields.append(_pairs(match[1], inward=False))
            return ""

        text = EXPORT_LIST.sub(give, IMPORT.sub(take, source(path)))
        text = EXPORT.sub(give, text)
        scripts[path] = f"modules['{path}']=(()=>{{\n{text}\nreturn {{{','.join(fields)}}};\n}})();"

    add(entry)
    return "\n".join(scripts.values()).replace("</script", "<\\/script")


@cache
def _style(name: str) -> str:
    sheets = [source("/" + sheet) for sheet in STYLES]
    own = [f"/page/{sheet}.css" for sheet in OWN_STYLES.get(name, ())]
    return "\n".join([*sheets, *map(source, ["/page/page.css", *own])])


def page(name: str, state: dict, *, editor: bool = False) -> str:
    """The page `name` (a module of `web/page`), showing `state`."""
    entry = f"/page/{name}.js"
    return PAGE.format(
        address=SITE_ADDRESS,
        style=_style(name),
        name=name,
        script=_bundle(entry, editor),
        entry=entry,
        state=json.dumps(state, ensure_ascii=False).replace("</", "<\\/").replace("<!--", "<\\!--"),
    )


def frame(height: int, **source: str) -> str:
    """A page inside a notebook's output cell: `srcdoc` gives its content, or `src` its address."""
    [(name, value)] = source.items()
    look = "box-sizing:border-box;width:100%;border:1px solid #e5eaf1;border-radius:8px"
    return f'<iframe {name}="{html.escape(value)}" style="{look};height:{height}px"></iframe>'


def open_in_browser(content: str, name: str) -> Path:
    """Write `content` to a temporary file and open it; returns the file."""
    import tempfile
    import webbrowser

    target = Path(tempfile.mkdtemp(prefix="formalrv-")) / f"{name}.html"
    target.write_text(content, encoding="utf-8", newline="\n")
    webbrowser.open(target.as_uri())
    return target


class Shown:
    """What has an interactive page: in a cell of a notebook, in a browser, or as a file."""

    _height = 760

    def page(self) -> str:
        """The interactive page, as a web page that needs no other file."""
        raise NotImplementedError

    def show(self) -> Path:
        """Open the interactive page in a browser."""
        return open_in_browser(self.page(), self._title.replace(" ", "-"))

    @property
    def _title(self) -> str:
        return type(self).__name__.lower()

    def _repr_html_(self) -> str:
        """The interactive page inside a notebook."""
        return frame(self._height, srcdoc=self.page())


class Explained(Shown):
    """What an AI agent can explain, by words of its own that the page marks as comments."""

    def explain(self, wish: str = "") -> None:
        """Ask your own AI agent about it; it works in the notebook, below the cell."""
        from .notebook import explain

        explain(self, self._title, wish)
