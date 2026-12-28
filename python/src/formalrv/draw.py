"""The program drawings of formalrv.org, as one page that needs no other file.

The page carries the website's own drawing module, so a program looks the same in both places.
"""

from __future__ import annotations

import base64
import json
from importlib.resources import files

MODULES = ("expr", "syntax", "circuit", "index")
LAYERS = {"prog": "prog", "qppm": "qppm", "qec": "qec", "sys": "sysprog"}

PAGE = """<!doctype html>
<html lang="en">
<meta charset="utf-8">
<title>FormalRV program</title>
<style>
body {{ margin: 0; padding: 16px; background: #fff; font: 14px system-ui, sans-serif }}
{style}
</style>
<script type="importmap">{imports}</script>
<div id="drawing"></div>
<script type="module">
import {{renderDiagram}} from "formalrv/index";
const program = {program};
document.getElementById("drawing").innerHTML = renderDiagram(program.text, program.layer).html;
</script>
</html>
"""


def _module(name: str) -> str:
    text = (files(__package__) / "diagram" / f"{name}.js").read_text(encoding="utf-8")
    for other in MODULES:
        text = text.replace(f"'./{other}.js'", f"'formalrv/{other}'")
    encoded = base64.b64encode(text.encode()).decode("ascii")
    return f"data:text/javascript;base64,{encoded}"


def page(source: str, layer: str) -> str:
    """The web page that draws `source`, a program of `layer`."""
    imports = {"imports": {f"formalrv/{name}": _module(name) for name in MODULES}}
    program = {"text": source, "layer": LAYERS[layer]}
    return PAGE.format(
        style=(files(__package__) / "diagram" / "diagram.css").read_text(encoding="utf-8"),
        imports=json.dumps(imports),
        program=json.dumps(program, ensure_ascii=False).replace("</", "<\\/"),
    )
