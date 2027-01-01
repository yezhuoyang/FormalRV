"""What the package says of itself: all code in the manual for AI agents runs, as it says."""

import ast
import re
from importlib import metadata

import pytest

import formalrv
from formalrv.manual import guide, topics

CODE = [topic for topic in topics() if "```python" in guide(topic)]


def run(text: str) -> object:
    """Run the blocks of a topic one after the other, as cells; each last line is shown."""
    names: dict = {}
    shown = None
    for number, block in enumerate(re.findall(r"```python\n(.*?)```", text, re.S), 1):
        cell = ast.parse(block)
        last = cell.body.pop() if isinstance(cell.body[-1], ast.Expr) else None
        exec(compile(cell, f"block {number}", "exec"), names)
        if last is not None:
            shown = eval(compile(ast.Expression(last.value), f"block {number}", "eval"), names)
            assert str(shown)
            if show := getattr(shown, "_repr_html_", None):
                assert show()
    return shown


def test_the_version(monkeypatch):
    def not_installed(name):
        raise metadata.PackageNotFoundError(name)

    monkeypatch.setattr(metadata, "version", lambda name: f"1.2.3 of {name}")
    assert formalrv.__version__ == "1.2.3 of formalrv"
    monkeypatch.setattr(metadata, "version", not_installed)
    assert formalrv.__version__ == "unknown"


def test_topics():
    start = guide()
    assert start.startswith("---\nname: formalrv\n")
    for topic in topics():
        assert topic == "start" or f"| `{topic}` |" in start
    with pytest.raises(ValueError, match="there are start, compile"):
        guide("nothing")
    assert formalrv.guide is guide


@pytest.mark.parametrize("topic", CODE)
def test_code(topic, toolchain, lean, capsys):
    run(guide(topic))
