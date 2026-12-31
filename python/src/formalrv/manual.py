"""The manual for an AI agent that works with FormalRV, in short parts.

`formalrv.guide()` is its beginning, which says what is in the others.  An agent in a notebook reads
it by itself (`formalrv.notebook`).  The parts are the Markdown files of `skill/`, in the form in
which agents read a skill.
"""

from __future__ import annotations

from importlib.resources import files
from pathlib import Path

FOLDER = Path(str(files(__package__))) / "skill"


def topics() -> dict[str, Path]:
    """The parts of the manual and their files."""
    parts = sorted((FOLDER / "references").glob("*.md"))
    return {"start": FOLDER / "SKILL.md", **{file.stem: file for file in parts}}


def guide(topic: str = "start") -> str:
    """One part of the manual."""
    if topic not in topics():
        raise ValueError(f"unknown topic {topic!r}: there are {', '.join(topics())}")
    return topics()[topic].read_text(encoding="utf-8")
