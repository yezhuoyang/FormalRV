"""Names that a source file declares, obtained as attributes rather than strings."""

from __future__ import annotations

from collections.abc import Callable

from .expr import Term

RESERVED = frozenset("q c t ctrl dim".split())


def check_name(name: str) -> str:
    """`name`, if the language lets a file declare it."""
    if name in RESERVED:
        raise NameError(f"`{name}` is reserved by the language; choose another name")
    return name


class Names:
    """A header line such as `params n, a`: `names.n` declares `n` and returns it."""

    def __init__(self, make: Callable[[str], Term]):
        self._make = make
        self._terms: dict[str, Term] = {}

    def __getattr__(self, name: str) -> Term:
        if name.startswith("_"):
            raise AttributeError(name)
        if name not in self._terms:
            self._terms[name] = self._make(check_name(name))
        return self._terms[name]

    def __iter__(self):
        return iter(self._terms)

    def __contains__(self, name: str) -> bool:
        return name in self._terms
