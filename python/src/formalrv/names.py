"""Names that a source file declares, obtained from Python's own names rather than from strings."""

from __future__ import annotations

import difflib
import inspect
from collections.abc import Callable, Iterable, Mapping

from .expr import Term

RESERVED = frozenset("q c t ctrl dim".split())


def check_name(name: str) -> str:
    """`name`, if the language lets a file declare it."""
    if name in RESERVED:
        raise NameError(f"`{name}` is reserved by the language; choose another name")
    return name


def declared(function: Callable) -> tuple[str, tuple[str, ...]]:
    """The name and the parameters of a Python `def` that declares something in the file."""
    if not inspect.isfunction(function) or function.__name__ == "<lambda>":
        raise TypeError(f"{function!r} has no name for the program; decorate a `def`")
    formals = inspect.signature(function).parameters.values()
    for formal in formals:
        if formal.kind is not formal.POSITIONAL_OR_KEYWORD or formal.default is not formal.empty:
            raise TypeError(f"`{formal}` of {function.__name__}: a formal is a name alone")
    return check_name(function.__name__), tuple(check_name(formal.name) for formal in formals)


def absent(name: str, owner: str, names: Iterable[str], elsewhere: Mapping[str, str]) -> str:
    """What to say to somebody who asks `owner` for a `name` that it does not have.

    `elsewhere` gives what stands here for a name that other tools use.
    """
    if name in elsewhere:
        return f"{owner} has no `{name}`: write {elsewhere[name]}"
    near = difflib.get_close_matches(name, [one for one in names if not one.startswith("_")], 1)
    return f"{owner} has no `{name}`" + (f": did you mean `{near[0]}`?" if near else "")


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
