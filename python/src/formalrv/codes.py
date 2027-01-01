"""Error-correcting codes, as a program chooses them."""

from __future__ import annotations

from dataclasses import dataclass


@dataclass(frozen=True)
class Code:
    """An error-correcting code family at one distance."""

    family: str
    distance: int


def surface(d: int) -> Code:
    """The rotated surface code of distance `d`."""
    if isinstance(d, bool) or not isinstance(d, int):
        raise TypeError(f"a distance is a whole number, not {d!r}")
    if d < 2:
        raise ValueError(f"the surface code has a distance of at least 2, not {d}")
    return Code("surface", d)
