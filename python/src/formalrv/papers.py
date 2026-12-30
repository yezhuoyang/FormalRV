"""The audited papers and the designs made from them, as the website's maps.

`papers.gidney_2025` shows the audited program of that paper at each layer, with what each operation
costs and where the time goes; `designs.ionq_fixed` does so for a design.  Both need the network:
the maps are pages of formalrv.org.
"""

from __future__ import annotations

import webbrowser

from .web import SITE_ADDRESS, frame


class Map:
    """One paper or design on formalrv.org."""

    def __init__(self, address: str):
        self.address = address

    def show(self) -> None:
        """Open the map in a browser."""
        webbrowser.open(self.address)

    def __repr__(self) -> str:
        return self.address

    def _repr_html_(self) -> str:
        return frame(760, src=self.address)


class Maps:
    """The maps of one page of the website, by name."""

    def __init__(self, page: str, kind: str, names: str):
        for name in names.split():
            identifier = name.replace("_", "-")
            setattr(self, name, Map(f"{SITE_ADDRESS}{page}/?{kind}={identifier}"))


papers = Maps(
    "gap",
    "paper",
    "gidney_ekera_2021 gidney_2025 jacinto_2026 alice_bob_ldpc alice_bob_repetition pinnacle_2026 "
    "beverland_2022 zhou_2025 cain_xu_2026 ionq_2026",
)
designs = Maps(
    "codesign",
    "design",
    "ge2021_fixed gidney_2025_fixed cain_xu_fix_code cain_xu_smaller_code ionq_fixed",
)
