"""The notebook `tour.ipynb` runs from the first cell to the last, in a kernel of its own."""

from pathlib import Path

import pytest

import formalrv

nbformat = pytest.importorskip("nbformat")
nbclient = pytest.importorskip("nbclient")
pytest.importorskip("anywidget")

TOUR = Path(__file__).parents[2] / "notebooks" / "tour.ipynb"


@pytest.mark.usefixtures("toolchain", "lean")
def test_every_cell_shows_something(monkeypatch):
    monkeypatch.setenv("PYTHONPATH", str(Path(formalrv.__file__).parents[1]))
    book = nbformat.read(TOUR, as_version=4)
    assert not any(cell.get("outputs") for cell in book.cells)
    nbclient.NotebookClient(book, timeout=120).execute()
    for cell in book.cells:
        if cell.cell_type == "code" and cell.source[0] not in "%#":
            assert cell.outputs, cell.source
