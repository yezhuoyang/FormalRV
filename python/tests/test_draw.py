"""The drawing page."""

from programs import bell, joint_measurement, reset

from formalrv import Document


def test_the_page_holds_the_program_and_the_drawing_module(machine):
    for document in (reset(), joint_measurement(), bell(machine)):
        page = document.page()
        assert page.startswith("<!doctype html>")
        assert page.count("data:text/javascript;base64,") == 4
        assert "http://" not in page and "https://" not in page


def test_a_notebook_shows_the_drawing():
    assert reset()._repr_html_().startswith("<iframe srcdoc=")


def test_a_program_file_is_read_back(tmp_path):
    path = reset().write(tmp_path / "reset.prog")
    assert Document.read(path).source() == str(reset())
