"""The pages: a program, a compilation, and what they need from outside."""

import re
import shutil
import subprocess

import pytest
from programs import bell, joint_measurement, read_z, reset

from formalrv import Document, designs, examples, machines, papers, proofs, web


def script(page: str) -> str:
    """The one script of a page."""
    [text] = re.findall(r'<script type="module">(.*)</script>', page, re.S)
    return text


def test_a_page_needs_no_other_file(machine):
    for document in (reset(), joint_measurement(), read_z(), bell(machine)):
        page = document.page()
        assert page.startswith("<!doctype html>")
        assert not re.search(r"^import |@import|url\(", page, re.M)
        elements = re.sub(
            r"<style>.*?</style>|<script type=\"module\">.*</script>", "", page, flags=re.S
        )
        assert not re.search(r"<script|<link|<img", elements)


def test_the_text_of_a_program_cannot_end_the_script():
    page = Document("prog", "</script><!--<script>").page()
    assert page.count("</script") == 1 and "<!--" not in page


@pytest.mark.skipif(shutil.which("node") is None, reason="node is not installed")
@pytest.mark.parametrize(
    "name", ["program", "trace", "explorer", "proof", "rewriting", "noise", "argument"]
)
def test_the_joined_script_is_javascript(name, tmp_path):
    path = tmp_path / "page.mjs"
    path.write_text(script(web.page(name, {}, editor=name == "explorer")), encoding="utf-8")
    done = subprocess.run(["node", "--check", path], capture_output=True, text=True)
    assert done.returncode == 0, done.stderr


def test_a_notebook_shows_a_program_and_a_map():
    assert reset()._repr_html_().startswith('<iframe srcdoc="')
    assert 'src="https://formalrv.org/gap/?paper=gidney-2025"' in papers.gidney_2025._repr_html_()
    assert designs.ionq_fixed.address == "https://formalrv.org/codesign/?design=ionq-fixed"


@pytest.mark.parametrize(
    "shown",
    [
        pytest.param(reset(), id="program-prog"),
        pytest.param(joint_measurement(), id="program-qppm"),
        pytest.param(read_z(), id="program-qec"),
        pytest.param(bell(machines.EXAMPLE), id="program-sysprog"),
        pytest.param(Document("qec", ""), id="program-qec"),
        pytest.param(examples.bell_pair, id="program-prog"),
    ],
)
def test_show_opens_the_page_in_a_browser(shown, monkeypatch, request, tmp_path):
    opened = []
    monkeypatch.setattr("tempfile.tempdir", str(tmp_path))
    monkeypatch.setattr("webbrowser.open", opened.append)
    path = shown.show()
    assert opened == [path.as_uri()] and path.read_text(encoding="utf-8") == shown.page()
    assert path.stem in request.node.callspec.id


@pytest.mark.usefixtures("toolchain")
def test_show_opens_what_a_compile_gives(monkeypatch, tmp_path):
    monkeypatch.setattr("tempfile.tempdir", str(tmp_path))
    monkeypatch.setattr("webbrowser.open", lambda address: None)
    done = examples.bell_pair.compile()
    for shown in (done, done.rewriting, done.noise(), *proofs):
        assert shown.show().stat().st_size > 10_000


def test_an_example_at_other_sizes(toolchain):
    assert examples.bell_pair.compile(machines.EIGHT_QUBITS, point={}).trace["options"] == {
        "machine": machines.EIGHT_QUBITS.source(),
        "inputs": "",
    }


def test_a_program_file_is_read_back(tmp_path):
    path = reset().write(tmp_path / "reset.prog")
    assert Document.read(path).source() == str(reset())


def test_examples_are_found_by_name():
    assert {examples.bell_pair.layer, examples.memory.layer} == {"prog", "qec"}
    assert "bell_pair" in dir(examples)
    with pytest.raises(AttributeError, match="dir\\(examples\\) lists them"):
        examples.unknown
