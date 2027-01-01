"""The live Explorer: what it answers to its page, and who may ask."""

import json
from http.client import HTTPConnection
from urllib.parse import urlsplit

import pytest
from programs import reset

from formalrv import examples, explore, machines
from formalrv.explorer import _Server


def request(explorer, kind="compile", **changes):
    return {"kind": kind, **explorer._start, **changes}


@pytest.fixture
def server():
    running = _Server(reset().explore())
    yield urlsplit(running.address)
    running.shutdown()
    running.server_close()


def ask(server, method, path=None, body=None, **headers):
    connection = HTTPConnection(server.hostname, server.port, timeout=60)
    connection.request(method, path or server.path, body, headers)
    answer = connection.getresponse()
    return answer.status, answer.read().decode("utf-8")


def test_the_session_follows_the_page():
    explorer = reset().explore()
    assert explorer.answer(request(explorer, "edit", text="program[q: 1]:\n  X(0)\n")) is None
    assert "X(0)" in explorer.program.source() and explorer.result is None
    with pytest.raises(ValueError):
        explorer.answer(request(explorer, "edit", layer="../prog"))


def test_the_page_offers_every_example_and_machine():
    page = explore()._page
    assert all(json.dumps(name) in page for name in dir(examples))
    assert all(json.dumps(title, ensure_ascii=False) in page for _, _, title, _ in machines.PRESETS)


def test_only_the_secret_address_answers(server):
    assert ask(server, "GET")[0] == 200
    assert ask(server, "GET", "/")[0] == 404
    assert ask(server, "GET", Host="example.org")[0] == 404
    assert ask(server, "POST", "/", "{}")[0] == 404
    assert ask(server, "POST", None, "{}", Host="example.org")[0] == 404


@pytest.mark.usefixtures("toolchain")
def test_the_page_compiles_through_the_server(server):
    status, answer = ask(server, "POST", None, json.dumps(request(reset().explore())))
    trace = json.loads(answer)
    assert (status, trace["result"]["status"]) == (200, "RESOURCE_VALIDATED")


def test_the_page_is_always_answered(server):
    start = request(reset().explore())
    too_long = json.dumps(start | {"text": "#" * 1_000_001})
    status, answer = ask(server, "POST", None, too_long)
    assert status == 200 and "1,000,001 characters" in json.loads(answer)["missing"]
    status, answer = ask(server, "POST", None, "[]")
    assert status == 200 and "No answer from Python" in json.loads(answer)["missing"]
    assert ask(server, "POST", None, "{")[0] == 400


@pytest.mark.usefixtures("toolchain")
def test_a_refused_program_is_shown_at_its_line():
    explorer = reset().explore()
    trace = explorer.answer(request(explorer, text="program[q: 2]:\n  H(0)\n  CX(1, 1)\n"))
    [problem] = trace["diagnostics"]
    assert (trace["result"]["failedStage"], problem["layer"]) == ("prog-qppm", "prog")
    assert problem["message"]


def test_a_missing_compiler_is_reported(monkeypatch):
    from formalrv import ToolchainError, compilation

    def absent(*_arguments, **_options):
        raise ToolchainError("formalrv-qppm is not installed")

    monkeypatch.setattr(compilation, "run", absent)
    explorer = reset().explore()
    assert explorer.answer(request(explorer)) == {"missing": "formalrv-qppm is not installed"}


def test_the_widget_answers_a_message():
    pytest.importorskip("anywidget")
    explorer = reset().explore()
    widget, sent = explorer._widget, []
    widget.send = sent.append
    widget._handle_custom_msg({"id": 7, "request": request(explorer, "edit")}, [])
    widget._handle_custom_msg({"id": 8, "request": request(explorer, layer="../prog")}, [])
    assert sent[0] == {"id": 7, "reply": None}
    assert "not a program of one of the four layers" in sent[1]["reply"]["missing"]
    assert "application/vnd.jupyter.widget-view+json" in explorer._repr_mimebundle_()[0]
