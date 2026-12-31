"""Every interactive page in a real browser, used without a plan: each button, arrow key and hover.

It is skipped where Playwright is not installed: pip install playwright; playwright install chromium.
`FORMALRV_PAGES` names a folder of further pages, for example the pages of a built documentation site.
"""

import os
import re
from pathlib import Path

import pytest
from programs import (
    bell,
    bell_blocks,
    deutsch_jozsa,
    joint_measurement,
    read_z,
    reset,
    two_t_states,
)
from test_rewriting import shared

from formalrv import examples, machines, proofs
from formalrv.explorer import _serve

pytest.importorskip("playwright.sync_api", reason="needs Playwright")
pytestmark = pytest.mark.browser

WIDTHS = (1280, 390)
BUTTONS = 60  # of one page, each pressed once
TOUCHED = "[data-step], [data-line], [data-mark], .dg-op"


def program(build):
    return lambda: build().page()


def compiled(build, **point):
    def page():
        made = build()
        made = made[0] if isinstance(made, tuple) else made
        return made.compile(machines.EXAMPLE, **point).page()

    return page


def noisy(build):
    return lambda: build().compile(machines.EXAMPLE).noise(1e-3, 1e-3, 1e-4).page()


def point(build):
    prog, n, a = build()
    return prog.compile(machines.EXAMPLE, point={n: 2, a: 1}).page()


PAGES = {
    "a program": program(reset),
    "measurements": program(joint_measurement),
    "logical blocks": program(read_z),
    "a schedule": lambda: bell(machines.EXAMPLE).page(),
    "a compilation": compiled(reset),
    "a compilation with calls": compiled(bell_blocks),
    "a compilation with parameters": lambda: point(deutsch_jozsa),
    "a compilation with magic states": compiled(two_t_states),
    "noise": noisy(reset),
    "noise with magic states": noisy(shared),
    **{f"the example {name}": getattr(examples, name).page for name in dir(examples)},
    **{f"the proof {name}": getattr(proofs, name).page for name in dir(proofs)},
}


class Visit:
    """A page that is open, and what went wrong in it."""

    def __init__(self, browser, html: str, width: int):
        self.page = browser.new_page(viewport={"width": width, "height": 800})
        self.page.set_default_timeout(5_000)
        self.wrong: list[str] = []
        self.page.on("pageerror", lambda error: self.wrong.append(str(error)))
        self.page.on("console", self._hear)
        # What a page asks of the network it does not get: it needs no other file.
        self.page.route("**/*", lambda route: route.abort())
        self.page.set_content(html)
        self.page.locator("main").first.wait_for()

    def _hear(self, message):
        if message.type == "error" and "ERR_FAILED" not in message.text:
            self.wrong.append(message.text)

    def fits(self) -> bool:
        return self.page.evaluate("document.documentElement.scrollWidth <= innerWidth + 1")

    def press_everything(self):
        """Presses each button that is there or appears, once."""
        pressed = set()
        for _ in range(BUTTONS):
            names = self.page.evaluate(
                """() => [...document.querySelectorAll('button')].map((b, at) => [at, b.outerHTML.slice(0, 200),
                  b.checkVisibility() && !b.disabled])"""
            )
            new = [(at, text) for at, text, shown in names if shown and _name(text) not in pressed]
            if not new:
                return
            at, text = new[0]
            pressed.add(_name(text))
            self.page.evaluate("at => document.querySelectorAll('button')[at].click()", at)
            assert not self.wrong, (text, self.wrong)

    def touch(self):
        """Moves over the parts that answer the pointer, and walks with the keys."""
        for part in self.page.locator(TOUCHED).all()[:25]:
            if part.is_visible():
                part.hover(force=True)
                part.dispatch_event("click")
        for key in ("ArrowRight", "ArrowRight", "ArrowLeft", "ArrowDown", "Enter", "Escape", "Tab"):
            self.page.keyboard.press(key)


def _name(text: str) -> str:
    """The same button before and after its state changes."""
    return re.sub(r' (aria-\w+|class|disabled)="[^"]*"', "", text)


def visit(browser, html: str, width: int):
    here = Visit(browser, html, width)
    try:
        assert here.fits(), "the page is wider than the window"
        here.touch()
        here.press_everything()
        here.touch()
        assert not here.wrong
        assert here.fits(), "after its use the page is wider than the window"
    finally:
        here.page.close()


@pytest.mark.parametrize("width", WIDTHS)
@pytest.mark.parametrize("name", PAGES)
def test_a_page_survives_its_use(name, width, browser, toolchain):
    visit(browser, PAGES[name](), width)


def _further() -> list[Path]:
    folder = os.environ.get("FORMALRV_PAGES")
    return sorted(Path(folder).glob("**/*.html")) if folder else []


@pytest.mark.parametrize("path", _further(), ids=lambda path: path.stem)
def test_a_page_of_the_site_survives_its_use(path, browser):
    visit(browser, path.read_text("utf-8"), WIDTHS[0])


@pytest.fixture
def explorer(browser, toolchain):
    """The page of a live Explorer, its Python side and its server."""
    session = reset().explore()
    server = _serve(session)
    page = browser.new_page(viewport={"width": 1280, "height": 800})
    page.set_default_timeout(20_000)
    wrong = []
    page.on("pageerror", lambda error: wrong.append(str(error)))
    page.goto(server.address)
    yield page, session, server
    page.close()
    server.shutdown()
    assert not wrong


def write(page, text: str):
    page.locator(".cm-content").click()
    page.keyboard.press("Control+a")
    page.keyboard.insert_text(text)


def test_the_explorer_compiles_what_is_typed(explorer):
    """From a mistake, by its message, to the verdict of the machine."""
    page, session, _ = explorer
    state = page.locator("#state")
    page.locator("#result").get_by_text("Validated").wait_for()
    write(page, "code surface d=3\n\nprogram p[q: 1, c: 1]:\n  measure 0 ↦ c[0]\n  Y(0)\n")
    state.get_by_text("edited").wait_for()
    page.keyboard.press("Control+Enter")
    page.locator("#diagnostics").get_by_text("`Y` is not a gate").first.wait_for()
    write(page, "code surface d=3\n\nprogram p[q: 1, c: 1]:\n  measure 0 ↦ c[0]\n")
    page.keyboard.press("Control+Enter")
    state.get_by_text("compiled", exact=True).wait_for()
    page.locator("#result").get_by_text("Validated").wait_for()
    assert session.result.verdict.valid and "measure 0" in session.program.source()


def test_a_program_opened_during_a_compile_is_the_one_shown(explorer):
    page, session, _ = explorer
    page.locator("#result").get_by_text("Validated").wait_for()
    names = page.locator("#examples option").evaluate_all("all => all.map(one => one.value)")
    for name in [one for one in names if one][:4]:
        page.locator("#examples").select_option(name)
    page.locator("#state").get_by_text("compiled", exact=True).wait_for()
    assert session.result.trace["source"]["text"] == session.program.source()


def test_the_explorer_says_that_its_session_is_gone(explorer):
    page, _, server = explorer
    page.locator("#result").get_by_text("Validated").wait_for()
    server.shutdown()
    server.server_close()
    page.locator("#compile").click()
    page.get_by_text("The Python session does not answer").wait_for()
    assert page.locator("#compile").is_enabled()
