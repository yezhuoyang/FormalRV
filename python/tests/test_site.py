"""The built documentation in a real browser: each page opens, and each view in it can be used.

    FORMALRV_SITE=site python -m pytest python/tests/test_site.py

`site` is the folder that `sphinx-build python/docs site` has written.
"""

import os
from functools import partial
from http.server import SimpleHTTPRequestHandler, ThreadingHTTPServer
from pathlib import Path
from threading import Thread

import pytest
from test_browser import WIDTHS, visit

if "FORMALRV_SITE" not in os.environ:
    pytest.skip("FORMALRV_SITE names no built site", allow_module_level=True)

SITE = Path(os.environ["FORMALRV_SITE"]).resolve()
VIEWS = sorted(SITE.glob("_live/*.html"))
PAGES = sorted(SITE.glob("*.html")) + sorted(SITE.glob("[!_]*/**/*.html"))


class _Quiet(SimpleHTTPRequestHandler):
    def log_message(self, *arguments) -> None:
        """Print nothing for a request."""


@pytest.fixture(scope="module")
def address():
    server = ThreadingHTTPServer(("127.0.0.1", 0), partial(_Quiet, directory=str(SITE)))
    Thread(target=server.serve_forever, daemon=True).start()
    yield f"http://127.0.0.1:{server.server_port}/"
    server.shutdown()
    server.server_close()


def test_the_site_has_pages_and_views():
    assert len(PAGES) > 20 and len(VIEWS) > 20


@pytest.mark.parametrize("view", VIEWS, ids=lambda path: path.stem)
def test_a_view_survives_its_use(view, browser):
    visit(browser, view.read_text("utf-8"), WIDTHS[0])


def see_views(page):
    for frame in page.locator("iframe:visible").all():
        frame.scroll_into_view_if_needed()
        frame.content_frame.locator("main").first.wait_for(timeout=10_000)


@pytest.mark.parametrize("width", WIDTHS)
@pytest.mark.parametrize("path", PAGES, ids=lambda path: path.relative_to(SITE).as_posix())
def test_a_page_opens_with_everything_in_it(path, width, browser, address):
    page = browser.new_page(viewport={"width": width, "height": 800})
    wrong = []
    page.on("pageerror", lambda error: wrong.append(str(error)))
    page.on("response", lambda got: got.ok or got.status == 304 or wrong.append(got.url))
    # The site needs nothing from elsewhere to be read.
    page.route(lambda url: not url.startswith((address, "data:")), lambda route: route.abort())
    page.goto(address + path.relative_to(SITE).as_posix())
    see_views(page)
    for tab in page.locator(".sd-tab-label").all():
        tab.click()
        see_views(page)
    fits = page.evaluate("document.documentElement.scrollWidth <= innerWidth + 1")
    page.close()
    assert not wrong
    assert fits, "the page is wider than the window"
