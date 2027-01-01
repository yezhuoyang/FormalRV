"""Shared fixtures: the example machine, the compiler and Lean, or a skip where one is missing."""

import os

import pytest

from formalrv import Lean, ToolchainError, machines
from formalrv.toolchain import STAGES, locate


@pytest.fixture
def machine():
    return machines.EXAMPLE


@pytest.fixture
def toolchain():
    try:
        for stage in STAGES:
            locate(stage)
    except ToolchainError as missing:
        if "CI" in os.environ:  # there, a program that is missing is a fault of the workflow
            raise
        pytest.skip(str(missing))


@pytest.fixture(scope="session")
def lean():
    try:
        return Lean()
    except ToolchainError as missing:
        pytest.skip(str(missing))


@pytest.fixture(scope="session")
def browser():
    """Chromium, for a test that has checked that Playwright is installed."""
    import playwright.sync_api as playwright

    with playwright.sync_playwright() as play:
        for options in ({}, {"channel": "chrome"}):
            try:
                found = play.chromium.launch(**options)
            except playwright.Error:
                continue
            yield found
            found.close()
            return
        if "CI" in os.environ:
            raise RuntimeError("Playwright has no browser")
        pytest.skip("no browser: playwright install chromium")
