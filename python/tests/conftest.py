"""Shared fixtures: the example machine, the compiler and Lean, or a skip where one is missing."""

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
        pytest.skip(str(missing))


@pytest.fixture(scope="session")
def lean():
    try:
        return Lean()
    except ToolchainError as missing:
        pytest.skip(str(missing))
