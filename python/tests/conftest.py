"""Shared fixtures: the example machine, and skipping where the compiler is not installed."""

import pytest

from formalrv import ToolchainError, machines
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
