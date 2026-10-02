"""Detect inputs or proof artifacts changing while an independent audit is running."""
import hashlib
from pathlib import Path

from scripts.program_sources import read_program_bytes


def digest(path):
    return hashlib.sha256(read_program_bytes(path)).hexdigest()


def snapshot(paths):
    return {Path(path): digest(path) for path in paths}


def require_unchanged(expected):
    for path, before in expected.items():
        if not path.exists():
            raise AssertionError(f'Audit input disappeared during verification: {path}')
        if digest(path) != before:
            raise AssertionError(f'Audit input changed during verification: {path}')
