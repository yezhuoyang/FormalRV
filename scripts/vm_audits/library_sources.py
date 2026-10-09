"""The paper sources under Library/ that some audits and tests read.

Library/<arxiv-id>/ holds the papers' arXiv source trees. It is gitignored and untracked, so a
CI checkout has none of it. A test that reads it calls `require_library` first: when a file it
needs is absent the test is SKIPPED, with the missing paths in the reason (reported, never a
silent pass). Set FORMALRV_REQUIRE_LIBRARY=1 where Library/ is meant to be present; an absent
file is then a failure, because it means something is wrong. (The same rule as
ftq_vm/backend/crosscheck_scale.py and its FTQVM_REQUIRE_GE2021_SCRIPT.)
"""
import os
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]


def require_library(*paths) -> None:
    """Skip the calling test unless every path (absolute, or relative to the repository root) exists."""
    missing = []
    for p in dict.fromkeys(paths):
        p = Path(p)
        full = p if p.is_absolute() else ROOT / p
        if not full.exists():
            try:
                missing.append(full.relative_to(ROOT).as_posix())
            except ValueError:
                missing.append(str(full))
    if not missing:
        return
    message = ('paper sources not present: ' + ', '.join(missing) +
               ' (Library/ is gitignored; set FORMALRV_REQUIRE_LIBRARY=1 to make this a failure)')
    if os.environ.get('FORMALRV_REQUIRE_LIBRARY') == '1':
        raise AssertionError(message)
    raise unittest.SkipTest(message)
