#!/usr/bin/env python3
"""Freshly elaborate .prog bindings before building the migrated Hoare proofs.

Lake does not track the elaborators' IO reads. Remove only the generated module trace
of each source-binding module reachable from Audit.Hoare; Lake then rebuilds those
modules and their affected consumers normally. No source or compiled artifact is deleted.
Run without other Lake builds against the same cache.
"""
from __future__ import annotations

import argparse
import os
import re
import subprocess

from affected_build import REPO, closure, load_forward

TARGET = "FormalRV.Audit.Hoare"
BINDING = re.compile(
    r"^\s*(?:prog_def|prog_env|spec_def|qparmspec_def|qparmspec_defs)\s+",
    re.MULTILINE,
)


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--list", action="store_true", help="List bindings without modifying caches")
    args = parser.parse_args()
    graph = load_forward()
    if TARGET not in graph:
        parser.error(f"missing target {TARGET}")
    reachable = closure(graph, [TARGET]) | {TARGET}
    bindings = []
    for module in sorted(reachable):
        source = REPO.joinpath(*module.split(".")).with_suffix(".lean")
        if BINDING.search(source.read_text(encoding="utf-8-sig")):
            bindings.append(module)
    print(f"Fresh .prog bindings: {len(bindings)}", flush=True)
    cache = (REPO / ".lake" / "build" / "lib" / "lean").resolve()
    for module in bindings:
        print(f"  {module}", flush=True)
        trace = cache.joinpath(*module.split(".")).with_suffix(".trace").resolve()
        if not trace.is_relative_to(cache) or trace.suffix != ".trace":
            raise ValueError(f"unexpected cache path: {trace}")
        if not args.list:
            trace.unlink(missing_ok=True)
    if args.list:
        return 0
    env = os.environ.copy()
    env["LEAN_NUM_THREADS"] = "2"
    return subprocess.run(
        ["lake", "--no-cache", "build", TARGET], cwd=REPO, env=env, check=False
    ).returncode


if __name__ == "__main__":
    raise SystemExit(main())
