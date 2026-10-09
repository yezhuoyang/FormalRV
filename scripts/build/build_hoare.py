#!/usr/bin/env python3
"""Freshly elaborate source bindings before building the migrated Hoare proofs.

Lake does not track the elaborators' IO reads. Remove only the generated module trace
of each source-binding module reachable from Audit.Hoare; Lake then rebuilds those
modules and their affected consumers normally. No source or compiled artifact is deleted.
Run without other Lake builds against the same cache.
"""
from __future__ import annotations

import argparse
import os
from pathlib import Path
import re
import subprocess

from affected_build import REPO, closure, load_forward
import sys
sys.path.insert(0, os.path.dirname(os.path.dirname(os.path.abspath(__file__))))  # scripts/, home of program_sources
from program_sources import is_stage_folder, read_program_bytes

TARGET = "FormalRV.Audit.Semantic.Shared.Composition.Hoare"
BINDING = re.compile(
    r"^\s*(?:prog_def|prog_env|spec_def|qparmspec_def|qparmspec_defs|lib_rows_def|"
    r"qppm_def|qppm_file_def|qppm_spec_def|qppm_compilation_def|qppm_resource_def|"
    r"qppm_noise_def|qppm_tracenorm_def|qppm_locrow_def|"
    r"qppm_scoped_def|qppm_gadget_contract_def|qppm_program_contract_def|"
    r"qppm_authored_gadget_contract_def|qppm_authored_program_contract_def|"
    r"qppm_authored_contracts_def)\s+",
    re.MULTILINE,
)
SOURCE_PATH = re.compile(r'"([^"\n]+\.(?:prog|spec|qppm))"')
USE = re.compile(r"^\s*use\s+([^\r\n#]+)", re.MULTILINE)


def reads_directory(path: Path, directories: list[Path], seen: set[Path] | None = None) -> bool:
    """Follow source includes; uncertainty conservatively requests a fresh binding."""
    path = path.resolve()
    if any(path.is_relative_to(directory) for directory in directories):
        return True
    if not (path.is_file() or is_stage_folder(path)):
        return True
    visited = set() if seen is None else seen
    if path in visited:
        return False
    visited.add(path)
    return any(reads_directory(path.parent / value.strip().strip('"'), directories, visited)
               for value in USE.findall(read_program_bytes(path).decode("utf-8-sig")))


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--list", action="store_true", help="List bindings without modifying caches")
    parser.add_argument("--target", action="append", default=[],
                        help="Build this module and refresh its bindings; repeat for multiple targets")
    parser.add_argument("--source-directory", action="append", type=Path, default=[],
                        help="Refresh readers of this source directory, including use dependencies")
    args = parser.parse_args()
    directories = [(REPO / directory).resolve() for directory in args.source_directory]
    if any(not directory.is_dir() for directory in directories):
        parser.error("every --source-directory must exist")
    graph = load_forward()
    targets = args.target or [TARGET]
    for target in targets:
        if target not in graph:
            parser.error(f"missing target {target}")
    reachable = closure(graph, targets) | set(targets)
    bindings = []
    for module in sorted(reachable):
        source = REPO.joinpath(*module.split(".")).with_suffix(".lean")
        content = source.read_text(encoding="utf-8-sig")
        if not BINDING.search(content):
            continue
        paths = SOURCE_PATH.findall(content)
        if not directories or not paths or any(
                reads_directory(REPO / path, directories) for path in paths):
            bindings.append(module)
    if not bindings:
        parser.error("no source-binding modules selected")
    print(f"Fresh source bindings: {len(bindings)}", flush=True)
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
        ["lake", "--no-cache", "build", *targets], cwd=REPO, env=env, check=False
    ).returncode


if __name__ == "__main__":
    raise SystemExit(main())
