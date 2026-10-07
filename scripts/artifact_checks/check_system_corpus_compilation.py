#!/usr/bin/env python3
"""Reproduce resource-certified QEC/System artifacts using their actual machine inputs."""
import argparse
from pathlib import Path
import subprocess
import tempfile

import os, sys
sys.path.insert(0, os.path.dirname(os.path.dirname(os.path.abspath(__file__))))  # scripts/, home of program_sources
from program_sources import read_program_bytes

ROOT = Path(__file__).resolve().parents[2]
CASES = (
    "Pauli/Pauli",
    "PauliSeq/PauliSeq",
    "PauliLoop/PauliLoop",
    "PauliCond/PauliCond",
    "PauliCall/PauliCall",
    "QParamPPM/DJ",
    "QParamPPM/ZZmerge",
    "QParamPPM/LoopMerge",
    "QParamPPM/GadgetLoop",
)


def check_compiled_examples(compiler: Path, cases=CASES):
    compiler = compiler.resolve()
    snapshots = {}
    for case in cases:
        stem = ROOT / "FormalRV/Examples" / case
        for suffix in (".qppm", ".machine", ".qec", ".sysprog"):
            path = stem.with_suffix(suffix)
            snapshots[path] = read_program_bytes(path)
    with tempfile.TemporaryDirectory(prefix="formalrv-system-corpus-") as directory:
        for case in cases:
            stem = ROOT / "FormalRV/Examples" / case
            target = Path(directory) / case
            target.parent.mkdir(parents=True, exist_ok=True)
            for suffix in (".qppm", ".machine", ".qec", ".sysprog"):
                target.with_suffix(suffix).write_bytes(snapshots[stem.with_suffix(suffix)])
        result = subprocess.run([str(compiler), "lower", directory, "--check"], cwd=ROOT,
                                capture_output=True, text=True, encoding="utf-8")
        if result.returncode:
            raise RuntimeError(result.stdout + result.stderr)
    changed = [str(path.relative_to(ROOT)) for path, contents in snapshots.items()
               if read_program_bytes(path) != contents]
    if changed:
        raise RuntimeError("Inputs changed during validation; rerun: " + ", ".join(changed))
    print(f"System corpus: {len(cases)} QEC/System pairs match fresh machine-dependent lowering.")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--compiler", type=Path, required=True)
    args = parser.parse_args()
    check_compiled_examples(args.compiler)


if __name__ == "__main__":
    main()
