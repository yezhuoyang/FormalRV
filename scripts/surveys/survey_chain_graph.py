#!/usr/bin/env python3
"""Report source contract coverage using the checked Lean parsers.

This does not infer proof or composition status from theorem headers. Add
--require-specs to return a failure when any reachable gadget lacks a spec.
The complete parsed call graph is available with --json.
"""
from __future__ import annotations

import argparse
import json
import os
from pathlib import Path
import subprocess
import sys

ROOT = Path(__file__).resolve().parent.parent.parent


def main() -> int:
    # Redirected Windows stdout otherwise uses the system code page and rejects
    # amplitude names such as alpha. The Lean subprocess already emits UTF-8.
    sys.stdout.reconfigure(encoding="utf-8")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--json", action="store_true")
    parser.add_argument("--require-specs", action="store_true")
    args = parser.parse_args()
    env = dict(os.environ, LEAN_NUM_THREADS="2")
    result = subprocess.run(
        ["lake", "env", "lean", "-M8000", "--run", "scripts/surveys/SurveyPaperContracts.lean"],
        cwd=ROOT, env=env, text=True, encoding="utf-8", capture_output=True, check=False,
    )
    if result.returncode:
        sys.stderr.write(result.stdout + result.stderr)
        return result.returncode
    report = json.loads(result.stdout)
    if args.json:
        print(json.dumps(report, ensure_ascii=False, indent=2))
    else:
        print("Source coverage only; this does not certify semantic composition.")
        for paper in report["papers"]:
            for program in paper["programs"]:
                print(f"{program['program']}: {program['reachableGadgets']} reachable gadgets; "
                      f"{len(program['missingSpecs'])} missing specs")
                print("  Direct calls: " + " -> ".join(program["directCallSites"]))
                print("  Missing specs: " + (", ".join(program["missingSpecs"]) or "none"))
    return int(args.require_specs and not report["allReachableGadgetsHaveSpecs"])


if __name__ == "__main__":
    raise SystemExit(main())
