#!/usr/bin/env python3
"""check_prover_certificates.py: the Lean kernel re-checks the staged prover's simplex certificates.

  python scripts/check_prover_certificates.py CERTS [CERTS ...] [--chunk N]

CERTS is a file written by the staged compiler or `sysc_listing_replay` under
`SYSC_CERT_OUT=path` (`compiler/lib/sysc_lin.ml`, `export_leaf`): one line per distinct
certificate, `example : checkLeaf facts goal ⟨c, multipliers⟩ = true := by decide`, over
`FormalRV.Compile.SysPasses.Certificate` (whose `checkLeaf_sound` says what an accepted leaf
means). Each file is wrapped in a module and elaborated; any error fails the run.

What this covers: every yes of the simplex (`Sysc_lin.farkas`), as a statement about the listed
facts. What it does not cover: why the facts hold, and the case splits above a leaf.

No `lake build` is run: `Certificate.olean` is compiled into a temporary directory when the
shared build does not have it.
"""
from __future__ import annotations

import argparse
import os
import subprocess
import sys
import tempfile
from pathlib import Path

REPO = Path(__file__).resolve().parent.parent
MODULE = "FormalRV/Compile/SysPasses/Certificate"
HEADER = ("import FormalRV.Compile.SysPasses.Certificate\n"
          "open FormalRV.Compile.SysPasses.Certificate\n"
          "set_option maxRecDepth 100000\n")


def lake(*args: str) -> str:
    return subprocess.run(["lake", "env", *args], cwd=REPO, capture_output=True, text=True, check=True).stdout.strip()


def main() -> int:
    ap = argparse.ArgumentParser(description=__doc__.split("\n\n")[0])
    ap.add_argument("certs", nargs="+")
    ap.add_argument("--chunk", type=int, default=500, help="certificates per Lean module")
    args = ap.parse_args()
    lean = str(Path(lake("lean", "--print-prefix")) / "bin" / ("lean.exe" if os.name == "nt" else "lean"))
    lean_path = lake("printenv", "LEAN_PATH")
    failed = 0
    total = 0
    with tempfile.TemporaryDirectory() as tmp:
        tmp = Path(tmp)
        if not (REPO / ".lake/build/lib/lean" / (MODULE + ".olean")).exists():
            out = tmp / "olean" / (MODULE + ".olean")
            out.parent.mkdir(parents=True)
            subprocess.run(["lake", "env", "lean", "-o", str(out), MODULE + ".lean"], cwd=REPO, check=True)
            lean_path = str(tmp / "olean") + os.pathsep + lean_path
        env = {**os.environ, "LEAN_PATH": lean_path}
        for path in args.certs:
            lines = [l for l in Path(path).read_text(encoding="utf-8").splitlines() if l.strip()]
            for k in range(0, len(lines), args.chunk):
                src = tmp / "Certs.lean"
                src.write_text(HEADER + "\n".join(lines[k:k + args.chunk]) + "\n", encoding="utf-8")
                r = subprocess.run([lean, str(src)], cwd=REPO, env=env, capture_output=True, text=True)
                bad = r.returncode != 0 or "error" in r.stdout or "error" in r.stderr
                total += len(lines[k:k + args.chunk])
                if bad:
                    failed += 1
                    print(f"{path}: certificates {k}..{k + args.chunk - 1}: REJECTED\n{(r.stdout + r.stderr)[:600]}")
            print(f"{path}: {len(lines)} certificates", flush=True)
    print(f"{total} certificates, {'all accepted by the kernel' if failed == 0 else f'{failed} chunks rejected'}")
    return 0 if failed == 0 else 1


if __name__ == "__main__":
    sys.exit(main())
