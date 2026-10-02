"""Run the Lean corpus census against a fixed snapshot; record syntax evidence, not proofs."""

import argparse
from collections import Counter
from datetime import datetime, timezone
import hashlib
import json
from pathlib import Path
import subprocess

import snapshot_reusable as snapshot


def input_hashes(root):
    return {
        path.relative_to(root).as_posix(): snapshot.digest(path.read_bytes())
        for path in (root / "FormalRV").rglob("*")
        if path.is_file() and path.suffix in {".prog", ".qppm"}
    }


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("private", type=Path)
    args = parser.parse_args()
    private = args.private.resolve(strict=True)
    audit = Path(__file__).resolve().parent
    before = input_hashes(private)
    output = audit / "ProductionCoverage.tsv"
    with output.open("w", encoding="utf-8") as stream:
        result = subprocess.run(
            ["lake", "env", "lean", "--run",
             "FormalRV/Audit/CompilationApproximation_2026_09_05/CensusProductionCoverage.lean"],
            cwd=private, stdout=stream, stderr=subprocess.STDOUT, check=False,
        )
    after = input_hashes(private)
    rows = [line.split("\t") for line in output.read_text(encoding="utf-8").splitlines()]
    pairs = [r for r in rows if r[0] == "PAIR"]
    units = [r for r in rows if r[0] == "UNIT"]
    errors = [r for r in rows if r[0] == "ERROR"]
    done = [r[1] for r in rows if r[0] == "DONE"]
    mapped = {r[3] for r in pairs}
    unmatched = []
    for relative in sorted(after):
        if relative.startswith("FormalRV/Examples/") and relative.endswith(".qppm") \
                and relative not in mapped:
            name = Path(relative).name
            category = "negative-fixture" if "Bad" in name else \
                "standalone-PPM-example" if "/QParamPPM/" in relative else "unmapped-variant"
            unmatched.append({"path": relative, "category": category,
                              "semantic_status": "not-certified-by-this-census"})
    used = set(mapped) | {r[2] for r in pairs}
    pending = list(used)
    import re
    while pending:
        relative = pending.pop()
        if not relative.endswith(".prog"):
            continue
        path = private / relative
        for name in re.findall(r"(?m)^\s*use\s+([^\s#]+)", path.read_text(encoding="utf-8-sig")):
            dep = (path.parent / name.strip('"')).resolve().relative_to(private).as_posix()
            if dep not in used:
                used.add(dep)
                pending.append(dep)
    mismatches = [p for p in sorted(used) if p not in after or not (snapshot.ROOT / p).is_file()
                  or snapshot.digest((snapshot.ROOT / p).read_bytes()) != after[p]]
    details = {}
    for _, name, src, dst in pairs:
        selected = [r for r in units if r[1] == name]
        details[name] = {
            "source": src, "target": dst, "source_units": len(selected),
            "target_only_units": [r[2] for r in rows if r[0] == "TARGET_ONLY" and r[1] == name],
            "syntax_comparison": dict(Counter(r[3] for r in selected)),
            "direct_obstacles": dict(Counter(b for r in selected for b in r[4].split(",") if b)),
        }
    success = result.returncode == 0 and before == after and not errors and not mismatches \
        and sorted(done) == sorted(r[1] for r in pairs) and bool(pairs)
    report = {
        "timestamp_utc": datetime.now(timezone.utc).isoformat(),
        "census_complete_and_fresh": success, "lean_exit_code": result.returncode,
        "semantic_proofs_inferred": 0,
        "scope": "Every unit in SourceSpecs.corpusUnits; unmatched Examples artifacts listed below",
        "source_units": len(units), "mapped_files": len(pairs), "files": details,
        "errors": errors, "unmapped_examples": unmatched,
        "private_inputs_unchanged": before == after, "main_input_mismatches": mismatches,
        "input_hashes": {p: after.get(p) for p in sorted(used)},
        "tsv_sha256": hashlib.sha256(output.read_bytes()).hexdigest(),
        "census_sha256": snapshot.digest((private / "FormalRV/Audit/"
            "CompilationApproximation_2026_09_05/CensusProductionCoverage.lean").read_bytes()),
        "reporter_sha256": snapshot.digest(Path(__file__).read_bytes()),
    }
    (audit / "ProductionCoverage.json").write_text(json.dumps(report, indent=2) + "\n")
    print(json.dumps({k: report[k] for k in (
        "census_complete_and_fresh", "mapped_files", "source_units", "main_input_mismatches",
        "unmapped_examples")}))
    return 0 if success else 1


if __name__ == "__main__":
    raise SystemExit(main())
