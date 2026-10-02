"""Apply the proved summary to the preserved guarded-equation intermediate.

GenerateQromResourceSummary.lean emits the expressions. EkeraResourceSummary.lean checks
the actual resulting file, including program/specification preservation and the saved row.
This helper only edits bytes; it is not a proof validator.
"""

import hashlib
import json
from pathlib import Path


def summarize(original: bytes, equations: bytes) -> tuple[bytes, list[dict[str, str]]]:
    generated = equations.decode("utf-8").splitlines()
    if len(generated) != 3:
        raise ValueError("Expected three summary equations")
    lines = original.splitlines(keepends=True)
    changes = []
    for column, replacement in zip(("Meas", "Frame", "MagicT"), generated, strict=True):
        name = f"ppm0_{column}_unaryQROMSegCoh"
        prefix = f"define {name}(".encode("utf-8")
        positions = [i for i, line in enumerate(lines) if line.startswith(prefix)]
        if len(positions) != 1:
            raise ValueError(f"Expected exactly one {name} definition")
        i = positions[0]
        old = lines[i].rstrip(b"\r\n")
        new = replacement.encode("utf-8")
        if b" = " not in new or old.split(b" = ", 1)[0] != new.split(b" = ", 1)[0]:
            raise ValueError("Summary changed function name or parameters")
        if name.encode("utf-8") in new.split(b" = ", 1)[1]:
            raise ValueError("Summary still calls its recursive function")
        lines[i] = new + lines[i][len(old):]
        changes.append({"old": old.decode("utf-8"), "new": replacement})
    return b"".join(lines), changes


def main():
    audit = Path(__file__).resolve().parent
    raw = audit / "GE2021GuardedResources.qppm"
    target = audit.parent / "GidneyEkera2021/GE2021.qppm"
    original = raw.read_bytes()
    updated, changes = summarize(original, (audit / "QromResourceSummary.txt").read_bytes())
    current = target.read_bytes()
    if current == updated:
        print("Saved QROM definitions match the proved summary; no changes.")
        return
    if current != original:
        raise RuntimeError("Current file differs from the guarded intermediate; refusing overwrite")
    provenance = audit / "QromResourceSummaryRepair.json"
    if provenance.exists():
        raise RuntimeError("Refusing to overwrite summary provenance")
    provenance.write_text(json.dumps({
        "intermediate": str(raw.relative_to(audit.parent.parent)),
        "target": "Audit/GidneyEkera2021/GE2021.qppm",
        "before_sha256": hashlib.sha256(original).hexdigest(),
        "after_sha256": hashlib.sha256(updated).hexdigest(),
        "changes": changes,
    }, indent=2) + "\n", encoding="utf-8")
    target.write_bytes(updated)
    print("Applied three summary definitions; all other bytes preserved.")


if __name__ == "__main__":
    main()
