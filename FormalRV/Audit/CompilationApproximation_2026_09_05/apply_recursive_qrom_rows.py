"""Apply only seven selected resource rows emitted from the checked QROM capsules.

This is a byte-editing helper, not a correctness oracle. Lean re-reads every resulting
row and checks its expressions against the actual retained-call instruction tree.
"""

import hashlib
import json
import re
from pathlib import Path

UNITS = {"unaryQROMSegCoh", "unaryQROMCoh", "program"}
TARGETS = {
    "Examples/Lookup/Lookup.qppm": UNITS,
    "Examples/Lookup/LookupLegacy.qppm": UNITS,
    "Audit/CainXu2026/CainXu2026.qppm": {"unaryQROMSegCoh"},
}


def replace_rows(original: bytes, rows: dict[str, str]):
    lines = original.splitlines(keepends=True)
    blocks = {}
    current = None
    for i, line in enumerate(lines):
        header = re.fullmatch(rb"spec ([A-Za-z0-9_]+):[ \t]*", line.rstrip(b"\r\n"))
        if header:
            current = header[1].decode("ascii")
            if current in blocks:
                raise ValueError(f"Duplicate specification: {current}")
            blocks[current] = []
        elif line[:1] not in (b" ", b"\t", b"#", b"\r", b"\n"):
            current = None
        elif current and re.match(rb"[ \t]+resource\b", line):
            blocks[current].append(i)
    changes = []
    for unit, replacement in rows.items():
        if not re.fullmatch(r"resource \{[^\r\n]+, bound: upper \}", replacement):
            raise ValueError("Expected one complete upper resource row")
        positions = blocks.get(unit, [])
        if len(positions) != 1:
            raise ValueError(f"Expected exactly one resource row: {unit}")
        i = positions[0]
        old = lines[i].rstrip(b"\r\n")
        if not old.rstrip().endswith(b"}"):
            raise ValueError("Multiline resource row requires a separate editor")
        indent = old[:len(old) - len(old.lstrip(b" \t"))]
        new = indent + replacement.encode("utf-8")
        lines[i] = new + lines[i][len(old):]
        changes.append({"unit": unit, "old": old.decode("utf-8"), "new": new.decode("utf-8")})
    return b"".join(lines), changes


def checked_entries(entries):
    grouped = {}
    for item in entries:
        path, unit, row = item["path"], item["unit"], item["row"]
        if path not in TARGETS or unit not in TARGETS[path]:
            raise ValueError("Unexpected target file or specification")
        selected = grouped.setdefault(path, {})
        if unit in selected:
            raise ValueError("Duplicate generated row")
        selected[unit] = row
    if {p: set(rows) for p, rows in grouped.items()} != TARGETS:
        raise ValueError("Expected all seven generated rows")
    return grouped


def main():
    audit = Path(__file__).resolve().parent
    root = audit.parent.parent.resolve()
    grouped = checked_entries(json.loads((audit / "RecursiveQromRows.json").read_text()))
    prepared = []
    for relative, rows in grouped.items():
        target = (root / relative).resolve(strict=True)
        if not target.is_relative_to(root):
            raise ValueError("Target escapes the workspace")
        original = target.read_bytes()
        updated, changes = replace_rows(original, rows)
        prepared.append((relative, target, original, updated, changes))
    if all(old == new for _, _, old, new, _ in prepared):
        print("All seven saved rows match the proved summaries; no changes.")
        return
    provenance = audit / "RecursiveQromRowsRepair.json"
    if provenance.exists():
        raise RuntimeError("Refusing to overwrite previous row-repair provenance")
    records = [{"path": p, "before_sha256": hashlib.sha256(old).hexdigest(),
                "after_sha256": hashlib.sha256(new).hexdigest(), "changes": changes}
               for p, _, old, new, changes in prepared]
    # Prepare and validate all files before writing any target. Reject concurrent edits.
    if any(path.read_bytes() != old for _, path, old, _, _ in prepared):
        raise RuntimeError("A target changed during preparation")
    provenance.write_text(json.dumps(records, indent=2) + "\n", encoding="utf-8")
    for _, path, _, updated, _ in prepared:
        path.write_bytes(updated)
    print("Applied seven rows across three files; all other bytes preserved.")


if __name__ == "__main__":
    main()
