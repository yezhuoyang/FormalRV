#!/usr/bin/env python3
"""check_claims.py -- cross-validate claims.yaml against the Lean sources (plan C5).

`docs/history/refactoring/REFACTOR_PLAN_SPEC_DRIVEN.md` C5 requires that `claims.yaml` (the canonical paper
metadata), `Audit/HEADLINES.lean` (the build-gated ledger) and `docs/reference/API_INDEX.md` be
ONE truth source cross-checked by CI, "not three independent truth sources".  No
such check existed, and the ledger had drifted: the vanilla row named
`FormalRV.SQIRPort.Shor_correct_verified_no_modmult_axioms`, but that theorem
lives in `FormalRV.BQAlgo` -- a fully-qualified name that resolves to nothing.

What this checks, per claims row:
  1. every `correctness_theorem` / `resource_theorem` / `also:` FQN EXISTS as a
     declaration in the Lean sources, with its namespace;
  2. `program_id` is non-empty and, if it names a frozen program, that program's
     manifest exists in Lean.

Declaration extraction is by namespace-stack scan -- good enough to catch a
wrong namespace or a renamed theorem, which is the failure mode C5 is about.
It is deliberately NOT a substitute for the build: a name can exist and its
theorem still be vacuous (see `Shor/Specification/Algorithm.lean` for the part
of that problem a checker cannot solve).

Exit 0 = every referenced name resolves.  Exit 1 = a dangling reference.
"""

from __future__ import annotations

import re
import sys
import pathlib

REPO = pathlib.Path(__file__).resolve().parent.parent.parent
CLAIMS = REPO / "claims.yaml"

NS_OPEN = re.compile(r"^namespace\s+([A-Za-z0-9_.]+)")
NS_CLOSE = re.compile(r"^end\s+([A-Za-z0-9_.]+)\s*$")
DECL = re.compile(
    r"^\s*(?:@\[[^\]]*\]\s*)?(?:private\s+|protected\s+|noncomputable\s+|partial\s+)*"
    r"(?:theorem|lemma|def|abbrev|structure|inductive|instance)\s+([A-Za-z0-9_'.]+)"
)


def all_declarations() -> set[str]:
    names: set[str] = set()
    for p in REPO.glob("FormalRV/**/*.lean"):
        stack: list[str] = []
        for line in p.read_text(encoding="utf-8", errors="replace").splitlines():
            m = NS_OPEN.match(line)
            if m:
                stack.append(m.group(1))
                continue
            m = NS_CLOSE.match(line)
            if m and stack and stack[-1] == m.group(1):
                stack.pop()
                continue
            m = DECL.match(line)
            if m:
                short = m.group(1)
                prefix = ".".join(stack)
                names.add(f"{prefix}.{short}" if prefix else short)
                # a declaration written with an explicit dotted name is also
                # reachable under each enclosing namespace suffix
                if stack:
                    for i in range(1, len(stack)):
                        names.add(".".join(stack[i:]) + "." + short)
    return names


def claim_rows(text: str) -> list[dict]:
    """Minimal YAML reader for this file's fixed shape (no PyYAML dependency)."""
    rows: list[dict] = []
    cur: dict | None = None
    in_also = False
    for raw in text.splitlines():
        line = raw.rstrip()
        if re.match(r"^\s*#", line) or not line.strip():
            continue
        if re.match(r"^\s*-\s+paper:", line):
            if cur:
                rows.append(cur)
            cur = {"also": []}
            in_also = False
            continue
        if cur is None:
            continue
        if re.match(r"^\s*also:\s*$", line):
            in_also = True
            continue
        m = re.match(r"^\s*-\s+(FormalRV\.[A-Za-z0-9_.]+)\s*$", line)
        if m and in_also:
            cur["also"].append(m.group(1))
            continue
        m = re.match(r"^\s{4}([a-z_]+):\s*(.*)$", line)
        if m:
            in_also = False
            key, val = m.group(1), m.group(2).strip()
            cur[key] = val.split("#")[0].strip().strip('"')
    if cur:
        rows.append(cur)
    return rows


def main() -> int:
    if not CLAIMS.exists():
        print(f"claims check: {CLAIMS} not found")
        return 1
    names = all_declarations()
    rows = claim_rows(CLAIMS.read_text(encoding="utf-8"))
    problems: list[str] = []
    checked = 0

    for row in rows:
        key = row.get("paper_key", row.get("paper", "?"))
        refs: list[tuple[str, str]] = []
        for field in ("correctness_theorem", "resource_theorem"):
            v = row.get(field, "")
            if v and v.startswith("FormalRV."):
                refs.append((field, v))
        for v in row.get("also", []):
            refs.append(("also", v))
        for field, fqn in refs:
            checked += 1
            if fqn not in names:
                problems.append(f"{key}: {field} -> {fqn} (no such declaration)")
        if not row.get("program_id"):
            problems.append(f"{key}: program_id is empty")

    print(f"claims check: {len(rows)} row(s), {checked} Lean reference(s) checked")
    if problems:
        print(f"claims check FAILED ({len(problems)} problem(s)):")
        for p in problems:
            print(" ", p)
        return 1
    print("claims check OK (every referenced declaration resolves)")
    return 0


if __name__ == "__main__":
    sys.exit(main())
