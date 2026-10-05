#!/usr/bin/env python3
"""check_artifact_canonical.py — IS EVERY EXPRESSION OF AN ARTIFACT ITS OWN CANONICAL FORM?

  The compiler spells every emitted index through the one verified normaliser (there is no
  switch any more, 2026-09-24).  This checker is the independent test of that claim: it scans a
  `.qppm` / `.qec` / `.sysprog` file for expression spans, asks `scripts/emitters/CanonExprLines.lean`
  (the same normaliser, through the layer's parser and printer, round trip verified) for the
  canonical spelling of each DISTINCT span, and reports every span whose canonical spelling
  differs from the text on disk.  A clean artifact reports zero.

  Spans are found by a grammar-blind scanner over the expression alphabet (identifiers, numbers,
  `+ - * · / % ^`, parentheses, spaces), with the unbalanced range/call parentheses trimmed
  (`ancilla[7,24*(1 - x) + 55)` is a half-open range, not an unbalanced expression) and the
  time unit `ns` dropped.  A span the parser refuses (a keyword, a ket, a unit) cannot be
  judged and is counted, not reported.  Header comment lines (`#`) are skipped.

  USAGE.  python scripts/artifact_checks/check_artifact_canonical.py FILE... [--show N]
  Exit 1 when any span is not canonical.
"""
from __future__ import annotations

import argparse
import re
import subprocess
import sys
import tempfile
from pathlib import Path

REPO = Path(__file__).resolve().parent.parent.parent
SPAN = re.compile(r"[A-Za-z_][A-Za-z0-9_]*(?:[ \t]*[-+*·/%^][ \t]*|[ \t]*\(|\)[ \t]*|[ \t]*[0-9A-Za-z_(])[^\]\[,:;=@<>|{}\n]*|[0-9]+[ \t]*[-+*·/%^(][^\]\[,:;=@<>|{}\n]*")
OPS = re.compile(r"[-+*·/%^]")


def dialect_of(path: Path) -> str:
    return "g" if path.suffix in (".qppm", ".prog") else "i"


def trim(span: str) -> tuple[str, str, str]:
    """Strip unbalanced leading `(` and trailing `)`, surrounding spaces and a time unit;
    return (prefix, core, suffix) so that prefix + core + suffix == span."""
    s = span
    pre, suf = "", ""
    # a time unit at the end (`... ns`)
    m = re.search(r"[ \t]+(ns|us|ms)[ \t]*$", s)
    if m:
        suf = s[m.start():] + suf
        s = s[: m.start()]
    changed = True
    while changed:
        changed = False
        depth = 0
        cut = None
        for i, ch in enumerate(s):
            if ch == "(":
                depth += 1
            elif ch == ")":
                depth -= 1
                if depth < 0:
                    cut = i
                    break
        if cut is not None:
            suf = s[cut:] + suf
            s = s[:cut]
            changed = True
        depth = 0
        opens = []
        for i, ch in enumerate(s):
            if ch == "(":
                opens.append(i)
            elif ch == ")" and opens:
                opens.pop()
        if opens:
            i = opens[0]
            pre = pre + s[: i + 1]
            s = s[i + 1:]
            changed = True
    lead = len(s) - len(s.lstrip())
    trail = len(s) - len(s.rstrip())
    pre = pre + s[:lead]
    if trail:
        suf = s[len(s) - trail:] + suf
    s = s.strip()
    return pre, s, suf


def spans_of(text: str) -> list[str]:
    out = []
    for line in text.split("\n"):
        if line.lstrip().startswith("#"):
            continue
        for m in SPAN.finditer(line):
            _, core, _ = trim(m.group(0))
            if core and OPS.search(core):
                out.append(core)
    return out


def canon_map(pairs: list[tuple[str, str]]) -> dict[tuple[str, str], str]:
    with tempfile.TemporaryDirectory() as td:
        inp = Path(td) / "in.tsv"
        out = Path(td) / "out.tsv"
        inp.write_text("".join(f"{d}\t{s}\n" for d, s in pairs), encoding="utf-8")
        subprocess.run(["lake", "env", "lean", "--run", "scripts/emitters/CanonExprLines.lean", str(inp), str(out)],
                       cwd=REPO, check=True, capture_output=True)
        res = {}
        lines = out.read_text(encoding="utf-8").split("\n")
        for (d, s), line in zip(pairs, [l for l in lines if l]):
            src, _, canon = line.partition("\t")
            res[(d, s)] = canon
        return res


def main() -> int:
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("files", nargs="+")
    ap.add_argument("--show", type=int, default=8)
    a = ap.parse_args()
    bad_total = 0
    # one normaliser process for ALL files: the Lean start-up dominates a per-file run
    per_file = []
    for f in a.files:
        p = Path(f)
        d = dialect_of(p)
        text = p.read_text(encoding="utf-8", errors="replace")
        spans = spans_of(text)
        per_file.append((p, d, spans))
    all_pairs = sorted({(d, s) for _, d, spans in per_file for s in spans})
    cm = canon_map(all_pairs) if all_pairs else {}
    for p, d, spans in per_file:
        distinct = sorted(set(spans))
        refused = [s for s in distinct if cm[(d, s)] == "<refused>"]
        bad = [(s, cm[(d, s)]) for s in distinct if cm[(d, s)] not in ("<refused>", "<same>", s)]
        occ = sum(spans.count(s) for s, _ in bad)
        print(f"{p}: {len(spans)} spans, {len(distinct)} distinct, {len(refused)} unparsed, "
              f"{len(bad)} NOT canonical ({occ} occurrences)")
        for s, c in bad[: a.show]:
            print(f"    {s[:90]}\n      -> {c[:90]}")
        bad_total += len(bad)
    return 1 if bad_total else 0


if __name__ == "__main__":
    sys.exit(main())
