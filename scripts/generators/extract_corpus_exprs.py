#!/usr/bin/env python3
"""extract_corpus_exprs.py — the EXPRESSION CORPUS for the OCaml/Lean agreement test.

  WHY THIS EXISTS.  `docs/design/SYMBOLIC_ARITHMETIC_PLAN.md` §3.6: the OCaml twin of the
  normaliser is unverified, so it is tested DIFFERENTIALLY against the verified Lean one on
  the expressions the artifacts actually contain.  This script collects those expressions:

    dialect `g`  — the `.prog`/`.qppm` grammar: `resource { … }` column values, and the
                   `[q: …, c: …]` unit headers of `.prog` files and `.qppm` program lines;
    dialect `i`  — the `.qec`/`.sysprog` grammar: `resource { … }` values, `.qec` gadget
                   headers, `.sysprog` schedule times `@… ns` and band bounds `[lo:hi]`.

  OUTPUT.  A TSV `dialect<TAB>expression`, one row per DISTINCT expression, capped per dialect
  so the Lean checker stays fast, under `compiler/_scratch/nat_poly/` (disposable).  Then:

    dune exec test/nat_poly_agreement.exe -- --canon corpus_exprs.tsv corpus_canon.tsv
    lake env lean scripts/lean_checks/CheckNatPolyAgreement.lean

  USAGE.  python scripts/generators/extract_corpus_exprs.py [--cap N] [--max-bytes M] [--out PATH]
"""
from __future__ import annotations

import argparse
import io
import os
import re
import sys
from pathlib import Path

sys.path.insert(0, os.path.dirname(os.path.dirname(os.path.abspath(__file__))))  # scripts/, home of program_sources
from program_sources import is_stage_folder, read_program_bytes

REPO = Path(__file__).resolve().parent.parent.parent
ROOTS = ["FormalRV/Audit", "FormalRV/Examples"]
RES_RE = re.compile(r"resource\s*\{(.*)\}")
KEY_SPLIT = re.compile(r",\s*(?=[A-Za-z_][A-Za-z0-9_]*\s*:)")
TIME_RE = re.compile(r"@([^\n]*?) ns\b")
BAND_RE = re.compile(r"\[([^\[\]:]+):([^\[\]]+)\]")


def bracket_fields(text: str, opener: str = "[") -> list[str]:
    """The comma-separated fields inside the first balanced `[...]` of `text`."""
    start = text.find(opener)
    if start < 0:
        return []
    depth = 0
    fields, cur = [], []
    for ch in text[start:]:
        if ch in "([":
            depth += 1
            if depth == 1:
                continue
        elif ch in ")]":
            depth -= 1
            if depth == 0:
                fields.append("".join(cur))
                break
        if depth == 1 and ch == ",":
            fields.append("".join(cur))
            cur = []
        else:
            cur.append(ch)
    return [f.strip() for f in fields]


def strip_key(field: str) -> str | None:
    m = re.match(r"\s*[A-Za-z_][A-Za-z0-9_]*\s*:\s*(.*)$", field, re.S)
    return m.group(1).strip() if m else None


def resource_values(line: str) -> list[str]:
    m = RES_RE.search(line)
    if not m:
        return []
    vals = []
    for part in KEY_SPLIT.split(m.group(1)):
        v = strip_key(part)
        if v:
            vals.append(v)
    return vals


def collect(path: Path, out: dict[str, set[str]]) -> None:
    suffix = path.suffix
    dialect = "g" if suffix in (".prog", ".qppm") else "i"
    with (io.StringIO(read_program_bytes(path).decode("utf-8", "replace").replace("\r\n", "\n").replace("\r", "\n"))
          if is_stage_folder(path) else path.open("r", encoding="utf-8", errors="replace")) as fh:
        for line in fh:
            s = line.rstrip("\n")
            if "resource" in s:
                for v in resource_values(s):
                    out[dialect].add(v)
            if suffix == ".prog" and re.match(r"\s*(gadget|program)\b", s) and "[q:" in s:
                for f in bracket_fields(s[s.find("[q:"):]):
                    v = strip_key(f)
                    if v:
                        out[dialect].add(v)
            elif suffix == ".qppm" and s.startswith("program[q:"):
                for f in bracket_fields(s):
                    v = strip_key(f)
                    if v:
                        out[dialect].add(v)
            elif suffix == ".qec" and s.startswith("gadget ") and "[" in s:
                for f in bracket_fields(s):
                    v = strip_key(f)
                    if v:
                        out[dialect].add(v)
            elif suffix == ".sysprog":
                for m in TIME_RE.finditer(s):
                    out[dialect].add(m.group(1).strip())
                for m in BAND_RE.finditer(s):
                    lo, hi = m.group(1).strip(), m.group(2).strip()
                    if lo and not lo[0].isspace():
                        out[dialect].add(lo)
                    if hi:
                        out[dialect].add(hi)


def main() -> int:
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("--cap", type=int, default=4000, help="distinct expressions per dialect")
    ap.add_argument("--max-bytes", type=int, default=40_000_000, help="skip artifacts larger than this")
    ap.add_argument("--out", default=None)
    args = ap.parse_args()

    out: dict[str, set[str]] = {"g": set(), "i": set()}
    skipped = []
    for root in ROOTS:
        for dirpath, dirnames, filenames in os.walk(REPO / root):
            dirnames[:] = [d for d in dirnames if not d.startswith("_")]
            stages = [d for d in dirnames if is_stage_folder(Path(dirpath) / d)]
            dirnames[:] = [d for d in dirnames if d not in stages]
            for fn in sorted(filenames + stages):
                p = Path(dirpath) / fn
                if p.suffix not in (".prog", ".qppm", ".qec", ".sysprog"):
                    continue
                if (len(read_program_bytes(p)) if fn in stages else p.stat().st_size) > args.max_bytes:
                    skipped.append(p.relative_to(REPO).as_posix())
                    continue
                collect(p, out)

    dest = Path(args.out) if args.out else REPO / "compiler" / "_scratch" / "nat_poly" / "corpus_exprs.tsv"
    dest.parent.mkdir(parents=True, exist_ok=True)
    rows = 0
    with dest.open("w", encoding="utf-8", newline="\n") as fh:
        for dialect in ("g", "i"):
            exprs = sorted(out[dialect], key=lambda e: (len(e), e))
            for e in exprs[: args.cap]:
                if "\t" in e or not e.strip():
                    continue
                # A bounded sum is spec syntax: neither dialect's index parser owns it, and both
                # read it leniently and differently, so it is not an agreement question.
                if dialect == "g" and "Σ" in e:
                    continue
                fh.write(f"{dialect}\t{e}\n")
                rows += 1
    print(f"distinct expressions: g={len(out['g'])}, i={len(out['i'])}; written {rows} rows to {dest.relative_to(REPO).as_posix()}")
    if skipped:
        print(f"skipped {len(skipped)} artifacts over {args.max_bytes} bytes: " + ", ".join(skipped[:6]) + (" …" if len(skipped) > 6 else ""))
    return 0


if __name__ == "__main__":
    sys.exit(main())
