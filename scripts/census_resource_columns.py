#!/usr/bin/env python3
"""census_resource_columns — WHICH `resource` LINES ARE DISCHARGED, AND WHICH ARE NOT.

⚠ THE DENOMINATOR IS THE `.prog` TEXT, NOT A LEAN TALLY.  A `specCostOK` count answers "how many
theorems did we write"; it cannot answer "how many CLAIMS are outstanding".  This walks every
`.prog`/`.qppm` under `FormalRV/`, finds each `spec <name>:` block that carries a `resource` key,
and reports whether any Lean file proves a `specCostOK` for it.

⚠⚠ THE MATCH IS BY GADGET NAME, WHICH IS A HEURISTIC.  A row is called DISCHARGED when some Lean
file mentions BOTH a `_specCostOK` theorem and a `qparmspec_def … for "<name>"`.  That can only
OVER-count (a `specCostOK` about a different row in the same file), so treat the OPEN list as the
trustworthy half — it is the work list.  Never quote the discharged number as a proof count; that
is what `#print axioms` is for.
"""
import os, re, sys, json, collections

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
PROG_EXT = (".prog", ".qppm")

def prog_rows(path):
    """(gadget name, has-resource) for each `spec X:` block in a .prog."""
    rows = []
    cur = None
    body = []
    try:
        lines = open(path, encoding="utf-8").read().splitlines()
    except Exception:
        return rows
    for ln in lines:
        m = re.match(r"^\s*spec\s+([A-Za-z_][A-Za-z0-9_]*)\s*:", ln)
        if m:
            if cur:
                rows.append((cur, any("resource" in b for b in body)))
            cur = m.group(1)
            body = []
            continue
        if cur is not None:
            # a new top-level declaration ends the block
            if re.match(r"^\s*(gadget|program|define|params|arrays|amps|map|use)\b", ln):
                rows.append((cur, any("resource" in b for b in body)))
                cur = None
                body = []
            else:
                body.append(ln)
    if cur:
        rows.append((cur, any("resource" in b for b in body)))
    return rows

def main():
    progs = []
    for dirpath, dirnames, filenames in os.walk(os.path.join(ROOT, "FormalRV")):
        dirnames[:] = [d for d in dirnames if d != ".lake"]
        for fn in filenames:
            if fn.endswith(PROG_EXT):
                progs.append(os.path.join(dirpath, fn))

    # Lean side: which gadget names are bound by a qparmspec_def in a file that also proves a column
    bound_with_column = set()
    bound_any = set()
    for dirpath, dirnames, filenames in os.walk(os.path.join(ROOT, "FormalRV")):
        dirnames[:] = [d for d in dirnames if d != ".lake"]
        for fn in filenames:
            if not fn.endswith(".lean"):
                continue
            p = os.path.join(dirpath, fn)
            try:
                src = open(p, encoding="utf-8").read()
            except Exception:
                continue
            names = set(re.findall(r'qparmspec_def\s+\w+\s+from\s+"[^"]+"\s*\n?\s*for\s+"([^"]+)"', src))
            bound_any |= names
            if re.search(r"theorem\s+\w*_specCostOK", src):
                bound_with_column |= names

    total = 0
    with_res = 0
    open_rows = collections.defaultdict(list)
    done_rows = collections.defaultdict(list)
    for p in sorted(progs):
        rel = os.path.relpath(p, ROOT).replace("\\", "/")
        for name, has_res in prog_rows(p):
            total += 1
            if not has_res:
                continue
            with_res += 1
            if name in bound_with_column:
                done_rows[rel].append(name)
            else:
                open_rows[rel].append(name)

    ndone = sum(len(v) for v in done_rows.values())
    nopen = sum(len(v) for v in open_rows.values())
    print(f"census_resource_columns — {len(progs)} .prog/.qppm file(s)")
    print(f"  spec blocks              : {total}")
    print(f"  carrying a `resource` key: {with_res}")
    print(f"  bound + column in file   : {ndone}   (⚠ heuristic, over-counts)")
    print(f"  OPEN (the work list)     : {nopen}")
    print()
    print("OPEN ROWS, by file:")
    for rel in sorted(open_rows, key=lambda r: -len(open_rows[r])):
        print(f"  {len(open_rows[rel]):3d}  {rel}")
        print(f"       {', '.join(sorted(open_rows[rel]))}")
    if "--json" in sys.argv:
        json.dump({"open": open_rows, "done": done_rows}, open(os.path.join(ROOT, "_census.json"), "w"), indent=1)
    return 0

if __name__ == "__main__":
    sys.exit(main())
