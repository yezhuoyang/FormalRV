"""Independent read-only artifact checks for the second compilation review.

Usage: python agent_sys_probe.py [FormalRV root]
The optional root lets a saved review snapshot be checked after working-tree fixes.
"""
from pathlib import Path
import json
import re
import sys

ROOT = Path(sys.argv[1]) if len(sys.argv) > 1 else Path(__file__).resolve().parents[2]

def lines(rel):
    return (ROOT / rel).read_text(encoding="utf-8-sig").splitlines()

def contains(rel, text):
    return [{"line": n, "text": row.strip()} for n, row in enumerate(lines(rel), 1) if text in row]

def gadget_rows(rel, name):
    rows = lines(rel)
    start = next(n for n, row in enumerate(rows) if row.startswith("gadget " + name + "["))
    end = next((n for n in range(start + 1, len(rows)) if rows[n].startswith("gadget ")), len(rows))
    return list(enumerate(rows[start:end], start + 1))

qec_rot = contains("Examples/Shor/50_Shor.qec", "ppmrot(")
sys_rot = contains("Examples/Shor/50_Shor.sysprog", "ppm_rotate")
src_ops = [x["text"] for x in qec_rot]
dst_ops = [re.sub(r"^@.*? ns\s+", "", x["text"]) for x in sys_rot]
assert len(qec_rot) == len(sys_rot) == 3
assert len(set(src_ops)) == 3 and len(set(dst_ops)) == 1
assert sum("ppmrot(-" in x for x in src_ops) == 2
assert all("data[" not in x and "ancilla[" not in x and "state" not in x for x in dst_ops)

qec_probe = gadget_rows("Examples/Primer/01_primer.qec", "probe")
sys_probe = gadget_rows("Examples/Primer/01_primer.sysprog", "probe")
physical_allocs = []
for n, row in qec_probe:
    m = re.search(r"alloc ancilla\[(\d+),(\d+)\)", row)
    if m:
        physical_allocs.append({"line": n, "width": int(m[2]) - int(m[1])})
dead_allocs = []
for i, (n, row) in enumerate(sys_probe[:-1]):
    m = re.search(r"request_ancilla\s+count=(\d+)\s+(ancilla\[.*\])", row)
    if m and f"release_ancilla  count={m[1]}  {m[2]}" in sys_probe[i + 1][1]:
        dead_allocs.append({"line": n, "width": int(m[1]), "band": m[2]})
assert [x["width"] for x in physical_allocs] == [8, 5, 5]
assert [x["width"] for x in dead_allocs] == [72, 45, 45]

lp = lines("Examples/Shor/50_Shor_LP2.qec")
lx, lz = {}, {}
for row in lp:
    m = re.match(r"\s+log([XZ])\[(\d+)\]\s+(.*)", row)
    if m:
        (lx if m[1] == "X" else lz)[int(m[2])] = set(map(int, re.findall(r"\[(\d+)\]", m[3])))
matrix = [[len(lx[i] & lz[j]) % 2 for j in range(2)] for i in range(2)]
assert matrix == [[0, 0], [0, 0]]

print(json.dumps({
    "root": str(ROOT),
    "rotation_semantics_erased": {"qec": qec_rot, "sysprog": sys_rot,
        "witness": {"n": 2, "base": 0, "i": 1, "s": 0, "exponent": 3},
        "source_distinct_operations": 3, "target_distinct_operations": 1},
    "physical_ancilla_units": {"qec": physical_allocs, "system_request_immediate_release": dead_allocs,
        "source_physical_count": 18, "target_dead_physical_count": 162, "factor": 9},
    "invalid_lp2_basis": {"source": "Examples/Shor/50_Shor_LP2.qec:10-13",
        "X_Z_anticommutation_matrix": matrix, "required_matrix": [[1, 0], [0, 1]]}
}, indent=2))
