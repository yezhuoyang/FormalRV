"""Read-only census of Gidney2025.qppm for the small-machine staging design.

Counts, per gadget, the number of distinct data-wire expressions (q[...]) in each leaf
statement (measure / frame / rotation), and the maximum over the gadget; lists the call
sites with their placement (@ id() or @ shift(...)).  Reads the stage only through the
shared reader scripts/program_sources.read_program.
"""
import re
import sys
from pathlib import Path

ROOT = Path(r"C:\Users\yezhu\Documents\FormalRV")
sys.path.insert(0, str(ROOT))
from scripts.program_sources import read_program  # noqa: E402

text = read_program(ROOT / "FormalRV/Audit/Gidney2025/Gidney2025.qppm")
gadget = None
stats = {}
calls = []
qre = re.compile(r"q\[([^\]]+)\]")
for line in text.splitlines():
    s = line.strip()
    m = re.match(r"(gadget|program)\s+([A-Za-z0-9_]+)", s)
    if m:
        gadget = m.group(2)
        stats.setdefault(gadget, {"leaves": 0, "maxw": 0, "widest": ""})
        continue
    if gadget is None:
        continue
    if s.startswith(("measure", "frame", "rotate", "ppm")):
        ws = set(x.replace(" ", "") for x in qre.findall(s))
        st = stats[gadget]
        st["leaves"] += 1
        if len(ws) > st["maxw"]:
            st["maxw"] = len(ws)
            st["widest"] = s[:140]
    cm = re.match(r"([A-Za-z0-9_]+)\((.*)\)\s*@\s*(id\(\)|shift\(.*\))\s*$", s)
    if cm:
        calls.append((gadget, cm.group(1), cm.group(3)))

print("gadget, leaves, max distinct q-wires in one leaf")
for g, st in sorted(stats.items(), key=lambda kv: -kv[1]["maxw"]):
    print(f"{g:24s} {st['leaves']:6d} {st['maxw']:4d}   {st['widest']}")
print()
shifted = [c for c in calls if c[2].startswith("shift")]
print(f"call sites: {len(calls)}, shifted: {len(shifted)}")
for c in shifted:
    print("  ", c)
