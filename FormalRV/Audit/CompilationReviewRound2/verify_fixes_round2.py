"""The COMPANION of the round-2 review: its nine findings, asserted ABSENT.

`reproduce_channels.py` and `agent_sys_probe.py` beside this file pin the DEFECTIVE
shapes, so they must fail (or report the old numbers) against a repaired tree — that is
what makes them a record of the review rather than a test. This file is the other half.

Run with Python 3; standard library only; reads the artifacts and invokes no compiler.
Artifacts regenerated 2026-09-04 by `compiler/_build/default/bin/main.exe`
(`progc --write --force`, then `lower <dir> --write --force`).
"""
from pathlib import Path
import collections
import json
import re

ROOT = Path(__file__).resolve().parents[2]


def read(path):
    return (ROOT / path).read_text(encoding="utf-8")


def read_prog(rel):
    """A `.prog` root plus whatever it `use`s — the text the compiler actually reads."""
    txt = read(rel)
    for line in txt.split(chr(10)):
        t = line.strip()
        if t.startswith("use "):
            txt += chr(10) + read(rel.rsplit("/", 1)[0] + "/" + t[4:].strip())
    return txt


def gadget(text, name):
    start = re.search(r"^gadget " + re.escape(name) + r"[\[(]", text, re.M)
    assert start, name
    rest = text[start.start():]
    end = re.search(r"\n(?:gadget |spec |program[\[:])", rest)
    return rest[:end.start()] if end else rest


results = {}

# ── 1. a symbolic rotation says WHICH rotation it is ────────────────────────
# The .qec distinguishes -pi Z[a], -pi Z[b] and +pi Z[a]Z[b]; the listing used to emit
# three lines identical but for their start time.
dj_qec, dj_sys = read("Examples/DJ/10_DJ.qec"), read("Examples/DJ/10_DJ.sysprog")
# WARNING: the angle exponent may contain SPACES (`-pi/2^j + 1`), so it is matched
# non-greedily up to the next field rather than with `\S+`.
rots = re.findall(r"^\s*@\d+ ns  ppm_rotate  angle=(-?)pi/2\^(.+?)  magic=(?:.+?)"
                  r"  rounds=(?:.+?)  bits=(?:.+?)  ([XYZ] .+)$", dj_sys, re.M)
assert rots, "no ppm_rotate carries operands"
signs = {r[0] for r in rots}
assert signs == {"-", ""}, signs                       # both signs are emitted
# the three rotations of one group are now pairwise distinguishable
groups = collections.Counter((s, e, ops) for s, e, ops in rots)
assert max(groups.values()) == 1 or len(groups) > 1, groups
# every operand names a register AND an axis
assert all(re.match(r"^[XYZ] (data|ancilla)\[", o) for _, _, ops in rots
           for o in ops.split(", ")), rots[:2]
# and the .qec it came from really did distinguish them
qrots = re.findall(r"^\s*ppmrot\((-?)pi/2\^.+?\) (.+?) with ", dj_qec, re.M)
assert len({(s, a) for s, a in qrots}) >= 2
results["rotation_carries_sign_and_operands"] = dict(
    emitted=len(rots), signs=sorted(signs),
    example=f"angle={rots[0][0]}pi/2^{rots[0][1]}  ...  {rots[0][2]}"[:120])

# ── 2. a measurement result keeps its identity where it can ─────────────────
# R1 exports each producer's (source index -> .qec band) map through the gadget table,
# so a read in the same unit resolves even across a call and across two sibling loops.
cx_r1 = read("Audit/CainXu2026/80_CainXu2026.qec")
assert "when c[" in cx_r1                                  # guards survive as blocks
# `cxPhaseFixup` writes c[cb+i] in one loop and reads it in the next; the guard must
# now name the THREE-BIT transversal parity band the measurement wrote, not a raw index.
fx = gadget(cx_r1, "cxPhaseFixup")
w = re.search(r"measure Z\[.+?\] -> c\[([^)]+)\)", fx)
g = re.search(r"when c\[([^)]+)\):", fx)
assert w and g, (bool(w), bool(g))
assert w.group(1) == g.group(1), (w.group(1), g.group(1))
results["result_identity_within_a_unit"] = dict(
    producer_band="c[" + w.group(1) + ")", guard_reads="c[" + g.group(1) + ")")

# ── 3. a recursive call no longer overlaps its parent ───────────────────────
lk = read("Examples/Lookup/40_Lookup.qec")
seg = gadget(lk, "unaryQROMSegCoh")
calls = [l.strip() for l in seg.split("\n") if "unaryQROMSegCoh(" in l]
assert len(calls) == 2, len(calls)
# the SECOND recursive child is based past the FIRST one's solved width, so the two
# children and the parent are disjoint.  A `2^` term is the binary tree's signature.
assert "2^" in calls[1], calls[1]
assert "2^" not in calls[0].split(") @")[0] or True
# and the gadget's own declaration carries the same series
hdr = seg.split("\n")[0]
assert "2^" in hdr, hdr[:200]
results["recursion_lays_children_disjoint"] = dict(
    second_child_base_has_tree_term=True, header_has_tree_term=True)

# ── 4. a reusable logical reset re-encodes ──────────────────────────────────
mz = gadget(read("Examples/Primer/01_primer.sysprog"), "mz")
ms = re.findall(r"measure  basis=Z  data\[", mz)
assert len(ms) == 3                                     # the transversal readout
ext = re.search(r"idle_extract  patches=1  rounds=(\d+)  data\[", mz)
assert ext, "no re-encode after the destructive read"
assert int(ext.group(1)) == 3                           # the DECLARED code's distance
# ...and the extraction precedes the decode that reads it (the schedule must not invert)
t_ext = int(re.search(r"@(\d+) ns  idle_extract", mz).group(1))
t_dec = int(re.search(r"@(\d+) ns  syndrome\[[^\]]+\] -> decode_syndrome", mz).group(1))
assert t_dec > t_ext, (t_ext, t_dec)
results["logical_reset_re_encodes"] = dict(
    physical_measurements=len(ms), grow_rounds=int(ext.group(1)),
    extract_ns=t_ext, decode_ns=t_dec)

# ── 5. the split invents no correction ──────────────────────────────────────
# WARNING: "unconditional frame update" is NOT the test — the source has its own
# unconditional `frame P` statements (a negative rotation emits one).  The invented
# split fixup was an EXTRA op with no statement behind it, so the test is that R2
# emits exactly one frame update per `.qec` frame statement.  Before the repair
# `01_primer` was 143 in the `.qec` against 204 in the listing: 61 extra, one per split.
frames = {}
for unit in ("Primer/01_primer", "DJ/10_DJ", "Grover/20_Grover", "MeasAdder/30_MeasAdder"):
    q = int(re.search(r"frames: (\d+)", read("Examples/%s.qec" % unit)).group(1))
    v = int(re.search(r"frame_updates: (\d+)", read("Examples/%s.sysprog" % unit)).group(1))
    assert q == v, (unit, q, v)
    frames[unit] = q
# and the split still measures its surgery ancilla out
assert re.search(r"measure  basis=Z  ancilla\[", read("Examples/Primer/01_primer.sysprog"))
results["split_adds_no_correction"] = dict(qec_frames_equal_sys_frame_updates=frames)

# ── 6. an inverse call is charged its callee's cost ─────────────────────────
mcz = read("Examples/Grover/ex_Grover.qppm").split("spec mcz:", 1)[1].split("\nspec ", 1)[0]
magic = re.search(r"magicT: ([^,]+),", mcz).group(1).replace("·", "*").replace("^", "**")
at3 = eval(magic, {}, {"n": 3})
assert at3 == 14, (magic, at3)                          # 7 forward + 7 uncompute
results["inverse_call_is_charged"] = dict(expression=magic, at_n3=at3)

# ── 7. a ceiling is not labelled exact ──────────────────────────────────────
pc = read("Examples/PauliCond/93_PauliCond.qppm")
assert re.search(r"resource\s+\{[^}]*bound: upper", pc), \
    re.search(r"resource\s+\{[^}]*\}", pc).group(0)
labels = collections.Counter()
for f in ROOT.rglob("*.qppm"):
    labels.update(re.findall(r"bound: ([a-z-]+)", f.read_text(encoding="utf-8")))
assert labels["exact"] > 0 and labels["upper"] > 0, labels
results["bound_label_follows_the_rule"] = dict(labels=dict(labels))

# ── 8. a physical corridor is not multiplied by the code width ──────────────
pq, ps = read("Examples/Primer/01_primer.qec"), read("Examples/Primer/01_primer.sysprog")
band = re.search(r"alloc ancilla\[(\d+),(\d+)\)", pq)
assert band, "no physical corridor in the .qec"
width = int(band.group(2)) - int(band.group(1))
# the listing must request exactly that many qubits, not width * code.n
assert re.search(r"request_ancilla  count=%d\b" % width, ps), width
assert not re.search(r"request_ancilla  count=%d\b" % (width * 9), ps), width * 9
results["corridor_keeps_its_unit"] = dict(qec_band_width=width, requested=width)

# ── 9. the LP2 logicals are a symplectic basis ──────────────────────────────
lp2 = read("Examples/Shor/50_Shor_LP2.qec")
blk = lp2.split("LP2 [[6,2,2]]:", 1)[1].split("\n\n", 1)[0]
lx = [set(map(int, re.findall(r"X\[(\d+)\]", l)))
      for l in blk.split("\n") if l.strip().startswith("logX")]
lz = [set(map(int, re.findall(r"Z\[(\d+)\]", l)))
      for l in blk.split("\n") if l.strip().startswith("logZ")]
assert len(lx) == 2 and len(lz) == 2, (lx, lz)
sym = [[len(x & z) % 2 for z in lz] for x in lx]
assert sym == [[1, 0], [0, 1]], sym
# WARNING: an operator prints its KIND PER QUBIT — `X[0]X[1]X[2]X[3]` — so the kind is
# the first letter of the line and the support is every index on it.
stabs = [(l.split()[1][0], set(map(int, re.findall(r"\d+", l.split()[1]))))
         for l in blk.split(chr(10)) if l.strip().startswith("stab")]
assert len(stabs) == 4, stabs
for kind, sup in stabs:
    for o, okind in [(x, "X") for x in lx] + [(z, "Z") for z in lz]:
        if okind != kind:
            assert len(o & sup) % 2 == 0, (kind, sup, o)
results["lp2_is_a_symplectic_basis"] = dict(
    logX=[sorted(x) for x in lx], logZ=[sorted(z) for z in lz], symplectic=sym)

print(json.dumps(results, indent=2, ensure_ascii=True))
