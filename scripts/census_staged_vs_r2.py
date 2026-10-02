"""Work census of staged listings against R2's, at the witness and at swept parameter points.

Two checks per listing and point, on the Python VM's expansion (every executed operation):
  * self-consistency: every syndrome bit a measurement writes is read by exactly one decode, and a
    decode reads only written bits (an undecoded syndrome is omitted work);
  * differential: the staged and the R2 listing of the same `.qec` execute the same number of
    measurements, decodes, decoded bits, magic requests and frame updates.
The two compilers share no lowering code, so a trip dropped by either shows as a difference.

usage: python scripts/census_staged_vs_r2.py [filter] [--points]
  env SYSC_OUT: the directory of staged listings written by scripts/check_staged_corpus.py
"""
import os, pathlib, sys
from collections import Counter

ROOT = pathlib.Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT)); sys.path.insert(0, str(ROOT / "scripts"))
from ftq_vm.sysprog import VMError, parse_source, expand
from program_sources import iter_programs
from sweep_staged_witness import CASES

OUT = ROOT / os.environ.get("SYSC_OUT", "compiler/_scratch/staged_corpus")
EX = ROOT / "FormalRV/Examples"
LIMIT = int(os.environ.get("CENSUS_MAX_OPS", "300000"))


def census(path, point):
    source = parse_source(str(path))
    if point is not None:
        source.witness = {**source.witness, **point}
    result = expand(source, LIMIT)
    ops = result[0] if isinstance(result, tuple) else result
    count = Counter(o.kind for o in ops)
    written, decoded, problems = Counter(), Counter(), []
    for o in ops:
        if o.kind == "measure":
            written.update(w for w in o.writes if w[0] == "syndrome")
        elif o.kind == "decode_syndrome":
            decoded.update(r for r in o.reads if r[0] == "syndrome")
    twice = [b for b, k in written.items() if k > 1]
    undecoded = [b for b in written if b not in decoded]
    unwritten = [b for b in decoded if b not in written]
    redecoded = [b for b, k in decoded.items() if k > 1]
    for label, bits in (("syndrome bits written twice", twice), ("measured but never decoded", undecoded),
                        ("decoded but never written", unwritten), ("decoded more than once", redecoded)):
        if bits:
            problems.append(f"{len(bits)} {label} (first {sorted(bits)[0]})")
    work = {"measure": count["measure"], "syndrome bits": len(written), "decodes": count["decode_syndrome"],
            "decoded bits": sum(len(o.reads) for o in ops if o.kind == "decode_syndrome"),
            "magic": count["request_magic"], "frames": count["pauli_frame_update"]}
    return work, problems


want = next((a for a in sys.argv[1:] if not a.startswith("--")), "")
bad = seen = 0
for qec in iter_programs(EX, "*.qec"):
    rel = qec.relative_to(EX)
    name = str(rel.with_suffix("")).replace("\\", "/")
    r2 = qec.with_suffix(".sysprog")
    staged = OUT / (str(rel).replace("\\", "_").replace("/", "_")[:-4] + ".sysprog")
    if want not in name or not staged.exists():
        continue
    points = [None] + (CASES[name][0] if "--points" in sys.argv and name in CASES else [])
    for point in points:
        seen += 1
        where = "witness" if point is None else ", ".join(f"{k}={v}" for k, v in point.items())
        try:
            ours, mine = census(staged, point)
        except (VMError, SystemExit) as e:
            print(f"{name} @ {where}: staged listing not expanded ({str(e)[:120]})"); continue
        notes = [f"staged: {p}" for p in mine]
        if r2.exists():
            try:
                theirs, other = census(r2, point)
                notes += [f"R2: {p}" for p in other]
                notes += [f"{k}: staged {ours[k]}, R2 {theirs[k]}" for k in ours if ours[k] != theirs[k]]
            except (VMError, SystemExit) as e:
                notes.append(f"R2 listing not expanded ({str(e)[:120]})")
        if notes:
            bad += 1
            print(f"{name} @ {where}")
            for n in notes:
                print("    " + n)
print(f"{seen} listing points, {bad} with differences")
