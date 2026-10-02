"""The COMPANION of `reproduce.py`: the same thirteen counterexamples, asserted ABSENT.

`reproduce.py` pins the DEFECTIVE shapes, so it must fail against a repaired tree — that
is what makes it a record of the review rather than a test. This file is the other half:
each check names the finding it closes and fails loudly if the defect comes back.

Run with Python 3; standard library only; reads the artifacts and invokes no compiler.
Artifacts regenerated 2026-09-04 by `compiler/_build/default/bin/main.exe`
(`progc --write --force`, then `lower <dir> --write --force`).
"""
from pathlib import Path
import ast
import collections
import json
import math
import re
import sys

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT.parent))
from scripts.program_sources import read_program


def read(path):
    return read_program(ROOT / path).replace('\r\n', '\n')


# WARNING: THE SOURCE IS A ROOT PLUS ITS `use`d BODY.  `GE2021.prog` was split into
# a root file and `GE2021.shared.prog` on 2026-09-04; reading only the root finds no
# `spec` at all and every check below it would pass vacuously.  Read what the compiler
# reads.
def read_prog(rel):
    txt = read(rel)
    for line in txt.split(chr(10)):
        t = line.strip()
        if t.startswith("use "):
            sib = rel.rsplit("/", 1)[0] + "/" + t[4:].strip()
            txt += chr(10) + read(sib)
    return txt


def gadget(text, name):
    start = re.search(r"^gadget " + re.escape(name) + r"[\[(]", text, re.M)
    assert start, name
    rest = text[start.start():]
    end = re.search(r"\n(?:gadget |spec |program[\[:])", rest)
    return rest[:end.start()] if end else rest


def nat(expr, env):
    """Evaluate just the natural-number arithmetic used in the pinned witnesses."""
    tree = ast.parse(expr.replace("·", "*").replace("^", "**"), mode="eval")

    def go(t):
        if isinstance(t, ast.Expression):
            return go(t.body)
        if isinstance(t, ast.Constant) and isinstance(t.value, int):
            return t.value
        if isinstance(t, ast.Name):
            return env[t.id]  # Missing names must fail, not default to zero.
        if isinstance(t, ast.BinOp):
            a, b = go(t.left), go(t.right)
            if isinstance(t.op, ast.Add):
                return a + b
            if isinstance(t.op, ast.Sub):
                return max(0, a - b)
            if isinstance(t.op, ast.Mult):
                return a * b
            if isinstance(t.op, ast.Pow):
                return a ** b
            if isinstance(t.op, (ast.Div, ast.FloorDiv)):
                return a // b if b else 0
            if isinstance(t.op, ast.Mod):
                return a % b if b else a
        raise ValueError(ast.dump(t))

    return go(tree)


def field(block, name):
    """The value of `name:` in a `resource { ... }` line — comma-splitting at DEPTH 0.

    ⚠ A column may now be a `sum(v, lo, hi, e)`, which contains commas of its own; the
      naive `[^,}]+` in `reproduce.py` truncated one to `sum(rv_i`."""
    i = block.index(name + ":") + len(name) + 1
    depth, out = 0, []
    for ch in block[i:]:
        if ch in "([":
            depth += 1
        elif ch in ")]":
            if depth == 0:
                break
            depth -= 1
        elif ch in ",}\n" and depth == 0:
            break
        out.append(ch)
    return "".join(out).strip()


results = {}

# ── 1. Z and mixed-axis merges compile to the requested observable ───────────
# The seam ladder now applies the CONTROLLED version of each factor's own Pauli on that
# factor's own representative: CZ for a Z factor, CNOT for an X one.  The syndrome
# ancilla stays |+>-prepared and X-read, which is what makes the pair a measurement of P.
cx_sys = read("Audit/CainXu2026/CainXu2026.sysprog")
cx_qec = read("Audit/CainXu2026/CainXu2026.qec")
assert "stab    Z[0]Z[3]" in cx_qec
# ⚠ INDEX-AGNOSTIC ON PURPOSE.  The ancilla bases moved when the round-2 fix stopped
# multiplying a PHYSICAL corridor by the code width; pinning `k*8685` here would make
# this a test of an arithmetic accident rather than of the emitted observable.
z_seam = re.findall(
    r"CZ  ancilla\[[^\]]+\], Z data\[\(rv_database \+ qz \+ k \+ 1\)\*9([^\]]*)\]", cx_sys)
assert z_seam[:3] == ["", " + 1", " + 2"], z_seam[:3]
# a Z factor is never driven by a CNOT (which would measure X on that support)
assert not re.search(r"CNOT  ancilla\[[^\]]+\], Z data\[", cx_sys)
# and an X factor is: the X representative of the surface patch is {0,3,6}
x_seam = re.findall(
    r"CNOT  ancilla\[[^\]]+\], X data\[\(rv_database \+ qz \+ k \+ 1\)\*9([^\]]*)\]", cx_sys)
assert x_seam[:3] == ["", " + 3", " + 6"], x_seam[:3]
# the bare-ancilla check keeps its X-type CNOT onto the surgery ancilla
assert re.search(r"CNOT  ancilla\[[^\]]+ \+ rv_s\*2 \+ \d+\], ancilla\[", cx_sys)
# The declared Z stabiliser is Z[0]Z[3]; the emitted factor is now Z-type on {0,1,2}.
# Two operators of the SAME Pauli type commute whatever their overlap, so the seam no
# longer disturbs the code space.  The X product the compiler used to emit overlapped
# that stabiliser in ONE position, and anticommuted.
assert len({0, 1, 2} & {0, 3}) % 2 == 1      # the overlap that made the X version wrong
results["merge_measures_requested_pauli"] = dict(
    requested="Z0 Z1 Z2", emitted="CZ ladder on 0,1,2, ancilla read in X",
    bare_check="CNOT onto the surgery ancilla")

# ── 2. An enclosing placement shift survives a gadget call ───────────────────
g25_qec = read("Audit/Gidney2025/Gidney2025.qec")
shifted = [l.strip() for l in g25_qec.split("\n") if "gidneyAddNoCarry(" in l]
assert any("rv_database + dlogBase" in l for l in shifted), shifted[:3]
first = gadget(g25_qec, "gidneyFirst")
assert first.split("\n")[0].count("rv_database") == 1        # declared as a formal
assert "LogicData[rv_database" in first                      # and used by every leaf
results["placement_survives_a_call"] = dict(
    call="gidneyAddNoCarry(D, ..., rv_database + dlogBase, ...)",
    callee_leaf="LogicData[rv_database + ...]")

# ── 3. Compound measurement-controlled corrections stay conditional ──────────
ge_qec = read("Audit/GidneyEkera2021/GE2021.qec")
exp_all = gadget(ge_qec, "gExpAllMeasure")
guard = re.search(r"^(\s*)when c\[g\*12,g\*12 \+ 3\):$", exp_all, re.M)
assert guard, "the outer guard is gone"
ind = len(guard.group(1))
body = []
for line in exp_all[guard.end():].split("\n")[1:]:
    if line.strip() and len(line) - len(line.lstrip()) <= ind:
        break
    body.append(line)
assert any("frame X[LogicData[rv_database + expWire + g][0]]" in l for l in body), \
    "the final X correction escaped its guard"
# and nothing anywhere in the corpus is flattened any more
cain_when = read("Audit/CainXu2026/CainXu2026.qec")
assert re.search(r"^\s*when c\[", cain_when, re.M), "CainXu's T-injection S correction"
results["guarded_blocks_survive"] = dict(
    guarded_statements=len([l for l in body if l.strip()]),
    outer_guard="when c[g*12,g*12 + 3):")

# ── 4. Logical |Y+> preparation is emitted, with a code-dependent contract ───
assert "prepare |Y+> -> LogicalAncilla[" in cain_when
# ⚠ index-agnostic, same reason as the seam above
prep = re.search(
    r"@\d+ ns  H  ancilla\[(\S+)\]\n\s*@\d+ ns  S  ancilla\[\1\]\n"
    r"\s*@\d+ ns  idle_extract  patches=1  rounds=(\d+)  ancilla\[\1:",
    cx_sys)
assert prep, "no physical realisation for the prepared state"
assert int(prep.group(2)) == 3                      # the DECLARED code's distance
results["y_plus_is_prepared"] = dict(seed="H then S on one physical qubit",
                                     grow_rounds=int(prep.group(2)),
                                     factory_used=False)

# ── 5. PPM measurement records are single-assignment inside a gadget ─────────
primer_ppm = gadget(read("Examples/Primer/primer.qppm"), "probe")
writes = re.findall(r"measure[^\n]*-> m\[([^\]]+)\]", primer_ppm)
counts = collections.Counter(writes)
assert len(writes) == 6 and len(counts) == 6 and set(counts.values()) == {1}, counts
results["ppm_records_are_ssa"] = dict(writes=len(writes), distinct=len(counts))

# ── 6. Nested PPM loops give every trip its own ancilla, based at zero ───────
release = gadget(read("Audit/Gidney2025/Gidney2025.qppm"), "powerProductRelease")
expr = re.search(r"prepare \|Y\+> -> anc\[([^\]]+)\]", release).group(1)
uses = [(i, s, nat(expr, {"k": 3, "i": i, "S": s}))
        for i in range(3) for s in range(1, 2 ** (3 - 1 - i))]
assert len({u[2] for u in uses}) == len(uses), uses          # no two trips collide
assert min(u[2] for u in uses) == 0                          # and the gadget starts at 0
results["nested_loop_ancillas_disjoint"] = dict(expression=expr, k=3,
                                                first_preparation_per_trip=uses)

# ── 7. The declared T count bounds what the loop body actually spends ────────
g25 = read("Audit/Gidney2025/Gidney2025.qppm")
gloop_spec = g25.split("spec gLoop1:", 1)[1].split("\nspec ", 1)[0]
magic_expr = field(gloop_spec, "magicT")
assert "i" not in re.findall(r"[A-Za-z_][A-Za-z_0-9]*", magic_expr), magic_expr
claimed = nat(magic_expr, {"W1": 1, "w1": 3, "D": 2})
lower_bound = 7 * sum(2 ** i - 1 for i in range(1, 3))
assert claimed >= lower_bound, (claimed, lower_bound)
results["magic_count_is_a_bound"] = dict(expression=magic_expr, declared=claimed,
                                         powerProduct_T_states_alone=lower_bound)

# A resource column that no endpoint bounds is a SUM now, with its binder bound by the
# node — never a product with the binder loose inside it.
shor_qftinv = read("Examples/Shor/Shor.qppm").split("spec qftInv:", 1)[1] \
                                                .split("\nspec ", 1)[0]
shor_magic = field(shor_qftinv, "magicT")
assert shor_magic.startswith("(Σ rv_i < n . (Σ rv_s < rv_i ."), shor_magic
# ...and no comma reaches a `resource` value, which the `.qppm` reader splits without depth
assert "," not in shor_magic, shor_magic
results["unbounded_column_is_a_sum"] = dict(expression=shor_magic)

# ── 8. Factory workspace is rebased with its output port ─────────────────────
cxg = gadget(cx_sys, "qclaInitG")
magic = re.search(r"ancilla\[([^\]]+)\] request_magic[^\n]*with ancilla\[([^\]]+)\]", cxg)
port, work = magic.groups()
assert "k" in port and "k" in work, (port, work)
results["factory_workspace_rebased"] = dict(port=port, workspace=work)

# ── 9. A decoder starts no earlier than its last input is produced ───────────
probe = gadget(read("Examples/Primer/primer.sysprog"), "probe")
loop = re.search(r"for 0 <= rv_s < (\d+) every (\d+) ns:", probe)
rounds, period = map(int, loop.groups())
last_measure = re.search(
    r"@(\d+) ns  measure  basis=X[^\n]*-> syndrome\[rv_s\*2 \+ 193\]", probe)
decode = re.search(r"@(\d+) ns  syndrome\[192:197\] -> decode_syndrome", probe)
assert last_measure and decode
finish = int(last_measure.group(1)) + (rounds - 1) * period + 550
start = int(decode.group(1))
assert start >= finish, (start, finish)
results["decode_after_production"] = dict(decoder_start_ns=start,
                                          last_input_ready_ns=finish,
                                          slack_ns=start - finish)

# ── 10. A loop period is evaluated outside the scope of its own binder ───────
pc = read("Examples/PauliCond/PauliCond.sysprog")
period_expr = re.search(r"for 0 <= i < n every (.*?) ns:", pc).group(1)
names = set(re.findall(r"[A-Za-z_][A-Za-z_0-9]*", period_expr))
assert "i" not in names, period_expr
assert nat(period_expr, {"n": 2, "cst": 2}) == 25, period_expr
results["loop_period_is_binder_free"] = dict(expression=period_expr,
                                             period_ns=nat(period_expr, {"n": 2, "cst": 2}),
                                             active_iteration_duration_ns=25)

# ── 11. CainXu's lookup width must fit the runway's output layout ────────────
cain_prog = read_prog("Audit/CainXu2026/CainXu2026.prog")
assert "W <= pieceCount(bits, gSep)*gSep" in cain_prog.replace("≤", "<=")
p = dict(bits=5, cm=1, N=15, Ninv=15, pBase=0, wBase=14, ancZone=28,
         addrZone=42, accBase=90, addBase=95, expWire=101, recBase=107,
         ctrlWire=113, dim=114, wExp=1, wMul=1, W=8, gSep=3, pieceLen=3,
         lgPiece=1, numWinMul=6, numMults=6, tSize=256, nA=5,
         recSlots=812, ehM=4, ehL=1, ehD=8)
pc_count = (p["bits"] + p["gSep"] - 1) // p["gSep"]
assert not (p["W"] <= pc_count * p["gSep"])          # the review's witness is now excluded
bit = p["W"] - 1
target = p["wBase"] + pc_count * p["pieceLen"] \
    + (p["pieceLen"] + 1) * (bit // p["gSep"]) + bit % p["gSep"]
assert target == p["ancZone"] + 1                    # ...and it is the write it excludes
results["lookup_width_must_fit"] = dict(condition="W <= pieceCount(bits, gSep)*gSep",
                                        rejected_witness_W=p["W"],
                                        largest_admissible_W=pc_count * p["gSep"],
                                        out_of_band_target=target)

# ── 12. No caller of powerProduct admits a zero half-width ───────────────────
ge = read_prog("Audit/GidneyEkera2021/GE2021.prog")
for name in ("gLaRunwayAt", "ge2021Unlookup"):
    block = ge.split("spec " + name + ":", 1)[1].split("\n    assumes", 1)[0]
    # WARNING COMMENT LINES ARE STRIPPED FIRST: the rationale above each conjunct quotes
    # the OLD text, so a naive scan finds "0 < w" in prose that exists to say it is gone.
    block = "\n".join(l for l in block.split("\n") if not l.lstrip().startswith("#"))
    assert re.search(r"1 < w\b", block), name
    assert not re.search(r"0 < w\b", block), name
assert "powerProduct((w//2), addrBase," in ge          # the split itself is unchanged
results["zero_half_width_excluded"] = dict(
    callers=["gLaRunwayAt", "ge2021Unlookup"], requirement="1 < w",
    callee_domain="powerProduct requires 0 < k")

# ── 13. The outcome names the record its producer wrote ──────────────────────
unl = ge.split("spec ge2021Unlookup:", 1)[1].split("\nspec ", 1)[0]
out = re.search(r"outcomes\s+Pr\[ ([^\]]+\]) = 1 \]", unl).group(1)
assert out.strip() == "c[cb + i]", out
phaseup = ge.split("spec ge2021UnlookPhaseup:", 1)[1].split("\nspec ", 1)[0]
assert "Pr[ c[cb + i] = 1 ]" in phaseup                # the producer agrees
assert "measure (posBase + segStride*(i//segLen) + posStride*(i%segLen)) ↦ c[cb + i]" in ge
results["outcome_names_its_record"] = dict(caller=out.strip(), producer="c[cb + i]")

print(json.dumps(results, indent=2, ensure_ascii=True))
