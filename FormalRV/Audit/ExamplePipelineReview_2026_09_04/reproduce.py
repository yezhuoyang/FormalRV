"""Small, independent counterexamples for the September 4 example review.

Run with Python 3; standard library only. Reads the reviewed artifacts and does
not invoke a compiler, change an example, or claim end-to-end verification.
Assertions pin the relevant source shapes so changed examples need re-review.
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


results = {}

# Two different rotations write the same classical SSA names within one gadget.
primer_ppm = gadget(read("Examples/Primer/primer.qppm"), "probe")
writes = re.findall(r"measure[^\n]*-> m\[(\d+)\]", primer_ppm)
counts = collections.Counter(writes)
assert counts == {"0": 3, "1": 3}
results["ppm_record_reassignment"] = dict(writes=len(writes), distinct=len(counts), multiplicity=dict(counts))

# A dependent inner loop is priced at i=0, so the outer ancilla pitch becomes 0.
release = gadget(read("Audit/Gidney2025/Gidney2025.qppm"), "powerProductRelease")
expr = re.search(r"prepare \|Y\+> -> anc\[([^\]]+)\]", release).group(1)
uses = [(i, s, nat(expr, {"k": 3, "i": i, "S": s}))
        for i in range(3) for s in range(1, 2 ** (3 - 1 - i))]
assert (0, 1, 6) in uses and (1, 1, 6) in uses
results["ppm_ancilla_collision"] = dict(expression=expr, k=3, first_preparation_per_trip=uses)

# The primitive seam decoder starts before the final round produces its inputs.
probe = gadget(read("Examples/Primer/primer.sysprog"), "probe")
loop = re.search(r"for 0 <= rv_s < (\d+) every (\d+) ns:", probe)
rounds, period = map(int, loop.groups())
last_measure = re.search(r"@(\d+) ns  measure  basis=X[^\n]*-> syndrome\[rv_s\*2 \+ 169\]", probe)
decode = re.search(r"@(\d+) ns  syndrome\[168:173\] -> decode_syndrome", probe)
assert last_measure and decode
finish = int(last_measure.group(1)) + (rounds - 1) * period + 550
start = int(decode.group(1))
assert start == 4950 and finish == 13350 and start < finish
results["decode_before_production"] = dict(decoder_start_ns=start, last_input_ready_ns=finish, early_by_ns=finish-start)

# A loop period must be evaluated outside the scope of its own induction variable.
pc = read("Examples/PauliCond/PauliCond.sysprog")
period_expr = re.search(r"for 0 <= i < n every (.*?) ns:", pc).group(1)
assert "i" in period_expr
try:
    nat(period_expr, {"n": 2, "cst": 2})
except KeyError as e:
    missing = e.args[0]
else:
    raise AssertionError("Loop period no longer has the reviewed scope error")
results["loop_period_scope"] = dict(expression=period_expr, missing=missing,
    zero_default_period_ns=nat(period_expr, {"n": 2, "cst": 2, "i": 0}),
    actual_active_iteration_duration_ns=25)

# The magic port is rebased by the loop, but its newly allocated factory work is not.
cx = gadget(read("Audit/CainXu2026/CainXu2026.sysprog"), "qclaInitG")
magic = re.search(r"ancilla\[([^\]]+)\] request_magic[^\n]*with ancilla\[([^\]]+)\]", cx)
port, work = magic.groups()
assert "k" in port and "k" not in work
work_lo, work_hi = [nat(e, {}) for e in work.split(":")]
assert (work_lo, work_hi) == (227, 1045)
results["factory_workspace_reuse"] = dict(port=port, workspace=work,
    repeated_indices_at_k0_and_k1=work_hi-work_lo+1)

# The emitted Z seam instead measures physical X on the Z representative's support.
qec = read("Audit/CainXu2026/CainXu2026.qec")
assert "stab    Z[0]Z[3]" in qec
assert "merge Z[LogicData[qz + k + 1][0]] Z[LogicalAncilla[k*21][0]]" in qec
assert "CNOT  ancilla[k*8685 + rv_s*2 + 55], data[(qz + k + 1)*9]" in cx
assert "measure  basis=X  ancilla[k*8685 + rv_s*2 + 55]" in cx
wrong_x_support = {0, 1, 2}
z_stabilizer = {0, 3}
assert len(wrong_x_support & z_stabilizer) % 2 == 1
results["merge_wrong_pauli"] = dict(requested="Z0 Z1 Z2", emitted="X0 X1 X2",
    anticommutes_with_declared_stabilizer="Z0 Z3")

# The printed magic count captures powerProduct's loop binder as the prime index.
g25 = read("Audit/Gidney2025/Gidney2025.qppm")
gloop_spec = g25.split("spec gLoop1:", 1)[1].split("\nspec ", 1)[0]
magic_expr = re.search(r"magicT:\s*([^,}\n]+)", gloop_spec).group(1)
claimed = nat(magic_expr, {"W1": 1, "w1": 3, "i": 0, "D": 2})
lower_bound = 7 * sum(2**i - 1 for i in range(1, 3))
assert claimed == 14 and lower_bound == 28
results["magic_count_undercount"] = dict(expression=magic_expr, declared=claimed,
    powerProduct_T_states_alone=lower_bound)

# Source-only w=1 witness. T=Tbar=0 removes all table-controlled phase corrections.
ge = read("Audit/GidneyEkera2021/GE2021.prog")
assert "powerProduct((w//2), addrBase," in ge
assert "CX(addrBase, ppBase + 1)" in gadget(ge, "powerProduct")
assert "0 < W  ∧  0 < w" in ge.split("spec ge2021Unlookup:", 1)[1]


def x(state, q):
    return {b ^ (1 << q): a for b, a in state.items()}


def cx_gate(state, ctl, tgt):
    return {b ^ ((1 << tgt) if (b >> ctl) & 1 else 0): a for b, a in state.items()}


def h(state, q):
    out = collections.defaultdict(complex)
    for b, a in state.items():
        bit = (b >> q) & 1
        out[b & ~(1 << q)] += a / math.sqrt(2)
        out[b | (1 << q)] += (-1 if bit else 1) * a / math.sqrt(2)
    return dict(out)


state = {1: 1.0}  # q0=1, other five wires zero.
state = cx_gate(x(state, 1), 0, 2)  # powerProduct(0,0,1): erroneous extra CNOT.
state = cx_gate(x(state, 2), 0, 3)  # powerProduct(1,0,2).
state = h(state, 4)
branches = []
for outcome in (0, 1):
    branch = {b: a for b, a in state.items() if ((b >> 4) & 1) == outcome}
    if outcome:
        branch = x(x(branch, 5), 4)  # measurement record and conditional reset.
    branch = x(branch, 1)  # powerProductRelease(0,...).
    branch = x(cx_gate(branch, 0, 3), 2)  # powerProductRelease(1,...).
    branches.append(branch)
dirty = sum(abs(a)**2 for b in branches for k, a in b.items() if (k >> 2) & 1)
assert abs(dirty-1) < 1e-12
results["ge2021_w1_dirty_workspace"] = dict(dirty_q2_probability=round(dirty, 12),
    final_basis_probabilities={str(k): round(abs(a)**2, 12) for b in branches for k, a in b.items()})

# CainXu: evaluate all numerical top-level requires clauses, including cxLayout.
# These are explicit arithmetic witnesses, not a replacement for the source parser.
cain_prog = read("Audit/CainXu2026/CainXu2026.prog")
assert "tSize = 2^W  ∧  0 < W" in cain_prog
assert "runBase + ((bits + gSep - 1)//gSep)*pieceLen, 1, gSep, pieceLen + 1" in cain_prog
p = dict(bits=5, cm=1, N=15, Ninv=15, pBase=0, wBase=14, ancZone=28,
         addrZone=42, accBase=90, addBase=95, expWire=101, recBase=107,
         ctrlWire=113, dim=114, wExp=1, wMul=1, W=8, gSep=3, pieceLen=3,
         lgPiece=1, numWinMul=6, numMults=6, tSize=256, nA=5,
         recSlots=812, ehM=4, ehL=1, ehD=8)
v = lambda s: p[s]
pc = (v("bits")+v("gSep")-1)//v("gSep")
rw = pc*(2*v("pieceLen")+1)
w = v("wExp")+v("wMul")
zs = 2*w + 2**(w//2) + 2**(w-w//2)
toff_pp = lambda k: max(0, 2**k-k-1)
mlc = 2*v("numMults")*v("numWinMul")*(2**w-1+v("W")+toff_pp(w//2)+toff_pp(w-w//2))
root_hi = (v("ehD")+math.isqrt(v("ehD")**2-4*v("N")))//2
root_lo = (v("ehD")-math.isqrt(v("ehD")**2-4*v("N")))//2
preconditions = [
    *(v(k)>0 for k in ("wExp", "wMul", "numMults", "numWinMul", "nA")),
    v("nA")%v("wExp")==0, 0<v("cm")<=v("bits"),
    0<v("gSep"), 2<v("pieceLen"), v("gSep")<=v("pieceLen"),
    2**v("lgPiece")<=v("pieceLen")<2*2**v("lgPiece"),
    v("N")%2==1, v("N")<2**v("bits"),
    v("N")*v("Ninv")%2**v("bits")==1, v("Ninv")<2**v("bits"),
    v("tSize")==2**v("W"), 0<v("W"),
    v("numWinMul")*v("wMul")>=pc*v("pieceLen"),
    v("numWinMul")==math.ceil(pc*v("pieceLen")/v("wMul")),
    v("recSlots")==mlc+v("numMults")*v("wExp")+rw,
    2<=v("ehM"), v("ehD")<2**v("ehM"), v("nA")==v("ehL")+v("ehM"),
    v("numMults")*v("wExp")-v("nA")==v("ehL"),
    4*v("N")<=v("ehD")**2,
    root_hi**2+v("N")==v("ehD")*root_hi,
    root_lo**2+v("N")==v("ehD")*root_lo, 1<root_lo,
    v("pBase")+rw<=v("wBase"), v("wBase")+rw<=v("ancZone"),
    v("ancZone")+rw<=v("addrZone"),
    v("addrZone")+v("numWinMul")*zs<=v("accBase"),
    v("accBase")+v("bits")<=v("addBase"),
    v("addBase")+v("bits")+1<=v("expWire"),
    v("expWire")+v("numMults")*v("wExp")<=v("recBase"),
    v("recBase")+v("numMults")*v("wExp")<=v("ctrlWire"),
    v("ctrlWire")<v("dim"),
]
assert all(preconditions)
j = 0
bit = v("W")-1-j
target = v("wBase")+pc*v("pieceLen")+(v("pieceLen")+1)*(bit//v("gSep"))+bit%v("gSep")
assert target == v("ancZone")+1 == 29 and target >= v("wBase")+rw
results["cainxu_lookup_out_of_band"] = dict(parameters=p, checked_predicates=len(preconditions),
    all_preconditions=True, register_half_open=[v("wBase"), v("wBase")+rw],
    emitted_target=target, aliases="ancZone+1")

print(json.dumps(results, indent=2, ensure_ascii=True))
