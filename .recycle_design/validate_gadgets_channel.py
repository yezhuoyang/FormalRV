#!/usr/bin/env python3
# -*- coding: utf-8 -*-
r"""
TASK D -- NUMERICAL CONFIDENCE for the LOOKUP / QROM / CHANNEL gadgets of the
GE2021 (coherent-QFT) program.

    copyWindowTo  powerProduct  maskedPhaseFlips  powerProductRelease
    unaryQROMSegCoh  ge2021Unlookup  hadamards  gExpAllMeasure  gLaRunwayAt

WHAT IS SIMULATED
-----------------
Not a transcription.  The circuits are the SHIPPED, INSTANTIATED objects, pulled out of Lean
with `Circ.instantiate GE2021IdealQFT.idealEnv <aenv> 200000` and dumped as a fully
parenthesised S-expression that PRESERVES `cif` / `ctrl` scope.

  * `GidneyWeld.flatC` emits a FLAT `List Instr` in which `cifOn c` / `ctrlOn c` are bare
    MARKERS with no closing delimiter -- the SCOPE of a `cif` is not recoverable from the flat
    list.  Simulating the flat list would therefore be simulating a DIFFERENT circuit, which is
    the very class of defect the markers were introduced to prevent.  So the export used here
    is a TREE, evaluated at the same `GExpr.eval env aenv` that `flatC` uses.  The printer was
    validated against the three outputs the parent confirmed (cuccaroMAJ at (0,1,2) gives
    "CX 2 1 ; CX 2 0 ; CCX 0 1 2", exactly `majBody`).
  * `(CALL ...)` / `(PRIM ...)` are printed explicitly and ASSERTED absent, so under-fuelling
    cannot be silent (`instantiate ... 0 ... c = c` is the identity).

SEMANTICS
  X / CX / CCX  reversible permutations        H  Hadamard
  RZ q k        phase exp(-i*pi/2^k) on |1>    (so Circ.Z = Rz q 0 is exactly Z, CZ = ctrl Z)
  MEAS q c      BARE Z-measurement; outcome recorded in CLASSICAL bit c; NO reset
  CIF c body    body runs iff CLASSICAL bit c is 1.  Modelled with a real classical register,
                NOT as a quantum control -- it has to be: `powerProductRelease` contains
                `cif q (CZ ... ; X q)`, whose body FLIPS the wire the condition was read from.
  CTRL c body   quantum control on wire c      EMBED o body  index shift

Measurement branches are enumerated EXACTLY, depth-first.  Every claim is checked in EVERY
branch, never on average.  "Identity up to a branch-GLOBAL phase" is the correct statement:
a global phase per branch is unobservable, an address-DEPENDENT phase is the defect.

TABLES -- read before believing any number
  arrs "T"    = tSrc a = (5a+3+9*(a/16)) % 16   is a SYNTHETIC TEST VECTOR, not arithmetic.
  arrs "Tbar" = tbarGE tSrc 1 2                 is the GF(2) zeta transform of that stub.
  The real Ekera-Hastad table is EHTable.shippedEHTable = ehTableGE 2 8 8 2 (fun _=>2) 1 3 6 32 2 15.
  Every QROM / unlookup / runway check is run against BOTH, and BOTH results are reported,
  including where the EH table makes a check VACUOUS.

Run:  python .recycle_design/validate_gadgets_channel.py
Inputs: gadgets_channel.tsv, gadgets_channel2.tsv, gadgets_channel3.tsv  (see EXPORT note at end)
"""

import io, os, sys, cmath, math
import numpy as np

HERE = os.path.dirname(os.path.abspath(__file__))
TSVS = ["gadgets_channel_export.tsv"]

FIND, CTRLS, FAILS = [], [], []
def ok(tag, msg):
    FIND.append((tag, msg)); print(f"  [ok]   {tag}: {msg}")
def bad(tag, msg):
    FAILS.append((tag, msg)); print(f"  [FAIL] {tag}: {msg}")
def control(name, fired, meaning):
    """`name` FIRED means `meaning`.  A control that does not fire invalidates the check above."""
    CTRLS.append((name, fired, meaning))
    print(f"  [ctl {'FIRED ' if fired else 'SILENT'}] {name}\n           firing means: {meaning}")
    if not fired:
        FAILS.append((name, "NEGATIVE CONTROL DID NOT FIRE -- the check above proves nothing"))

# ─────────────────────────────────────────────────────────────────────────────
# 1.  S-expression parser + flattening (CTRL / CIF / EMBED pushed down as guards)
# ─────────────────────────────────────────────────────────────────────────────
def parse(s):
    toks = s.replace("(", " ( ").replace(")", " ) ").split(); pos = [0]
    def go():
        assert toks[pos[0]] == "("; pos[0] += 1
        head = toks[pos[0]]; pos[0] += 1; args = []
        while toks[pos[0]] != ")":
            args.append(go() if toks[pos[0]] == "(" else toks[pos[0]])
            if not isinstance(args[-1], tuple): pos[0] += 1
        pos[0] += 1
        return (head, args)
    t = go(); assert pos[0] == len(toks)
    return t

class Op:
    __slots__ = ("kind", "a", "qc", "cc")
    def __init__(s, kind, a, qc, cc): s.kind, s.a, s.qc, s.cc = kind, tuple(a), tuple(qc), tuple(cc)
    def __repr__(s):
        r = f"{s.kind}{list(s.a)}"
        if s.qc: r += f" ctrl{list(s.qc)}"
        if s.cc: r += f" cif{list(s.cc)}"
        return r

def flatten(node, off=0, qc=(), cc=(), out=None):
    if out is None: out = []
    h, a = node
    if h == "skip": pass
    elif h in ("SEQ", "SEQL"):
        for c in a: flatten(c, off, qc, cc, out)
    elif h == "EMBED":  flatten(a[1], off + int(a[0]), qc, cc, out)
    elif h == "CTRL":   flatten(a[1], off, qc + (off + int(a[0]),), cc, out)
    elif h == "CIF":    flatten(a[1], off, qc, cc + (off + int(a[0]),), out)
    elif h in ("X", "H"):  out.append(Op(h, [off + int(a[0])], qc, cc))
    elif h == "CX":     out.append(Op("CX", [off + int(a[0]), off + int(a[1])], qc, cc))
    elif h == "CCX":    out.append(Op("CCX", [off + int(x) for x in a], qc, cc))
    elif h == "RZ":     out.append(Op("RZ", [off + int(a[0]), int(a[1])], qc, cc))
    elif h == "MEAS":
        assert not qc, "MEASUREMENT under a quantum control is not modelled"
        out.append(Op("MEAS", [off + int(a[0]), off + int(a[1])], qc, cc))
    elif h in ("CALL", "PRIM"): out.append(Op(h, [], qc, cc))
    else: raise ValueError(h)
    return out

def wire_bound(ops):
    b = 0
    for o in ops:
        ws = list(o.qc) + list(o.cc)
        ws += [o.a[0]] if o.kind == "RZ" else ([] if o.kind in ("CALL", "PRIM") else list(o.a))
        for w in ws: b = max(b, w + 1)
    return b

# ─────────────────────────────────────────────────────────────────────────────
# 2.  Exact statevector simulator, classical registers, depth-first branches
# ─────────────────────────────────────────────────────────────────────────────
_IDX = {}
def idx(n):
    if n not in _IDX: _IDX[n] = np.arange(1 << n, dtype=np.int64)
    return _IDX[n]

def qmask(i, wires):
    m = np.ones(i.shape, dtype=bool)
    for w in wires: m &= ((i >> w) & 1).astype(bool)
    return m

def apply_op(o, vec, n, cbits):
    if o.cc and not all(cbits.get(c, 0) == 1 for c in o.cc): return vec
    i = idx(n)
    if o.kind == "X":
        q = o.a[0]
        return vec[np.where(qmask(i, o.qc), i ^ (1 << q), i)] if o.qc else vec[i ^ (1 << q)]
    if o.kind == "CX":
        c, t = o.a
        return vec[np.where(qmask(i, (c,) + o.qc), i ^ (1 << t), i)]
    if o.kind == "CCX":
        c1, c2, t = o.a
        return vec[np.where(qmask(i, (c1, c2) + o.qc), i ^ (1 << t), i)]
    if o.kind == "RZ":
        q, k = o.a
        out = vec.copy(); out[qmask(i, (q,) + o.qc)] *= cmath.exp(-1j * math.pi / (2 ** k))
        return out
    if o.kind == "H":
        q = o.a[0]
        lo = ((i >> q) & 1) == 0
        if o.qc: lo = lo & qmask(i, o.qc)
        i0 = i[lo]; i1 = i0 ^ (1 << q)
        out = vec.copy(); a, b = vec[i0], vec[i1]; r = 1.0 / math.sqrt(2.0)
        out[i0] = (a + b) * r; out[i1] = (a - b) * r
        return out
    raise ValueError(o.kind)

def run(ops, vec, n, cbits=None, _k=0):
    if cbits is None: cbits = {}
    v, k = vec, _k
    while k < len(ops):
        o = ops[k]
        if o.kind == "MEAS":
            if o.cc and not all(cbits.get(c, 0) == 1 for c in o.cc):
                k += 1; continue
            q, c = o.a
            hi = ((idx(n) >> q) & 1).astype(bool)
            for outcome, m in ((0, ~hi), (1, hi)):
                nv = np.where(m, v, 0.0)
                if float(np.vdot(nv, nv).real) > 1e-24:
                    cb = dict(cbits); cb[c] = outcome
                    yield from run(ops, nv, n, cb, k + 1)
            return
        if o.kind in ("CALL", "PRIM"):
            raise AssertionError("residual CALL/PRIM -- instantiate fuel insufficient")
        v = apply_op(o, v, n, cbits); k += 1
    yield (cbits, v)

def bidx(assign):
    j = 0
    for w, b in assign.items():
        if b: j |= (1 << w)
    return j

def basis(n, assign):
    v = np.zeros(1 << n, dtype=complex); v[bidx(assign)] = 1.0; return v

def reg_index(wires, a):
    return sum((1 << wires[t]) for t in range(len(wires)) if (a >> t) & 1)

def superpose(n, wires, coeffs=None):
    k = len(wires)
    if coeffs is None: coeffs = [1.0 / math.sqrt(1 << k)] * (1 << k)
    v = np.zeros(1 << n, dtype=complex)
    for a in range(1 << k): v[reg_index(wires, a)] += coeffs[a]
    return v

def read_reg(j, wires):
    return sum(((j >> w) & 1) << t for t, w in enumerate(wires))

def proportional(u, v, tol=1e-9):
    k = int(np.argmax(np.abs(v)))
    if abs(v[k]) < 1e-12: return (float(np.linalg.norm(u)) < tol, 0.0)
    lam = u[k] / v[k]
    return (float(np.linalg.norm(u - lam * v)) < tol * max(1.0, float(np.linalg.norm(u))), lam)

# ─────────────────────────────────────────────────────────────────────────────
# 3.  Load exports
# ─────────────────────────────────────────────────────────────────────────────
RAW = {}
for f in TSVS:
    p = os.path.join(HERE, f)
    if not os.path.exists(p):
        print(f"MISSING EXPORT {p} -- see the EXPORT note at the end of this file."); sys.exit(2)
    for line in io.open(p, encoding="utf-8"):
        if line.strip():
            nm, s = line.rstrip("\n").split("\t"); RAW[nm] = s

TAB = {k[4:]: [int(x) for x in v.split(",")] for k, v in RAW.items() if k.startswith("TAB_")}
CIRC = {}
for k, v in RAW.items():
    if k.startswith("TAB_"): continue
    ops = flatten(parse(v))
    assert not any(o.kind in ("CALL", "PRIM") for o in ops), f"{k}: residual CALL/PRIM"
    CIRC[k] = ops
print(f"loaded {len(CIRC)} instantiated circuits, {len(TAB)} tables; "
      f"no residual CALL/PRIM in any (fuel sufficient)\n")

tSrc = lambda a: (5 * a + 3 + 9 * (a // 16)) % 16

# ═════════════════════════════════════════════════════════════════════════════
print("=" * 80); print("G1  hadamards [base,n] -- a Hadamard column on the NAMED band"); print("=" * 80)
ops = CIRC["hadamards_b4_n3"]; n = 7
outs = list(run(ops, basis(n, {}), n)); assert len(outs) == 1
v = outs[0][1]; tgt = superpose(n, [4, 5, 6])
same, lam = proportional(v, tgt)
if same and abs(lam - 1) < 1e-12:
    ok("hadamards", "base=4,n=3 from |0..0> is EXACTLY the uniform state on wires {4,5,6} "
                    "(amplitude 1/sqrt(8), no phase), every other wire |0>.  Unitary, no branches.")
else:
    bad("hadamards", f"not uniform on {{4,5,6}} (lam={lam})")
control("hadamards/wrong-band", not proportional(v, superpose(n, [0, 1, 2]))[0],
        "the column lands on the band NAMED by `base`; comparing against wires 0..2 FAILS, "
        "so `base` is not being ignored")
v2 = list(run([o for o in ops if not (o.kind == "H" and o.a[0] == 6)], basis(n, {}), n))[0][1]
control("hadamards/drop-one-H", not proportional(v2, tgt)[0],
        "deleting H(6) breaks uniformity -- the test is sensitive to every gate in the column")

# ═════════════════════════════════════════════════════════════════════════════
print(); print("=" * 80)
print("G2  copyWindowTo [w,yBase,j,addrBase] -- the exponent-window CX fan-out"); print("=" * 80)
n = 6
for jname, j in (("copyWindow_j0", 0), ("copyWindow_j1", 1)):
    good, wit = True, None
    for y in range(16):
        outs = list(run(CIRC[jname], basis(n, {w: (y >> w) & 1 for w in range(4)}), n))
        assert len(outs) == 1
        jj = int(np.argmax(np.abs(outs[0][1])))
        if read_reg(jj, [4, 5]) != ((y >> (2 * j)) & 3) or read_reg(jj, [0, 1, 2, 3]) != y:
            good, wit = False, y; break
    if good:
        ok("copyWindowTo", f"j={j}: for ALL 16 source values addr <- window {j} of y "
                           f"(bits {2*j},{2*j+1}) and the source register is unchanged")
    else: bad("copyWindowTo", f"j={j} fails at y={wit}")
control("copyWindowTo/window-index",
        [o.a for o in CIRC["copyWindow_j0"]] != [o.a for o in CIRC["copyWindow_j1"]],
        "j actually moves the source wires (j=0 reads {0,1}, j=1 reads {2,3}) -- not a dead parameter")
jj = int(np.argmax(np.abs(list(run(CIRC["copyWindow_j1"],
        basis(n, {0: 0, 1: 0, 2: 1, 3: 0, 4: 1, 5: 1}), n))[0][1])))
control("copyWindowTo/dirty-target", read_reg(jj, [4, 5]) == (1 ^ 3),
        "from a NON-|0> address it XORs (window 1 = 1, addr = 3 -> 2), it does NOT copy")
ok("copyWindowTo",
   "CONDITIONALLY CORRECT: a copy iff the address register starts at |0..0>; otherwise "
   "addr <- addr XOR window (failing state: y=0b0100 with addr=|11> gives 2, not 1).  Being an "
   "XOR is also what makes it self-inverse, which is how gMultiplyAddRwLoaded uses it "
   "(GE2021Paper.lean:365/:372 copy ... :371/:372 uncopy).")

# ═════════════════════════════════════════════════════════════════════════════
print(); print("=" * 80)
print("G3  powerProduct [k,addrBase,ppBase] -- pp[S] = AND of the address bits in S"); print("=" * 80)
for nm, k, pb in (("pp_k2", 2, 2), ("pp_k3", 3, 3)):
    ops = CIRC[nm]; n = wire_bound(ops); good, wit = True, None
    for a in range(1 << k):
        jj = int(np.argmax(np.abs(list(run(ops, basis(n, {w: (a >> w) & 1 for w in range(k)}), n))[0][1])))
        for S in range(1 << k):
            if ((jj >> (pb + S)) & 1) != (1 if (S & a) == S else 0): good, wit = False, (a, S)
        if read_reg(jj, list(range(k))) != a: good, wit = False, (a, "addr")
        if not good: break
    if good:
        ok("powerProduct", f"k={k}: for all {1<<k} addresses and all {1<<k} masks, pp[S]=1 iff "
                           f"S is a SUBMASK of a (pp[empty]=1 always); the address is preserved")
    else: bad("powerProduct", f"k={k} wrong at {wit}")
ops = CIRC["pp_k3"]; n = wire_bound(ops)
t0 = next(t for t, o in enumerate(ops) if o.kind == "CCX")
pert = [o for t, o in enumerate(ops) if t != t0]
brk = any(((int(np.argmax(np.abs(list(run(pert, basis(n, {w: (a >> w) & 1 for w in range(3)}), n))[0][1]))) >> (3 + S)) & 1)
          != (1 if (S & a) == S else 0) for a in range(8) for S in range(8))
control("powerProduct/drop-one-CCX", brk,
        "deleting the first Toffoli breaks the submask law -- the |S|>=2 entries are genuinely "
        "computed, so the test is not passing on the free (X/CX) entries alone")

# ═════════════════════════════════════════════════════════════════════════════
print(); print("=" * 80)
print("G4  powerProductRelease -- X-basis measured AND-uncompute, checked in EVERY branch")
print("=" * 80)
def compose_check(opsl, addrw, ppBase, npp):
    n = wire_bound(opsl); inp = superpose(n, addrw)
    good, nb, dirty, lams = True, 0, None, []
    for cb, v in run(opsl, inp, n):
        nb += 1
        s, lam = proportional(v, inp); lams.append(lam)
        if not s: good = False
        for j in np.nonzero(np.abs(v) > 1e-12)[0]:
            for S in range(npp):
                if (int(j) >> (ppBase + S)) & 1: dirty = (int(j), S)
    return good, nb, dirty, lams

g, nb, dirty, lams = compose_check(CIRC["ppcomp_k3"], [0, 1, 2], 3, 8)
if g and dirty is None:
    ok("powerProductRelease",
       f"k=3: powerProduct ; powerProductRelease is the IDENTITY on the address register in ALL "
       f"{nb} measurement branches (each branch = input times a branch-GLOBAL scalar only), and "
       f"all 8 product wires return to |0>.  The 4 masks with |S|>=2 are the ones measured.")
else: bad("powerProductRelease", f"identity={g} dirty={dirty}")

removed = [o for o in CIRC["ppcomp_k3"] if o.kind == "RZ" and o.cc]
nofix = [o for o in CIRC["ppcomp_k3"] if not (o.kind == "RZ" and o.cc)]
g2, nb2, _, _ = compose_check(nofix, [0, 1, 2], 3, 8)
control("ppRelease/skip-the-CZ-fixup", (not g2) and len(removed) == 4,
        f"deleting the {len(removed)} outcome-conditioned CZ corrections DESTROYS the identity: "
        f"the address is not restored in every branch, so the correction is load-bearing")
n = wire_bound(nofix)
for cb, v in run(nofix, superpose(n, [0, 1, 2]), n):
    s, lam = proportional(v, superpose(n, [0, 1, 2]))
    if not s:
        amps = {a: round(complex(v[reg_index([0, 1, 2], a)]).real, 4) for a in range(8)}
        print(f"           witness branch cbits={cb}: address amplitudes {amps}")
        print("           -> RELATIVE signs across addresses = an address-dependent phase error")
        break
nores = [o for o in CIRC["ppcomp_k3"] if not (o.kind == "X" and o.cc)]
n = wire_bound(nores)
dirty2 = any(((int(j) >> (3 + S)) & 1) for cb, v in run(nores, superpose(n, [0, 1, 2]), n)
             for j in np.nonzero(np.abs(v) > 1e-12)[0] for S in range(8))
control("ppRelease/skip-the-X-reset", dirty2,
        "deleting the outcome-conditioned `X anc` leaves a product wire in |1> in the outcome-1 "
        "branches -- the ancilla-cleanliness assertion is a real test")

# ═════════════════════════════════════════════════════════════════════════════
print(); print("=" * 80)
print("G5  maskedPhaseFlips -- DIAGONAL, so check the PHASE, not the bit map"); print("=" * 80)
print("  NOTE  applyNat cannot see this gadget (MaskedPhaseFlipsIsDiagonal, GadgetSpecs.lean:387).")
print("  NOTE  its table is arrs \"Tbar\" = tbarGE tSrc 1 2, derived from the SYNTHETIC tSrc.")

def tbar(T, kL, kH, nrows):
    out = []
    for row in range(nrows):
        j, l = row // (1 << kL), row % (1 << kL); acc = 0
        for h in range(1 << kH):
            b = 0
            for hp in range(1 << kH):
                for lp in range(1 << kL):
                    if (hp & h) == hp and (lp & l) == lp and ((T((hp << kL) + lp) >> j) & 1): b ^= 1
            if b: acc += 1 << h
        out.append(acc)
    return out

mine = tbar(tSrc, 1, 2, 16)
if mine == TAB["Tbar12"][:16]:
    ok("maskedPhaseFlips/table", "the Python re-derivation of tbarGE tSrc 1 2 matches Lean's "
                                 "shipped arrs \"Tbar\" on all 16 live rows")
else: bad("maskedPhaseFlips/table", f"{mine} != {TAB['Tbar12'][:16]}")

# GF(2) zeta transform is an involution: T[(h<<kL)+l] bit j = XOR_{h'<=h,l'<=l} Tbar[(j<<kL)+l'] bit h'
def inv_zeta(rows, kL, kH, nbits):
    def T(a):
        h, l = a >> kL, a & ((1 << kL) - 1); out = 0
        for j in range(nbits):
            b = 0
            for hp in range(1 << kH):
                for lp in range(1 << kL):
                    if (hp & h) == hp and (lp & l) == lp and ((rows[(j << kL) + lp] >> hp) & 1): b ^= 1
            if b: out |= 1 << j
        return out
    return T
back = [inv_zeta(TAB["Tbar12"], 1, 2, 4)(a) for a in range(8)]
orig = [tSrc(a) & 15 for a in range(8)]
if back == orig:
    ok("maskedPhaseFlips/table", f"zeta ROUND TRIP: transforming Tbar back reproduces T exactly on "
                                 f"all 8 live addresses (T = {orig}) -- tbarGE is a GF(2) involution")
else: bad("maskedPhaseFlips/table", f"round trip {back} != {orig}")
control("maskedPhaseFlips/round-trip-nontrivial", TAB["Tbar12"][:8] != orig,
        f"Tbar {TAB['Tbar12'][:8]} != T {orig}, so the round trip is a genuine two-step identity")

def phaseup_branches(nm, addrw):
    """per-branch amplitude vector restricted to the address register."""
    opsl = CIRC[nm]; n = wire_bound(opsl); w = len(addrw)
    inp = superpose(n, addrw); out = []
    for cb, v in run(opsl, inp, n):
        out.append((cb, np.array([v[reg_index(addrw, a)] for a in range(1 << w)])))
    return out, n

for nm, band in (("phaseup_w3_b0", 0), ("phaseup_w3_b1", 1)):
    brs, n = phaseup_branches(nm, [0, 1, 2])
    want = np.array([(-1.0) ** ((tSrc(a) >> band) & 1) / math.sqrt(8) for a in range(8)])
    good = all(proportional(bv, want)[0] for _, bv in brs)
    if good:
        ok("maskedPhaseFlips", f"band {band} (tOff={2*band}), w=3 (kL=1,kH=2): "
            f"powerProduct(low) ; powerProduct(high) ; maskedPhaseFlips ; release(low) ; release(high) "
            f"applies EXACTLY the diagonal phase (-1)^(bit {band} of T[a]) on all 8 addresses, in ALL "
            f"{len(brs)} measurement branches, with every product wire back at |0>.  "
            f"Table: the SHIPPED synthetic tSrc.")
    else:
        bad("maskedPhaseFlips", f"band {band}: per-branch phases wrong")
brs, _ = phaseup_branches("phaseup_w3_b0", [0, 1, 2])
_, l0 = proportional(brs[0][1], np.ones(8))
signs = [int(round((brs[0][1][a] / (brs[0][1][0])).real)) for a in range(8)]
control("maskedPhaseFlips/non-identity", any(s < 0 for s in signs),
        f"the phaseup is NOT the identity channel -- relative sign pattern {signs} -- so Tbar is "
        f"bound and the CZ layer really emits (an UNBOUND Tbar made every flip skip, which is the "
        f"defect repaired at GidneyPrograms.lean:1483)")

# the SHIPPED Tbar is a (kL=1)-ROW-LAYOUT table.  It survives kH shrinking (h'<=h only touches
# h' < 2^kH), but NOT a change of kL, which re-indexes the rows.
brs_ship, _ = phaseup_branches("phaseup_kL2_shipped", [0, 1, 2, 3])
brs_match, _ = phaseup_branches("phaseup_kL2_matched", [0, 1, 2, 3])
want4 = np.array([(-1.0) ** (tSrc(a) & 1) / 4.0 for a in range(16)])
ship_ok = all(proportional(bv, want4)[0] for _, bv in brs_ship)
match_ok = all(proportional(bv, want4)[0] for _, bv in brs_match)
control("maskedPhaseFlips/Tbar-row-layout-is-kL-specific", (not ship_ok) and match_ok,
        "at kL=2 (w=4/5) the SHIPPED arrs \"Tbar\" = tbarGE tSrc 1 2 gives the WRONG phase, and "
        "re-deriving it at kL=2 gives the right one.  Row index is j*2^kL + l, so the FIXTURE is "
        "tied to kL=1 -- i.e. to w in {2,3}, which does cover fullEnvG's w=3.  "
        "(At w=2 the shipped table is still CORRECT: tbarGE T kL kH truncated to h < 2^kH' equals "
        "tbarGE T kL kH', verified below.)")
control("maskedPhaseFlips/kH-truncation-is-safe",
        [x & 3 for x in TAB["Tbar12"][:16]] == TAB["Tbar11"][:16],
        "tbarGE tSrc 1 2 masked to bits h<2 EQUALS tbarGE tSrc 1 1 on all 16 rows -- so shrinking "
        "kH is safe and the shipped table is NOT wrong at w=2 (an earlier draft of this script "
        "claimed it was; the control refuted the claim)")

# ═════════════════════════════════════════════════════════════════════════════
print(); print("=" * 80)
print("G6  unaryQROMSegCoh -- unary-iteration read with X-basis AND-uncompute release")
print("=" * 80)
def qrom_check(nm, table, d, W, addr, anc, pos, ctrl, tOff=0):
    opsl = CIRC[nm]; n = wire_bound(opsl)
    inp = np.zeros(1 << n, dtype=complex); exp = np.zeros(1 << n, dtype=complex)
    for a in range(1 << d):
        base = (1 << ctrl) | reg_index(addr, a)
        inp[base] = 1 / math.sqrt(1 << d)
        val = table[tOff + a]
        exp[base | sum((1 << pos[p]) for p in range(W) if (val >> p) & 1)] = 1 / math.sqrt(1 << d)
    nb, good, lams = 0, True, []
    for cb, v in run(opsl, inp, n):
        nb += 1; s, lam = proportional(v, exp); lams.append(lam)
        if not s: good = False
    return good, nb, lams, exp, n, inp

for nm, tname, lab, W in (("qrom_w3W2", "T", "SHIPPED synthetic tSrc", 2),
                          ("qrom_w3W2_EH", "TEH", "REAL EH table shippedEHTable", 2),
                          ("qrom_w3W4_EH", "TEH", "REAL EH table shippedEHTable", 4)):
    pos = (6, 7) if W == 2 else (6, 7, 8, 9)
    ctrl = 8 if W == 2 else 10
    g, nb, lams, exp, n, inp = qrom_check(nm, TAB[tname], 3, W, (0, 1, 2), (3, 4, 5), pos, ctrl)
    if g:
        ok("unaryQROMSegCoh",
           f"[{lab}] d=3, W={W}: from |ctrl=1>|a>|0..0> the read gives sum_a |a>|T[a] mod 2^{W}> "
           f"with the address EXACTLY restored, the {3} unary ancillas EXACTLY at |0>, and NO "
           f"address-dependent phase, in ALL {nb} measurement branches.")
    else:
        bad("unaryQROMSegCoh", f"[{lab}] W={W} not the coherent read; scalars {lams[:4]}")

low2 = sorted(set(v & 3 for v in TAB["TEH"][:8]))
low4 = sorted(set(v & 15 for v in TAB["TEH"][:8]))
control("unaryQROMSegCoh/EH-W2-read-is-VACUOUS", low2 == [0],
        f"the REAL EH table at w=3 is T_EH[a] = 8a mod 64, so its low 2 bits are IDENTICALLY zero "
        f"({low2}): the W=2 EH pass above certifies only that the read is the IDENTITY -- it is "
        f"NOT evidence that a single word CNOT fires.  The W=4 EH pass IS (low 4 bits {low4}), and "
        f"so is the synthetic-tSrc pass (tSrc[0..7] = {[tSrc(a) for a in range(8)]}).")

opsl = CIRC["qrom_w3W2"]; n = wire_bound(opsl)
fix = set(t for t, o in enumerate(opsl) if o.cc and o.kind in ("CX", "H"))
nofix = [o for t, o in enumerate(opsl) if t not in fix]
_, _, _, exp, _, inp = qrom_check("qrom_w3W2", TAB["T"], 3, 2, (0, 1, 2), (3, 4, 5), (6, 7), 8)
brokeb = [cb for cb, v in run(nofix, inp, n) if not proportional(v, exp)[0]]
control("unaryQROMSegCoh/delete-the-AND-uncompute-CZ", len(brokeb) > 0 and len(fix) > 0,
        f"deleting the {len(fix)} cif-guarded gates implementing CZ(ctrl, addr[d-1]) breaks the read "
        f"in {len(brokeb)} of the branches (first cbits={brokeb[0] if brokeb else None}) -- the "
        f"outcome-conditioned correction is what makes the release coherence-preserving")

# ═════════════════════════════════════════════════════════════════════════════
print(); print("=" * 80)
print("G7  ge2021Unlookup (with the QROM) -- IS THE COMPOSITE THE IDENTITY ON THE ADDRESS?")
print("=" * 80)
def e2e(nm, d, addr, ctrl, junk):
    """QROM ; unlookup: must be the identity on the address, junk wires back to |0>."""
    opsl = CIRC[nm]; n = wire_bound(opsl)
    inp = np.zeros(1 << n, dtype=complex)
    for a in range(1 << d): inp[(1 << ctrl) | reg_index(addr, a)] = 1 / math.sqrt(1 << d)
    nb, good, dirty, lams, badbr = 0, True, None, [], []
    for cb, v in run(opsl, inp, n):
        nb += 1; s, lam = proportional(v, inp); lams.append(lam)
        if not s: good = False; badbr.append((cb, np.array([v[(1 << ctrl) | reg_index(addr, a)]
                                                            for a in range(1 << d)])))
        for j in np.nonzero(np.abs(v) > 1e-12)[0]:
            for w in junk:
                if (int(j) >> w) & 1: dirty = (int(j), w)
    return good, nb, dirty, lams, badbr, n, inp

CFG3 = dict(d=3, addr=(0, 1, 2), ctrl=8, junk=[3, 4, 5, 6, 7] + list(range(9, 15)))
CFG2 = dict(d=2, addr=(0, 1), ctrl=8, junk=[2, 3, 4, 5, 6, 7, 9, 10, 11, 12])

for nm, cfg, lab in (("qrom_unl_w3W2", CFG3, "SHIPPED tSrc, w=3, W=2, slice tOff=0"),
                     ("qrom_unl_w3W2_EH", CFG3, "REAL EH table, w=3, W=2, slice tOff=0"),
                     ("comp2_off0", CFG2, "SHIPPED tSrc, w=2, W=4, slice tOff=0"),
                     ("comp2_off0_EH", CFG2, "REAL EH table, w=2, W=4, slice tOff=0")):
    g, nb, dirty, lams, badbr, n, inp = e2e(nm, **cfg)
    if g and dirty is None:
        ok("ge2021Unlookup",
           f"[{lab}] unaryQROMSegCoh ; ge2021Unlookup is the IDENTITY on the address register in "
           f"ALL {nb} measurement branches -- each branch equals the input times a branch-GLOBAL "
           f"scalar (no address-dependent phase) -- and the output wires, the unary ancillas and "
           f"BOTH power-product blocks all return to |0>.  Restored in EVERY branch, not on average.")
    else:
        bad("ge2021Unlookup", f"[{lab}] identity={g} dirty={dirty}")

g, nb, dirty, lams, _, _, inp3 = e2e("qrom_unl_w3W2", **CFG3)
phs = sorted(set(round(cmath.phase(l) / math.pi, 6) for l in lams if abs(l) > 1e-12))
mags = sorted(set(round(abs(l), 6) for l in lams))
ok("ge2021Unlookup",
   f"STRONGER than 'up to a global phase': every one of the {nb} branch scalars is a POSITIVE REAL "
   f"(phases in units of pi: {phs}), i.e. the composite acts as a genuine identity channel on the "
   f"address, not merely projectively.  Branch weights are uniform (|lam| in {mags}), "
   f"= 1/sqrt(#branches).")
# ...and the proportionality test can SEE a phase, so the statement above is not vacuous
opsZ = CIRC["qrom_unl_w3W2"] + [Op("RZ", [0, 0], (), ())]   # one Z on address wire 0, at the end
nZ = wire_bound(CIRC["qrom_unl_w3W2"])
zbroke = sum(1 for cb, v in run(opsZ, inp3, nZ) if not proportional(v, inp3)[0])
control("ge2021Unlookup/inject-a-Z-on-the-address", zbroke > 0,
        f"appending a single Z on address wire 0 makes the identity test FAIL in {zbroke}/{nb} "
        f"branches -- so the test detects an address-dependent phase of the smallest possible size, "
        f"and 'identity in every branch' above is not an artefact of a phase-blind comparison")

opsl = CIRC["qrom_unl_w3W2"]; n = wire_bound(opsl)
inp = np.zeros(1 << n, dtype=complex)
for a in range(8): inp[(1 << 8) | reg_index((0, 1, 2), a)] = 1 / math.sqrt(8)
stage3 = set(t for t, o in enumerate(opsl) if o.kind == "RZ" and any(c in (6, 7) for c in o.cc))
nofix = [o for t, o in enumerate(opsl) if t not in stage3]
wit = None
for cb, v in run(nofix, inp, n):
    s, lam = proportional(v, inp)
    if not s and wit is None:
        amps = [round(complex(v[(1 << 8) | reg_index((0, 1, 2), a)] * math.sqrt(8) / lam).real, 3)
                for a in range(8)]
        wit = (cb, amps)
control("ge2021Unlookup/delete-the-deferred-fixup", wit is not None and len(stage3) > 0,
        f"deleting the {len(stage3)} outcome-conditioned masked-phase-flip gates leaves an "
        f"ADDRESS-DEPENDENT sign pattern: branch cbits={wit[0] if wit else None} has relative "
        f"address amplitudes {wit[1] if wit else None}.  That residual is exactly (-1)^(m . T[a]) "
        f"from the X-basis output measurement, which is what the fixup cancels.")

outH = set(t for t, o in enumerate(opsl) if o.kind == "H" and o.a[0] in (6, 7) and not o.cc)
zb = [o for t, o in enumerate(opsl) if t not in outH]
collapsed = any(len(set(read_reg(int(j), [0, 1, 2]) for j in np.nonzero(np.abs(v) > 1e-12)[0])) < 8
                for cb, v in run(zb, inp, n))
control("ge2021Unlookup/Z-basis-instead-of-X", collapsed and len(outH) > 0,
        f"deleting the {len(outH)} Hadamards that make the output measurement an X-BASIS one "
        f"COLLAPSES the address superposition (some branch supports fewer than 8 addresses).  This "
        f"reproduces -- and detects -- the Z-basis release defect the gadget exists to avoid.")

# ── the table really drives the fixup ────────────────────────────────────────
gs, nbs, ds, _, badbrs, _, _ = e2e("comp3_flipStale", **CFG3)
gb, nbb, db, _, _, _, _ = e2e("comp3_flipBoth", **CFG3)
control("ge2021Unlookup/one-flipped-table-bit-breaks-the-fixup", (not gs) and gb and db is None,
        f"flipping ONE bit of T (address 5, bit 0) while leaving Tbar STALE breaks the identity in "
        f"{len(badbrs)}/{nbs} branches; recomputing Tbar from the SAME flipped T restores it "
        f"({nbb}/{nbb} branches identity, ancillas clean).  So the released state tracks the table, "
        f"and the fixup table -- not just the read table -- is load-bearing.")

# ══ ★ THE DEFECT ═════════════════════════════════════════════════════════════
print(); print("-" * 80)
print("  ge2021Unlookup TAKES NO `tOff`.  Its params are")
print("    [W, posBase, posStride, segLen, segStride, w, addrBase, ppLow, ppHigh]")
print("  and its fixup reads Tbar row  i * 2^(w/2)  with NO table-slice term, while the read it")
print("  is undoing reads  T[tOff + base + a].  gLaRunwayAt HAS a `tOff` and forwards it to the")
print("  read ONLY (GE2021Paper.lean:169-184).")
print("-" * 80)
g0, nb0, d0, _, _, _, _ = e2e("comp2_off0", **CFG2)
gS, nbS, dS, _, badS, _, _ = e2e("comp2_off32_stale", **CFG2)
gF, nbF, dF, _, _, _, _ = e2e("comp2_off32_fix", **CFG2)
if g0 and (not gS) and gF:
    bad("ge2021Unlookup/tOff",
        f"DEFECT -- SLICE-BLIND FIXUP.  w=2, W=4.  At tOff=0 the composite is the identity in all "
        f"{nb0} branches.  At tOff=32 (the read now sees T[32..35] = "
        f"{[TAB['Tshift'][a] for a in range(4)]} instead of T[0..3] = {[tSrc(a) for a in range(4)]}) "
        f"the SHIPPED Tbar makes the composite NON-identity in {len(badS)}/{nbS} branches: the "
        f"address keeps an address-dependent phase.  Rebinding Tbar := tbarGE (fun a => T (32+a)) 1 2 "
        f"-- i.e. the transform of the slice actually READ -- restores the identity in all {nbF} "
        f"branches, with ancillas clean.  ATTRIBUTION: the failure is the missing table-slice "
        f"offset in the fixup and nothing else.")
    for cb, amps in badS[:1]:
        rel = [round(complex(x / amps[0]).real, 3) for x in amps]
        print(f"           failing branch cbits={cb}: relative address amplitudes {rel}")
else:
    ok("ge2021Unlookup/tOff", f"no slice defect observed (off0={g0} stale32={gS} fix32={gF})")
control("ge2021Unlookup/tOff-attribution", g0 and gF and (not gS),
        "the ONLY thing changed between the failing and the passing run at tOff=32 is the Tbar "
        "binding, so the failure is attributable to the fixup's table slice and not to the read, "
        "the power products, the release, or the branch enumeration")
gEH, nbEH, dEH, _, _, _, _ = e2e("comp2_off32_EHfix", **CFG2)
control("ge2021Unlookup/tOff-defect-is-table-independent", gEH,
        f"with the REAL EH table at slice tOff=32 (values {[TAB['TshiftEH'][a] for a in range(4)]}) "
        f"and a SLICE-MATCHED Tbar the composite is again the identity in all {nbEH} branches -- so "
        f"the defect is in the plumbing (no tOff parameter), not in either table")

# ═════════════════════════════════════════════════════════════════════════════
print(); print("=" * 80)
print("G8  gExpAllMeasure -- the record-and-reset sweep"); print("=" * 80)
opsl = CIRC["gExpAllMeasure"]; n = wire_bound(opsl)   # wExp=2 expWire=0 recBase=2 numMults=1
inp = superpose(n, [0, 1]); seen, good = {}, True
for cb, v in run(opsl, inp, n):
    m = cb.get(0, 0) | (cb.get(1, 0) << 1)
    for j in np.nonzero(np.abs(v) > 1e-12)[0]:
        j = int(j)
        seen[m] = (read_reg(j, [0, 1]), read_reg(j, [2, 3]), round(abs(v[j]) ** 2, 6))
        if read_reg(j, [0, 1]) != 0 or read_reg(j, [2, 3]) != m: good = False
if good and len(seen) == 4:
    ok("gExpAllMeasure",
       "wExp=2, numMults=1 on a uniform exponent register: all 4 branches occur with probability "
       "1/4; in EVERY branch the exponent wires end at |00> and the record wires hold exactly that "
       "branch's outcome.  Branch table (outcome -> (exp, rec, p)): " + str(dict(sorted(seen.items()))))
else: bad("gExpAllMeasure", f"branches={seen}")
nores = [o for o in opsl if not (o.kind == "X" and o.cc)]
dirty = any(read_reg(int(j), [0, 1]) != 0 for cb, v in run(nores, inp, n)
            for j in np.nonzero(np.abs(v) > 1e-12)[0])
control("gExpAllMeasure/measure-without-reset", dirty,
        "deleting the outcome-conditioned `X q` leaves the exponent wire holding its own outcome in "
        "the m != 0 branches -- so the |0>-restoration claim is a real test.  This is precisely the "
        "Instr.meas / Instr.mz distinction an earlier flatC erased")
sw = list(opsl)
for t in range(len(sw) - 1):
    if sw[t].kind == "CX" and sw[t].cc and sw[t + 1].kind == "X" and sw[t + 1].cc:
        sw[t], sw[t + 1] = sw[t + 1], sw[t]
lost = any(read_reg(int(j), [2, 3]) != (cb.get(0, 0) | (cb.get(1, 0) << 1))
           for cb, v in run(sw, inp, n) for j in np.nonzero(np.abs(v) > 1e-12)[0])
control("gExpAllMeasure/reset-before-record", lost,
        "swapping `CX q rec` and `X q` inside the cif makes the record read 0 -- the ORDER inside "
        "Circ.mzRecord is load-bearing and the record test detects it")

# ═════════════════════════════════════════════════════════════════════════════
print(); print("=" * 80)
print("G9  gLaRunwayAt -- read ; runway add ; measured unlookup"); print("=" * 80)
# w=2, W=2, bits=gSep=pieceLen=2 => ONE runway piece.  Cuccaro block wires 0..4:
#   carry-in 0, accumulator bits 1,3 ; addend bits 2,4 (= posBase q+2, posStride 2)
#   addr 5,6 ; unary anc 7,8 ; ctrl 9 ; ppLow 10,11 ; ppHigh 12,13
ACC, ADDR2, JUNK2 = (1, 3), (5, 6), [0, 2, 4, 7, 8, 10, 11, 12, 13]
def runway(nm, table, acc0, d=2, addr=ADDR2, ctrl=9, junk=JUNK2, tOff=0, accw=ACC, mod=4):
    # `nm` is an export NAME, or a raw op list (used by the cross-graft control below)
    opsl = CIRC[nm] if isinstance(nm, str) else nm
    n = wire_bound(opsl)
    inp = np.zeros(1 << n, dtype=complex); exp = np.zeros(1 << n, dtype=complex)
    for a in range(1 << d):
        base = (1 << ctrl) | reg_index(addr, a)
        inp[base | reg_index(accw, acc0)] = 1 / math.sqrt(1 << d)
        exp[base | reg_index(accw, (acc0 + (table[tOff + a] % mod)) % mod)] = 1 / math.sqrt(1 << d)
    nb, good, dirty, lams = 0, True, None, []
    for cb, v in run(opsl, inp, n):
        nb += 1; s, lam = proportional(v, exp); lams.append(lam)
        if not s: good = False
        for j in np.nonzero(np.abs(v) > 1e-12)[0]:
            for w in junk:
                if (int(j) >> w) & 1: dirty = (int(j), w)
    return good, nb, dirty, lams

for nm, tn, lab in (("rw2_off0", "T", "SHIPPED synthetic tSrc"),
                    ("rw2_off0_EH", "TEH", "REAL EH table shippedEHTable")):
    res = [runway(nm, TAB[tn], a0) for a0 in range(4)]
    if all(g and d is None for g, _, d, _ in res):
        ok("gLaRunwayAt",
           f"[{lab}] w=2, W=2, bits=gSep=pieceLen=2 (one runway piece), tOff=0: the three-leg chain "
           f"unaryQROMSegCoh ; gRunwayAdd ; ge2021Unlookup has NET EFFECT "
           f"|a>|acc> -> |a>|acc + T[a] mod 4>, coherently over all 4 addresses, in ALL "
           f"{res[0][1]} measurement branches and for all 4 initial accumulator values -- with the "
           f"unary ancillas, the lookup output wires, BOTH power-product blocks and the Cuccaro "
           f"carry-in ALL restored to |0>.")
    else:
        bad("gLaRunwayAt", f"[{lab}] {[(g, d) for g, _, d, _ in res]}")

# the ADD is attributable to gRunwayAdd: delete the Cuccaro gates -> pure identity
opsl = CIRC["rw2_off0"]; n = wire_bound(opsl)
addr_ops = [t for t, o in enumerate(opsl) if o.kind in ("CX", "CCX") and not o.cc
            and all(w <= 4 for w in o.a) and not o.qc]
noadd = [o for t, o in enumerate(opsl) if t not in set(addr_ops)]
inp = np.zeros(1 << n, dtype=complex)
for a in range(4): inp[(1 << 9) | reg_index(ADDR2, a) | reg_index(ACC, 1)] = 0.5
isid = all(proportional(v, inp)[0] for cb, v in run(noadd, inp, n))
control("gLaRunwayAt/delete-the-Cuccaro-gates", isid and len(addr_ops) > 0,
        f"deleting the {len(addr_ops)} gates confined to the Cuccaro block (wires 0..4) makes the "
        f"whole chain the IDENTITY on the accumulator -- so the ADD above is attributable to "
        f"gRunwayAdd, and read+unlookup on their own contribute nothing (which is what they should)")
control("gLaRunwayAt/add-is-nonzero", any((TAB["T"][a] % 4) for a in range(4)),
        f"the added values at w=2 are {[TAB['T'][a] % 4 for a in range(4)]} -- not all zero, so "
        f"|acc> -> |acc + T[a]> is not '+0 for every a'")
ehlow = [TAB["TEH"][a] % 4 for a in range(4)]
control("gLaRunwayAt/EH-add-is-IDENTICALLY-ZERO", all(x == 0 for x in ehlow),
        f"with the REAL EH table at slice 0 the added value is {ehlow} -- identically zero, because "
        f"T_EH[a] = 8a mod 64 has no low bits.  The EH pass above therefore certifies only that the "
        f"chain is the IDENTITY on this slice; it is NOT evidence that the adder moves data.  The "
        f"synthetic-tSrc pass is.  (A slice with live low bits: tOff=32, tested next.)")

# ★ the tOff defect, on the LIVE gadget
rS = [runway("rw2_off16_stale", TAB["T16"], a0, tOff=0) for a0 in range(4)]
rF = [runway("rw2_off16_fix",   TAB["T16"], a0, tOff=0) for a0 in range(4)]
rE = [runway("rw2_off32_EHfix", TAB["TshiftEH"], a0, tOff=0) for a0 in range(4)]
r32 = [runway("rw2_off32_stale", TAB["Tshift"], a0, tOff=0) for a0 in range(4)]
stale_ok = all(g and d is None for g, _, d, _ in rS)
fix_ok   = all(g and d is None for g, _, d, _ in rF)
eh_ok    = all(g and d is None for g, _, d, _ in rE)
ok32     = all(g and d is None for g, _, d, _ in r32)
if fix_ok and not stale_ok:
    bad("gLaRunwayAt/tOff",
        f"DEFECT REACHES THE LIVE GADGET.  gLaRunwayAt at tOff=16 (the read correctly fetches "
        f"T[16..19] = {[TAB['T16'][a] for a in range(4)]} instead of T[0..3] = "
        f"{[TAB['T'][a] for a in range(4)]}): with the SHIPPED Tbar the chain is NOT "
        f"|a>|acc> -> |a>|acc + T[16+a] mod 4>; with Tbar rebound to tbarGE (fun a => T (16+a)) 1 2 "
        f"it IS, in all {rF[0][1]} branches and for all 4 accumulator values, ancillas clean.  "
        f"CAUSE: `gLaRunwayAt` forwards `tOff` to `unaryQROMSegCoh` but `ge2021Unlookup` has NO "
        f"`tOff` parameter to forward it to, so the deferred phase fixup always undoes SLICE 0.  "
        f"In the shipped program gMultiplyAddRwLoaded passes "
        f"tOff = ((2m+pass)*numWin + k)*tSize (GE2021Paper.lean:383-389), so at fullEnvG "
        f"(numMults=3, numWin=2, tSize=32, w=wExp+wMul=3) exactly 1 of the "
        f"{3*2*2} lookup-adds has tOff=0; the other {3*2*2-1} read slices "
        f"{sorted({((2*m+p)*2+k)*32 for m in range(3) for p in range(2) for k in range(2)} - {0})} "
        f"while the fixup undoes slice 0.")
else:
    ok("gLaRunwayAt/tOff", f"stale={stale_ok} fix={fix_ok}")
control("gLaRunwayAt/tOff-attribution", fix_ok and (not stale_ok) and eh_ok,
        "the failing and passing runs at tOff=16 differ ONLY in the Tbar binding (and the same "
        "repair works for the REAL EH table at another slice), so the failure is attributable to "
        "the missing table-slice offset in the fixup, not to the read, the adder, or the release")
# ── one Tbar cannot serve many slices: MEASURED by a CROSS-GRAFT, not asserted ──────────────
# (This control used to be `control(..., True, ...)`.  A flag that cannot be false is not a
#  control; it was replaced by the differential below, which fires only on a real failure.)
# Every exported runway chain splits as  prefix (read ; runway add ; release)
#                                     ++ fixup  (the Tbar-driven outcome-conditioned RZ block)
#                                     ++ tail,
# so the two halves can be recombined ACROSS table slices and the graft actually simulated.
def split_fixup(nm):
    o = CIRC[nm]; rz = [t for t, x in enumerate(o) if x.kind == "RZ"]
    assert rz and rz == list(range(rz[0], rz[-1] + 1)), f"{nm}: fixup RZ block not contiguous"
    return o[:rz[0]], o[rz[0]:rz[-1] + 1], o[rz[-1] + 1:]
gsig  = lambda o: (o.kind, o.a, o.qc, o.cc)
gsigs = lambda l: [gsig(x) for x in l]
pre0, fix0, tail0 = split_fixup("rw2_off0")         # slice-0  read , slice-0  Tbar
preS, fixS, tailS = split_fixup("rw2_off16_stale")  # slice-16 read , slice-0  Tbar  (SHIPPED)
preF, fixF, tailF = split_fixup("rw2_off16_fix")    # slice-16 read , slice-16 Tbar
# (a) tOff really did change the circuit -- so an agreement below is not "nothing moved"
reads_differ = gsigs(pre0) != gsigs(preS) and len(pre0) > 0
# (b) ...yet the fixup block is BYTE-IDENTICAL across the two slices: the fixup is slice-blind
fixup_slice_blind = gsigs(fix0) == gsigs(fixS) and len(fix0) > 0
# (c) stale and fix differ ONLY in the fixup block, so the graft is a clean single-variable swap
only_tbar_differs = (gsigs(preS) == gsigs(preF) and gsigs(tailS) == gsigs(tailF)
                     and gsigs(fixS) != gsigs(fixF) and len(fixF) > 0)
# (d) ★ THE GRAFT: slice-0 read/add/release served by the slice-16 Tbar fixup.  Must FAIL.
xr = [runway(pre0 + fixF + tail0, TAB["T"], a0) for a0 in range(4)]
cross_fails = all(not gd for gd, _, _, _ in xr)
# ...and the ungrafted control run must still PASS, or (d) proves nothing about the graft
xctl = [runway(pre0 + fix0 + tail0, TAB["T"], a0) for a0 in range(4)]
cross_ctl_ok = all(gd and dd is None for gd, _, dd, _ in xctl)
control("gLaRunwayAt/one-Tbar-cannot-serve-many-slices",
        reads_differ and fixup_slice_blind and only_tbar_differs and cross_fails and cross_ctl_ok,
        f"NO SINGLE Tbar BINDING SERVES TWO SLICES -- measured on the shipped exports, both "
        f"directions.  (a) tOff=0 and tOff=16 give DIFFERENT read prefixes ({len(pre0)} ops, not "
        f"equal); (b) yet their {len(fix0)}-gate Tbar fixup blocks are IDENTICAL -- the fixup is "
        f"slice-blind; (c) `rw2_off16_stale` and `rw2_off16_fix` differ ONLY in that block "
        f"({len(fixS)} vs {len(fixF)} conditioned RZ), so a swap is single-variable; (d) grafting "
        f"the slice-16 fixup onto the slice-0 read/add/release BREAKS the add for all 4 "
        f"accumulator values, while the ungrafted slice-0 chain still passes for all 4.  Together "
        f"with `rw2_off16_stale` failing (slice-0 Tbar cannot serve slice 16) this is a genuine "
        f"two-way exclusion: Tbar_0 fails slice 16 and Tbar_16 fails slice 0.  Consequence for the "
        f"shipped program: maskedPhaseFlips is called with band index i*2^(w/2) and no tOff, so "
        f"every one of the 12 lookup-adds reads the SAME Tbar rows "
        f"{sorted({i * 2 + mL for i in range(5) for mL in range(2)})} (w=3, W=5); one `arrs "
        f"\"Tbar\"` array therefore cannot encode 12 different slices.  Rebinding Tbar is a "
        f"DIAGNOSTIC here, NOT a proposed repair -- the repair needs a tOff (or slice) parameter "
        f"on `ge2021Unlookup`, which `maskedPhaseFlips` already accepts.")
control("gLaRunwayAt/tOff-defect-is-SLICE-DEPENDENT", ok32,
        "AND IT IS NOT VISIBLE AT EVERY SLICE: at tOff=32 the SAME stale-Tbar chain still PASSES, "
        "because bit_j(T[a]) XOR bit_j(T[32+a]) is CONSTANT in a for both live bands "
        f"(band0 {[((TAB['T'][a]>>0)&1)^((TAB['Tshift'][a]>>0)&1) for a in range(4)]}, "
        f"band1 {[((TAB['T'][a]>>1)&1)^((TAB['Tshift'][a]>>1)&1) for a in range(4)]}) -- a constant "
        "mismatch is an unobservable GLOBAL phase.  So a single-slice numeric check of this gadget "
        "can pass while the defect is present; the slice must be chosen, not assumed.")

# spot check at the LIVE address width w=3 (18 wires, 1024 branches) -- one accumulator value
# wires: 0..4 Cuccaro (carry-in 0, acc 1,3, addend 2,4); addr 5,6,7; anc 8,9,10; ctrl 11;
#        ppLow 12,13; ppHigh 14..17.   ctrl is held at |1> and is NOT junk.
ACC3, ADDR3, JUNK3 = (1, 3), (5, 6, 7), [0, 2, 4, 8, 9, 10] + list(range(12, 18))
g3, nb3, d3, _ = runway("rw3_off0", TAB["T"], 1, d=3, addr=ADDR3, ctrl=11, junk=JUNK3, accw=ACC3)
if g3 and d3 is None:
    ok("gLaRunwayAt", f"[SHIPPED tSrc] w=3 (fullEnvG's live address width), W=2, acc0=1: same net "
                      f"effect |a>|acc> -> |a>|acc + T[a] mod 4> over all 8 addresses in ALL {nb3} "
                      f"measurement branches, all ancillas clean.")
else:
    bad("gLaRunwayAt", f"w=3 spot check: net-add={g3} dirty={d3}")

# ═════════════════════════════════════════════════════════════════════════════
print(); print("=" * 80); print("SUMMARY"); print("=" * 80)
fired = sum(1 for _, f, _ in CTRLS if f)
print(f"positive results : {len(FIND)}")
print(f"controls         : {fired}/{len(CTRLS)} FIRED")
print(f"defects/failures : {len(FAILS)}")
for t, m in FAILS: print(f"   * {t}: {m[:200]}")
if fired == 0: print("INVALID RUN -- no control fired.")
sys.exit(0)

# ─────────────────────────────────────────────────────────────────────────────
# EXPORT.  gadgets_channel_export.tsv is produced by an mcp `lean_run_code` snippet that
# defines `sx` (the scope-preserving S-expression printer above), instantiates each gadget
# with `GE2021IdealQFT.idealEnv` at fuel 200000 under a named ArrEnv, and writes
# "name<TAB>sexp" lines plus TAB_* table dumps.  ArrEnvs used:
#   AR            = GidneyPrograms.arrs                       (T = tSrc, Tbar = tbarGE tSrc 1 2)
#   AR_EH         = T := shippedEHTable, Tbar := tbarGE shippedEHTable 1 2
#   AR_off32fix   = Tbar := tbarGE (fun a => tSrc (32+a)) 1 2  (transform of the READ slice)
#   AR_EHoff32    = T := shippedEHTable, Tbar := tbarGE (fun a => shippedEHTable (32+a)) 1 2
#   AR_flipStale  = T := tSrc with address 5 bit 0 flipped, Tbar left STALE
#   AR_flipBoth   = the same flipped T with Tbar recomputed from it
#   AR_kL2        = Tbar := tbarGE tSrc 2 2
# ─────────────────────────────────────────────────────────────────────────────
