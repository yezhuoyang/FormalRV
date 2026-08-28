#!/usr/bin/env python3
# -*- coding: utf-8 -*-
r"""
TRACK 4 (d) -- DOES THREADING A SLICE ARGUMENT INTO `ge2021Unlookup` MAKE ALL 12 SLICES COHERENT?

SUBJECT.  Not a transcription.  Every circuit here is the SHIPPED gadget library, instantiated
by Lean with `Circ.instantiate <genv> <aenv> 200000 <env>` and dumped by a scope-preserving
S-expression printer (`.recycle_design/export_unlookup_slice_repair.lean`).  The three variants
differ ONLY in which two `GadgetDef` records sit at the head of the environment
(`GadgetEnv.find` is `find?` -- FIRST MATCH WINS):

  *_shipped   GE2021Paper.env verbatim.
  *_fixed     `ge2021Unlookup` gains a 10th parameter `tOff`; its `maskedPhaseFlips` band index
              becomes  tOff*(W*2^(w/2)) + i*2^(w/2)  instead of  i*2^(w/2);
              `gLaRunwayAt` threads `v "tOff"` as the 10th argument (its OWN parameter list is
              unchanged -- it already has `tOff`);
              `arrs "Tbar"` is rebound to  tbarGEAt tSrc 1 2 W  (row = tOff*(W*2^kL) + j*2^kL + l).
  *_dropped   the SAME repaired `ge2021Unlookup` and the SAME sliced `Tbar`, but `gLaRunwayAt`
              passes the LITERAL 0 at the one call site -- i.e. the threading is reverted at
              exactly one place.  This is the negative control the task asks for, and it is
              also exactly what `List.zip` truncation produces if the argument is simply omitted.

Lean-side transcription check (RUN, both configs `true`):
    emitS envFixed (arrsAt W) (env 0) laCall  ==  emitS envShipped arrs (env 0) laCall
i.e. at tOff = 0 the repaired object is BYTE-IDENTICAL to the shipped one, so the repaired body
is the shipped body plus one additive term and nothing else.

LAYOUTS
  A   w=2, W=4.  Cuccaro 0..4 (carry-in 0, acc 1,3, addend 2,4); output wires 2,4,7,9;
      addr 10,11; anc 12,13; ctrl 14; ppLow 15,16; ppHigh 17,18.  ALL TWELVE SLICES.
  B   w=3 -- the LIVE address width of `fullEnvG` (w = wExp+wMul = 3) -- W=2.  Cuccaro 0..4;
      output 2,4; addr 5,6,7; anc 8,9,10; ctrl 11; ppLow 12,13; ppHigh 14..17.  SPOT CHECK at
      slices 0, 1, 11 only (1024 branches on 18 wires each; 12 x 3 of these is not affordable).

⚠ W MATTERS AS MUCH AS w.  At W=2 the stale fixup's residual is CONSTANT in the address at every
slice, so it is an unobservable GLOBAL phase and layout B CANNOT SEE the defect.  Layout A's W=4
makes it address-dependent at 9 of 12 slices.  That is itself a control below.

SLICES.  tOff = s*32 for s = 0..11 -- the twelve values `gMultiplyAddRwLoaded` actually passes,
`tOff = ((2m+pass)*numWin + k)*tSize` at fullEnvG (numMults=3, numWin=2, tSize=32).

SEMANTICS (identical to validate_gadgets_channel.py, re-derived here so this file stands alone)
  RZ q k  = phase exp(-i*pi/2^k) on |1>   (Circ.Z = Rz q 0, CZ = ctrl (Rz _ 0))
  MEAS q c  bare Z-measurement into CLASSICAL bit c, no reset
  CIF c b   b runs iff classical bit c is 1 (a real classical register -- the body may flip the
            wire the condition was read from, and `powerProductRelease` does exactly that)
  CTRL c b  quantum control      SEQ/SKIP/EMBED  structure

Measurement branches are enumerated EXACTLY, depth-first.  "COHERENT" means: in EVERY branch the
state equals the expected state times a scalar that does NOT depend on the address.  A branch-
global scalar is unobservable; an address-dependent one is the defect.

Run:  python .recycle_design/validate_unlookup_slice_repair.py
Input: unlookup_slice_export.tsv (produced by export_unlookup_slice_repair.lean via lean_run_code)
"""

import os, sys, cmath, math
import numpy as np

HERE = os.path.dirname(os.path.abspath(__file__))
TSV = os.path.join(HERE, "unlookup_slice_export.tsv")

FIND, CTRLS, FAILS = [], [], []
def ok(tag, msg):
    FIND.append((tag, msg)); print(f"  [ok]   {tag}: {msg}")
def bad(tag, msg):
    FAILS.append((tag, msg)); print(f"  [FAIL] {tag}: {msg}")
def control(name, fired, meaning):
    CTRLS.append((name, fired, meaning))
    print(f"  [ctl {'FIRED ' if fired else 'SILENT'}] {name}\n           firing means: {meaning}")
    if not fired:
        FAILS.append((name, "NEGATIVE CONTROL DID NOT FIRE -- the check above proves nothing"))

# ── parser / flattener ───────────────────────────────────────────────────────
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
    t = go(); assert pos[0] == len(toks), f"trailing tokens at {pos[0]}/{len(toks)}"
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
    if h == "SKIP": pass
    elif h == "SEQ":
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
    elif h == "INV": raise AssertionError("residual INV")
    else: raise ValueError(h)
    return out

def op_wires(o):
    ws = list(o.qc) + list(o.cc)
    ws += [o.a[0]] if o.kind == "RZ" else ([] if o.kind in ("CALL", "PRIM") else list(o.a))
    return ws

def wire_bound(ops):
    b = 0
    for o in ops:
        for w in op_wires(o): b = max(b, w + 1)
    return b

def compress(ops):
    """Relabel the USED wires onto 0..m-1.  A pure relabelling of the exported circuit: it removes
    wires no gate ever touches (layout A never uses 5,6), which is an 8x saving in the simulator
    and cannot change any branch, amplitude or phase.  Returns (ops', {old: new})."""
    used = sorted({w for o in ops for w in op_wires(o)})
    m = {w: i for i, w in enumerate(used)}
    out = []
    for o in ops:
        if o.kind in ("CALL", "PRIM"): out.append(o); continue
        a = [m[o.a[0]], o.a[1]] if o.kind == "RZ" else [m[x] for x in o.a]
        out.append(Op(o.kind, a, tuple(m[c] for c in o.qc), tuple(m[c] for c in o.cc)))
    return out, m

# ── exact simulator ──────────────────────────────────────────────────────────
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
    yield cbits, v

def proportional(v, w):
    nz = np.nonzero(np.abs(w) > 1e-12)[0]
    if len(nz) == 0: return False, 0.0
    lam = v[nz[0]] / w[nz[0]]
    return bool(np.max(np.abs(v - lam * w)) < 1e-9), lam

def reg_index(wires, val):
    return sum(((val >> j) & 1) << w for j, w in enumerate(wires))

# ── load ─────────────────────────────────────────────────────────────────────
if not os.path.exists(TSV):
    print(f"MISSING INPUT {TSV} -- run export_unlookup_slice_repair.lean first"); sys.exit(2)
RAW, TAB = {}, {}
for ln in open(TSV, encoding="utf-8"):
    ln = ln.rstrip("\n")
    if not ln: continue
    nm, _, body = ln.partition("\t")
    if nm.startswith("TAB_"):
        TAB[nm[4:]] = [int(x) for x in body.strip("[] ").split(",") if x.strip()]
    else:
        RAW[nm] = body
CIRC = {k: flatten(parse(s)) for k, s in RAW.items()}

print("=" * 84)
print("TRACK 4 (d)  --  SLICE-AWARE `ge2021Unlookup`, on the SHIPPED, INSTANTIATED objects")
print("=" * 84)

nonempty = {k: len(v) for k, v in CIRC.items()}
resid = [k for k, v in CIRC.items() if any(o.kind in ("CALL", "PRIM") for o in v)]
if min(nonempty.values()) > 0 and not resid:
    ok("export", f"{len(CIRC)} circuits exported, smallest has {min(nonempty.values())} gates, "
                 f"largest {max(nonempty.values())}; NO residual (CALL ..)/(PRIM ..) in any of them "
                 f"-- fuel 200000 fully inlined, so `instantiate ... 0 ... c = c` cannot be silently "
                 f"what was measured")
else:
    bad("export", f"empty={[k for k,v in nonempty.items() if v==0]} residual={resid}")

T = TAB["T"]
SLICES = [s * 32 for s in range(12)]
SLICES_B = [0, 32, 352]

# ── the chain test ───────────────────────────────────────────────────────────
CFG = {
    "A": dict(d=2, addr=(10, 11), ctrl=14, acc=(1, 3), lab="w=2, W=4", sl=SLICES),
    "B": dict(d=3, addr=(5, 6, 7), ctrl=11, acc=(1, 3), sl=SLICES_B,
              lab="w=3 = fullEnvG's LIVE address width (wExp+wMul), W=2 -- spot check"),
}

def chain(name, cfg, tOff, acc0):
    """|a>|acc0> --chain--> |a>|acc0 + T[tOff+a] mod 4>, coherently, ancillas clean.
    Returns (coherent_and_correct, nbranches, dirty_witness, addr_amp_witness)."""
    opsl, wm = compress(CIRC[name]); n = wire_bound(opsl)
    d = cfg["d"]
    addr = tuple(wm[w] for w in cfg["addr"]); ctrl = wm[cfg["ctrl"]]
    acc = tuple(wm[w] for w in cfg["acc"])
    junk = [w for w in range(n) if w not in addr and w not in acc and w != ctrl]
    r = 1 / math.sqrt(1 << d)
    inp = np.zeros(1 << n, dtype=complex)
    exp = np.zeros(1 << n, dtype=complex)
    for a in range(1 << d):
        inp[(1 << ctrl) | reg_index(addr, a) | reg_index(acc, acc0)] = r
        exp[(1 << ctrl) | reg_index(addr, a)
            | reg_index(acc, (acc0 + (T[tOff + a] & 3)) % 4)] = r
    good, nb, dirty, wit = True, 0, None, None
    for cb, v in run(opsl, inp, n):
        nb += 1
        s, lam = proportional(v, exp)
        if not s:
            good = False
            if wit is None:
                wit = (cb, [round(complex(v[(1 << ctrl) | reg_index(addr, a)
                            | reg_index(acc, (acc0 + (T[tOff + a] & 3)) % 4)] / r).real, 3)
                            for a in range(1 << d)])
        for j in np.nonzero(np.abs(v) > 1e-12)[0]:
            for w in junk:
                if (int(j) >> w) & 1: dirty = (int(j), w)
    return good, nb, dirty, wit

RES, _BYSTR = {}, {}
for tag, cfg in CFG.items():
    for var in ("shipped", "fixed", "dropped"):
        for tOff in cfg["sl"]:
            nm = f"{tag}_{var}_t{tOff}"
            key = (tag, tOff, RAW[nm])          # identical exported STRING => identical result
            if key in _BYSTR:
                RES[(tag, var, tOff)] = _BYSTR[key]; continue
            g, nb, dirty, wit = chain(nm, cfg, tOff, 1)
            RES[(tag, var, tOff)] = _BYSTR[key] = (g and dirty is None, nb, dirty, wit)
            print(f"      . {nm}: {'ok' if (g and dirty is None) else 'FAIL'} "
                  f"({nb} branches)", flush=True)

for tag, cfg in CFG.items():
    print()
    print("-" * 84)
    print(f"LAYOUT {tag}  ({cfg['lab']}) -- net effect |a>|acc> -> |a>|acc + T[tOff+a] mod 4>, "
          f"every branch")
    print("-" * 84)
    for var in ("shipped", "fixed", "dropped"):
        row = "".join("." if RES[(tag, var, t)][0] else "X" for t in cfg["sl"])
        n_bad = sum(1 for t in cfg["sl"] if not RES[(tag, var, t)][0])
        print(f"   {var:8s}  slices {[t//32 for t in cfg['sl']]}: [{row}]   "
              f"({n_bad}/{len(cfg['sl'])} FAIL)   "
              f"branches/slice = {RES[(tag,var,cfg['sl'][0])][1]}")

# ── R1: the shipped object is defective ──────────────────────────────────────
ship_bad = {tag: [t // 32 for t in CFG[tag]["sl"] if not RES[(tag, "shipped", t)][0]]
            for tag in CFG}
if ship_bad["A"]:
    w0 = ship_bad["A"][0] * 32
    bad("ge2021Unlookup/tOff (SHIPPED)",
        f"REPRODUCED on the exported SHIPPED object: at layout A the three-leg chain is NOT "
        f"|a>|acc>->|a>|acc+T[tOff+a] mod 4> at slices {ship_bad['A']} ({len(ship_bad['A'])}/12).  "
        f"Witness (slice {ship_bad['A'][0]}, first failing branch): amplitudes relative to the "
        f"expected state over the four addresses = {RES[('A','shipped',w0)][3]}, i.e. a sign that "
        f"depends on the ADDRESS.  Layout B (W=2) shows {len(ship_bad['B'])} failures -- see the "
        f"SLICE-AND-WIDTH-DEPENDENT control below.")
else:
    ok("ge2021Unlookup/tOff (SHIPPED)", "no slice defect observed -- THE TEST IS NOT SENSITIVE")

# ── R2: THE REPAIR ───────────────────────────────────────────────────────────
fix_bad = {tag: [t // 32 for t in CFG[tag]["sl"] if not RES[(tag, "fixed", t)][0]] for tag in CFG}
if not any(fix_bad.values()):
    ok("ge2021Unlookup/tOff-THREADED",
       f"*** ALL 12 SLICES COHERENT AND CORRECT.  With `ge2021Unlookup` given a 10th parameter "
       f"`tOff`, its band index changed to tOff*(W*2^(w/2)) + i*2^(w/2), `gLaRunwayAt` threading "
       f"`v \"tOff\"` at its one call site, and `Tbar` bound to `tbarGEAt tSrc 1 2 W`, the chain is "
       f"|a>|acc>->|a>|acc+T[tOff+a] mod 4> in ALL {RES[('A','fixed',0)][1]} measurement branches "
       f"at EVERY one of the twelve slices tOff = 0,32,...,352 (layout A), and in all "
       f"{RES[('B','fixed',0)][1]} branches at the LIVE address width w=3 (layout B, slices "
       f"{[t//32 for t in SLICES_B]}) -- address restored, NO address-dependent phase, and the "
       f"unary ancillas, the lookup output wires and BOTH power-product blocks all back at |0>.")
else:
    bad("ge2021Unlookup/tOff-THREADED", f"still failing at A{fix_bad['A']} B{fix_bad['B']}")

# ── controls ─────────────────────────────────────────────────────────────────
print()
print("=" * 84); print("ATTRIBUTABLE NEGATIVE CONTROLS (named by what FIRING means)"); print("=" * 84)

drop_bad = {tag: [t // 32 for t in CFG[tag]["sl"] if not RES[(tag, "dropped", t)][0]] for tag in CFG}
control("REVERT-THE-THREADING-AT-THE-ONE-CALL-SITE",
        bool(drop_bad["A"]) and not any(fix_bad.values()),
        f"keeping the repaired `ge2021Unlookup` and the sliced `Tbar` but passing the LITERAL 0 as "
        f"its 10th argument at the single call site (GE2021Paper.lean:182) brings the defect BACK "
        f"at slices {drop_bad['A']} of layout A, while the threaded version fails at NONE.  So the "
        f"repair is attributable to THAT ONE ARGUMENT -- not to the new parameter, not to the new "
        f"array, not to the export")

same = [t for t in SLICES if RAW[f"A_dropped_t{t}"] == RAW[f"A_shipped_t{t}"]] \
     + [t for t in SLICES_B if RAW[f"B_dropped_t{t}"] == RAW[f"B_shipped_t{t}"]]
control("REVERTED-CIRCUIT-IS-BYTE-IDENTICAL-TO-THE-SHIPPED-ONE",
        len(same) == len(SLICES) + len(SLICES_B),
        f"at all {len(same)}/{len(SLICES)+len(SLICES_B)} exported (layout, slice) pairs the "
        f"reverted export is the SAME STRING as the shipped export.  So 'revert the threading at "
        f"one call site' reproduces today's object EXACTLY -- the control is not testing a third, "
        f"different circuit.  (It is also what `List.zip` truncation produces if the argument is "
        f"simply omitted: `Circ.instantiate` binds `params.zip args`, GateLang.lean:1172.)")

fixed_differs = [t for t in SLICES if RAW[f"A_fixed_t{t}"] != RAW[f"A_shipped_t{t}"]]
control("THE-REPAIR-CHANGES-THE-CIRCUIT-AT-EVERY-SLICE-BUT-0",
        0 not in [t // 32 for t in fixed_differs] and len(fixed_differs) >= 1
        and RAW["A_fixed_t0"] == RAW["A_shipped_t0"],
        f"the repaired export differs from the shipped one at {len(fixed_differs)} of 12 slices "
        f"(namely {[t//32 for t in fixed_differs]}) and is BYTE-IDENTICAL at slice 0, where "
        f"tOff*(W*2^(w/2)) = 0.  So the repair is a strict EXTENSION -- every existing fact about "
        f"the tOff=0 object is preserved verbatim -- and the object really does change elsewhere, "
        f"so 'all 12 coherent' is not 'nothing happened'")

vals = {t: [T[t + a] & 3 for a in range(4)] for t in SLICES}
nonconst = [t // 32 for t in SLICES if len(set(vals[t])) > 1]
control("THE-ADDED-VALUE-IS-ADDRESS-DEPENDENT",
        len(nonconst) == 12,
        f"at all 12 slices the quantity being added, T[tOff+a] mod 4, takes more than one value "
        f"over the addresses (e.g. slice 0: {vals[0]}, slice 7: {vals[7*32]}) -- so "
        f"'|a>|acc>->|a>|acc+T[tOff+a]>' is not the identity map and R2 is not passing vacuously")

ZS = SLICES[10]
opsZbase, wmZ = compress(CIRC[f"A_fixed_t{ZS}"])
nZ = wire_bound(opsZbase)
aZ = tuple(wmZ[w] for w in (10, 11)); cZ = wmZ[14]; acZ = tuple(wmZ[w] for w in (1, 3))
opsZ = opsZbase + [Op("RZ", [aZ[0], 0], (), ())]
inpZ = np.zeros(1 << nZ, dtype=complex); expZ = np.zeros(1 << nZ, dtype=complex)
for a in range(4):
    inpZ[(1 << cZ) | reg_index(aZ, a) | reg_index(acZ, 1)] = 0.5
    expZ[(1 << cZ) | reg_index(aZ, a) | reg_index(acZ, (1 + (T[ZS + a] & 3)) % 4)] = 0.5
zbroke = sum(1 for cb, v in run(opsZ, inpZ, nZ) if not proportional(v, expZ)[0])
zall = sum(1 for _ in run(opsZbase, inpZ, nZ))
control("THE-COHERENCE-TEST-CAN-SEE-A-SINGLE-Z",
        zbroke > 0,
        f"appending ONE Z on address wire 10 to the REPAIRED slice-10 circuit makes the test fail "
        f"in {zbroke}/{zall} branches -- so 'coherent in every branch' detects an address-dependent "
        f"phase of the smallest possible size and is not an artefact of a phase-blind comparison")

xorB = {t: [[((T[t + a] >> j) & 1) ^ ((T[a] >> j) & 1) for a in range(8)] for j in range(2)]
        for t in SLICES}
control("THE-DEFECT-IS-SLICE-AND-WIDTH-DEPENDENT",
        all(all(len(set(b)) == 1 for b in xorB[t]) for t in SLICES) and not ship_bad["B"],
        f"at layout B (w=3 but W=2) the SHIPPED object passes at every tested slice, and that is "
        f"NOT evidence of correctness: bit_j(T[a]) XOR bit_j(T[tOff+a]) is CONSTANT in `a` for both "
        f"live bands at every slice (e.g. slice 11: band0={xorB[352][0]}, band1={xorB[352][1]}), so "
        f"the residual is an unobservable GLOBAL phase.  Widening to W=4 (layout A) makes it "
        f"address-dependent at {len(ship_bad['A'])}/12 slices.  A one-width numeric check of this "
        f"gadget can pass while the defect is present")

tb_s, tb_A = TAB["Tbar_shipped"], TAB["Tbar_fixedA"]
rowsA = 4 * 2   # W * 2^kL at layout A
agree0 = tb_s[:rowsA] == tb_A[:rowsA]
differ = [r for r in range(rowsA, min(len(tb_s), len(tb_A))) if tb_s[r] != tb_A[r]]
control("THE-SLICED-TBAR-EXTENDS-THE-SHIPPED-ONE",
        agree0 and len(differ) > 0,
        f"`tbarGEAt tSrc 1 2 4` agrees with the shipped `tbarGE tSrc 1 2` on all {rowsA} rows of "
        f"band block 0 and differs on {len(differ)} of the higher rows.  So the array repair adds "
        f"slices ABOVE the existing rows rather than rewriting them -- no existing `Tbar` fact "
        f"about rows 0..{rowsA-1} can break")

print()
print("=" * 84); print("SUMMARY"); print("=" * 84)
fired = sum(1 for _, f, _ in CTRLS if f)
print(f"positive results : {len(FIND)}")
print(f"controls         : {fired}/{len(CTRLS)} FIRED")
print(f"defects/failures : {len(FAILS)}")
for t, m in FAILS: print(f"   * {t}: {m[:240]}")
if fired == 0: print("INVALID RUN -- no control fired.")
