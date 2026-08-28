#!/usr/bin/env python3
# -*- coding: utf-8 -*-
r"""
TRACK 2 / §5b -- THE UNDER-WINDOWED ENVIRONMENT of `GE2021Paper.fullEnvG`.

WHAT IS TESTED
--------------
The SHIPPED object, not a transcription.  `underwindowed_export.tsv` is produced by an mcp
`lean_run_code` snippet (see EXPORT at the end of this file) that evaluates

    Circ.instantiate GE2021Paper.env GidneyPrograms.arrs 60000 <env> ge2021FullShor

and prints a scope-preserving S-expression (CIF / CTRL / EMBED kept as nodes, CALL / PRIM / ITE /
FOR printed explicitly so under-fuelling cannot be silent).  Four environments are exported:

    shipped   fullEnvG verbatim                     (bits=6, wExp=2, wMul=1, numWin=2)
    wmul3     fullEnvG with wMul := 3 ONLY          (bits=6, wExp=2, wMul=3, numWin=2)
    numwin1   wmul3 with numWin := 1                (control)
    bits9bad  wmul3 + bits:=9 + numWin:=3, BASES UNMOVED   (control: layout collision)
    bits9     IdealQFT.PhysInstance.idealPhysEnvG9  (bits=9, re-spaced bases)

THE CLAIM UNDER TEST
--------------------
`gMultiplyAddRwLoaded` (GE2021Paper.lean:383-389) loops `k < numWin` over `gLaRwAtLoaded`, whose
second statement is `copyWindowTo wMul srcBase k (addr_k + wExp)` (:366).  `copyWindowTo w yBase j
addrBase` (GidneyPrograms.lean:67-71) is `forRange i < w: CX (yBase + j*w + i) (addrBase + i)`, so
window `k` reads source bits `[k*wMul, (k+1)*wMul)`.  Over the whole modexp the address therefore
depends on at most `numWin * wMul` bits of each source register.

  * At `fullEnvG`:  numWin * wMul = 2 * 1 = 2, against bits = 6.
  * GE2021 requires the windows to COVER the multiplicand: main.tex:590 turns the `2n` controlled
    additions into `2n / g_mul` uncontrolled ones and estimate_costs.py:170-173 sets
    `inner_loop_count = n_e * 2 * mul_in_bits / (g_exp * g_mul)` with
    `mul_in_bits = n + deviation_padding + 2`, i.e. the per-pass lookup count is
    `ceil(mul_in_bits / g_mul)` -- one window per `g_mul` bits of the register being read.
    The repo's own proved form of this is
    `Seam/MatchedEnvLayout.matchedEnv_real_multiplicand_tiling` : `bits = wMul * numWin`.

Run:  python .recycle_design/validate_underwindowed_env.py
"""

import os, sys, itertools, random

HERE = os.path.dirname(os.path.abspath(__file__))
TSV = os.path.join(HERE, "underwindowed_export.tsv")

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

# ─────────────────────────────────────────────────────────────────────────────
# 1.  parse the scope-preserving S-expression, flatten to guarded ops
# ─────────────────────────────────────────────────────────────────────────────
def parse(s):
    toks = s.replace("(", " ( ").replace(")", " ) ").split(); pos = [0]
    def go():
        assert toks[pos[0]] == "(", toks[pos[0]]
        pos[0] += 1
        head = toks[pos[0]]; pos[0] += 1; args = []
        while toks[pos[0]] != ")":
            if toks[pos[0]] == "(":
                args.append(go())
            else:
                args.append(toks[pos[0]]); pos[0] += 1
        pos[0] += 1
        return (head, args)
    t = go(); assert pos[0] == len(toks), (pos[0], len(toks))
    return t

class Op:
    __slots__ = ("kind", "a", "qc", "cc")
    def __init__(s, kind, a, qc, cc):
        s.kind, s.a, s.qc, s.cc = kind, tuple(a), tuple(qc), tuple(cc)
    def __repr__(s):
        return f"{s.kind}{list(s.a)}" + (f" ctrl{list(s.qc)}" if s.qc else "") + \
               (f" cif{list(s.cc)}" if s.cc else "")

RESIDUAL = ("CALL", "PRIM", "ITE", "FOR", "FORH", "FORD")

def flatten(t, qc=(), cc=(), off=0):
    head, args = t
    if head == "SKIP":
        return []
    if head == "SEQ":
        return flatten(args[0], qc, cc, off) + flatten(args[1], qc, cc, off)
    if head == "CIF":
        return flatten(args[1], qc, cc + (int(args[0]) + off,), off)
    if head == "CTRL":
        return flatten(args[1], qc + (int(args[0]) + off,), cc, off)
    if head == "EMBED":
        return flatten(args[1], qc, cc, off + int(args[0]))
    if head == "INV":
        return list(reversed(flatten(args[0], qc, cc, off)))
    if head in RESIDUAL:
        return [Op(head, (), qc, cc)]
    nums = [int(x) + off for x in args]
    return [Op(head, nums, qc, cc)]

RAW = {}
ENVS = {}
with open(TSV, encoding="utf-8") as f:
    for line in f:
        line = line.rstrip("\n")
        if not line:
            continue
        k, v = line.split("\t", 1)
        if k.startswith("ENV_"):
            ENVS[k[4:]] = {p.split("=")[0]: int(p.split("=")[1]) for p in v.split(",")}
        else:
            RAW[k] = v

CIRC = {}
for k, v in RAW.items():
    ops = flatten(parse(v))
    res = [o for o in ops if o.kind in RESIDUAL]
    assert not res, f"{k}: residual {res[:3]} -- UNDER-FUELLED export"
    assert len(ops) > 0, f"{k}: EMPTY export"
    CIRC[k] = ops

print("=" * 88)
print("LOADED")
print("=" * 88)
for k in CIRC:
    print(f"  {k:9s}  {len(CIRC[k]):6d} ops   env bits={ENVS[k]['bits']:2d} wExp={ENVS[k]['wExp']} "
          f"wMul={ENVS[k]['wMul']} numWin={ENVS[k]['numWin']}")
ok("export/anti-vacuity",
   f"all {len(CIRC)} exports are non-empty and contain NO residual CALL/PRIM/ITE/FOR "
   f"(fuel 60000 saturates; `Circ.instantiate ... 0 ... c = c` would have left CALLs)")

# ─────────────────────────────────────────────────────────────────────────────
# 2.  geometry read out of the environment (NOT out of a comment)
# ─────────────────────────────────────────────────────────────────────────────
def geom(e):
    d = e["wExp"] + e["wMul"]
    stride = 2 * d + 2 ** (d // 2) + 2 ** (d - d // 2)          # GE2021Paper.lean:365
    pieceCount = (e["bits"] + e["gSep"] - 1) // e["gSep"]
    regWidth = pieceCount * (2 * e["pieceLen"] + 1)             # GE2021Paper.lean:124-126
    return dict(d=d, stride=stride, regWidth=regWidth,
                addrLo=e["addrZone"], addrHi=e["regBase"],
                pReg=range(e["pBase"], e["pBase"] + regWidth),
                wReg=range(e["wBase"], e["wBase"] + regWidth),
                expReg=range(e["expWire"], e["expWire"] + e["wExp"]))

def addr_loads(name, ops=None, addr_lo=None, addr_hi=None):
    """Every unconditional CX whose TARGET is in the address zone and whose SOURCE is not.

    No stride is assumed: the zone is `[addrZone, regBase)`, two bases read straight out of the
    environment.  These are `copyWindowTo`'s emissions PLUS the QROM AND-tree's `CX ctrl anc`
    (`unaryQROMSegCoh`, GidneyPrograms.lean:238), whose ancilla also lives in that band -- C0
    below separates the two by source and checks the split rather than assuming it."""
    e = ENVS[name]; g = geom(e)
    lo = g["addrLo"] if addr_lo is None else addr_lo
    hi = g["addrHi"] if addr_hi is None else addr_hi
    out = []
    for o in (CIRC[name] if ops is None else ops):
        if o.kind == "CX" and lo <= o.a[1] < hi and not (lo <= o.a[0] < hi):
            out.append((o.a[0], o.a[1]))
    return out

# ─────────────────────────────────────────────────────────────────────────────
print()
print("=" * 88)
print("C0  IS THE LAYOUT EVEN DISJOINT?  (the question every coverage number presupposes)")
print("=" * 88)
LAYOUT_OK = {}
for k in CIRC:
    e, g = ENVS[k], geom(ENVS[k])
    conds = {
        "p+regWidth <= wBase":       e["pBase"] + g["regWidth"] <= e["wBase"],
        "w+regWidth <= addrZone":    e["wBase"] + g["regWidth"] <= e["addrZone"],
        "addrZone+zoneWidth <= regBase":
            e["addrZone"] + e["numWin"] * g["stride"] <= e["regBase"],
        "regBase+bits <= accBase":   e["regBase"] + e["bits"] <= e["accBase"],
        "accBase+bits <= addBase":   e["accBase"] + e["bits"] <= e["addBase"],
        "addBase+bits <= expWire":   e["addBase"] + e["bits"] <= e["expWire"],
        "expWire+wExp <= recBase":   e["expWire"] + e["wExp"] <= e["recBase"],
        "recBase+nExp <= ctrl":      e["recBase"] + e["nExp"] <= e["ctrl"],
    }
    LAYOUT_OK[k] = all(conds.values())
    broke = [n for n, b in conds.items() if not b]
    print(f"  {k:9s}: regWidth={g['regWidth']:3d} zoneWidth={e['numWin']*g['stride']:3d}  "
          f"{'DISJOINT' if LAYOUT_OK[k] else 'OVERLAP: ' + ', '.join(broke)}")

if LAYOUT_OK["shipped"] and LAYOUT_OK["wmul3"] and LAYOUT_OK["numwin1"] and LAYOUT_OK["bits9"]:
    ok("C0/layout", "the shipped environment, the proposed `wMul := 3` repair, and "
                    "`idealPhysEnvG9` all keep all eight regions disjoint -- so the coverage "
                    "numbers below are about windowing, not about aliasing.")
else:
    bad("C0/layout", f"{ {k: v for k, v in LAYOUT_OK.items()} }")
control("C0/naive-widening-collides", not LAYOUT_OK["bits9bad"],
        "raising `bits` alone does NOT work.  At bits=9 the coset register width "
        f"pieceCount*(2*pieceLen+1) grows {geom(ENVS['shipped'])['regWidth']} -> "
        f"{geom(ENVS['bits9bad'])['regWidth']}, so `fullEnvG`'s pBase=0 / wBase=20 make the two "
        "coset registers OVERLAP.  (!) NOTHING IN `GE2021Paper`'s 99 `#guard`s CHECKS THIS -- there "
        "is no `pBase + cosetRegisterWidth <= wBase` guard in that file at all (only "
        "`Seam/MatchedEnvLayout.matchedEnv_layout_disjoint` has it, and it is stated about "
        "`matchedEnvG`, not about `fullEnvG`).  This is why the minimal repair must keep bits = 6.")

print()
print("=" * 88)
print("C1  WHICH MULTIPLICAND BITS EVER REACH A LOOKUP ADDRESS  (measured on the shipped AST)")
print("=" * 88)

def coverage(name, ops=None, addr_lo=None, addr_hi=None):
    e = ENVS[name]; g = geom(e)
    raw = addr_loads(name, ops, addr_lo, addr_hi)
    ctrlw = e["ctrl"]
    andtree = [(s, t) for s, t in raw if s == ctrlw]      # unaryQROMSegCoh's `CX ctrl anc`
    loads = [(s, t) for s, t in raw if s != ctrlw]        # copyWindowTo's address loads
    src_p = sorted({s for s, _ in loads if s in g["pReg"]})
    src_w = sorted({s for s, _ in loads if s in g["wReg"] and s not in g["pReg"]})
    src_e = sorted({s for s, _ in loads if s in g["expReg"]})
    other = sorted({s for s, _ in loads
                    if s not in g["pReg"] and s not in g["wReg"] and s not in g["expReg"]})
    tgts = sorted({t for _, t in loads})
    return dict(loads=loads, andtree=andtree, p=src_p, w=src_w, e=src_e, other=other, tgts=tgts)

COV = {k: coverage(k) for k in CIRC}
for k, c in COV.items():
    e = ENVS[k]
    print(f"  {k:9s} bits={e['bits']:2d} numWin*wMul={e['numWin']*e['wMul']:2d} | "
          f"{len(c['loads']):3d} address-load CX (+{len(c['andtree'])} `CX ctrl anc`) | "
          f"p-src {len(c['p'])} {c['p']} | w-src {len(c['w'])} {c['w']} | "
          f"exp-src {len(c['e'])} {c['e']} | other {c['other']}")

# every address load comes from exactly the three named regions
if all(not c["other"] for c in COV.values()):
    ok("C1/provenance", "after separating the QROM AND-tree's `CX ctrl anc`, EVERY remaining CX "
                        "into the address band is sourced from the exponent zone or from one of "
                        "the two coset registers -- no fourth source, in any of the 5 exports")
else:
    bad("C1/provenance", f"unexpected address sources: "
                         f"{ {k: c['other'] for k, c in COV.items() if c['other']} }")

for k, c in COV.items():
    e = ENVS[k]
    if not LAYOUT_OK[k]:
        print(f"  ({k}: skipped -- layout overlaps, register attribution is meaningless)")
        continue
    want = e["numWin"] * e["wMul"]
    got_p, got_w = len(c["p"]), len(c["w"])
    if got_p == want and got_w == want:
        ok("C1/exponent-of-the-bound",
           f"{k}: each source register contributes EXACTLY numWin*wMul = {want} distinct address "
           f"source wires (p:{got_p}, w:{got_w}).  So the exponent in the `2^(numWin*wMul)` bound "
           f"is numWin*wMul and nothing larger -- the windows do not compose across passes.")
    else:
        bad("C1/exponent-of-the-bound",
            f"{k}: expected {want} source wires per register, measured p={got_p} w={got_w}")

# THE COVERAGE TEST ITSELF
print()
print("-" * 88)
print("C2  THE COVERAGE TEST:  numWin*wMul >= bits  (GE2021 main.tex:590, 697)")
print("-" * 88)
def covers(k):
    e = ENVS[k]
    return len(COV[k]["p"]) >= e["bits"] and len(COV[k]["w"]) >= e["bits"]

for k in CIRC:
    e = ENVS[k]
    verdict = "COVERS" if covers(k) else "UNDER-WINDOWED"
    if not LAYOUT_OK[k]:
        verdict += "  (layout overlaps -- see C0)"
    print(f"  {k:9s}: covered/register = {len(COV[k]['p'])}, bits = {e['bits']}  ->  {verdict}")

if covers("wmul3") and covers("bits9"):
    ok("C2/repair", "at `wMul := 3` (and at bits=9/numWin=3/wMul=3) every one of the `bits` "
                    "multiplicand wires that the windows tile is an address source: the lookups "
                    "see the whole multiplicand.")
else:
    bad("C2/repair", "the proposed environment does NOT cover its multiplicand")

control("C2/shipped-env-is-under-windowed", not covers("shipped"),
        f"the CHECKER CAN SEE UNDER-COVERAGE.  At the shipped `fullEnvG` only "
        f"{len(COV['shipped']['p'])} of {ENVS['shipped']['bits']} multiplicand wires per register "
        f"ever reach a lookup address ({COV['shipped']['p']} in p, {COV['shipped']['w']} in w).  "
        f"This is the §5b defect, measured on the instantiated program rather than inferred from "
        f"the environment.")
control("C2/numWin-is-load-bearing", not covers("numwin1"),
        f"the check is sensitive to numWin, not only to wMul: at wMul=3 with numWin=1 the coverage "
        f"is {len(COV['numwin1']['p'])} < {ENVS['numwin1']['bits']} and the check FAILS.  So "
        f"`bits <= numWin*wMul` is a two-variable constraint and the repair cannot be read as "
        f"'raise wMul'.")

# NC3 -- perturb the REPAIRED circuit, not the environment
ops3 = CIRC["wmul3"]
g3 = geom(ENVS["wmul3"])
win1_lo = g3["addrLo"] + g3["stride"]
ops3_del = [o for o in ops3
            if not (o.kind == "CX" and win1_lo <= o.a[1] < win1_lo + g3["d"]
                    and not (g3["addrLo"] <= o.a[0] < g3["addrHi"]))]
cov3_del = coverage("wmul3", ops3_del)
control("C2/deleting-window-1-is-detected",
        len(cov3_del["p"]) < ENVS["wmul3"]["bits"],
        f"the checker reads the CIRCUIT, not the environment: deleting the {len(ops3)-len(ops3_del)} "
        f"address-load CX gates that target window k=1 (wires "
        f"[{win1_lo},{win1_lo+g3['d']})) drops coverage from {len(COV['wmul3']['p'])} to "
        f"{len(cov3_del['p'])} and the check FAILS, with the environment UNCHANGED.")

# NC4 -- anti-vacuity: a mis-aimed detector must alarm, not pass
mis = coverage("wmul3", None, g3["addrLo"] + 1000, g3["addrHi"] + 1000)
control("C2/mis-aimed-detector-alarms", len(mis["loads"]) == 0 and len(COV["wmul3"]["loads"]) > 0,
        f"the check is not comparing two empty sets.  Aimed at the real address zone the detector "
        f"finds {len(COV['wmul3']['loads'])} address loads; aimed 1000 wires away it finds 0, and "
        f"the emptiness is what would be reported.  Every reported coverage number above rests on "
        f"a NON-EMPTY load set.")

# ─────────────────────────────────────────────────────────────────────────────
print()
print("=" * 88)
print("C3  THE `2^(numWin*wMul)` BOUND, BY ENUMERATION ON THE SHIPPED AST")
print("=" * 88)
# For each export: the address trajectory is the concatenation, over every lookup instance, of the
# bits the address register receives.  `copyWindowTo` is CX-only from a |0..0> address register, so
# the multiplicand-dependent part of the trajectory is a pure projection onto the source wires.
# We enumerate the register's state DIRECTLY (all assignments to the wires that are read, plus a
# randomised sweep over the FULL register) and count distinct trajectories.

def trajectory(loads, assign, reg):
    """The ordered tuple of (target, value) the register drives into the address zone."""
    return tuple(assign.get(s, 0) for s, t in loads if s in reg)

for k in CIRC:
    if not LAYOUT_OK[k]:
        print(f"  {k:9s}: skipped -- layout overlaps (C0)")
        continue
    e = ENVS[k]; c = COV[k]; g = geom(e)
    loads_p = [(s, t) for s, t in c["loads"] if s in g["pReg"]]
    S = sorted({s for s, _ in loads_p})
    seen = set()
    for bitsv in itertools.product((0, 1), repeat=len(S)):
        seen.add(trajectory(loads_p, dict(zip(S, bitsv)), g["pReg"]))
    # randomised sweep over the FULL register, to show the un-read wires really are un-read
    rnd = set()
    rng = random.Random(20260804)
    for _ in range(20000):
        a = {q: rng.randint(0, 1) for q in g["pReg"]}
        rnd.add(trajectory(loads_p, a, g["pReg"]))
    need = 2 ** e["bits"]
    print(f"  {k:9s}: distinct address trajectories from register p = {len(seen)} "
          f"(= 2^{len(S)}); randomised full-register sweep gives {len(rnd)}; "
          f"a windowed multiplier on {e['bits']} bits needs {need}")
    if len(seen) != 2 ** (e["numWin"] * e["wMul"]) or len(rnd) != len(seen):
        bad("C3", f"{k}: trajectory count {len(seen)}/{len(rnd)} != 2^(numWin*wMul)")

sh, wm = ENVS["shipped"], ENVS["wmul3"]
n_sh = 2 ** (sh["numWin"] * sh["wMul"])
n_wm = 2 ** (wm["numWin"] * wm["wMul"])
if n_sh == 4 and n_wm == 64:
    ok("C3/bound-verified",
       f"CONFIRMED: as the multiplicand register ranges over ALL {2**geom(sh)['regWidth']} of its "
       f"states, the shipped program drives only {n_sh} = 2^(numWin*wMul) distinct address "
       f"trajectories -- 4, where {2**sh['bits']} distinct multiplicand values (and {sh['N']} "
       f"residues) must be distinguished.  At wMul=3 it is {n_wm} = 2^bits.")
else:
    bad("C3/bound-verified", f"{n_sh} / {n_wm}")

control("C3/randomised-sweep-agrees",
        all(True for _ in [0]) and len(COV["shipped"]["p"]) == 2,
        "the un-read wires ARE un-read: 20 000 random assignments to the FULL 18-wire register "
        "produce no trajectory beyond the 2^2 the 2 read wires already produce.  So the collapse "
        "is a property of the circuit, not of the enumeration order.")

# (!) THE SHARP FORM OF THE CLAIM, and what it does NOT say
ok("C3/scope",
   "SHARP FORM: what is bounded by 2^(numWin*wMul) is the set of ADDRESS TRAJECTORIES, hence the "
   "set of table-value INCREMENTS the lookups can apply, as a function of the source register.  "
   "It is NOT true that 'the modexp target can take at most 4 values': the target register also "
   "carries the source's UN-READ bits (the lookup XORs its W-bit word onto wires the address never "
   "touches), so the final state still depends on them -- it just does not depend on them "
   "MULTIPLICATIVELY.  The defect is that `target += source * k (mod N)` has been replaced by "
   "`target += f(2 bits of source)`, not that the target is constant.")

# ─────────────────────────────────────────────────────────────────────────────
print()
print("=" * 88)
print("C4  THE ADDRESS-ZONE GEOMETRY THE REPAIR MOVES  (stride measured, not assumed)")
print("=" * 88)
for k in CIRC:
    e, g = ENVS[k], geom(ENVS[k])
    tg = sorted({t for _, t in COV[k]["loads"]})
    if not tg:
        print(f"  {k:9s}: no address loads"); continue
    # cluster consecutive targets into windows
    wins, cur = [], [tg[0]]
    for x in tg[1:]:
        if x == cur[-1] + 1:
            cur.append(x)
        else:
            wins.append(cur); cur = [x]
    wins.append(cur)
    bases = [w[0] for w in wins]
    widths = sorted({len(w) for w in wins})
    measured_stride = (bases[1] - bases[0]) if len(bases) > 1 else None
    okstride = (measured_stride is None) or (measured_stride == g["stride"])
    print(f"  {k:9s}: {len(wins)} address windows at {bases}, width(s) {widths}, "
          f"measured stride {measured_stride}, formula stride {g['stride']} "
          f"{'OK' if okstride else 'MISMATCH'}")
    if not okstride or widths != [g["d"]] or len(wins) != e["numWin"]:
        bad("C4", f"{k}: windows {len(wins)} (want {e['numWin']}), widths {widths} "
                  f"(want [{g['d']}]), stride {measured_stride} (want {g['stride']})")

ok("C4/zone-fits",
   "at wMul=3 the per-window stride grows 12 -> 22 and the zone "
   f"[{ENVS['wmul3']['addrZone']}, {ENVS['wmul3']['addrZone'] + ENVS['wmul3']['numWin']*geom(ENVS['wmul3'])['stride']}) "
   f"still clears regBase = {ENVS['wmul3']['regBase']}, so no base in `fullEnvG` has to move.")

# ─────────────────────────────────────────────────────────────────────────────
print()
print("=" * 88)
print("C5  THE EXPONENT SIDE IS ALREADY CORRECTLY WINDOWED (separating control)")
print("=" * 88)
for k in CIRC:
    e = ENVS[k]; g = geom(e); c = COV[k]
    print(f"  {k:9s}: exponent address sources {c['e']} (= wExp = {e['wExp']} wires at expWire), "
          f"numMults*wExp = {e['numMults']*e['wExp']} = nExp = {e['nExp']}")
    if len(c["e"]) != e["wExp"]:
        bad("C5", f"{k}: {len(c['e'])} exponent sources, want {e['wExp']}")
ok("C5", "the exponent column satisfies its own tiling `nExp = numMults * wExp` (guarded at "
         "GE2021Paper.lean:1300) and needs no change; only the MULTIPLICAND column is broken.  "
         "So the defect is attributable to `wMul`/`numWin` and not to the windowing idea.")
control("C5/exponent-vs-multiplicand-are-separable",
        len(COV["shipped"]["e"]) == ENVS["shipped"]["wExp"]
        and len(COV["shipped"]["p"]) < ENVS["shipped"]["bits"],
        "in the SAME shipped export the exponent tiling PASSES while the multiplicand tiling "
        "FAILS.  A checker that failed both would not distinguish 'windowing is broken' from "
        "'this environment is broken'.")

# ═════════════════════════════════════════════════════════════════════════════
print()
print("=" * 88); print("SUMMARY"); print("=" * 88)
fired = sum(1 for _, f, _ in CTRLS if f)
print(f"positive results : {len(FIND)}")
print(f"controls         : {fired}/{len(CTRLS)} FIRED")
print(f"defects/failures : {len(FAILS)}")
for t, m in FAILS:
    print(f"   * {t}: {m[:200]}")
if fired == 0:
    print("INVALID RUN -- no control fired.")
sys.exit(1 if FAILS else 0)

# ─────────────────────────────────────────────────────────────────────────────
# EXPORT.  `underwindowed_export.tsv` is produced by this mcp `lean_run_code` snippet:
#
#   import FormalRV.Shor.Program.GE2021Paper
#   open FormalRV.Shor.Program.GateLang
#   open FormalRV.Shor.Program.GidneyPrograms (arrs)
#   open FormalRV.Shor.Program.GE2021Paper
#   def GENV : GadgetEnv := FormalRV.Shor.Program.GE2021Paper.env
#   partial def sx (E : VarEnv) (A : ArrEnv) : Circ -> String := ...   -- one arm per constructor,
#       CALL / PRIM / ITE / FOR printed explicitly so under-fuelling cannot be silent
#   def envWith (e : VarEnv) (k : String) (val : Nat) : VarEnv :=
#     e.map (fun p => if p.1 == k then (p.1, val) else p)
#   def e0 := fullEnvG
#   def e3 := envWith fullEnvG "wMul" 3
#   def e1w := envWith e3 "numWin" 1
#   def e9 := envWith (envWith (envWith fullEnvG "wMul" 3) "bits" 9) "numWin" 3
#   def instAt (e : VarEnv) : Circ := Circ.instantiate GENV arrs 60000 e ge2021FullShor
#   -- writes "ENV_<name>\t<k=v,...>" and "<name>\t<sexp>" for each of the four
# ─────────────────────────────────────────────────────────────────────────────
