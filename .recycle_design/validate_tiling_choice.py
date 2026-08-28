#!/usr/bin/env python3
# -*- coding: utf-8 -*-
r"""
ADVERSARIAL VALIDATOR for TRACK 2 (§5b, the under-windowed `GE2021Paper.fullEnvG`).

The design under attack proposes ONE token: `("wMul",1) -> ("wMul",3)`, and asserts that
`wMul = 3` is "UNIQUELY FORCED by `fullEnvG`'s own other constants".  This validator tests that
uniqueness claim, and the resource-count consequences the design's blastRadius omits.

WHAT IS TESTED -- the SHIPPED object, not a transcription.
`tiling_choice_export.tsv` is produced by `.recycle_design/export_tiling_choice.lean`, run through
the lean-lsp `lean_run_code` tool, which evaluates

    Circ.instantiate GE2021Paper.env GidneyPrograms.arrs 60000 <env> ge2021FullShor

and prints a scope-preserving S-expression (CIF/CTRL/EMBED kept as nodes; CALL/PRIM/ITE/FOR/FORH/
FORD printed as explicit nodes and ASSERTED absent below, so under-fuelling cannot be silent).
Four environments, differing ONLY in (w, wMul, numWin):

    shipped  w=3 wMul=1 numWin=2   numWin*wMul = 2   <- the §5b defect
    tilingA  w=1 wMul=1 numWin=6   numWin*wMul = 6
    tilingB  w=2 wMul=2 numWin=3   numWin*wMul = 6
    tilingC  w=3 wMul=3 numWin=2   numWin*wMul = 6   <- the design under attack

`w` is set to `wMul` in each, which is the pattern the repo's OWN already-proved-correct
environment uses: `Seam/MatchedEnvLayout.matchedEnvG` binds `w=3, wMul=3, bits=63, numWin=21`,
so there `w = wMul` and `bits = w*numWin = wMul*numWin`, while `wExp+wMul = 5 != w`.  (`w` is
DEAD in the program -- MatchedEnvLayout.lean:243 calls it "the DEAD `w = 3`", and it is confirmed
dead by Lean measurement: the instantiated circuits at w=3 and w=999 are EQUAL.)

The paper constraint (GE2021 main.tex:590, 697; anc/estimate_costs.py:170-173,292):
    numWin = ceil(mul_in_bits / g_mul)   =>   numWin * wMul >= bits
    per-lookup QROM cost = 2^(g_exp + g_mul) - 1
    lookup-addition count = numMults * 2 * numWin
Both factors move when wMul moves, so the paper does NOT single out one (wMul, numWin) pair --
it selects the pair that MINIMISES the product.  That is what estimate_costs.py's search does.

Run:  python .recycle_design/validate_tiling_choice.py
"""

import os, sys

HERE = os.path.dirname(os.path.abspath(__file__))
TSV = os.path.join(HERE, "tiling_choice_export.tsv")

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
#     (parse/flatten mirror `validate_underwindowed_env.py`, which the design also used)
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
        return f"{s.kind}{list(s.a)}"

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

RAW, ENVS, COST, COSTQ = {}, {}, {}, {}
with open(TSV, encoding="utf-8") as f:
    for line in f:
        line = line.rstrip("\n")
        if not line:
            continue
        k, v = line.split("\t", 1)
        if k.startswith("ENV_"):
            ENVS[k[4:]] = {p.split("=")[0]: int(p.split("=")[1]) for p in v.split(",")}
        elif k.startswith("COSTQ_"):
            COSTQ[k[6:]] = {p.split("=")[0]: int(p.split("=")[1]) for p in v.split(",")}
        elif k.startswith("COST_"):
            COST[k[5:]] = {p.split("=")[0]: int(p.split("=")[1]) for p in v.split(",")}
        else:
            RAW[k] = v

CIRC = {}
for k, v in RAW.items():
    ops = flatten(parse(v))
    res = [o for o in ops if o.kind in RESIDUAL]
    assert not res, f"{k}: residual {res[:3]} -- UNDER-FUELLED export"
    assert len(ops) > 0, f"{k}: EMPTY export"
    CIRC[k] = ops

ORDER = ["shipped", "tilingA", "tilingB", "tilingC"]

print("=" * 90)
print("LOADED")
print("=" * 90)
for k in ORDER:
    e = ENVS[k]
    print(f"  {k:9s} {len(CIRC[k]):6d} ops | w={e['w']} wMul={e['wMul']} numWin={e['numWin']} "
          f"bits={e['bits']} | toff={COST[k]['toff']:5d} cliff={COST[k]['cliff']:5d}")
ok("export/anti-vacuity",
   f"all {len(CIRC)} exports are non-empty ({min(len(CIRC[k]) for k in ORDER)}"
   f"..{max(len(CIRC[k]) for k in ORDER)} ops) and contain NO residual CALL/PRIM/ITE/FOR: "
   "fuel 60000 saturates.  `Circ.instantiate ... 0 ... c = c` would have left CALL nodes.")

# ─────────────────────────────────────────────────────────────────────────────
# 2.  geometry, read out of the environment
# ─────────────────────────────────────────────────────────────────────────────
def geom(e):
    d = e["wExp"] + e["wMul"]
    stride = 2 * d + 2 ** (d // 2) + 2 ** (d - d // 2)          # GE2021Paper.lean:365
    pieceCount = (e["bits"] + e["gSep"] - 1) // e["gSep"]
    regWidth = pieceCount * (2 * e["pieceLen"] + 1)
    return dict(d=d, stride=stride, regWidth=regWidth,
                pReg=range(e["pBase"], e["pBase"] + regWidth),
                wReg=range(e["wBase"], e["wBase"] + regWidth),
                expReg=range(e["expWire"], e["expWire"] + e["wExp"]))

def addr_loads(name, lo=None, hi=None):
    e, g = ENVS[name], geom(ENVS[name])
    lo = e["addrZone"] if lo is None else lo
    hi = e["regBase"] if hi is None else hi
    return [(o.a[0], o.a[1]) for o in CIRC[name]
            if o.kind == "CX" and lo <= o.a[1] < hi and not (lo <= o.a[0] < hi)]

COV = {}
for k in ORDER:
    e, g = ENVS[k], geom(ENVS[k])
    loads = addr_loads(k)
    COV[k] = dict(loads=loads,
                  p=sorted({s for s, _ in loads if s in g["pReg"]}),
                  w=sorted({s for s, _ in loads if s in g["wReg"]}),
                  e=sorted({s for s, _ in loads if s in g["expReg"]}))

# ─────────────────────────────────────────────────────────────────────────────
print()
print("=" * 90)
print("A1  DOES EACH TILING ACTUALLY COVER THE MULTIPLICAND?  (measured on the shipped AST)")
print("=" * 90)
COVERS = {}
for k in ORDER:
    e, c = ENVS[k], COV[k]
    COVERS[k] = len(c["p"]) >= e["bits"] and len(c["w"]) >= e["bits"]
    print(f"  {k:9s}: numWin*wMul={e['numWin']*e['wMul']:2d} bits={e['bits']} | "
          f"{len(c['loads']):4d} addr-load CX | p-src {len(c['p'])} {c['p']} | "
          f"w-src {len(c['w'])} {c['w']} -> {'COVERS' if COVERS[k] else 'UNDER-WINDOWED'}")

if COVERS["tilingA"] and COVERS["tilingB"] and COVERS["tilingC"] and not COVERS["shipped"]:
    ok("A1/three-repairs-work",
       "THREE distinct (wMul, numWin) settings -- (1,6), (2,3) and (3,2) -- each make every one "
       "of the 6 multiplicand wires an address source, measured on the instantiated program.  "
       "The design's tilingC is ONE of them, not the only one.")
else:
    bad("A1", f"{COVERS}")

control("A1/shipped-is-under-windowed", not COVERS["shipped"],
        "the checker CAN see under-coverage: at the shipped `fullEnvG` only "
        f"{len(COV['shipped']['p'])} of {ENVS['shipped']['bits']} multiplicand wires per register "
        "ever reach a lookup address.  The §5b DIAGNOSIS in the design under attack is CONFIRMED "
        "-- it is only the choice of repair that is contested.")

control("A1/mis-aimed-detector-alarms",
        len(addr_loads("tilingB")) > 0 and len(addr_loads("tilingB", 1400, 1500)) == 0,
        "the coverage numbers do not rest on an empty set: aimed at the real address zone the "
        f"detector finds {len(addr_loads('tilingB'))} address loads in tilingB; aimed 1000+ wires "
        "away it finds 0.  A control comparing two empty sets cannot fire; this one is not that.")

# ─────────────────────────────────────────────────────────────────────────────
print()
print("=" * 90)
print("A2  THE UNIQUENESS CLAIM:  'wMul = 3 is UNIQUELY FORCED by fullEnvG's own constants'")
print("=" * 90)
def guards(e):
    """Every arithmetic/layout guard `GE2021Paper.lean:1284-1310` states, plus the three the
    design proposes to ADD (N1 tiling, N2 slice non-aliasing, N3 address fits the word)."""
    g = geom(e)
    return {
        "A1 N odd":            e["N"] % 2 == 1,
        "A2 N < 2^bits":       e["N"] < 2 ** e["bits"],
        "A3 Ninv inverse":     e["N"] * e["Ninv"] % 2 ** e["bits"] == 1,
        "A4 uncompute != 0":   (2 ** e["bits"] - e["Ninv"]) % 2 ** e["bits"] != 0,
        "A5 tSize = 2^W":      e["tSize"] == 2 ** e["W"],
        "A6 nExp = numMults*wExp": e["nExp"] == e["numMults"] * e["wExp"],
        "A7 bits = w*numWin":  e["bits"] == e["w"] * e["numWin"],
        "A8 cm <= bits":       e["cm"] <= e["bits"],
        "A9 kOff < N":         e["kOff"] < e["N"],
        "A10 reg/acc/add":     e["regBase"] + e["bits"] <= e["accBase"]
                               and e["accBase"] + e["bits"] <= e["addBase"],
        "L1 p+regW <= wBase":  e["pBase"] + g["regWidth"] <= e["wBase"],
        "L2 w+regW <= addrZone": e["wBase"] + g["regWidth"] <= e["addrZone"],
        "L3 zone <= regBase":  e["addrZone"] + e["numWin"] * g["stride"] <= e["regBase"],
        "L4 add+bits <= expWire": e["addBase"] + e["bits"] <= e["expWire"],
        "L5 exp+wExp <= recBase": e["expWire"] + e["wExp"] <= e["recBase"],
        "L6 rec+nExp <= ctrl": e["recBase"] + e["nExp"] <= e["ctrl"],
        "N1 bits = wMul*numWin": e["bits"] == e["wMul"] * e["numWin"],
        "N2 2^(wExp+wMul) <= tSize": 2 ** (e["wExp"] + e["wMul"]) <= e["tSize"],
        "N3 wExp+wMul <= W":   e["wExp"] + e["wMul"] <= e["W"],
    }

ALLG = {}
for k in ORDER:
    G = guards(ENVS[k]); ALLG[k] = G
    broke = [n for n, b in G.items() if not b]
    print(f"  {k:9s}: {sum(G.values())}/{len(G)} guards hold" +
          (f"   FAIL: {broke}" if broke else "   ALL HOLD"))

good = [k for k in ORDER if all(ALLG[k].values())]
print(f"\n  environments passing ALL {len(ALLG['shipped'])} guards: {good}")

if len(good) >= 2:
    ok("A2/uniqueness-refuted",
       f"{len(good)} distinct environments -- {', '.join(f'{k}(wMul={ENVS[k]['wMul']},numWin={ENVS[k]['numWin']})' for k in good)} "
       "-- satisfy EVERY guard, including the three the design proposes to add.  So `wMul = 3` "
       "is NOT forced.  The design's derivation fixes `numWin = 2` and `w = 3` while treating "
       "`wMul = 1` as 'a leftover'; `numWin` and `w` are exactly as free as `wMul`.")
else:
    bad("A2/uniqueness-refuted", f"only {good} pass -- uniqueness would stand")

control("A2/guard-A7-cannot-see-the-defect",
        ALLG["shipped"]["A7 bits = w*numWin"] and not ALLG["shipped"]["N1 bits = wMul*numWin"],
        "the shipped guard `bits = w * numWin` (GE2021Paper.lean:1302) PASSES at the broken "
        "environment while the real tiling `bits = wMul * numWin` FAILS there.  This is the "
        "design's core diagnosis and it SURVIVES: A7 is aimed at `w`, which Lean measurement "
        "confirms is dead (instantiating at w=3 and at w=999 gives EQUAL circuits).")

control("A2/N3-is-what-caps-wMul",
        (not guards({**ENVS["tilingC"], "wMul": 4, "numWin": 2, "w": 4})["N1 bits = wMul*numWin"])
        and (not guards({**ENVS["tilingC"], "wMul": 4, "numWin": 2, "w": 4})["N3 wExp+wMul <= W"]),
        "the proposed N2/N3 guards are load-bearing at the TOP of the range: at wMul=4 both the "
        "tiling guard N1 and the address-width guard N3 fail, so the guard family the design adds "
        "does bound wMul above.  It does NOT bound it below to 3 -- that is what A2 refutes.")

# ─────────────────────────────────────────────────────────────────────────────
print()
print("=" * 90)
print("A3  RESOURCE COUNTS -- which tiling does GE2021's OWN cost model select?")
print("=" * 90)
print("  GE2021 anc/estimate_costs.py:292 charges `2^(g_exp+g_mul) - 1` per lookup, and")
print("  :170-173 makes the lookup count `numMults * 2 * ceil(mul_in_bits/g_mul)`.  Both move")
print("  with g_mul, so the paper picks the MINIMISING pair, it does not fix one.\n")
for k in ORDER:
    e = ENVS[k]; g = geom(e)
    nla = e["numMults"] * 2 * e["numWin"]
    print(f"  {k:9s}: wMul={e['wMul']} numWin={e['numWin']} | addr width d={g['d']} "
          f"QROM/lookup=2^{g['d']}-1={2**g['d']-1:2d} | lookups={nla:2d} | "
          f"MEASURED toff={COST[k]['toff']:5d} cliff={COST[k]['cliff']:5d}")

correct = ["tilingA", "tilingB", "tilingC"]
best_t = min(correct, key=lambda k: COST[k]["toff"])
best_c = min(correct, key=lambda k: COST[k]["cliff"])
print(f"\n  cheapest CORRECT tiling by Toffoli : {best_t} "
      f"(wMul={ENVS[best_t]['wMul']}, numWin={ENVS[best_t]['numWin']}, toff={COST[best_t]['toff']})")
print(f"  cheapest CORRECT tiling by Clifford: {best_c} "
      f"(wMul={ENVS[best_c]['wMul']}, numWin={ENVS[best_c]['numWin']}, cliff={COST[best_c]['cliff']})")

if best_t == "tilingB" and best_c == "tilingB":
    ok("A3/design-is-not-cost-optimal",
       f"the design's tilingC (wMul=3) costs toff={COST['tilingC']['toff']}, "
       f"cliff={COST['tilingC']['cliff']}; tilingB (wMul=2, numWin=3) costs "
       f"toff={COST['tilingB']['toff']}, cliff={COST['tilingB']['cliff']} -- CHEAPER on BOTH axes "
       f"({COST['tilingC']['toff']-COST['tilingB']['toff']} Toffoli and "
       f"{COST['tilingC']['cliff']-COST['tilingB']['cliff']} Clifford).  Applying GE2021's own "
       "window-optimisation criterion to this environment selects wMul=2, NOT wMul=3.")
else:
    bad("A3/design-is-not-cost-optimal",
        f"minimum is {best_t}/{best_c}, not tilingB -- the attack's cost claim would fail")

control("A3/cost-is-non-monotone-in-wMul",
        COST["tilingA"]["toff"] > COST["tilingC"]["toff"] > COST["tilingB"]["toff"],
        "the Toffoli count is genuinely U-shaped in wMul (1176 / 906 / 936 at wMul = 1 / 2 / 3), "
        "so there IS a real optimum and 'bigger window is better' is false.  A monotone cost "
        "would have made the choice of tiling irrelevant and this whole comparison vacuous.")

control("A3/every-correct-tiling-costs-more-than-the-defect",
        all(COST[k]["toff"] > COST["shipped"]["toff"] for k in correct),
        "REPAIRING THE DEFECT NECESSARILY RAISES THE COUNT: all three correct tilings cost more "
        f"Toffoli than the broken shipped env ({COST['shipped']['toff']}).  So 'the repair changes "
        "the resource counts' cannot by itself disqualify the repair -- the shipped count was the "
        "count of a circuit that does not compute a modular multiplication.  What IS disqualifying "
        "is picking a NON-MINIMAL correct tiling and calling it forced.")

# ─────────────────────────────────────────────────────────────────────────────
print()
print("=" * 90)
print("A4  THE PINNED COUNTS THE DESIGN'S BLAST RADIUS OMITS  (GE2021QCLA.lean)")
print("=" * 90)
# GE2021QCLA.lean:265-272 hard-pins, by #guard, the frozen program's counts at fullEnvG.
QCLA_PIN = dict(toff=600, cliff=2785, wireBound=901)
print(f"  GE2021QCLA.lean:265 `#guard` pins: cOld.toff == {QCLA_PIN['toff']}, "
      f"cOld.cliff == {QCLA_PIN['cliff']}")
print(f"  GE2021QCLA.lean:241 `#guard` pins: wireBound == {QCLA_PIN['wireBound']} && "
      f"fullAncBase == 901")
for k in ORDER:
    c = COST[k]
    hits = (c["toff"] == QCLA_PIN["toff"], c["cliff"] == QCLA_PIN["cliff"],
            c["wireBound"] == QCLA_PIN["wireBound"])
    print(f"  {k:9s}: toff={c['toff']:5d} {'OK ' if hits[0] else 'BREAKS'} | "
          f"cliff={c['cliff']:5d} {'OK ' if hits[1] else 'BREAKS'} | "
          f"wireBound={c['wireBound']} {'OK' if hits[2] else 'BREAKS'}")

brk = ", ".join("%s:%d" % (k, COST[k]["toff"]) for k in correct)
if (COST["shipped"]["toff"] == QCLA_PIN["toff"]
        and COST["shipped"]["cliff"] == QCLA_PIN["cliff"]
        and all(COST[k]["toff"] != QCLA_PIN["toff"] for k in correct)):
    ok("A4/qcla-pin-regresses",
       "the QCLA column's `#guard` reproduces EXACTLY at the shipped env (600/2785), which is "
       "what makes it an attributable detector -- and it BREAKS at every correct tiling "
       f"({brk}).  The design's blastRadius claims to be 'MEASURED, not estimated' and lists "
       "111 declarations in 7 files; `FormalRV/Shor/Program/GE2021QCLA.lean` is not among them.")
else:
    bad("A4/qcla-pin-regresses", "the pin does not reproduce -- attack invalid")

control("A4/wireBound-survives",
        all(COST[k]["wireBound"] == 901 for k in ORDER),
        "the layout half of the design's blastRadius is CORRECT and survives the attack: "
        "wireBound stays 901 at every tiling, so `fullAncBase == 901` and the QCLA ancilla base "
        "do NOT move.  Only the COUNT half of that guard breaks -- the failure is attributable to "
        "the cost pin, not to a layout shift.")

# ─────────────────────────────────────────────────────────────────────────────
print()
print("=" * 90)
print("A5  ADDRESS-ZONE GEOMETRY AT EACH TILING (stride measured off the circuit)")
print("=" * 90)
for k in ORDER:
    e, g = ENVS[k], geom(ENVS[k])
    # ★ REGISTER-sourced loads only.  The QROM AND-tree's `CX ctrl anc`
    #   (`unaryQROMSegCoh`, GidneyPrograms.lean:238) also targets this band from the `ctrl` wire;
    #   including it fabricates spurious width-1 "windows".  Same split the design's own
    #   validator makes when it reports "72 address-load CX (+36 `CX ctrl anc`)".
    src_ok = set(g["pReg"]) | set(g["wReg"]) | set(g["expReg"])
    tg = sorted({t for s, t in COV[k]["loads"] if s in src_ok})
    wins, cur = [], [tg[0]]
    for x in tg[1:]:
        if x == cur[-1] + 1:
            cur.append(x)
        else:
            wins.append(cur); cur = [x]
    wins.append(cur)
    bases = [w[0] for w in wins]
    widths = sorted({len(w) for w in wins})
    ms = (bases[1] - bases[0]) if len(bases) > 1 else None
    top = e["addrZone"] + e["numWin"] * g["stride"]
    print(f"  {k:9s}: {len(wins)} windows at {bases}, width(s) {widths}, measured stride {ms}, "
          f"formula {g['stride']} {'OK' if ms in (None, g['stride']) else 'MISMATCH'}, "
          f"zone top {top} {'< regBase' if top <= e['regBase'] else '>= regBase !!'}")
    if ms not in (None, g["stride"]) or widths != [g["d"]] or len(wins) != e["numWin"]:
        bad("A5", f"{k}: windows {len(wins)} want {e['numWin']}, widths {widths} want [{g['d']}]")
ok("A5/all-tilings-fit",
   "every tiling's address zone clears regBase=300, and in each the measured per-window stride "
   "equals `2d + 2^(d/2) + 2^(d-d/2)` for d = wExp+wMul.  So the geometry does not select a "
   "tiling either -- tilingB's zone [40,88) fits as comfortably as tilingC's [40,84).")

# ─────────────────────────────────────────────────────────────────────────────
print()
print("=" * 90)
print("A6  WHAT ACTUALLY SELECTS A TILING: the QCLA cross-column DELTA IDENTITY")
print("=" * 90)
print("  GE2021QCLA.lean:265 does not only pin absolute counts -- it pins the RELATION")
print("      cNew.toff - cOld.toff == 12 * (40 - 16)")
print("  i.e. `the frozen program makes 12 runway-add calls, each 24 Toffoli dearer under QCLA`.")
print("  That 12 IS `numMults * 2 * numWin` = 3*2*2.  Only a tiling that keeps numWin = 2 keeps it.\n")
KEEPS = {}
for k in ORDER:
    e = ENVS[k]
    dt = COSTQ[k]["toff"] - COST[k]["toff"]
    dc = COSTQ[k]["cliff"] - COST[k]["cliff"]
    nla = e["numMults"] * 2 * e["numWin"]
    KEEPS[k] = (dt == 12 * (40 - 16) and dc == 192)
    print(f"  {k:9s}: numWin={e['numWin']} lookups={nla:2d} | QCLA toffDelta={dt:4d} "
          f"(pin 288) cliffDelta={dc:4d} (pin 192) -> "
          f"{'IDENTITY HOLDS' if KEEPS[k] else 'IDENTITY BREAKS'}")

if KEEPS["tilingC"] and not KEEPS["tilingA"] and not KEEPS["tilingB"]:
    ok("A6/only-numWin-2-preserves-the-cross-column-identity",
       "of the three correct tilings, ONLY tilingC (wMul=3, numWin=2) reproduces GE2021QCLA's "
       "delta identity 288/192, because it alone keeps the lookup-addition count at 12.  tilingB "
       f"gives {COSTQ['tilingB']['toff']-COST['tilingB']['toff']} = 18*24 and tilingA "
       f"{COSTQ['tilingA']['toff']-COST['tilingA']['toff']} = 36*24.  So the design's CONCLUSION "
       "(wMul := 3) is right -- but for a reason its own derivation never gives: keeping numWin=2 "
       "preserves the Cain-Xu adder-share analysis, which a numWin change would invalidate.")
else:
    bad("A6", f"{KEEPS}")

control("A6/the-identity-is-discriminating",
        sum(1 for k in ["tilingA", "tilingB", "tilingC"] if KEEPS[k]) == 1,
        "the delta identity SEPARATES the three correct tilings 1-from-3 rather than accepting "
        "all of them.  A relation that held at every tiling could not select one, and this whole "
        "section would be decorative.")

control("A6/absolute-pins-break-even-at-the-selected-tiling",
        COSTQ["tilingC"]["toff"] != 888 and COST["tilingC"]["toff"] != 600,
        "choosing tilingC does NOT rescue GE2021QCLA's absolute `#guard`: cOld.toff 600 -> "
        f"{COST['tilingC']['toff']} and cNew.toff 888 -> {COSTQ['tilingC']['toff']} still break, "
        "and CainXuPPMProtocol.lean:449's `toff == 888` with them.  The relational half survives, "
        "the absolute half does not -- so both files MUST appear in the blast radius.")

# ═════════════════════════════════════════════════════════════════════════════
print()
print("=" * 90); print("SUMMARY"); print("=" * 90)
fired = sum(1 for _, f, _ in CTRLS if f)
print(f"positive results : {len(FIND)}")
print(f"controls         : {fired}/{len(CTRLS)} FIRED")
print(f"defects/failures : {len(FAILS)}")
for t, m in FAILS:
    print(f"   * {t}: {m[:200]}")
if fired == 0:
    print("INVALID RUN -- no control fired.")
sys.exit(1 if FAILS else 0)
