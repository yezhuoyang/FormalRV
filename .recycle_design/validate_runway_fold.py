#!/usr/bin/env python3
"""
validate_runway_fold.py — TRACK A numeric validation of the paper-mandated runway fold
(main.tex:678-682 + fig:temp-register-fold, estimate_costs.py:167-170).

Subject: the SHIPPED, INSTANTIATED objects exported out of Lean by
`.recycle_design/export_runway_fold.lean` at `GE2021Paper.fullEnvG`.

Everything below runs on those instruction lists; nothing is a Python transcription.
"""
import itertools
import random
import sys
from collections import defaultdict
from fractions import Fraction

FAIL, FIRED = [], []


def chk(t, c, m, x=""):
    if not c:
        FAIL.append(t)
    print(f"  [{'PASS' if c else 'FAIL'}] {t:<7} {m}" + (f"   {x}" if x else ""))
    return c


def control(t, fires, m, x=""):
    (FIRED if fires else FAIL).append(t)
    print(f"  [{'PASS' if fires else 'FAIL'}] {t:<7} NEG CTRL "
          f"{'FIRED' if fires else 'DID NOT FIRE'}: {m}" + (f"   {x}" if x else ""))
    return fires


def hdr(s):
    print("\n" + "=" * 94 + f"\n{s}\n" + "=" * 94)


def note(s):
    print(f"  [MEAS] {s}")


# ============================================================ S-expression parser
def tokenize(s):
    return s.replace("(", " ( ").replace(")", " ) ").split()


def parse(tokens, i=0):
    out = []
    while i < len(tokens) and tokens[i] != ")":
        assert tokens[i] == "(", tokens[i:i + 5]
        i += 1
        head = tokens[i]; i += 1
        if head in ("CIF", "CTRL"):
            c = int(tokens[i]); i += 1
            body, i = parse(tokens, i)
            assert tokens[i] == ")"; i += 1
            out.append((head, c, body))
        else:
            arity = {"X": 1, "CX": 2, "CCX": 3, "H": 1, "RZ": 2, "MEAS": 2}[head]
            args = [int(tokens[i + j]) for j in range(arity)]
            i += arity
            assert tokens[i] == ")"; i += 1
            out.append(tuple([head] + args))
    return out, i


def peephole(prog):
    """`H q ; CX c q ; H q` == CZ c q (a COHERENT conjugation, not a measurement)."""
    out, i = [], 0
    while i < len(prog):
        n = prog[i]
        if (n[0] == "H" and i + 2 < len(prog)
                and prog[i + 1][0] == "CX" and prog[i + 1][2] == n[1]
                and prog[i + 2] == ("H", n[1])):
            out.append(("CZ", prog[i + 1][1], n[1])); i += 3; continue
        out.append((n[0], n[1], peephole(n[2])) if n[0] in ("CIF", "CTRL") else n)
        i += 1
    return out


def touched(prog, acc=None):
    acc = set() if acc is None else acc
    for n in prog:
        if n[0] in ("CIF", "CTRL"):
            acc.add(n[1]); touched(n[2], acc)
        elif n[0] == "RZ":
            acc.add(n[1])
        elif n[0] in ("MEAS", "CX", "CZ"):
            acc.update(n[1:3])
        elif n[0] == "CCX":
            acc.update(n[1:4])
        else:
            acc.add(n[1])
    return acc


def load(path):
    out, lines = {}, open(path).read().split("\n")
    for i, l in enumerate(lines):
        if l.startswith("#"):
            out[l[1:].strip()] = peephole(parse(tokenize(lines[i + 1][1:]))[0])
    return out


# ==================================================================== simulator
class Sim:
    def __init__(self, rng, ctrlwire=900):
        self.st = defaultdict(int)
        self.ph = Fraction(0)
        self.rng = rng
        self.reads = []
        self.ctrlwire = ctrlwire

    def run(self, prog):
        for n in prog:
            h = n[0]
            if h == "CCX":
                if n[1] == self.ctrlwire and n[3] == n[2] + 3:
                    ab = n[2] - 2
                    self.reads.append((ab, self.st[ab] + 2 * self.st[ab + 1] + 4 * self.st[ab + 2]))
                self.st[n[3]] ^= self.st[n[1]] & self.st[n[2]]
            elif h == "X":
                self.st[n[1]] ^= 1
            elif h == "CX":
                self.st[n[2]] ^= self.st[n[1]]
            elif h == "CZ":
                self.ph += self.st[n[1]] & self.st[n[2]]
            elif h == "H":
                v = self.st[n[1]]
                s = self.rng.randint(0, 1)
                self.st[n[1]] = s
                self.ph += v * s
            elif h == "RZ":
                if self.st[n[1]]:
                    self.ph -= Fraction(1, 2 ** n[2])
            elif h == "MEAS":
                pass
            elif h == "CIF":
                if self.st[n[1]]:
                    self.run(n[2])
            elif h == "CTRL":
                if self.st[n[1]]:
                    self.run(n[2])
        return self


def run_on(prog, st0, seed=7, ctrl=1):
    s = Sim(random.Random(seed))
    s.st.update(st0)
    s.st[900] = ctrl
    s.run(prog)
    return s


# ============================================== the shipped fullEnvG runway layout
GSEP, PIECELEN, NPIECE, BITS = 3, 4, 2, 6
GPAD = PIECELEN - GSEP                 # 1
STRIDE = 2 * PIECELEN + 1              # 9
PB, WB = 0, 20
ANC_P, ANC_W = PB + NPIECE * STRIDE, WB + NPIECE * STRIDE     # 18, 38


def val_w(base, p, k):   return base + p * STRIDE + 2 * k + 1
def add_w(base, p, k):   return base + p * STRIDE + 2 * k + 2
def cin_w(base, p):      return base + p * STRIDE
def fold_cin(base, p):   return base + NPIECE * STRIDE + 2 * p
def fold_cout(base, p):  return base + NPIECE * STRIDE + 2 * p + 1


VAL_WIRES = [val_w(PB, p, k) for p in range(NPIECE) for k in range(PIECELEN)]


def encode(st, base, x):
    """Write the 2*PIECELEN value bits of the runway register (redundant encoding)."""
    for p in range(NPIECE):
        for k in range(PIECELEN):
            st[val_w(base, p, k)] = (x >> (p * PIECELEN + k)) & 1


def X_true(st, base):
    """The value the runway encoding represents: sum_p 2^(gSep*p) * piece_p."""
    return sum(st[val_w(base, p, k)] << (GSEP * p + k)
               for p in range(NPIECE) for k in range(PIECELEN))


def iteration_set_folded(base):
    """The qubits a multiply-add must iterate over AFTER the fold, with their weights.

    main.tex:700-703 -- the n main qubits, the coset padding (= the TOP runway), and the
    reduced runway qubits.  The INTERIOR runway registers are excluded: their value has been
    added into the register."""
    s = []
    for p in range(NPIECE):
        hi = PIECELEN if p == NPIECE - 1 else GSEP     # top piece keeps its padding
        for k in range(hi):
            s.append((val_w(base, p, k), GSEP * p + k))
    for p in range(NPIECE - 1):
        s.append((fold_cout(base, p), GSEP * (p + 1) + GPAD))
    return s


def iteration_set_unfolded(base):
    return [(val_w(base, p, k), GSEP * p + k)
            for p in range(NPIECE) for k in range(PIECELEN)]


def X_of_set(st, s):
    return sum(st[w] << e for w, e in s)


# ==================================================================== the checks
B = load(sys.argv[1] if len(sys.argv) > 1 else ".recycle_design/runway_fold_export.txt")

hdr("M0  ANCILLA ROOM -- the fold's ancillas must not collide with the shipped program")
tm = touched(B["modexpShipped"])
note(f"gModExpRwLoaded touches {len(tm)} wires; min={min(tm)} max={max(tm)}")
free = sorted(w for w in range(0, 64) if w not in tm)
note(f"free wires below the address zone: {free}")
chk("M0a", all(w not in tm for w in (18, 19)),
    f"p-register fold ancillas {{18,19}} = [pBase+pieceCount*(2*pieceLen+1), +2) are UNTOUCHED")
chk("M0b", all(w not in tm for w in (38, 39)),
    f"w-register fold ancillas {{38,39}} are UNTOUCHED")
chk("M0c", 40 in tm and 17 in tm and 37 in tm,
    "and they sit in the EXACT gap: wBase=20 is 18+2, addrZone=40 is 38+2 (zero slack)")

hdr("M1  REUSE -- the strided chains reduce to the SHIPPED relocMajChain/relocUmaChainRev")
chk("M1a", B["relocMajRef"] == B["relocMajFold"],
    f"foldMajChain n acc 1 add 1 (add+n) == relocMajChain n acc add, gate for gate "
    f"({len(B['relocMajRef'])} gates)")
chk("M1b", B["relocUmaRef"] == B["relocUmaFold"],
    f"foldUmaChainRev n acc 1 add 1 (add+n) == relocUmaChainRev n acc add "
    f"({len(B['relocUmaRef'])} gates)")

hdr("M2  runwayFoldOut IS THE EXACT REVERSAL of runwayFoldIn (syntactic)")
for nm in ("P", "W", "Big", "Perturb"):
    a, b = B["foldIn" + nm], B["foldOut" + nm]
    chk("M2" + nm[0], list(reversed(a)) == b,
        f"foldOut{nm} == reverse(foldIn{nm})  ({len(a)} gates; every gate X/CX/CCX is self-inverse)")
chk("M2z", B["foldInZero"] == [],
    "gPad = 0 (pieceLen = gSep) emits NOTHING -- no phantom CX at the truncated index")

hdr("M3  foldOut o foldIn = IDENTITY, exhaustively on every wire the fold touches")
tw = sorted(touched(B["foldInP"]))
note(f"runwayFoldIn(pBase) touches wires {tw}")
rng = random.Random(11)
bad = 0
for bits in itertools.product([0, 1], repeat=len(tw)):
    for trial in range(4):
        st = {w: rng.randint(0, 1) for w in range(0, 20)}
        st.update(dict(zip(tw, bits)))
        before = dict(st)
        s = run_on(B["foldInP"] + B["foldOutP"], st)
        after = {w: s.st[w] for w in before}
        if after != before:
            bad += 1
chk("M3a", bad == 0,
    f"identity on all 2^{len(tw)} states of {{{','.join(map(str,tw))}}} x 4 random frames "
    f"({2**len(tw)*4} runs)")

hdr("M4  THE FOLD PRESERVES THE ENCODED VALUE while emptying the interior runways")
IS_F, IS_U = iteration_set_folded(PB), iteration_set_unfolded(PB)
note(f"unfolded iteration set: {len(IS_U)} qubits {IS_U}")
note(f"folded   iteration set: {len(IS_F)} qubits {IS_F}")
bad, seen = [], set()
for x in range(1 << (NPIECE * PIECELEN)):
    st = defaultdict(int)
    encode(st, PB, x)
    xt = X_true(st, PB)
    s = run_on(B["foldInP"], st)
    seen.add(xt)
    if X_of_set(s.st, IS_F) != xt:
        bad.append((x, xt, X_of_set(s.st, IS_F)))
chk("M4a", not bad,
    f"X(folded iteration set) == X(register) for ALL {1 << (NPIECE*PIECELEN)} source states "
    f"({len(seen)} distinct values)", "" if not bad else f"first {bad[0]}")

bad = [x for x in range(1 << (NPIECE * PIECELEN))
       if (lambda st: (encode(st, PB, x), run_on(B["foldInP"], st))[1].st[fold_cin(PB, 0)])(defaultdict(int))]
chk("M4b", not bad, "the fold's carry-IN ancilla is returned to |0> on every source state")

bad = []
for x in range(1 << (NPIECE * PIECELEN)):
    st = defaultdict(int); encode(st, PB, x)
    s = run_on(B["foldInP"], st)
    for p in range(NPIECE - 1):
        for k in range(GSEP, PIECELEN):
            if s.st[val_w(PB, p, k)] != st[val_w(PB, p, k)]:
                bad.append((x, p, k))
chk("M4c", not bad,
    "the interior runway REGISTERS are PRESERVED (the fold is an ADD, the runway is the addend) "
    "-- which is why -r_i undoes it")

hdr("M5  THE SAME, at a DIFFERENT (gPad=3, pieceCount=3) instance -- not a fullEnvG accident")
GS2, PL2, NP2 = 2, 5, 3
ST2 = 2 * PL2 + 1
GP2 = PL2 - GS2
vw2 = lambda p, k: 0 + p * ST2 + 2 * k + 1
cout2 = lambda p: 33 + 2 * p + 1
IS2 = ([(vw2(p, k), GS2 * p + k) for p in range(NP2) for k in range(GS2 if p < NP2 - 1 else PL2)]
       + [(cout2(p), GS2 * (p + 1) + GP2) for p in range(NP2 - 1)])
bad = 0
for x in range(1 << (NP2 * PL2)):
    st = defaultdict(int)
    for p in range(NP2):
        for k in range(PL2):
            st[vw2(p, k)] = (x >> (p * PL2 + k)) & 1
    xt = sum(st[vw2(p, k)] << (GS2 * p + k) for p in range(NP2) for k in range(PL2))
    s = run_on(B["foldInBig"], st)
    if sum(s.st[w] << e for w, e in IS2) != xt:
        bad += 1
chk("M5a", bad == 0,
    f"bits=6 gSep=2 pieceLen=5 (gPad=3, 3 pieces, 2 interior runways): value preserved on all "
    f"{1 << (NP2*PL2)} states")
bad = 0
for _ in range(4000):
    st = {w: rng.randint(0, 1) for w in range(0, 40)}
    before = dict(st)
    s = run_on(B["foldInBig"] + B["foldOutBig"], st)
    if {w: s.st[w] for w in before} != before:
        bad += 1
chk("M5b", bad == 0, "foldOutBig o foldInBig = identity on 4000 random 40-wire frames")

hdr("NEGATIVE CONTROLS -- each must BREAK a check that passed above")
bad = 0
for x in range(1 << (NPIECE * PIECELEN)):
    st = defaultdict(int); encode(st, PB, x)
    xt = X_true(st, PB)
    s = run_on(B["foldInPerturb"], st)
    if X_of_set(s.st, IS_F) != xt:
        bad += 1
control("NC1", bad > 0,
        "fold accumulator band moved by ONE WIRE (10 -> 11, an ADDEND wire): M4a breaks",
        f"{bad}/256 source states now mis-encode")

bad = 0
for x in range(1 << (NPIECE * PIECELEN)):
    st = defaultdict(int); encode(st, PB, x)
    before = dict(st)
    s = run_on(B["foldInP"], st)               # NO foldOut
    if {w: s.st[w] for w in before} != before or s.st[fold_cout(PB, 0)]:
        bad += 1
control("NC2", bad > 0,
        "DROP the unfold: the source register / runway ancilla are NOT restored",
        f"{bad}/256 source states left dirty")

bad = 0
for x in range(1 << (NPIECE * PIECELEN)):
    st = defaultdict(int); encode(st, PB, x)
    xt = X_true(st, PB)
    s = run_on(B["foldInP"], st)
    if X_of_set(s.st, IS_U) != xt:            # iteration set NOT updated
        bad += 1
control("NC3", bad > 0,
        "fold applied but the iteration set still INCLUDES the interior runway: the value "
        "is DOUBLE-COUNTED", f"{bad}/256 source states wrong")

# the whole lookup-add, with and without the unfold
for nm, blk in (("laFold0", "laFold0"), ("laFoldNoOut0", "laFoldNoOut0")):
    dirty = 0
    for x in range(1 << (NPIECE * PIECELEN)):
        st = defaultdict(int); encode(st, PB, x)
        before = {w: st[w] for w in range(0, 20)}
        s = run_on(B[blk], st, seed=3)
        if {w: s.st[w] for w in range(0, 20)} != before:
            dirty += 1
    note(f"{nm}: source register+ancillas NOT restored on {dirty}/256 states")
    if nm == "laFold0":
        chk("M6a", dirty == 0, "gLaRwAtLoadedFold returns the SOURCE register and both fold "
                               "ancillas to their input state")
    else:
        control("NC4", dirty > 0, "gLaRwAtLoadedFoldNoOut (unfold deleted) leaves the source "
                                  "register dirty", f"{dirty}/256")

hdr("M6b THE PAPER'S PLACEMENT: one fold per MULTIPLY-ADD (main.tex:680), not per lookup-add")
dirty = 0
for x in range(1 << (NPIECE * PIECELEN)):
    st = defaultdict(int); encode(st, PB, x)
    before = {w: st[w] for w in range(0, 20)}
    s = run_on(B["maFoldMA"], st, seed=3)
    if {w: s.st[w] for w in range(0, 20)} != before:
        dirty += 1
chk("M6b", dirty == 0,
    "gMultiplyAddRwLoadedFoldMA (fold bracketing the WHOLE numWin loop) restores the source "
    "register and both fold ancillas on all 256 states")
t1 = touched(B["maFoldMA"]); t2 = touched(B["maFoldMApass1"])
chk("M6c", {18, 19} <= t1 and {18, 19} & t2 == set() and {38, 39} <= t2,
    "pass 0 folds pBase (ancillas 18,19); pass 1 folds wBase (ancillas 38,39) -- the fold "
    "follows the INPUT FACTOR, main.tex:680 'instead of the target'")
chk("M6d", len(B["maFoldMA"]) - len(B["maBase"])
          == 2 * len(B["foldInP"]),
    f"the multiply-add-level fold adds exactly one foldIn + one foldOut "
    f"({len(B['maFoldMA']) - len(B['maBase'])} gates), vs "
    f"{len(B['maFold']) - len(B['maBase'])} for the per-lookup-addition placement "
    f"(numWin={2}x more)")

hdr("M7  *** THE E2 HYPOTHESIS: does a CONTIGUOUS copyWindowTo read the folded register?")
srcreads = sorted({n[1] for n in B["maBase"] if n[0] == "CX" and 40 <= n[2] < 64 and n[1] < 40})
note(f"wires of the SOURCE register that `copyWindowTo` loads into the address zone: {srcreads}")
note(f"the folded iteration set is {sorted(w for w, _ in IS_F)}")
note(f"wire 0 = pBase+0*(2*pieceLen+1) is the piece-0 Cuccaro CARRY-IN ancilla, not a value wire")
chk("M7a", set(srcreads) != {w for w, _ in IS_F},
    "MEASURED: the contiguous read does NOT enumerate the folded iteration set")

# how many distinct addresses can the source drive, over ALL source states?
for blk in ("maBase", "maFoldMA"):
    addrs = set()
    for x in range(1 << (NPIECE * PIECELEN)):
        st = defaultdict(int); encode(st, PB, x)
        s = run_on(B[blk], st, seed=5)
        addrs.add(tuple(a for _, a in s.reads))
    note(f"{blk}: QROM address tuples over all 256 source states -> {len(addrs)} distinct "
         f"{sorted(addrs)}")
    chk("M7b" if blk == "maBase" else "M7c", len(addrs) == 2,
        f"{blk}: the whole multiply-add's address takes only {len(addrs)} values over 256 "
        f"source states (2^8 states -> 2 addresses)")

hdr("M8  RESOURCE -- the fold's charge, against estimate_costs.py:167-170")
def cost(prog):
    t = c = 0
    for n in prog:
        if n[0] == "CCX": t += 1
        elif n[0] in ("CIF", "CTRL"):
            a, b = cost(n[2]); t += a; c += b + 1
        else: c += 1
    return t, c
for nm in ("laBase0", "maBase", "maFoldMA", "maFold", "foldInP", "foldOutP", "foldInBig"):
    t, c = cost(B[nm])
    note(f"{nm:<12} toffoli={t:<4} other={c}")
tb, _ = cost(B["maBase"]); tf, _ = cost(B["maFoldMA"]); tl, _ = cost(B["maFold"])
note(f"per multiply-add: base {tb} -> +fold(MA) {tf} (+{tf-tb}), +fold(per-lookup) {tl} (+{tl-tb})")
chk("M8a", tf - tb == 4 * (NPIECE - 1) * GPAD,
    f"the fold costs 4*(pieceCount-1)*gPad = {4*(NPIECE-1)*GPAD} Toffoli per MULTIPLY-ADD "
    f"(MAJ+UMA per runway bit, foldIn and foldOut)")
chk("M8b", tl - tb == 2 * (4 * (NPIECE - 1) * GPAD),
    f"the per-lookup-addition placement costs numWin=2 times more ({tl-tb}) -- and the paper "
    f"charges the fold ZERO Toffoli (estimate_costs.py:301-303 counts only "
    f"adder_depth*piece_count + lookup_depth + unlookup_depth)")
# the RSA-2048 projection
n2048, devpad, sep, ew, mw = 2048, 36, 1024, 5, 5
pc = -(-n2048 // sep)
mul_in_bits = n2048 + devpad + 2
numwin = -(-mul_in_bits // mw)
fold_tof = 4 * (pc - 1) * devpad
per_la = 5315                                     # GE2021Paper.rwPerLookupAdd2048
note(f"RSA-2048: piece_count={pc} gpad={devpad} mul_in_bits={mul_in_bits} numWin={numwin}")
note(f"          fold = {fold_tof} Toffoli per multiply-add; multiply-add = "
     f"{numwin} lookup-adds x {per_la} = {numwin*per_la}")
note(f"          fold overhead = {fold_tof/(numwin*per_la)*100:.4f}% of a multiply-add")
chk("M8c", fold_tof / (numwin * per_la) < 1e-3,
    f"the fold is {fold_tof/(numwin*per_la)*100:.4f}% of a multiply-add at RSA-2048 -- BELOW the "
    f"resolution of the paper's own model, so the counts do NOT move away from the paper")
chk("M8d", -(-(n2048 + devpad * pc) // mw) > numwin,
    f"and it BUYS the paper's saving: without the fold a multiply-add needs "
    f"ceil(reg_len/g_mul) = {-(-(n2048+devpad*pc)//mw)} lookup-adds, with it "
    f"ceil(mul_in_bits/g_mul) = {numwin} (estimate_costs.py:166 vs :170)")

print("\n" + "=" * 94)
print(f"FAIL: {FAIL if FAIL else 'none'}")
print(f"NEG CONTROLS FIRED: {FIRED}")
print("=" * 94)
sys.exit(1 if FAIL else 0)
