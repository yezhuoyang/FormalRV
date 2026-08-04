#!/usr/bin/env python3
# -*- coding: utf-8 -*-
"""
validate_gadgets_arithmetic.py -- TASK C: numerical confidence for the CONSTANT-ARITHMETIC
and COSET gadgets of the GE2021 ideal-QFT program.

GADGETS UNDER TEST (7)
  addConstInto  ctrlAddConst  mulAccConst  mulInPlaceConst  accYSwapG  gRunwayAdd
  cosetPrepFromZero

WHAT IS ACTUALLY TESTED
  The SHIPPED, INSTANTIATED gadget, pulled out of Lean by the export harness
  (`GidneyWeld.flatC (Circ.instantiate GE2021IdealQFT.idealEnv GidneyPrograms.arrs fuel [] c)`)
  as a flat instruction list, and simulated here on basis states.  NOT a transcription:
  every list in `gadgets_small.json` / `gadgets_ship.json` came out of the frozen library.

  The intended actions are the ones stated in
  `FormalRV/Shor/ProgramAdapters/GE2021/IdealQFT/CertInstances.lean` sections 49-54
  (`addConstInto_adds_the_constant`, `ctrlAddConst_adds_conditionally`, `mulAccX_multiplies`,
  `swapX_decode`, `mulInPlaceX_multiplies_in_place`, `cosetPrep_prepares_the_coset_point`).
  Those theorems are proved about LOCAL `instantiate`-shaped reconstructions (`relocX`,
  `mulAccX`, `mulInPlaceX`, `addConstIntoX`, `cosetPrepRun`).  This script checks the SAME
  properties on the list the library actually emits.

INSTRUCTION SEMANTICS (GidneyWeld.lean:59-84)
  X q / CX a b / CCX a b c   reversible, classical
  H q                        Hadamard.  Only cosetPrepFromZero has any.  Each H's wire is
                             CHECKED (`split_hadamards`) to be untouched by every preceding
                             instruction, so the H commutes to the front; the wires start in
                             |0>, so the post-H state is a uniform equal-phase superposition
                             and each branch runs through the remaining permutation
                             independently.  THIS IS THE CONDITIONAL / PER-BRANCH ACTION.
                             Phases, interference and normalisation are NOT tested -- see
                             `hadamardsBody_not_basisDefined` (GE2021/Coset/Bodies.lean 3c).
  CIF c / CTRL c / MEAS / MZ / RZ   NONE of the 7 gadgets emits any -- asserted below, because
                             a simulator that silently ignored them would test a different
                             circuit.

DISCIPLINE
  Every check is paired with an ATTRIBUTABLE NEGATIVE CONTROL that must FIRE.  Each control is
  named by WHAT ITS FIRING MEANS.  A run in which a control does not fire is INVALID and the
  script exits non-zero.

REGENERATING THE EXPORTS (they live in the session scratchpad, not in the repo)
  Run this through `mcp__lean-lsp__lean_run_code` -- NEVER `lake build` -- once per circuit set:

      import FormalRV.Shor.Program.GE2021IdealQFT
      import FormalRV.Shor.Program.GidneyWeld
      open FormalRV.Shor.Program
      open FormalRV.Shor.Program.GateLang
      private def emitG (env : VarEnv) (fuel : Nat) (c : Circ) : String :=
        let l := GidneyWeld.flatC GidneyPrograms.arrs env
                   (Circ.instantiate GE2021IdealQFT.idealEnv GidneyPrograms.arrs fuel env c)
        String.intercalate ";" (l.map (fun i => match i with
          | .X q => s!"X {q}"          | .CX a b => s!"CX {a} {b}"
          | .CCX a b c => s!"CCX {a} {b} {c}"  | .mz q => s!"MZ {q}"
          | .meas q => s!"MEAS {q}"    | .cifOn c => s!"CIF {c}"
          | .ctrlOn c => s!"CTRL {c}"  | .H q => s!"H {q}"
          | .Rz q k => s!"RZ {q} {k}"))
      #eval IO.FS.writeFile "<scratchpad>/gadgets_small.json" ("{ \\"nm\\": \\"" ++ … ++ "\\" }")

  The four files and their contents:
    gadgets_small.json  small instances (bits 3/4) + the perturbation controls
    gadgets_ship.json   fullEnvG call sites (bits=6, N=15, Ninv=47) + the Ninv=4111 defect env
    gadgets_extra.json  even-c controls, a 3-piece runway, the two preps composed
    gadgets_p9.json     idealPhysEnvG9 call sites (bits=9, cm=9, N=55, Ninv=391)

WHAT IS *NOT* TESTED (named, so nobody reads more into this than it says)
  * the Hadamard layer's QUANTUM action -- phases, interference, normalisation.  Only the
    per-branch permutation.  `hadamardsBody_not_basisDefined` is why.
  * ANY symbolic / for-all-width claim.  Only the concrete instances exported above.
  * the `Circ.denote` / `toGate` / `toBaseCom` / density rails.  This script's subject is
    `GidneyWeld.flatC (Circ.instantiate …)`, and it ASSUMES that flattening is faithful --
    the assumption is narrowed by asserting no CIF/CTRL/MEAS/MZ/RZ and no empty list.
  * resource / cost numbers.
  * `relocAdder`, `cuccaroAdder`, `cPrepConst`, `cPrepMasked`, `cxCascade` as gadgets in their
    own right -- they are other tasks'; here they appear only as callees.
  * whether the runway representation composes with the modexp's MODULAR reduction.
"""

import json
import os
import sys
from itertools import product

HERE = os.path.dirname(os.path.abspath(__file__))
SCRATCH = os.path.join(
    os.environ.get("LOCALAPPDATA", "C:/Users/yezhu/AppData/Local"),
    "Temp", "claude", "c--Users-yezhu-Documents-FormalRV",
    "2a3865e1-c005-4752-b791-1b16ee86d5a5", "scratchpad")

FAILS = []
CONTROLS = []          # (label, fired?)
NOTES = []
FINDINGS = []          # not a per-gadget spec failure; a composition-level observation


def fail(msg):
    FAILS.append(msg)
    print("  ****DEFECT**** " + msg)


def finding(msg):
    FINDINGS.append(msg)
    print("  ****FINDING**** " + msg)


def ok(msg):
    print("  PASS  " + msg)


def note(msg):
    NOTES.append(msg)
    print("  note  " + msg)


def control(label, fired):
    """`label` states WHAT IT MEANS THAT THIS FIRED.  `fired` must be True."""
    CONTROLS.append((label, bool(fired)))
    print(("  CONTROL FIRED   " if fired else "  ****CONTROL DID NOT FIRE**** ") + label)


# ───────────────────────────── the exported circuits ─────────────────────────────

def load():
    d = {}
    for fn in ("gadgets_small.json", "gadgets_ship.json", "gadgets_extra.json",
               "gadgets_p9.json"):
        p = os.path.join(SCRATCH, fn)
        if not os.path.exists(p):
            print("MISSING EXPORT %s -- rerun the Lean export step" % p)
            sys.exit(2)
        d.update(json.load(open(p)))
    return d


def parse(s):
    if not s:
        return []
    out = []
    for tok in s.split(";"):
        p = tok.split()
        out.append((p[0], tuple(int(x) for x in p[1:])))
    return out


# ───────────────────────────── the simulator ─────────────────────────────

REVERSIBLE = {"X", "CX", "CCX"}


def split_hadamards(ins):
    """Return (h_wires, rest) after HOISTING every H to the front.

    The hoist is only sound if each H's wire is untouched by every instruction preceding it
    (then the H commutes past them) and the H wires are pairwise distinct.  Both are CHECKED,
    not assumed -- otherwise the branch enumeration below would be simulating a different
    circuit.  Any instruction outside {X,CX,CCX,H} aborts: silently ignoring a CIF/CTRL/MEAS
    marker is precisely the defect those markers were introduced to prevent."""
    hs, rest, seen = [], [], set()
    for op, a in ins:
        if op == "H":
            if a[0] in seen:
                raise AssertionError("H on wire %d, already touched -- hoist unsound" % a[0])
            if a[0] in hs:
                raise AssertionError("two H gates on wire %d -- hoist unsound" % a[0])
            hs.append(a[0])
        elif op in REVERSIBLE:
            seen.update(a)
            rest.append((op, a))
        else:
            raise AssertionError("unhandled instruction %s -- simulator would test the "
                                 "wrong circuit" % op)
    return hs, rest


def run(ins, st):
    """st : dict wire -> bool (missing = False).  Returns a NEW dict."""
    st = dict(st)
    g = lambda w: st.get(w, False)
    for op, a in ins:
        if op == "X":
            st[a[0]] = not g(a[0])
        elif op == "CX":
            if g(a[0]):
                st[a[1]] = not g(a[1])
        elif op == "CCX":
            if g(a[0]) and g(a[1]):
                st[a[2]] = not g(a[2])
        else:
            raise AssertionError("run(): %s" % op)
    return st


def alias_free(ins):
    bad = []
    for op, a in ins:
        if op in ("CX", "CCX") and len(set(a)) != len(a):
            bad.append((op, a))
    return bad


def mkreg(base, n, val, st=None):
    st = dict(st or {})
    for i in range(n):
        st[base + i] = bool((val >> i) & 1)
    return st


def rdreg(st, base, n):
    return sum((1 << i) for i in range(n) if st.get(base + i, False))


def touched(ins):
    s = set()
    for _, a in ins:
        s.update(a)
    return s


# ═══════════════════════════════════════════════════════════════════════════════
print("=" * 92)
print("TASK C -- numerical confidence: constant-arithmetic and coset gadgets")
print("=" * 92)
C = load()

print("\n[0] EXPORT SANITY -- the flatC `.call`/`.prim` trap emits [] silently")
for k, v in sorted(C.items()):
    ins = parse(v)
    if k.startswith("NEG_gRunwayAdd_b0"):
        continue
    if not ins:
        fail("export %s is EMPTY -- under-fuelled instantiate, result would be vacuous" % k)
for k, v in sorted(C.items()):
    ins = parse(v)
    bad = alias_free(ins)
    if bad:
        fail("export %s has ALIASING gates %s" % (k, bad[:3]))
try:
    for k, v in C.items():
        split_hadamards(parse(v))
    ok("every export uses only {X,CX,CCX,H}; no CIF/CTRL/MEAS/MZ/RZ marker is being ignored")
except AssertionError as e:
    fail(str(e))
ok("all %d exports non-empty (bar the intended-empty control) and alias-free" % (len(C) - 1))


# ═══════════════════════════════════════════════════════════════════════════════
# 1. addConstInto  --  acc <- (acc + c) mod 2^bits ; scratch restored
#    layout (from `relocAdder`): acc = [accBase, accBase+bits) , addend = [addBase, addBase+bits)
#                                carry-in = addBase+bits
# ═══════════════════════════════════════════════════════════════════════════════
print("\n[1] addConstInto  --  CertInstances 49 / `addConstIntoX_step`")
BITS, ACC, ADD = 3, 0, 4
G1 = {c: parse(C["addConstInto_b3_c%d" % c]) for c in (0, 1, 3, 5, 7)}

bad1 = []
for c, ins in G1.items():
    for acc in range(1 << BITS):
        st = mkreg(ACC, BITS, acc)
        st[3] = True                       # the GAP wire between the blocks: must be framed
        out = run(ins, st)
        got, want = rdreg(out, ACC, BITS), (acc + c) % (1 << BITS)
        if got != want:
            bad1.append(("value", c, acc, got, want))
        if rdreg(out, ADD, BITS) != 0:
            bad1.append(("scratch", c, acc, rdreg(out, ADD, BITS), 0))
        if out.get(ADD + BITS, False):
            bad1.append(("carry", c, acc, True, False))
        if out.get(3) is not True:
            bad1.append(("gapframe", c, acc, out.get(3), True))
if bad1:
    fail("addConstInto: %d failures, first = %s" % (len(bad1), bad1[0]))
else:
    ok("addConstInto b=3 acc=0 add=4: acc'=(acc+c) mod 8, scratch+carry clean, gap framed "
       "-- 5 constants x 8 accumulator values = 40 basis states")

ins = parse(C["addConstInto_b4_c9"])
bad = [(a, rdreg(run(ins, mkreg(0, 4, a)), 0, 4), (a + 9) % 16) for a in range(16)]
bad = [b for b in bad if b[1] != b[2]]
if bad:
    fail("addConstInto b=4 c=9: %s" % bad[:3])
else:
    ok("addConstInto b=4 c=9 add=5: acc'=(acc+9) mod 16 on all 16 accumulator values")

# CONTROL 1a -- c = 0 makes the gadget the IDENTITY on a clean workspace
id0 = all(run(G1[0], mkreg(ACC, BITS, a)) == mkreg(ACC, BITS, a) for a in range(8))
control("c=0 makes addConstInto the IDENTITY on a clean workspace, so a check that only ran "
        "at c=0 would attribute nothing to the constant; the c in {1,3,5,7} instances above "
        "carry the attribution", id0)

# CONTROL 1b -- the unload leg is load-bearing
noun = parse(C["NEG_addConst_noUnload_b3_c5"])
o = run(noun, mkreg(ACC, BITS, 0))
control("dropping the trailing cPrepConst leaves the constant 5 sitting in the addend block "
        "(scratch reads %d, not 0), so `ScratchRestored` is a real conjunction clause and not "
        "decoration" % rdreg(o, ADD, BITS), rdreg(o, ADD, BITS) != 0)

# CONTROL 1c -- a WRONG constant is rejected by the same check
wrongs = [c2 for c2 in range(8) if c2 != 5
          and all(rdreg(run(G1[5], mkreg(ACC, BITS, a)), ACC, BITS) == (a + c2) % 8
                  for a in range(8))]
control("no constant other than c=5 reproduces the c=5 circuit's action on all 8 inputs "
        "(%d spurious matches), so the value check discriminates the constant" % len(wrongs),
        len(wrongs) == 0)


# ═══════════════════════════════════════════════════════════════════════════════
# 2. ctrlAddConst  --  gated by the control wire; BOTH control values
# ═══════════════════════════════════════════════════════════════════════════════
print("\n[2] ctrlAddConst  --  CertInstances 50 / `ctrlAddConst_adds_conditionally`")
CTRLW = 3
g2 = parse(C["ctrlAddConst_b3_c5_ctrl3"])
bad2 = []
for cv in (0, 1):
    for acc in range(8):
        st = mkreg(ACC, BITS, acc)
        st[CTRLW] = bool(cv)
        out = run(g2, st)
        want = (acc + (5 if cv else 0)) % 8
        if rdreg(out, ACC, BITS) != want:
            bad2.append(("value", cv, acc, rdreg(out, ACC, BITS), want))
        if rdreg(out, ADD, BITS) != 0 or out.get(ADD + BITS, False):
            bad2.append(("scratch", cv, acc))
        if out.get(CTRLW, False) != bool(cv):
            bad2.append(("ctrl-clobbered", cv, acc))
if bad2:
    fail("ctrlAddConst: %d failures, first = %s" % (len(bad2), bad2[0]))
else:
    ok("ctrlAddConst b=3 c=5 ctrlIdx=3: ctrl=1 adds 5, ctrl=0 adds NOTHING, scratch+carry "
       "clean, control wire preserved -- 2 x 8 = 16 basis states")

# CONTROL 2a -- the control is load-bearing IN THE VALUE
def _withctrl(a, cv):
    st = mkreg(ACC, BITS, a)
    st[CTRLW] = bool(cv)
    return st


diffs = sum(1 for a in range(8)
            if rdreg(run(g2, _withctrl(a, 1)), ACC, BITS)
            != rdreg(run(g2, _withctrl(a, 0)), ACC, BITS))
control("the two control branches give DIFFERENT accumulator values on %d/8 inputs, so the "
        "gadget is not an unconditional adder with a decorative control wire" % diffs,
        diffs == 8)

# CONTROL 2b -- c = 0 collapses both branches
g2z = parse(C["ctrlAddConst_b3_c0_ctrl3"])
same = all(run(g2z, _withctrl(a, cv)) == _withctrl(a, cv)
           for a in range(8) for cv in (0, 1))
control("at c=0 ctrlAddConst is the IDENTITY in BOTH control branches, so a test run only at "
        "c=0 could not tell a controlled adder from an uncontrolled one -- the c=5 run above "
        "is what attributes the gating", same)


# ═══════════════════════════════════════════════════════════════════════════════
# 3. mulAccConst  --  acc <- (acc + c*src) mod 2^bits, the shift-and-add fold
#    layout FORCED by cPrepMasked's unbounded side condition: acc | src | addend
# ═══════════════════════════════════════════════════════════════════════════════
print("\n[3] mulAccConst  --  CertInstances 51 / `mulAccX_multiplies`")
SRC, ADD3 = 3, 6
G3 = {c: parse(C["mulAccConst_b3_c%d" % c]) for c in (0, 1, 3, 5, 6)}
bad3 = []
for c, ins in G3.items():
    for acc in range(8):
        for src in range(8):
            st = mkreg(ACC, BITS, acc, mkreg(SRC, BITS, src))
            out = run(ins, st)
            want = (acc + c * src) % 8
            if rdreg(out, ACC, BITS) != want:
                bad3.append(("value", c, acc, src, rdreg(out, ACC, BITS), want))
            if rdreg(out, SRC, BITS) != src:
                bad3.append(("src-clobbered", c, acc, src))
            if rdreg(out, ADD3, BITS) != 0 or out.get(ADD3 + BITS, False):
                bad3.append(("scratch", c, acc, src))
if bad3:
    fail("mulAccConst: %d failures, first = %s" % (len(bad3), bad3[0]))
else:
    ok("mulAccConst b=3 acc=0 src=3 add=6: acc'=(acc+c*src) mod 8, source preserved, "
       "workspace restored -- 5 constants x 8 x 8 = 320 basis states")

# CONTROL 3a -- the PER-STEP SHIFT is load-bearing
ns = parse(C["NEG_mulAcc_noShift_b3_c3"])
mismatch = [(a, s, rdreg(run(ns, mkreg(ACC, BITS, a, mkreg(SRC, BITS, s))), ACC, BITS),
             (a + 3 * s) % 8)
            for a in range(8) for s in range(8)]
mismatch = [m for m in mismatch if m[2] != m[3]]
control("replacing the per-step constant c*2^i by a flat c breaks the product on %d/64 "
        "(acc,src) pairs -- e.g. acc=%d src=%d gives %d not %d -- so the shift-and-add "
        "SCHEDULE, not merely the presence of an adder, is what the check pins"
        % (len(mismatch), mismatch[0][0], mismatch[0][1], mismatch[0][2], mismatch[0][3]),
        len(mismatch) > 0)

# CONTROL 3b -- c = 0
id3 = all(run(G3[0], mkreg(ACC, BITS, a, mkreg(SRC, BITS, s)))
          == mkreg(ACC, BITS, a, mkreg(SRC, BITS, s)) for a in range(8) for s in range(8))
control("at c=0 mulAccConst is the IDENTITY on all 64 (acc,src) pairs, so a run at c=0 alone "
        "would attribute nothing to the multiplication", id3)

# CONTROL 3c -- the result is a genuine PRODUCT, not a copy of either factor
prod_only = [(a, s) for a in range(8) for s in range(8)
             if rdreg(run(G3[3], mkreg(ACC, BITS, a, mkreg(SRC, BITS, s))), ACC, BITS)
             not in (a, s)]
control("at c=3 the accumulator ends holding a value that equals NEITHER factor on %d/64 "
        "pairs, so the theorem is not compatible with a gadget that copies a register"
        % len(prod_only), len(prod_only) > 0)


# ═══════════════════════════════════════════════════════════════════════════════
# 4. accYSwapG  --  the three-cascade register transpose
# ═══════════════════════════════════════════════════════════════════════════════
print("\n[4] accYSwapG  --  CertInstances 52 / `swapX_decode`")
sw = parse(C["accYSwapG_b3_unit"])
bad4 = [(a, y) for a in range(8) for y in range(8)
        if (lambda o: (rdreg(o, 0, 3), rdreg(o, 3, 3)))(
            run(sw, mkreg(0, 3, a, mkreg(3, 3, y)))) != (y, a)]
if bad4:
    fail("accYSwapG unit stride: %d failures, first = %s" % (len(bad4), bad4[0]))
else:
    ok("accYSwapG b=3 aBase=0 s=1 yBase=3 s=1: exchanges both registers on all 64 (a,y) pairs")

sw2 = parse(C["accYSwapG_b3_stride2"])
def rd2(st, b):
    return sum((1 << i) for i in range(3) if st.get(b + 2 * i, False))


def mk2(b, v, st=None):
    st = dict(st or {})
    for i in range(3):
        st[b + 2 * i] = bool((v >> i) & 1)
    return st


bad4b = [(a, y) for a in range(8) for y in range(8)
         if (lambda o: (rd2(o, 0), rd2(o, 1)))(run(sw2, mk2(0, a, mk2(1, y)))) != (y, a)]
if bad4b:
    fail("accYSwapG stride 2: %d failures, first = %s" % (len(bad4b), bad4b[0]))
else:
    ok("accYSwapG b=3 aBase=0 aStride=2 yBase=1 yStride=2: exchanges the two INTERLEAVED "
       "registers on all 64 pairs -- the stride parameters are honoured, not assumed 1")

# CONTROL 4 -- the THIRD cascade is load-bearing
two = parse(C["NEG_accYSwap_two_b3"])
notswap = [(a, y) for a in range(8) for y in range(8)
           if (lambda o: (rdreg(o, 0, 3), rdreg(o, 3, 3)))(
               run(two, mkreg(0, 3, a, mkreg(3, 3, y)))) != (y, a)]
control("dropping the third CX cascade stops it being a swap on %d/64 pairs, so all THREE "
        "cascades are load-bearing and the check is not passed by any CX chain"
        % len(notswap), len(notswap) > 0)


# ═══════════════════════════════════════════════════════════════════════════════
# 5. mulInPlaceConst  --  compute ; swap ; uncompute  =>  reg <- (c*reg) mod 2^bits
# ═══════════════════════════════════════════════════════════════════════════════
print("\n[5] mulInPlaceConst  --  CertInstances 53 / `mulInPlaceX_multiplies_in_place`")
REG, ADD5 = 3, 6


def uncompute_const(bits, cinv):
    """(2^bits - cinv) mod 2^bits with Lean's TRUNCATED Nat subtraction."""
    m = 1 << bits
    return (max(0, m - cinv)) % m


for tag, c, cinv in (("mulInPlace_b3_c3_cinv3", 3, 3), ("mulInPlace_b3_c5_cinv5", 5, 5)):
    ins = parse(C[tag])
    uc = uncompute_const(3, cinv)
    if uc == 0:
        fail("%s: uncompute constant is 0 -- the uncompute is an identity" % tag)
    bad5 = []
    for reg in range(8):
        out = run(ins, mkreg(REG, BITS, reg))          # acc and addend start CLEAN
        if rdreg(out, REG, BITS) != (c * reg) % 8:
            bad5.append(("value", reg, rdreg(out, REG, BITS), (c * reg) % 8))
        if rdreg(out, ACC, BITS) != 0:
            bad5.append(("acc-garbage", reg, rdreg(out, ACC, BITS)))
        if rdreg(out, ADD5, BITS) != 0 or out.get(ADD5 + BITS, False):
            bad5.append(("scratch", reg))
    if bad5:
        fail("%s: %d failures, first = %s" % (tag, len(bad5), bad5[0]))
    else:
        ok("%s (c*cinv=%d = 1 mod 8, uncompute const = %d != 0): reg'=(%d*reg) mod 8, "
           "accumulator back to ZERO, workspace clean -- all 8 register values"
           % (tag, (c * cinv) % 8, uc, c))

# CONTROL 5a -- a WRONG cinv breaks it
w = parse(C["NEG_mulInPlace_b3_c3_cinvWRONG5"])
dirty = [(r, rdreg(run(w, mkreg(REG, BITS, r)), ACC, BITS)) for r in range(8)]
dirty = [d for d in dirty if d[1] != 0]
control("cinv=5 with c=3 (3*5 = 7 mod 8, NOT 1) leaves the accumulator NON-ZERO on %d/8 "
        "register values -- e.g. reg=%d leaves acc=%d -- so the inverse hypothesis is the "
        "thing that makes the uncompute close, not an unused decoration"
        % (len(dirty), dirty[0][0], dirty[0][1]), len(dirty) > 0)

# CONTROL 5b -- the recorded Nat-subtraction incident, reproduced
for tag, cinv in (("NEG_mulInPlace_b3_c3_cinv0", 0), ("NEG_mulInPlace_b3_c3_cinv8", 8)):
    ins = parse(C[tag])
    uc = uncompute_const(3, cinv)
    left = [(r, rdreg(run(ins, mkreg(REG, BITS, r)), ACC, BITS)) for r in range(8)]
    left = [d for d in left if d[1] != 0]
    control("cinv=%d gives uncompute constant (2^3-%d) mod 8 = %d, so the uncompute stage is a "
            "chain of controlled-adds of ZERO -- an IDENTITY -- and the accumulator is left "
            "holding entangled garbage on %d/8 register values (reg=%d leaves acc=%d). This is "
            "GE2021Paper.lean:1240-1247's incident class, reproduced"
            % (cinv, cinv, uc, len(left), left[0][0], left[0][1]),
            uc == 0 and len(left) > 0)

# CONTROL 5c -- the SHIPPED uncompute constant is NOT the degenerate one
uc_ship = uncompute_const(6, 47)
note("SHIPPED env (bits=6, N=15, Ninv=47): N*Ninv mod 64 = %d ; uncompute constant "
     "(2^6-47) mod 64 = %d" % ((15 * 47) % 64, uc_ship))
control("the shipped uncompute constant is %d, which is NONZERO, so the shipped multiply is "
        "NOT the degenerate identity-uncompute the Ninv=4111 env produced" % uc_ship,
        uc_ship != 0 and (15 * 47) % 64 == 1)


# ═══════════════════════════════════════════════════════════════════════════════
# 5b. mulInPlaceConst AT THE SHIPPED LAYOUT
#     bits=6 c=15 cinv=47 regBase=0 accBase=320 addBase=340
#     *** the CertInstances 53 hypothesis `hgap : accBase + bits <= regBase` is 326 <= 0,
#     *** which is FALSE here.  So the theorem does NOT cover the shipped call site.
#     *** Whether the GADGET is still correct there is exactly what numerics can decide.
# ═══════════════════════════════════════════════════════════════════════════════
print("\n[5b] mulInPlaceConst AT THE SHIPPED CALL SITE (bits=6, reg BELOW acc)")
SB, SA, SD = 0, 320, 340
ship = parse(C["SHIP_mulInPlace_p"])
note("CertInstances 53 hypothesis hgap : accBase+bits <= regBase reads 320+6 <= 0 at this "
     "call site -- FALSE.  The shipped order is reg | acc | addend, the theorem's is "
     "acc | reg | addend.  The run below is therefore OUTSIDE the proved theorem.")
bad5b = []
for reg in range(64):
    out = run(ship, mkreg(SB, 6, reg))
    if rdreg(out, SB, 6) != (15 * reg) % 64:
        bad5b.append(("value", reg, rdreg(out, SB, 6), (15 * reg) % 64))
    if rdreg(out, SA, 6) != 0:
        bad5b.append(("acc-garbage", reg, rdreg(out, SA, 6)))
    if rdreg(out, SD, 6) != 0 or out.get(SD + 6, False):
        bad5b.append(("scratch", reg))
if bad5b:
    fail("SHIPPED mulInPlaceConst: %d failures, first = %s" % (len(bad5b), bad5b[0]))
else:
    ok("SHIPPED mulInPlaceConst (bits=6, c=15, cinv=47, reg=0, acc=320, add=340): "
       "reg'=(15*reg) mod 64, accumulator back to ZERO, workspace clean -- all 64 values, "
       "DESPITE the reversed block order the CertInstances theorem assumes")

# CONTROL 5d -- the recorded DEFECT env, on the shipped layout
d4111 = parse(C["NEG_SHIP_mulInPlace_Ninv4111"])
res4111 = [(r, rdreg(run(d4111, mkreg(SB, 6, r)), SB, 6),
            rdreg(run(d4111, mkreg(SB, 6, r)), SA, 6)) for r in range(64)]
g4111 = [x for x in res4111 if x[2] != 0]
acc_is_input = all(a == r for r, _, a in res4111)
reg_still_ok = all(v == (15 * r) % 64 for r, v, _ in res4111)
control("Ninv=4111 at bits=6 (the env recorded at GE2021Paper.lean:1240-1247) leaves the "
        "accumulator NON-ZERO on %d/64 register values, and MEASURED it holds the register's "
        "ORIGINAL value X (acc==input on all 64: %s) -- not 15*X -- because the swap already "
        "put X there and (2^6-4111) truncates to 0, so the uncompute adds nothing.  Meanwhile "
        "the REGISTER is still exactly 15*reg mod 64 (%s).  Firing means the SCRATCH clause is "
        "what detects this defect; the register clause is blind to it"
        % (len(g4111), acc_is_input, reg_still_ok),
        len(g4111) > 0 and acc_is_input and reg_still_ok)


# ═══════════════════════════════════════════════════════════════════════════════
# 6. gRunwayAdd  --  fold of cuccaroAdder over runway pieces
#    cuccaroAdder n q layout (read off the export, confirmed against `cuccaroMajChainBody`):
#      carry-in  q+0 ;  b/accumulator  q+2k+1 ;  a/addend  q+2k+2   for k < n
# ═══════════════════════════════════════════════════════════════════════════════
print("\n[6] gRunwayAdd  --  GadgetSpecs 9 (`RunwayHasAPiece`, `runwayPieceBase`)")


def piece_count(bits, gsep):
    return (bits + gsep - 1) // gsep


def cuccaro_ok(ins, q, n, label):
    """b <- (a + b + cin) mod 2^n ; a restored ; carry-in wire restored."""
    bad = []
    for a in range(1 << n):
        for b in range(1 << n):
            for cin in (0, 1):
                st = {q: bool(cin)}
                for i in range(n):
                    st[q + 2 * i + 1] = bool((b >> i) & 1)
                    st[q + 2 * i + 2] = bool((a >> i) & 1)
                o = run(ins, st)
                gb = sum((1 << i) for i in range(n) if o.get(q + 2 * i + 1, False))
                ga = sum((1 << i) for i in range(n) if o.get(q + 2 * i + 2, False))
                if gb != (a + b + cin) % (1 << n):
                    bad.append(("sum", a, b, cin, gb, (a + b + cin) % (1 << n)))
                if ga != a:
                    bad.append(("addend", a, b, cin, ga))
                if o.get(q, False) != bool(cin):
                    bad.append(("cin", a, b, cin))
    return bad


pc = piece_count(6, 3)
if not (pc > 0):
    fail("gRunwayAdd b=6 g=3: piece count is 0 -- the fold is EMPTY (V2)")
else:
    ok("gRunwayAdd b=6 g=3: piece count = ceil(6/3) = %d > 0 -- `RunwayHasAPiece` holds, "
       "the fold is not empty" % pc)

rw = parse(C["gRunwayAdd_b6_g3_p4_q0"])
bases = [0 + p * (2 * 4 + 1) for p in range(pc)]
note("gRunwayAdd b=6 g=3 pieceLen=4 q=0: %d pieces at bases %s, stride 2*4+1 = 9; "
     "%d gates, wires touched %d..%d"
     % (pc, bases, len(rw), min(touched(rw)), max(touched(rw))))

# each piece is an independent 4-bit Cuccaro adder; verify BOTH, and that they do not interact
bad6 = []
for p, base in enumerate(bases):
    sub = [(op, a) for op, a in rw if min(a) >= base and max(a) <= base + 2 * 4]
    if len(sub) != len(rw) // pc:
        bad6.append(("piece-split", p, len(sub)))
    e = cuccaro_ok(sub, base, 4, "piece %d" % p)
    if e:
        bad6.append(("piece", p, e[0]))
if bad6:
    fail("gRunwayAdd pieces: %s" % bad6[:2])
else:
    ok("gRunwayAdd b=6 g=3 p=4 q=0: BOTH runway pieces are 4-bit Cuccaro adders "
       "b'=(a+b+cin) mod 16 with the addend and carry-in restored -- 2 x 16 x 16 x 2 = "
       "1024 basis states per piece")

# the pieces really are wire-disjoint here
p0w = set(w for op, a in rw for w in a if w <= 8)
p1w = set(w for op, a in rw for w in a if w >= 9)
control("piece 0 touches wires %d..%d and piece 1 touches %d..%d -- DISJOINT, which is what "
        "makes the runway addition parallel; firing means the stride 2*pieceLen+1 = 9 really "
        "separates them at pieceLen=4"
        % (min(p0w), max(p0w), min(p1w), max(p1w)), max(p0w) < min(p1w))

# whole-circuit: the two pieces add independently
bad6b = []
for a0 in (0, 5, 15):
    for b0 in (0, 7, 15):
        for a1 in (0, 3, 15):
            for b1 in (0, 12, 15):
                st = {}
                for i in range(4):
                    st[0 + 2 * i + 1] = bool((b0 >> i) & 1)
                    st[0 + 2 * i + 2] = bool((a0 >> i) & 1)
                    st[9 + 2 * i + 1] = bool((b1 >> i) & 1)
                    st[9 + 2 * i + 2] = bool((a1 >> i) & 1)
                o = run(rw, st)
                g0 = sum((1 << i) for i in range(4) if o.get(0 + 2 * i + 1, False))
                g1 = sum((1 << i) for i in range(4) if o.get(9 + 2 * i + 1, False))
                if (g0, g1) != ((a0 + b0) % 16, (a1 + b1) % 16):
                    bad6b.append((a0, b0, a1, b1, g0, g1))
if bad6b:
    fail("gRunwayAdd whole circuit: %s" % bad6b[:2])
else:
    ok("gRunwayAdd whole circuit: the two pieces add SIMULTANEOUSLY and INDEPENDENTLY "
       "(81 four-operand cases) -- no carry crosses the piece boundary")

# CONTROL 6a -- the empty runway
empty = parse(C["NEG_gRunwayAdd_b0_g3_p4_q0"])
pc0 = piece_count(0, 3)
control("at bits=0 the piece count is ceil(0/3) = %d, the export is a %d-gate list, and "
        "gRunwayAdd is therefore literally the IDENTITY -- so `RunwayHasAPiece` is the "
        "obligation standing between this gadget and a vacuous adder claim (V2)"
        % (pc0, len(empty)), pc0 == 0 and len(empty) == 0)

# CONTROL 6b -- pieceCount depends on gSep, not on pieceLen
rw3 = parse(C["gRunwayAdd_b3_g3_p2_q0"])
control("at bits=3 gSep=3 pieceLen=2 the count is ceil(3/3) = %d and the export has %d gates "
        "= exactly one 2-bit Cuccaro adder, so the loop bound really is "
        "(bits+gSep-1)/gSep and not a constant" % (piece_count(3, 3), len(rw3)),
        piece_count(3, 3) == 1 and len(rw3) == 12)

# CONTROL 6c -- the shipped q=20 call site is a translate of the q=0 one
q0, q20 = parse(C["SHIP_gRunwayAdd_q0"]), parse(C["SHIP_gRunwayAdd_q20"])
shifted = all(o1 == o2 and tuple(x + 20 for x in a1) == a2
              for (o1, a1), (o2, a2) in zip(q0, q20))
control("the shipped gRunwayAdd at q=wBase=20 is the q=pBase=0 circuit with every wire index "
        "+20 -- so the `q` parameter is a genuine base offset and the two coset registers get "
        "the same adder", shifted and len(q0) == len(q20) == 48)


# ═══════════════════════════════════════════════════════════════════════════════
# 7. cosetPrepFromZero  --  OPENS WITH `hadamards`, so it is NOT basis-definable
#    (GE2021/Coset/Bodies.lean 3c: `hadamardsBody_not_basisDefined`).
#    WHAT IS TESTED HERE, STATED PLAINLY:
#      the H layer is at the FRONT and acts on wires that start in |0>, so the post-H state is
#      the uniform equal-amplitude superposition over the 2^cm branch assignments, and every
#      later gate is a permutation.  I run EACH BRANCH through the permutation and check its
#      image.  That is the CONDITIONAL action on a fixed branch, done for all branches.
#      It is NOT a check of phases, interference, or the superposition's normalisation.
# ═══════════════════════════════════════════════════════════════════════════════
print("\n[7] cosetPrepFromZero  --  CertInstances 54 / `cosetPrep_prepares_the_coset_point`")
print("     (basisDefined = false: the H layer is carried but its quantum action is NOT tested)")


def coset_check(tag, bits, cm, N, Ninv, k, regB, accB, addB):
    ins = parse(C[tag])
    hs, rest = split_hadamards(ins)
    want_h = [regB + i for i in range(cm)]
    if hs != want_h:
        fail("%s: H layer is %s, expected %s" % (tag, hs, want_h))
        return None
    imgs, bad = {}, []
    for j in range(1 << cm):
        st = mkreg(regB, cm, j)            # the branch: the H'd wires hold j
        o = run(rest, st)
        r = rdreg(o, regB, bits)
        imgs[j] = r
        if r != (k + j * N) % (1 << bits):
            bad.append(("reg", j, r, (k + j * N) % (1 << bits)))
        if rdreg(o, accB, bits) != 0:
            bad.append(("acc-garbage", j, rdreg(o, accB, bits)))
        if rdreg(o, addB, bits) != 0 or o.get(addB + bits, False):
            bad.append(("scratch", j))
    return imgs, bad, hs


note("the `k` the PROGRAM passes is `lit 1` (p register) and `n0` (w register), at BOTH "
     "ge2021FullShor:1195-1198 and ge2021IdealQFTFullShor:213-216.  `kOff = 7` is bound in "
     "fullEnvG and guarded (`kOff < N`) but is passed to cosetPrepFromZero by NO call site "
     "in the repo -- so GadgetSpecs 16's \"validated at the program's own bindings ... k = 7; "
     "support {7,22,37,52}\" validated at a k the program never uses.  The runs below use "
     "k = 1 and k = 0, the shipped values.")
r = coset_check("cosetPrep_b3_cm2_N3_Ninv3_k1", 3, 2, 3, 3, 1, 3, 0, 6)
if r:
    imgs, bad, hs = r
    if bad:
        fail("cosetPrep (theorem layout): %d failures, first = %s" % (len(bad), bad[0]))
    else:
        ok("cosetPrepFromZero b=3 cm=2 N=3 Ninv=3 k=1 reg=3 acc=0 add=6: branch j -> "
           "reg = (1 + 3j) mod 8 = %s, accumulator ZERO, scratch clean, on all 4 branches"
           % [imgs[j] for j in range(4)])

r0 = coset_check("cosetPrep_b3_cm2_N3_Ninv3_k0", 3, 2, 3, 3, 0, 3, 0, 6)
if r0:
    imgs0, bad0, _ = r0
    if bad0:
        fail("cosetPrep k=0: %d failures, first = %s" % (len(bad0), bad0[0]))
    else:
        ok("cosetPrepFromZero same but k=0: branch j -> reg = 3j mod 8 = %s"
           % [imgs0[j] for j in range(4)])

# CONTROL 7a -- `k` is load-bearing
control("changing k from 1 to 0 shifts every branch image by exactly 1 (%s vs %s), so the "
        "trailing addConstInto really adds k INTO THE REGISTER and the check is not blind "
        "to the offset" % ([imgs[j] for j in range(4)], [imgs0[j] for j in range(4)]),
        r and r0 and all((imgs[j] - imgs0[j]) % 8 == 1 for j in range(4)))

# CONTROL 7b -- the branch map is INJECTIVE (no two branches collide => the superposition
#               the H layer creates is not silently collapsed by the arithmetic)
control("the 4 branch images %s are pairwise DISTINCT, so the coset map j -> k+jN is "
        "injective mod 2^bits at these constants and the prepared state is a 4-point coset, "
        "not a collapsed one" % sorted(imgs.values()),
        r and len(set(imgs.values())) == 4)

# CONTROL 7c -- N is load-bearing: no other odd constant reproduces the map
alt = [n2 for n2 in range(8) if n2 != 3
       and all(imgs[j] == (1 + j * n2) % 8 for j in range(4))]
control("no constant other than N=3 reproduces the 4 branch images (%d spurious matches), so "
        "the check discriminates the multiplier" % len(alt), len(alt) == 0)


# ── 7b. THE SHIPPED CALL SITES ──────────────────────────────────────────────────
print("\n[7b] cosetPrepFromZero AT THE SHIPPED CALL SITES (GE2021IdealQFT stage 1)")
note("CertInstances 54 hypothesis hgap : accBase+bits <= regBase reads 320+6 <= 0 (p) and "
     "320+6 <= 20 (w) -- FALSE at BOTH shipped call sites.  The runs below are outside the "
     "proved theorem's hypothesis bundle.")
rp = coset_check("SHIP_cosetPrep_p", 6, 2, 15, 47, 1, 0, 320, 340)
if rp:
    impp, badp, _ = rp
    if badp:
        fail("SHIPPED cosetPrep (p register): %d failures, first = %s" % (len(badp), badp[0]))
    else:
        ok("SHIPPED cosetPrepFromZero bits=6 cm=2 N=15 Ninv=47 k=1 regBase=pBase=0 "
           "accBase=320 addBase=340: branch j -> reg = (1+15j) mod 64 = %s, accumulator "
           "ZERO, scratch clean -- all 4 branches, DESPITE the reversed block order"
           % [impp[j] for j in range(4)])
rw_ = coset_check("SHIP_cosetPrep_w", 6, 2, 15, 47, 0, 20, 320, 340)
if rw_:
    impw, badw, _ = rw_
    if badw:
        fail("SHIPPED cosetPrep (w register): %d failures, first = %s" % (len(badw), badw[0]))
    else:
        ok("SHIPPED cosetPrepFromZero same but k=0 regBase=wBase=20: branch j -> "
           "reg = 15j mod 64 = %s" % [impw[j] for j in range(4)])

# CONTROL 7d -- the historical Ninv=4111 defect, at the CAPSTONE
dn = parse(C["NEG_SHIP_cosetPrep_Ninv4111"])
hs4, rest4 = split_hadamards(dn)
leak = []
for j in range(4):
    o = run(rest4, mkreg(0, 2, j))
    if rdreg(o, 320, 6) != 0:
        leak.append((j, rdreg(o, 320, 6)))
control("with Ninv=4111 at bits=6 the coset prep leaves the ACCUMULATOR at 320 non-zero on "
        "%d/4 branches (branch j=%d leaves acc=%d), i.e. the register is entangled with "
        "workspace garbage.  Firing means the SECOND clause of "
        "`CosetPrepPreparesCosetPoint` -- the scratch clause -- is the one that catches this; "
        "the register clause alone is blind" % (len(leak), leak[0][0] if leak else -1,
                                                leak[0][1] if leak else -1), len(leak) > 0)
if leak:
    regs4 = [rdreg(run(rest4, mkreg(0, 2, j)), 0, 6) for j in range(4)]
    want4 = [(1 + 15 * j) % 64 for j in range(4)]
    note("...and the REGISTER clause at Ninv=4111 reads %s vs the closed form %s -- %s"
         % (regs4, want4, "also wrong" if regs4 != want4 else
            "STILL CORRECT, which is exactly why the register clause alone is blind"))


# ═══════════════════════════════════════════════════════════════════════════════
# 8. mulInPlaceConst -- the "needs c ODD" precondition, exhibited
# ═══════════════════════════════════════════════════════════════════════════════
print("\n[8] mulInPlaceConst -- the frozen library's \"needs c odd\" precondition")
no_inv = [cv for cv in range(8) if (2 * cv) % 8 == 1]
control("c=2 is EVEN, so NO cinv in [0,8) satisfies c*cinv = 1 mod 8 (%d candidates work) -- "
        "the uncompute constant cannot exist and the gadget's precondition is arithmetic, not "
        "stylistic" % len(no_inv), len(no_inv) == 0)
for tag, cinv in (("NEG_mulInPlace_b3_cEVEN2_cinv1", 1), ("NEG_mulInPlace_b3_cEVEN2_cinv3", 3)):
    ins = parse(C[tag])
    dirt = [(r, rdreg(run(ins, mkreg(REG, BITS, r)), ACC, BITS)) for r in range(8)]
    dirt = [d for d in dirt if d[1] != 0]
    control("with the EVEN c=2 and cinv=%d the accumulator is left non-zero on %d/8 register "
            "values (reg=%d leaves acc=%d), so an even multiplier is not merely un-provable, "
            "it is numerically WRONG -- the oddness precondition is load-bearing"
            % (cinv, len(dirt), dirt[0][0] if dirt else -1, dirt[0][1] if dirt else -1),
            len(dirt) > 0)


# ═══════════════════════════════════════════════════════════════════════════════
# 9. THE TWO SHIPPED COSET PREPS SHARE accBase=320 AND addBase=340
#    -- so the first must hand the second a clean workspace, or the second is wrong.
# ═══════════════════════════════════════════════════════════════════════════════
print("\n[9] the two ideal-QFT stage-(1) coset preps, COMPOSED (they share acc=320, add=340)")
both = parse(C["SHIP_cosetPrep_BOTH"])
hs_b, rest_b = split_hadamards(both)
if sorted(hs_b) != [0, 1, 20, 21]:
    fail("SHIP_cosetPrep_BOTH: H layer is %s, expected wires [0,1,20,21]" % sorted(hs_b))
bad9 = []
for jp in range(4):
    for jw in range(4):
        st = mkreg(0, 2, jp, mkreg(20, 2, jw))
        o = run(rest_b, st)
        if rdreg(o, 0, 6) != (1 + 15 * jp) % 64:
            bad9.append(("p", jp, jw, rdreg(o, 0, 6)))
        if rdreg(o, 20, 6) != (0 + 15 * jw) % 64:
            bad9.append(("w", jp, jw, rdreg(o, 20, 6)))
        if rdreg(o, 320, 6) != 0 or rdreg(o, 340, 6) != 0 or o.get(346, False):
            bad9.append(("shared-workspace", jp, jw))
if bad9:
    fail("the two shipped coset preps do NOT compose: %d failures, first = %s"
         % (len(bad9), bad9[0]))
else:
    ok("both stage-(1) preps run back to back on the SHARED workspace acc=320/add=340: "
       "p -> (1+15*jp) mod 64, w -> 15*jw mod 64, workspace clean at the end -- all 4x4 = 16 "
       "branch pairs")

# CONTROL 9 -- the shared workspace is genuinely shared
ins_p, ins_w = parse(C["SHIP_cosetPrep_p"]), parse(C["SHIP_cosetPrep_w"])
shared = (touched(ins_p) & touched(ins_w))
control("the two preps share %d wires -- %s..%s -- so the first prep's \"accumulator back to "
        "ZERO\" clause is a PRECONDITION of the second, not an aesthetic one"
        % (len(shared), min(shared), max(shared)), len(shared) > 0)


# ═══════════════════════════════════════════════════════════════════════════════
# 10. gRunwayAdd -- what the RUNWAY REPRESENTATION computes, and when it breaks
#     value(x) = sum_p piece_p * 2^(gSep*p) : the oblivious-carry-runway decode
# ═══════════════════════════════════════════════════════════════════════════════
print("\n[10] gRunwayAdd -- the runway DECODE, and the deviation-padding condition")
rw9 = parse(C["gRunwayAdd_b9_g3_p4_q0"])
pc9 = piece_count(9, 3)
b9 = [0 + p * 9 for p in range(pc9)]
control("at bits=9 gSep=3 the piece count is %d (not 1, not 2), so the fold bound "
        "(bits+gSep-1)/gSep really tracks `bits` -- %d gates = %d x one 4-bit Cuccaro"
        % (pc9, len(rw9), pc9), pc9 == 3 and len(rw9) == 3 * 24)


def rw_state(bases, plen, accs, adds, cins=None):
    st = {}
    for p, base in enumerate(bases):
        st[base] = bool((cins or [0] * len(bases))[p])
        for i in range(plen):
            st[base + 2 * i + 1] = bool((accs[p] >> i) & 1)
            st[base + 2 * i + 2] = bool((adds[p] >> i) & 1)
    return st


def rw_decode(st, bases, plen, gsep):
    return sum(sum((1 << i) for i in range(plen) if st.get(base + 2 * i + 1, False))
               << (gsep * p) for p, base in enumerate(bases))


bad10, over = [], []
for accs in product((0, 3, 7, 15), repeat=2):
    for adds in product((0, 1, 6, 9), repeat=2):
        st = rw_state(bases, 4, list(accs), list(adds))
        o = run(rw, st)
        got = rw_decode(o, bases, 4, 3)
        want = rw_decode(st, bases, 4, 3) + sum(a << (3 * p) for p, a in enumerate(adds))
        if any(a + d >= 16 for a, d in zip(accs, adds)):
            over.append((accs, adds))
        elif got != want:
            bad10.append((accs, adds, got, want))
if bad10:
    fail("gRunwayAdd runway decode: %d failures, first = %s" % (len(bad10), bad10[0]))
else:
    ok("gRunwayAdd b=6 g=3 p=4: on the runway decode value(x) = sum_p piece_p * 2^(3p), the "
       "gadget computes value += addend EXACTLY whenever no piece overflows its 4 bits "
       "(%d cases) -- the pieces carry no signal to each other, the headroom absorbs it"
       % (256 - len(over)))

# CONTROL 10 -- the deviation padding is what makes it exact
bad_over = []
for accs, adds in over:
    st = rw_state(bases, 4, list(accs), list(adds))
    o = run(rw, st)
    if rw_decode(o, bases, 4, 3) != rw_decode(st, bases, 4, 3) + sum(
            a << (3 * p) for p, a in enumerate(adds)):
        bad_over.append((accs, adds))
control("when a piece DOES overflow its pieceLen=4 bits the runway decode stops being exact on "
        "%d/%d overflowing cases -- so the gadget's correctness rests on GE2021's deviation "
        "padding (pieceLen = gSep + padding), and a claim of 'gRunwayAdd adds' with no headroom "
        "side condition would be FALSE" % (len(bad_over), len(over)),
        len(over) > 0 and len(bad_over) > 0)


# ═══════════════════════════════════════════════════════════════════════════════
# 11. ⚠ CROSS-GADGET LAYOUT: cosetPrepFromZero and gRunwayAdd at the SAME base
#     Both are in this task's set of 7.  Each is individually correct (above).
#     They disagree about WHERE the register's bits live.
# ═══════════════════════════════════════════════════════════════════════════════
print("\n[11] cosetPrepFromZero vs gRunwayAdd -- the register ENCODING at a shared base")
cp = parse(C["SHIP_cosetPrep_p"])
_, cp_rest = split_hadamards(cp)
cp_wires = sorted(w for w in touched(cp) if w < 100)
acc_slots = sorted(b + 2 * i + 1 for b in bases for i in range(4))
add_slots = sorted(b + 2 * i + 2 for b in bases for i in range(4))
cin_slots = sorted(bases)
note("cosetPrepFromZero(regBase=0, bits=6) puts its value at CONTIGUOUS wires 0..5 "
     "(low wires it touches: %s)" % cp_wires[:8])
note("gRunwayAdd(q=0, pieceLen=4) accumulator slots = %s ; addend slots = %s ; "
     "carry-in slots = %s" % (acc_slots, add_slots, cin_slots))
coset_bits = list(range(0, 6))
role = {w: ("acc" if w in acc_slots else "addend" if w in add_slots else
            "carry-in" if w in cin_slots else "-") for w in coset_bits}
note("=> coset-prep register bit i lands on gRunwayAdd role: %s"
     % {i: role[i] for i in coset_bits})

# the decisive run: prepare the coset point, then run gRunwayAdd with a ZERO addend
st = mkreg(0, 2, 0)                                    # branch j = 0
after_prep = run(cp_rest, st)
v_contig = rdreg(after_prep, 0, 6)
v_runway = rw_decode(after_prep, bases, 4, 3)
after_add = run(parse(C["SHIP_gRunwayAdd_q0"]), after_prep)
v_contig2 = rdreg(after_add, 0, 6)
v_runway2 = rw_decode(after_add, bases, 4, 3)
note("branch j=0: after cosetPrep the register reads %d in the CONTIGUOUS encoding and %d in "
     "the RUNWAY encoding" % (v_contig, v_runway))
note("...then gRunwayAdd with an ALL-ZERO addend gives contiguous %d, runway %d"
     % (v_contig2, v_runway2))
control("cosetPrepFromZero's register bit 0 (wire 0) is gRunwayAdd's piece-0 CARRY-IN, and its "
        "bits 2 and 4 (wires 2, 4) are gRunwayAdd's ADDEND slots -- so the two gadgets, both "
        "called at q = regBase = pBase = 0 in the shipped program, use INCOMPATIBLE register "
        "encodings.  Firing means the numeric check can see the disagreement; it is a "
        "CROSS-GADGET observation, and each gadget is individually correct against its own "
        "spec above",
        role[0] == "carry-in" and role[2] == "addend" and role[4] == "addend"
        and role[1] == "acc" and role[3] == "acc" and role[5] == "acc")
control("adding ZERO through gRunwayAdd nevertheless changes the runway-decoded register from "
        "%d to %d, because the coset prep left a 1 on wire 0 which gRunwayAdd reads as a "
        "carry-in.  Firing means the encoding disagreement has an OBSERVABLE consequence and "
        "is not a naming quibble" % (v_runway, v_runway2), v_runway != v_runway2)
note("the shipped call sites were confirmed IN LEAN, not inferred: emitting "
     "`gLaRwAtLoaded` at fullEnvG with m=0 gives a gate string that CONTAINS the "
     "gRunwayAdd-at-q=20 sequence verbatim at pass=0 and the gRunwayAdd-at-q=0 sequence "
     "verbatim at pass=1 (and neither contains the other base's).  pBase/wBase flow "
     "unchanged through gModExpIdealLoaded -> gMultiplicationRwLoaded -> "
     "gMultiplyAddRwLoaded -> gLaRwAtLoaded -> gLaRunwayAt -> gRunwayAdd.")
finding(
    "REGISTER-ENCODING DISAGREEMENT between two gadgets of this task, at the SAME base.\n"
    "        cosetPrepFromZero(regBase=b) writes its bits+1-wide value at CONTIGUOUS wires "
    "b+0..b+bits-1\n"
    "        (measured: the shipped prep at regBase=0 touches EXACTLY wires {0,1,2,3,4,5} "
    "below 40),\n"
    "        while gRunwayAdd(q=b, pieceLen=4) holds its accumulator at b+2k+1, its addend at "
    "b+2k+2,\n"
    "        and treats b+0 as piece 0's CARRY-IN.  The shipped program passes the same "
    "pBase=0 / wBase=20\n"
    "        to both.  Consequence measured above: after the prep, running the shipped "
    "gRunwayAdd with an\n"
    "        ALL-ZERO addend moves the runway-decoded register from %d to %d.\n"
    "        !! SCOPE: each gadget is individually CORRECT against its own spec (sections 1-10 "
    "above).\n"
    "        This is a COMPOSITION-boundary observation between them, and the modexp chain "
    "that sits\n"
    "        between them is NOT part of this task, so this is reported as a finding to be "
    "adjudicated,\n"
    "        NOT as a proof that the program is wrong." % (v_runway, v_runway2))


# ═══════════════════════════════════════════════════════════════════════════════
# 12. THE SECOND SHIPPED ENVIRONMENT -- `idealPhysEnvG9` (PhysInstance.lean:317-322)
#     bits=9 cm=9 N=55 Ninv=391 pBase=0 wBase=200 accBase=1000 addBase=1100 gSep=3 pieceLen=4
#     A different N, a different modulus, a different layout, 512 branches instead of 4.
#     A single toy environment cannot distinguish a correct gadget from one tuned to it.
# ═══════════════════════════════════════════════════════════════════════════════
print("\n[12] the SECOND shipped environment `idealPhysEnvG9` (bits=9, cm=9, N=55, Ninv=391)")
B9, PB, WB, AB9, DB9 = 9, 0, 200, 1000, 1100
M9 = 1 << B9
note("idealPhysEnvG9 arithmetic: 55*391 mod 512 = %d ; uncompute constant (2^9-391) mod 512 = %d"
     % ((55 * 391) % M9, (M9 - 391) % M9))

bad12 = []
ins = parse(C["P9_addConstInto"])
for a in (0, 1, 5, 170, 341, 511):
    if rdreg(run(ins, mkreg(PB, B9, a)), PB, B9) != (a + 1) % M9:
        bad12.append(("addConstInto", a))
ins = parse(C["P9_ctrlAddConst"])          # accBase = 1000 here, NOT 0
for a in (0, 7, 300, 511):
    for cv in (0, 1):
        st = mkreg(AB9, B9, a)
        st[500] = bool(cv)
        o = run(ins, st)
        if rdreg(o, AB9, B9) != (a + (55 if cv else 0)) % M9:
            bad12.append(("ctrlAddConst", a, cv, rdreg(o, AB9, B9),
                          (a + (55 if cv else 0)) % M9))
        if rdreg(o, DB9, B9) != 0 or o.get(DB9 + B9, False) or o.get(500) != bool(cv):
            bad12.append(("ctrlAddConst-frame", a, cv))
ins = parse(C["P9_accYSwap"])
for a, y in ((0, 511), (170, 341), (1, 0)):
    o = run(ins, mkreg(PB, B9, a, mkreg(AB9, B9, y)))
    if (rdreg(o, PB, B9), rdreg(o, AB9, B9)) != (y, a):
        bad12.append(("accYSwapG", a, y))
ins = parse(C["P9_mulAcc"])
for a in (0, 3, 511):
    for s in (0, 1, 7, 200, 511):
        o = run(ins, mkreg(AB9, B9, a, mkreg(PB, B9, s)))
        if rdreg(o, AB9, B9) != (a + 55 * s) % M9 or rdreg(o, PB, B9) != s:
            bad12.append(("mulAccConst", a, s, rdreg(o, AB9, B9), (a + 55 * s) % M9))
ins = parse(C["P9_mulInPlace"])
for r in range(M9):
    o = run(ins, mkreg(PB, B9, r))
    if rdreg(o, PB, B9) != (55 * r) % M9 or rdreg(o, AB9, B9) != 0 \
            or rdreg(o, DB9, B9) != 0 or o.get(DB9 + B9, False):
        bad12.append(("mulInPlaceConst", r, rdreg(o, PB, B9), (55 * r) % M9,
                      rdreg(o, AB9, B9)))
if bad12:
    fail("idealPhysEnvG9: %d failures, first = %s" % (len(bad12), bad12[0]))
else:
    ok("at idealPhysEnvG9 all five arithmetic gadgets hold: addConstInto (+1 mod 512), "
       "ctrlAddConst (+55 iff ctrl), accYSwapG (9-wire transpose across a 1000-wire gap), "
       "mulAccConst (acc+55*src mod 512), mulInPlaceConst (reg <- 55*reg mod 512, acc=0, "
       "scratch clean) -- the last on ALL 512 register values")

for tag, base, k in (("P9_cosetPrep_p", PB, 1), ("P9_cosetPrep_w", WB, 0)):
    r12 = coset_check(tag, B9, 9, 55, 391, k, base, AB9, DB9)
    if r12 is None:
        continue
    im, bd, _ = r12
    if bd:
        fail("idealPhysEnvG9 %s: %d failures, first = %s" % (tag, len(bd), bd[0]))
    else:
        ok("idealPhysEnvG9 %s (regBase=%d, k=%d): branch j -> reg = (%d + 55j) mod 512 on ALL "
           "512 branches, accumulator ZERO, scratch clean" % (tag, base, k, k))

# CONTROL 12 -- the second env is genuinely a different test, not a relabelling
control("idealPhysEnvG9 uses N=55 (not 15), modulus 2^9 (not 2^6), cm=9 (512 branches, not 4) "
        "and puts the workspace 1000 wires away -- so a gadget that had been tuned to "
        "fullEnvG's constants could not pass both, and the two environments are independent "
        "evidence", (55 % 2 == 1) and (55 * 391) % M9 == 1 and (M9 - 391) % M9 != 0)

# CONTROL 12b -- the encoding disagreement of [11] is NOT an artefact of the toy env
pc12 = piece_count(9, 3)
b12 = [PB + p * 9 for p in range(pc12)]
acc12 = sorted(b + 2 * i + 1 for b in b12 for i in range(4))
cp12 = parse(C["P9_cosetPrep_p"])
cp12w = sorted(w for w in touched(cp12) if w < 100)
control("at idealPhysEnvG9 the SAME disagreement recurs: cosetPrepFromZero(regBase=0, bits=9) "
        "touches contiguous wires %s while gRunwayAdd(q=0) accumulates at %s and reads wire 0 "
        "as piece-0 carry-in -- so finding [11] is not an artefact of fullEnvG's toy constants"
        % (cp12w, acc12[:6]), cp12w == list(range(9)) and 0 not in acc12)


# ═══════════════════════════════════════════════════════════════════════════════
print("\n" + "=" * 92)
print("SUMMARY")
print("=" * 92)
nfired = sum(1 for _, f in CONTROLS if f)
print("  controls declared : %d" % len(CONTROLS))
print("  controls FIRED    : %d" % nfired)
print("  gadget defects    : %d  (a gadget failing its OWN spec)" % len(FAILS))
print("  findings          : %d  (composition-level, adjudicate separately)" % len(FINDINGS))
for m in FAILS:
    print("    DEFECT: " + m)
for m in FINDINGS:
    print("    FINDING: " + m)
dead = [l for l, f in CONTROLS if not f]
for l in dead:
    print("    CONTROL DID NOT FIRE: " + l)
if dead:
    print("\nRUN INVALID -- a control that does not fire proves nothing.")
    sys.exit(1)
if FAILS:
    print("\nDEFECTS FOUND.")
    sys.exit(1)
print("\nAll checks passed; all %d controls fired." % nfired)
