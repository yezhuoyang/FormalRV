#!/usr/bin/env python3
"""
Does `gLoop1`'s copy-lookup-uncopy sandwich read the table at the j-th EXPONENT WINDOW?

    cxCascade[w1, 1, expBase + j*w1, 1, addrBase]     -- copy window j into the address band
  ; lookupPP  [w1, D, addrBase, ppBase, dlogBase, 3, tOff + j*2^w1]
  ; cxCascade[w1, 1, expBase + j*w1, 1, addrBase]     -- uncopy

The `lookupPP` theorems already landed say the table is read at `addrNat` of the ADDRESS BAND.
This asks the question that actually matters for loop1: after the leading `cxCascade`, is that
`addrNat` the exponent window?  And what side conditions does the sandwich need?

Reuses the faithful `Circ`/`instantiate` model from validate_substE_instantiate_commute.py and adds
`Circ.applyNat` (GateLang.lean:238 — H/measure/cif are the IDENTITY, exactly as in Lean).
"""
import sys, os, random, itertools
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from validate_substE_instantiate_commute import (          # noqa: E402
    V, L, Add, Mul, Pow, Idx, TestBit, SKIP, X, CX, CCX, H, Meas, Cif, CZ, Call, Seq, Ite,
    ForRange, ForRangeDown, eval_e, inst, GENV, ppBody, relBody, lookupPPBody, gates)


# ── Circ.applyNat, faithful to GateLang.lean:238-264 ──
def applyNat(env, c, f):
    t = c[0]
    if t == 'skip':
        return f
    if t == 'X':
        q = eval_e(c[1], env, [])
        return lambda i, f=f, q=q: (not f(q)) if i == q else f(i)
    if t == 'CX':
        a = eval_e(c[1], env, []); b = eval_e(c[2], env, [])
        return lambda i, f=f, a=a, b=b: (f(b) ^ f(a)) if i == b else f(i)
    if t == 'CCX':
        a = eval_e(c[1], env, []); b = eval_e(c[2], env, []); d = eval_e(c[3], env, [])
        return lambda i, f=f, a=a, b=b, d=d: (f(d) ^ (f(a) and f(b))) if i == d else f(i)
    if t in ('H', 'Rz', 'measure', 'cif', 'inv', 'prim', 'call'):
        return f                       # blind — exactly Lean's applyNat
    if t == 'ctrl':
        return applyNat(env, c[2], f) if f(eval_e(c[1], env, [])) else f
    if t == 'seq':
        return applyNat(env, c[2], applyNat(env, c[1], f))
    if t == 'ite':
        raise ValueError("ite must be resolved by instantiate first")
    raise ValueError(t)


# ── the frozen cxCascade body (GidneyPrograms `cxCascade`) ──
# params ["n","cStride","cBase","tStride","tBase"];  body copies cBase+cStride*i -> tBase+tStride*i
cxCascadeBody = ForRange("i", L(0), V("n"),
                         CX(Add(V("cBase"), Mul(V("cStride"), V("i"))),
                            Add(V("tBase"), Mul(V("tStride"), V("i")))))
GENV2 = GENV + [{'name': "cxCascade",
                 'params': ["n", "cStride", "cBase", "tStride", "tBase"],
                 'body': cxCascadeBody}]

# ── the sandwich, exactly as gLoop1 writes it (Gidney2025Direct.lean:781-785, :794-795) ──
sandwich = Seq(
    Call("cxCascade", [V("w1"), L(1), Add(V("expBase"), Mul(V("j"), V("w1"))), L(1),
                       V("addrBase")]),
    Call("lookupPP", [V("w1"), V("D"), V("addrBase"), V("ppBase"), V("dlogBase"), L(3),
                      Add(V("tOff"), Mul(V("j"), Pow(L(2), V("w1"))))]),
    Call("cxCascade", [V("w1"), L(1), Add(V("expBase"), Mul(V("j"), V("w1"))), L(1),
                       V("addrBase")]))


def moebius_block(a, Lf):
    def tf(z):
        off = z % (2 ** a)
        base = z - off
        acc = 0
        for S in range(2 ** a):
            if S & off == S:
                acc ^= Lf(base + S)
        return acc
    return tf


def run(w1, D, expBase, addrBase, ppBase, dlogBase, tOff, j, exponent, Lf, fuel=20):
    """Instantiate the sandwich and run it on a basis state carrying `exponent` in the exp band."""
    a = w1
    aenv = [("Tanf", moebius_block(a, Lf))]
    env = [("w1", w1), ("D", D), ("expBase", expBase), ("addrBase", addrBase),
           ("ppBase", ppBase), ("dlogBase", dlogBase), ("tOff", tOff), ("j", j)]
    circ = inst(GENV2, aenv, fuel, env, sandwich)
    # input: exponent bits on expBase+..., pp band clean, dlog band clean, address band clean
    def f0(i):
        if expBase <= i < expBase + 64:
            return bool((exponent >> (i - expBase)) & 1)
        return False
    out = applyNat(env, circ, f0)
    return circ, f0, out


print("=" * 76)
print("E1  does the sandwich read T at the j-th EXPONENT WINDOW?")
print("=" * 76)
random.seed(5)
ok = bad = 0
for trial in range(300):
    w1 = random.randint(1, 3)
    D = random.randint(1, 4)
    j = random.randint(0, 2)
    expBase, addrBase, ppBase, dlogBase = 0, 200, 300, 100
    tOff = 0
    exponent = random.randint(0, 2 ** (w1 * (j + 1) + 2) - 1)
    s = random.randint(1, 99991)
    Lf = lambda z, s=s: (z * s + 13) % 4096
    circ, f0, out = run(w1, D, expBase, addrBase, ppBase, dlogBase, tOff, j, exponent, Lf)
    window = (exponent >> (j * w1)) & (2 ** w1 - 1)          # the j-th exponent window
    row = tOff + j * 2 ** w1 + window
    good = True
    for jOut in range(D):
        want = f0(dlogBase + 3 * jOut) ^ bool((Lf(row) >> jOut) & 1)
        if out(dlogBase + 3 * jOut) != want:
            good = False
    ok, bad = (ok + 1, bad) if good else (ok, bad + 1)
    if not good and bad <= 2:
        print(f"  MISMATCH w1={w1} D={D} j={j} exp={exponent} window={window} row={row}")
print(f"  dlog band == input XOR bit_jOut(T[tOff + j*2^w1 + window_j]) : {ok}/{ok+bad}")

print()
print("=" * 76)
print("E2  is the leading cxCascade LOAD-BEARING?  (drop it -> reads the wrong row)")
print("=" * 76)
sandwich_nocopy = Seq(
    Call("lookupPP", [V("w1"), V("D"), V("addrBase"), V("ppBase"), V("dlogBase"), L(3),
                      Add(V("tOff"), Mul(V("j"), Pow(L(2), V("w1"))))]))
diff = 0
for trial in range(60):
    w1, D, j = 2, 3, 1
    expBase, addrBase, ppBase, dlogBase, tOff = 0, 200, 300, 100, 0
    exponent = random.randint(1, 2 ** 8 - 1)
    s = random.randint(1, 9999)
    Lf = lambda z, s=s: (z * s + 13) % 4096
    aenv = [("Tanf", moebius_block(w1, Lf))]
    env = [("w1", w1), ("D", D), ("expBase", expBase), ("addrBase", addrBase),
           ("ppBase", ppBase), ("dlogBase", dlogBase), ("tOff", tOff), ("j", j)]
    def f0(i):
        return bool((exponent >> (i - expBase)) & 1) if expBase <= i < expBase + 64 else False
    o1 = applyNat(env, inst(GENV2, aenv, 20, env, sandwich), f0)
    o2 = applyNat(env, inst(GENV2, aenv, 20, env, sandwich_nocopy), f0)
    if any(o1(dlogBase + 3 * k) != o2(dlogBase + 3 * k) for k in range(D)):
        diff += 1
print(f"  with vs without the leading copy differ on the dlog band: {diff}/60 trials")
print("  (without it the address band is CLEAN, so the row read is always tOff + j*2^w1 + 0)")

print()
print("=" * 76)
print("E3  does the trailing cxCascade RESTORE the address band?")
print("=" * 76)
clean = True
for trial in range(60):
    w1, D, j = 3, 2, 1
    expBase, addrBase, ppBase, dlogBase, tOff = 0, 200, 300, 100, 0
    exponent = random.randint(0, 2 ** 12 - 1)
    s = random.randint(1, 9999)
    Lf = lambda z, s=s: (z * s + 13) % 4096
    circ, f0, out = run(w1, D, expBase, addrBase, ppBase, dlogBase, tOff, j, exponent, Lf)
    if any(out(addrBase + i) != f0(addrBase + i) for i in range(w1 + 2)):
        clean = False
print(f"  address band returns to its input value on every trial: {clean}")

print()
print("=" * 76)
print("E4  WHICH DISJOINTNESS is actually needed?  probe overlapping layouts")
print("=" * 76)
w1, D, j, tOff = 2, 3, 0, 0
Lf = lambda z: (z * 7 + 13) % 4096
base = dict(expBase=0, addrBase=200, ppBase=300, dlogBase=100)
for name, lay in [("disjoint (baseline)", dict(base)),
                  ("dlog band overlaps pp band", dict(base, dlogBase=300)),
                  ("address band overlaps pp band", dict(base, addrBase=300)),
                  ("dlog band overlaps address band", dict(base, dlogBase=200))]:
    exponent = 0b1011
    try:
        circ, f0, out = run(w1, D, lay['expBase'], lay['addrBase'], lay['ppBase'],
                            lay['dlogBase'], tOff, j, exponent, Lf)
        window = (exponent >> (j * w1)) & (2 ** w1 - 1)
        row = tOff + j * 2 ** w1 + window
        agree = all(out(lay['dlogBase'] + 3 * k)
                    == (f0(lay['dlogBase'] + 3 * k) ^ bool((Lf(row) >> k) & 1))
                    for k in range(D))
        print(f"  {name:34s} -> table read correct: {agree}")
    except Exception as e:
        print(f"  {name:34s} -> ERROR {e}")

print()
print("=" * 76)
print("E5  gate count of the instantiated sandwich (non-vacuity)")
print("=" * 76)
for w1 in (1, 2, 3):
    circ, _, _ = run(w1, 3, 0, 200, 300, 100, 0, 1, 0b101101, lambda z: (z * 7 + 13) % 4096)
    print(f"  w1={w1}: {len(gates(circ))} emitted gates")
