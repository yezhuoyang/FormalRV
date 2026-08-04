#!/usr/bin/env python3
"""
validate_lookuppp_anf.py
========================
NUMERICAL VALIDATION of what `lookupPP` computes, BEFORE the Lean bridge is written.

`lookupPP` (Gidney2025Vocab.lean:32-47) is three factors:

    powerProduct a addrBase ppBase
  ; forRange S < 2^a.  forRange jOut < W.
        ite (Tanf[tOff+S].testBit jOut) (CX (ppBase+S) (posBase + posStride*jOut)) skip
  ; powerProductRelease a addrBase ppBase

FACTOR 1 is already proved forall-width in Lean:
    ppBody_value : applyNat (ppBody k addrBase ppBase) f (ppBase+S) = ppSpec k addr S
    ppSpec k addr S = (range k).all (fun i => !S.testBit i || addr i)
i.e.  pp[S] = AND of the address bits selected by S  =  [S subset of supp(addr)].

FACTOR 2 (the cascade) is the open bridge.  Its effect on output wire jOut is

    out[jOut]  ^=  XOR over { S < 2^a : Tanf[tOff+S].testBit jOut }  of  pp[S]
               =   XOR over { S subset supp(addr) }  of  Tanf[tOff+S].testBit jOut

The claim to be proved is that this equals `T[addr].testBit jOut`, where `Tanf` is the ANF
(Moebius) transform of the real table `T`.  `Arithmetic/PowerProductLookup/ANF.anf_eval_decodeReg`
is exactly that identity in Finset form; the Lean work is a SHAPE BRIDGE from the circuit's
`forRange S < 2^a` + `ite` to that `Finset.powerset.fold`.

WHAT THIS SCRIPT CHECKS
  1  ppSpec  ==  [S subset supp(addr)]                       (factor 1's spec, restated)
  2  the Moebius transform is an involution over GF(2)
  3  THE HEADLINE: cascade output == T[addr], exhaustively, for random tables
  4  attributable negative controls: it FAILS if Tanf is not the transform, and it FAILS
     if the subset test is replaced by equality (i.e. a plain indexed read)
  5  the `tOff` row offset behaves as a table-row selector (the gLoop1 capture-bug shape)
"""

import sys
import itertools
import random

try:
    sys.stdout.reconfigure(encoding="utf-8")
except Exception:
    pass

random.seed(20260801)


# ---------------------------------------------------------------- factor 1: ppSpec
def pp_spec(a, addr, S):
    """Lean: ppSpec a addr S = (range a).all (fun i => !S.testBit i || addr i)."""
    return all(((S >> i) & 1) == 0 or addr(i) for i in range(a))


def subset_of_support(a, addr, S):
    """S's set bits are a subset of the address's set bits."""
    return all(((S >> i) & 1) == 0 or addr(i) for i in range(a))


def addr_nat(a, addr):
    return sum((1 << i) for i in range(a) if addr(i))


# ---------------------------------------------------------------- Moebius / ANF over GF(2)
def anf_transform(T, a):
    """Tanf[S] = XOR over sub subset S of T[sub].  Involutive over GF(2)."""
    out = []
    for S in range(1 << a):
        acc = 0
        sub = S
        while True:
            acc ^= T[sub]
            if sub == 0:
                break
            sub = (sub - 1) & S
        out.append(acc)
    return out


# ---------------------------------------------------------------- factor 2: the cascade
def cascade(a, W, Tanf, tOff, addr):
    """Effect of the frozen double loop on the W output bits, starting from 0.

    out[jOut] ^= XOR over { S : Tanf[tOff+S].testBit jOut } of pp[S].
    Written exactly as the circuit runs it: S outer, jOut inner, ite on a COMPILE-TIME table bit.
    """
    out = [0] * W
    for S in range(1 << a):
        for jOut in range(W):
            if (Tanf[tOff + S] >> jOut) & 1:          # the `ite` guard, classical
                if pp_spec(a, addr, S):                # the CX control wire, quantum value
                    out[jOut] ^= 1
    return out


def bits_of(n, W):
    return [(n >> j) & 1 for j in range(W)]


# ================================================================ EXP 1
print("=" * 78)
print("EXP 1 — ppSpec IS the subset indicator (factor 1's spec, restated)")
print("=" * 78)
ok1 = True
for a in range(1, 5):
    for amask in range(1 << a):
        addr = lambda i, m=amask: bool((m >> i) & 1)
        for S in range(1 << a):
            ok1 &= (pp_spec(a, addr, S) == subset_of_support(a, addr, S))
print(f"  ppSpec == [S ⊆ supp(addr)] for a = 1..4, all addresses, all S: {ok1}")

# ================================================================ EXP 2
print()
print("=" * 78)
print("EXP 2 — the Moebius/ANF transform is an INVOLUTION over GF(2)")
print("=" * 78)
ok2 = True
for a in range(1, 5):
    T = [random.getrandbits(8) for _ in range(1 << a)]
    ok2 &= (anf_transform(anf_transform(T, a), a) == T)
print(f"  anf(anf(T)) == T for a = 1..4, random 8-bit tables: {ok2}")

# ================================================================ EXP 3  (headline)
print()
print("=" * 78)
print("EXP 3 — HEADLINE: the cascade computes T[addr], exhaustively")
print("=" * 78)
ok3 = True
detail = None
for a in range(1, 5):
    W = 6
    T = [random.getrandbits(W) for _ in range(1 << a)]
    Tanf = anf_transform(T, a)
    for amask in range(1 << a):
        addr = lambda i, m=amask: bool((m >> i) & 1)
        got = cascade(a, W, Tanf, 0, addr)
        want = bits_of(T[addr_nat(a, addr)], W)
        if got != want:
            ok3 = False
            detail = (a, amask, got, want)
print(f"  cascade(Tanf) == T[addr] for a = 1..4, W = 6, all addresses: {ok3}")
if detail:
    print(f"    first mismatch: a={detail[0]} addr={detail[1]} got={detail[2]} want={detail[3]}")
print("  => the circuit reads the table at the DECODED address, and the table it is handed")
print("     (`Tanf`) must be the ANF/Moebius transform of the logical table `T`.")

# ================================================================ EXP 4  (controls)
print()
print("=" * 78)
print("EXP 4 — ATTRIBUTABLE NEGATIVE CONTROLS")
print("=" * 78)
# (a) hand the circuit the RAW table instead of its transform
a, W = 3, 6
T = [random.getrandbits(W) for _ in range(1 << a)]
Tanf = anf_transform(T, a)
bad_raw = 0
for amask in range(1 << a):
    addr = lambda i, m=amask: bool((m >> i) & 1)
    if cascade(a, W, T, 0, addr) != bits_of(T[addr_nat(a, addr)], W):
        bad_raw += 1
print(f"  (a) raw table instead of its ANF transform: {bad_raw}/{1 << a} addresses WRONG"
      "   <- the transform is load-bearing")

# (b) replace the SUBSET test by EQUALITY (i.e. a plain indexed read, not a power-product read)
def cascade_eq(a, W, Tab, addr):
    out = [0] * W
    A = addr_nat(a, addr)
    for S in range(1 << a):
        for jOut in range(W):
            if (Tab[S] >> jOut) & 1:
                if S == A:
                    out[jOut] ^= 1
    return out

bad_eq = 0
for amask in range(1 << a):
    addr = lambda i, m=amask: bool((m >> i) & 1)
    if cascade_eq(a, W, Tanf, addr) != bits_of(T[addr_nat(a, addr)], W):
        bad_eq += 1
print(f"  (b) subset test replaced by equality:       {bad_eq}/{1 << a} addresses WRONG"
      "   <- pp[] really is a POWER PRODUCT, not a one-hot decode")

# (c) does it fire on EVERY table, or is EXP 3 an artefact of a lucky one?
trials, allok = 40, True
for _ in range(trials):
    T2 = [random.getrandbits(W) for _ in range(1 << a)]
    Tanf2 = anf_transform(T2, a)
    for amask in range(1 << a):
        addr = lambda i, m=amask: bool((m >> i) & 1)
        allok &= (cascade(a, W, Tanf2, 0, addr) == bits_of(T2[addr_nat(a, addr)], W))
print(f"  (c) {trials} further random tables, all addresses: {allok}   <- not a lucky table")

# ================================================================ EXP 5
print()
print("=" * 78)
print("EXP 5 — the `tOff` ROW OFFSET selects a table ROW (the gLoop1 capture-bug shape)")
print("=" * 78)
a, W, rows = 2, 4, 3
Ts = [[random.getrandbits(W) for _ in range(1 << a)] for _ in range(rows)]
flat_anf = []
for r in range(rows):
    flat_anf += anf_transform(Ts[r], a)
ok5 = True
for r in range(rows):
    for amask in range(1 << a):
        addr = lambda i, m=amask: bool((m >> i) & 1)
        got = cascade(a, W, flat_anf, r * (1 << a), addr)
        ok5 &= (got == bits_of(Ts[r][addr_nat(a, addr)], W))
print(f"  tOff = r·2^a selects row r, for {rows} rows, all addresses: {ok5}")
print("  => `tOff` is a ROW selector, which is why `gLoop1` passing `tOff + j*2^w1` and the")
print("     binder capture on `j` (Vocab:35-41) moved the READ to the wrong row.")

print()
print("=" * 78)
print("SUMMARY")
print("=" * 78)
print(f"  EXP1 ppSpec = subset indicator ..... {ok1}")
print(f"  EXP2 ANF is an involution .......... {ok2}")
print(f"  EXP3 cascade == T[addr] ............ {ok3}   <- THE CLAIM TO PROVE")
print(f"  EXP4 controls fire ................. raw={bad_raw>0}, eq={bad_eq>0}, robust={allok}")
print(f"  EXP5 tOff selects a row ............ {ok5}")
