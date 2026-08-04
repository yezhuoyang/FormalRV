#!/usr/bin/env python3
"""
The TWO Lean lemmas about to be written, validated separately.

After gLoop1's leading `cxCascade[w1, 1, expBase + j*w1, 1, addrBase]`:

  (A)  addr band bits ARE the window bits
         f'(addrBase + i) = (window w1 e j).testBit i        for i < w1
       — requires the address band CLEAN on entry.

  (B)  the decoded address IS the window value
         addrNat w1 (fun i => f'(addrBase + i)) = window w1 e j

Both mirror the ESTABLISHED idiom at GidneyRunwayMul.lean:217-225
(`haddr` via `window_testBit`, then `hdec` via `decodeReg_eq_mod_of_testBit` + `mod_eq_of_lt`).

Definitions matched to the repo:
  WindowedArith.window w x j            = (x / (2^w)^j) % 2^w        (WindowedArith.lean:27)
  BQAlgo.decodeReg idx n f              = sum_{i<n} [f (idx i)] * 2^i (Adder.lean:28)
  LookupValue.addrNat a addr            = decodeReg (fun i => i) a addr
"""


def window(w, x, j):
    return (x // (2 ** w) ** j) % 2 ** w


def decodeReg(idx, n, f):
    return sum((2 ** i if f(idx(i)) else 0) for i in range(n))


def addrNat(a, addr):
    return decodeReg(lambda i: i, a, addr)


def cxCascade_apply(n, cStride, cBase, tStride, tBase, f):
    """Circ.applyNat of cxCascade: for i<n, CX (cBase+cStride*i) -> (tBase+tStride*i)."""
    cur = dict()

    def get(k):
        return cur[k] if k in cur else f(k)
    for i in range(n):
        c = cBase + cStride * i
        t = tBase + tStride * i
        cur[t] = get(t) ^ get(c)
    return get


import random                                                     # noqa: E402

print("=" * 74)
print("A  addr band bits == window bits   (address band CLEAN on entry)")
print("=" * 74)
random.seed(3)
ok = bad = 0
for _ in range(2000):
    w1 = random.randint(1, 5)
    j = random.randint(0, 3)
    expBase = random.choice([0, 7, 64])
    addrBase = expBase + 200
    e = random.randint(0, 2 ** (w1 * (j + 2)) - 1)

    def f(k, e=e, expBase=expBase, w1=w1, j=j):
        # exponent in the exp band; EVERYTHING else clean (address band included)
        if expBase <= k < expBase + 64:
            return bool((e >> (k - expBase)) & 1)
        return False
    out = cxCascade_apply(w1, 1, expBase + j * w1, 1, addrBase, f)
    wv = window(w1, e, j)
    good = all(out(addrBase + i) == bool((wv >> i) & 1) for i in range(w1))
    ok, bad = (ok + 1, bad) if good else (ok, bad + 1)
print(f"  f'(addrBase+i) == (window w1 e j).testBit i : {ok}/{ok+bad}")

print()
print("=" * 74)
print("B  decoded address == window value")
print("=" * 74)
ok = bad = 0
for _ in range(2000):
    w1 = random.randint(1, 5)
    j = random.randint(0, 3)
    expBase = random.choice([0, 7, 64])
    addrBase = expBase + 200
    e = random.randint(0, 2 ** (w1 * (j + 2)) - 1)

    def f(k, e=e, expBase=expBase):
        return bool((e >> (k - expBase)) & 1) if expBase <= k < expBase + 64 else False
    out = cxCascade_apply(w1, 1, expBase + j * w1, 1, addrBase, f)
    got = addrNat(w1, lambda i, out=out, addrBase=addrBase: out(addrBase + i))
    ok, bad = (ok + 1, bad) if got == window(w1, e, j) else (ok, bad + 1)
print(f"  addrNat w1 (f' ∘ (addrBase+·)) == window w1 e j : {ok}/{ok+bad}")

print()
print("=" * 74)
print("C  NEGATIVE CONTROL — a DIRTY address band breaks (A), attributably")
print("=" * 74)
broke = 0
for _ in range(400):
    w1, j = 3, 1
    expBase, addrBase = 0, 200
    e = random.randint(0, 2 ** 12 - 1)
    dirt = random.randint(1, 2 ** w1 - 1)                    # nonzero junk in the address band

    def f(k, e=e, dirt=dirt, addrBase=addrBase):
        if 0 <= k < 64:
            return bool((e >> k) & 1)
        if addrBase <= k < addrBase + 8:
            return bool((dirt >> (k - addrBase)) & 1)
        return False
    out = cxCascade_apply(w1, 1, expBase + j * w1, 1, addrBase, f)
    got = addrNat(w1, lambda i, out=out: out(addrBase + i))
    if got != window(w1, e, j):
        broke += 1
print(f"  dirty address band gives the WRONG decoded address: {broke}/400")
print("  (and the value it gives is window XOR dirt — the cascade XORs, it does not overwrite)")
xor_form = 0
for _ in range(400):
    w1, j = 3, 1
    expBase, addrBase = 0, 200
    e = random.randint(0, 2 ** 12 - 1)
    dirt = random.randint(0, 2 ** w1 - 1)

    def f(k, e=e, dirt=dirt, addrBase=addrBase):
        if 0 <= k < 64:
            return bool((e >> k) & 1)
        if addrBase <= k < addrBase + 8:
            return bool((dirt >> (k - addrBase)) & 1)
        return False
    out = cxCascade_apply(w1, 1, expBase + j * w1, 1, addrBase, f)
    got = addrNat(w1, lambda i, out=out: out(addrBase + i))
    if got == (window(w1, e, j) ^ dirt):
        xor_form += 1
print(f"  decoded address == window XOR dirt on: {xor_form}/400")

print()
print("=" * 74)
print("D  does the EXPONENT need to fit?  probe e >= 2^(w1*(j+1))")
print("=" * 74)
ok = bad = 0
for _ in range(600):
    w1 = random.randint(1, 4)
    j = random.randint(0, 2)
    expBase, addrBase = 0, 200
    e = random.randint(2 ** (w1 * (j + 1)), 2 ** (w1 * (j + 3)))   # deliberately OVERFLOWING
    def f(k, e=e):
        return bool((e >> k) & 1) if 0 <= k < 64 else False
    out = cxCascade_apply(w1, 1, expBase + j * w1, 1, addrBase, f)
    got = addrNat(w1, lambda i, out=out: out(addrBase + i))
    ok, bad = (ok + 1, bad) if got == window(w1, e, j) else (ok, bad + 1)
print(f"  still correct with an oversized exponent: {ok}/{ok+bad}")
print("  => NO upper bound on e is needed; `window` already truncates.")
