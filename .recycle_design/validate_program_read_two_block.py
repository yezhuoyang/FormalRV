"""
TWO-BLOCK read test.  The single-window test (validate_program_read_vs_sciqft.py) found the frozen
program's read is an exact inverse QFT, bit-reversed.  But GE2021's control register is TWO registers:

    scTwoRegIQFT a b t = scIQFTAt ((a+b)+t) 0 a  ;  scIQFTAt ((a+b)+t) a b
      (SemiClassicalTwoRegIQFT.lean:674-675)

Each `scIQFTAt base w` ladder ranges over `List.range' (base+k+1) (w-(k+1))` (:99) -- it NEVER leaves
its own block [base, base+w).  So the reference applies NO cross-block corrections: it is
IQFT_a (x) IQFT_b, exactly matching `liftedTwoRegQFT a b t`.

The frozen program's read (GE2021Paper.lean:477-486) is

    forRange "i" 0 wExp ( forRange "t" 0 (m*wExp + i)
                            cphaseC (recBase+t) (expWire+i) ((m*wExp+i) - t)
                          ; H (expWire+i) ; mzRecord ... )

whose `t` loop starts at 0 -- ALL earlier global outcomes, INCLUDING EARLIER BLOCKS.

If the two registers are independent (product input), cross-block corrections apply spurious phases to
block B conditioned on block A's outcomes.  This test decides whether that breaks the read.
"""

import numpy as np


def wire_bit(x, w, n):
    return (x >> (n - 1 - w)) & 1


def apply_classical_phase(psi, n, wire, theta):
    N = 1 << n
    out = psi.copy()
    for x in range(N):
        if wire_bit(x, wire, n):
            out[x] *= np.exp(1j * theta)
    return out


def apply_H(psi, n, wire):
    N = 1 << n
    out = np.zeros_like(psi)
    s = 1.0 / np.sqrt(2.0)
    bv = 1 << (n - 1 - wire)
    for x in range(N):
        b = wire_bit(x, wire, n)
        x0, x1 = x & ~bv, x | bv
        if b == 0:
            out[x0] += s * psi[x]; out[x1] += s * psi[x]
        else:
            out[x0] += s * psi[x]; out[x1] += -s * psi[x]
    return out


def measure(psi, n, wire):
    N = 1 << n
    p1 = sum(abs(psi[x]) ** 2 for x in range(N) if wire_bit(x, wire, n))
    bit = 1 if p1 > 0.5 else 0
    out = psi.copy()
    for x in range(N):
        if wire_bit(x, wire, n) != bit:
            out[x] = 0.0
    return bit, out / np.linalg.norm(out), max(p1, 1 - p1)


def bit_reversal_block(psi, n, base, w):
    """`map_qubits (.+base) (bit_reversal_swaps w)` -- reverse wires [base, base+w)."""
    N = 1 << n
    out = np.zeros_like(psi)
    for x in range(N):
        bits = [wire_bit(x, q, n) for q in range(n)]
        blk = bits[base:base + w][::-1]
        nb = bits[:base] + blk + bits[base + w:]
        xr = 0
        for q in range(n):
            xr |= nb[q] << (n - 1 - q)
        out[xr] = psi[x]
    return out


def two_reg_product_state(a, b):
    """QFT_a|yA> (x) QFT_b|yB> for every (yA,yB): returns a dict."""
    out = {}
    A, B = 1 << a, 1 << b
    for yA in range(A):
        for yB in range(B):
            va = np.exp(2j * np.pi * np.arange(A) * yA / A) / np.sqrt(A)
            vb = np.exp(2j * np.pi * np.arange(B) * yB / B) / np.sqrt(B)
            out[(yA, yB)] = np.kron(va, vb)     # wire 0 = MSB => block A occupies the HIGH bits
    return out


def reference_two_reg(psi, a, b):
    """scIQFTAt 0 a ; scIQFTAt a b -- each with its own bit reversal, NO cross-block corrections."""
    n = a + b
    outc = {}
    worst = 1.0
    for (base, w) in ((0, a), (a, b)):
        psi = bit_reversal_block(psi, n, base, w)
        for k in range(w - 1, -1, -1):
            for jc in range(base + k + 1, base + w):        # WITHIN the block only
                if outc[jc] == 1:
                    psi = apply_classical_phase(psi, n, base + k, -np.pi / 2 ** (jc - (base + k)))
            psi = apply_H(psi, n, base + k)
            bit, psi, p = measure(psi, n, base + k)
            outc[base + k] = bit
            worst = min(worst, p)
    va = sum(outc[q] << (a - 1 - q) for q in range(a))
    vb = sum(outc[a + q] << (b - 1 - q) for q in range(b))
    return va, vb, worst


def program_two_block(psi, a, b, restrict_to_block):
    """The frozen program's read over two blocks laid out as wires [0,a) then [a,a+b).
    `restrict_to_block=False` = the FROZEN body (t from 0, all earlier globals).
    `restrict_to_block=True`  = the proposed repair (t from the block base)."""
    n = a + b
    outc = {}
    worst = 1.0
    for (base, w) in ((0, a), (a, b)):
        for i in range(w):
            g = base + i                                    # global bit index of the live wire
            lo = base if restrict_to_block else 0
            for t in range(lo, g):
                if outc[t] == 1:
                    psi = apply_classical_phase(psi, n, g, -np.pi / 2 ** (g - t))
            psi = apply_H(psi, n, g)
            bit, psi, p = measure(psi, n, g)
            outc[g] = bit
            worst = min(worst, p)
    # program labels are bit-reversed WITHIN each block (established by the single-window test)
    va = sum(outc[q] << q for q in range(a))
    vb = sum(outc[a + q] << q for q in range(b))
    return va, vb, worst


def main():
    print("=" * 78)
    print("TWO-BLOCK READ:  frozen program (global t-loop)  vs  scTwoRegIQFT (per-block ladders)")
    print("=" * 78)
    for (a, b) in ((2, 2), (2, 3), (3, 2)):
        states = two_reg_product_state(a, b)
        ref_ok = frozen_ok = repaired_ok = 0
        total = len(states)
        wr = wf = wp = 1.0
        for (yA, yB), psi in states.items():
            ra, rb, w1 = reference_two_reg(psi.copy(), a, b)
            fa, fb, w2 = program_two_block(psi.copy(), a, b, restrict_to_block=False)
            pa, pb, w3 = program_two_block(psi.copy(), a, b, restrict_to_block=True)
            wr, wf, wp = min(wr, w1), min(wf, w2), min(wp, w3)
            ref_ok += (ra == yA and rb == yB)
            frozen_ok += (fa == yA and fb == yB)
            repaired_ok += (pa == yA and pb == yB)
        print(f"\n--- a={a}, b={b}   ({total} product inputs) ---")
        print(f"  reference scTwoRegIQFT : {ref_ok:3d}/{total} correct   worst branch prob {wr:.6f}")
        print(f"  FROZEN program (t from 0)      : {frozen_ok:3d}/{total} correct   worst branch prob {wf:.6f}")
        print(f"  repaired (t from block base)   : {repaired_ok:3d}/{total} correct   worst branch prob {wp:.6f}")
        if frozen_ok < total or wf < 1 - 1e-9:
            print("  *** FROZEN PROGRAM READ IS DEFECTIVE ACROSS BLOCKS ***")
        if repaired_ok == total and wp > 1 - 1e-9:
            print("  => the block-base restriction REPAIRS it (exact, deterministic).")


if __name__ == "__main__":
    main()
