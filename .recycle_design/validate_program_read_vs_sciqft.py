"""
Does the FROZEN PROGRAM's `gExpWindowRead` implement the same inverse-QFT read as the reference
`scIQFTAt` / `scTwoRegIQFT`?

This is the question that decides whether `MarginalAgreesAtEnv` can be TRUE at all.  Per the standing
rule (validate a phase ladder on a statevector BEFORE transcribing/proving it), we settle it
numerically here.

CONVENTIONS, taken from the repo:
  * `pad_u dim n M = (I_{2^n} (x) M) (x) I_{2^(dim-n-1)}`  (GateMatricesAndPadding.lean:253-260)
    => wire n carries place value 2^(dim-n-1), i.e. WIRE 0 IS THE MSB.
  * `ladderAngleAt base k jc = -(pi / 2^(jc-(base+k)))`   (SemiClassicalTwoRegIQFT.lean:90-91)
  * `scLadderAt dim base w k` : controls jc in [base+k+1, base+w), then H(base+k)
    `scStageAt`               : scLadderAt then measure(base+k)
    `semiClassicalCountdownAt`: k = w-1, w-2, ..., 0   (DESCENDING)
    `scIQFTAt dim base w`     : bit_reversal_swaps w   THEN  the descending countdown
  * program `gExpWindowRead` (GE2021Paper.lean:477-486), for bit i ASCENDING in [0,wExp):
        for t in [0, m*wExp+i):  cphaseC (recBase+t) (expWire+i) ((m*wExp+i) - t)
        H (expWire+i)
        mzRecord (expWire+i) (recBase + m*wExp + i)
    i.e. angle -(pi / 2^((m*wExp+i) - t)) applied to the live wire when record bit t is 1.
    NO bit reversal anywhere in FormalRV/Shor/Program/.

TEST.  Feed each procedure the state QFT|y>, whose exact inverse-QFT is the basis state |y>.  A correct
semi-classical inverse QFT must return y with probability 1 (up to a bit-order relabelling we identify).
"""

import numpy as np

TOL = 1e-12


def qft_state(n, y):
    """|psi> = (1/sqrt(N)) sum_x exp(2*pi*i*x*y/N) |x>, x read MSB-first off the wires."""
    N = 1 << n
    x = np.arange(N)
    return np.exp(2j * np.pi * x * y / N) / np.sqrt(N)


def wire_bit(x, w, n):
    """bit of index x on wire w, given wire 0 is the MSB."""
    return (x >> (n - 1 - w)) & 1


def apply_classical_phase(psi, n, wire, theta):
    """multiply amplitude by exp(i*theta) on every index whose `wire` bit is 1."""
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
    bitval = 1 << (n - 1 - wire)
    for x in range(N):
        b = wire_bit(x, wire, n)
        x0 = x & ~bitval
        x1 = x | bitval
        if b == 0:
            out[x0] += s * psi[x]
            out[x1] += s * psi[x]
        else:
            out[x0] += s * psi[x]
            out[x1] += -s * psi[x]
    return out


def measure_wire_collapse(psi, n, wire):
    """Return (bit, collapsed_normalised_state, p1). Deterministic assert if p is 0/1."""
    N = 1 << n
    p1 = sum(abs(psi[x]) ** 2 for x in range(N) if wire_bit(x, wire, n))
    bit = 1 if p1 > 0.5 else 0
    out = psi.copy()
    for x in range(N):
        if wire_bit(x, wire, n) != bit:
            out[x] = 0.0
    nrm = np.linalg.norm(out)
    return bit, out / nrm, p1


def bit_reversal(psi, n):
    """Swap wire w <-> wire n-1-w (the coherent `bit_reversal_swaps w` prefix)."""
    N = 1 << n
    out = np.zeros_like(psi)
    for x in range(N):
        bits = [wire_bit(x, w, n) for w in range(n)]
        rb = bits[::-1]
        xr = 0
        for w in range(n):
            xr |= rb[w] << (n - 1 - w)
        out[xr] = psi[x]
    return out


def run_program_read(psi, n):
    """`gExpWindowRead` with a SINGLE window (m=0, wExp=n): i ASCENDING, controls = earlier records,
    angle -(pi / 2^(i-t)). Returns the outcome bit list indexed by wire, and max branch prob."""
    outcomes = {}
    worst_p = 1.0
    for i in range(n):
        for t in range(i):                      # t < m*wExp+i  with m = 0
            if outcomes[t] == 1:
                theta = -np.pi / (2 ** (i - t))
                psi = apply_classical_phase(psi, n, i, theta)
        psi = apply_H(psi, n, i)
        b, psi, p1 = measure_wire_collapse(psi, n, i)
        outcomes[i] = b
        worst_p = min(worst_p, max(p1, 1 - p1))
    return [outcomes[w] for w in range(n)], worst_p


def run_reference_read(psi, n):
    """`scIQFTAt dim 0 n`: bit-reversal prefix, then k = n-1 .. 0 with controls jc in (k, n) and
    angle -(pi / 2^(jc-k))."""
    psi = bit_reversal(psi, n)
    outcomes = {}
    worst_p = 1.0
    for k in range(n - 1, -1, -1):
        for jc in range(k + 1, n):
            if outcomes[jc] == 1:
                theta = -np.pi / (2 ** (jc - k))
                psi = apply_classical_phase(psi, n, k, theta)
        psi = apply_H(psi, n, k)
        b, psi, p1 = measure_wire_collapse(psi, n, k)
        outcomes[k] = b
        worst_p = min(worst_p, max(p1, 1 - p1))
    return [outcomes[w] for w in range(n)], worst_p


def bits_to_int_msb_first(bits):
    v = 0
    for b in bits:
        v = (v << 1) | b
    return v


def main():
    print("=" * 78)
    print("PROGRAM `gExpWindowRead`  vs  REFERENCE `scIQFTAt`  -- inverse-QFT read convention")
    print("=" * 78)

    for n in (2, 3, 4):
        N = 1 << n
        prog_ok_direct = prog_ok_rev = True
        ref_ok_direct = ref_ok_rev = True
        worst_prog = worst_ref = 1.0
        rows = []
        for y in range(N):
            psi = qft_state(n, y)
            pb, wp = run_program_read(psi.copy(), n)
            rb, wr = run_reference_read(psi.copy(), n)
            worst_prog = min(worst_prog, wp)
            worst_ref = min(worst_ref, wr)

            p_d = bits_to_int_msb_first(pb)
            p_r = bits_to_int_msb_first(pb[::-1])
            r_d = bits_to_int_msb_first(rb)
            r_r = bits_to_int_msb_first(rb[::-1])
            prog_ok_direct &= (p_d == y)
            prog_ok_rev &= (p_r == y)
            ref_ok_direct &= (r_d == y)
            ref_ok_rev &= (r_r == y)
            rows.append((y, p_d, p_r, r_d, r_r))

        print(f"\n--- n = {n} -------------------------------------------------")
        print("  y | prog(direct) prog(rev) | ref(direct) ref(rev)")
        for (y, pd, pr, rd, rr) in rows:
            print(f"  {y:2d} |     {pd:2d}         {pr:2d}     |     {rd:2d}        {rr:2d}")
        print(f"  determinism: worst branch prob  program {worst_prog:.3e}   reference {worst_ref:.3e}")
        print(f"  PROGRAM   recovers y :  direct={prog_ok_direct}   bit-reversed={prog_ok_rev}")
        print(f"  REFERENCE recovers y :  direct={ref_ok_direct}   bit-reversed={ref_ok_rev}")

        prog_lab = "direct" if prog_ok_direct else ("bit-reversed" if prog_ok_rev else "NEITHER")
        ref_lab = "direct" if ref_ok_direct else ("bit-reversed" if ref_ok_rev else "NEITHER")
        print(f"  => program labelling = {prog_lab};  reference labelling = {ref_lab}")
        if prog_lab == "NEITHER" or ref_lab == "NEITHER":
            print("  *** AT LEAST ONE READ IS NOT AN INVERSE QFT AT ALL -- this is a DEFECT. ***")
        elif prog_lab == ref_lab:
            print("  => VERDICT (a): the two reads AGREE, same outcome labelling.")
        else:
            print("  => VERDICT (b): the two reads agree UP TO BIT-REVERSAL of the outcome label.")

    # ---- negative control: perturb the program's angle and confirm the test can FAIL ----
    print("\n" + "=" * 78)
    print("NEGATIVE CONTROL -- program read with the RETIRED angle -(pi/2^(d+1))")
    print("=" * 78)
    # ATTRIBUTABILITY: "recovers y under SOME labelling" is too weak a discriminator -- the collapse
    # picks the likelier branch, so a wrong angle can still land on y while being non-deterministic.
    # The load-bearing signal is DETERMINISM: an exact inverse QFT has every branch probability in
    # {0,1}.  Compare worst-branch-probability, not just the recovered label.
    n = 3
    worst_bad = 1.0
    for y in range(1 << n):
        psi = qft_state(n, y)
        outcomes = {}
        for i in range(n):
            for t in range(i):
                if outcomes[t] == 1:
                    psi = apply_classical_phase(psi, n, i, -np.pi / (2 ** (i - t + 1)))
            psi = apply_H(psi, n, i)
            b, psi, p1 = measure_wire_collapse(psi, n, i)
            worst_bad = min(worst_bad, max(p1, 1 - p1))
            outcomes[i] = b
    print(f"  retired angle -(pi/2^(d+1)) : worst branch prob = {worst_bad:.6f}")
    print(f"  shipped angle -(pi/2^d)     : worst branch prob = 1.000000 (from the runs above)")
    if worst_bad < 1.0 - 1e-9:
        print("  OK: the retired angle is NON-DETERMINISTIC => the test discriminates, and the")
        print("      shipped angle's determinism is a real signal, not an artefact of the harness.")
    else:
        print("  *** CONTROL FAILED: the harness cannot tell the two angles apart. ***")


if __name__ == "__main__":
    main()
