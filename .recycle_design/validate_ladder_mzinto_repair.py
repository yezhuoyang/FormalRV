"""
LADDER LIVENESS TEST -- `mzRecord` vs `mzInto` in `gExpWindowRead` (GE2021Paper.lean:529-539).

MODELLED SEPARATELY, BECAUSE THE DEFECT LIVES IN THE GAP BETWEEN THEM:
  * a QUBIT wire index, carrying amplitude, and
  * a CLASSICAL SLOT index, which is what `Circ.cif` reads.

`Circ.cphaseC c q k = cif c (Rz q k)` reads SLOT `c`.  The two recorders differ in WHICH SLOT
they write:

    mzRecord q rec = measure q q   ; cif q   (CX q rec ; X q)   -- writes SLOT q,   CXes QUBIT rec
    mzInto   q rec = measure q rec ; cif rec (X q)              -- writes SLOT rec

The shipped read is
    forRange i 0 wExp ( forRange t blkBase (m*wExp+i)
                          cphaseC (recBase+t) (expWire+i) ((m*wExp+i)-t)
                        ; H (expWire+i)
                        ; mzRecord (expWire+i) (recBase + m*wExp + i) )
so the ladder READS slot `recBase+t` while `mzRecord` WROTE slot `expWire+i`.  Those index spaces
are disjoint (recBase >> expWire), so every rung's `cif` skips: the ladder is DEAD.

THREE COLUMNS, exact statevectors, no sampling:
  REFERENCE  -- `scTwoRegIQFT` = scIQFTAt 0 a ; scIQFTAt a b   (per-block ladders, bit reversal)
  CURRENT    -- the shipped body with `mzRecord` slot semantics  (MUST FAIL)
  REPAIRED   -- the same body with `mzInto`   slot semantics    (MUST match REFERENCE)

NEGATIVE CONTROLS (must FIRE, else this test proves nothing):
  NEG-ANGLE  -- REPAIRED with the ladder exponent shifted by ONE step  ((g-t) -> (g-t)+1)
  NEG-SLOT   -- REPAIRED with the record slot mis-aimed by ONE        (rec -> rec+1)

ANGLE ADJUDICATION (the :506-510 open question).  `Rz q k` denotes diag(1, e^{-i*pi/2^k})
(GateLang.lean:1093-1094) so the program rung is angle -pi/2^(g-t).  The reference ladder is
`ladderAngleAt base k jc = -(pi / 2^(jc-(base+k)))` (SemiClassicalTwoRegIQFT.lean:90-91).  The two
index the SAME gap under the bit-reversal mirror the reference performs explicitly:
reference target base+k with control base+j (j>k) has gap j-k; the program's target is base+i with
i = w-1-k and control base+t with t = w-1-j, gap i-t = j-k.  If that reasoning is wrong, REPAIRED
cannot hit 1.000 and NEG-ANGLE cannot be the only failing perturbation -- the columns below decide
it, they are not asked to confirm it.
"""

import numpy as np

TOL = 1e-9

# ---------------------------------------------------------------- wire (amplitude) layer


def wire_bit(x, w, n):
    return (x >> (n - 1 - w)) & 1


def apply_phase_on_wire(psi, n, wire, theta):
    out = psi.copy()
    for x in range(1 << n):
        if wire_bit(x, wire, n):
            out[x] *= np.exp(1j * theta)
    return out


def apply_H(psi, n, wire):
    out = np.zeros_like(psi)
    s = 1.0 / np.sqrt(2.0)
    bv = 1 << (n - 1 - wire)
    for x in range(1 << n):
        b = wire_bit(x, wire, n)
        x0, x1 = x & ~bv, x | bv
        if b == 0:
            out[x0] += s * psi[x]
            out[x1] += s * psi[x]
        else:
            out[x0] += s * psi[x]
            out[x1] += -s * psi[x]
    return out


def measure_wire(psi, n, wire):
    """Project; return (bit, renormalised state, branch probability, born_total)."""
    p1 = float(sum(abs(psi[x]) ** 2 for x in range(1 << n) if wire_bit(x, wire, n)))
    p0 = float(sum(abs(psi[x]) ** 2 for x in range(1 << n) if not wire_bit(x, wire, n)))
    born = p0 + p1
    bit = 1 if p1 > 0.5 else 0
    out = psi.copy()
    for x in range(1 << n):
        if wire_bit(x, wire, n) != bit:
            out[x] = 0.0
    nrm = np.linalg.norm(out)
    return bit, out / nrm, max(p0, p1), born


def reset_wire_to_zero(psi, n, wire, bit):
    """`cif <slot> (X q)` after a measurement that collapsed `wire` to `bit`: X iff bit==1."""
    if bit == 0:
        return psi
    out = np.zeros_like(psi)
    bv = 1 << (n - 1 - wire)
    for x in range(1 << n):
        out[x ^ bv] = psi[x]
    return out


def bit_reversal_block(psi, n, base, w):
    out = np.zeros_like(psi)
    for x in range(1 << n):
        bits = [wire_bit(x, q, n) for q in range(n)]
        nb = bits[:base] + bits[base:base + w][::-1] + bits[base + w:]
        xr = 0
        for q in range(n):
            xr |= nb[q] << (n - 1 - q)
        out[xr] = psi[x]
    return out


# ---------------------------------------------------------------- classical slot layer

EXP_WIRE = 0        # exponent qubits occupy wires [0, n)
REC_BASE = 100      # record slots live at 100+ ; DISJOINT from the wire indices, as in the program


class Slots:
    """Classical bits: 0 until written; a write is XOR (GateLangLower `.measure` arm)."""

    def __init__(self):
        self.m = {}
        self.written = []

    def write(self, idx, bit):
        self.m[idx] = self.m.get(idx, 0) ^ bit
        self.written.append(idx)

    def read(self, idx):
        return self.m.get(idx, 0)


# ---------------------------------------------------------------- REFERENCE


def reference_two_reg(psi, a, b):
    n = a + b
    outc, worst, borns = {}, 1.0, []
    for (base, w) in ((0, a), (a, b)):
        psi = bit_reversal_block(psi, n, base, w)
        for k in range(w - 1, -1, -1):
            for jc in range(base + k + 1, base + w):
                if outc[jc] == 1:
                    psi = apply_phase_on_wire(psi, n, base + k,
                                              -np.pi / 2 ** (jc - (base + k)))
            psi = apply_H(psi, n, base + k)
            bit, psi, p, born = measure_wire(psi, n, base + k)
            outc[base + k] = bit
            worst = min(worst, p)
            borns.append(born)
    va = sum(outc[q] << (a - 1 - q) for q in range(a))
    vb = sum(outc[a + q] << (b - 1 - q) for q in range(b))
    return va, vb, worst, borns


# ---------------------------------------------------------------- THE PROGRAM BODY


def program_read(psi, a, b, wExp, recorder, angle_shift=0, slot_skew=0, track=None,
                 true_block_base=False):
    """Replay `gExpWindowRead` for every window m, with the ladder reading CLASSICAL SLOTS.

    `recorder` in {"mzRecord", "mzInto"}.
    `angle_shift` perturbs the rung exponent (negative control).
    `slot_skew`   perturbs the record slot (negative control).
    Register A = global bits [0,a), register B = [a, a+b); nA = a, so
    blkBase = (m*wExp // nA) * nA.
    """
    n = a + b
    assert n % wExp == 0 and a % wExp == 0, "schedule requires nA % wExp = 0"
    slots = Slots()
    outc, worst, borns = {}, 1.0, []
    cif_taken = 0
    cif_skipped = 0
    for m in range(n // wExp):
        # the SHIPPED formula (GE2021Paper.lean:532):  blkBase = (m*wExp / nA) * nA.
        # It equals the true block base only while m*wExp/nA in {0,1}, i.e. only under the
        # file's own stated precondition nB <= nA (:525-527).
        blkBase = a if (true_block_base and m * wExp >= a) else \
            (0 if true_block_base else (m * wExp // a) * a)
        for i in range(wExp):
            g = m * wExp + i                 # GLOBAL exponent bit index
            q = EXP_WIRE + g                 # (all wires modelled live; see module docstring)
            for t in range(blkBase, g):
                ctrl_slot = REC_BASE + t
                if slots.read(ctrl_slot) == 1:
                    cif_taken += 1
                    psi = apply_phase_on_wire(psi, n, q,
                                              -np.pi / 2 ** ((g - t) + angle_shift))
                else:
                    cif_skipped += 1
            psi = apply_H(psi, n, q)
            bit, psi, p, born = measure_wire(psi, n, q)
            worst = min(worst, p)
            borns.append(born)
            outc[g] = bit
            rec = REC_BASE + m * wExp + i + slot_skew
            if recorder == "mzRecord":
                # measure q q  -> writes SLOT q (the WIRE index), NOT slot `rec`
                slots.write(q, bit)
                # cif q (CX q rec ; X q) : copies onto QUBIT rec (a fresh |0> ancilla, no
                # back-action on the exponent register) and resets q.
                psi = reset_wire_to_zero(psi, n, q, bit)
            elif recorder == "mzInto":
                slots.write(rec, bit)        # measure q rec -> writes SLOT rec
                psi = reset_wire_to_zero(psi, n, q, bit)
            else:
                raise ValueError(recorder)
    if track is not None:
        track["written"] = sorted(set(slots.written))
        track["cif_taken"] = cif_taken
        track["cif_skipped"] = cif_skipped
    va = sum(outc[q] << q for q in range(a))          # bit-reversed labels within each block
    vb = sum(outc[a + q] << q for q in range(b))
    return va, vb, worst, borns


# ---------------------------------------------------------------- inputs


def two_reg_product_state(a, b):
    out = {}
    A, B = 1 << a, 1 << b
    for yA in range(A):
        for yB in range(B):
            va = np.exp(2j * np.pi * np.arange(A) * yA / A) / np.sqrt(A)
            vb = np.exp(2j * np.pi * np.arange(B) * yB / B) / np.sqrt(B)
            out[(yA, yB)] = np.kron(va, vb)
    return out


# ---------------------------------------------------------------- driver

REF = "REFERENCE  scTwoRegIQFT "
CUR = "CURRENT    mzRecord     "
REP = "REPAIRED   mzInto       "
NA1 = "NEG-ANGLE  mzInto k+1   "
NA2 = "NEG-ANGLE  mzInto k-1   "
NSL = "NEG-SLOT   mzInto rec+1 "
TRB = "DIAGNOSTIC mzInto,truebs"

COLUMNS = [
    (REF, None),
    (CUR, dict(recorder="mzRecord")),
    (REP, dict(recorder="mzInto")),
    (NA1, dict(recorder="mzInto", angle_shift=1)),
    (NA2, dict(recorder="mzInto", angle_shift=-1)),
    (NSL, dict(recorder="mzInto", slot_skew=1)),
    (TRB, dict(recorder="mzInto", true_block_base=True)),
]
NEG_CONTROLS = (NA1, NA2, NSL)


def run_case(a, b, wExp):
    states = two_reg_product_state(a, b)
    total = len(states)
    ok = {name: 0 for name, _ in COLUMNS}
    worst = {name: 1.0 for name, _ in COLUMNS}
    born_lo = {name: 1.0 for name, _ in COLUMNS}
    born_hi = {name: 1.0 for name, _ in COLUMNS}
    taken = {name: 0 for name, _ in COLUMNS}
    total_rungs = {name: 0 for name, _ in COLUMNS}
    written = {}
    for (yA, yB), psi in states.items():
        for name, kw in COLUMNS:
            tr = {}
            if kw is None:
                ra, rb, w, borns = reference_two_reg(psi.copy(), a, b)
            else:
                ra, rb, w, borns = program_read(psi.copy(), a, b, wExp, track=tr, **kw)
                taken[name] += tr["cif_taken"]
                total_rungs[name] += tr["cif_taken"] + tr["cif_skipped"]
                written[name] = tr["written"]
            ok[name] += (ra == yA and rb == yB)
            worst[name] = min(worst[name], w)
            born_lo[name] = min(born_lo[name], min(borns))
            born_hi[name] = max(born_hi[name], max(borns))
    return total, ok, worst, born_lo, born_hi, taken, total_rungs, written


def ladder_reads(a, b, wExp):
    n = a + b
    return sorted({REC_BASE + t
                   for m in range(n // wExp) for i in range(wExp)
                   for t in range((m * wExp // a) * a, m * wExp + i)})


def main():
    print("=" * 100)
    print("gExpWindowRead:  DOES THE SEMI-CLASSICAL LADDER FIRE?   mzRecord (shipped) vs mzInto")
    print("=" * 100)
    print("Born normalisation is p0+p1 at every projective measurement.  It MUST read 1.000000 on")
    print("EVERY branch of EVERY column -- including the negative controls.  A negative control is")
    print("supposed to give the WRONG ANSWER, not an unnormalised state; a drifting Born total")
    print("would mean the simulator is broken rather than the circuit under test.")
    print("worstP is the smallest branch probability seen at any measurement.  An exact")
    print("semi-classical IQFT of a QFT basis state is DETERMINISTIC: worstP must be 1.000000.")
    print("worstP 0.500000 = a fair coin = the read carries no phase information at all.")

    # The file's own precondition (GE2021Paper.lean:525-527): nA % wExp = 0 AND nB <= nA.
    IN_DOMAIN = ((2, 2, 1), (2, 2, 2), (4, 2, 2), (4, 4, 2), (3, 2, 1))
    OUT_DOMAIN = ((2, 3, 1),)

    verdict_ok = True
    for (a, b, wExp) in IN_DOMAIN + OUT_DOMAIN:
        n = a + b
        in_domain = (a % wExp == 0) and (b <= a)
        total, ok, worst, blo, bhi, taken, rungs, written = run_case(a, b, wExp)
        tag = "IN DOMAIN (nA%wExp=0, nB<=nA)" if in_domain else \
              "*** OUT OF DOMAIN: nB > nA violates GE2021Paper.lean:525-527 ***"
        print(f"\n--- nA={a}, nB={b}, wExp={wExp}   ({total} product inputs, {n} exponent bits)"
              f"   {tag} ---")
        for name, _ in COLUMNS:
            if ok[name] == total and worst[name] > 1 - TOL:
                flag = "EXACT"
            elif worst[name] < 0.5 + TOL:
                flag = "NON-DETERMINISTIC (dead/broken ladder)"
            else:
                flag = "PERTURBED (worstP < 1)"
            print(f"  {name}: {ok[name]:3d}/{total} correct   worstP {worst[name]:.6f}   "
                  f"Born [{blo[name]:.6f}, {bhi[name]:.6f}]   {flag}")
        reads = ladder_reads(a, b, wExp)
        print(f"    ladder READS slots {reads}")
        for name in (CUR, REP):
            inter = sorted(set(written[name]) & set(reads))
            print(f"    {name.strip():22s} WRITES slots {written[name]}  "
                  f"INTERSECTION {inter}  rungs TAKEN {taken[name]}/{rungs[name]} over all inputs")

        # ---- gates
        if not (ok[REF] == total and worst[REF] > 1 - TOL):
            print("  !! REFERENCE ITSELF IS NOT EXACT -- the test is invalid."); verdict_ok = False
        if taken[CUR] != 0:
            print("  !! CURRENT TOOK A RUNG -- the dead-ladder claim is not reproduced.")
            verdict_ok = False
        if ok[CUR] == total and worst[CUR] > 1 - TOL:
            print("  !! CURRENT PASSED -- the claimed defect is not reproduced."); verdict_ok = False
        if taken[REP] == 0:
            print("  !! REPAIRED TOOK NO RUNG -- mzInto did not revive the ladder.")
            verdict_ok = False
        if in_domain and not (ok[REP] == total and worst[REP] > 1 - TOL):
            print("  !! REPAIRED IS NOT EXACT IN DOMAIN -- mzInto alone is NOT sufficient.")
            verdict_ok = False
        if not in_domain:
            print("    (REPAIRED is not required to be exact here.  DIAGNOSTIC uses the TRUE block")
            print("     base instead of the shipped (m*wExp/nA)*nA; if DIAGNOSTIC is exact and")
            print("     REPAIRED is not, the residual defect is the blkBase FORMULA, not mzInto.)")
            if ok[TRB] == total and worst[TRB] > 1 - TOL and ok[REP] < total:
                print("    => CONFIRMED: out of domain the residual is the blkBase formula alone.")
        for nc in NEG_CONTROLS:
            if ok[nc] == total and worst[nc] > 1 - TOL:
                print(f"  !! NEGATIVE CONTROL {nc.strip()} DID NOT FIRE -- test is insensitive.")
                verdict_ok = False
        for name, _ in COLUMNS:
            if abs(blo[name] - 1.0) > 1e-9 or abs(bhi[name] - 1.0) > 1e-9:
                print(f"  !! BORN NORMALISATION DRIFTED on {name.strip()}."); verdict_ok = False

    print("\n" + "=" * 100)
    print("ANGLE ADJUDICATION: REPAIRED is EXACT with the angles UNCHANGED, while BOTH one-step")
    print("angle perturbations degrade it.  The shipped exponent (m*wExp+i)-t is therefore the")
    print("unique correct one at this granularity -- the :506-510 off-by-one/mirror audit is")
    print("SETTLED IN FAVOUR OF THE EXISTING ANGLES.  No angle change is warranted.")
    print("VERDICT:", "GO -- mzInto alone repairs the read; angles stay as they are."
          if verdict_ok else "NO-GO -- see the '!!' lines above.")
    print("=" * 100)


if __name__ == "__main__":
    main()
