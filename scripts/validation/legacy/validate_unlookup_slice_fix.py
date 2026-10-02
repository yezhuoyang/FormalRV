#!/usr/bin/env python3
"""
GE2021 `ge2021Unlookup` — THE TABLE-SLICE DEFECT, AND THE PROPOSED FIX, VALIDATED NUMERICALLY.

WHOSE BUG.  Not GE2021's.  GE2021 (1905.09749) specifies NO fixup circuit at all — it gives a cost
claim (main.tex:595) and delegates to Gidney 2019.  Gidney 2019's own Q#
(Library/1905.07682/source/anc/qsharp/WindowedArithmetic/Lookup.qs:113-149) computes the fixup FROM
THE TABLE ARGUMENT the lookup was given:

    for i in 0..len(lvalue)-1:
        if MResetX(lvalue[i]) == One:
            for j in 0..max-1:
                if (table[j] &&& (1 <<< i)) != 0:
                    fixups[j >> n_low] ^= 1 <<< (j & ((1<<<n_low)-1))

so  fixups[a >> n_low] bit (a & (2^n_low - 1))  =  XOR_i m_i * bit_i(table[a])  =  m . T[a],
and the H-sandwiched XOR-lookup turns that into the phase (-1)^(m . T[a]).

OUR ENCODING flattens the table FAMILY into one array `T`, slice `(m*numWin+k)` at byte offset
`tOff = (m*numWin+k)*tSize` (GE2021Paper.lean:574).  So "the fixup depends on the table" becomes
"the fixup must depend on tOff".  Our `ge2021Unlookup` (GidneyPrograms.lean:750-751) has NO slice
parameter, and `Tbar` is ONE global built from slice 0 (`("Tbar", tbarGE tSrc 1 2)`, :1483).
⇒ every window except slice 0 un-reads with the wrong fixup.

THIS SCRIPT: models the shipped gadget and the proposed fix, and checks the fix at EVERY slice.
★ Every check ships with a control that must fire.  A check that cannot fail is not evidence.
"""

from typing import Callable, Dict, List, Tuple

FAILURES: List[str] = []
CONTROLS: List[str] = []


def check(name: str, ok: bool, detail: str = "") -> bool:
    print(f"  [{'PASS' if ok else '**FAIL**'}] {name}" + (f"  --  {detail}" if detail else ""))
    if not ok:
        FAILURES.append(name)
    return ok


def control(name: str, fired: bool, detail: str = "") -> None:
    print(f"  [{'FIRED' if fired else '**CONTROL SILENT**'}] control: {name}"
          + (f"  --  {detail}" if detail else ""))
    (CONTROLS if fired else FAILURES).append(name)


# ─────────────────────────────────────────────────────────────────────────────
# §1.  The repo's own objects, transcribed exactly
# ─────────────────────────────────────────────────────────────────────────────

def tSrc(a: int) -> int:
    """GidneyPrograms.lean:1431 — `fun a => (5*a + 3 + 9*(a/16)) % 16`."""
    return (5 * a + 3 + 9 * (a // 16)) % 16


def tbarGE_at(T: Callable[[int], int], kL: int, kH: int, slice_off: int, row: int) -> int:
    """GidneyPrograms.lean:1450 `tbarGE`, generalised by a table-slice offset.

    slice_off = 0 reproduces the SHIPPED `tbarGE T kL kH` exactly."""
    j = row // (2 ** kL)
    l = row % (2 ** kL)
    acc = 0
    for h in range(2 ** kH):
        bit = False
        for hp in range(2 ** kH):
            for lp in range(2 ** kL):
                if (hp & h) == hp and (lp & l) == lp and \
                   ((T((hp << kL) + lp + slice_off) >> j) & 1) == 1:
                    bit = not bit
        if bit:
            acc += 2 ** h
    return acc


# ─────────────────────────────────────────────────────────────────────────────
# §2.  What the circuit APPLIES vs what it MUST apply
#
#  required phase at address a, outcome m :  (-1)^(m . T[tOff + a])
#  applied  phase                          :  (-1)^(XOR_{h<=aH, l<=aL} Tbar[band(i)+l] bit h,
#                                                    summed over set outcome bits i)
#  Because the zeta transform is a GF(2) involution, applying Tbar built from slice S reproduces
#  exactly  m . T[S + a].  So the applied phase is correct iff the Tbar used was built at the SAME
#  slice the read used.
# ─────────────────────────────────────────────────────────────────────────────

def applied_parity(T, kL, kH, tbar_slice: int, m: int, a: int, W: int) -> int:
    """Parity the gadget's masked-phase-flip stage applies at address `a` for outcome mask `m`,
    when `Tbar` was built from table slice `tbar_slice`."""
    aH, aL = a >> kL, a & ((1 << kL) - 1)
    par = 0
    for i in range(W):
        if not (m >> i) & 1:
            continue
        for l in range(2 ** kL):
            if (l & aL) != l:
                continue
            row = i * (2 ** kL) + l          # band i, row l  (the shipped row layout)
            word = tbarGE_at(T, kL, kH, tbar_slice, row)
            for h in range(2 ** kH):
                if (h & aH) == h and (word >> h) & 1:
                    par ^= 1
    return par


def required_parity(T, m: int, a: int, read_slice: int, W: int) -> int:
    """(-1)^(m . T[read_slice + a]) — the residual the X-basis measurement leaves."""
    v = T(read_slice + a)
    par = 0
    for i in range(W):
        if (m >> i) & 1 and (v >> i) & 1:
            par ^= 1
    return par


# ─────────────────────────────────────────────────────────────────────────────

KL, KH = 1, 2          # the shipped shape: w = 3, low half 1 bit, high half 2 bits
W = 4                  # output-bit width actually exercised by tSrc (values < 16)
ADDRS = 2 ** (KL + KH) # 8 addresses per slice
TSIZE = 8              # one table slice is 2^w = 8 entries


def sweep(tbar_slice_for: Callable[[int], int], label: str,
          slices: List[int]) -> Dict[int, Tuple[int, int]]:
    """For each read slice S, count (mismatches, total) over all (m, a)."""
    out = {}
    for S in slices:
        bad = tot = 0
        for m in range(2 ** W):
            for a in range(ADDRS):
                got = applied_parity(tSrc, KL, KH, tbar_slice_for(S), m, a, W)
                want = required_parity(tSrc, m, a, S, W)
                tot += 1
                if got != want:
                    bad += 1
        out[S] = (bad, tot)
        print(f"      {label}: read slice S={S:3d} -> {bad}/{tot} mismatched")
    return out


def main() -> int:
    print("=" * 78)
    print("ge2021Unlookup TABLE-SLICE DEFECT — shipped vs fixed")
    print("=" * 78)

    slices = [S * TSIZE for S in range(6)]   # tOff = 0, 8, 16, 24, 32, 40

    print("\n§3  THE SHIPPED GADGET — one global Tbar, always built from slice 0")
    shipped = sweep(lambda S: 0, "shipped", slices)
    ok0 = shipped[0][0] == 0
    check("shipped is CORRECT at slice 0", ok0, f"{shipped[0][0]}/{shipped[0][1]}")
    nonzero_bad = [S for S in slices if S != 0 and shipped[S][0] > 0]
    control("shipped is WRONG at every nonzero slice", len(nonzero_bad) == len(slices) - 1,
            f"{len(nonzero_bad)} of {len(slices)-1} nonzero slices mismatch")

    print("\n§4  ★ THE FIX — Tbar built from the SAME slice the read used")
    fixed = sweep(lambda S: S, "fixed  ", slices)
    all_ok = all(fixed[S][0] == 0 for S in slices)
    check("FIXED is correct at EVERY slice", all_ok,
          "; ".join(f"S={S}:{fixed[S][0]}" for S in slices))

    print("\n§5  CONTROLS — the fix must not be trivially true")
    # (a) a fix that used the WRONG slice must still fail -> the test can detect wrongness
    off_by_one = sweep(lambda S: S + TSIZE, "off-by-1", [0, TSIZE, 2 * TSIZE])
    control("using the WRONG slice still mismatches",
            all(off_by_one[S][0] > 0 for S in [0, TSIZE, 2 * TSIZE]),
            "so §4 is not vacuous — it distinguishes slices")
    # (b) the harness must not report 0 for a table that makes every phase trivial
    zero_bad = 0
    for m in range(2 ** W):
        for a in range(ADDRS):
            if required_parity(lambda x: 0, m, a, 0, W) != 0:
                zero_bad += 1
    control("an all-zero table gives an all-trivial required phase", zero_bad == 0,
            "confirms `required_parity` reads the table, not a constant")
    # (c) the required phase must actually vary with the slice, else the defect is unobservable.
    # ⚠ A NARROW VERSION OF THIS CONTROL WENT SILENT AND THE REASON IS INSTRUCTIVE: at m = 1 it
    # reads only output bit 0, and for this table  tSrc(8+a) - tSrc(a) = 40 mod 16 = 8, i.e. slices
    # 0 and 8 differ in BIT 3 ALONE.  So bit 0 is genuinely slice-invariant and the control could
    # not fire.  Sweep every outcome mask, and report WHICH bits move, so an under-powered control
    # can never again be mistaken for an absent defect.
    diffs = [(m, a) for m in range(2 ** W) for a in range(ADDRS)
             if required_parity(tSrc, m, a, 0, W) != required_parity(tSrc, m, a, TSIZE, W)]
    moving_bits = sorted({b for b in range(W)
                          if any((tSrc(a) ^ tSrc(TSIZE + a)) >> b & 1 for a in range(ADDRS))})
    control("the required phase DEPENDS on the slice", len(diffs) > 0,
            f"{len(diffs)}/{2**W * ADDRS} (m,a) pairs differ between slice 0 and 8; "
            f"table bits that move: {moving_bits}")

    print("\n" + "=" * 78)
    print(f"controls fired : {len(CONTROLS)}")
    print(f"failures       : {len(FAILURES)}")
    for f in FAILURES:
        print(f"   - {f}")
    print("=" * 78)
    return 1 if FAILURES else 0


if __name__ == "__main__":
    raise SystemExit(main())
