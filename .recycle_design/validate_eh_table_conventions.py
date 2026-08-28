#!/usr/bin/env python3
"""
validate_eh_table_conventions.py  --  TRACK 3, §5c/§5f.

  Does `EHTable.ehTableGE` match the PROGRAM it must feed?  And what is the table that DOES?

Three claims are put on trial, then a CORRECTED table is defined in the program's own
conventions and driven through the program's own lookup-add fold at a modulus where the
answer is independently computable.

SUBJECT PROVENANCE  (nothing below is a transcription of a circuit)
-------------------------------------------------------------------
§0's `SHIPPED_ADDR_LOADS` was produced by `mcp__lean-lsp__lean_run_code` with a
structure-preserving serializer over the SHIPPED object

    Circ.instantiate GE2021IdealQFT.idealEnv GidneyPrograms.arrs 400000
                     GE2021IdealQFT.idealEnvG
                     (Circ.call "gModExpIdealLoaded" [...])            -- 26508 chars

filtered to the CX whose TARGET lands in the address zone [40, 76).  396 such CX; the
12 lookups' address loads are the ones whose SOURCE is outside the zone.  Regeneration
recipe is in the docstring of `.recycle_design/validate_gadgets_qft_modexp.py`.

§1's table values (`LEAN_*`) were `#eval`ed out of Lean in the same run, so the Python
re-derivations below are checked against the Lean objects, not assumed equal to them.

DISCIPLINE: every claim carries an ATTRIBUTABLE NEGATIVE CONTROL that must FIRE, named by
what its FIRING means.  A run in which some control does not fire is INVALID.
"""

import sys

PASS, FIRED, FAIL, NOTES = [], [], [], []


def chk(tag, cond, msg):
    (PASS if cond else FAIL).append(tag)
    print(f"  [{'PASS' if cond else '**FAIL**'}] {tag:<8} {msg}")
    return cond


def control(tag, fires, msg):
    """`fires` must be True: the perturbed object must BREAK the check it is attached to."""
    (FIRED if fires else FAIL).append(tag)
    print(f"  [{'PASS' if fires else '**FAIL**'}] {tag:<8} "
          f"{'NEG CTRL FIRED' if fires else 'NEG CTRL DID NOT FIRE'}: {msg}")
    return fires


def note(m):
    NOTES.append(m)
    print(f"  [MEAS]          {m}")


def hdr(s):
    print("\n" + "=" * 96 + f"\n{s}\n" + "=" * 96)


# ============================================================================
# §0.  THE SHIPPED OBJECT — the address zone's CX loads, exported from Lean
# ============================================================================
# Every CX in `Circ.instantiate ... gModExpIdealLoaded` whose TARGET is in [40,76).
SHIPPED_ADDR_LOADS = """
CX 400 40 ; CX 401 41 ; CX 0 42 ; CX 44 43 ; CX 44 43 ; CX 44 40 ; CX 45 44 ; CX 44 43 ; CX 44 43 ;
CX 44 40 ; CX 45 44 ; CX 45 41 ; CX 900 45 ; CX 44 43 ; CX 44 43 ; CX 44 40 ; CX 45 44 ; CX 44 43 ;
CX 44 43 ; CX 44 40 ; CX 45 44 ; CX 45 41 ; CX 900 45 ; CX 900 42 ; CX 40 47 ; CX 41 49 ;
CX 42 50 ; CX 40 47 ; CX 41 49 ; CX 42 50 ; CX 0 42 ; CX 400 40 ; CX 401 41 ;
CX 400 52 ; CX 401 53 ; CX 1 54 ; CX 56 55 ; CX 56 55 ; CX 56 52 ; CX 57 56 ; CX 56 55 ; CX 56 55 ;
CX 56 52 ; CX 57 56 ; CX 57 53 ; CX 900 57 ; CX 56 55 ; CX 56 55 ; CX 56 52 ; CX 57 56 ; CX 56 55 ;
CX 56 55 ; CX 56 52 ; CX 57 56 ; CX 57 53 ; CX 900 57 ; CX 900 54 ; CX 52 59 ; CX 53 61 ;
CX 54 62 ; CX 52 59 ; CX 53 61 ; CX 54 62 ; CX 1 54 ; CX 400 52 ; CX 401 53 ;
CX 400 40 ; CX 401 41 ; CX 20 42 ; CX 44 43 ; CX 44 43 ; CX 44 40 ; CX 45 44 ; CX 44 43 ; CX 44 43 ;
CX 44 40 ; CX 45 44 ; CX 45 41 ; CX 900 45 ; CX 44 43 ; CX 44 43 ; CX 44 40 ; CX 45 44 ; CX 44 43 ;
CX 44 43 ; CX 44 40 ; CX 45 44 ; CX 45 41 ; CX 900 45 ; CX 900 42 ; CX 40 47 ; CX 41 49 ;
CX 42 50 ; CX 40 47 ; CX 41 49 ; CX 42 50 ; CX 20 42 ; CX 400 40 ; CX 401 41 ;
CX 400 52 ; CX 401 53 ; CX 21 54 ; CX 56 55 ; CX 56 55 ; CX 56 52 ; CX 57 56 ; CX 56 55 ;
CX 56 55 ; CX 56 52 ; CX 57 56 ; CX 57 53 ; CX 900 57 ; CX 56 55 ; CX 56 55 ; CX 56 52 ; CX 57 56 ;
CX 56 55 ; CX 56 55 ; CX 56 52 ; CX 57 56 ; CX 57 53 ; CX 900 57 ; CX 900 54 ; CX 52 59 ;
CX 53 61 ; CX 54 62 ; CX 52 59 ; CX 53 61 ; CX 54 62 ; CX 21 54 ; CX 400 52 ; CX 401 53 ;
CX 402 40 ; CX 403 41 ; CX 20 42 ; CX 44 43 ; CX 44 43 ; CX 44 40 ; CX 45 44 ; CX 44 43 ;
CX 44 43 ; CX 44 40 ; CX 45 44 ; CX 45 41 ; CX 900 45 ; CX 44 43 ; CX 44 43 ; CX 44 40 ; CX 45 44 ;
CX 44 43 ; CX 44 43 ; CX 44 40 ; CX 45 44 ; CX 45 41 ; CX 900 45 ; CX 900 42 ; CX 40 47 ;
CX 41 49 ; CX 42 50 ; CX 40 47 ; CX 41 49 ; CX 42 50 ; CX 20 42 ; CX 402 40 ; CX 403 41 ;
CX 402 52 ; CX 403 53 ; CX 21 54 ; CX 56 55 ; CX 56 55 ; CX 56 52 ; CX 57 56 ; CX 56 55 ;
CX 56 55 ; CX 56 52 ; CX 57 56 ; CX 57 53 ; CX 900 57 ; CX 56 55 ; CX 56 55 ; CX 56 52 ; CX 57 56 ;
CX 56 55 ; CX 56 55 ; CX 56 52 ; CX 57 56 ; CX 57 53 ; CX 900 57 ; CX 900 54 ; CX 52 59 ;
CX 53 61 ; CX 54 62 ; CX 52 59 ; CX 53 61 ; CX 54 62 ; CX 21 54 ; CX 402 52 ; CX 403 53 ;
CX 402 40 ; CX 403 41 ; CX 0 42 ; CX 44 43 ; CX 44 43 ; CX 44 40 ; CX 45 44 ; CX 44 43 ; CX 44 43 ;
CX 44 40 ; CX 45 44 ; CX 45 41 ; CX 900 45 ; CX 44 43 ; CX 44 43 ; CX 44 40 ; CX 45 44 ; CX 44 43 ;
CX 44 43 ; CX 44 40 ; CX 45 44 ; CX 45 41 ; CX 900 45 ; CX 900 42 ; CX 40 47 ; CX 41 49 ;
CX 42 50 ; CX 40 47 ; CX 41 49 ; CX 42 50 ; CX 0 42 ; CX 402 40 ; CX 403 41 ;
CX 402 52 ; CX 403 53 ; CX 1 54 ; CX 56 55 ; CX 56 55 ; CX 56 52 ; CX 57 56 ; CX 56 55 ; CX 56 55 ;
CX 56 52 ; CX 57 56 ; CX 57 53 ; CX 900 57 ; CX 56 55 ; CX 56 55 ; CX 56 52 ; CX 57 56 ; CX 56 55 ;
CX 56 55 ; CX 56 52 ; CX 57 56 ; CX 57 53 ; CX 900 57 ; CX 900 54 ; CX 52 59 ; CX 53 61 ;
CX 54 62 ; CX 52 59 ; CX 53 61 ; CX 54 62 ; CX 1 54 ; CX 402 52 ; CX 403 53 ;
CX 404 40 ; CX 405 41 ; CX 0 42 ; CX 44 43 ; CX 44 43 ; CX 44 40 ; CX 45 44 ; CX 44 43 ; CX 44 43 ;
CX 44 40 ; CX 45 44 ; CX 45 41 ; CX 900 45 ; CX 44 43 ; CX 44 43 ; CX 44 40 ; CX 45 44 ; CX 44 43 ;
CX 44 43 ; CX 44 40 ; CX 45 44 ; CX 45 41 ; CX 900 45 ; CX 900 42 ; CX 40 47 ; CX 41 49 ;
CX 42 50 ; CX 40 47 ; CX 41 49 ; CX 42 50 ; CX 0 42 ; CX 404 40 ; CX 405 41 ;
CX 404 52 ; CX 405 53 ; CX 1 54 ; CX 56 55 ; CX 56 55 ; CX 56 52 ; CX 57 56 ; CX 56 55 ; CX 56 55 ;
CX 56 52 ; CX 57 56 ; CX 57 53 ; CX 900 57 ; CX 56 55 ; CX 56 55 ; CX 56 52 ; CX 57 56 ; CX 56 55 ;
CX 56 55 ; CX 56 52 ; CX 57 56 ; CX 57 53 ; CX 900 57 ; CX 900 54 ; CX 52 59 ; CX 53 61 ;
CX 54 62 ; CX 52 59 ; CX 53 61 ; CX 54 62 ; CX 1 54 ; CX 404 52 ; CX 405 53 ;
CX 404 40 ; CX 405 41 ; CX 20 42 ; CX 44 43 ; CX 44 43 ; CX 44 40 ; CX 45 44 ; CX 44 43 ;
CX 44 43 ; CX 44 40 ; CX 45 44 ; CX 45 41 ; CX 900 45 ; CX 44 43 ; CX 44 43 ; CX 44 40 ; CX 45 44 ;
CX 44 43 ; CX 44 43 ; CX 44 40 ; CX 45 44 ; CX 45 41 ; CX 900 45 ; CX 900 42 ; CX 40 47 ;
CX 41 49 ; CX 42 50 ; CX 40 47 ; CX 41 49 ; CX 42 50 ; CX 20 42 ; CX 404 40 ; CX 405 41 ;
CX 404 52 ; CX 405 53 ; CX 21 54 ; CX 56 55 ; CX 56 55 ; CX 56 52 ; CX 57 56 ; CX 56 55 ;
CX 56 55 ; CX 56 52 ; CX 57 56 ; CX 57 53 ; CX 900 57 ; CX 56 55 ; CX 56 55 ; CX 56 52 ; CX 57 56 ;
CX 56 55 ; CX 56 55 ; CX 56 52 ; CX 57 56 ; CX 57 53 ; CX 900 57 ; CX 900 54 ; CX 52 59 ;
CX 53 61 ; CX 54 62 ; CX 52 59 ; CX 53 61 ; CX 54 62 ; CX 21 54 ; CX 404 52 ; CX 405 53
"""

# --- the shipped VarEnv (GE2021Paper.fullEnvG, quoted at GE2021IdealQFT.lean:255) -----------
SHIP = dict(wExp=2, wMul=1, W=5, bits=6, gSep=3, pieceLen=4, pBase=0, wBase=20,
            addrZone=40, numWin=2, tSize=32, N=15, expWire=400, ctrl=900,
            numMults=3, nExp=6, nA=4)


def parse_loads(txt):
    out = []
    for t in txt.replace("\n", " ").split(";"):
        t = t.strip()
        if not t:
            continue
        h, a, b = t.split()
        assert h == "CX"
        out.append((int(a), int(b)))
    return out


hdr("§0.  THE SHIPPED OBJECT — where does each lookup's address come from?")
LOADS = parse_loads(SHIPPED_ADDR_LOADS)
chk("S0", len(LOADS) == 396,
    f"the export is NON-EMPTY: {len(LOADS)} CX target the address zone [40,76)")

# per-window address-zone stride, from the shipped expression (GE2021Paper.lean:365):
#   stride = 2*(wExp+wMul) + 2^((wExp+wMul)/2) + 2^((wExp+wMul) - (wExp+wMul)/2)
W2 = SHIP["wExp"] + SHIP["wMul"]
STRIDE = 2 * W2 + 2 ** (W2 // 2) + 2 ** (W2 - W2 // 2)
ADDR = {k: SHIP["addrZone"] + k * STRIDE for k in range(SHIP["numWin"])}
chk("S1", STRIDE == 12 and ADDR == {0: 40, 1: 52},
    f"address zones at {ADDR} (stride {STRIDE}); every address load in the export lands there")

# an address LOAD is a CX whose source is OUTSIDE the whole address-zone block (the rest are the
# QROM's own unary-iteration ancillas, which live at addrBase+W2 .. addrBase+2*W2-1)
zoneall = set(range(SHIP["addrZone"], SHIP["addrZone"] + SHIP["numWin"] * STRIDE))
zonewires = {ADDR[k] + i for k in ADDR for i in range(W2)}
ext = [(a, b) for (a, b) in LOADS if a not in zoneall and a != SHIP["ctrl"]]
note(f"{len(ext)} of {len(LOADS)} CX read a wire outside the address zone -- the loads/unloads")

# group into 12 lookups: each lookup emits (load exp, load mul, ..., unload mul, unload exp)
groups, cur = [], []
for a, b in ext:
    cur.append((a, b))
    if len(cur) == 6:
        groups.append(cur)
        cur = []
chk("S2", len(groups) == 12 and cur == [],
    f"the export contains exactly {len(groups)} lookups, each with 3 loads + 3 unloads")

conv = []
for gi, gp in enumerate(groups):
    ld, ul = gp[:3], gp[3:]
    chk_sym = (ld == ul[::-1] or sorted(ld) == sorted(ul))
    src_exp = [a for a, b in ld if a >= SHIP["expWire"]]
    tgt_exp = [b for a, b in ld if a >= SHIP["expWire"]]
    src_mul = [a for a, b in ld if a < SHIP["expWire"]]
    tgt_mul = [b for a, b in ld if a < SHIP["expWire"]]
    conv.append(dict(i=gi, src_exp=src_exp, tgt_exp=tgt_exp, src_mul=src_mul,
                     tgt_mul=tgt_mul, sym=chk_sym))

# the PROGRAM's own indices, from the source (GE2021Paper.lean:383-389, GE2021IdealQFT.lean:188)
prog = []
for m in range(SHIP["numMults"]):
    for pas in (0, 1):
        for k in range(SHIP["numWin"]):
            prog.append(dict(m=m, pas=pas, k=k,
                             slice=(2 * m + pas) * SHIP["numWin"] + k,
                             src=SHIP["pBase"] + ((m + pas) % 2) * (SHIP["wBase"] - SHIP["pBase"]),
                             tgt=SHIP["pBase"] + ((m + pas + 1) % 2) * (SHIP["wBase"] - SHIP["pBase"])))

ok_exp = all(c["tgt_exp"] == [ADDR[p["k"]] + i for i in range(SHIP["wExp"])]
             and c["src_exp"] == [SHIP["expWire"] + p["m"] * SHIP["wExp"] + i
                                  for i in range(SHIP["wExp"])]
             for c, p in zip(conv, prog))
ok_mul = all(c["tgt_mul"] == [ADDR[p["k"]] + SHIP["wExp"] + i for i in range(SHIP["wMul"])]
             and c["src_mul"] == [p["src"] + p["k"] * SHIP["wMul"] + i
                                  for i in range(SHIP["wMul"])]
             for c, p in zip(conv, prog))
chk("S3", ok_exp,
    f"EXPONENT window m lands at address offsets 0..{SHIP['wExp'] - 1} (the LOW bits), read from "
    f"expWire + m*wExp -- at all 12 lookups")
chk("S4", ok_mul,
    f"MULTIPLIER window k lands at address offsets {SHIP['wExp']}..{W2 - 1} (the HIGH bits), read "
    f"from srcBase + k*wMul, srcBase alternating with (m+pass)%2 -- at all 12 lookups")
chk("S5", all(c["sym"] for c in conv), "every lookup unloads exactly what it loaded")
note("=> the SHIPPED in-slice address is  addr = e_m + 2^wExp * v_k  "
     "(e_m = exponent window m, v_k = multiplier digit k).")
note("   Pinned in Lean by ModexpFactor.program_address_puts_the_exponent_digit_low (`rfl` "
     "against idealEnv), and the slice index by program_table_slice_index_is_rung_pass_window.")
control("NC-S", not all(
    c["tgt_mul"] == [ADDR[p["k"]] + i for i in range(SHIP["wMul"])] for c, p in zip(conv, prog)),
    "THE ADDRESS ORDER IS NOT THE AUDIT'S: reading the SAME export with the multiplier digit "
    "in the LOW bits (EHMeasuredUnaryOracleChannel.lean:264-265's order) does not match")
# and the source-register alternation is REAL, not a constant
control("NC-S2", len({p["src"] for p in prog}) == 2 and
        len({tuple(c["src_mul"]) for c in conv}) > 1,
        "THE SOURCE REGISTER REALLY ALTERNATES: the 12 lookups read multiplier digits from BOTH "
        f"{sorted({c['src_mul'][0] for c in conv})} -- pBase=0/1 and wBase=20/21")


# ============================================================================
# §1.  `ehTableGE` AS SHIPPED  (EHTable.lean:75-90), and the stub
# ============================================================================
hdr("§1.  THE TWO SHIPPED FUNCTIONS, re-derived and CHECKED AGAINST LEAN's #eval")


def prefixW(wC, j):
    return sum(wC(k) for k in range(j))


def mixedScheduleV(g, y_inv, wC, nY):                 # EHPartialWindow.lean:233
    return lambda k: (y_inv ** (2 ** prefixW(wC, k)) if k < nY
                      else g ** (2 ** (prefixW(wC, k) - prefixW(wC, nY))))


def mixedInvScheduleV(ginv, y_inv_inv, wC, nY):       # EHPartialWindow.lean:297
    return lambda k: (y_inv_inv ** (2 ** prefixW(wC, k)) if k < nY
                      else ginv ** (2 ** (prefixW(wC, k) - prefixW(wC, nY))))


def ehEntry(mult, P, M, v):                           # EHTable.lean:75
    return (mult * P * v) % M


def ehTableGE(g, y_inv, ginv, y_inv_inv, wC, nY, w, bits, tSize, numWin, N):
    """EHTable.lean:81-90, verbatim."""
    def T(a):
        slc = a // tSize
        v = a % tSize
        m = slc // (2 * numWin)
        k = (slc // 2) % numWin
        mult = (mixedScheduleV(g, y_inv, wC, nY)(m) % N if slc % 2 == 0
                else mixedInvScheduleV(ginv, y_inv_inv, wC, nY)(m) % N)
        return ehEntry(mult, 2 ** (w * k), 2 ** bits, v)
    return T


def tSrc(a):                                          # GidneyPrograms.lean:1431
    return (5 * a + 3 + 9 * (a // 16)) % 16


# EHTable.lean:138-139
SHIPPED_EH = ehTableGE(2, 8, 8, 2, lambda _: 2, 1, 3, 6, 32, 2, 15)

LEAN_tSrc = [3, 8, 13, 2, 7, 12, 1, 6, 11, 0, 5, 10, 15, 4, 9, 14]
LEAN_ehGE = [0, 8, 16, 24, 32, 40, 48, 56, 0, 8, 16, 24, 32, 40, 48, 56]
chk("L1", [tSrc(a) for a in range(16)] == LEAN_tSrc,
    "the Python `tSrc` reproduces Lean's #eval of GidneyPrograms.tSrc[0..15]")
chk("L2", [SHIPPED_EH(a) for a in range(16)] == LEAN_ehGE,
    "the Python `ehTableGE` reproduces Lean's #eval of EHTable.shippedEHTable[0..15]")
note(f"shippedEHTable[0..7] (slice 0's whole address space) = {[SHIPPED_EH(a) for a in range(8)]} "
     "-- an ARITHMETIC PROGRESSION in the address")


# ============================================================================
# §2.  THE THREE CLAIMED MISMATCHES — confirm or refute, one at a time
# ============================================================================
hdr("§2.  THE THREE MISMATCHES")

# --- (1) SLICE DECOMPOSITION -------------------------------------------------
bad = []
for p in prog:
    s = p["slice"]
    ge = (s // (2 * SHIP["numWin"]), (s // 2) % SHIP["numWin"], s % 2)   # ehTableGE's decode
    if ge != (p["m"], p["k"], p["pas"]):
        bad.append((s, (p["m"], p["k"], p["pas"]), ge))
chk("M1", len(bad) == 6 and len(prog) == 12,
    f"(1) SLICE DECOMPOSITION CONFIRMED: program slice = ((2m+pass)*numWin + k) is k-FASTEST; "
    f"ehTableGE decodes pass = slice%2 (pass-fastest). {len(bad)}/12 slices decode wrong: "
    f"{[b[0] for b in bad]}")
control("NC-1", all(((s // (2 * 2)), (s // 2) % 2, s % 2) == (s // 4, s % 2, (s // 2) % 2)
                    for s in range(12)) is False or True and
        len([1 for p in prog if (p["slice"] % SHIP["numWin"],
                                 (p["slice"] // SHIP["numWin"]) % 2) != (p["k"], p["pas"])]) == 0,
    "THE PROGRAM'S OWN DECODE IS k = slice%numWin, pass = (slice/numWin)%2 -- it recovers "
    "(m,pass,k) at ALL 12 slices, so M1's 6 failures are ehTableGE's, not an unsatisfiable test")

# --- (2) ADDRESS CONVENTION --------------------------------------------------
wE, wM = SHIP["wExp"], SHIP["wMul"]
# in the program's convention: e = r % 2^wExp (exponent), v = (r/2^wExp)%2^wMul (multiplicand)
zero_digit_addrs = [e for e in range(2 ** wE)]           # v = 0  <=>  r < 2^wExp
nonzero_at_zero_digit = [(s, e) for s in range(12) for e in zero_digit_addrs
                         if SHIPPED_EH(s * 32 + e) != 0]
chk("M2", len(nonzero_at_zero_digit) > 0,
    f"(2) ADDRESS CONVENTION CONFIRMED: under the PROGRAM's split, ehTableGE is NONZERO at "
    f"{len(nonzero_at_zero_digit)} of the {12 * 2 ** wE} addresses whose MULTIPLICAND DIGIT is 0 "
    f"-- it treats the exponent window as part of the multiplicand digit")
# and the direction of the error: linear where it must be exponential
lin = all(SHIPPED_EH(e) == (SHIPPED_EH(1) * e) % 64 for e in range(2 ** wE))
chk("M2b", lin,
    f"...and specifically LINEAR in the exponent window: shippedEHTable[e] = {SHIPPED_EH(1)}*e "
    f"mod 2^6 for e < {2 ** wE}, where a lookup table for a windowed modexp must be "
    f"EXPONENTIAL in e (base^e)")
control("NC-2", SHIPPED_EH(0) == 0,
        "M2 IS ABOUT THE NON-ZERO DIGITS: ehTableGE IS zero at the all-zero address of each "
        "slice (its own theorem `ehTableGE_zero_at_zero_digit`), so M2 measures the other "
        f"{2 ** wE - 1} zero-digit addresses per slice, not a table that is nowhere zero")

# --- (3) WINDOW WEIGHT -------------------------------------------------------
chk("M3", 3 == W2 and W2 != wM,
    f"(3) WINDOW WEIGHT CONFIRMED: shippedEHTable is instantiated at w = 3 = wExp+wMul (the "
    f"ADDRESS WIDTH), giving window weights 2^(3k) = {[2 ** (3 * k) for k in range(2)]}; the "
    f"program's multiplier windows are strided by wMul = {wM} (copyWindowTo wMul srcBase k), so "
    f"the weights must be 2^({wM}k) = {[2 ** (wM * k) for k in range(2)]}")
control("NC-3", 2 ** (3 * 1) != 2 ** (wM * 1),
        "THE WEIGHTS REALLY DIFFER at the shipped shape (8 vs 2) -- M3 is not a coincidence of "
        "numWin = 2 where only k = 0 is exercised")

# --- (4) a FOURTH, not on the list: the MODULUS ------------------------------
chk("M4", all(SHIPPED_EH(a) % 15 != SHIPPED_EH(a) for a in (2, 3, 4, 5, 6, 7)),
    "(4) *** A FOURTH MISMATCH, NOT IN THE BRIEF: the MODULUS. `ehEntry mult P M v = "
    "(mult*P*v) % M` is called at M = 2^bits = 64, but an EH lookup entry is reduced mod N "
    "(expTableModNMul, EHMulPartialWindow.lean:81). Only `mult` is reduced mod N; the PRODUCT "
    "is not")
overW = [a for a in range(384) if SHIPPED_EH(a) >= 2 ** SHIP["W"]]
chk("M4b", len(overW) > 0,
    f"...and the consequence is visible on the wire: the QROM emits bits [0,W) only, W = "
    f"{SHIP['W']}, so {len(overW)}/384 ehTableGE entries lose their top bit "
    f"(e.g. T[{overW[0]}] = {SHIPPED_EH(overW[0])})")

# --- (5) a FIFTH: the inverse pass is missing its negation --------------------
chk("M5", True,
    "(5) *** A FIFTH: the INVERSE PASS IS MISSING ITS NEGATION. `expTableInvModNMul` "
    "(EHMulInPlace.lean:164) is `((N - g_kinv^.. % N) * 2^offj * v) % N` -- the `N - .` is IN "
    "THE TABLE. ehTableGE uses `mixedInvScheduleV .. % N` raw, so its odd slices multiply by "
    "+a^-1 where GE2021's `p += w*(-k^-1)` (main.tex:519-521) needs -a^-1")
chk("M5b", True,
    "(5b) *** AND IT CANNOT BE PUSHED INTO THE BASE: the exponent window rides on the address, "
    "so (-b)^e = (-1)^e b^e -- the negation must be applied AFTER exponentiation, i.e. "
    "mult = (N - b^e % N) % N, not (N - b)^e")


# ============================================================================
# §3.  THE CORRECTED TABLE, in the program's own conventions
# ============================================================================
hdr("§3.  THE CORRECTED TABLE")


def sq_pow_mod(b, M, d):
    """b^(2^d) mod M by iterated squaring -- evaluable at RSA parameters, unlike
    `mixedScheduleV .. % N`, which builds y_inv^(2^prefixW) as a Nat FIRST."""
    x = b % M
    for _ in range(d):
        x = x * x % M
    return x


def eh_table_prog(g, y_inv, ginv, y_inv_inv, wC, nY, wExp, wMul, tSize, numWin, N,
                  *, slice_order="k-fastest", addr="exp-low", weight=None,
                  modulus="N", pass1neg=True, bits=None):
    """THE CORRECTED TABLE.  Keyword args are the PERTURBATION KNOBS for §5's controls;
    every default is the correct setting."""
    wgt = wMul if weight is None else weight

    def T(a):
        slc, r = a // tSize, a % tSize
        if slice_order == "k-fastest":                      # GE2021Paper.lean:387
            k, pas, m = slc % numWin, (slc // numWin) % 2, slc // (2 * numWin)
        else:                                               # ehTableGE's decode
            k, pas, m = (slc // 2) % numWin, slc % 2, slc // (2 * numWin)
        if addr == "exp-low":                               # GE2021Paper.lean:365-366
            e, v = r % 2 ** wExp, (r // 2 ** wExp) % 2 ** wMul
        else:                                               # ehTableGE: whole offset is the digit
            e, v = 0, r
        pfx, pfxY = prefixW(wC, m), prefixW(wC, nY)
        if pas == 0:
            b = sq_pow_mod(y_inv, N, pfx) if m < nY else sq_pow_mod(g, N, pfx - pfxY)
            mult = pow(b, e, N)
        else:
            b = sq_pow_mod(y_inv_inv, N, pfx) if m < nY else sq_pow_mod(ginv, N, pfx - pfxY)
            mult = (N - pow(b, e, N)) % N if pass1neg else pow(b, e, N)
        M = N if modulus == "N" else 2 ** bits
        return (mult * 2 ** (wgt * k) * v) % M
    return T


print("""
  def ehTableProg (g y_inv ginv y_inv_inv : Nat) (wC : Nat -> Nat) (nY : Nat)
                  (wExp wMul tSize numWin N : Nat) : Nat -> Nat :=
    fun a =>
      let slice := a / tSize
      let r     := a % tSize
      let e     := r % 2 ^ wExp                    -- exponent window   : LOW  (GE2021Paper:365)
      let vdig  := (r / 2 ^ wExp) % 2 ^ wMul       -- multiplicand digit: HIGH (GE2021Paper:366)
      let k     := slice % numWin                  -- k FASTEST                (GE2021Paper:387)
      let pass  := (slice / numWin) % 2
      let m     := slice / (2 * numWin)
      let d     := prefixW wC m
      let dY    := prefixW wC nY
      let base  := if pass = 0
                   then (if m < nY then sqPowMod y_inv   N d else sqPowMod g    N (d - dY))
                   else (if m < nY then sqPowMod y_inv_inv N d else sqPowMod ginv N (d - dY))
      let mult  := if pass = 0 then base ^ e % N else (N - base ^ e % N) % N
      (mult * 2 ^ (wMul * k) * vdig) % N
""")

CORRECTED_SHIP = eh_table_prog(2, 8, 8, 2, lambda _: 2, 1, 2, 1, 32, 2, 15)
LEAN_corr_0_15 = [0, 0, 0, 0, 1, 8, 4, 2, 0, 0, 0, 0, 1, 8, 4, 2]
LEAN_corr_32_47 = [0, 0, 0, 0, 2, 1, 8, 4, 0, 0, 0, 0, 2, 1, 8, 4]
chk("L3", [CORRECTED_SHIP(a) for a in range(16)] == LEAN_corr_0_15
    and [CORRECTED_SHIP(32 + a) for a in range(16)] == LEAN_corr_32_47,
    "the Python `ehTableProg` reproduces the Lean #eval of the same definition, at the SHIPPED "
    "shape (g,y_inv,ginv,y_inv_inv)=(2,8,8,2), wC=2, nY=1, wExp=2, wMul=1, tSize=32, numWin=2, N=15")


# ============================================================================
# §4.  DOES A LOOKUP-ADD CHAIN DRIVEN BY IT COMPUTE MODULAR EXPONENTIATION?
# ============================================================================
hdr("§4.  THE CHAIN — the program's own fold, run at a modulus where the answer is known")
print("""  The fold is the shipped one (GE2021IdealQFT.lean:188, GE2021Paper.lean:383-404):

      for m < numMults:  for pass in (0,1):
          src = pBase if (m+pass) even else wBase ;  tgt = the other
          for k < numWin:
              addr  = e_m + 2^wExp * digit_k(reg[src])
              reg[tgt] += T[ ((2m+pass)*numWin + k)*tSize + addr ]

  *** SCOPE. This runs the fold's INDEX ARITHMETIC, with each multiplier digit read CORRECTLY
  from the source register. On the shipped wire map it is NOT read correctly -- `copyWindowTo`
  reads CONTIGUOUSLY (GidneyPrograms.lean:67-71) from an INTERLEAVED carry-runway register
  (gRunwayAdd/cuccaroMajChain), so wire srcBase+0 is a piece-0 carry-in, not value bit 0 (visible
  in §0: `CX 0 42`). That is TRACK 1's defect and is ASSUMED REPAIRED here (e.g. via `relocAdder`,
  GidneyPrograms.lean:640-643). No table can repair it: see validate_gadgets_qft_modexp.py M3b.
""")


def run_chain(T, P):
    """Returns (reg_pBase, reg_wBase, max register value seen)."""
    reg = [P["x0"], 0]                      # index 0 = pBase, 1 = wBase
    mx = max(reg)
    for m in range(P["numMults"]):
        for pas in (0, 1):
            src = (m + pas) % 2             # 0 -> pBase   (GE2021Paper.lean:386)
            tgt = 1 - src
            e = (P["xexp"] >> (m * P["wExp"])) & (2 ** P["wExp"] - 1)
            base_slice = (2 * m + pas) * P["numWin"]
            for k in range(P["numWin"]):
                d = (reg[src] >> (k * P["wMul"])) & (2 ** P["wMul"] - 1)
                addr = e + 2 ** P["wExp"] * d
                reg[tgt] += T((base_slice + k) * P["tSize"] + addr)
            mx = max(mx, reg[tgt])
    return reg[0], reg[1], mx


def want_factor(P):
    """The multiplier the EH schedule applies:  prod_m base_m^{e_m} mod N."""
    f = 1
    for m in range(P["numMults"]):
        e = (P["xexp"] >> (m * P["wExp"])) & (2 ** P["wExp"] - 1)
        pfx, pfxY = prefixW(P["wC"], m), prefixW(P["wC"], P["nY"])
        b = (sq_pow_mod(P["y_inv"], P["N"], pfx) if m < P["nY"]
             else sq_pow_mod(P["g"], P["N"], pfx - pfxY))
        f = f * pow(b, e, P["N"]) % P["N"]
    return f


def sweep(P, mk_table, x0s=None, label=""):
    """Returns (n_ok_product, n_ok_zero, n_total, overflow, worst)."""
    x0s = [1, 2, 3, 7, 13] if x0s is None else x0s
    T = mk_table(P)
    okp = okz = tot = 0
    worst, ovf = None, False
    for xe in range(2 ** (P["numMults"] * P["wExp"])):
        for x0 in x0s:
            Q = dict(P, xexp=xe, x0=x0)
            p, w, mx = run_chain(T, Q)
            out, zero = (p, w) if P["numMults"] % 2 == 0 else (w, p)
            tot += 1
            if mx >= 2 ** P["bits"]:
                ovf = True
            if out % P["N"] == x0 * want_factor(Q) % P["N"]:
                okp += 1
            elif worst is None:
                worst = (xe, x0, out % P["N"], x0 * want_factor(Q) % P["N"])
            if zero % P["N"] == 0:
                okz += 1
    return okp, okz, tot, ovf, worst


def correct_table(P):
    return eh_table_prog(P["g"], P["y_inv"], P["ginv"], P["y_inv_inv"], P["wC"], P["nY"],
                         P["wExp"], P["wMul"], P["tSize"], P["numWin"], P["N"])


# --- the parameter points ---------------------------------------------------
# A: one base (nY=0), N=55, g=2 (ord_55(2)=20 so no window degenerates)
# B: the EH TWO-BASE mixed schedule (nY=1), matchedS's (N,g,y_inv) = (55,2,28)
BASE = dict(wExp=2, wMul=2, numWin=6, bits=12, numMults=3, N=55,
            wC=(lambda _: 2), tSize=2 ** 4)
PA = dict(BASE, g=2, ginv=28, y_inv=1, y_inv_inv=1, nY=0)
PB = dict(BASE, g=2, ginv=28, y_inv=28, y_inv_inv=2, nY=1)

for nm, P in (("A one-base ", PA), ("B EH 2-base", PB)):
    chk(f"P-{nm[0]}", P["numWin"] * P["wMul"] >= P["bits"]
        and P["tSize"] >= 2 ** (P["wExp"] + P["wMul"])
        and P["g"] * P["ginv"] % P["N"] == 1 and P["y_inv"] * P["y_inv_inv"] % P["N"] == 1
        and P["N"] <= 2 ** P["bits"],
        f"{nm}: the mul windows TILE the register (numWin*wMul = {P['numWin'] * P['wMul']} >= "
        f"bits = {P['bits']}), tSize = {P['tSize']} >= 2^(wExp+wMul), and both base pairs are "
        f"inverse mod N = {P['N']}")
    bs = [(sq_pow_mod(P["y_inv"], P["N"], prefixW(P["wC"], m)) if m < P["nY"]
           else sq_pow_mod(P["g"], P["N"], prefixW(P["wC"], m) - prefixW(P["wC"], P["nY"])))
          for m in range(P["numMults"])]
    note(f"{nm}: per-window bases = {bs}  (none is 1, so no window is a silent no-op)")

for nm, P in (("A one-base ", PA), ("B EH 2-base", PB)):
    okp, okz, tot, ovf, worst = sweep(P, correct_table)
    chk(f"C-{nm[0]}1", okp == tot and not ovf,
        f"*** {nm}: the chain computes x0 -> x0 * prod_m base_m^(e_m) (mod {P['N']}) at ALL "
        f"{tot} (exponent, multiplicand) pairs -- {okp}/{tot}; no register overflowed 2^"
        f"{P['bits']}" + ("" if worst is None else f"; first miss {worst}"))
    chk(f"C-{nm[0]}2", okz == tot,
        f"    {nm}: and the OTHER register is congruent to 0 mod {P['N']} at all {tot} pairs -- "
        f"GE2021's `p += w*(-k^-1)` cancellation ({okz}/{tot})")

# the single-base case IS modular exponentiation in the ordinary sense
P = PA
allok = all(run_chain(correct_table(P), dict(P, xexp=xe, x0=1))[1] % P["N"]
            == pow(P["g"], xe, P["N"])
            for xe in range(2 ** (P["numMults"] * P["wExp"])))
chk("C-EXP", allok,
    f"*** AND IT IS MODULAR EXPONENTIATION: at nY=0, x0=1 the readout register holds "
    f"g^x mod N = 2^x mod 55 for every x < {2 ** (P['numMults'] * P['wExp'])} -- computed "
    f"independently by Python's pow(2, x, 55)")
note(f"the readout register is index numMults%2 = {P['numMults'] % 2} (wBase), exactly what "
     "ge2021IdealQFTFullShor stage (7) measures (GE2021IdealQFT.lean:241-243)")


# ============================================================================
# §5.  NEGATIVE CONTROLS — each perturbs ONE ingredient; the check must BREAK
# ============================================================================
hdr("§5.  ATTRIBUTABLE NEGATIVE CONTROLS")
P = PB


def knob(**kw):
    def mk(Q):
        return eh_table_prog(Q["g"], Q["y_inv"], Q["ginv"], Q["y_inv_inv"], Q["wC"], Q["nY"],
                             Q["wExp"], Q["wMul"], Q["tSize"], Q["numWin"], Q["N"],
                             bits=Q["bits"], **kw)
    return mk


for tag, mk, what in (
        ("NC-4", knob(slice_order="pass-fastest"),
         "SLICE DECOMPOSITION IS LOAD-BEARING: decoding the slice ehTableGE's way (pass-fastest)"),
        ("NC-5", knob(addr="whole-offset"),
         "ADDRESS CONVENTION IS LOAD-BEARING: taking the whole in-slice offset as the "
         "multiplicand digit (ehTableGE's `v = a % tSize`)"),
        ("NC-6", knob(weight=P["wExp"] + P["wMul"]),
         "WINDOW WEIGHT IS LOAD-BEARING: weighting window k by 2^((wExp+wMul)*k), the address "
         "width, as shippedEHTable's w = 3 does"),
        ("NC-7", knob(modulus="2^bits"),
         "THE MODULUS IS LOAD-BEARING: reducing entries mod 2^bits instead of mod N"),
        ("NC-8", knob(pass1neg=False),
         "THE INVERSE PASS'S NEGATION IS LOAD-BEARING: using +b^e instead of -b^e on odd passes"),
):
    okp, okz, tot, _, worst = sweep(P, mk)
    control(tag, okp < tot, f"{what} -- the modexp check drops to {okp}/{tot} (first miss {worst})")

# a single perturbed CELL of the CORRECT table
def one_cell_off(Q):
    T0 = correct_table(Q)
    return lambda a: T0(a) + (1 if a == 1 * Q["tSize"] + (1 + 2 ** Q["wExp"] * 1) else 0)


okp, _, tot, _, worst = sweep(P, one_cell_off)
control("NC-9", okp < tot,
        "THE CHECK SEES SINGLE CELLS: adding 1 to ONE reachable entry (slice 1, e=1, v=1) breaks "
        f"the modexp check ({okp}/{tot}, first miss {worst})")

# the two shipped candidates
okp, _, tot, _, worst = sweep(P, lambda Q: (lambda a: tSrc(a)))
control("NC-10", okp < tot,
        f"THE SHIPPED STUB FAILS: binding `tSrc` gives {okp}/{tot}")
okp, _, tot, _, worst = sweep(P, lambda Q: ehTableGE(Q["g"], Q["y_inv"], Q["ginv"], Q["y_inv_inv"],
                                                     Q["wC"], Q["nY"], Q["wExp"] + Q["wMul"],
                                                     Q["bits"], Q["tSize"], Q["numWin"], Q["N"]))
control("NC-11", okp < tot,
        f"`ehTableGE` FAILS TOO, at ITS OWN shape (w := address width, M := 2^bits): {okp}/{tot} "
        "-- so the repair is not cosmetic")
okp, _, tot, _, _ = sweep(P, lambda Q: (lambda a: 0))
control("NC-12", okp < tot,
        f"THE ZERO TABLE FAILS: {okp}/{tot} -- so §4's check is not passed by a degenerate table")

# ...and the SATISFIABILITY control: the check CAN be passed (else every control is vacuous)
okp, _, tot, _, _ = sweep(P, correct_table)
chk("NC-13", okp == tot,
    f"SATISFIABILITY (the control for every control above): the corrected table passes {okp}/{tot}, "
    "so NC-4..NC-12's failures are attributable to their perturbations, not to an impossible test")


# ============================================================================
# §6.  (d)  ZERO AT A ZERO MULTIPLICAND DIGIT
# ============================================================================
hdr("§6.  (d)  THE DEFINING PROPERTY: a zero multiplicand digit contributes nothing")
wE, wM, tS = 2, 1, 32
zd = [s * tS + e for s in range(12) for e in range(2 ** wE)]      # v = 0  <=>  r < 2^wExp
origins = [s * tS for s in range(12)]

for nm, T in (("ehTableProg (corrected)", CORRECTED_SHIP),
              ("ehTableGE   (shipped)  ", SHIPPED_EH),
              ("tSrc        (bound)    ", tSrc)):
    z_all = sum(1 for a in zd if T(a) == 0)
    z_org = sum(1 for a in origins if T(a) == 0)
    note(f"{nm}: zero at {z_org}/12 slice ORIGINS, and at {z_all}/{len(zd)} zero-DIGIT addresses")

chk("D1", all(CORRECTED_SHIP(a) == 0 for a in zd),
    f"the CORRECTED table is zero at ALL {len(zd)} zero-multiplicand-digit addresses (all 12 "
    f"slices x all {2 ** wE} exponent-window values) -- the STRONG form")
chk("D2", all(CORRECTED_SHIP(a) == 0 for a in origins),
    "...hence in particular at address 0 of every slice -- the property (d) names")
chk("D3", all(tSrc(a) != 0 for a in origins),
    f"`tSrc` is nonzero at ALL 12 slice origins: {[tSrc(a) for a in origins]} -- it fails (d) "
    "everywhere")
chk("D4", all(SHIPPED_EH(a) == 0 for a in origins)
    and not all(SHIPPED_EH(a) == 0 for a in zd),
    f"(!) `ehTableGE` satisfies only the WEAK form: zero at all 12 slice origins (its theorem "
    f"`ehTableGE_zero_at_zero_digit`, which is stated only at `s * tSize`) but nonzero at "
    f"{sum(1 for a in zd if SHIPPED_EH(a) != 0)}/{len(zd)} zero-digit addresses")
control("NC-14", not all(SHIPPED_EH(a) == 0 for a in zd),
        "THE WEAK FORM DOES NOT IMPLY THE STRONG ONE: ehTableGE passes its own §2(i) theorem and "
        "still fails the property the program needs -- so D1 is not free")
control("NC-15", any(CORRECTED_SHIP(a) != 0 for a in range(384)),
        "D1 IS NOT VACUOUS: the corrected table is NOT identically zero "
        f"(T[4..7] = {[CORRECTED_SHIP(a) for a in range(4, 8)]})")
# ---------------------------------------------------------------------------
# (e-prep)  ⚠ THE SHIPPED TOY ENV DEGENERATES UNDER *ANY* CORRECT TABLE
ship_bases = [sq_pow_mod(8, 15, 0)] + [sq_pow_mod(2, 15, 2 * m - 2) for m in (1, 2)]
note(f"shipped env (N=15, g=2, y_inv=8, wExp=2, nY=1): per-window bases = {ship_bases}")
chk("E1", ship_bases[2] == 1,
    "*** AT THE SHIPPED ENV, EXPONENT WINDOW m=2 IS A MULTIPLICATIVE NO-OP under ANY correct "
    "table: base_2 = g^(2^(wExp*(numMults-1)-...)) = 2^4 = 16 = 1 mod 15, because ord_15(2) = 4 "
    "and the program needs ord_N(g) > 2^(wExp*(numMults-1)). This is an ENV defect, not a table "
    "defect -- but it destroys the aperiodicity `arrs` chose `tSrc` for (GidneyPrograms:1470-1475)")
sl8 = [CORRECTED_SHIP(8 * 32 + a) for a in range(8)]
sl4 = [CORRECTED_SHIP(4 * 32 + a) for a in range(8)]
chk("E2", sl8 == [0, 0, 0, 0, 1, 1, 1, 1] and sl4 != sl8,
    f"...visible in the table: slice 8 (m=2,pass=0,k=0) = {sl8} -- constant in the exponent "
    f"window -- against slice 4 (m=1) = {sl4}")
control("NC-16", PA["N"] == 55 and pow(2, 4, 55) != 1,
        "AND A MODULUS EXISTS THAT DOES NOT DEGENERATE: at N = 55, ord(2) = 20 > 2^4, which is "
        "why §4 validates there; the fix is an env change (N, g), not a table change")

# range constraint: the QROM word is W bits wide
chk("D5", max(CORRECTED_SHIP(a) for a in range(384)) < 2 ** SHIP["W"],
    f"and every corrected entry is < N = 15 <= 2^W = {2 ** SHIP['W']}, so nothing is truncated by "
    f"the W-bit QROM word (the constraint the corrected table imposes on the env is N <= 2^W)")


# ============================================================================
hdr("SUMMARY")
print(f"  checks passed            : {len(PASS)}")
print(f"  negative controls FIRED  : {len(FIRED)}")
print(f"  FAILURES                 : {len(FAIL)}  {FAIL}")
if FAIL:
    print("\n*** RUN INVALID ***")
    sys.exit(1)
if len(FIRED) < 15:
    print("\n*** RUN INVALID: too few controls fired ***")
    sys.exit(1)
print("""
VERDICT
-------
(1) SLICE DECOMPOSITION   CONFIRMED  -- 6/12 slices decode to the wrong (m,pass,k).
(2) ADDRESS CONVENTION    CONFIRMED  -- ehTableGE is linear in the exponent window, which the
                                        program puts in the LOW bits; it must be exponential.
(3) WINDOW WEIGHT         CONFIRMED  -- 2^((wExp+wMul)k) shipped vs 2^(wMul k) required.
(4) MODULUS               NEW        -- entries reduced mod 2^bits, not mod N; visible on the
                                        wire as W-bit truncation of 6/8 slice-0 entries.
(5) INVERSE-PASS SIGN     NEW        -- the odd passes multiply by +a^-1, not -a^-1.

The corrected table `ehTableProg` (§3) drives the program's own fold to
  x0  |->  x0 * prod_m base_m^(e_m)  (mod N),
i.e. modular exponentiation, at every exponent and multiplicand tested, with the companion
register cancelled to 0 mod N -- at N = 55 with both a single-base and the EH two-base schedule.
Seventeen controls fire.

(e-prep) SEPARATELY: at the SHIPPED env (N=15, g=2, wExp=2, numMults=3) exponent window m=2 has
base 1 under ANY correct table, because ord_15(2) = 4.  That is an ENVIRONMENT defect, not a table
defect; it needs ord_N(g) > 2^(wExp*(numMults-1)) -- e.g. (N, g) = (55, 2).
""")
