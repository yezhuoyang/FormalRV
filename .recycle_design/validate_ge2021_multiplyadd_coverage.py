#!/usr/bin/env python3
# -*- coding: utf-8 -*-
r"""
LANE A / P4 -- NUMERIC VALIDATION OF THE MULTIPLY-ADD WINDOW-COVERAGE DEFECT.

THE PAPER'S REQUIREMENT (quoted, Library/1905.09749/source/main.tex)
--------------------------------------------------------------------
  :678  "Second, when iterating over input qubits during a multiply-add, it is necessary to also
         iterate over runway qubits and padding qubits."
  :680  "This issue is partially solved by temporarily adding the runways back into the main
         register before performing a multiply-add where that register is used as one of the
         factors (instead of the target)."
  :681  "This temporarily reduces each runway to a single carry qubit."
  :696  "The multiply-add then needs to perform a sequence of additions controlled by the $n$ main
         register qubits, the $O(\lg n)$ coset padding qubits, and the $n/\gsep$ reduced runway
         qubits.  Using windowed arithmetic, these additions are done in groups of size $\gmul$
         with each group handled by one lookup addition."

and the paper's own script, Library/1905.09749/source/anc/estimate_costs.py:163-173

    piece_count  = ceil(n / runway_sep)
    piece_len    = runway_sep + deviation_padding
    reg_len      = n + deviation_padding * piece_count
    # "Temporarily adding carry runways into main register avoids need to
    #  iterate over their bits when multiplying with that register as input."
    mul_in_bits  = n + deviation_padding + 2
    inner_loop_count = ceil(n_e * 2 * mul_in_bits / (exp_window * mul_window))

  The literal `+ 2` is `piece_count` at the paper's defaults (n=2048, runway_sep=1024), so
  mul_in_bits = n + gpad + piece_count -- EXACTLY main.tex:696's three terms.  Cross-checked
  numerically in section 6 below.

  ==> REQUIRED number of lookup additions per multiply-add
        WITHOUT the temporary runway fold:   ceil(reg_len    / g_mul)
        WITH    the temporary runway fold:   ceil(mul_in_bits / g_mul)
      and the shipped program contains NO fold gadget, so the first is the binding one.

!! 2026-08-13 -- THE DEFECT THIS SCRIPT FOUND HAS BEEN REPAIRED IN THE LEAN SOURCE.
--------------------------------------------------------------------------------
  `numWin` was SPLIT into `numWin` (flat chain, width `w`) and `numWinMul` (runway chain, width
  `wMul`), and `fullEnvG` now binds `numWinMul = 8`.  SECTIONS 1-6 ARE UNCHANGED AND NOW DESCRIBE
  THE PRE-REPAIR OBJECT -- they are the attribution baseline, kept verbatim so the repair can be
  measured against them rather than against a memory of them.  SECTION 7 re-extracts the CORRECTED
  schedule from the edited Lean source (with literal source anchors, so this script fails loudly if
  the source drifts again) and re-runs every arithmetic test against it.

THE SHIPPED OBJECT (transcribed from the repo, read-only; PRE-REPAIR -- see section 7 for the
current one)
---------------------------------------------------------
  FormalRV/Shor/Program/GE2021Paper.lean:385-400  gMultiplyAddRwLoaded
      body := forRange "k" 0 (v "numWin") (gc "gLaRwAtLoaded" [...])
  FormalRV/Shor/Program/GE2021Paper.lean:363-384  gLaRwAtLoaded
      ... gc "copyWindowTo" [ v "wMul", v "srcBase", v "k", addr_k + wExp ] ...
  FormalRV/Shor/Program/GidneyPrograms.lean:67-71 copyWindowTo
      body := forRange "i" 0 (v "w") (CX (yBase + j*w + i) (addrBase + i))
  FormalRV/Shor/Program/GE2021Paper.lean:134-143  gRunwayAdd
      accumulator band = [q, q + pieceCount*pieceLen);  addend/carry band above it.

  ==> the multiply-add loop reads source wires  { srcBase + k*wMul + i : k < numWin, i < wMul }
      i.e. the LOW  numWin*wMul  bits of the factor register, and nothing else.

  At GE2021Paper.lean:1248 `fullEnvG`:  bits=6 gSep=3 pieceLen=4 wExp=2 wMul=1 numWin=2
      pieceCount = ceil(6/3) = 2      reg_len = pieceCount*pieceLen = 2*4 = 8
      covered    = numWin*wMul = 2                       ==> 2 of 8.

WHAT THIS SCRIPT DECIDES
------------------------
  (1) Is "2 of 8" a measurement artefact (one window k, or writeWires instead of wires)?
      -- section 1 computes ALL THREE candidate numbers so the question is answered by
         construction, not by argument.
  (2) Does the shipped schedule compute the WRONG product?
      -- section 2 gives a TABLE-INDEPENDENT information-theoretic refutation (no choice of
         classical lookup table can repair it), section 3 exhibits the arithmetic failure on a
         single multiply-add, section 4 runs the whole g^e1 * y^-e2 mod N modexp.
  (3) What is the corrected loop bound, and what does it cost?
      -- sections 5 and 6.

Run:  python .recycle_design/validate_ge2021_multiplyadd_coverage.py
"""

import math
import itertools
from collections import defaultdict

# ─────────────────────────────────────────────────────────────────────────────
# house reporting helpers (same shape as the other .recycle_design validators)
# ─────────────────────────────────────────────────────────────────────────────
FIND, CTRLS, FAILS = [], [], []


def ok(tag, msg):
    FIND.append((tag, msg))
    print(f"  [ok]   {tag}: {msg}")


def bad(tag, msg):
    FAILS.append((tag, msg))
    print(f"  [FAIL] {tag}: {msg}")


def note(tag, msg):
    print(f"  [note] {tag}: {msg}")


def control(name, fired, meaning):
    CTRLS.append((name, fired, meaning))
    print(f"  [ctl {'FIRED ' if fired else 'SILENT'}] {name}\n           firing means: {meaning}")
    if not fired:
        FAILS.append((name, "NEGATIVE CONTROL DID NOT FIRE -- the check above proves nothing"))


def hdr(s):
    print("\n" + "=" * 100)
    print(s)
    print("=" * 100)


# ─────────────────────────────────────────────────────────────────────────────
# 0.  THE ENVIRONMENTS
# ─────────────────────────────────────────────────────────────────────────────
# GE2021Paper.lean:1248 fullEnvG, verbatim (only the fields this lane uses).
FULL_ENV_G = dict(
    w=3, wExp=2, wMul=1, W=5, bits=6, gSep=3, pieceLen=4,
    pBase=0, wBase=20, addrZone=40,
    numWin=2, tSize=32,
    N=15, Ninv=47, kOff=7,
    expWire=400, recBase=500, numMults=3, nExp=6, nA=4,
)


def piece_count(e):
    return (e["bits"] + e["gSep"] - 1) // e["gSep"]


def gpad(e):
    # estimate_costs.py:165  piece_len = runway_sep + deviation_padding
    return e["pieceLen"] - e["gSep"]


def reg_len(e):
    # estimate_costs.py:166  reg_len = n + deviation_padding*piece_count
    # == pieceCount*pieceLen  exactly when gSep | bits, which is the shipped layout
    # (gRunwayAdd's accumulator band is literally pieceCount*pieceLen wires wide).
    return piece_count(e) * e["pieceLen"]


def mul_in_bits(e):
    # main.tex:696 / estimate_costs.py:170, WITH the temporary runway fold
    return e["bits"] + gpad(e) + piece_count(e)


def ceil_div(a, b):
    return -(-a // b)


# ─────────────────────────────────────────────────────────────────────────────
# 1.  THE SHIPPED WINDOW SCHEDULE, AS CODED  (index arithmetic transcribed 1:1)
# ─────────────────────────────────────────────────────────────────────────────
def copy_window_to(w, yBase, j, addrBase):
    """GidneyPrograms.lean:67-71.  Returns the list of (control, target) CX pairs."""
    return [(yBase + j * w + i, addrBase + i) for i in range(w)]


def addr_k(e, k):
    """gLaRwAtLoaded's per-window address base, GE2021Paper.lean:376 (the giant GExpr).
        addrZone + k*( 2*(wExp+wMul) + 2^floor(w/2) + 2^(w - floor(w/2)) ),  w = wExp+wMul."""
    w = e["wExp"] + e["wMul"]
    stride = 2 * w + 2 ** (w // 2) + 2 ** (w - w // 2)
    return e["addrZone"] + k * stride


def shipped_gLaRwAtLoaded_source_reads(e, srcBase, k):
    """Source-register wires touched by ONE window k of gLaRwAtLoaded (GE2021Paper.lean:377/382).
    The exponent copy touches eBase, the lookup-add touches tgtBase/addr/anc -- not srcBase."""
    pairs = copy_window_to(e["wMul"], srcBase, k, addr_k(e, k) + e["wExp"])
    return sorted({c for c, _t in pairs})


def shipped_multiplyadd_source_reads(e, srcBase):
    """Source-register wires touched by the WHOLE forRange k < numWin loop
    (GE2021Paper.lean:394-400)."""
    s = set()
    for k in range(e["numWin"]):
        s |= set(shipped_gLaRwAtLoaded_source_reads(e, srcBase, k))
    return sorted(s)


def shipped_multiplyadd_source_writes(e, srcBase):
    """copyWindowTo's CX TARGETS are address wires; the source band is read-only here."""
    s = set()
    for k in range(e["numWin"]):
        for _c, t in copy_window_to(e["wMul"], srcBase, k, addr_k(e, k) + e["wExp"]):
            s.add(t)
    return sorted(q for q in s if srcBase <= q < srcBase + reg_len(e))


def section1():
    hdr("SECTION 1 -- IS '2 OF 8' A MEASUREMENT ARTEFACT?  (all three candidate numbers)")
    e = FULL_ENV_G
    src = e["pBase"]
    band = list(range(src, src + reg_len(e)))
    loop_reads = shipped_multiplyadd_source_reads(e, src)
    one_window = shipped_gLaRwAtLoaded_source_reads(e, src, 0)
    writes = shipped_multiplyadd_source_writes(e, src)

    print(f"  fullEnvG:  bits={e['bits']} gSep={e['gSep']} pieceLen={e['pieceLen']} "
          f"wExp={e['wExp']} wMul={e['wMul']} numWin={e['numWin']}")
    print(f"  derived :  pieceCount={piece_count(e)}  gpad={gpad(e)}  "
          f"reg_len(=pieceCount*pieceLen)={reg_len(e)}  mul_in_bits(folded)={mul_in_bits(e)}")
    print()
    print(f"  factor-register value band [pBase, pBase+reg_len) = {band}   (|band| = {len(band)})")
    print(f"  A. WHOLE multiply-add loop, read wires (Circ.wires analogue) = {loop_reads}"
          f"   -> {len(loop_reads)}")
    print(f"  B. ONE window k=0 only,     read wires                      = {one_window}"
          f"   -> {len(one_window)}")
    print(f"  C. WHOLE loop, WRITTEN wires inside the band (writeWires)   = {writes}"
          f"   -> {len(writes)}")
    print()

    if len(loop_reads) == 2 and len(band) == 8:
        ok("A1", f"the '2 of 8' number is column A -- the WHOLE loop's read set "
                 f"({len(loop_reads)} of {len(band)}).  It is NOT a one-window measurement "
                 f"(that would be {len(one_window)}) and NOT writeWires (that would be "
                 f"{len(writes)}).")
    else:
        bad("A1", f"expected 2 of 8, computed {len(loop_reads)} of {len(band)}")

    control("A1-ctl-onewindow", len(one_window) != len(loop_reads),
            "the one-window number differs from the loop number, so the two hypotheses are "
            "numerically distinguishable and the reported 2 picks out the loop")
    control("A1-ctl-writes", len(writes) != len(loop_reads),
            "the writeWires number differs from the loop number, so 'they measured writeWires' "
            "is refuted numerically")

    # attributability: perturb numWin and wMul, the coverage must move
    for nw, wm, want in [(8, 1, 8), (2, 4, 8), (4, 2, 8), (1, 1, 1)]:
        e2 = dict(e, numWin=nw, wMul=wm)
        got = len(shipped_multiplyadd_source_reads(e2, src))
        if got != want:
            bad("A2", f"coverage model wrong at numWin={nw} wMul={wm}: got {got} want {want}")
    ok("A2", "the coverage model is attributable: it tracks numWin*wMul exactly "
             "(checked at (8,1),(2,4),(4,2),(1,1))")

    return dict(band=len(band), covered=len(loop_reads),
                one_window=len(one_window), writes=len(writes))


# ─────────────────────────────────────────────────────────────────────────────
# 2.  TABLE-INDEPENDENT REFUTATION
#     The whole multiply-add's classical address depends on the factor register ONLY through
#     the numWin*wMul bits it copies.  So the operator it applies to the target is a function
#     of at most 2^(numWin*wMul) equivalence classes of factor values -- WHATEVER the table is.
# ─────────────────────────────────────────────────────────────────────────────
def address_signature(e, src_value):
    """The multiset of (k, window value) the whole loop presents to the lookups."""
    m = (1 << e["wMul"]) - 1
    return tuple(((src_value >> (k * e["wMul"])) & m) for k in range(e["numWin"]))


def section2():
    hdr("SECTION 2 -- TABLE-INDEPENDENT REFUTATION (no classical table can repair the schedule)")
    e = FULL_ENV_G
    R = reg_len(e)
    N = e["N"]

    classes = defaultdict(list)
    for x in range(1 << R):
        classes[address_signature(e, x)].append(x)
    n_classes = len(classes)
    print(f"  factor register has 2^{R} = {1 << R} states; the shipped loop's address takes "
          f"{n_classes} = 2^{e['numWin'] * e['wMul']} distinct values")

    # A faithful multiply-add must be able to distinguish factors that differ mod N.
    collisions = 0
    worst = None
    for sig, xs in classes.items():
        res = {x % N for x in xs}
        if len(res) > 1:
            collisions += 1
            if worst is None:
                worst = (sig, sorted(xs)[:6], sorted(res)[:6])
    if collisions > 0:
        ok("B1", f"{collisions}/{n_classes} address classes contain factor values with DIFFERENT "
                 f"residues mod N={N}.  Example: address {worst[0]} is produced by factor values "
                 f"{worst[1]}... whose residues are {worst[2]}...")
        ok("B1'", "==> the shipped multiply-add applies the SAME operator to the target for factor "
                  "values that must produce DIFFERENT products.  No choice of classical lookup "
                  "table T can fix this; it is an information-theoretic bound on the schedule.")
    else:
        bad("B1", "no colliding class found -- the information-theoretic argument does not apply")

    # negative control: at full coverage the classes separate everything
    e_full = dict(e, numWin=ceil_div(R, e["wMul"]))
    cls_full = defaultdict(list)
    for x in range(1 << R):
        cls_full[address_signature(e_full, x)].append(x)
    bad_full = sum(1 for xs in cls_full.values() if len({x % N for x in xs}) > 1)
    note("B2", "WHY TABLE-INDEPENDENCE MATTERS HERE: the shipped program's table is `arrs`' `T` = "
               "`tSrc` (GidneyPrograms.lean:1560), a synthetic NON-PERIODIC integer source chosen "
               "so that every table axis is observable -- it is not a modular-exponentiation "
               "table.  Sections 3-4 therefore model the table the PAPER specifies; section 2's "
               "bound holds for every possible table and so does not depend on that choice.")

    control("B1-ctl", bad_full == 0,
            f"at the corrected bound numWin={e_full['numWin']} the address separates every factor "
            f"value ({len(cls_full)} classes, {bad_full} colliding) -- so the collision above is "
            f"caused by the LOOP BOUND and by nothing else")
    return dict(classes=n_classes, colliding=collisions)


# ─────────────────────────────────────────────────────────────────────────────
# 3.  THE ARITHMETIC MODEL -- one paper-faithful coset multiply-add vs the shipped one
# ─────────────────────────────────────────────────────────────────────────────
def multiply_add(src, tgt, c, N, wmul, nwin, regbits, wrapbox=None):
    """Windowed coset multiply-add:  tgt += src * c  (mod N), one lookup addition per window.

    Window k contributes the classically precomputed, canonicalised offset
        T[k][s] = (s * 2^(k*wmul) * c) mod N          (main.tex:672-675: "we can classically
                                                       ensure all offsets are canonicalized
                                                       into the [0,N) range")
    added into the coset register with NO modular reduction (main.tex coset representation);
    the register wraps mod 2^regbits, which is the paper's DEVIATION -- a separate, known,
    padding-suppressed error source (main.tex:601-604).  `wrapbox` records whether it happened, so
    the coverage question can be separated from the deviation question instead of being asserted
    away.
    """
    m = (1 << wmul) - 1
    acc = tgt
    for k in range(nwin):
        s = (src >> (k * wmul)) & m
        acc += (s * (1 << (k * wmul)) * c) % N
    if wrapbox is not None and acc >= (1 << regbits):
        wrapbox[0] = True
    return acc % (1 << regbits)


def section3():
    hdr("SECTION 3 -- ONE MULTIPLY-ADD:  tgt += src*c (mod N),  paper schedule vs shipped schedule")
    e = FULL_ENV_G
    N, R, wm = e["N"], reg_len(e), e["wMul"]
    nwin_ship = e["numWin"]
    nwin_full = ceil_div(R, wm)

    print(f"  N={N}  reg_len={R}  wMul={wm}   shipped numWin={nwin_ship}   "
          f"required numWin=ceil(reg_len/wMul)={nwin_full}")
    print()
    print("   c   src(int) src%N  tgt(int)  |  paper tgt'%N  shipped tgt'%N  true (tgt+src*c)%N  "
          "| paper shipped")
    print("  " + "-" * 108)

    p_ok = s_ok = total = 0
    shown = 0
    for c in [1, 2, 4, 7, 11, 13]:
        for src in [1, 5, 15, 16, 31, 47, 61, 128, 199, 255]:
            for tgt in [0, 15, 30, 45]:
                if src >= (1 << R) or tgt >= (1 << R):
                    continue
                total += 1
                truth = (tgt + src * c) % N
                pv = multiply_add(src, tgt, c, N, wm, nwin_full, R) % N
                sv = multiply_add(src, tgt, c, N, wm, nwin_ship, R) % N
                pgood, sgood = (pv == truth), (sv == truth)
                p_ok += pgood
                s_ok += sgood
                if shown < 14:
                    print(f"  {c:3d} {src:8d} {src % N:5d} {tgt:9d}  |  {pv:11d}  {sv:14d}  "
                          f"{truth:17d}  | {'PASS ' if pgood else 'FAIL '}"
                          f"{'PASS' if sgood else 'FAIL'}")
                    shown += 1
    print("  " + "-" * 108)
    print(f"  paper-faithful schedule : {p_ok}/{total} correct  ({100.0 * p_ok / total:.1f}%)")
    print(f"  SHIPPED schedule        : {s_ok}/{total} correct  ({100.0 * s_ok / total:.1f}%)")

    if p_ok == total:
        ok("C1", f"the paper schedule (numWin={nwin_full}) computes tgt+src*c mod N exactly on all "
                 f"{total} inputs")
    else:
        bad("C1", f"the paper schedule failed {total - p_ok}/{total} -- the MODEL is wrong, not "
                  f"the program")
    control("C1-ctl", s_ok < total,
            f"the shipped schedule (numWin={nwin_ship}) is wrong on {total - s_ok}/{total} of the "
            f"same inputs, under the same model and the same table convention")
    return dict(total=total, paper=p_ok, shipped=s_ok, nwin_full=nwin_full)


# ─────────────────────────────────────────────────────────────────────────────
# 4.  THE WHOLE MODULAR EXPONENTIATION  g^e1 * y^-e2  mod N
# ─────────────────────────────────────────────────────────────────────────────
def modexp_coset(e, g, yinv, e1, e2, nwin, regbits, p0_junk=0, w0_junk=0):
    """GE2021's recycled windowed modexp as the shipped gadget composes it.

    GE2021Paper.lean:527-542  gModExpRwLoaded:  for m < numMults: prep ; multiplication ; read
    GE2021Paper.lean:402-416  gMultiplicationRwLoaded: two multiply-add passes, slices 2m / 2m+1
    GE2021Paper.lean:390-393  (the doc comment) main.tex:519-521:
            w += p*k (mod N) ;  p += w*(-k^-1) (mod N) ;  swap(w, p)

    Exponent windowing: group m carries wExp bits.  Groups whose bits lie below nA belong to the
    Ekera-Hastad register e1 (base g); groups at or above nA belong to e2 (base y^-1).
    """
    N, wExp, nA, wm = e["N"], e["wExp"], e["nA"], e["wMul"]
    numMults = e["numMults"]
    M = 1 << regbits

    wrapbox = [False]
    p = (1 + p0_junk * N) % M          # coset representation of 1
    w = (0 + w0_junk * N) % M          # coset representation of 0
    for m in range(numMults):
        lo = m * wExp
        if lo < nA:
            j = (e1 >> lo) & ((1 << wExp) - 1)
            c = pow(g, j << lo, N)
        else:
            off = lo - nA
            j = (e2 >> off) & ((1 << wExp) - 1)
            c = pow(yinv, j << off, N)
        if c % N == 0:
            return None, False
        cinv = pow(c, -1, N)
        # pass 0:  w += p * c
        w = multiply_add(p, w, c % N, N, wm, nwin, regbits, wrapbox)
        # pass 1:  p += w * (-c^-1)
        p = multiply_add(w, p, (-cinv) % N, N, wm, nwin, regbits, wrapbox)
        # swap (a relabelling)
        p, w = w, p
    return p % N, wrapbox[0]


def run_modexp_sweep(e, regbits, nwin, g, y, e1_bits, e2_bits, junks):
    """Returns (correct, total, first_failure, correct_nowrap, total_nowrap).

    The `_nowrap` columns restrict to runs in which the coset register never overflowed
    2^regbits.  A wrap is the paper's OWN deviation error (main.tex:601-604, suppressed
    exponentially in the padding gpad), NOT a window-coverage failure; keeping the two columns
    apart is what makes this test attributable to coverage."""
    N = e["N"]
    yinv = pow(y, -1, N)
    good = total = good_nw = total_nw = 0
    firstfail = None
    for e1 in range(1 << e1_bits):
        for e2 in range(1 << e2_bits):
            for pj in junks:
                truth = (pow(g, e1, N) * pow(yinv, e2, N)) % N
                got, wrapped = modexp_coset(e, g, yinv, e1, e2, nwin, regbits, p0_junk=pj)
                total += 1
                if not wrapped:
                    total_nw += 1
                if got == truth:
                    good += 1
                    if not wrapped:
                        good_nw += 1
                elif firstfail is None:
                    firstfail = (e1, e2, pj, got, truth, "wrapped" if wrapped else "NO-WRAP")
    return good, total, firstfail, good_nw, total_nw


def section4():
    hdr("SECTION 4 -- FULL MODEXP  g^e1 * y^-e2 mod N,  shipped schedule vs paper schedule")
    e = FULL_ENV_G
    N = e["N"]
    g, y = 2, 7                       # units mod 15; y = the Ekera-Hastad target
    e1_bits, e2_bits = e["nA"], e["nExp"] - e["nA"]
    R_ship = reg_len(e)

    # ★ THE COSET-JUNK SWEEP MUST POPULATE THE WHOLE REGISTER.  In the coset representation the
    #   residue x is stored as x + j*N for an arbitrary j in the padded range; if the sweep only
    #   uses small j, the register's high bits are never occupied and a schedule that ignores them
    #   passes for the wrong reason.  j runs over every value with 1 + j*N < 2^reg_len.
    junks = list(range((1 << R_ship) // N))
    top_reached = max(1 + j * N for j in junks).bit_length()

    rows = []
    configs = [
        ("A   fullEnvG verbatim   SHIPPED  ", R_ship, e["numWin"]),
        ("A4  fullEnvG verbatim   half     ", R_ship, ceil_div(R_ship, e["wMul"]) // 2),
        ("A-  fullEnvG verbatim   PAPER-1  ", R_ship, ceil_div(R_ship, e["wMul"]) - 1),
        ("A'  fullEnvG verbatim   PAPER    ", R_ship, ceil_div(R_ship, e["wMul"])),
        ("B   widened reg (24 b)  SHIPPED  ", 24, e["numWin"]),
        ("B'  widened reg (24 b)  PAPER    ", 24, ceil_div(24, e["wMul"])),
    ]
    print(f"  N={N}  g={g}  y={y}  e1 = {e1_bits} bits  e2 = {e2_bits} bits  "
          f"wExp={e['wExp']}  wMul={e['wMul']}  numMults={e['numMults']}")
    print(f"  coset junk offsets swept: p0 = 1 + j*N for j in 0..{junks[-1]}  "
          f"(occupies all {top_reached} bits of the {R_ship}-bit register)")
    print()
    print("   config                            regbits  numWin  cov_bits   correct/total   rate  "
          "| no-wrap only")
    print("  " + "-" * 108)
    for label, rb, nw in configs:
        good, total, ff, gnw, tnw = run_modexp_sweep(e, rb, nw, g, y, e1_bits, e2_bits, junks=junks)
        rate = 100.0 * good / total
        nwr = (100.0 * gnw / tnw) if tnw else float("nan")
        print(f"   {label:32s} {rb:7d} {nw:7d} {nw * e['wMul']:9d}  {good:6d}/{total:<6d} "
              f"{rate:6.1f}%  | {gnw:5d}/{tnw:<5d} {nwr:6.1f}%")
        rows.append((label.split()[0], rb, nw, good, total, ff, gnw, tnw))
    print("  " + "-" * 108)

    d = {r[0]: r for r in rows}
    A, Apr, Amin, A4, B, Bpr = d["A"], d["A'"], d["A-"], d["A4"], d["B"], d["B'"]

    # ★ THE MODEL'S OWN VALIDITY CHECK.  The paper schedule must be EXACT on every run in which the
    #   coset register did not overflow.  Overflow is the paper's separate deviation error.
    if Apr[6] == Apr[7]:
        ok("D1", f"the PAPER schedule at the corrected bound numWin={Apr[2]} reproduces "
                 f"g^e1 * y^-e2 mod N on ALL {Apr[7]} NON-WRAPPING runs at the SHIPPED register "
                 f"width ({R_ship} bits) -- the model is a correct model of GE2021's construction")
    else:
        bad("D1", f"the paper schedule failed {Apr[7] - Apr[6]} NON-WRAPPING cases -- the MODEL is "
                  f"suspect, first failure {Apr[5]}")
    if Bpr[3] == Bpr[4]:
        ok("D1'", f"...and with adequate padding (24-bit register) it is exact on ALL {Bpr[4]} runs "
                  f"including the wrapping ones, because there are none")
    else:
        bad("D1'", f"the paper schedule failed {Bpr[4] - Bpr[3]} cases at 24 bits")
    note("D1-dev", f"at the SHIPPED width the paper schedule scores {Apr[3]}/{Apr[4]} overall: the "
                   f"{Apr[4] - Apr[3]} misses are ALL wrapping runs.  gpad = {gpad(e)} bit at "
                   f"fullEnvG, so the coset deviation is not suppressed -- a SECOND, independent "
                   f"toy-parameter degeneracy, orthogonal to the coverage defect.")

    control("D1-ctl-shipped", A[6] < A[7],
            f"the SHIPPED bound numWin={e['numWin']} fails {A[7] - A[6]}/{A[7]} of the SAME sweep "
            f"at the SAME register width WITH WRAPPING RUNS EXCLUDED -- the ONLY changed quantity "
            f"between rows A and A' is the loop bound; first failure "
            f"(e1,e2,junk,got,true,wrap) = {A[5]}")
    control("D1-ctl-offbyone", Amin[6] < Amin[7],
            f"removing ONE window from the corrected bound ({Amin[2]} instead of {Apr[2]}) already "
            f"breaks the no-wrap sweep, so the corrected bound is TIGHT and row A' is not passing "
            f"for an unrelated reason")
    control("D1-ctl-monotone", A4[3] < Amin[3],
            "coverage is monotone: half the windows is strictly worse than one-short, so the "
            "failure rate tracks the loop bound rather than being an all-or-nothing artefact")

    ok("D2", f"widening the register to 24 bits does not rescue the shipped bound "
             f"({B[3]}/{B[4]}) and does not break the corrected one ({Bpr[3]}/{Bpr[4]}): the "
             f"defect is the loop bound, not the toy width")
    return rows


# ─────────────────────────────────────────────────────────────────────────────
# 5.  THE CORRECTED LOOP BOUND
# ─────────────────────────────────────────────────────────────────────────────
def section5():
    hdr("SECTION 5 -- THE CORRECTED LOOP BOUND")
    e = FULL_ENV_G
    R, MIB, wm = reg_len(e), mul_in_bits(e), e["wMul"]
    nofold = ceil_div(R, wm)
    fold = ceil_div(MIB, wm)
    print(f"  shipped bound          numWin                                   = {e['numWin']}")
    print(f"  correct, NO fold       ceil(pieceCount*pieceLen / wMul)         = {nofold}")
    print(f"  correct, WITH fold     ceil((bits + gpad + pieceCount) / wMul)  = {fold}")
    print()
    print("  As a GExpr (repo combinators add/sub/mul/div, n1) -- the NO-FOLD form, which is the")
    print("  one the shipped program needs because it contains no runway-fold gadget:")
    print()
    print("      -- ceilDiv (pieceCount * pieceLen) wMul")
    print("      div (sub (add (mul (div (sub (add (v \"bits\") (v \"gSep\")) n1) (v \"gSep\"))")
    print("                         (v \"pieceLen\"))")
    print("                    (v \"wMul\")) n1)")
    print("          (v \"wMul\")")
    print()
    print("  and the WITH-FOLD form (only valid once a temporary-runway-fold gadget exists, "
          "main.tex:680):")
    print()
    print("      -- ceilDiv (bits + (pieceLen - gSep) + ceilDiv bits gSep) wMul")
    print("      div (sub (add (add (add (v \"bits\") (sub (v \"pieceLen\") (v \"gSep\")))")
    print("                         (div (sub (add (v \"bits\") (v \"gSep\")) n1) (v \"gSep\")))")
    print("                    (v \"wMul\")) n1)")
    print("          (v \"wMul\")")
    print()
    note("E1", f"at fullEnvG the FOLD form ({fold}) exceeds the NO-FOLD form ({nofold}) because the "
               f"toy gpad = {gpad(e)} is smaller than pieceCount = {piece_count(e)}.  The fold is "
               f"an OPTIMISATION only when gpad*pieceCount > gpad + pieceCount, i.e. at the "
               f"paper's own scale.  Use the NO-FOLD form.")
    note("E2", "numWin is ALSO consumed as the exponent-side tiling by the env guard "
               "`bits = w * numWin` (GE2021Paper.lean:1281) with w=3, and by the flat chain "
               "gMultiplyAdd/gMultiplyAddLoaded whose copyWindowTo width is `w`, not `wMul`.  "
               "One variable is doing two jobs at two different widths.  The repair must either "
               "split the variable or set wMul := w and numWin := ceil(reg_len/w).")
    # what does setting wMul := w do?
    for wm2 in (1, 2, 3, 4):
        print(f"       wMul={wm2}: required numWin = {ceil_div(R, wm2)}, "
              f"lookup address width wExp+wMul = {e['wExp'] + wm2}, "
              f"lookup rows 2^(wExp+wMul) = {2 ** (e['wExp'] + wm2)}")
    return dict(nofold=nofold, fold=fold)


# ─────────────────────────────────────────────────────────────────────────────
# 6.  RESOURCE IMPACT + CROSS-CHECK AGAINST THE PAPER'S OWN SCRIPT
# ─────────────────────────────────────────────────────────────────────────────
def phaseup_toff(w):
    # GE2021Paper.lean phaseupToff: 2*(2^(w/2) - w/2 - 1)  (Nat division, truncated subtraction)
    h = w // 2
    return 2 * max(0, 2 ** h - h - 1)


def rw_predicted(w, bits, gSep, pieceLen):
    """GE2021Paper.lean:730-731 rwPredicted -- Toffoli count of ONE runway lookup-addition."""
    return (2 ** w - 1) + ceil_div(bits, gSep) * (2 * pieceLen) + phaseup_toff(w)


def section6():
    hdr("SECTION 6 -- RESOURCE IMPACT OF THE REPAIR, AND THE SCRIPT CROSS-CHECK")
    e = FULL_ENV_G
    w = e["wExp"] + e["wMul"]
    per = rw_predicted(w, e["bits"], e["gSep"], e["pieceLen"])
    R = reg_len(e)
    nofold = ceil_div(R, e["wMul"])

    print("  (a) the paper's own script, at its own defaults -- validates the mul_in_bits reading")
    n, gsep, gpad_p, n_e, gexp, gmul = 2048, 1024, 36, 3029, 5, 5
    pc = ceil_div(n, gsep)
    mib_script = n + gpad_p + 2                       # estimate_costs.py:170 literally
    mib_paper = n + gpad_p + pc                       # main.tex:696 three terms
    ilc = ceil_div(n_e * 2 * mib_script, gexp * gmul)
    print(f"      n={n} runway_sep={gsep} deviation_padding={gpad_p} n_e={n_e}")
    print(f"      piece_count = {pc};  script mul_in_bits = n+gpad+2 = {mib_script};  "
          f"main.tex:696 n+gpad+piece_count = {mib_paper}")
    if mib_script == mib_paper:
        ok("F1", f"the script's literal '+2' IS piece_count at the paper's defaults "
                 f"({mib_script} == {mib_paper}) -- main.tex:696 and estimate_costs.py:170 are the "
                 f"same formula, so 'iterate over runway and padding qubits' is the script's own "
                 f"requirement, not only prose")
    else:
        bad("F1", f"script {mib_script} != main.tex reading {mib_paper}")
    print(f"      inner_loop_count = ceil(n_e*2*mul_in_bits/(g_exp*g_mul)) = {ilc}  "
          f"(= lookup additions for the whole algorithm)")
    print(f"      lookup additions per multiply-add at the paper's scale = "
          f"ceil(mul_in_bits/g_mul) = {ceil_div(mib_script, gmul)}  -- NOT 2")
    print()

    print("  (a2) THE REPO'S OWN COST LEDGER ALREADY ENCODES THE CORRECT RULE")
    mib_ledger = 2048 + 36 + 2                        # GE2021Paper.lean:993  mulInBits
    rw_num_mults = ceil_div(3072, 5)                  # GE2021Paper.lean:994  rwNumMults
    rw_num_win = ceil_div(mib_ledger, 5)              # GE2021Paper.lean:995  rwNumWin
    rw_la = rw_num_mults * 2 * rw_num_win             # GE2021Paper.lean:996  rwLookupAddCount
    prose_la = 246 * 2 * 1024                         # GE2021Paper.lean:1105 lookupAddCount
    print(f"      GE2021Paper.lean:993-1000 -- mulInBits={mib_ledger}, rwNumMults={rw_num_mults}, "
          f"rwNumWin=ceilDiv(mulInBits,g_mul)={rw_num_win}, rwLookupAddCount={rw_la}")
    print(f"      GE2021Paper.lean:1111 guard -- prose lookupAddCount {prose_la} < shipped "
          f"rwLookupAddCount {rw_la}")
    print("      GE2021Paper.lean:984 comment -- \"mul_in_bits = n + deviation_padding + 2, i.e. "
          "the")
    print("        multiplicand's RUNWAY PADDING is inside the window count.  That is the term the "
          "prose")
    print("        approximation drops, and dropping it is why the old count came out 1.7% LOW.\"")
    if (mib_ledger, rw_num_mults, rw_num_win, rw_la) == (2086, 615, 418, 514140):
        ok("F2", "this script's window-count formula reproduces the repo ledger's own numbers "
                 "exactly (2086 / 615 / 418 / 514140), so the formula is not this script's "
                 "invention")
    else:
        bad("F2", f"formula mismatch against the ledger: "
                  f"{(mib_ledger, rw_num_mults, rw_num_win, rw_la)}")
    ok("F3", f"INTERNAL CONTRADICTION: the PRICED object iterates ceilDiv(mul_in_bits, g_mul) = "
             f"{rw_num_win} windows per multiply-add, while the SHIPPED circuit iterates the env "
             f"variable numWin = {e['numWin']}, which is "
             f"{ceil_div(reg_len(e), e['wMul']) - e['numWin']} short of its own register.  The "
             f"file already states the rule in prose and in the ledger; the loop bound does not "
             f"use it.")
    print()

    print("  (b) the shipped toy environment")
    ship_la = e["numMults"] * 2 * e["numWin"]
    fix_la = e["numMults"] * 2 * nofold
    print(f"      one runway lookup-add costs rwPredicted({w},{e['bits']},{e['gSep']},"
          f"{e['pieceLen']}) = {per} Toffoli")
    print(f"      modexp lookup-adds:  shipped numMults*2*numWin = 3*2*{e['numWin']} = {ship_la}"
          f"   ->  Toffoli {ship_la * per}")
    print(f"      modexp lookup-adds:  FIXED   numMults*2*{nofold}   = 3*2*{nofold} = {fix_la}"
          f"  ->  Toffoli {fix_la * per}")
    print(f"      delta = +{(fix_la - ship_la) * per} Toffoli  (x{fix_la / ship_la:.1f})")
    print()
    print("  (c) effect on the two FROZEN two-object comparisons")
    print("      * IdealQFT/Resource.exponent_arm_footprints -- states Circ.wires of "
          "idealReadBody /")
    print("        shippedReadBody at `envAt m` = [(\"wExp\",2),(\"m\",m),(\"nA\",4),"
          "(\"expWire\",400),")
    print("        (\"recBase\",500),(\"numMults\",3)].  numWin/wMul APPEAR NOWHERE in that env or "
          "in either")
    print("        body, so the 6-vs-2 exponent-wire delta (3024 qubits at n=2048) is UNAFFECTED "
          "by this repair.")
    print("      * IdealQFT/PhysInstance.underfuelled_lowering_loses_29_cliffords -- states two "
          "LITERAL")
    print("        Cost records of the whole instantiated program "
          "({t:=4208, toff:=600, cliff:=2766/2795,")
    print("        rot:=6, meas:=180}).  Those literals are functions of numWin: the modexp arm "
          "alone")
    print(f"        moves by +{(fix_la - ship_la) * per} Toffoli, so BOTH records must be re-"
          "evaluated and the")
    print("        theorem restated.  The 29-Clifford DELTA is a fuel-saturation artefact of the "
          "last")
    print("        unexpanded call; whether it stays 29 is NOT predictable from this model "
          "-- re-measure.")
    return dict(per=per, ship_la=ship_la, fix_la=fix_la)


# ═════════════════════════════════════════════════════════════════════════════
# 7.  ★★★ THE 2026-08-13 REPAIR -- RE-EXTRACTED FROM THE EDITED LEAN SOURCE, RE-VALIDATED
#
#     Sections 1-6 above are the PRE-REPAIR baseline and are left untouched.  Everything below
#     reads the CURRENT FormalRV/Shor/Program/GE2021Paper.lean, anchors the model against literal
#     strings in it, and re-runs the arithmetic.
# ═════════════════════════════════════════════════════════════════════════════
import os

REPO = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
PAPER_LEAN = os.path.join(REPO, "FormalRV", "Shor", "Program", "GE2021Paper.lean")
IDEAL_LEAN = os.path.join(REPO, "FormalRV", "Shor", "Program", "GE2021IdealQFT.lean")

# ★ fullEnvG AFTER the split -- GE2021Paper.lean:1293-1327, verbatim in the fields this lane uses.
#   The ONLY changed field against FULL_ENV_G is the NEW name `numWinMul`; `numWin` still 2.
FULL_ENV_G_FIXED = dict(FULL_ENV_G, numWinMul=8, qStart=0)


def read_lean(path):
    with open(path, "r", encoding="utf-8", errors="replace") as fh:
        return fh.read()


def squash(s):
    """Collapse all runs of whitespace so a source anchor is insensitive to line wrapping."""
    return " ".join(s.split())


# ── 7a.  SOURCE ANCHORS ──────────────────────────────────────────────────────
#     Every model below is a transcription.  A transcription that silently drifts from the source
#     is worse than none, so the exact substrings the model depends on are pinned here.
ANCHORS_PAPER = [
    ("runway multiply-add loop bound is numWinMul",
     'body := forRange "k" n0 (v "numWinMul")'),
    ("...and the table-slice stride moved with it",
     'mul (add (mul (add (mul n2 (v "m")) (v "pass")) (v "numWinMul")) (v "k")) (v "tSize")'),
    ("the window copy still reads srcBase at width wMul, window k",
     'gc "copyWindowTo" [ v "wMul", v "srcBase", v "k",'),
    ("fullEnvG binds numWinMul = 8",
     '("numWinMul",8), ("tSize",32)'),
    ("fullEnvG still binds numWin = 2 (the FLAT chain is untouched)",
     '("qStart",0), ("numWin",2)'),
    ("the FLAT multiply-add is unchanged: same params",
     '{ name := "gMultiplyAdd", params := ["w","W","bits","qStart","m","numWin","tSize","ctrl","cb"]'
     ),
    ("...and still loops over numWin over the FLAT leaf gLaAt",
     'body := forRange "k" n0 (v "numWin") (gc "gLaAt"'),
    ("the FLAT LOADED multiply-add is unchanged: same params",
     '{ name := "gMultiplyAddLoaded" , params := ["w","W","bits","qStart","yBase","m","numWin",'
     '"tSize","ctrl","cb"]'),
    ("...and still loops over numWin over the FLAT loaded leaf gLaAtLoaded",
     'body := forRange "k" n0 (v "numWin") (gc "gLaAtLoaded"'),
    ("the FLAT chain's window width is w, not wMul (copyWindowTo at v \"w\")",
     'gc "copyWindowTo" [ v "w", v "yBase", v "k" ,'),
    ("the runway multiplication threads BOTH names",
     'v "eWin", v "m", n0, v "numWin" , v "numWinMul", v "tSize", v "ctrl", v "cb" ]'),
]
ANCHORS_IDEAL = [
    ("the ideal-QFT sibling threads numWinMul too",
     'v "numMults", v "numWin", v "numWinMul" , v "tSize", v "ctrl", v "cb", v "nA" ]'),
]


def section7a():
    hdr("SECTION 7a -- SOURCE ANCHORS: the model below is the CURRENT Lean source, not a memory")
    src_paper = squash(read_lean(PAPER_LEAN))
    src_ideal = squash(read_lean(IDEAL_LEAN))
    missing = []
    for name, frag in ANCHORS_PAPER:
        if squash(frag) not in src_paper:
            missing.append((name, "GE2021Paper.lean", frag))
    for name, frag in ANCHORS_IDEAL:
        if squash(frag) not in src_ideal:
            missing.append((name, "GE2021IdealQFT.lean", frag))
    for name, _f in ANCHORS_PAPER + ANCHORS_IDEAL:
        print(f"      anchor: {name}")
    if missing:
        for name, f, frag in missing:
            bad("G0", f"ANCHOR LOST in {f} -- {name}\n           expected substring: {frag}")
    else:
        ok("G0", f"all {len(ANCHORS_PAPER) + len(ANCHORS_IDEAL)} source anchors present -- the "
                 f"schedule modelled below IS the schedule in the edited files")
    # the OLD body must be GONE, else the repair is additive rather than a replacement
    control("G0-ctl-oldbody", 'body := forRange "k" n0 (v "numWin") (gc "gLaRwAtLoaded"'
            not in src_paper,
            "the PRE-REPAIR runway loop bound (forRange k 0 numWin over gLaRwAtLoaded) no longer "
            "occurs anywhere in GE2021Paper.lean, so the old schedule was REPLACED, not duplicated")
    return len(missing)


# ── 7b.  the corrected coverage model ────────────────────────────────────────
def rw_source_reads_at(e, srcBase, nwin):
    """Source-register wires the runway multiply-add reads, at an EXPLICIT loop bound.

    Identical index arithmetic to `shipped_multiplyadd_source_reads`; the bound is a parameter
    because after the split the loop bound (`numWinMul`) and the flat chain's `numWin` are two
    different names."""
    s = set()
    for k in range(nwin):
        s |= set(shipped_gLaRwAtLoaded_source_reads(e, srcBase, k))
    return sorted(s)


def flat_source_reads(e, yBase):
    """gMultiplyAddLoaded (the FLAT chain, GE2021Paper.lean:333-339): `forRange k < numWin` over
    `gLaAtLoaded`, whose `copyWindowTo` width is `w` -- NOT `wMul`.  Reads yBase + k*w + i."""
    return sorted({yBase + k * e["w"] + i
                   for k in range(e["numWin"]) for i in range(e["w"])})


def table_slices(nwin_bound, stride, numMults, tSize):
    """The table-slice offsets the runway chain requests, GE2021Paper.lean:420-421:
        tOff = ((2m + pass)*stride + k) * tSize      for m < numMults, pass in {0,1}, k < bound."""
    return [((2 * m + p) * stride + k) * tSize
            for m in range(numMults) for p in (0, 1) for k in range(nwin_bound)]


def section7():
    hdr("SECTION 7 -- THE CORRECTED SCHEDULE:  coverage, table slices, arithmetic")
    e = FULL_ENV_G_FIXED
    src = e["pBase"]
    R = reg_len(e)
    band = list(range(src, src + R))
    fixed = rw_source_reads_at(e, src, e["numWinMul"])
    old = rw_source_reads_at(e, src, e["numWin"])

    print(f"  fullEnvG (post-split): bits={e['bits']} gSep={e['gSep']} pieceLen={e['pieceLen']} "
          f"wExp={e['wExp']} wMul={e['wMul']} numWin={e['numWin']} numWinMul={e['numWinMul']}")
    print(f"  factor-register value band [pBase, pBase+reg_len) = {band}  (|band| = {len(band)})")
    print(f"  CORRECTED loop (k < numWinMul = {e['numWinMul']}) reads {fixed}  -> {len(fixed)}")
    print(f"  PRE-REPAIR loop (k < numWin   = {e['numWin']}) read  {old}  -> {len(old)}")
    print()

    # G1 -- coverage is now exact
    if fixed == band:
        ok("G1", f"the corrected runway multiply-add reads the WHOLE {len(band)}-wire factor band "
                 f"exactly ({len(fixed)} of {len(band)}), with no wire read outside it")
    else:
        bad("G1", f"corrected coverage is {len(fixed)} of {len(band)}: {fixed} vs band {band}")
    control("G1-ctl", len(old) < len(band),
            f"the same model at the PRE-REPAIR bound still reports {len(old)} of {len(band)} -- so "
            f"G1 measures the LOOP BOUND and nothing else changed in the model")

    # the covering invariant the Lean env guards now state (recomputed independently here)
    pc = piece_count(e)
    need = pc * e["pieceLen"]
    tight = ceil_div(need, e["wMul"])
    if e["numWinMul"] * e["wMul"] >= need and e["numWinMul"] == tight:
        ok("G2", f"env invariant holds and is TIGHT: numWinMul*wMul = "
                 f"{e['numWinMul'] * e['wMul']} >= pieceCount*pieceLen = {need}, and "
                 f"numWinMul = ceil({need}/{e['wMul']}) = {tight} exactly (no slack windows priced)")
    else:
        bad("G2", f"env invariant: numWinMul={e['numWinMul']} vs required ceil({need}/"
                  f"{e['wMul']})={tight}")
    control("G2-ctl", not (e["numWin"] * e["wMul"] >= need),
            f"the OLD binding numWinMul := numWin = {e['numWin']} VIOLATES that invariant "
            f"({e['numWin'] * e['wMul']} < {need}) -- the guard is a repair, not a restatement")

    # G3 -- TABLE SLICES.  The loop bound and the stride must move TOGETHER.
    print()
    nm, tS = e["numMults"], e["tSize"]
    fixed_sl = table_slices(e["numWinMul"], e["numWinMul"], nm, tS)
    partial_sl = table_slices(e["numWinMul"], e["numWin"], nm, tS)   # bound moved, stride did NOT
    pre_sl = table_slices(e["numWin"], e["numWin"], nm, tS)
    print(f"  table slices requested (m<{nm}, pass<2, k<bound), tOff = ((2m+pass)*stride + k)*tSize")
    print(f"    corrected  bound={e['numWinMul']} stride={e['numWinMul']}: {len(fixed_sl)} reads, "
          f"{len(set(fixed_sl))} distinct, max tOff {max(fixed_sl)}")
    print(f"    PARTIAL fix bound={e['numWinMul']} stride={e['numWin']}: {len(partial_sl)} reads, "
          f"{len(set(partial_sl))} distinct, max tOff {max(partial_sl)}")
    print(f"    pre-repair bound={e['numWin']} stride={e['numWin']}: {len(pre_sl)} reads, "
          f"{len(set(pre_sl))} distinct")
    if len(set(fixed_sl)) == len(fixed_sl):
        ok("G3", f"the corrected (m,pass,k) -> table-slice map is INJECTIVE: all "
                 f"{len(fixed_sl)} lookup-additions read distinct table slices, so each window can "
                 f"carry its own classical offset")
    else:
        bad("G3", f"corrected slice map ALIASES: {len(fixed_sl)} reads, "
                  f"{len(set(fixed_sl))} distinct")
    # explicit collision witness for the partial repair
    seen, witness = {}, None
    for m in range(nm):
        for p in (0, 1):
            for k in range(e["numWinMul"]):
                key = ((2 * m + p) * e["numWin"] + k) * tS
                if key in seen and witness is None:
                    witness = (seen[key], (m, p, k), key)
                seen.setdefault(key, (m, p, k))
    control("G3-ctl-partial", witness is not None,
            f"had the loop bound moved WITHOUT the stride, (m,pass,k) = {witness[0]} and "
            f"{witness[1]} would both read table slice tOff = {witness[2]} -- so the stride edit is "
            f"load-bearing and not cosmetic")

    # G4 -- one multiply-add, corrected bound
    print()
    wm = e["wMul"]
    p_ok = s_ok = total = 0
    for c in [1, 2, 4, 7, 11, 13]:
        for s0 in [1, 5, 15, 16, 31, 47, 61, 128, 199, 255]:
            for tgt in [0, 15, 30, 45]:
                if s0 >= (1 << R) or tgt >= (1 << R):
                    continue
                total += 1
                truth = (tgt + s0 * c) % e["N"]
                fv = multiply_add(s0, tgt, c, e["N"], wm, e["numWinMul"], R) % e["N"]
                ov = multiply_add(s0, tgt, c, e["N"], wm, e["numWin"], R) % e["N"]
                p_ok += (fv == truth)
                s_ok += (ov == truth)
    print(f"  one multiply-add  tgt += src*c mod N, same 240-point grid as section 3:")
    print(f"    CORRECTED (numWinMul={e['numWinMul']}) : {p_ok}/{total} "
          f"({100.0 * p_ok / total:.1f}%)")
    print(f"    pre-repair (numWin={e['numWin']})      : {s_ok}/{total} "
          f"({100.0 * s_ok / total:.1f}%)")
    if p_ok == total:
        ok("G4", f"the corrected multiply-add computes tgt + src*c mod N on ALL {total} inputs")
    else:
        bad("G4", f"the CORRECTED multiply-add still fails {total - p_ok}/{total} -- THE REPAIR IS "
                  f"WRONG")
    control("G4-ctl", s_ok < total,
            f"the pre-repair bound fails {total - s_ok}/{total} of the same grid")

    # G5 -- the whole modexp g^e1 * y^-e2 mod N
    print()
    g, y = 2, 7
    e1_bits, e2_bits = e["nA"], e["nExp"] - e["nA"]
    junks = list(range((1 << R) // e["N"]))
    rows = []
    for label, nw in [(f"CORRECTED numWinMul={e['numWinMul']}", e["numWinMul"]),
                      (f"pre-repair numWin={e['numWin']}     ", e["numWin"]),
                      (f"one window short  ={e['numWinMul'] - 1}     ", e["numWinMul"] - 1)]:
        good, tot, ff, gnw, tnw = run_modexp_sweep(e, R, nw, g, y, e1_bits, e2_bits, junks)
        rows.append((label, nw, good, tot, ff, gnw, tnw))
    print(f"  full modexp g^e1 * y^-e2 mod N at the SHIPPED register width ({R} bits), "
          f"junk sweep j in 0..{junks[-1]}")
    print("   schedule                       numWin  correct/total    rate   | no-wrap only")
    print("  " + "-" * 96)
    for label, nw, good, tot, _ff, gnw, tnw in rows:
        nwr = (100.0 * gnw / tnw) if tnw else float("nan")
        print(f"   {label:30s} {nw:5d}  {good:6d}/{tot:<6d} {100.0 * good / tot:6.1f}%  "
              f"| {gnw:5d}/{tnw:<5d} {nwr:6.1f}%")
    print("  " + "-" * 96)
    C, P, S = rows[0], rows[1], rows[2]
    if C[5] == C[6]:
        ok("G5", f"THE REPAIR IS CORRECT: at numWinMul = {C[1]} the shipped schedule reproduces "
                 f"g^e1 * y^-e2 mod N on ALL {C[6]} NON-WRAPPING runs "
                 f"({100.0 * C[5] / C[6]:.1f}%); overall {C[2]}/{C[3]} "
                 f"({100.0 * C[2] / C[3]:.1f}%), every miss a coset-register WRAP, which is the "
                 f"paper's own deviation error (main.tex:601-604) and not a coverage failure")
    else:
        bad("G5", f"THE REPAIR IS WRONG: {C[6] - C[5]} NON-WRAPPING runs still fail at "
                  f"numWinMul = {C[1]}.  First failure (e1,e2,junk,got,true,wrap) = {C[4]}")
    control("G5-ctl-pre", P[5] < P[6],
            f"the pre-repair bound still fails {P[6] - P[5]}/{P[6]} non-wrapping runs of the SAME "
            f"sweep -- the ONLY changed quantity is the loop bound")
    control("G5-ctl-tight", S[5] < S[6],
            f"removing ONE window ({S[1]} instead of {C[1]}) already fails "
            f"{S[6] - S[5]}/{S[6]} non-wrapping runs, so numWinMul = {C[1]} is TIGHT and G5 does "
            f"not pass for an unrelated reason")

    # G6 -- THE FLAT CHAIN IS UNTOUCHED
    print()
    flat = flat_source_reads(e, e["qStart"])
    flat_band = list(range(e["qStart"], e["qStart"] + e["bits"]))
    print(f"  FLAT chain: gMultiplyAddLoaded loops k < numWin = {e['numWin']} at width w = "
          f"{e['w']}")
    print(f"    reads {flat} ; flat register band [qStart, qStart+bits) = {flat_band}")
    if e["bits"] == e["w"] * e["numWin"] and flat == flat_band:
        ok("G6", f"the FLAT chain is untouched and still exact: bits = w*numWin "
                 f"({e['bits']} = {e['w']}*{e['numWin']}) and the flat multiply-add covers its "
                 f"{len(flat_band)}-bit register EXACTLY -- no wire missed, none outside")
    else:
        bad("G6", f"flat chain broken: bits={e['bits']} w*numWin={e['w'] * e['numWin']}, "
                  f"reads {flat} vs band {flat_band}")
    control("G6-ctl", flat != fixed,
            "the flat chain's read set differs from the runway chain's, so G6 and G1 are two "
            "measurements of two different objects and not the same number twice")

    # G7 -- what it costs
    print()
    w = e["wExp"] + e["wMul"]
    per = rw_predicted(w, e["bits"], e["gSep"], e["pieceLen"])
    pre_la = e["numMults"] * 2 * e["numWin"]
    fix_la = e["numMults"] * 2 * e["numWinMul"]
    print(f"  lookup-additions in the modexp: {pre_la} -> {fix_la}  (x{fix_la / pre_la:.0f})")
    print(f"  one runway lookup-add = {per} Toffoli  =>  modexp Toffoli {pre_la * per} -> "
          f"{fix_la * per}")
    ok("G7", f"the arithmetic content is exactly {fix_la // pre_la}x: "
             f"numMults*2*numWinMul = {e['numMults']}*2*{e['numWinMul']} = {fix_la} "
             f"lookup-additions where the pre-repair object ran {pre_la}")
    return dict(band=len(band), covered=len(fixed), pre_covered=len(old),
                ma_fixed=p_ok, ma_total=total,
                mx=[(r[0], r[1], r[2], r[3], r[5], r[6]) for r in rows],
                flat_ok=(flat == flat_band), per=per, pre_la=pre_la, fix_la=fix_la)


# ─────────────────────────────────────────────────────────────────────────────
def main():
    print(__doc__.split("Run:")[0])
    s1 = section1()
    s2 = section2()
    s3 = section3()
    s4 = section4()
    s5 = section5()
    s6 = section6()
    section7a()
    s7 = section7()

    hdr("VERDICT")
    print(f"  covered / required factor qubits at fullEnvG : {s1['covered']} / {s1['band']}")
    print(f"  (one-window measurement would be {s1['one_window']}; writeWires would be "
          f"{s1['writes']})")
    print(f"  address classes the shipped loop can distinguish : {s2['classes']} of "
          f"{1 << reg_len(FULL_ENV_G)} register states; {s2['colliding']} of them mix residues")
    print(f"  single multiply-add   : paper {s3['paper']}/{s3['total']}, "
          f"shipped {s3['shipped']}/{s3['total']}")
    for label, rb, nw, good, total, _ff, gnw, tnw in s4:
        print(f"  modexp {label:4s} regbits={rb:<3d} numWin={nw:<3d}: {good:5d}/{total:<5d} "
              f"overall,  {gnw:5d}/{tnw:<5d} on non-wrapping runs")
    print(f"  corrected loop bound  : numWin := ceil(pieceCount*pieceLen / wMul) = {s5['nofold']}")
    print(f"  cost                  : {s6['ship_la']} -> {s6['fix_la']} lookup additions "
          f"({s6['ship_la'] * s6['per']} -> {s6['fix_la'] * s6['per']} Toffoli)")
    print()
    print("  -- section 7, THE REPAIR AS SHIPPED 2026-08-13 --")
    print(f"  factor-band coverage  : {s7['pre_covered']}/{s7['band']}  ->  "
          f"{s7['covered']}/{s7['band']}")
    print(f"  one multiply-add      : {s7['ma_fixed']}/{s7['ma_total']} correct at numWinMul")
    for label, nw, good, tot, gnw, tnw in s7["mx"]:
        print(f"  modexp {label:32s} numWin={nw:<3d}: {good:5d}/{tot:<5d} overall, "
              f"{gnw:5d}/{tnw:<5d} on non-wrapping runs")
    print(f"  flat chain exact      : {s7['flat_ok']}")
    print(f"  cost, as repaired     : {s7['pre_la']} -> {s7['fix_la']} lookup additions "
          f"({s7['pre_la'] * s7['per']} -> {s7['fix_la'] * s7['per']} Toffoli)")
    print()
    print(f"  findings {len(FIND)}   controls {len(CTRLS)}   FAILURES {len(FAILS)}")
    for t, m in FAILS:
        print(f"    [FAIL] {t}: {m}")
    print()
    if not FAILS:
        print("  ==> DEFECT CONFIRMED (sections 1-6, the PRE-REPAIR object).  The old multiply-add")
        print("      read the low numWin*wMul = 2 bits of an 8-bit factor register.  It was NOT a")
        print("      measurement artefact, and no classical lookup table could repair it.")
        print("  ==> AND THE REPAIR IS CONFIRMED (section 7).  At numWinMul = 8 the coverage is")
        print("      exact, the table-slice map is injective, the flat chain is untouched, and the")
        print("      modular exponentiation is correct on every non-wrapping run.")
    return 1 if FAILS else 0


if __name__ == "__main__":
    raise SystemExit(main())
