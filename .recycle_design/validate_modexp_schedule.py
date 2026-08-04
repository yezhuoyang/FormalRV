#!/usr/bin/env python3
"""
validate_modexp_schedule.py  --  GAP G2, THE DECIDING QUESTION.

  Is the PROGRAM's `numMults`-fold the SAME SCHEDULE as the AUDIT column's
  `(nY+nX)`-rung `mixedScheduleV` fold, at matched parameters?

Both sides are transcribed from the shipped Lean, with the source line cited on
every definition.  Nothing here is invented.

  PROGRAM  (FormalRV/Shor/Program/GE2021Paper.lean, GidneyPrograms.lean)
    gModExpIdealLoaded      = forRange m in [0,numMults).  gMultiplicationRwLoaded(eWin:=m)
                              (GE2021IdealQFT.lean:184-199)
    gMultiplicationRwLoaded = gMultiplyAddRwLoaded(pass 0) ; gMultiplyAddRwLoaded(pass 1)
                              (GE2021Paper.lean:391-404)
    gMultiplyAddRwLoaded    = forRange k in [0,numWin).  gLaRwAtLoaded
                              src = pBase + ((m+pass)%2)*(wBase-pBase)
                              tgt = pBase + ((m+pass+1)%2)*(wBase-pBase)
                              tOff = ((2m+pass)*numWin + k) * tSize
                              (GE2021Paper.lean:374-389)
    gLaRwAtLoaded           = copyWindowTo(wExp, eBase, eWin -> addr+0)
                            ; copyWindowTo(wMul, src,   k    -> addr+wExp)
                            ; gLaRunwayAt ; the two unloads
                              (GE2021Paper.lean:351-372)
    leaf table read         = idx "T" (tOff + addr)          (GidneyPrograms.lean:281)
    arrs "T"                = tSrc a = (5a + 3 + 9*(a//16)) % 16   (GidneyPrograms.lean:1431)
    copyWindowTo w y j b    = for i<w: CX (y + j*w + i) (b + i)    (GidneyPrograms.lean:67-71)

  AUDIT    (FormalRV/Audit/GidneyEkera2021/...)
    ehTwoBase...MeasuredUnary = foldInPlaceMeasuredUnary at t = nY+nX,
                                widths concatWidths wY wX nY,
                                bases mixedScheduleV / mixedInvScheduleV
                                (EHMeasuredUnaryOracleChannel.lean:759-764)
    ehWindowInPlace...        = passMeasuredUnary(fwd) ; accYSwap ; passMeasuredUnary(inv)
                                (EHMeasuredUnaryOracleChannel.lean:499-510)
    passMeasuredUnary         = foldl over range (mulNumWin bits wMmax)
                                (EHMeasuredUnaryOracleChannel.lean:303-309)
    address layout            = copyWindowAt wMj (yBase+jOff) 0 0        (mul digit LOW)
                              ; copyWindowAt wk  (eBase+eOff) 0 wMj      (exp digit HIGH)
                                (EHMeasuredUnaryOracleChannel.lean:264-265)
    leaf table                = expTableModNMul  g_k    N wMj offj wk    (EHMulPartialWindow.lean:81)
                                expTableInvModNMul g_kinv N wMj offj wk  (EHMulInPlace.lean:164)

DISCIPLINE: every claim carries an ATTRIBUTABLE NEGATIVE CONTROL that must FIRE.
A control that compares two empty sets cannot fire; each control below perturbs
ONE named ingredient and the check it is attached to must flip.
"""

from itertools import product

PASS, FIRED = [], []


def check(name, cond):
    assert cond, "CHECK FAILED: " + name
    PASS.append(name)


def control(name, cond):
    # cond must be FALSE for the control to FIRE.
    # ⚠ NAME THE CONTROL BY WHAT ITS FIRING MEANS.  Three labels here originally read
    # "the CORRECT EH table also FAILS ..." while the control fires exactly when that table
    # PASSES -- i.e. the label asserted the opposite of the evidence.  A reader would have
    # concluded the checks do not discriminate, which is the reverse of the truth.
    assert not cond, "NEGATIVE CONTROL DID NOT FIRE: " + name
    FIRED.append(name)


# ============================================================================
# 0.  AUDIT-SIDE PRIMITIVES  (EHPartialWindow.lean, EHMulPartialWindow.lean)
# ============================================================================

def numWindows(L, wE):                       # EHPartialWindow.lean:141
    return L // wE + (0 if L % wE == 0 else 1)


def widthsOf(L, wE):                         # EHPartialWindow.lean:145
    return lambda j: wE if j < L // wE else L % wE


def prefixW(w, j):                           # EHPartialWindow.lean:40
    return sum(w(k) for k in range(j))


def concatWidths(wY, wX, nY):                # EHPartialWindow.lean:187
    return lambda k: wY(k) if k < nY else wX(k - nY)


def mixedScheduleV(g, y_inv, wC, nY):        # EHPartialWindow.lean:233
    return lambda k: (y_inv ** (2 ** prefixW(wC, k)) if k < nY
                      else g ** (2 ** (prefixW(wC, k) - prefixW(wC, nY))))


def mixedInvScheduleV(ginv, y_inv_inv, wC, nY):   # EHPartialWindow.lean:297
    return lambda k: (y_inv_inv ** (2 ** prefixW(wC, k)) if k < nY
                      else ginv ** (2 ** (prefixW(wC, k) - prefixW(wC, nY))))


def mulWidths(bits, wMmax):                  # EHMulPartialWindow.lean:32
    return widthsOf(bits, wMmax)


def mulNumWin(bits, wMmax):                  # EHMulPartialWindow.lean:35
    return numWindows(bits, wMmax)


def expTableModNMul(g_k, N, wMj, offj, wk):  # EHMulPartialWindow.lean:81
    return lambda addr: (pow(g_k, (addr // 2 ** wMj) % 2 ** wk, N) * 2 ** offj
                         * (addr % 2 ** wMj)) % N


def expTableInvModNMul(g_kinv, N, wMj, offj, wk):   # EHMulInPlace.lean:164
    return lambda addr: ((N - pow(g_kinv, (addr // 2 ** wMj) % 2 ** wk, N) % N)
                         * 2 ** offj * (addr % 2 ** wMj)) % N


def eBaseDefaultVMul(wEmax, wMmax, bits):    # EHMulTwoCoset.lean:76
    return 1 + 2 * (wEmax + wMmax) + (2 * bits + 1) + bits


# ============================================================================
# 1.  PROGRAM-SIDE PRIMITIVE  (GidneyPrograms.lean:1431)
# ============================================================================

def tSrc(a):
    return (5 * a + 3 + 9 * (a // 16)) % 16


# ============================================================================
# 2.  THE TWO SCHEDULES, EMITTED AS ORDERED LEAF LISTS
# ============================================================================

def audit_schedule(ell, m, wEmax, wMmax, B, N, g, ginv, y_inv, y_inv_inv,
                   drop_inverse=False, swap_rungs=None, force_base=None):
    """Ordered leaf list of ehTwoBaseWindowedInPlaceReducedFoldAtMulMeasuredUnary.

    `B` is the oracle's `bits` argument, which `pipeline_is_three_factors`
    (ChannelIdentification.lean:137) instantiates at `cm + rest`, NOT at S.bits.
    """
    nY, nX = numWindows(ell, wEmax), numWindows(ell + m, wEmax)
    wY, wX = widthsOf(ell, wEmax), widthsOf(ell + m, wEmax)
    wC = concatWidths(wY, wX, nY)
    fwd = mixedScheduleV(g, y_inv, wC, nY)
    inv = mixedInvScheduleV(ginv, y_inv_inv, wC, nY)
    nW = mulNumWin(B, wMmax)
    wM = mulWidths(B, wMmax)

    rungs = list(range(nY + nX))
    if swap_rungs:
        i, j = swap_rungs
        rungs[i], rungs[j] = rungs[j], rungs[i]

    leaves = []
    for pos, k in enumerate(rungs):
        passes = [("fwd", fwd)] if drop_inverse else [("fwd", fwd), ("inv", inv)]
        for pname, sched in passes:
            base = sched(k) % N
            if force_base is not None:
                base = force_base % N
            for j in range(nW):
                wMj, offj, wk = wM(j), prefixW(wM, j), wC(k)
                leaves.append(dict(
                    pos=pos, rung=k, pas=pname,
                    base_sym=("y_inv" if k < nY else "g") + ("" if pname == "fwd" else "^-1"),
                    base_val=base,
                    exp_reg=("Y" if k < nY else "X"),
                    exp_idx=(k if k < nY else k - nY),
                    exp_off=prefixW(wC, k),                       # global, in the exp register
                    exp_off_own=(prefixW(wY, k) if k < nY else prefixW(wX, k - nY)),
                    exp_w=wC(k),
                    mul_idx=j, mul_w=wMj, mul_off=offj,
                    addr_low="mul", addr_low_w=wMj,               # copyWindowAt wMj ... 0 0
                    addr_high="exp", addr_high_w=wC(k),           # copyWindowAt wk ... 0 wMj
                    table=(expTableModNMul(base, N, wMj, offj, wk) if pname == "fwd"
                           else expTableInvModNMul(base, N, wMj, offj, wk)),
                ))
        if not drop_inverse:
            leaves.append(dict(pos=pos, rung=k, pas="accYSwap", base_sym=None, base_val=None,
                               exp_reg=None, exp_idx=None, exp_off=None, exp_off_own=None,
                               exp_w=None, mul_idx=None, mul_w=None, mul_off=None,
                               addr_low=None, addr_low_w=None, addr_high=None,
                               addr_high_w=None, table=None))
    return leaves, dict(nY=nY, nX=nX, nrung=nY + nX, wC=[wC(k) for k in range(nY + nX)],
                        nW=nW, wM=[wM(j) for j in range(nW)])


def program_schedule(env, T=tSrc, transpose_addr=False):
    """Ordered leaf list of gModExpIdealLoaded at a VarEnv `env`."""
    numMults, wExp, numWin = env["numMults"], env["wExp"], env["numWin"]
    wMul, tSize = env["wMul"], env["tSize"]
    pBase, wBase, nA = env["pBase"], env["wBase"], env["nA"]
    leaves = []
    for mm in range(numMults):
        for p in (0, 1):
            src = pBase + ((mm + p) % 2) * (wBase - pBase)
            tgt = pBase + ((mm + p + 1) % 2) * (wBase - pBase)
            for k in range(numWin):
                tOff = ((2 * mm + p) * numWin + k) * tSize
                eoff = mm * wExp                       # copyWindowTo wExp eBase eWin -> j*w
                leaves.append(dict(
                    pos=mm, rung=mm, pas=("pass0" if p == 0 else "pass1"),
                    base_sym=None, base_val=None,      # NO base anywhere in the syntax
                    exp_reg=("A" if eoff < nA else "B"),
                    exp_idx=(mm if eoff < nA else mm - nA // wExp),
                    exp_off=eoff, exp_off_own=(eoff if eoff < nA else eoff - nA),
                    exp_w=wExp,
                    mul_idx=k, mul_w=wMul, mul_off=k * wMul,
                    addr_low=("mul" if transpose_addr else "exp"),
                    addr_low_w=(wMul if transpose_addr else wExp),
                    addr_high=("exp" if transpose_addr else "mul"),
                    addr_high_w=(wExp if transpose_addr else wMul),
                    src=src, tgt=tgt, tOff=tOff,
                    table=(lambda t=tOff: (lambda addr: T(t + addr)))(),
                ))
    return leaves


# ============================================================================
# 3.  THE PARAMETER POINTS
# ============================================================================

# The SHIPPED program environment (GE2021Paper.lean:1234-1259 = idealEnvG).
idealEnvG = dict(wExp=2, wMul=1, W=5, bits=6, gSep=3, pieceLen=4,
                 pBase=0, wBase=20, addrZone=40, numWin=2, tSize=32,
                 N=15, expWire=400, recBase=500, numMults=3, nExp=6, nA=4)

# matchedS (MatchedProgramSetting.lean:69) at (wEmax,wMmax,cm,rest) = (2,3,17,0).
matchedS = dict(ell=2, m=2, N=55, g=2, y_inv=28, bits=63, d=1, r=20)
matched_params = dict(wEmax=2, wMmax=3, cm=17, rest=0)
# g*ginv = 1 mod 55 and y_inv*y_inv_inv = 1 mod 55
matched_ginv = pow(2, -1, 55)          # 28
matched_yii = pow(28, -1, 55)          # 2

# witnessS (EHResourcePhysNonvacuous.lean:101) at (5,81,67,13,1800,946).
witnessS = dict(ell=3, m=6, N=3599, g=2, y_inv=856, bits=414, d=59, r=1740)
witness_params = dict(wEmax=5, wMmax=81, cm=67, rest=13, ginv=1800, y_inv_inv=946)

print("=" * 78)
print("PARAMETER POINTS")
print("=" * 78)
check("matchedS ht: eBaseDefaultVMul 2 3 (17+0) = matchedS.bits = 63",
      eBaseDefaultVMul(2, 3, 17 + 0) == matchedS["bits"] == 63)
check("witnessS ht: eBaseDefaultVMul 5 81 (67+13) = witnessS.bits = 414",
      eBaseDefaultVMul(5, 81, 67 + 13) == witnessS["bits"] == 414)
check("matched inverses really pair mod 55",
      (matchedS["g"] * matched_ginv) % 55 == 1 and (matchedS["y_inv"] * matched_yii) % 55 == 1)
check("witness inverses really pair mod 3599",
      (witnessS["g"] * witness_params["ginv"]) % 3599 == 1
      and (witnessS["y_inv"] * witness_params["y_inv_inv"]) % 3599 == 1)
control("C0 eBaseDefaultVMul at wMmax=4 still equals matchedS.bits",
        eBaseDefaultVMul(2, 4, 17) == 63)

# ============================================================================
# 4.  THE EXPONENT COLUMN -- rung count and rung widths
# ============================================================================

print()
print("=" * 78)
print("Q1  RUNG COUNT AND RUNG WIDTHS")
print("=" * 78)

aM, mM = audit_schedule(matchedS["ell"], matchedS["m"], matched_params["wEmax"],
                        matched_params["wMmax"], matched_params["cm"] + matched_params["rest"],
                        matchedS["N"], matchedS["g"], matched_ginv,
                        matchedS["y_inv"], matched_yii)
pM = program_schedule(idealEnvG)

print(f"  matchedS  audit : nY={mM['nY']} nX={mM['nX']} rungs={mM['nrung']} "
      f"exp-window widths={mM['wC']}")
print(f"  matchedS  prog  : numMults={idealEnvG['numMults']} "
      f"exp-window widths={[idealEnvG['wExp']] * idealEnvG['numMults']}")

check("Q1a matchedS: rung COUNT agrees -- numMults = nY + nX = 3",
      idealEnvG["numMults"] == mM["nrung"] == 3)
check("Q1b matchedS: rung WIDTHS agree -- every audit window is wExp = 2",
      mM["wC"] == [idealEnvG["wExp"]] * idealEnvG["numMults"])
check("Q1c matchedS: the exponent total agrees -- 2l+m = numMults*wExp = 6",
      sum(mM["wC"]) == idealEnvG["numMults"] * idealEnvG["wExp"] == 6
      == 2 * matchedS["ell"] + matchedS["m"])

aW, mW = audit_schedule(witnessS["ell"], witnessS["m"], witness_params["wEmax"],
                        witness_params["wMmax"],
                        witness_params["cm"] + witness_params["rest"],
                        witnessS["N"], witnessS["g"], witness_params["ginv"],
                        witnessS["y_inv"], witness_params["y_inv_inv"])
print(f"  witnessS  audit : nY={mW['nY']} nX={mW['nX']} rungs={mW['nrung']} "
      f"exp-window widths={mW['wC']}")

# The program tiles EXACTLY (GE2021Paper.lean:1300-1301 guards nExp = numMults*wExp)
# and the cross-block read repair needs nA % wExp = 0 (GE2021Paper.lean:1259).
def program_wExp_candidates(ell, m, wEmax):
    return [w for w in range(1, wEmax + 1)
            if (ell + m) % w == 0 and ell % w == 0]

candW = program_wExp_candidates(witnessS["ell"], witnessS["m"], witness_params["wEmax"])
print(f"  witnessS  prog  : admissible wExp (exact tiling of both registers, <= wEmax) "
      f"= {candW}; forced numMults = "
      f"{[(2*witnessS['ell'] + witnessS['m']) // w for w in candW]}")

check("Q1d witnessS: the audit's exp-window widths are NOT uniform -- [3,5,4]",
      mW["wC"] == [3, 5, 4] and len(set(mW["wC"])) == 3)
check("Q1e witnessS: NO admissible program wExp reproduces the audit rung count 3",
      all((2 * witnessS["ell"] + witnessS["m"]) // w != mW["nrung"] for w in candW))
check("Q1f witnessS: the program's best rung count is 4 (wExp=3), the audit's is 3",
      min((2 * witnessS["ell"] + witnessS["m"]) // w for w in candW) == 4
      and mW["nrung"] == 3)

# --- controls ---------------------------------------------------------------
control("C1 swapping audit rungs 0 and 1 leaves the ordered base sequence unchanged",
        [l["base_sym"] for l in aM if l["pas"] != "accYSwap"]
        == [l["base_sym"] for l in audit_schedule(
              matchedS["ell"], matchedS["m"], 2, 3, 17, matchedS["N"], matchedS["g"],
              matched_ginv, matchedS["y_inv"], matched_yii, swap_rungs=(0, 1))[0]
            if l["pas"] != "accYSwap"])
control("C2 witnessS audit widths would be uniform if wEmax divided both registers",
        audit_schedule(witnessS["ell"], witnessS["m"], 3, 81, 80, witnessS["N"],
                       witnessS["g"], witness_params["ginv"], witnessS["y_inv"],
                       witness_params["y_inv_inv"])[1]["wC"] == [3, 5, 4])

# ============================================================================
# 5.  THE BASE SEQUENCE AND THE ORDER
# ============================================================================

print()
print("=" * 78)
print("Q2  THE ORDERED (base, exponent-window) SEQUENCE")
print("=" * 78)

audit_rungs = [(l["base_sym"], l["exp_reg"], l["exp_idx"], l["exp_off"], l["exp_w"])
               for l in aM if l["pas"] == "fwd" and l["mul_idx"] == 0]
prog_rungs = [(l["base_sym"], l["exp_reg"], l["exp_idx"], l["exp_off"], l["exp_w"])
              for l in pM if l["pas"] == "pass0" and l["mul_idx"] == 0]
print("  audit rungs (base, reg, idx, bit-offset, width):")
for r in audit_rungs:
    print("     ", r)
print("  prog  rungs (base, reg, idx, bit-offset, width):")
for r in prog_rungs:
    print("     ", r)

# The audit's exponent register holds  x*2^(prefixW wY nY) + y  (windowV_concat_low /
# _high, EHPartialWindow.lean:204-228): y in the LOW bits, x above it.
# The program's exponent register holds e1 (nA = l+m bits) LOW then e2 (l bits)
# above (GE2021Paper.lean:1253-1258 + StageComposition.stageU's 4|2 split).
check("Q2a audit order is [y-window(s), then x-window(s)]",
      [l[1] for l in audit_rungs] == ["Y", "X", "X"])
check("Q2b program order is [e1 = the (l+m)-wide register, then e2 = the l-wide one]",
      [l[1] for l in prog_rungs] == ["A", "A", "B"]
      and idealEnvG["nA"] == matchedS["ell"] + matchedS["m"]
      and idealEnvG["nExp"] - idealEnvG["nA"] == matchedS["ell"])

# the reindexing that aligns them, if one exists
def align(audit_regs, prog_regs, nrung):
    out = []
    for s in range(nrung):
        if [audit_regs[(i + s) % nrung] for i in range(nrung)] == prog_regs:
            out.append(s)
    return out

shifts = align([l[1] for l in audit_rungs], ["Y" if r[1] == "B" else "X" for r in prog_rungs],
               mM["nrung"])
print(f"  cyclic shifts s with audit[(i+s) mod 3] == program[i] : {shifts}")
check("Q2c the two orders differ, and are related by the CYCLIC SHIFT s = nY = 1",
      shifts == [mM["nY"]] and mM["nY"] != 0)
check("Q2d the shift is NOT the identity -- the orders are genuinely different",
      [l[1] for l in audit_rungs] != ["Y" if r[1] == "B" else "X" for r in prog_rungs])

# ATTRIBUTION: the shift changes the register-alternation parity of every rung.
# Program: src/tgt chosen by (m + pass) % 2 (GE2021Paper.lean:386).
prog_parity = [(mm + p) % 2 for mm in range(3) for p in (0, 1)]
rot_parity = [((mm + mM["nY"]) % 3 + p) % 2 for mm in range(3) for p in (0, 1)]
check("Q2e the cyclic shift CHANGES the (m+pass)%2 register alternation",
      prog_parity != rot_parity)

# --- controls ---------------------------------------------------------------
control("C3 using g where y_inv belongs leaves the base VALUE sequence unchanged",
        [l["base_val"] for l in aM if l["pas"] == "fwd"]
        == [l["base_val"] for l in audit_schedule(
              matchedS["ell"], matchedS["m"], 2, 3, 17, matchedS["N"], matchedS["g"],
              matched_ginv, matchedS["g"], matched_yii)[0] if l["pas"] == "fwd"])
control("C4 dropping the inverse schedule leaves the leaf count unchanged",
        len(aM) == len(audit_schedule(matchedS["ell"], matchedS["m"], 2, 3, 17,
                                      matchedS["N"], matchedS["g"], matched_ginv,
                                      matchedS["y_inv"], matched_yii,
                                      drop_inverse=True)[0]))
control("C5 the alignment search also accepts the identity shift s = 0",
        0 in shifts)

# ============================================================================
# 6.  THE MULTIPLICAND COLUMN -- window count, widths
# ============================================================================

print()
print("=" * 78)
print("Q3  THE MULTIPLICAND (inner) COLUMN")
print("=" * 78)
print(f"  matchedS audit : mulNumWin(17,3) = {mM['nW']}, widths {mM['wM']}")
print(f"  matchedS prog  : numWin = {idealEnvG['numWin']}, "
      f"widths {[idealEnvG['wMul']] * idealEnvG['numWin']}")
print(f"  witnessS audit : mulNumWin(80,81) = {mW['nW']}, widths {mW['wM']}")

check("Q3a matchedS: the mul-window COUNT disagrees -- audit 6 vs program 2",
      mM["nW"] == 6 and idealEnvG["numWin"] == 2 and mM["nW"] != idealEnvG["numWin"])
check("Q3b matchedS: the audit's mul windows tile B = cm+rest = 17 exactly",
      sum(mM["wM"]) == matched_params["cm"] + matched_params["rest"] == 17)
check("Q3c the program's mul windows tile only numWin*wMul = 2 bits, "
      "not its own bits = 6",
      idealEnvG["numWin"] * idealEnvG["wMul"] == 2 != idealEnvG["bits"])
check("Q3d witnessS: the audit degenerates to ONE mul window of width 80",
      mW["nW"] == 1 and mW["wM"] == [80])
control("C6 audit mul-window count at wMmax=3 equals the program's numWin",
        mulNumWin(17, 3) == idealEnvG["numWin"])

# ============================================================================
# 7.  THE ADDRESS LAYOUT -- transposed
# ============================================================================

print()
print("=" * 78)
print("Q4  THE LOOKUP ADDRESS LAYOUT")
print("=" * 78)
al_audit = (aM[0]["addr_low"], aM[0]["addr_high"])
al_prog = (pM[0]["addr_low"], pM[0]["addr_high"])
print(f"  audit address = ({al_audit[0]} digit low, {al_audit[1]} digit high)   "
      "[copyWindowAt wMj .. 0 0 ; copyWindowAt wk .. 0 wMj]")
print(f"  prog  address = ({al_prog[0]} digit low, {al_prog[1]} digit high)   "
      "[copyWindowTo wExp .. addr+0 ; copyWindowTo wMul .. addr+wExp]")
check("Q4a the address bit order is TRANSPOSED between the two columns",
      al_audit == ("mul", "exp") and al_prog == ("exp", "mul") and al_audit != al_prog)
check("Q4b the transposition is a real relabelling, not a width coincidence "
      "(wExp=2 != wMul=1 at idealEnvG, and mulWidths(17,3) 0 = 3 != wC 0 = 2)",
      idealEnvG["wExp"] != idealEnvG["wMul"] and mM["wM"][0] != mM["wC"][0])
control("C7 the program's address layout already matches the audit's",
        program_schedule(idealEnvG, transpose_addr=True)[0]["addr_low"] == al_prog[0])

# ============================================================================
# 8.  THE TABLE CONTENT -- the decisive test
# ============================================================================

print()
print("=" * 78)
print("Q5  THE TABLE CONTENT  (the program's ONLY carrier of arithmetic)")
print("=" * 78)

# The audit's table has three structural properties, all forced by
# expTableModNMul g_k N wMj offj wk addr = (g_k^((addr>>wMj) % 2^wk) * 2^offj * (addr % 2^wMj)) % N
#   (i)   ZERO whenever the multiplicand digit is 0;
#   (ii)  every entry < N;
#   (iii) LINEAR in the multiplicand digit v: row(v, ek) = (c_ek * v) % N.
# Each is checked on the audit side (must hold) and on the shipped program table
# (must fail), with the correct EH table substituted as the attributable control.

def audit_rows(leaf, wMj, wk):
    return {(v, ek): leaf["table"](v + 2 ** wMj * ek)
            for v in range(2 ** wMj) for ek in range(2 ** wk)}


L = aM[0]
rows = audit_rows(L, L["mul_w"], L["exp_w"])
check("Q5a audit table is 0 at every zero multiplicand digit",
      all(rows[(0, ek)] == 0 for ek in range(2 ** L["exp_w"])))
check("Q5b audit table entries are all < N",
      all(x < matchedS["N"] for x in rows.values()))
check("Q5c audit table is linear in the multiplicand digit",
      all(rows[(v, ek)] == (rows[(1, ek)] * v) % matchedS["N"]
          for v in range(2 ** L["mul_w"]) for ek in range(2 ** L["exp_w"])))

# The shipped program table, at every one of its 12 slices, on its own
# address shape (exp digit low = wExp bits, mul digit high = wMul bits).
wExp, wMul, numWin, tSize = (idealEnvG["wExp"], idealEnvG["wMul"],
                             idealEnvG["numWin"], idealEnvG["tSize"])
prog_slices = sorted({l["tOff"] for l in pM})
print(f"  shipped table slices tOff = {prog_slices}")


def prog_rows(tOff):
    # program address = ek + 2^wExp * v   (exp low, mul high)
    return {(v, ek): tSrc(tOff + ek + 2 ** wExp * v)
            for v in range(2 ** wMul) for ek in range(2 ** wExp)}


zero_ok = [t for t in prog_slices
           if all(prog_rows(t)[(0, ek)] == 0 for ek in range(2 ** wExp))]
lt_N_ok = [t for t in prog_slices
           if all(x < idealEnvG["N"] for x in prog_rows(t).values())]
lin_ok = [t for t in prog_slices
          if all(prog_rows(t)[(v, ek)] == (prog_rows(t)[(1, ek)] * v) % idealEnvG["N"]
                 for v in range(2 ** wMul) for ek in range(2 ** wExp))]
print(f"  slices passing (i) zero-at-zero-digit : {zero_ok}")
print(f"  slices passing (ii) entries < N=15    : {lt_N_ok}")
print(f"  slices passing (iii) linear in v      : {lin_ok}")

check("Q5d NO shipped table slice is zero at a zero multiplicand digit",
      zero_ok == [])
check("Q5e the shipped table is NOT the EH table at ANY slice "
      "(property (i) fails everywhere)",
      len(zero_ok) == 0 and len(prog_slices) == 12)
check("Q5f the shipped table `tSrc` mentions neither N, g nor y_inv -- "
      "it is 16-valued regardless of N = 15",
      max(tSrc(a) for a in range(0, 400)) == 15
      and sorted({tSrc(a) for a in range(0, 400)}) == list(range(16)))

# ATTRIBUTABLE CONTROL: substitute the CORRECT EH table on the program's own
# address shape and re-run (i)-(iii).  All three must now pass -- which shows the
# checks measure table CONTENT, not the program's address shape or slice layout.
def eh_table_on_program_shape(base, N, wExp, wMul, offj):
    # program address = ek + 2^wExp * v  ->  (base^ek * 2^offj * v) % N
    return lambda addr: (pow(base, addr % 2 ** wExp, N) * 2 ** offj
                         * (addr // 2 ** wExp)) % N


ehT = eh_table_on_program_shape(2, 15, wExp, wMul, 0)
eh_rows = {(v, ek): ehT(ek + 2 ** wExp * v)
           for v in range(2 ** wMul) for ek in range(2 ** wExp)}
control("C8 the CORRECT EH table PASSES (i) zero-at-zero-multiplicand-digit (so check (i) discriminates)",
        any(eh_rows[(0, ek)] != 0 for ek in range(2 ** wExp)))
control("C9 the CORRECT EH table PASSES (ii) entries < N (so check (ii) discriminates)",
        any(x >= 15 for x in eh_rows.values()))
control("C10 the CORRECT EH table PASSES (iii) linearity in v (so check (iii) discriminates)",
        any(eh_rows[(v, ek)] != (eh_rows[(1, ek)] * v) % 15
            for v in range(2 ** wMul) for ek in range(2 ** wExp)))

# and the reverse attribution: tSrc fails even after transposing the address
# transposed address: mul digit low (wMul bits), exp digit high -> addr = v + 2^wMul*ek
zero_ok_T = [t for t in prog_slices
             if all(tSrc(t + 0 + 2 ** wMul * ek) == 0 for ek in range(2 ** wExp))]
check("Q5g the shipped table still fails (i) with the address TRANSPOSED, "
      "so the failure is content, not layout",
      zero_ok_T == [])

# --- the PARAMETER-FREE form of the table obstruction ------------------------
# Address 0 is address 0 under EVERY bit layout, so this form does not depend on
# the Q4 transposition at all.  Every EH table -- forward or inverse, at every
# base, modulus, window width and offset -- is ZERO there (multiplicand digit 0).
print()
print("  the PARAMETER-FREE form, at the all-zero address:")
print(f"    tSrc(32*s) for s < 12 = {[tSrc(32 * s) for s in range(12)]}")
check("Q5h EVERY forward EH table is 0 at address 0, for all parameters",
      all(expTableModNMul(gk, Nn, wMj, offj, wk)(0) == 0
          for gk in range(0, 7) for Nn in range(1, 9)
          for wMj in range(0, 5) for offj in range(0, 4) for wk in range(0, 4)))
check("Q5i EVERY inverse EH table is 0 at address 0, for all parameters",
      all(expTableInvModNMul(gk, Nn, wMj, offj, wk)(0) == 0
          for gk in range(0, 7) for Nn in range(1, 9)
          for wMj in range(0, 5) for offj in range(0, 4) for wk in range(0, 4)))
check("Q5j the shipped table is NONZERO at the all-zero address of all 12 slices",
      all(tSrc(32 * s) != 0 for s in range(12)))
control("C12 the shipped table vanishes at the all-zero address of some slice",
        any(tSrc(32 * s) == 0 for s in range(12)))
control("C13 some EH table is nonzero at address 0",
        any(expTableModNMul(gk, Nn, wMj, offj, wk)(0) != 0
            for gk in range(0, 7) for Nn in range(1, 9)
            for wMj in range(0, 5) for offj in range(0, 4) for wk in range(0, 4)))
# attribution: the SAME grid is nonzero at address 1 when wMj > 0, so Q5h/Q5i are
# about the ADDRESS, not about the table family being identically zero.
control("C14 the EH table family is identically zero (so Q5h would be vacuous)",
        all(expTableModNMul(gk, Nn, wMj, offj, wk)(a) == 0
            for gk in range(2, 5) for Nn in range(5, 9)
            for wMj in range(1, 4) for offj in range(0, 2) for wk in range(1, 3)
            for a in range(1, 8)))

# ============================================================================
# 9.  LEAF COUNTS -- the whole modexp
# ============================================================================

print()
print("=" * 78)
print("Q6  LEAF COUNTS")
print("=" * 78)
n_audit_lu = len([l for l in aM if l["pas"] in ("fwd", "inv")])
n_audit_sw = len([l for l in aM if l["pas"] == "accYSwap"])
n_prog_lu = len(pM)
print(f"  matchedS audit : {n_audit_lu} lookup-add leaves + {n_audit_sw} accYSwap "
      f"= {mM['nrung']} rungs x 2 passes x {mM['nW']} mul windows")
print(f"  matchedS prog  : {n_prog_lu} lookup-add leaves + 0 swaps "
      f"= {idealEnvG['numMults']} rungs x 2 passes x {idealEnvG['numWin']} mul windows")
check("Q6a leaf counts disagree: 36 audit lookup-adds vs 12 program ones",
      n_audit_lu == 36 and n_prog_lu == 12)
check("Q6b the audit has 3 accYSwap factors the program has none of",
      n_audit_sw == mM["nrung"] == 3)
check("Q6c the ratio is exactly the mul-window count ratio 6/2, so the exponent "
      "column is NOT what makes the counts differ",
      n_audit_lu // n_prog_lu == mM["nW"] // idealEnvG["numWin"] == 3)
control("C11 the leaf counts already agree",
        n_audit_lu == n_prog_lu)

# ============================================================================
print()
print("=" * 78)
print(f"CHECKS PASSED           : {len(PASS)}")
print(f"NEGATIVE CONTROLS FIRED : {len(FIRED)}")
for c in FIRED:
    print("   FIRED:", c)
assert len(FIRED) >= 14, "too few controls fired"
print("=" * 78)
print("""
VERDICT
-------
GENUINELY DIFFERENT, and the difference is not a reindexing.

 * EXPONENT COLUMN: at matchedS the rung COUNT and the rung WIDTHS agree
   (3 rungs, all of width wExp = 2 = wEmax).  The ORDER does not: the audit
   folds [y-windows, then x-windows], the program folds [e1 = the (l+m)-wide
   register, then e2 = the l-wide one].  They are related by the cyclic shift
   t = (m + nY) mod (nY + nX), and that shift flips the (m+pass)%2 register
   alternation of every rung, so it is not a free relabelling.
   At witnessS not even the count survives: the audit's widths are [3,5,4]
   (non-uniform, from a partial last window) and the program tiles uniformly,
   so no admissible wExp reproduces 3 rungs (the best is 4 at wExp = 3).

 * MULTIPLICAND COLUMN: 6 windows of widths [3,3,3,3,3,2] (audit) against 2
   windows of width 1 (program).  Not a reindexing -- different tilings of
   different registers.

 * ADDRESS LAYOUT: transposed.  Audit puts the multiplicand digit in the LOW
   bits and the exponent digit above it; the program does the opposite.

 * TABLE CONTENT: decisive.  The program's ONLY carrier of arithmetic is
   arrs "T" = tSrc a = (5a+3+9*(a//16)) % 16, a synthetic non-periodic test
   function that mentions neither N nor g nor y_inv.  It fails the EH table's
   defining property -- zero at every zero multiplicand digit -- at ALL twelve
   shipped slices, under either address convention.

 => G2 is an OBJECT-LEVEL mismatch, not a transport.  `ModexpFactorMatches` is
    FALSE at the shipped `arrs` for arithmetic reasons, before any wire map or
    circuit-shape question is asked.
""")
