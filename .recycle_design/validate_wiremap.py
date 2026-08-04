#!/usr/bin/env python3
"""
validate_wiremap.py  --  GAP G1: the WIRE MAP between
  (A) the PROGRAM's absolute wire layout, read out of `idealEnvG` / `idealPhysEnvG`
      (FormalRV/Shor/Program/GE2021Paper.lean:1234-1259,
       FormalRV/Shor/ProgramAdapters/GE2021/Seam/MatchedEnvLayout.lean:104-110), and
  (B) the AUDIT column's packed pipeline footprint
      (`eBaseDefaultVMul` / `expTopIdxVMul`, EHMulTwoCoset.lean:72-80;
       `fullDimM`, MeasuredOracleTarget.lean:151-155).

The live hypothesis under test is ChannelIdentification.lean:554
      hfit : off + 400 = eBaseDefaultVMul wEmax wMmax bits

DISCIPLINE: every check carries an ATTRIBUTABLE NEGATIVE CONTROL that must FIRE.
A run where nothing fires is a bug in this script, not evidence.
"""

from itertools import product

PASS, FIRED = [], []
def check(name, cond):
    assert cond, "CHECK FAILED: " + name
    PASS.append(name)
def control(name, cond):
    # cond must be FALSE for the control to FIRE (i.e. the perturbation broke the check)
    assert not cond, "NEGATIVE CONTROL DID NOT FIRE: " + name
    FIRED.append(name)

# ----------------------------------------------------------------------------
# 0.  The two layouts, transcribed.
# ----------------------------------------------------------------------------

def eBaseDefaultVMul(wEmax, wMmax, bits):          # EHMulTwoCoset.lean:76
    return 1 + 2*(wEmax + wMmax) + (2*bits + 1) + bits

def expTopIdxVMul(wEmax, wMmax, bits, Le):         # EHMulTwoCoset.lean:72
    return 1 + 2*(wEmax + wMmax) + (2*bits + 1) + bits + Le

def totalTC(bits, restDim):                        # EHMulTwoCosetPrep.lean:45
    return (1 + (bits + (bits + restDim))) + 2*bits

def numWindows(L, wE):                             # EHPartialWindow.lean:141
    return L // wE + (0 if L % wE == 0 else 1)

def widthsOf(L, wE):                               # EHPartialWindow.lean:145
    return lambda j: wE if j < L // wE else L % wE

def prefixW(w, j):                                 # EHPartialWindow.lean:40
    return sum(w(k) for k in range(j))

def fullDimM(bits_pipe, wEmax, wMmax, ell, m):     # MeasuredOracleTarget.lean:151
    Le = (prefixW(widthsOf(ell, wEmax), numWindows(ell, wEmax))
          + prefixW(widthsOf(ell + m, wEmax), numWindows(ell + m, wEmax)))
    return expTopIdxVMul(wEmax, wMmax, bits_pipe, Le) + 2*bits_pipe

def cosetRegisterWidth(bits, gSep, pieceLen):      # MatchedEnvArithmetic.lean:131
    return (bits // gSep + (0 if bits % gSep == 0 else 1)) * (2*pieceLen + 1)

def addrWindowStride(wExp, wMul):                  # MatchedEnvLayout.lean:60
    s = wExp + wMul
    return 2*s + 2**(s // 2) + 2**(s - s // 2)

def addrZoneWidth(numWin, wExp, wMul):             # MatchedEnvLayout.lean:64
    return numWin * addrWindowStride(wExp, wMul)

# ---- the two named program environments -------------------------------------

idealEnvG = dict(w=3, wExp=2, wMul=3-2, W=5, bits=6, gSep=3, pieceLen=4,   # wMul=1
                 pBase=0, wBase=20, addrZone=40, qStart=0, numWin=2, tSize=32,
                 cb=0, ctrl=900, cm=2, N=15, kOff=7,
                 regBase=300, accBase=320, addBase=340,
                 expWire=400, recBase=500, numMults=3, nExp=6, nA=4)

idealPhysEnvG = dict(w=3, wExp=2, wMul=3, W=5, bits=63, gSep=3, pieceLen=4,
                     pBase=0, wBase=200, addrZone=400, qStart=0, numWin=21, tSize=32,
                     cb=0, ctrl=1400, cm=17, N=55, kOff=7,
                     regBase=900, accBase=1000, addBase=1100,
                     expWire=1200, recBase=1300, numMults=3, nExp=6, nA=4)

# ---- the two named EH settings ----------------------------------------------
#   matchedS  : MatchedProgramSetting.lean:69   (ell=2, m=2, N=55,   bits=63)
#   witnessS  : EHResourcePhysNonvacuous.lean:101 (ell=3, m=6, N=3599, bits=414)
matchedS = dict(name="matchedS", ell=2, m=2, N=55,   bits=63)
witnessS = dict(name="witnessS", ell=3, m=6, N=3599, bits=414)

# ----------------------------------------------------------------------------
# 1.  Sanity: reproduce numbers the Lean files already state as theorems.
# ----------------------------------------------------------------------------
check("cosetRegisterWidth 6 3 4 = 18",  cosetRegisterWidth(6, 3, 4) == 18)
check("cosetRegisterWidth 63 3 4 = 189", cosetRegisterWidth(63, 3, 4) == 189)
check("addrWindowStride 2 1 = 12",       addrWindowStride(2, 1) == 12)
check("addrWindowStride 2 3 = 22",       addrWindowStride(2, 3) == 22)
check("addrZoneWidth 2 2 1 = 24",        addrZoneWidth(2, 2, 1) == 24)
check("addrZoneWidth 21 2 3 = 462",      addrZoneWidth(21, 2, 3) == 462)
check("width floor eBaseDefaultVMul 1 1 1 = 9", eBaseDefaultVMul(1, 1, 1) == 9)
# SeamInstanceImpossibility's own witness: matchedS_hbits at (2,3,17,0)
check("eBaseDefaultVMul 2 3 17 = matchedS.bits = 63",
      eBaseDefaultVMul(2, 3, 17) == matchedS["bits"] == 63)
# expTopIdxVMul_eq
check("expTopIdxVMul = eBaseDefaultVMul + Le",
      all(expTopIdxVMul(a, b, c, L) == eBaseDefaultVMul(a, b, c) + L
          for a, b, c, L in product(range(1, 5), range(1, 5), range(1, 9), range(0, 9))))
# hA / hB : the exponent register is exactly 2*ell + m wires
for S in (matchedS, witnessS):
    for wE in range(1, 6):
        Le = (prefixW(widthsOf(S["ell"], wE), numWindows(S["ell"], wE))
              + prefixW(widthsOf(S["ell"] + S["m"], wE), numWindows(S["ell"] + S["m"], wE)))
        check(f"Le = 2l+m at {S['name']}, wEmax={wE}", Le == 2*S["ell"] + S["m"])

# NEGATIVE CONTROL 1 -- perturb eBaseDefaultVMul's leading constant.
def eBad(wEmax, wMmax, bits):
    return 2 + 2*(wEmax + wMmax) + (2*bits + 1) + bits      # 1 -> 2
control("C1 perturbed eBaseDefaultVMul still hits matchedS.bits",
        eBad(2, 3, 17) == 63)

# ----------------------------------------------------------------------------
# 2.  THE PROGRAM LAYOUT -- bands, disjointness, top wire, live-wire count.
# ----------------------------------------------------------------------------

def program_bands(V):
    """(name, base, width, quantum?) in increasing base order."""
    cw  = cosetRegisterWidth(V["bits"], V["gSep"], V["pieceLen"])
    az  = addrZoneWidth(V["numWin"], V["wExp"], V["wMul"])
    Le  = V["numMults"] * V["wExp"]
    return [("pBase",    V["pBase"],    cw,        True),
            ("wBase",    V["wBase"],    cw,        True),
            ("addrZone", V["addrZone"], az,        True),
            ("regBase",  V["regBase"],  V["bits"], True),   # dead: never read by the program
            ("accBase",  V["accBase"],  V["bits"], True),
            ("addBase",  V["addBase"],  V["bits"], True),
            ("expWire",  V["expWire"],  Le,        True),
            ("recBase",  V["recBase"],  Le,        False),  # CLASSICAL record slots
            ("ctrl",     V["ctrl"],     1,         True)]

def bands_disjoint(bands):
    for (n1, b1, w1, _), (n2, b2, w2, _) in zip(bands, bands[1:]):
        if b1 + w1 > b2:
            return False, (n1, n2)
    return True, None

for tag, V in (("idealEnvG", idealEnvG), ("idealPhysEnvG", idealPhysEnvG)):
    ok, bad = bands_disjoint(program_bands(V))
    check(f"program bands are pairwise disjoint at {tag}", ok)

PB_shipped = program_bands(idealEnvG)
PB_matched = program_bands(idealPhysEnvG)
top_shipped = max(b + w for _, b, w, _ in PB_shipped)          # 901
top_matched = max(b + w for _, b, w, _ in PB_matched)          # 1401
live_shipped = sum(w for _, _, w, q in PB_shipped if q)
live_matched = sum(w for _, _, w, q in PB_matched if q)
check("shipped program top wire index+1 = 901", top_shipped == 901)
check("matched program top wire index+1 = 1401", top_matched == 1401)
check("shipped live quantum wires = 85", live_shipped == 85)
check("matched live quantum wires = 1036", live_matched == 1036)
print(f"  program @ idealEnvG     : top={top_shipped:5d}  live={live_shipped:5d}")
print(f"  program @ idealPhysEnvG : top={top_matched:5d}  live={live_matched:5d}")

# NEGATIVE CONTROL 2 -- move wBase down so the two coset registers overlap.
bad = dict(idealPhysEnvG); bad["wBase"] = 100
ok, _ = bands_disjoint(program_bands(bad))
control("C2 overlapping wBase still passes disjointness", ok)

# ----------------------------------------------------------------------------
# 3.  THE PIPELINE LAYOUT -- bands, and that they PARTITION [0, fullDimM).
# ----------------------------------------------------------------------------

def pipeline_bands(wEmax, wMmax, B, Le):
    a0 = 0                                   # ctrl
    a1 = 1                                   # address + AND zone
    a2 = 1 + 2*(wEmax + wMmax)               # Cuccaro adder block (acc | addend | carry)
    a3 = a2 + (2*B + 1)                      # y register (the multiplicand)
    a4 = a3 + B                              # exponent register  == eBaseDefaultVMul
    a5 = a4 + Le                             # prep scratch       == expTopIdxVMul
    return [("ctrl",    a0, 1),
            ("addr",    a1, 2*(wEmax + wMmax)),
            ("adder",   a2, 2*B + 1),
            ("y",       a3, B),
            ("exp",     a4, Le),
            ("scratch", a5, 2*B)]

for wEmax, wMmax, B, Le in product(range(1, 4), range(1, 4), range(1, 20), range(0, 13)):
    bands = pipeline_bands(wEmax, wMmax, B, Le)
    dim = fullDimM(B, wEmax, wMmax, 2, 2) if Le == 6 else None
    # contiguity
    check_ok = all(bands[i][1] + bands[i][2] == bands[i+1][1] for i in range(len(bands)-1))
    assert check_ok
    assert bands[4][1] == eBaseDefaultVMul(wEmax, wMmax, B)
    assert bands[5][1] == expTopIdxVMul(wEmax, wMmax, B, Le)
    assert bands[5][1] + bands[5][2] == expTopIdxVMul(wEmax, wMmax, B, Le) + 2*B
check("pipeline bands tile [0, fullDim) contiguously; exp band base = eBaseDefaultVMul", True)

# NEGATIVE CONTROL 3 -- drop the Cuccaro carry wire; the exp band base must move.
def pipe_bad_exp_base(wEmax, wMmax, B):
    return 1 + 2*(wEmax + wMmax) + (2*B) + B     # carry wire removed
control("C3 carry-free adder still lands the exp band on eBaseDefaultVMul",
        pipe_bad_exp_base(2, 3, 17) == eBaseDefaultVMul(2, 3, 17))

# ----------------------------------------------------------------------------
# 4.  ***THE HYPOTHESIS***  off + expWire = eBaseDefaultVMul wEmax wMmax B
#     `params : EHMulConcreteSideConditions` carries the field
#         ht : eBaseDefaultVMul wEmax wMmax (cm + rest) = S.bits
#     (EHMulConcreteCapstone.lean:88)  ==>  the hypothesis is EXACTLY
#         off + expWire = S.bits.
# ----------------------------------------------------------------------------

def fit_solutions(S, expWire, Bmax=4000, wmax=60):
    """All (wEmax, wMmax, B, off) with wEmax,wMmax >= 1 (params.hwEmax/hwMmax),
       eBaseDefaultVMul wEmax wMmax B = S.bits, and off = S.bits - expWire >= 0."""
    sols = []
    if S["bits"] < expWire:
        return sols
    off = S["bits"] - expWire
    for wEmax in range(1, wmax):
        for wMmax in range(1, wmax):
            num = S["bits"] - 2 - 2*(wEmax + wMmax)
            if num >= 0 and num % 3 == 0:
                B = num // 3
                if 1 <= B <= Bmax:
                    assert eBaseDefaultVMul(wEmax, wMmax, B) == S["bits"]
                    sols.append((wEmax, wMmax, B, off))
    return sols

print("\n  --- the fit condition  off + expWire = eBaseDefaultVMul (== S.bits under params.ht) ---")
for S in (matchedS, witnessS):
    for tag, V in (("idealEnvG", idealEnvG), ("idealPhysEnvG", idealPhysEnvG)):
        sols = fit_solutions(S, V["expWire"])
        print(f"    S={S['name']:9s} bits={S['bits']:4d}  env={tag:14s} "
              f"expWire={V['expWire']:5d}  ->  {len(sols):3d} solutions")

# (a) UNSATISFIABLE at matchedS, at BOTH envs -- S.bits = 63 < 400 <= expWire.
check("fit UNSAT at matchedS / idealEnvG",     fit_solutions(matchedS, idealEnvG["expWire"]) == [])
check("fit UNSAT at matchedS / idealPhysEnvG", fit_solutions(matchedS, idealPhysEnvG["expWire"]) == [])
check("fit UNSAT at witnessS / idealPhysEnvG", fit_solutions(witnessS, idealPhysEnvG["expWire"]) == [])
# (b) SATISFIABLE at witnessS / idealEnvG, and the off is forced.
W = fit_solutions(witnessS, idealEnvG["expWire"])
check("fit SAT at witnessS / idealEnvG", len(W) > 0)
check("every witnessS solution has off = 14", all(o == 14 for *_, o in W))
check("(1,1,136,14) is a witnessS solution", (1, 1, 136, 14) in W)
check("eBaseDefaultVMul 1 1 136 = 414", eBaseDefaultVMul(1, 1, 136) == 414)
check("14 + 400 = 414", 14 + 400 == 414)
print(f"    witnessS/idealEnvG solutions (wEmax,wMmax,B,off): {W[:6]}{' ...' if len(W)>6 else ''}")

# NEGATIVE CONTROL 4 -- drop params.ht (let S.bits float free).  The
# "UNSAT at matchedS" verdict must EVAPORATE: without ht, off+400 = eBase is
# solvable for plenty of (wEmax,wMmax,B) at ANY setting.
free = [(a, b, B) for a in range(1, 8) for b in range(1, 8) for B in range(1, 400)
        if eBaseDefaultVMul(a, b, B) == 400]
control("C4 without params.ht the fit is still unsatisfiable at expWire=400", len(free) == 0)
print(f"    (control C4: {len(free)} ht-free solutions of eBaseDefaultVMul=400, e.g. {free[:3]})")

# NEGATIVE CONTROL 5 -- inflate matchedS.bits to 414; UNSAT must become SAT.
matchedS_infl = dict(matchedS); matchedS_infl["bits"] = 414
control("C5 inflating matchedS.bits to 414 leaves the fit unsatisfiable",
        fit_solutions(matchedS_infl, idealEnvG["expWire"]) == [])

# ----------------------------------------------------------------------------
# 5.  THE JOINT CONSTRAINT: the program must also FIT inside `fullDimM`.
#     `toBaseCom ... dim ... off` names wire `off + ctrl`; `uc_eval` is the ZERO
#     matrix on an ill-typed leaf, so the lowering is degenerate unless
#         off + (top wire index) < fullDimM.
# ----------------------------------------------------------------------------

def joint(S, V):
    out = []
    for (wEmax, wMmax, B, off) in fit_solutions(S, V["expWire"]):
        dim = fullDimM(B, wEmax, wMmax, S["ell"], S["m"])
        top = max(b + w for _, b, w, _ in program_bands(V))   # = highest index + 1
        out.append((wEmax, wMmax, B, off, dim, off + top, off + top <= dim))
    return out

print("\n  --- joint: exponent fit AND the program's top wire inside fullDimM ---")
J = joint(witnessS, idealEnvG)
best = max(J, key=lambda t: t[4]) if J else None
check("witnessS/idealEnvG: fit is satisfiable", len(J) > 0)
check("witnessS/idealEnvG: NO solution also fits the program in fullDimM",
      all(not t[6] for t in J))
print(f"    witnessS/idealEnvG: {len(J)} fits; max fullDimM = {best[4]} "
      f"vs required off+top = {best[5]}  -> program does NOT fit")
check("max fullDimM at witnessS/idealEnvG is 698", best[4] == 698)
check("required off+top at witnessS/idealEnvG is 915", best[5] == 915)

# The closed-form ceiling.  params.ht + hwEmax + hwMmax give
#     3*B = S.bits - 2 - 2*(wEmax+wMmax),  wEmax + wMmax >= 2,
# and fullDimM = S.bits + Le + 2*B, so
#     3*fullDimM = 5*S.bits + 3*Le - 4 - 4*(wEmax+wMmax) <= 5*S.bits + 3*Le - 12.
def ceiling_ok(S, slack):
    for wEmax in range(1, 40):
        for wMmax in range(1, 40):
            num = S["bits"] - 2 - 2*(wEmax + wMmax)
            if num >= 0 and num % 3 == 0 and num // 3 >= 1:
                B = num // 3
                Le = 2*S["ell"] + S["m"]
                dim = fullDimM(B, wEmax, wMmax, S["ell"], S["m"])
                if 3*dim > 5*S["bits"] + 3*Le - slack:
                    return False
    return True
for S in (matchedS, witnessS):
    check(f"3*fullDimM <= 5*bits+3*Le-12 at {S['name']}", ceiling_ok(S, 12))
check("the exact identity 3*fullDimM = 5*bits+3*Le-4-4*(wEmax+wMmax)",
      all(3*fullDimM(B, a, b, 3, 6) ==
          5*eBaseDefaultVMul(a, b, B) + 3*12 - 4 - 4*(a + b)
          for a, b, B in product(range(1, 6), range(1, 6), range(1, 40))))

# NEGATIVE CONTROL 6 -- claim the one-tighter ceiling (slack 13).  It must FAIL,
# i.e. -12 is TIGHT, attained at wEmax = wMmax = 1.
control("C6 the one-tighter ceiling -13 also holds (i.e. -12 is not tight)",
        ceiling_ok(witnessS, 13))
print("    (control C6: the -13 ceiling is violated => -12 is TIGHT at wEmax=wMmax=1)")

# What S.bits WOULD be needed?  off = S.bits - expWire, need off + top <= fullDimM,
# and fullDimM is maximised at wEmax = wMmax = 1 (B = (S.bits-6)/3):
#     3*(S.bits - expWire + top) <= 5*S.bits + 3*Le - 8
#  => 3*top - 3*expWire + 8 - 3*Le <= 2*S.bits
def min_bits_closed_form(V, Le):
    """off = S.bits - expWire >= 0 AND 3*(off+top) <= 3*fullDimM <= 5*S.bits+3*Le-12."""
    top = max(b + w for _, b, w, _ in program_bands(V))
    lhs = 3*top - 3*V["expWire"] + 12 - 3*Le
    return max(V["expWire"], -(-lhs // 2))          # ceil

def exists_joint(bits, V, ell, m):
    S = dict(name="probe", ell=ell, m=m, N=3599, bits=bits)
    return any(t[6] for t in joint(S, V))

for tag, V, S in (("idealEnvG", idealEnvG, witnessS), ("idealPhysEnvG", idealPhysEnvG, matchedS)):
    Le = 2*S["ell"] + S["m"]
    cf = min_bits_closed_form(V, Le)
    bf = min(b for b in range(1, 1600) if exists_joint(b, V, S["ell"], S["m"]))
    print(f"    to fit the program at {tag:14s} (Le={Le}): closed form S.bits >= {cf}, "
          f"first realisable S.bits = {bf}   (the named setting has {S['bits']})")
    check(f"closed-form floor is a genuine lower bound at {tag}", cf <= bf)
    check(f"no b below the closed-form floor works at {tag}",
          all(not exists_joint(b, V, S["ell"], S["m"]) for b in range(1, cf)))
    check(f"the named setting is below the floor at {tag}", S["bits"] < cf)
check("idealEnvG floor is 740 (witnessS has 414)", min_bits_closed_form(idealEnvG, 12) == 740)
check("idealPhysEnvG floor is 1200 (matchedS has 63)", min_bits_closed_form(idealPhysEnvG, 6) == 1200)

# ----------------------------------------------------------------------------
# 6.  THE WIRE MAP ITSELF -- and the COLLISION that proves no injective
#     register-respecting map exists.
# ----------------------------------------------------------------------------

def wire_map(V, wEmax, wMmax, B, Le):
    """Program absolute wire -> pipeline absolute wire, band by band."""
    cw = cosetRegisterWidth(V["bits"], V["gSep"], V["pieceLen"])
    az = addrZoneWidth(V["numWin"], V["wExp"], V["wMul"])
    P  = {n: b for n, b, _ in pipeline_bands(wEmax, wMmax, B, Le)}
    def f(q):
        if q == V["ctrl"]:                                  return 0
        if V["addrZone"] <= q < V["addrZone"] + az:
            return P["addr"] + (q - V["addrZone"]) % (2*(wEmax + wMmax))
        if V["accBase"] <= q < V["accBase"] + V["bits"]:     return P["adder"] + (q - V["accBase"])
        if V["addBase"] <= q < V["addBase"] + V["bits"]:     return P["adder"] + B + (q - V["addBase"])
        if V["pBase"]  <= q < V["pBase"] + cw:               return P["y"] + (q - V["pBase"])
        if V["wBase"]  <= q < V["wBase"] + cw:               return P["y"] + (q - V["wBase"])
        if V["expWire"] <= q < V["expWire"] + V["numMults"]*V["wExp"]:
            return P["exp"] + (q - V["expWire"])
        return None
    return f

# at witnessS's satisfying point, on idealEnvG
wEmax, wMmax, B, off = 1, 1, 136, 14
f = wire_map(idealEnvG, wEmax, wMmax, B, Le=12)
P = {n: b for n, b, _ in pipeline_bands(wEmax, wMmax, B, 12)}
check("wireMap sends ctrl -> pipeline ctrl wire 0", f(idealEnvG["ctrl"]) == 0)
check("wireMap sends expWire -> eBaseDefaultVMul",
      f(idealEnvG["expWire"]) == eBaseDefaultVMul(wEmax, wMmax, B) == 414)
check("wireMap is the identity-plus-off on the exponent band",
      all(f(idealEnvG["expWire"] + k) == off + idealEnvG["expWire"] + k for k in range(6)))
check("wireMap sends accBase band into the adder block",
      all(P["adder"] <= f(idealEnvG["accBase"] + k) < P["adder"] + B for k in range(idealEnvG["bits"])))
check("wireMap sends addBase band into the adder block's upper half",
      all(P["adder"] + B <= f(idealEnvG["addBase"] + k) < P["adder"] + 2*B + 1
          for k in range(idealEnvG["bits"])))

# THE COLLISION: two coset registers, one pipeline y register.
coll = [(idealEnvG["pBase"] + k, idealEnvG["wBase"] + k)
        for k in range(cosetRegisterWidth(idealEnvG["bits"], idealEnvG["gSep"], idealEnvG["pieceLen"]))
        if f(idealEnvG["pBase"] + k) == f(idealEnvG["wBase"] + k)]
check("wireMap COLLIDES pBase+k with wBase+k for every k (2 coset regs, 1 y reg)",
      len(coll) == 18 and (0, 20) in coll)
print(f"\n  collisions pBase[k] ~ wBase[k]: {len(coll)} of 18, e.g. {coll[:3]}")

# and the address zone folds numWin zones onto ONE
afold = [(idealEnvG["addrZone"] + k, idealEnvG["addrZone"] + k + 2*(wEmax + wMmax))
         for k in range(2*(wEmax + wMmax))
         if f(idealEnvG["addrZone"] + k) == f(idealEnvG["addrZone"] + k + 2*(wEmax + wMmax))]
check("wireMap folds the program's per-window address zones onto one pipeline zone",
      len(afold) == 2*(wEmax + wMmax))

# THE TWO OBSTRUCTIONS, SEPARATED.  ⚠ they are NOT the same and only one is
# general: the CARDINALITY obstruction holds at idealPhysEnvG/matchedS but NOT at
# idealEnvG/witnessS, while the TOP-WIRE obstruction holds at both.
for tag, V, S in (("idealEnvG", idealEnvG, witnessS), ("idealPhysEnvG", idealPhysEnvG, matchedS)):
    live = sum(w for _, _, w, q in program_bands(V) if q)
    top  = max(b + w for _, b, w, _ in program_bands(V))
    sols = fit_solutions(S, V["expWire"])
    dims = [fullDimM(b, a, c, S["ell"], S["m"]) for (a, c, b, _) in
            (sols or [(1, 1, (S["bits"] - 6)//3, 0)])]
    offs = [o for *_, o in sols] or [None]
    print(f"    {tag:14s}: live={live:5d}  top={top:5d}  max fullDimM={max(dims):5d}  "
          f"fit-solutions={len(sols)}")
    if tag == "idealPhysEnvG":
        check("CARDINALITY obstruction at idealPhysEnvG/matchedS", live > max(dims))
    else:
        # ⚠ ATTRIBUTION: cardinality does NOT obstruct here (85 <= 698).
        check("cardinality does NOT obstruct at idealEnvG/witnessS", live <= max(dims))
        check("TOP-WIRE obstruction at idealEnvG/witnessS does",
              all(o + top > d for o, d in zip(offs, dims)))

# NEGATIVE CONTROL 7 -- give the pipeline TWO y registers (pretend B doubles);
# the pBase/wBase collision must vanish.
def wire_map_two_y(V, wEmax, wMmax, B):
    cw = cosetRegisterWidth(V["bits"], V["gSep"], V["pieceLen"])
    ybase = 1 + 2*(wEmax + wMmax) + (2*B + 1)
    def f(q):
        if V["pBase"] <= q < V["pBase"] + cw: return ybase + (q - V["pBase"])
        if V["wBase"] <= q < V["wBase"] + cw: return ybase + cw + (q - V["wBase"])
        return None
    return f
g = wire_map_two_y(idealEnvG, wEmax, wMmax, B)
control("C7 a two-y-register pipeline still collides pBase[0] with wBase[0]",
        g(0) == g(20))

# NEGATIVE CONTROL 8 -- the coset register is WIDER than the pipeline y register
# whenever bits is the env's; check the claim is about widths, not bases.
control("C8 coset register width fits inside the pipeline y register at idealPhysEnvG",
        cosetRegisterWidth(63, 3, 4) <= (matchedS["bits"] - 6)//3)
print(f"    (control C8: cosetRegisterWidth 63 3 4 = {cosetRegisterWidth(63,3,4)} vs "
      f"max pipeline y width {(matchedS['bits']-6)//3})")

# ----------------------------------------------------------------------------
# 7.  hstc -- is `totalTC` solvable for restDim at the witnessS point?
#     hstc : totalTC (cm+rest) restDim = eBaseDefaultVMul wEmax wMmax (cm+rest) + 2*(cm+rest)
# ----------------------------------------------------------------------------
def restDim_for(wEmax, wMmax, B):
    # totalTC B r = 1 + 2B + r + 2B = 1 + 4B + r ;  RHS = eBase + 2B
    return eBaseDefaultVMul(wEmax, wMmax, B) + 2*B - (1 + 4*B)
r = restDim_for(1, 1, 136)
check("hstc solvable at (1,1,136): restDim = 1 + 2*(wEmax+wMmax) + B",
      r == 1 + 2*(1 + 1) + 136 and totalTC(136, r) == eBaseDefaultVMul(1, 1, 136) + 2*136)
check("the closed form restDim = 1 + 2(wEmax+wMmax) + B is general",
      all(restDim_for(a, b, B) == 1 + 2*(a + b) + B
          for a, b, B in product(range(1, 6), range(1, 6), range(1, 30))))
control("C9 restDim = 2 + 2(wEmax+wMmax) + B also satisfies hstc",
        totalTC(136, 2 + 2*2 + 136) == eBaseDefaultVMul(1, 1, 136) + 2*136)

# ----------------------------------------------------------------------------
print("\n" + "="*78)
print(f"CHECKS PASSED           : {len(PASS)}")
print(f"NEGATIVE CONTROLS FIRED : {len(FIRED)}")
for c in FIRED:
    print("   FIRED:", c)
assert len(FIRED) >= 8, "too few controls fired"
print("="*78)
