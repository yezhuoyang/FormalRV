#!/usr/bin/env python3
# -*- coding: utf-8 -*-
r"""
TRACK 5 -- THE TRANSPORT RESIDUE.  NUMERIC VALIDATION.

WHAT IS TESTED
--------------
The SHIPPED object, not a transcription.  Every number in
`.recycle_design/ge2021_transport_residue_export.tsv` was produced by `lean_run_code` on
`ge2021IdealQFTFullShorInst` (= `Circ.instantiate idealEnv arrs 60000 idealEnvG
ge2021IdealQFTFullShor`, identity confirmed in Lean by `decide` -> true), and the export
asserts `hasCall = false` so under-fuelling cannot be silent.

THE CLAIM UNDER TEST
--------------------
`ChannelIdentification.ProgramMarginalMatchesMeasuredOracle` (the "repaired residue") equates
  physMarginalOf S wE wM cm rest wY wX nX nY hA hB c            -- c = program lowering, dim = fullDimM
  physMarginalOf S wE wM cm rest wY wX nX nY hA hB pipeline
Both live at `dim = fullDimM S wE wM cm rest`.  `Circ.toBaseCom` does NOT range-check wires
(GateLangLower.lean:64-151); `pad_u dim n M = 0` for `dim <= n` (GateMatricesAndPadding.lean:265).
Hence ANY gate of the program at a wire >= dim makes `uc_eval` of that factor the ZERO matrix and
`c_eval` of the whole lowering the ZERO map, so the LEFT side is identically 0.

So a NECESSARY condition for the residue to be anything but "0 = P_meas" is
       program wireBound  <=  fullDimM S wE wM cm rest.
This script checks that condition over the capstone-admissible parameter space.

FORMULAE (transcribed from Lean, and cross-checked against Lean's own #eval below)
  eBaseDefaultVMul wE wM b   = 1 + 2*(wE+wM) + (2*b+1) + b
  expTopIdxVMul wE wM b Le   = eBaseDefaultVMul wE wM b + Le
  fullDimM S wE wM cm rest   = expTopIdxVMul wE wM (cm+rest) (l + (l+m)) + 2*(cm+rest)
                             = 2 + 2*(wE+wM) + 5*(cm+rest) + 2*l + m        [prefixW_widthsOf]
  mulNumWin b wM             = numWindows b wM = ceil(b/wM)

ADMISSIBILITY (EHMulConcreteSideConditions + the eleven GE2021JointWitness bundles)
  hwEmax  0 < wE      hwMmax 0 < wM       hcm 0 < cm
  hbudget N + (2^cm - 1)*N + mulNumWin(cm+rest, wM)*N <= 2^(cm+rest)
  ht      eBaseDefaultVMul wE wM (cm+rest) = S.bits          (S.bits is chosen to match)
  EHNoWrap  2^(l+m) + 2^l*d <= r                              (depends on S only)
  hregime   m + 2s + 2 <= s*l
  hcm(analytic)  512 * mulNumWin(cm+rest,wM) * s^2 * (nY+nX)^2 * 2^(6s) < 2^cm

Run:  python .recycle_design/validate_transport_residue.py
"""
import os, sys, math

HERE = os.path.dirname(os.path.abspath(__file__))
TSV  = os.path.join(HERE, "ge2021_transport_residue_export.tsv")

FIND, CTRLS, FAILS = [], [], []
def ok(tag, msg):   FIND.append((tag, msg));  print(f"  [ok]   {tag}: {msg}")
def bad(tag, msg):  FAILS.append((tag, msg)); print(f"  [FAIL] {tag}: {msg}")
def control(name, fired, meaning):
    CTRLS.append((name, fired, meaning))
    print(f"  [ctl {'FIRED ' if fired else 'SILENT'}] {name}\n           firing means: {meaning}")
    if not fired:
        FAILS.append((name, "NEGATIVE CONTROL DID NOT FIRE -- the check above proves nothing"))

# ─────────────────────────────────────────────────────────────────────────────
# 0.  LOAD THE EXPORT
# ─────────────────────────────────────────────────────────────────────────────
E = {}
for line in open(TSV, encoding="utf-8"):
    line = line.rstrip("\n")
    if not line: continue
    parts = line.split("\t")
    E[parts[0]] = parts[1] if len(parts) > 1 else ""

FOOT = [int(x) for x in E["FOOTPRINT"].split(",") if x != ""]
WIREBOUND = int(E["WIREBOUND"])

print("=" * 80); print("0.  THE EXPORT IS REAL"); print("=" * 80)
assert len(FOOT) > 0, "EXPORT IS EMPTY -- under-fuelled instantiation, run is INVALID"
ok("export/non-empty", f"{len(FOOT)} distinct wires exported from the SHIPPED instantiation")
if E["HASCALL"] != "false":
    bad("export/hasCall", "the exported term still contains `.call` -- instantiate was UNDER-FUELLED")
else:
    ok("export/hasCall", "hasCall = false: the instantiation is complete, `toBaseCom` cannot return none for a call")
if E["SHIPPED_IDENTITY"] != "true":
    bad("export/identity", "the exported term is NOT the shipped constant")
else:
    ok("export/identity", "instAt idealEnvG = ge2021IdealQFTFullShorInst (Lean `decide` = true) -- SHIPPED object, not a transcription")
census = [int(x) for x in E["CENSUS_skip_prim_call_inv"].split(",")]
if census[1] or census[2] or census[3]:
    bad("export/wires-blindspot", f"term contains prim/call/inv ({census[1:]}) -- `Circ.wires` has a `_ => []` arm for those, so the footprint UNDER-reports")
else:
    ok("export/wires-blindspot", f"0 prim, 0 call, 0 inv ({census[0]} skip) -- `Circ.wires`'s `_ => []` catch-all is never reached, footprint is EXACT")
if WIREBOUND != max(FOOT) + 1:
    bad("export/wireBound", f"wireBound {WIREBOUND} != max(footprint)+1 {max(FOOT)+1}")
else:
    ok("export/wireBound", f"wireBound = {WIREBOUND} = max wire {max(FOOT)} + 1")

# ─────────────────────────────────────────────────────────────────────────────
# 1.  THE DIMENSION FORMULA, CROSS-CHECKED AGAINST LEAN
# ─────────────────────────────────────────────────────────────────────────────
print(); print("=" * 80); print("1.  fullDimM, RE-DERIVED AND CROSS-CHECKED"); print("=" * 80)
W = dict(kv.split("=") for kv in E["WITNESSS"].split(","))
Sl, Sm, Sd, SN, Sr = int(W["l"]), int(W["m"]), int(W["d"]), int(W["N"]), int(W["r"])
Sbits_lean = int(W["bits"])

def eBaseDefaultVMul(wE, wM, b): return 1 + 2*(wE+wM) + (2*b+1) + b
def fullDimM(l, m, wE, wM, cm, rest):
    b = cm + rest
    return eBaseDefaultVMul(wE, wM, b) + (l + (l+m)) + 2*b
def ceildiv(a, b): return -(-a // b)
def mulNumWin(b, wM): return ceildiv(b, wM)

for key, (wE, wM, cm, rest) in [("FULLDIM_witness_5_81_67_13", (5,81,67,13)),
                                ("FULLDIM_witness_5_81_131_12", (5,81,131,12))]:
    mine, lean = fullDimM(Sl, Sm, wE, wM, cm, rest), int(E[key])
    if mine != lean: bad("fullDimM/formula", f"{key}: python {mine} != lean {lean}")
    else:            ok("fullDimM/formula", f"{key}: python {mine} == lean {lean}")
if eBaseDefaultVMul(5,81,80) != int(E["EBASEDEFAULT_5_81_80"]):
    bad("eBase/formula", "mismatch")
else:
    ok("eBase/formula", f"eBaseDefaultVMul 5 81 80 = {eBaseDefaultVMul(5,81,80)} == lean, and == witnessS.bits {Sbits_lean}")

# ─────────────────────────────────────────────────────────────────────────────
# 2.  THE RESIDUE AT THE REPO'S OWN JOINT WITNESS (GE2021JointWitness W2)
# ─────────────────────────────────────────────────────────────────────────────
print(); print("=" * 80); print("2.  THE RESIDUE AT `GE2021JointWitness` W2"); print("=" * 80)
W2 = dict(wE=5, wM=81, cm=67, rest=13, restDim=253, nY=1, nX=2, s=8, ginv=1800, yii=946)
fd_w2 = fullDimM(Sl, Sm, W2["wE"], W2["wM"], W2["cm"], W2["rest"])
if fd_w2 >= WIREBOUND:
    bad("W2/inrange", f"fullDimM {fd_w2} >= wireBound {WIREBOUND}: the zero-channel argument does NOT apply")
else:
    ok("W2/out-of-range",
       f"fullDimM = {fd_w2} < wireBound = {WIREBOUND}.  The program's `Circ.X ctrl` sits at wire 900 >= {fd_w2}, "
       f"so `pad_u {fd_w2} 900 = 0` (pad_u_ill_typed) => `uc_eval` of that factor is the ZERO matrix => "
       f"`c_eval c rho = 0` for every rho and every `off` => `physMarginalOf ... c = 0` IDENTICALLY.  "
       f"Since `GE2021JointWitness.ge2021_massPos_at_witness` proves `0 < sum_J prod_i P_phys (J i)`, "
       f"P_phys is NOT identically 0, so ProgramMarginalMatchesMeasuredOracle is FALSE here, for EVERY off.")
oob = sorted(w for w in FOOT if w >= fd_w2)
if oob != [900]:
    bad("W2/attribution", f"expected exactly [900] out of range, got {oob}")
else:
    ok("W2/attribution", f"EXACTLY ONE wire escapes: {oob} -- `idealEnvG`'s `ctrl := 900` sentinel")

# NEGATIVE CONTROL A -- attribution to the single binding `ctrl := 900`
nca_out = [x for x in E["NCA_ctrl200_reinstantiated_outside586"].split(",") if x != ""]
nca_wb  = int(E["NCA_ctrl200_reinstantiated_wireBound"])
control("W2/attribution-is-ctrl-alone", (nca_out == []) and (nca_wb <= fd_w2),
        f"RE-INSTANTIATING the program with ONLY `ctrl` moved 900 -> 200 gives wireBound {nca_wb} <= fullDimM {fd_w2} "
        f"and wiresOutside[0,{fd_w2}) = [] -- so the out-of-range gate is attributable SOLELY to the `ctrl := 900` "
        f"binding in `idealEnvG`, not to the coset preps, the modexp, the IQFT, the readout, or the fuel.")

# NEGATIVE CONTROL B -- the footprint check is not blind
ncb_out = sorted(int(x) for x in E["NCB_recBase700_reinstantiated_outside586"].split(",") if x != "")
control("W2/checker-is-not-blind", ncb_out == sorted([900,700,701,702,703,704,705]),
        f"moving a DIFFERENT register (`recBase` 500 -> 700) and re-instantiating makes the SAME check report "
        f"{ncb_out} -- so `wiresOutside` really does see every register, and the [900] result above is a "
        f"measurement, not an artefact of a check that only ever looks at `ctrl`.")

# NEGATIVE CONTROL C -- the zero-channel argument must STOP applying once the dim clears 900
fd_wide = fullDimM(Sl, Sm, 5, 81, 131, 12)
control("W2/argument-is-dim-sensitive", (fd_wide > 900) and (fd_w2 <= 900),
        f"at (cm,rest) = (131,12) fullDimM = {fd_wide} > 900, so the SAME argument does NOT fire there: the "
        f"refutation is a statement about THIS parameter point, not a universal refutation of the residue. "
        f"A control that fired at every parameter tuple would be proving too much.")

# ─────────────────────────────────────────────────────────────────────────────
# 3.  IS THERE ANY ADMISSIBLE PARAMETER POINT WITH fullDimM >= wireBound?
# ─────────────────────────────────────────────────────────────────────────────
print(); print("=" * 80); print("3.  PARAMETER-SPACE SEARCH: fullDimM >= 901 AND capstone-admissible"); print("=" * 80)

def numWindows(L, w): return ceildiv(L, w) if L % w else L // w
def admissible(wE, wM, cm, rest, s, l, m, d, N, r):
    b = cm + rest
    if not (wE > 0 and wM > 0 and cm > 0 and b >= 1): return (False, "positivity")
    nX, nY = numWindows(l+m, wE), numWindows(l, wE)
    if 2**(l+m) + 2**l * d > r:                     return (False, "EHNoWrap")
    if m + 2*s + 2 > s*l:                           return (False, "hregime")
    mnw = mulNumWin(b, wM)
    if N + (2**cm - 1)*N + mnw*N > 2**b:            return (False, "hbudget")
    if 512 * mnw * s*s * (nY+nX)**2 * 2**(6*s) >= 2**cm: return (False, "hcm-analytic")
    return (True, "")

sols = []
for wE in range(2, 12):
    for wM in range(1, 300):
        for cm in range(1, 400):
            for rest in range(0, 40):
                if fullDimM(Sl, Sm, wE, wM, cm, rest) < WIREBOUND: continue
                good, why = admissible(wE, wM, cm, rest, 8, Sl, Sm, Sd, SN, Sr)
                if good:
                    sols.append((fullDimM(Sl,Sm,wE,wM,cm,rest), wE, wM, cm, rest,
                                 eBaseDefaultVMul(wE,wM,cm+rest)))
                    break
            if len(sols) > 400: break
        if len(sols) > 400: break
    if len(sols) > 400: break

sols.sort()
if not sols:
    bad("scan/none", "NO admissible tuple reaches fullDimM >= 901 -- the residue would be refutable everywhere")
else:
    fd, wE, wM, cm, rest, bits = sols[0]
    ok("scan/exists",
       f"{len(sols)} admissible tuples reach fullDimM >= {WIREBOUND}; the smallest is "
       f"(wEmax,wMmax,cm,rest) = ({wE},{wM},{cm},{rest}) -> fullDimM = {fd}, and it FORCES "
       f"S.bits = eBaseDefaultVMul = {bits} (vs witnessS.bits = {Sbits_lean}).")
    ok("scan/new-setting-required",
       f"=> escaping the zero-channel refutation REQUIRES a NEW EHWeldSetting with bits = {bits}. "
       f"`GE2021JointWitness` is stated at bits = {Sbits_lean} and CANNOT be reused verbatim; the eleven "
       f"bundles must be re-witnessed at the new (wEmax,wMmax,cm,rest).  (`r`, `d`, `l`, `m`, `N` are "
       f"unchanged, so the Lucas order certificate `order_2_3599` carries over.)")
control("scan/witness-really-moves", bits != Sbits_lean,
        f"the smallest escaping tuple forces bits = {bits} != {Sbits_lean} = witnessS.bits, so 'just reuse "
        f"the joint witness' is NOT available -- if this were SILENT the escape would be free.")

# and the alternative escape: move the program's `ctrl` wire instead
control("scan/relabelling-escape-exists", nca_wb <= fd_w2,
        f"the OTHER escape needs no new setting at all: rebinding `idealEnvG`'s `ctrl` from 900 to any free "
        f"index < {fd_w2} drops wireBound to {nca_wb} <= {fd_w2}, and a wire RELABELLING does not change what "
        f"the circuit computes (paper-faithfulness preserved).  Firing means BOTH escapes are live, so the "
        f"refutation is a defect in the LAYOUT CONSTANT, not in the algorithm.")

# ─────────────────────────────────────────────────────────────────────────────
# 4.  THE SECOND OBSTRUCTION -- WHICH WIRES THE MARGINAL ACTUALLY READS
# ─────────────────────────────────────────────────────────────────────────────
print(); print("=" * 80); print("4.  THE MARGINAL READS THE WRONG REGISTER"); print("=" * 80)
# partialMeasDensity m_dim x rho sums rho[x*(full/m_dim)+y][...] with m_dim = 2^(prefixW wX nX + prefixW wY nY)
# => `x` indexes the HIGH bits, i.e. wires 0 .. (2l+m-1) under `pad_u dim n M = I(2^n) (x) M (x) I(2^(dim-n-1))`.
ctrl_block_width = (Sl + Sm) + Sl                       # prefixW wX nX + prefixW wY nY = 2l+m
ctrl_block_wires = list(range(ctrl_block_width))
G = dict(kv.split("=") for kv in E["IDEALENVG"].split(","))
expWire, numMults, wExp = int(G["expWire"]), int(G["numMults"]), int(G["wExp"])
prog_exp_zone = list(range(expWire, expWire + numMults*wExp))
pBase = int(G["pBase"])

ok("marginal/block", f"`physMarginalOf` reads the joint control block = the TOP {ctrl_block_width} qubits "
                     f"(prefixW wX nX + prefixW wY nY = (l+m)+l = {Sl+Sm}+{Sl}), i.e. wires {ctrl_block_wires[0]}..{ctrl_block_wires[-1]}.")
ok("marginal/program-exponent", f"the program's coherent exponent register is numMults*wExp = {numMults}*{wExp} = "
                                f"{numMults*wExp} wires at {prog_exp_zone[0]}..{prog_exp_zone[-1]} (expWire = {expWire}).")
if set(ctrl_block_wires) & set(prog_exp_zone):
    bad("marginal/location", "the two overlap -- rerun, the location argument is wrong")
else:
    bad("marginal/location",
        f"DISJOINT: the marginal reads wires {ctrl_block_wires[0]}..{ctrl_block_wires[-1]}, which in `idealEnvG` are the "
        f"`pBase = {pBase}` COSET/RUNWAY register (stage 1 `cosetPrepFromZero`), NOT the exponent.  The program's "
        f"exponent -- the register `gIdealIQFT` transforms and `gExpAllMeasure` reads -- is at "
        f"{prog_exp_zone[0]}..{prog_exp_zone[-1]}.  So even at a parameter point where the widths and the dimension "
        f"line up, the residue as STATED compares the program's runway marginal with the oracle's exponent "
        f"distribution.  A `readIndexMap`-style RELOCATION must appear in the statement or in the layout.")
if numMults*wExp != ctrl_block_width:
    bad("marginal/width",
        f"AND THE WIDTHS DISAGREE: {numMults*wExp} exponent wires in the program vs a {ctrl_block_width}-wire joint "
        f"control block in `physMarginalOf` (at witnessS l=3,m=6).  Matching them needs numMults*wExp = 2l+m, "
        f"which at the toy env ({numMults}*{wExp}) is {numMults*wExp}: it pins l,m to 2l+m = {numMults*wExp}, "
        f"i.e. (l,m) in {[(a,{numMults*wExp}-2*a) for a in range(1,numMults*wExp//2) if {numMults*wExp}-2*a>0]} -- "
        f"and `hregime` (m+2s+2 <= s*l) has NO solution for l in {{1,2}}, so l >= 3 and 2l+m >= 3+3 = ... "
        f"=> only (l,m) = (2,2) survives the width equation and (2,2) is KILLED by hregime.")
else:
    ok("marginal/width", "widths agree")

# does hregime admit ANY (l,m) with 2l+m = numMults*wExp = 6 ?
survivors = []
for l in range(1, 6):
    for m in range(1, 6):
        if 2*l + m != numMults*wExp: continue
        if any(m + 2*s + 2 <= s*l for s in range(1, 200)): survivors.append((l, m))
control("marginal/width-equation-is-unsatisfiable", survivors == [],
        f"searching every (l,m) with 2l+m = {numMults*wExp} (the toy env's exponent width) against `hregime` "
        f"(exists s >= 1 with m+2s+2 <= s*l) gives {survivors}.  FIRING means the toy environment's exponent "
        f"register can NEVER match the joint control block of any capstone-admissible setting -- so the residue "
        f"at `idealEnvG` needs the ENVIRONMENT changed, not just the dimension.")

# ─────────────────────────────────────────────────────────────────────────────
print(); print("=" * 80); print("SUMMARY"); print("=" * 80)
fired = sum(1 for _, f, _ in CTRLS if f)
print(f"positive results : {len(FIND)}")
print(f"controls         : {fired}/{len(CTRLS)} FIRED")
print(f"defects/failures : {len(FAILS)}")
for t, m in FAILS: print(f"   * {t}: {m[:400]}")
if fired == 0:
    print("INVALID RUN -- no control fired.")
    sys.exit(1)
sys.exit(0)
