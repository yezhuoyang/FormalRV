# -*- coding: utf-8 -*-
import io, os, sys
R = r"C:\Users\yezhu\Documents\FormalRV"
GP = "FormalRV/Shor/Program/GE2021Paper.lean"
QC = "FormalRV/Shor/Program/GE2021QCLA.lean"
CP = "FormalRV/Audit/CainXu2026/CainXuPPMProtocol.lean"
CA = "FormalRV/Audit/CainXu2026/CainXuAllLayerGaps.lean"
ME = "FormalRV/Shor/ProgramAdapters/GE2021/Seam/MatchedEnvLayout.lean"

P = []
def add(tag, f, old):
    P.append((tag, f, old))

add("B1", GP, '  [ ("w",3), ("wExp",2), ("wMul",1), ("W",5), ("bits",6), ("gSep",3), ("pieceLen",4)')
add("B2", GP, '  , ("qStart",0), ("numWin",2), ("tSize",32)')
add("B3", GP, '#guard rep "env: bits = w * numWin (the windows exactly tile the register)"\n  (envOf "bits" == envOf "w" * envOf "numWin")')
add("B4", GP, '\n'.join([
 '    [("wExp",w - 1),("wMul",1),("W",W),("bits",bits),("gSep",gSep),("pieceLen",pieceLen)',
 '    ,("pBase",0),("wBase",4000),("addrZone",5000),("expWire",6000),("recBase",6500)',
 '    ,("numMults",numMults),("numWin",numWin),("tSize",1),("ctrl",9000),("cb",9500)',
 '    -- one block only in the pure COST harness: nA = every exponent bit, so nB = 0 <= nA and',
 '    -- blkBase = 0 for every group.  The correction COUNT is therefore unchanged, which is what',
 '    -- the two cost identities below check.',
 '    ,("nA",numMults * (w - 1))]']))
add("B5", GP, '\n'.join([
 '#guard',
 '  ([(1,1),(2,2),(3,2)] : List (Nat \u00d7 Nat)).all fun (numMults, numWin) =>',
 '    rep s!"load adds 0 Toffoli at ({numMults},{numWin}): loaded {rwLoadedToff 3 6 6 3 4 numMults numWin} = unloaded {rwModexpToff 3 6 6 3 4 numMults numWin}"',
 '      (rwLoadedToff 3 6 6 3 4 numMults numWin == rwModexpToff 3 6 6 3 4 numMults numWin)']))
add("B6", GP, '\n'.join([
 '    [("wExp",2),("wMul",1),("W",4),("bits",6),("gSep",3),("pieceLen",4)',
 '    ,("srcBase",700),("tgtBase",0),("addrZone",500),("eBase",600),("eWin",0),("m",1),("k",0)',
 '    ,("ctrl",900),("tOff",0),("cb",950)]']))
add("B7", GP, '  let want := rwPredicted 3 6 3 4                  -- wExp + wMul = 3')
add("B8", GP, '\n'.join([
 '  rep s!"two-window lookup-add costs {toff} = a 3-bit-address lookup-add {want}, not a 1-bit one"',
 '    (toff == want && toff != rwPredicted 1 6 3 4)']))
add("B9", GP, '\n'.join([
 '      [("wExp",2),("wMul",1),("W",4),("bits",6),("gSep",3),("pieceLen",4)',
 '      ,("srcBase",700),("tgtBase",0),("addrZone",500),("eBase",600),("eWin",m),("m",m),("k",k)',
 '      ,("ctrl",900),("tOff",0),("cb",950)]']))
_b1011_head = '\n'.join([
 '      [("wExp",2),("wMul",1),("W",4),("bits",6),("gSep",3),("pieceLen",4)',
 '      ,("pBase",0),("wBase",20),("addrZone",40),("eBase",400),("eWin",0),("m",m),("pass",pass)',
 '      ,("numWin",2),("tSize",1),("ctrl",900),("cb",950)]',
 '    Circ.writeWires e arrs (instG e (gc "gMultiplyAddRwLoaded"',
 '      [v "wExp", v "wMul", v "W", v "bits", v "gSep", v "pieceLen", v "pBase", v "wBase"',
 '      , v "addrZone", v "eBase", v "eWin", v "m", v "pass", v "numWin", v "tSize", v "ctrl"',
 '      , v "cb"]))',
 '  let intoW (l : List Nat) : Bool := l.any (fun q => 20 \u2264 q && q < 38)'])
add("B10", GP, _b1011_head + '\n  let intoP (l : List Nat) : Bool := l.any (fun q => q < 18)')
add("B11", GP, _b1011_head + '\n  rep s!"mult 0 pass 0 writes w')
add("Q1", QC, '\n'.join([
 '      bits = 6, gSep = 3, pieceLen = 4  \u21d2  2 runway pieces, 12 runway-add calls',
 '',
 '      quantity                  ripple (frozen)   QCLA (sibling)    delta',
 '      Toffolis                              600              888    1.48\u00d7',
 '      Clifford                            2 785            2 977    1.07\u00d7',
 '      wires touched                         901              917      +16',
 '      per runway-add Toffolis                16               40      2.5\u00d7',
 '      adder share of Toffolis               32 %             54 %']))
add("Q2", QC, '\n'.join([
 '  **The proxy.**  The whole-circuit Toffoli count rises 1.48\u00d7, not 2.5\u00d7, because at this setting the',
 '  adder is only 32 % of the Toffolis before the swap \u2014 the lookups are the rest.']))
add("Q3a", QC, '\n'.join([
 '--     Toffolis 600 \u2192 888, Clifford 2785 \u2192 2977, footprint 901 \u2192 917 wires.',
 '--',
 '--     The Toffoli delta is exactly `12 \u00b7 (40 \u2212 16)`: the frozen program makes 12 runway-add calls,',
 '--     and each costs 24 more.  That number is worth staring at.  The adder is 12\u00b716 = 192 of the',
 '--     600 Toffolis before the swap (32 %) and 12\u00b740 = 480 of 888 after (54 %) \u2014 so at this']))
add("Q3b", QC, '\n'.join([
 '    (cOld.toff == 600 && cNew.toff == 888',
 '      && cOld.cliff == 2785 && cNew.cliff == 2977',
 '      && wOld == 901 && wNew == 917',
 '      -- the delta is 12 runway-add calls at 24 extra Toffolis each',
 '      && cNew.toff - cOld.toff == 12 * (40 - 16))']))
add("C1a", CP, '\n'.join([
 "-- \u2605\u2605\u2605\u2605\u2605 \u26a0 **THE CORRECTION.**  On the full Shor program 624 of 648 Toffoli layers are narrower",
 "--       than five, so the paper's rule defers almost every fix-up.  Charging `3` per layer gives",
 "--       1 944 timed layers; the paper's own rule gives **696** \u2014 a factor of **2.79** in the",
 "--       paper's favour.  This module previously reported the 1 944 figure as the paper's time",
 "--       cost.  It is not."]))
add("C1b", CP, '\n'.join([
 '    (ws.length == 648',
 '      && (ws.filter (\u00b7 < 5)).length == 624 && (ws.filter (\u00b7 \u2265 5)).length == 24',
 '      && ws.foldl max 0 == 6',
 "      -- the paper's own rule is 2.79x cheaper than charging 3 per layer",
 '      && paperTimedLayers ws == 696',
 '      && 3 * ws.length == 1944',
 '      && 1944 * 100 / 696 == 279)']))
add("C2a", CP, '\n'.join([
 '--       13 672 `LProg` statements \u00b7 1 944 timed layers \u00b7 **888 `useCCZ` requests**, and 888 is',
 '--       EXACTLY the whole-program Toffoli count the AST cost walk reports for the same circuit',
 '--       (`GE2021QCLA` \u00a74).  So every Toffoli of the full program requests exactly one distilled',
 '--       CCZ state \u2014 the resource is provisioned, not assumed.']))
add("C2b", CP, '\n'.join([
 '      && lp.length == 13672 && timedLayers lp == 1944',
 '      -- one magic request per Toffoli, over the WHOLE program',
 '      && magicRequests lp == toff && toff == 888)']))
add("C3a", CP, '\n'.join([
 '-- \u2605\u2605\u2605\u2605 **AND THE PARALLELISM IT ACHIEVES.**  648 Toffoli layers for 888 Toffolis: an average',
 '--      Toffoli-layer width of **1.37**, and a MAXIMUM of **6**, against `P = 1160`.']))
add("C3b", CP, '--      layers of width \u2265 5, of which there are 24 of 648.  The parallelism statement below is')
add("C3c", CP, '--      parallelism the program has.  Raising `P` cannot help a program whose layers average 1.37.')
add("C3d", CP, '\n'.join([
 '    (timedLayers lp / 3 == 648',
 '      && magicRequests lp * 100 / (timedLayers lp / 3) == 137)']))
add("A1a", CA, '\n'.join([
 "--       the paper's own protocol applied to the paper's own circuit: 648 Toffoli layers for 888",
 '--       Toffolis \u2014 average width 1.37, **maximum 6**.  Utilisation 6 in 1 160.']))
add("A1b", CA, '\n'.join([
 '    (shorWidths.length == 648',
 '      && shorWidths.foldl (\u00b7+\u00b7) 0 == 888',
 '      && shorWidths.foldl max 0 == 6',
 '      && shorWidths.foldl (\u00b7+\u00b7) 0 * 100 / shorWidths.length == 137)']))
add("A2a", CA, '\n'.join([
 '--     fewer than five Toffolis (main.tex:762).  624 of 648 layers qualify, so charging `3\u03c4_s` per',
 "--     layer overstates the paper's own time model by **2.79\u00d7**: 1 944 against 696."]))
add("A2b", CA, '\n'.join([
 '    (paperTimedLayers shorWidths == 696',
 '      && 3 * shorWidths.length == 1944',
 '      && (shorWidths.filter (\u00b7 < 5)).length == 624)']))
add("M1", ME, 'theorem shipped_env_fails_the_real_tiling : 1 * 2 \u2260 6 := by norm_num')

cache = {}
bad = 0
for tag, f, old in P:
    p = os.path.join(R, f.replace("/", os.sep))
    if p not in cache:
        cache[p] = io.open(p, encoding="utf-8").read()
    s = cache[p]
    n = s.count(old)
    status = "OK" if n == 1 else ("**MISSING**" if n == 0 else "**AMBIGUOUS x%d**" % n)
    if n != 1:
        bad += 1
    print("%-5s %-30s count=%d  %s" % (tag, os.path.basename(f), n, status))
print("---- %d problem(s)" % bad)
