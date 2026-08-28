# -*- coding: utf-8 -*-
"""Independently apply the Track-B patches to a COPY of GE2021Paper.lean."""
import io, os, sys
R = r"C:\Users\yezhu\Documents\FormalRV"
SRC = os.path.join(R, "FormalRV", "Shor", "Program", "GE2021Paper.lean")
OUT = os.path.join(R, ".recycle_design", "ATTACK_GE2021Paper_trackB.lean")
OUT_CTL = os.path.join(R, ".recycle_design", "ATTACK_GE2021Paper_guardonly_oldenv.lean")

s = io.open(SRC, encoding="utf-8").read()

B3_OLD = ('#guard rep "env: bits = w * numWin (the windows exactly tile the register)"\n'
          '  (envOf "bits" == envOf "w" * envOf "numWin")')
B3_NEW = '''#guard rep "env: numWin = ceil(mulInBits / wMul), mulInBits = bits + (pieceLen-gSep) + ceil(bits/gSep)
            (main.tex:696-697; estimate_costs.py:170)"
  (let mulInBits :=
     envOf "bits" + (envOf "pieceLen" - envOf "gSep")
       + (envOf "bits" + envOf "gSep" - 1) / envOf "gSep"
   mulInBits \u2264 envOf "wMul" * envOf "numWin"
     \u2227 envOf "wMul" * (envOf "numWin" - 1) < mulInBits)
#guard rep "env: mulInBits reproduces estimate_costs.py:170 at RSA-2048 (2048, 1024, 1060) = 2086"
  (2048 + (1060 - 1024) + (2048 + 1024 - 1) / 1024 == 2086)
#guard rep "env (repo convention): the tiling is EXACT -- wMul * numWin = mulInBits"
  (envOf "wMul" * envOf "numWin"
     == envOf "bits" + (envOf "pieceLen" - envOf "gSep")
        + (envOf "bits" + envOf "gSep" - 1) / envOf "gSep")
#guard rep "env: w = wExp + wMul (the legacy window name IS the lookup address width)"
  (envOf "w" == envOf "wExp" + envOf "wMul")'''

PATCHES = [
 ("B1", '  [ ("w",3), ("wExp",2), ("wMul",1), ("W",5), ("bits",6), ("gSep",3), ("pieceLen",4)',
        '  [ ("w",5), ("wExp",2), ("wMul",3), ("W",5), ("bits",6), ("gSep",3), ("pieceLen",4)'),
 ("B2", '  , ("qStart",0), ("numWin",2), ("tSize",32)',
        '  , ("qStart",0), ("numWin",3), ("tSize",32)'),
 ("B3", B3_OLD, B3_NEW),
 ("B4", '    [("wExp",w - 1),("wMul",1),("W",W),("bits",bits),("gSep",gSep),("pieceLen",pieceLen)\n'
        '    ,("pBase",0),("wBase",4000),("addrZone",5000),("expWire",6000),("recBase",6500)',
        '    [("wExp",2),("wMul",w - 2),("W",W),("bits",bits),("gSep",gSep),("pieceLen",pieceLen)\n'
        '    ,("pBase",0),("wBase",4000),("addrZone",5000),("expWire",6000),("recBase",6500)'),
 ("B4b", '      , v "addrZone", v "expWire", v "recBase", v "numMults", v "numWin", v "tSize"\n'
         '      , v "ctrl", v "cb", v "nA"]))).toff',
         '      , v "addrZone", v "expWire", v "recBase", v "numMults", v "numWin", v "tSize"\n'
         '      , v "ctrl", v "cb", v "nA"]))).toff'),   # no-op anchor
 ("B5", '''#guard
  ([(1,1),(2,2),(3,2)] : List (Nat \u00d7 Nat)).all fun (numMults, numWin) =>
    rep s!"load adds 0 Toffoli at ({numMults},{numWin}): loaded {rwLoadedToff 3 6 6 3 4 numMults numWin} = unloaded {rwModexpToff 3 6 6 3 4 numMults numWin}"
      (rwLoadedToff 3 6 6 3 4 numMults numWin == rwModexpToff 3 6 6 3 4 numMults numWin)''',
        '''#guard
  ([(1,1),(2,2),(3,2)] : List (Nat \u00d7 Nat)).all fun (numMults, numWin) =>
    rep s!"load adds 0 Toffoli at ({numMults},{numWin}): loaded {rwLoadedToff 3 6 6 3 4 numMults numWin} = unloaded {rwModexpToff 3 6 6 3 4 numMults numWin}"
      (rwLoadedToff 3 6 6 3 4 numMults numWin == rwModexpToff 3 6 6 3 4 numMults numWin)

#guard
  ([(1,1),(1,3),(2,2),(3,3)] : List (Nat \u00d7 Nat)).all fun (numMults, numWin) =>
    let got  := rwLoadedToff 5 6 6 3 4 numMults numWin
    let want := numMults * 2 * numWin * rwPredicted 5 6 3 4
    rep s!"SHIPPED SPLIT modexp (wExp=2,wMul=3; numMults={numMults}, numWin={numWin}): .toff = {got} = {want}"
      (got == want)
#guard
  ([(1,1),(2,2),(3,3)] : List (Nat \u00d7 Nat)).all fun (numMults, numWin) =>
    rep s!"load adds 0 Toffoli at the shipped split ({numMults},{numWin}): loaded {rwLoadedToff 5 6 6 3 4 numMults numWin} = unloaded {rwModexpToff 5 6 6 3 4 numMults numWin}"
      (rwLoadedToff 5 6 6 3 4 numMults numWin == rwModexpToff 5 6 6 3 4 numMults numWin)'''),
 ("B6", '    [("wExp",2),("wMul",1),("W",4),("bits",6),("gSep",3),("pieceLen",4)\n'
        '    ,("srcBase",700),("tgtBase",0),("addrZone",500),("eBase",600),("eWin",0),("m",1),("k",0)',
        '    [("wExp",2),("wMul",3),("W",5),("bits",6),("gSep",3),("pieceLen",4)\n'
        '    ,("srcBase",700),("tgtBase",0),("addrZone",500),("eBase",600),("eWin",0),("m",1),("k",0)'),
 ("B7", '  let want := rwPredicted 3 6 3 4                  -- wExp + wMul = 3',
        '  let want := rwPredicted 5 6 3 4                  -- wExp + wMul = 5'),
 ("B8", '  rep s!"two-window lookup-add costs {toff} = a 3-bit-address lookup-add {want}, not a 1-bit one"\n'
        '    (toff == want && toff != rwPredicted 1 6 3 4)',
        '  rep s!"two-window lookup-add costs {toff} = a 5-bit-address lookup-add {want}, not a 2-bit one"\n'
        '    (toff == want && toff != rwPredicted 2 6 3 4)'),
 ("B9", '      [("wExp",2),("wMul",1),("W",4),("bits",6),("gSep",3),("pieceLen",4)\n'
        '      ,("srcBase",700),("tgtBase",0),("addrZone",500),("eBase",600),("eWin",m),("m",m),("k",k)',
        '      [("wExp",2),("wMul",3),("W",5),("bits",6),("gSep",3),("pieceLen",4)\n'
        '      ,("srcBase",700),("tgtBase",0),("addrZone",500),("eBase",600),("eWin",m),("m",m),("k",k)'),
]

HEAD1011 = ('      [("wExp",2),("wMul",1),("W",4),("bits",6),("gSep",3),("pieceLen",4)\n'
 '      ,("pBase",0),("wBase",20),("addrZone",40),("eBase",400),("eWin",0),("m",m),("pass",pass)\n'
 '      ,("numWin",2),("tSize",1),("ctrl",900),("cb",950)]\n'
 '    Circ.writeWires e arrs (instG e (gc "gMultiplyAddRwLoaded"\n'
 '      [v "wExp", v "wMul", v "W", v "bits", v "gSep", v "pieceLen", v "pBase", v "wBase"\n'
 '      , v "addrZone", v "eBase", v "eWin", v "m", v "pass", v "numWin", v "tSize", v "ctrl"\n'
 '      , v "cb"]))\n'
 '  let intoW (l : List Nat) : Bool := l.any (fun q => 20 \u2264 q && q < 38)')
NEWHEAD1011 = HEAD1011.replace('("wMul",1),("W",4)', '("wMul",3),("W",5)').replace('("numWin",2)', '("numWin",3)')
PATCHES.append(("B10", HEAD1011 + '\n  let intoP (l : List Nat) : Bool := l.any (fun q => q < 18)',
                       NEWHEAD1011 + '\n  let intoP (l : List Nat) : Bool := l.any (fun q => q < 18)'))
PATCHES.append(("B11", HEAD1011 + '\n  rep s!"mult 0 pass 0 writes w',
                       NEWHEAD1011 + '\n  rep s!"mult 0 pass 0 writes w'))

mode = sys.argv[1] if len(sys.argv) > 1 else "full"
sel = {"full": [p[0] for p in PATCHES],
       "guardonly": ["B3"],
       "half": ["B1", "B3"]}[mode]

out = s
for tag, old, new in PATCHES:
    if tag not in sel:
        continue
    n = out.count(old)
    if n != 1:
        print("PATCH %s: count=%d -- ABORT" % (tag, n)); sys.exit(1)
    out = out.replace(old, new)
    print("applied %s" % tag)

dst = {"full": OUT, "guardonly": OUT_CTL,
       "half": os.path.join(R, ".recycle_design", "ATTACK_GE2021Paper_half.lean")}[mode]
io.open(dst, "w", encoding="utf-8", newline="\n").write(out)
print("wrote", dst)
