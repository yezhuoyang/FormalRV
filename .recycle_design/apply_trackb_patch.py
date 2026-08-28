import io, os, sys

SRC = r"C:\Users\yezhu\Documents\FormalRV\FormalRV\Shor\Program\GE2021Paper.lean"
DST = r"C:\Users\yezhu\Documents\FormalRV\.recycle_design\GE2021Paper_trackB.lean"

s = io.open(SRC, encoding="utf-8").read()

PATCHES = []

# ---- P1: fullEnvG wMul 1 -> 3
PATCHES.append((
 '  [ ("w",3), ("wExp",2), ("wMul",1), ("W",5), ("bits",6), ("gSep",3), ("pieceLen",4)',
 '  [ ("w",5), ("wExp",2), ("wMul",3), ("W",5), ("bits",6), ("gSep",3), ("pieceLen",4)'))

# ---- P2: fullEnvG numWin 2 -> 3
PATCHES.append((
 '  , ("qStart",0), ("numWin",2), ("tSize",32)',
 '  , ("qStart",0), ("numWin",3), ("tSize",32)'))

# ---- P3: the coverage guard
OLD3 = '''#guard rep "env: bits = w * numWin (the windows exactly tile the register)"
  (envOf "bits" == envOf "w" * envOf "numWin")'''
NEW3 = '''-- ★★★★★ THE WINDOW-COVERAGE CONSTRAINT — main.tex:700-703 + estimate_costs.py:164-171.
--
-- ⚠ WHAT WAS HERE: `bits = w * numWin`.  Two independent things were wrong with it.
--
--  (1) `w` IS DEAD IN THIS ENVIRONMENT.  `ge2021FullShor` composes `gModExpRwLoaded`, whose
--      multiplier window is `wMul`; no gadget reachable from the shipped program takes `w` at all
--      (`w` belongs to the LEGACY flat chain `gLaAt` / `gMultiplyAdd` / `gModExp`, which the
--      shipped program does not call).  MEASURED: instantiating `ge2021FullShor` at `w := 3` and
--      at `w := 999` gives BYTE-IDENTICAL flattened circuits.  So the guard was discharged
--      against a variable the circuit never reads; the LIVE tiling was `wMul * numWin = 1 * 2`,
--      i.e. TWO qubits of the multiplicand.
--
--  (2) EVEN READ AS `wMul`, `bits` IS THE WRONG RIGHT-HAND SIDE.  main.tex:700-703: "The
--      multiply-add then needs to perform a sequence of additions controlled by the $n$ main
--      register qubits, the $O(\lg n)$ coset padding qubits, and the $n/\gsep$ reduced runway
--      qubits.  Using windowed arithmetic, these additions are done in groups of size $\gmul$
--      with each group handled by one lookup addition."  The register the windows tile is the
--      FOLDED multiplicand of ig{temp-register-fold} (main.tex:678-682), not the raw `bits`.
--      `estimate_costs.py:170` is the same quantity, under the same comment:
--          mul_in_bits = params.n + params.deviation_padding + 2
--      with `piece_len = runway_sep + deviation_padding` (:165), so `gpad = pieceLen - gSep`, and
--      `piece_count = ceil(n / runway_sep)` (:164), which is that `+2`.  Hence, in these names,
--
--          mulInBits = bits + (pieceLen - gSep) + ceil(bits / gSep)
--
-- ⚠ THE WINDOW SIZES ARE NOT FIXED BY THE PAPER.  main.tex:692-694 lists `gexp` and `gmul`
--   among the FOUR CONTROLLABLE PARAMETERS ("we have found that the settings gexp=gmul=5 ... work
--   well", "though slightly suboptimal", "although we do consider alternate values").  What the
--   paper does fix is the COUNT GIVEN the sizes: one lookup addition per group of `gmul`, so
--   `numWin` is the number of groups, `ceil(mulInBits / wMul)`.  That -- not any particular
--   `(wMul, numWin)` -- is what this guard states.
#guard rep "env: numWin = ceil(mulInBits / wMul), mulInBits = bits + (pieceLen-gSep) + ceil(bits/gSep)
            (main.tex:700-703; estimate_costs.py:170)"
  (let mulInBits :=
     envOf "bits" + (envOf "pieceLen" - envOf "gSep")
       + (envOf "bits" + envOf "gSep" - 1) / envOf "gSep"
   mulInBits ≤ envOf "wMul" * envOf "numWin"
     ∧ envOf "wMul" * (envOf "numWin" - 1) < mulInBits)
-- ★ THE FORMULA REPRODUCES THE SCRIPT'S OWN NUMBER, so it cannot drift into being ours.
#guard rep "env: mulInBits reproduces estimate_costs.py:170 at RSA-2048 (2048, 1024, 1060) = 2086"
  (2048 + (1060 - 1024) + (2048 + 1024 - 1) / 1024 == 2086)
-- ★ REPO CONVENTION, **NOT** A PAPER REQUIREMENT: we additionally choose `wMul | mulInBits`, so
--   the last window does not run off the end of the folded multiplicand into wires the fold has
--   removed.  The paper asks only for coverage; this is ours, and is stated separately so the two
--   cannot be confused.
#guard rep "env (repo convention): the tiling is EXACT -- wMul * numWin = mulInBits"
  (envOf "wMul" * envOf "numWin"
     == envOf "bits" + (envOf "pieceLen" - envOf "gSep")
        + (envOf "bits" + envOf "gSep" - 1) / envOf "gSep")
-- ★ `w` stays BOUND, pinned to `wMul`.  `GExpr.eval` resolves an UNBOUND variable to 0
--   (GateLang.lean:64), so DELETING the key would make any legacy harness run at this environment
--   silently window-free instead of failing.  It is pinned to `wExp + wMul`, the LOOKUP ADDRESS
--   WIDTH, because that is what every live consumer of the name means by it: `gLaRwAtLoaded`
--   passes `(wExp + wMul)` into `gLaRunwayAt`'s `w` slot (:368), and `estimate_costs.py:292`
--   charges `2^(exp_window + mul_window) - 1` for the read.  `Fold/Preservation.shipEnv` reads
--   `.var "w"` out of THIS environment for the whole window-layout column, so this pin is what
--   keeps that column describing the circuit the program builds.
--   ⚠ At the old setting `w = 3 = wExp + wMul = 2 + 1` BY COINCIDENCE, which is why nothing
--   noticed.  `matchedEnvG` and `idealPhysEnvG9` bind `w = wMul` instead; neither is instantiated,
--   and both would need the same correction before they are.
#guard rep "env: w = wExp + wMul (the legacy window name IS the lookup address width)"
  (envOf "w" == envOf "wExp" + envOf "wMul")'''
PATCHES.append((OLD3, NEW3))

# ---- P4: rwLoadedToff harness split
OLD4 = '''    [("wExp",w - 1),("wMul",1),("W",W),("bits",bits),("gSep",gSep),("pieceLen",pieceLen)
    ,("pBase",0),("wBase",4000),("addrZone",5000),("expWire",6000),("recBase",6500)
    ,("numMults",numMults),("numWin",numWin),("tSize",1),("ctrl",9000),("cb",9500)
    -- one block only in the pure COST harness: nA = every exponent bit, so nB = 0 <= nA and
    -- blkBase = 0 for every group.  The correction COUNT is therefore unchanged, which is what
    -- the two cost identities below check.
    ,("nA",numMults * (w - 1))]'''
NEW4 = '''    [("wExp",2),("wMul",w - 2),("W",W),("bits",bits),("gSep",gSep),("pieceLen",pieceLen)
    ,("pBase",0),("wBase",4000),("addrZone",5000),("expWire",6000),("recBase",6500)
    ,("numMults",numMults),("numWin",numWin),("tSize",1),("ctrl",9000),("cb",9500)
    -- one block only in the pure COST harness: nA = every exponent bit, so nB = 0 <= nA and
    -- blkBase = 0 for every group.  The correction COUNT is therefore unchanged, which is what
    -- the two cost identities below check.
    ,("nA",numMults * 2)]'''
PATCHES.append((OLD4, NEW4))

# ---- P5: add w = 5 pins after the existing SHIPPED-modexp guard
OLD5 = '''#guard
  ([(1,1),(2,2),(3,2)] : List (Nat × Nat)).all fun (numMults, numWin) =>
    rep s!"load adds 0 Toffoli at ({numMults},{numWin}): loaded {rwLoadedToff 3 6 6 3 4 numMults numWin} = unloaded {rwModexpToff 3 6 6 3 4 numMults numWin}"
      (rwLoadedToff 3 6 6 3 4 numMults numWin == rwModexpToff 3 6 6 3 4 numMults numWin)'''
NEW5 = '''#guard
  ([(1,1),(2,2),(3,2)] : List (Nat × Nat)).all fun (numMults, numWin) =>
    rep s!"load adds 0 Toffoli at ({numMults},{numWin}): loaded {rwLoadedToff 3 6 6 3 4 numMults numWin} = unloaded {rwModexpToff 3 6 6 3 4 numMults numWin}"
      (rwLoadedToff 3 6 6 3 4 numMults numWin == rwModexpToff 3 6 6 3 4 numMults numWin)

-- AT THE SHIPPED SPLIT: w = 5 = wExp 2 + wMul 3.
#guard
  ([(1,1),(1,3),(2,2),(3,3)] : List (Nat × Nat)).all fun (numMults, numWin) =>
    let got  := rwLoadedToff 5 6 6 3 4 numMults numWin
    let want := numMults * 2 * numWin * rwPredicted 5 6 3 4
    rep s!"SHIPPED SPLIT modexp (wExp=2,wMul=3; numMults={numMults}, numWin={numWin}): .toff = {got} = {want}"
      (got == want)
#guard
  ([(1,1),(2,2),(3,3)] : List (Nat × Nat)).all fun (numMults, numWin) =>
    rep s!"load adds 0 Toffoli at the shipped split ({numMults},{numWin}): loaded {rwLoadedToff 5 6 6 3 4 numMults numWin} = unloaded {rwModexpToff 5 6 6 3 4 numMults numWin}"
      (rwLoadedToff 5 6 6 3 4 numMults numWin == rwModexpToff 5 6 6 3 4 numMults numWin)'''
PATCHES.append((OLD5, NEW5))

# ---- P6: 6c address-width harness
OLD6 = '''    [("wExp",2),("wMul",1),("W",4),("bits",6),("gSep",3),("pieceLen",4)
    ,("srcBase",700),("tgtBase",0),("addrZone",500),("eBase",600),("eWin",0),("m",1),("k",0)
    ,("ctrl",900),("tOff",0),("cb",950)]'''
NEW6 = '''    [("wExp",2),("wMul",3),("W",5),("bits",6),("gSep",3),("pieceLen",4)
    ,("srcBase",700),("tgtBase",0),("addrZone",500),("eBase",600),("eWin",0),("m",1),("k",0)
    ,("ctrl",900),("tOff",0),("cb",950)]'''
PATCHES.append((OLD6, NEW6))
PATCHES.append((
 '  let want := rwPredicted 3 6 3 4                  -- wExp + wMul = 3',
 '  let want := rwPredicted 5 6 3 4                  -- wExp + wMul = 5'))
PATCHES.append((
 '''  rep s!"two-window lookup-add costs {toff} = a 3-bit-address lookup-add {want}, not a 1-bit one"
    (toff == want && toff != rwPredicted 1 6 3 4)''',
 '''  rep s!"two-window lookup-add costs {toff} = a 5-bit-address lookup-add {want}, not a 2-bit one"
    (toff == want && toff != rwPredicted 2 6 3 4)'''))

# ---- P7: 6c m/k negative control
OLD7 = '''      [("wExp",2),("wMul",1),("W",4),("bits",6),("gSep",3),("pieceLen",4)
      ,("srcBase",700),("tgtBase",0),("addrZone",500),("eBase",600),("eWin",m),("m",m),("k",k)
      ,("ctrl",900),("tOff",0),("cb",950)]'''
NEW7 = '''      [("wExp",2),("wMul",3),("W",5),("bits",6),("gSep",3),("pieceLen",4)
      ,("srcBase",700),("tgtBase",0),("addrZone",500),("eBase",600),("eWin",m),("m",m),("k",k)
      ,("ctrl",900),("tOff",0),("cb",950)]'''
PATCHES.append((OLD7, NEW7))

# ---- P8/P9: 6d alternation harnesses (two identical blocks; disambiguated by trailing line)
OLD8 = '''      [("wExp",2),("wMul",1),("W",4),("bits",6),("gSep",3),("pieceLen",4)
      ,("pBase",0),("wBase",20),("addrZone",40),("eBase",400),("eWin",0),("m",m),("pass",pass)
      ,("numWin",2),("tSize",1),("ctrl",900),("cb",950)]
    Circ.writeWires e arrs (instG e (gc "gMultiplyAddRwLoaded"
      [v "wExp", v "wMul", v "W", v "bits", v "gSep", v "pieceLen", v "pBase", v "wBase"
      , v "addrZone", v "eBase", v "eWin", v "m", v "pass", v "numWin", v "tSize", v "ctrl"
      , v "cb"]))
  let intoW (l : List Nat) : Bool := l.any (fun q => 20 ≤ q && q < 38)
  let intoP (l : List Nat) : Bool := l.any (fun q => q < 18)'''
NEW8 = '''      [("wExp",2),("wMul",3),("W",5),("bits",6),("gSep",3),("pieceLen",4)
      ,("pBase",0),("wBase",20),("addrZone",40),("eBase",400),("eWin",0),("m",m),("pass",pass)
      ,("numWin",3),("tSize",1),("ctrl",900),("cb",950)]
    Circ.writeWires e arrs (instG e (gc "gMultiplyAddRwLoaded"
      [v "wExp", v "wMul", v "W", v "bits", v "gSep", v "pieceLen", v "pBase", v "wBase"
      , v "addrZone", v "eBase", v "eWin", v "m", v "pass", v "numWin", v "tSize", v "ctrl"
      , v "cb"]))
  let intoW (l : List Nat) : Bool := l.any (fun q => 20 ≤ q && q < 38)
  let intoP (l : List Nat) : Bool := l.any (fun q => q < 18)'''
PATCHES.append((OLD8, NEW8))

OLD9 = '''      [("wExp",2),("wMul",1),("W",4),("bits",6),("gSep",3),("pieceLen",4)
      ,("pBase",0),("wBase",20),("addrZone",40),("eBase",400),("eWin",0),("m",m),("pass",pass)
      ,("numWin",2),("tSize",1),("ctrl",900),("cb",950)]
    Circ.writeWires e arrs (instG e (gc "gMultiplyAddRwLoaded"
      [v "wExp", v "wMul", v "W", v "bits", v "gSep", v "pieceLen", v "pBase", v "wBase"
      , v "addrZone", v "eBase", v "eWin", v "m", v "pass", v "numWin", v "tSize", v "ctrl"
      , v "cb"]))
  let intoW (l : List Nat) : Bool := l.any (fun q => 20 ≤ q && q < 38)
  rep s!"mult 0 pass 0 writes w'''
NEW9 = '''      [("wExp",2),("wMul",3),("W",5),("bits",6),("gSep",3),("pieceLen",4)
      ,("pBase",0),("wBase",20),("addrZone",40),("eBase",400),("eWin",0),("m",m),("pass",pass)
      ,("numWin",3),("tSize",1),("ctrl",900),("cb",950)]
    Circ.writeWires e arrs (instG e (gc "gMultiplyAddRwLoaded"
      [v "wExp", v "wMul", v "W", v "bits", v "gSep", v "pieceLen", v "pBase", v "wBase"
      , v "addrZone", v "eBase", v "eWin", v "m", v "pass", v "numWin", v "tSize", v "ctrl"
      , v "cb"]))
  let intoW (l : List Nat) : Bool := l.any (fun q => 20 ≤ q && q < 38)
  rep s!"mult 0 pass 0 writes w'''
PATCHES.append((OLD9, NEW9))

for i, (o, n) in enumerate(PATCHES):
    c = s.count(o)
    if c != 1:
        print("PATCH %d NOT UNIQUE (count=%d):\n%s" % (i, c, o[:120]))
        sys.exit(1)
    s = s.replace(o, n)

io.open(DST, "w", encoding="utf-8").write(s)
print("wrote", DST, len(PATCHES), "patches")
