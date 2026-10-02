import FormalRV.Audit.CainXu2026.Semantic.Composition.ProgramProof

def ceilDivN (a b : Nat) : Nat := (a + b - 1) / b
def pieceCountN' (b sep : Nat) : Nat := ceilDivN b sep
def regWidthN' (b sep plen : Nat) : Nat := pieceCountN' b sep * (2 * plen + 1)
def halfLoN (w : Nat) : Nat := w / 2
def halfHiN (w : Nat) : Nat := w - w / 2
def zoneStrideN (we wm : Nat) : Nat :=
  2 * (we + wm) + 2 ^ halfLoN (we + wm) + 2 ^ halfHiN (we + wm)

-- `cxLayout` conjunct by conjunct at `cxProgEnv` (bits=3, gSep=4, pieceLen=5, we=1, wm=1,
--  nm=1, nwm=1, pb=0, wb=22, ab=100, dbb=110, az=200, anz=44, ew=300, rb=310, cw=320, dim=4096)
#eval (regWidthN' 3 4 5, zoneStrideN 1 1)
#eval [ (0 + regWidthN' 3 4 5 ≤ 22 : Bool)
      , (22 + regWidthN' 3 4 5 ≤ 44 : Bool)
      , (44 + regWidthN' 3 4 5 ≤ 200 : Bool)
      , (200 + 1 * zoneStrideN 1 1 ≤ 100 : Bool)
      , (100 + 3 ≤ 110 : Bool)
      , (110 + 3 + 1 ≤ 300 : Bool)
      , (300 + 1 ≤ 310 : Bool)
      , (310 + 1 ≤ 320 : Bool)
      , (320 < 4096 : Bool) ]
