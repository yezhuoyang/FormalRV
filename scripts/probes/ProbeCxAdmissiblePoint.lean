import FormalRV.Audit.CainXu2026.Semantic.Composition.ProgramProof

open FormalRV.QParam
open FormalRV.Shor.Program.GateLang
open FormalRV.Audit.CainXu2026.ProgramProof

/-! ℕ models of the `define`s the program's `requires` mentions, transcribed from
    `CainXu2026.prog:138-253`.  MEASUREMENT ONLY — the obligation is the parse. -/

def ceilDivN (a b : Nat) : Nat := (a + b - 1) / b
def pieceCountN' (b sep : Nat) : Nat := ceilDivN b sep
def regWidthN' (b sep plen : Nat) : Nat := pieceCountN' b sep * (2 * plen + 1)
def halfLoN (w : Nat) : Nat := w / 2
def halfHiN (w : Nat) : Nat := w - w / 2
def zoneStrideN (we wm : Nat) : Nat :=
  2 * (we + wm) + 2 ^ halfLoN (we + wm) + 2 ^ halfHiN (we + wm)
def measLookupAddN (w ww : Nat) : Nat :=
  2 ^ w - 1 + ww + 2 ^ halfLoN w - halfLoN w - 1 + 2 ^ halfHiN w - halfHiN w - 1
def measLaChainN' (we wm ww nm nwm : Nat) : Nat := 2 * nm * nwm * measLookupAddN (we + wm) ww
def ehFactorHighN (d nn : Nat) : Nat := (d + Nat.sqrt (d * d - 4 * nn)) / 2
def ehFactorLowN (d nn : Nat) : Nat := (d - Nat.sqrt (d * d - 4 * nn)) / 2
def ehRootEqN (p d nn : Nat) : Bool := p * p + nn == d * p

/-- the arithmetic half of `spec cainxu2026`'s `requires` (no layout) -/
def cxReqArith (bits : Nat) (cm : Nat) (nn : Nat) (ninv : Nat) (gSep : Nat) (pieceLen : Nat)
    (lgPiece : Nat) (wExp : Nat) (wMul : Nat) (W : Nat) (numMults : Nat) (numWinMul : Nat)
    (tSize : Nat) (nA : Nat) (ehM : Nat) (ehL : Nat) (ehD : Nat) (recSlots : Nat) : Bool :=
  (0 < wExp) && (0 < wMul) && (0 < numMults) && (0 < numWinMul) && (0 < nA)
  && (nA % wExp == 0)
  && (0 < cm) && (cm ≤ bits)
  && (0 < gSep) && (2 < pieceLen) && (gSep ≤ pieceLen)
  && (2 ^ lgPiece ≤ pieceLen) && (pieceLen < 2 * 2 ^ lgPiece)
  && (nn % 2 == 1) && (nn < 2 ^ bits) && (nn * ninv % 2 ^ bits == 1) && (ninv < 2 ^ bits)
  && (tSize == 2 ^ W) && (0 < W)
  && (numWinMul * wMul ≥ pieceCountN' bits gSep * pieceLen)
  && (numWinMul == ceilDivN (pieceCountN' bits gSep * pieceLen) wMul)
  && (recSlots == measLaChainN' wExp wMul W numMults numWinMul + numMults * wExp
                    + regWidthN' bits gSep pieceLen)
  && (2 ≤ ehM) && (ehD < 2 ^ ehM)
  && (nA == ehL + ehM) && (numMults * wExp - nA == ehL)
  && (4 * nn ≤ ehD * ehD)
  && ehRootEqN (ehFactorHighN ehD nn) ehD nn
  && ehRootEqN (ehFactorLowN ehD nn) ehD nn
  && (1 < ehFactorLowN ehD nn)

/-- the layout half -/
def cxReqLayout (bits : Nat) (gSep : Nat) (pieceLen : Nat) (wExp : Nat) (wMul : Nat)
    (numMults : Nat) (numWinMul : Nat) (pb : Nat) (wb : Nat) (ab : Nat) (dbb : Nat) (az : Nat)
    (anz : Nat) (ew : Nat) (rb : Nat) (cw : Nat) (dim : Nat) : Bool :=
  (pb + regWidthN' bits gSep pieceLen ≤ wb)
  && (wb + regWidthN' bits gSep pieceLen ≤ anz)
  && (anz + regWidthN' bits gSep pieceLen ≤ az)
  && (az + numWinMul * zoneStrideN wExp wMul ≤ ab)
  && (ab + bits ≤ dbb) && (dbb + bits + 1 ≤ ew)
  && (ew + numMults * wExp ≤ rb) && (rb + numMults * wExp ≤ cw) && (cw < dim)

-- ── 1.  THE POINT §21h WELDS AT.  `ehM=2, ehL=0, ehD=3` is the most generous reading of the
--        `eh*` block at `nA = 1`; every choice fails.  Expected: false.
#eval cxReqArith 3 2 3 3 4 5 2 1 1 1 1 1 2 1  2 0 3  64
#eval cxReqLayout 3 4 5 1 1 1 1  0 22 100 110 200 44 300 310 320 4096

-- ── 2.  WHICH CONJUNCTS FAIL AT THAT POINT (the three §21i names, plus the `eh` block)
#eval (1 * 1 ≥ pieceCountN' 3 4 * 5,                        -- numWinMul*wMul ≥ pieceCount*pieceLen
       1 == ceilDivN (pieceCountN' 3 4 * 5) 1,              -- numWinMul = ceilDiv(...)
       64 == measLaChainN' 1 1 1 1 1 + 1 * 1 + regWidthN' 3 4 5)  -- recSlots

-- ── 3.  ⚠ A FOURTH FAILING CONJUNCT §21i DID NOT NAME: `1 < ehFactorLow(ehD, N)` forces `N` to
--        be an odd COMPOSITE with BOTH factors > 1.  `N = 3` is PRIME, so NO `ehD` works.
#eval (List.range 64).filter (fun d =>
        4 * 3 ≤ d * d && ehRootEqN (ehFactorLowN d 3) d 3 && 1 < ehFactorLowN d 3)
#eval (List.range 64).filter (fun d =>
        4 * 9 ≤ d * d && ehRootEqN (ehFactorLowN d 9) d 9 && 1 < ehFactorLowN d 9)
#eval (List.range 64).filter (fun d =>
        4 * 15 ≤ d * d && ehRootEqN (ehFactorLowN d 15) d 15 && 1 < ehFactorLowN d 15)
#eval (ehFactorLowN 6 9, ehFactorHighN 6 9)

-- ── 4.  THE SMALLEST ADMISSIBLE POINT I COULD FIND (arithmetic half), and its sub-counts
#eval (measLaChainN' 1 2 1 3 2, regWidthN' 4 4 4, zoneStrideN 1 2, measLookupAddN 3 1)
#eval cxReqArith 4 2 9 9 4 4 2 1 2 1 3 2 2 3  3 0 6  120
#eval cxReqLayout 4 4 4 1 2 3 2  0 22 300 310 200 44 320 330 340 4096

-- ── 5.  A SWEEP OVER THE ARITHMETIC HALF ONLY, ranked by the QROM address count `2^(wExp+wMul)`
#eval
  let pts := do
    let bits ← [3, 4, 5]
    let nn ← [3, 9, 15, 21, 25, 27]
    let gSep ← [3, 4, 5]
    let pieceLen ← [3, 4, 5]
    let lgPiece ← [1, 2]
    let wExp ← [1, 2, 3]
    let wMul ← [1, 2, 3, 4, 5]
    let numMults ← [1, 2, 3]
    let numWinMul ← [1, 2, 3, 4]
    let ehM ← [2, 3, 4]
    let ehL ← [0, 1]
    let ehD ← List.range 16
    let ninv := (List.range (2 ^ bits)).find? (fun v => nn * v % 2 ^ bits == 1)
    let nA := ehL + ehM
    guard ninv.isSome
    guard (cxReqArith bits 1 nn ninv.get! gSep pieceLen lgPiece wExp wMul 1 numMults numWinMul
             2 nA ehM ehL ehD
             (measLaChainN' wExp wMul 1 numMults numWinMul + numMults * wExp
               + regWidthN' bits gSep pieceLen))
    pure (2 ^ (wExp + wMul), numMults * numWinMul, bits, nn, gSep, pieceLen, wExp, wMul,
          numMults, numWinMul)
  (pts.length,
   pts.foldl (fun acc p => if (p.1, p.2.1) < (acc.1, acc.2.1) then p else acc)
     (100000, 100000, 0, 0, 0, 0, 0, 0, 0, 0))
