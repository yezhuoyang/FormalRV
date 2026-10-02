/-
  scripts/ProbeCxAxis2After.lean — AXIS 2, AFTER.  The CORRECTED line against the circuit.

  ⚠ `Audit/CainXu2026/ResourceProof.lean`'s mirrors are STALE by construction after the `.prog`
  edit (`cliffPPReleaseN` still says `3*`, `cliffUnlookupN` still omits the `3*`), and I do not own
  that file.  So the corrected line is re-transcribed HERE, from the corrected `.prog` text, and
  every UNCHANGED summand is reused from the shipped mirrors rather than re-derived.

  ⚠ The circuit half is unaffected by the edit — only `define`s moved, no gadget body — so the
  stale `cxGadgets`/`cxProgC` oleans still carry the right circuit.
-/
import FormalRV.Audit.CainXu2026.Resource.Logical.Summary.ResourceProof

open FormalRV.QParam
open FormalRV.Shor.Program.GateLang
open FormalRV.Audit.CainXu2026.ProgramProof
open FormalRV.Audit.CainXu2026.ResourceProof

/-! ### the corrected line, transcribed from the corrected `.prog` -/

def cliffPPReleaseFix (k : Nat) : Nat := 5 * toffPPN k + k + 1

def cliffUnlookupFix (tbf : ℕ → ℕ) (ww w tOff : Nat) : Nat :=
  ((((2 * ww + cliffPPN (halfLoN w)) + cliffPPN (halfHiN w)) + cliffPPReleaseFix (halfLoN w))
      + cliffPPReleaseFix (halfHiN w)) + 3 * czUnlookupN tbf ww w tOff

def cliffLookupAddFix (tf tbf : ℕ → ℕ) (w ww b sep plen tOff : Nat) : Nat :=
  (cliffQROMN tf w ww 0 tOff + pieceCountN b sep * (6 * plen - 7)) + cliffUnlookupFix tbf ww w tOff

def cliffLaChainFix (tf tbf : ℕ → ℕ) (we wm ww b sep plen nm nwm ts : Nat) : Nat :=
  ∑ m ∈ Finset.range nm, ∑ p ∈ Finset.range 2, ∑ k ∈ Finset.range nwm,
    ((2 * we + 2 * wm)
      + cliffLookupAddFix tf tbf (we + wm) ww b sep plen (((2 * m + p) * nwm + k) * ts))

/-- `cxTopCost` with ONLY the `cliffLaChain` summand replaced. -/
def cxTopCliffFix (tf tbf : ℕ → ℕ)
    (bits cm nn ninv gSep pieceLen wExp wMul W numMults numWinMul tSize nA : Nat) : Nat :=
  (((((cxCosetCliffN bits cm nn ninv 1 + cxCosetCliffN bits cm nn ninv 0)
        + numMults * wExp) + 1)
      + cliffLaChainFix tf tbf wExp wMul W bits gSep pieceLen numMults numWinMul tSize)
    + ∑ m ∈ Finset.range numMults, cliffIdealReadN wExp nA m)
  + 2 * numMults * wExp

/-! ### the circuit -/

def envAt (bits cm nn ninv gSep pieceLen lgPiece wExp wMul W numMults numWinMul tSize nA
    recSlots : Nat) : VarEnv :=
  [ ("bits", bits), ("cm", cm), ("N", nn), ("Ninv", ninv), ("gSep", gSep)
  , ("pieceLen", pieceLen), ("lgPiece", lgPiece), ("wExp", wExp), ("wMul", wMul), ("W", W)
  , ("numMults", numMults), ("numWinMul", numWinMul), ("tSize", tSize), ("nA", nA)
  , ("pBase", 0), ("wBase", 22), ("accBase", 300), ("addBase", 310)
  , ("ancZone", 44), ("addrZone", 200), ("expWire", 320), ("recBase", 330), ("ctrlWire", 340)
  , ("dim", 4096), ("recSlots", recSlots) ]

/-- circuit ‖ OLD line ‖ NEW line, all five keys on the circuit, `clifford` on both lines. -/
def row (tf tbf : ℕ → ℕ) (aenv : ArrEnv) (fuel : Nat)
    (bits cm nn ninv gSep pieceLen lgPiece wExp wMul W numMults numWinMul tSize nA recSlots : Nat)
    : Option Cost × Nat × Nat :=
  let e := envAt bits cm nn ninv gSep pieceLen lgPiece wExp wMul W numMults numWinMul tSize nA
             recSlots
  ( Circ.cost? e aenv (elabAt cxGadgets aenv fuel e cxProgC)
  , (cxTopCost tf tbf bits cm nn ninv gSep pieceLen lgPiece wExp wMul W numMults numWinMul
       tSize nA).cliff
  , cxTopCliffFix tf tbf bits cm nn ninv gSep pieceLen wExp wMul W numMults numWinMul tSize nA )

/-- the `wMul` × `numMults` grid at `nA = 1` (AXIS 1 silent), zero tables. -/
def sweep (fuel wMul numMults : Nat) : Nat × Nat × (Option Cost × Nat × Nat) :=
  (wMul, numMults,
   row (fun _ => 0) (fun _ => 0) [] fuel 4 2 9 9 4 4 2 1 wMul 1 numMults
     ((4 + wMul - 1) / wMul) 2 1 512)

#eval sweep 44 1 1
#eval sweep 44 2 1
#eval sweep 60 3 1
#eval sweep 44 1 3
#eval sweep 44 2 3
#eval sweep 60 3 3

-- ── the admissible point (`nA = 3`: AXIS 1 is LIVE, so `t`/`rot` still diverge — `cliff` is mine)
#eval row (fun _ => 0) (fun _ => 0) [] 44 4 2 9 9 4 4 2 1 2 1 3 2 2 3 120

-- ── ★ a NONZERO `Tbar` end-to-end: exercises `3*czUnlookup` at the whole-program level.
--    `T ≡ 0` keeps `cliffQROM`'s table Σ out of the way; `Tbar ≡ 1` then `≡ 3`.
#eval row (fun _ => 0) (fun _ => 1) [("T", fun _ => 0), ("Tbar", fun _ => 1)] 44
        4 2 9 9 4 4 2 1 2 1 1 2 2 1 512
#eval row (fun _ => 0) (fun _ => 3) [("T", fun _ => 0), ("Tbar", fun _ => 3)] 44
        4 2 9 9 4 4 2 1 2 1 3 2 2 1 512
#eval row (fun _ => 0) (fun _ => 3) [("T", fun _ => 0), ("Tbar", fun _ => 3)] 60
        4 2 9 9 4 4 2 1 3 1 3 2 2 1 512

-- ── ⚠ WHICH EXISTING PINS SURVIVE?  Both `cxTopCost_at_the_point` (§21h) and
--    `cxTopCost_sees_the_table` sit at `wMul = 1` (⇒ `w = 2`, `toffPP(1) = 0`) with `Tbar ≡ 0`
--    (⇒ `czUnlookup = 0`), so the correction is IDENTICALLY ZERO there.  MEASURED, not argued:
--    old ‖ new must be equal in all three rows.
#eval ((cxTopCost (fun _ => 0) (fun _ => 0) 3 2 3 3 4 5 2 1 1 1 1 1 2 1).cliff,
       cxTopCliffFix (fun _ => 0) (fun _ => 0) 3 2 3 3 4 5 1 1 1 1 1 2 1)
#eval ((cxTopCost (fun _ => 1) (fun _ => 0) 3 2 3 3 4 5 2 1 1 1 1 1 2 1).cliff,
       cxTopCliffFix (fun _ => 1) (fun _ => 0) 3 2 3 3 4 5 1 1 1 1 1 2 1)
