/-
  scripts/probes/QCLASymbolicCostRSA.lean — the RSA-2048 Toffoli count, by SYMBOLIC AST WALK.

  Run:  lake env lean scripts/probes/QCLASymbolicCostRSA.lean

  ## Why this is a script and not a `#guard`

  The walk below takes minutes, so it cannot sit in the build.  It is the AST-level confirmation of
  the closed forms that `Audit/CainXu2026/QCLARecompilation.lean` `#guard`s on a small grid and then
  evaluates at RSA-2048 — the same discipline `GE2021Paper.rwPredicted` uses for the ripple circuit.

  ## Why it is slow, and what that says about which program is parametric

  It is NOT the carry-lookahead adder.  `qclaInPlace` has ONE symbolic cost expression, valid at
  every width, and evaluating it is instant at any `n` — see §1, which prices a MILLION-bit adder
  in the time it takes to price a 16-bit one.

  The cost is GE2021's `unaryQROMSegCoh`, which RECURSES on its address depth `w`.  `pevalAt` must
  fold the recursion's `ite (d ≠ 0)` guard to terminate, so the term grows as `2^w`; at `w = 10`
  that is 1024 unrolled leaves per lookup.  This is a documented, pre-existing scope limit of the
  symbolic walk, stated in `Shor/Program/CostSymDemo.lean`:

      "Recursion at symbolic depth: OUT OF SCOPE, and inherently so … No finite tree walk can
       produce a closed form for a recursion whose DEPTH is a parameter — that needs a recurrence,
       or the closed form the repo already proves (`tcount_unaryQROMAt = 7 * (2^d - 1)`).
       … hand-proved closed forms at recursive leaves, machine-derived parametric sums above them."

  So the honest factoring, which is what this script performs:

    * ONE lookup-addition at FULL RSA-2048 width  → symbolic AST walk           (§2, minutes)
    * the fold above it (`numMults · 2 · numWin`) → structural, `#guard`ed on a grid in the audit
      module and in `GE2021Paper` §3d/§3e; folding it numerically here would mean 514 140
      interpreter iterations for no extra information.

  ## Measured (2026-08-04)

      one lookup-addition, ripple, w=10 bits=2048 c_sep=1024 pieceLen=1060 :   5 315
      one lookup-addition, QCLA,  same parameters                          :  22 115
      lookup-additions in the RSA-2048 modexp                              : 514 140
      ⇒ modexp Toffolis, ripple                                            : 2 732 654 100
      ⇒ modexp Toffolis, QCLA                                              : 11 370 206 100   (4.16×)

  Both per-kernel figures agree EXACTLY with the closed forms `GE2021Paper.rwPredicted` and
  `QCLARecompilation.rwPredictedQCLA` evaluated at the same parameters — so the closed forms are
  the AST walk, at RSA-2048 width, not merely at the grid where they were fitted.
-/
import FormalRV.Shor.Program.GE2021QCLA
import FormalRV.Shor.Program.CostSym

open FormalRV.Shor.Program
open FormalRV.Shor.Program.GateLang
open FormalRV.Shor.Program.QCLA
open FormalRV.Shor.Program.GidneyPrograms (arrs)
open GExpr Circ

/-! ## §1. The carry-lookahead adder IS parametric — one expression, any width. -/

def qclaSym : Option CostExpr :=
  (Circ.expand qclaGadgets 12
    (Circ.call "qclaInPlace"
      [var "n", var "lg", var "qa", var "qb", var "st", var "qz", var "qx"])).costSym

def adderEnv (n : Nat) : VarEnv :=
  [("n",n),("lg",lgOf n),("qa",0),("qb",n),("st",1),("qz",2*n),("qx",3*n+1)]

-- Instant at every width, including a million bits.  No unrolling: the loop bounds stay `GExpr`s
-- and `CostExpr.sum` binds the index.
#eval qclaSym.map fun ce =>
  [16, 1060, 2048, 65536, 1048576].map fun n => (n, (CostExpr.evalFast (adderEnv n) [] ce).toff)

/-! ## §2. One lookup-addition at full RSA-2048 width, both adders. -/

def laCall : Circ := Circ.call "gLaRunwayAt"
  [var "w", var "W", var "bits", var "gSep", var "pieceLen", var "addrBase", var "ancBase"
  , var "ppLow", var "ppHigh", var "q", var "ctrl", var "tOff", var "cb"]

def laEnv (w W bits gSep pieceLen : Nat) : VarEnv :=
  [("w",w),("W",W),("bits",bits),("gSep",gSep),("pieceLen",pieceLen)
  ,("addrBase",400000),("ancBase",410000),("ppLow",420000),("ppHigh",430000)
  ,("q",0),("ctrl",500000),("tOff",3),("cb",600000)]

/-- RSA-2048: `w = g_exp + g_mul = 10`, `bits = 2048`, `c_sep = 1024`,
    `pieceLen = c_sep + c_pad = 1060`. -/
def rsaLa : VarEnv := laEnv 10 2048 2048 1024 1060

def symToff (genv : GadgetEnv) (e : VarEnv) : Option Nat :=
  ((Circ.pevalAt genv arrs e 200 laCall).costSym).map fun ce => (CostExpr.evalFast e arrs ce).toff

-- ripple:  expect `some 5315`   (= GE2021Paper.rwPredicted 10 2048 1024 1060)
#eval symToff GE2021Paper.env rsaLa

-- QCLA:    expect `some 22115`  (= QCLARecompilation.rwPredictedQCLA 10 2048 1024 1060)
#eval symToff (GE2021QCLA.qclaEnv (lgOf 1060) 700000) rsaLa

/-! ## §3. The totals, from the walked kernel and the `#guard`ed fold arity. -/

#eval ( ("ripple", 5315 * GE2021Paper.rwLookupAddCount)
      , ("qcla",  22115 * GE2021Paper.rwLookupAddCount)
      , ("ratio %", 22115 * 100 / 5315) )
