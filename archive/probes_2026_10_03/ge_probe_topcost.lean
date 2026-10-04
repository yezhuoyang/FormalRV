/-
  scripts/ge_probe_topcost.lean — ⚠ PROBE for §24.  Evaluates the CLOSED FORM the top `resource`
  line reduces to, key by key, at the admissible point, so §24's bridge to the five measured
  numerals is checked BEFORE it is written down.  ⚠ A mismatch here is a FINDING, not a typo.
-/
import FormalRV.Audit.GidneyEkera2021.Resource.Logical.Summary.ResourceProof

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 8000000

namespace GeProbeTopCost

open FormalRV.QParamSpec.QParamSpec
open FormalRV.Audit.GidneyEkera2021.ResourceProof

def tT : Nat → Nat := fun j => (7 * j + 3) % 8
def tB : Nat → Nat := fun j => (5 * j + 1) % 8

def toffCosetPrepP (bits cm : Nat) : Nat := cm * (2 * bits) + bits * (2 * bits) + 2 * bits

def cliffCosetPrepP (bits cm nn ninv kv : Nat) : Nat :=
  cm + mulFromLowCliffN bits nn ninv cm
    + (2 * FormalRV.Examples.Grover.Spec.popcN kv bits + 4 * bits)

def tIdealReadP (weV nA mv : Nat) : Nat :=
  2 * ∑ i ∈ Finset.range weV, min (ladderLenN weV nA mv i) 1
def rotIdealReadP (weV nA mv : Nat) : Nat :=
  2 * ∑ i ∈ Finset.range weV, (ladderLenN weV nA mv i - 1)
def cliffIdealReadP (weV nA mv : Nat) : Nat :=
  weV + 2 * ∑ i ∈ Finset.range weV, ladderLenN weV nA mv i
def regWidthP (b g p : Nat) : Nat := (b + g - 1) / g * (2 * p + 1)

-- the point: bits=4 cm=1 N=15 Ninv=15 wExp=2 wMul=2 W=2 gSep=2 pieceLen=2
--            numMults=2 numWinMul=2 tSize=4 nA=4
def bits := 4
def cm := 1
def nn := 15
def ninv := 15
def weV := 2
def wmV := 2
def Wv := 2
def gg := 2
def pp := 2
def nm := 2
def nwm := 2
def tsz := 4
def nA := 4

#eval (2 * toffCosetPrepP bits cm + toffLaChainN weV wmV bits gg pp nm nwm)   -- expect toff 296
#eval (7 * (2 * toffCosetPrepP bits cm + toffLaChainN weV wmV bits gg pp nm nwm)
       + ∑ m ∈ Finset.range nm, tIdealReadP weV nA m)                          -- expect t 2078
#eval ((((((cliffCosetPrepP bits cm nn ninv 1 + cliffCosetPrepP bits cm nn ninv 0)
             + nm * weV) + 1)
           + modExpCliffN weV wmV Wv bits gg pp nm nwm tsz tT tB)
         + ∑ m ∈ Finset.range nm, cliffIdealReadP weV nA m)
       + 2 * nm * weV)                                                          -- expect cliff 1937
#eval (∑ m ∈ Finset.range nm, rotIdealReadP weV nA m)                           -- expect rot 6
#eval ((measLaChainN weV wmV Wv nm nwm + nm * weV) + regWidthP bits gg pp)       -- expect meas 166

-- the pieces, so a mismatch can be attributed rather than guessed at
#eval (toffCosetPrepP bits cm, toffLaChainN weV wmV bits gg pp nm nwm,
       measLaChainN weV wmV Wv nm nwm, regWidthP bits gg pp)
#eval (cliffCosetPrepP bits cm nn ninv 1, cliffCosetPrepP bits cm nn ninv 0,
       modExpCliffN weV wmV Wv bits gg pp nm nwm tsz tT tB)
#eval ((List.range nm).map (fun m => (tIdealReadP weV nA m, rotIdealReadP weV nA m,
                                      cliffIdealReadP weV nA m)))

-- zero-table readings, for the `*_sees_the_table` control
#eval modExpCliffN weV wmV Wv bits gg pp nm nwm tsz (fun _ => 0) (fun _ => 0)
#eval ((((((cliffCosetPrepP bits cm nn ninv 1 + cliffCosetPrepP bits cm nn ninv 0)
             + nm * weV) + 1)
           + modExpCliffN weV wmV Wv bits gg pp nm nwm tsz (fun _ => 0) (fun _ => 0))
         + ∑ m ∈ Finset.range nm, cliffIdealReadP weV nA m)
       + 2 * nm * weV)

end GeProbeTopCost
