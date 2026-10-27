import FormalRV.Audit.GidneyEkera2021.Semantic.Compilation.ArtifactIsTheCompilation
import FormalRV.Descent.Passes.Admit.AdmitContract

/-!
# GE2021 admission contracts

One `Contract` per gadget of `GE2021.prog`: a precondition on its formals, and a rank that
bounds its call depth.  `Q` is the quantum width (every gate and measured qubit lies below it)
and `D` the data width (every record lies in `[Q, D)`).  Every call is identity-placed, so every
precondition fixes the placement offset to `0`.
-/

set_option autoImplicit false

namespace FormalRV.Audit.GidneyEkera2021.Compilation.Admission

open FormalRV.Shor.Program.GateLang FormalRV.QParamPPM FormalRV.Descent.Passes

/-- The value a name has in an environment. -/
abbrev val (env : VarEnv) (x : String) : Nat := FormalRV.Symbolic.ScalarEnv.get env x

/-- Two wire intervals `[a, a + n)` and `[b, b + m)` are disjoint. -/
def Disj (a n b m : Nat) : Prop := a + n ≤ b ∨ b + m ≤ a

/-- A position register's `j`-th wire: `segStride` per segment of `segLen`, `posStride` within. -/
def pos (pb ps sl ss j : Nat) : Nat := pb + ss * (j / sl) + ps * (j % sl)

/-- The records one runway lookup-add writes. -/
def span (w W : Nat) : Nat :=
  2 ^ w - 1 + W + (2 ^ (w / 2) - w / 2 - 1) + (2 ^ (w - w / 2) - (w - w / 2) - 1)

/-- One address zone: address, ancilla, and the two phase-product registers. -/
def zone (w : Nat) : Nat := 2 * w + 2 ^ (w / 2) + 2 ^ (w - w / 2)

variable (Q D : Nat)

/-! ## Preconditions -/

def preCell (a b c : Nat) : Prop := a < Q ∧ b < Q ∧ c < Q ∧ a ≠ b ∧ a ≠ c ∧ b ≠ c

def preAdder (n acc add : Nat) : Prop := acc + n ≤ Q ∧ add + n + 1 ≤ Q ∧ Disj acc n add (n + 1)

def preMasked (ctrl add n : Nat) : Prop := add + n ≤ Q ∧ ctrl < Q ∧ Disj ctrl 1 add n

def preCascade (n cs cb ts tb : Nat) : Prop :=
  ∀ i < n, cb + cs * i < Q ∧ tb + ts * i < Q ∧ cb + cs * i ≠ tb + ts * i

def preMulAcc (bits src acc add : Nat) : Prop :=
  preAdder Q bits acc add ∧ src + bits ≤ Q ∧ Disj src bits add bits

def preMulAccLow (bits low src acc add : Nat) : Prop :=
  preAdder Q bits acc add ∧ src + low ≤ Q ∧ Disj src low add bits

def preMulFromLow (bits low reg acc add : Nat) : Prop :=
  low ≤ bits ∧ preAdder Q bits acc add ∧ reg + bits ≤ Q ∧ Disj reg bits add (bits + 1) ∧
    Disj reg bits acc bits

def preCopy (w yb j ab : Nat) : Prop := yb + j * w + w ≤ Q ∧ ab + w ≤ Q ∧ Disj (yb + j * w) w ab w

def prePP (k ab pp : Nat) : Prop := 1 ≤ k ∧ pp + 2 ^ k ≤ Q ∧ ab + k ≤ Q ∧ Disj ab k pp (2 ^ k)

def prePPR (k ab pp cb : Nat) : Prop :=
  pp + 2 ^ k ≤ Q ∧ ab + k ≤ Q ∧ Disj ab k pp (2 ^ k) ∧ Q ≤ cb ∧ cb + (2 ^ k - k - 1) ≤ D

def preFlips (kL kH lo hi : Nat) : Prop :=
  lo + 2 ^ kL ≤ Q ∧ hi + 2 ^ kH ≤ Q ∧ Disj lo (2 ^ kL) hi (2 ^ kH)

def preParity (W kL kH lo hi cb : Nat) : Prop := preFlips Q kL kH lo hi ∧ Q ≤ cb ∧ cb + W ≤ D

def prePhaseup (W pb ps sl ss kL kH lo hi cb : Nat) : Prop :=
  (∀ j < W, pos pb ps sl ss j < Q) ∧ preFlips Q kL kH lo hi ∧ Q ≤ cb ∧ cb + W ≤ D

def preUnlookup (W pb ps sl ss w ab lo hi cb : Nat) : Prop :=
  2 ≤ w ∧ ab + w ≤ lo ∧ lo + 2 ^ (w / 2) ≤ hi ∧ hi + 2 ^ (w - w / 2) ≤ Q ∧
    (∀ j < W, pos pb ps sl ss j < Q) ∧ Q ≤ cb ∧
    cb + W + (2 ^ (w / 2) - w / 2 - 1) + (2 ^ (w - w / 2) - (w - w / 2) - 1) ≤ D

def preQROM (d W ab anc pb ps sl ss ctrl cb : Nat) : Prop :=
  ctrl < Q ∧ ab + d ≤ Q ∧ anc + d ≤ Q ∧ Disj ab d anc d ∧ Disj ctrl 1 ab d ∧ Disj ctrl 1 anc d ∧
    (∀ j < W, pos pb ps sl ss j < Q ∧ pos pb ps sl ss j ≠ ctrl ∧
      Disj (pos pb ps sl ss j) 1 anc d) ∧
    Q ≤ cb ∧ cb + (2 ^ d - 1) ≤ D

/-- The number of runway pieces, `⌈bits / gSep⌉`. -/
def pieces (bits gSep : Nat) : Nat := (bits + gSep - 1) / gSep

/-- A work register: `P` pieces of `pieceLen` wires (a piece's `gSep` data wires, then its runway),
then `P` carry wires.  The lookup output area at `outBase`, shared by the fold and the runway adder,
has the same width. -/
def regW (bits gSep pieceLen : Nat) : Nat := pieces bits gSep * (pieceLen + 1)

/-- The runway layout: pieces of `gSep` data wires, each followed by its runway, and a table word
no wider than the pieces' data. -/
def Runway (W bits gSep pieceLen : Nat) : Prop :=
  0 < gSep ∧ gSep ≤ pieceLen ∧ 0 < bits ∧ W ≤ gSep * pieces bits gSep

/-- A lookup-add: the table word goes to the output area at `ob`, and the runway adder adds it
into the data pieces of the register at `rb`. -/
def preRunwayAt (w W bits gSep pieceLen ab anc lo hi rb ob ctrl cb : Nat) : Prop :=
  Runway W bits gSep pieceLen ∧ 2 ≤ w ∧ anc = ab + w ∧ lo = ab + 2 * w ∧ hi = lo + 2 ^ (w / 2) ∧
    hi + 2 ^ (w - w / 2) ≤ ctrl ∧ rb + pieces bits gSep * pieceLen ≤ ob ∧
    ob + regW bits gSep pieceLen ≤ ab ∧ ctrl < Q ∧ Q ≤ cb ∧ cb + span w W ≤ D

def preRunwayAdd (bits gSep pieceLen rb ob : Nat) : Prop :=
  0 < gSep ∧ rb + pieces bits gSep * pieceLen ≤ ob ∧ ob + regW bits gSep pieceLen ≤ Q

def preLaRwAt (wExp wMul W bits gSep pieceLen src tgt ob zn eb ew ctrl cb : Nat) : Prop :=
  Runway W bits gSep pieceLen ∧ 2 ≤ wExp + wMul ∧ src + regW bits gSep pieceLen ≤ ob ∧
    tgt + regW bits gSep pieceLen ≤ ob ∧ ob + regW bits gSep pieceLen ≤ zn ∧
    zn + zone (wExp + wMul) ≤ eb ∧
    eb + ew * wExp + wExp ≤ ctrl ∧ ctrl < Q ∧ Q ≤ cb ∧ cb + span (wExp + wMul) W ≤ D

/-- The multiplication layout: two work registers, the shared output area, then one address
zone, then the exponent window, all below the control. -/
def Geo (wExp wMul W bits gSep pieceLen pB wB ob zn eb ew ctrl : Nat) : Prop :=
  Runway W bits gSep pieceLen ∧ 2 ≤ wExp + wMul ∧ pB + regW bits gSep pieceLen ≤ wB ∧
    wB + regW bits gSep pieceLen ≤ ob ∧ ob + regW bits gSep pieceLen ≤ zn ∧
    zn + zone (wExp + wMul) ≤ eb ∧ eb + ew * wExp + wExp ≤ ctrl ∧ ctrl < Q

def preMulAdd (wExp wMul W bits gSep pieceLen pB wB ob zn eb ew nw ctrl cb : Nat) : Prop :=
  Geo Q wExp wMul W bits gSep pieceLen pB wB ob zn eb ew ctrl ∧ Q ≤ cb ∧
    cb + nw * span (wExp + wMul) W ≤ D

def preMult (wExp wMul W bits gSep pieceLen pB wB ob zn eb ew nw ctrl cb : Nat) : Prop :=
  Geo Q wExp wMul W bits gSep pieceLen pB wB ob zn eb ew ctrl ∧ Q ≤ cb ∧
    cb + 2 * (nw * span (wExp + wMul) W) ≤ D

def preModExp (wExp wMul W bits gSep pieceLen pB wB ob zn ew nm nw ctrl cb : Nat) : Prop :=
  Runway W bits gSep pieceLen ∧ 2 ≤ wExp + wMul ∧ pB + regW bits gSep pieceLen ≤ wB ∧
    wB + regW bits gSep pieceLen ≤ ob ∧ ob + regW bits gSep pieceLen ≤ zn ∧
    zn + zone (wExp + wMul) ≤ ew ∧ ew + nm * wExp ≤ ctrl ∧ ctrl < Q ∧ Q ≤ cb ∧
    cb + nm * (2 * (nw * span (wExp + wMul) W)) ≤ D

/-- Moving `n` wires from `base` up by `s`. -/
def preShiftUp (n s base : Nat) : Prop := 0 < s ∧ base + n + s ≤ Q

/-- Subtracting a runway: `cm` runway wires at `rb`, an `n`-wire operand at `ub`, and the adder's
`n + 1`-wire scratch at `ab`. -/
def preSubRunway (n cm rb ub ab : Nat) : Prop :=
  rb + cm ≤ ub ∧ ub + n ≤ Q ∧ ab + n + 1 ≤ Q ∧ cm ≤ n + 1 ∧ Disj rb cm ab (n + 1) ∧
    Disj ub n ab (n + 1)

/-- Inserting the runways into a `bits + cm`-wire coset register at `reg`, which then fills `P`
pieces of `gSep + cm` wires; `add` is the adder's scratch. -/
def preInsert (bits cm gSep reg add : Nat) : Prop :=
  0 < cm ∧ 0 < gSep ∧ reg + pieces bits gSep * (gSep + cm) ≤ Q ∧ add + bits + cm + 1 ≤ Q ∧
    Disj reg (pieces bits gSep * (gSep + cm)) add (bits + cm + 1)

/-- Folding one runway: `cm` runway wires at `rb`, the next piece's `cm + 1` low wires at `acc`,
the carry wire `z`, and the adder's scratch at `add`. -/
def preFoldOne (cm rb acc z add : Nat) : Prop :=
  rb + cm ≤ Q ∧ acc + cm + 1 ≤ Q ∧ add + cm + 2 ≤ Q ∧ z < Q ∧ Disj acc (cm + 1) add (cm + 2) ∧
    Disj rb cm add (cm + 2) ∧ Disj z 1 acc (cm + 1) ∧ Disj z 1 add (cm + 2)

/-- Folding all the runways of the register at `R`, the adder's scratch at `ob`. -/
def preFold (bits gSep pieceLen R ob : Nat) : Prop :=
  0 < gSep ∧ gSep ≤ pieceLen ∧ R + regW bits gSep pieceLen ≤ ob ∧
    ob + (pieceLen - gSep) + 2 ≤ Q

/-- Copying a window of the folded register at `R` to the address at `ab`. -/
def preCopyFolded (bits gSep pieceLen R wMul ab : Nat) : Prop :=
  0 < bits ∧ 0 < gSep ∧ gSep ≤ pieceLen ∧ R + regW bits gSep pieceLen ≤ Q ∧ ab + wMul ≤ Q ∧
    Disj R (regW bits gSep pieceLen) ab wMul

def preExpMeas (wExp ew nm cb : Nat) : Prop :=
  ew + nm * wExp ≤ Q ∧ Q ≤ cb ∧ cb + nm * wExp ≤ D

def preReadout (bits gSep pieceLen pB wB nm cb : Nat) : Prop :=
  pB + nm % 2 * (wB - pB) + (bits + gSep - 1) / gSep * (pieceLen + 1) ≤ Q ∧ Q ≤ cb ∧
    cb + (bits + gSep - 1) / gSep * (pieceLen + 1) ≤ D

/-! ## The contract table -/

/-- ★ **The GE2021 contracts.**  Gadgets the program never calls get `False`. -/
def K : String → Contract
  | "cuccaroMAJ" | "cuccaroUMA" =>
      ⟨fun e o ↦ o = 0 ∧ preCell Q (val e "a") (val e "b") (val e "cin"), fun _ ↦ 0⟩
  | "hadamards" => ⟨fun e o ↦ o = 0 ∧ val e "base" + val e "n" ≤ Q, fun _ ↦ 0⟩
  | "cPrepMasked" =>
      ⟨fun e o ↦ o = 0 ∧ preMasked Q (val e "ctrlIdx") (val e "addBase") (val e "n"), fun _ ↦ 0⟩
  | "cPrepConst" => ⟨fun e o ↦ o = 0 ∧ val e "addBase" + val e "n" ≤ Q, fun _ ↦ 0⟩
  | "cxCascade" =>
      ⟨fun e o ↦ o = 0 ∧ preCascade Q (val e "n") (val e "cStride") (val e "cBase")
        (val e "tStride") (val e "tBase"), fun _ ↦ 0⟩
  | "copyWindowTo" =>
      ⟨fun e o ↦ o = 0 ∧ preCopy Q (val e "w") (val e "yBase") (val e "j") (val e "addrBase"),
        fun _ ↦ 0⟩
  | "powerProduct" =>
      ⟨fun e o ↦ o = 0 ∧ prePP Q (val e "k") (val e "addrBase") (val e "ppBase"), fun _ ↦ 0⟩
  | "powerProductRelease" =>
      ⟨fun e o ↦ o = 0 ∧ prePPR Q D (val e "k") (val e "addrBase") (val e "ppBase") (val e "cb"),
        fun _ ↦ 0⟩
  | "maskedPhaseParity" =>
      ⟨fun e o ↦ o = 0 ∧ preParity Q D (val e "W") (val e "kL") (val e "kH") (val e "ppLow")
        (val e "ppHigh") (val e "cb"), fun _ ↦ 0⟩
  | "gIdealIQFTRead" =>
      ⟨fun e o ↦ o = 0 ∧ val e "expWire" + val e "m" * val e "wExp" + val e "wExp" ≤ Q,
        fun _ ↦ 0⟩
  | "gExpAllMeasure" =>
      ⟨fun e o ↦ o = 0 ∧ preExpMeas Q D (val e "wExp") (val e "expWire") (val e "numMults")
        (val e "cb"), fun _ ↦ 0⟩
  | "readout" =>
      ⟨fun e o ↦ o = 0 ∧ preReadout Q D (val e "bits") (val e "gSep") (val e "pieceLen")
        (val e "pBase") (val e "wBase") (val e "numMults") (val e "cb"), fun _ ↦ 0⟩
  | "relocMajChain" | "relocUmaChainRev" =>
      ⟨fun e o ↦ o = 0 ∧ preAdder Q (val e "n") (val e "accBase") (val e "addBase"), fun _ ↦ 1⟩
  | "accYSwapG" =>
      ⟨fun e o ↦ o = 0 ∧ preCascade Q (val e "bits") (val e "aStride") (val e "aBase")
        (val e "yStride") (val e "yBase"), fun _ ↦ 1⟩
  | "gIdealIQFT" =>
      ⟨fun e o ↦ o = 0 ∧ val e "expWire" + val e "nE" ≤ Q, fun _ ↦ 1⟩
  | "ge2021UnlookPhaseup" =>
      ⟨fun e o ↦ o = 0 ∧ prePhaseup Q D (val e "W") (val e "posBase") (val e "posStride")
        (val e "segLen") (val e "segStride") (val e "kL") (val e "kH") (val e "ppLow")
        (val e "ppHigh") (val e "cb"), fun _ ↦ 1⟩
  | "relocAdder" =>
      ⟨fun e o ↦ o = 0 ∧ preAdder Q (val e "n") (val e "accBase") (val e "addBase"), fun _ ↦ 2⟩
  | "ge2021Unlookup" =>
      ⟨fun e o ↦ o = 0 ∧ preUnlookup Q D (val e "W") (val e "posBase") (val e "posStride")
        (val e "segLen") (val e "segStride") (val e "w") (val e "addrBase") (val e "ppLow")
        (val e "ppHigh") (val e "cb"), fun _ ↦ 2⟩
  | "ctrlAddConst" =>
      ⟨fun e o ↦ o = 0 ∧ preAdder Q (val e "bits") (val e "accBase") (val e "addBase") ∧
        preMasked Q (val e "ctrlIdx") (val e "addBase") (val e "bits"), fun _ ↦ 3⟩
  | "addConstInto" =>
      ⟨fun e o ↦ o = 0 ∧ preAdder Q (val e "bits") (val e "accBase") (val e "addBase"), fun _ ↦ 3⟩
  | "gRunwayAdd" =>
      ⟨fun e o ↦ o = 0 ∧ preRunwayAdd Q (val e "bits") (val e "gSep") (val e "pieceLen")
        (val e "runBase") (val e "outBase"), fun _ ↦ 3⟩
  | "mulAccConst" =>
      ⟨fun e o ↦ o = 0 ∧ preMulAcc Q (val e "bits") (val e "srcBase") (val e "accBase")
        (val e "addBase"), fun _ ↦ 4⟩
  | "mulAccConstLow" =>
      ⟨fun e o ↦ o = 0 ∧ preMulAccLow Q (val e "bits") (val e "low") (val e "srcBase")
        (val e "accBase") (val e "addBase"), fun _ ↦ 4⟩
  | "mulFromLowConst" =>
      ⟨fun e o ↦ o = 0 ∧ preMulFromLow Q (val e "bits") (val e "low") (val e "regBase")
        (val e "accBase") (val e "addBase"), fun _ ↦ 5⟩
  | "cosetPrepFromZero" =>
      ⟨fun e o ↦ o = 0 ∧ preMulFromLow Q (val e "bits") (val e "cm") (val e "regBase")
        (val e "accBase") (val e "addBase"), fun _ ↦ 6⟩
  | "unaryQROMSegCoh" =>
      ⟨fun e o ↦ o = 0 ∧ preQROM Q D (val e "d") (val e "W") (val e "addrBase") (val e "ancBase")
        (val e "posBase") (val e "posStride") (val e "segLen") (val e "segStride") (val e "ctrl")
        (val e "cb"), fun e ↦ val e "d"⟩
  | "gLaRunwayAt" =>
      ⟨fun e o ↦ o = 0 ∧ preRunwayAt Q D (val e "w") (val e "W") (val e "bits") (val e "gSep")
        (val e "pieceLen") (val e "addrBase") (val e "ancBase") (val e "ppLow") (val e "ppHigh")
        (val e "runBase") (val e "outBase") (val e "ctrl") (val e "cb"), fun e ↦ val e "w" + 4⟩
  | "gLaRwAtLoaded" =>
      ⟨fun e o ↦ o = 0 ∧ preLaRwAt Q D (val e "wExp") (val e "wMul") (val e "W") (val e "bits")
        (val e "gSep") (val e "pieceLen") (val e "srcBase") (val e "tgtBase") (val e "outBase")
        (val e "addrZone")
        (val e "eBase") (val e "eWin") (val e "ctrl") (val e "cb"),
        fun e ↦ val e "wExp" + val e "wMul" + 5⟩
  | "gMultiplyAddRwLoaded" =>
      ⟨fun e o ↦ o = 0 ∧ preMulAdd Q D (val e "wExp") (val e "wMul") (val e "W") (val e "bits")
        (val e "gSep") (val e "pieceLen") (val e "pBase") (val e "wBase") (val e "outBase")
        (val e "addrZone")
        (val e "eBase") (val e "eWin") (val e "numWinMul") (val e "ctrl") (val e "cb"),
        fun e ↦ val e "wExp" + val e "wMul" + 6⟩
  | "gMultiplicationRwLoaded" =>
      ⟨fun e o ↦ o = 0 ∧ preMult Q D (val e "wExp") (val e "wMul") (val e "W") (val e "bits")
        (val e "gSep") (val e "pieceLen") (val e "pBase") (val e "wBase") (val e "outBase")
        (val e "addrZone")
        (val e "eBase") (val e "eWin") (val e "numWinMul") (val e "ctrl") (val e "cb"),
        fun e ↦ val e "wExp" + val e "wMul" + 7⟩
  | "gModExpIdealLoaded" =>
      ⟨fun e o ↦ o = 0 ∧ preModExp Q D (val e "wExp") (val e "wMul") (val e "W") (val e "bits")
        (val e "gSep") (val e "pieceLen") (val e "pBase") (val e "wBase") (val e "outBase")
        (val e "addrZone")
        (val e "expWire") (val e "numMults") (val e "numWinMul") (val e "ctrl") (val e "cb"),
        fun e ↦ val e "wExp" + val e "wMul" + 8⟩
  | "geCopyFoldedWindow" =>
      ⟨fun e o ↦ o = 0 ∧ preCopyFolded Q (val e "bits") (val e "gSep") (val e "pieceLen")
        (val e "R") (val e "wMul") (val e "addrBase"), fun _ ↦ 0⟩
  | "geShiftUp" =>
      ⟨fun e o ↦ o = 0 ∧ preShiftUp Q (val e "n") (val e "s") (val e "base"), fun _ ↦ 2⟩
  | "geSubRunway" =>
      ⟨fun e o ↦ o = 0 ∧ preSubRunway Q (val e "n") (val e "cm") (val e "rBase") (val e "uBase")
        (val e "addBase"), fun _ ↦ 3⟩
  | "geFoldOne" | "geUnfoldOne" =>
      ⟨fun e o ↦ o = 0 ∧ preFoldOne Q (val e "cm") (val e "rBase") (val e "accBase") (val e "zPos")
        (val e "addBase"), fun _ ↦ 3⟩
  | "geInsertRunway" =>
      ⟨fun e o ↦ o = 0 ∧ val e "p" + 1 < pieces (val e "bits") (val e "gSep") ∧
        preInsert Q (val e "bits") (val e "cm") (val e "gSep") (val e "regBase") (val e "addBase"),
        fun _ ↦ 4⟩
  | "geFoldRunways" | "geUnfoldRunways" =>
      ⟨fun e o ↦ o = 0 ∧ preFold Q (val e "bits") (val e "gSep") (val e "pieceLen") (val e "R")
        (val e "outBase"), fun _ ↦ 4⟩
  | "geInsertRunways" =>
      ⟨fun e o ↦ o = 0 ∧ preInsert Q (val e "bits") (val e "cm") (val e "gSep") (val e "regBase")
        (val e "addBase"), fun _ ↦ 5⟩
  | "gePrepareRunways" =>
      ⟨fun e o ↦ o = 0 ∧ preMulFromLow Q (val e "bits" + val e "cm") (val e "cm") (val e "regBase")
        (val e "accBase") (val e "addBase") ∧
        preInsert Q (val e "bits") (val e "cm") (val e "gSep") (val e "regBase") (val e "addBase"),
        fun _ ↦ 7⟩
  | _ => ⟨fun _ _ ↦ False, fun _ ↦ 0⟩

variable (ae : ArrEnv)

/-! ## The obligations -/

/-- ★ **A gadget meets its contract**: its body is admitted under its precondition, every call
in it discharged by the callee's contract below the gadget's rank. -/
def GadgetOK (g : String) : Prop :=
  ∀ d, GadgetEnv.find geSourceGadgets g = some d → ∀ R, dict d.body = some R → ∀ env off,
    (K Q D g).pre env off →
      AdmitL (CallK geSourceGadgets ae (K Q D) ((K Q D g).rank env)) (SynthOK D ae) D ae env off R

/-- ★ **A call site from the callee's formals**: the precondition and rank read at the callee's
environment, where each formal is bound to its evaluated argument. -/
theorem callK_intro {g : String} (ps : List String)
    (hps : ∀ d, GadgetEnv.find geSourceGadgets g = some d → d.params = ps)
    (hex : ∃ d, GadgetEnv.find geSourceGadgets g = some d) (hrev : isRev g = false)
    {as : List GExpr} (hlen : ps.length = as.length) {r : Nat} {env : VarEnv}
    (hpre : (K Q D g).pre (ps.zip (as.map (fun e ↦ e.eval env ae)) ++ env) 0)
    (hr : (K Q D g).rank (ps.zip (as.map (fun e ↦ e.eval env ae)) ++ env) < r) :
    CallK geSourceGadgets ae (K Q D) r g as (.gen (.var "#i")) env 0 := by
  obtain ⟨d, hd⟩ := hex
  have hp := hps d hd
  refine ⟨d, hd, hrev, by rw [hp, hlen], rfl, ?_, ?_⟩
  · simpa only [calleeEnv, hp] using hpre
  · simpa only [calleeEnv, hp] using hr

/-! ## Proof tactics -/


open FormalRV.Audit.GidneyEkera2021.Compilation

theorem params_of {g : String} {ps : List String}
    (h : (GadgetEnv.find geSourceGadgets g).map (·.params) = some ps) :
    ∀ d, GadgetEnv.find geSourceGadgets g = some d → d.params = ps := by
  intro d hd
  rw [hd] at h
  simpa using h

set_option hygiene false in
/-- Unfold a gadget: find it, compute its IR, and read its precondition. -/
scoped macro "gadget_intro" : tactic => `(tactic| (
  intro d hd R hR env off hpre
  simp only [geSourceGadgets, GadgetEnv.find, List.find?] at hd
  simp at hd
  subst hd
  simp [dict, fuse] at hR
  subst hR
  simp only [K, val, FormalRV.Symbolic.ScalarEnv.get_varEnv, preCell, preAdder,
      preMasked, preCascade, preMulAcc, preMulAccLow, preMulFromLow, preCopy, prePP, prePPR,
      preFlips, preParity,
      prePhaseup, preUnlookup, preQROM, Runway, preRunwayAt, preRunwayAdd, preLaRwAt,
      Geo, preMulAdd, preMult, preModExp, preExpMeas, preReadout, Disj, pos, span, zone, pieces,
      regW, preShiftUp, preSubRunway, preInsert, preFoldOne, preFold, preCopyFolded] at hpre ⊢))

set_option hygiene false in
/-- Discharge a call site by the callee's contract, leaving its precondition and rank. -/
scoped macro "call_k" ps:term : tactic => `(tactic| (
  refine callK_intro Q D ae $ps (params_of rfl) ⟨_, rfl⟩ (by decide) rfl ?_ ?_ <;>
    simp only [K, val, FormalRV.Symbolic.ScalarEnv.get_varEnv, List.map, List.zip,
      List.zipWith, List.cons_append, List.nil_append, List.find?, nexpr_eval, preCell, preAdder,
      preMasked, preCascade, preMulAcc, preMulAccLow, preMulFromLow, preCopy, prePP, prePPR,
      preFlips, preParity,
      prePhaseup, preUnlookup, preQROM, Runway, preRunwayAt, preRunwayAdd, preLaRwAt,
      Geo, preMulAdd, preMult, preModExp, preExpMeas, preReadout, Disj, pos, span, zone, pieces,
      regW, preShiftUp, preSubRunway, preInsert, preFoldOne, preFold, preCopyFolded] <;>
    simp))

set_option hygiene false in
/-- The value of a name in the gadget's environment `env`, as `simp` leaves it. -/
scoped macro "lk " s:str : term =>
  `((Option.map (fun x => x.2) (List.find? (fun p => p.1 == $s) env)).getD 0)

/-- A leaf run passes the run and backend checks: arithmetic, then the backend by evaluation. -/
scoped macro "leaf_ok" : tactic => `(tactic| (
  refine Or.inl ⟨?_, by decide⟩
  repeat' apply And.intro
  all_goals (pow_pos; omega)))

set_option hygiene false in
/-- A call site by the callee's contract, the callee's formals computed by evaluation. -/
scoped macro "callk" : tactic => `(tactic| (
  refine callK_intro Q D ae _ (params_of rfl) ⟨_, rfl⟩ (by decide) rfl ?_ ?_ <;>
    simp only [K, val, FormalRV.Symbolic.ScalarEnv.get_varEnv, List.map, List.zip,
      List.zipWith, List.cons_append, List.nil_append, List.find?, nexpr_eval, preCell, preAdder,
      preMasked, preCascade, preMulAcc, preMulAccLow, preMulFromLow, preCopy, prePP, prePPR,
      preFlips, preParity,
      prePhaseup, preUnlookup, preQROM, Runway, preRunwayAt, preRunwayAdd, preLaRwAt,
      Geo, preMulAdd, preMult, preModExp, preExpMeas, preReadout, Disj, pos, span, zone, pieces,
      regW, preShiftUp, preSubRunway, preInsert, preFoldOne, preFold, preCopyFolded] <;>
    simp))

/-- Split the obligations: conjunctions, binders, leaf runs by the run and backend checks, and
arithmetic by `omega` (with every power of two known positive).  Call sites are left open. -/
scoped macro "obl" : tactic => `(tactic| (
  repeat' (first
    | (refine Or.inl ⟨?_, by decide⟩)
    | apply And.intro
    | intro)
  all_goals (try (pow_pos; omega))))

/-- `obl`, then every remaining call site by its callee's contract. -/
scoped macro "auto_adm" : tactic => `(tactic| (obl; all_goals (try (callk; all_goals obl))))

end FormalRV.Audit.GidneyEkera2021.Compilation.Admission
