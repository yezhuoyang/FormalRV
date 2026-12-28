import FormalRV.Audit.CainXu2026.Semantic.Compilation.ArtifactIsTheCompilation
import FormalRV.Audit.SharedGadgets.Semantic.Compilation.Admission.Preconditions

/-!
# CainXu2026 admission contracts

One `Contract` per gadget of `CainXu2026.prog`: a precondition on its formals, and a rank that
bounds its call depth.  `Q` is the quantum width (every gate and measured qubit lies below it)
and `D` the data width (every record lies in `[Q, D)`).  Every call is identity-placed, so every
precondition fixes the placement offset to `0`.
-/

set_option autoImplicit false

namespace FormalRV.Audit.CainXu2026.Compilation.Admission

open FormalRV.Shor.Program.GateLang FormalRV.QParamPPM FormalRV.Descent.Passes
open FormalRV.Descent.Passes.Admission FormalRV.Audit.SharedGadgets.Admission
open FormalRV.Audit.CainXu2026.Compilation (cxSourceGadgets)

/-- The records one runway lookup-add writes, in the shape the program text evaluates to. -/
def span (w W : Nat) : Nat :=
  2 ^ w - 1 + W + 2 ^ (w / 2) - w / 2 - 1 + 2 ^ (w - w / 2) - (w - w / 2) - 1

variable (Q D : Nat)

/-! ## Preconditions -/

/-! ### The decoded lookup -/

/-- The copy fan and its inverse: `d` address wires, and `2^d − 1` copy wires at `cB`. -/
def preCopies (d ab cB : Nat) : Prop :=
  ab + d ≤ Q ∧ cB + (2 ^ d - 1) ≤ Q ∧ Disj ab d cB (2 ^ d - 1)

/-- One level: the flags `[fB, fB + 2^(j+1))` and the level's copies
`[cB + 2^j − 1, cB + 2^(j+1) − 1)`, on either side of each other. -/
def preLevel (j fB cB : Nat) : Prop :=
  fB + 2 ^ (j + 1) ≤ Q ∧ cB + 2 ^ (j + 1) - 1 ≤ Q ∧
    (fB + 2 ^ (j + 1) ≤ cB + 2 ^ j - 1 ∨ cB + 2 ^ (j + 1) - 1 ≤ fB)

/-- The measured inverse of a level, with its `2^j` records. -/
def preUnlevel (j fB cB cb : Nat) : Prop := preLevel Q j fB cB ∧ Q ≤ cb ∧ cb + 2 ^ j ≤ D

/-- The table write: `2^d` flags, each position off the flags. -/
def preWrite (d W fB pb ps sl ss : Nat) : Prop :=
  fB + 2 ^ d ≤ Q ∧ ∀ j < W, pos pb ps sl ss j < Q ∧ Disj (pos pb ps sl ss j) 1 fB (2 ^ d)

/-- The decoded lookup: the address, the `2^(d+1) − 1` flag and copy wires at `fB`, the control,
the positions, and `2^d − 1` records. -/
def preDecQROM (d W ab fB pb ps sl ss ctrl cb : Nat) : Prop :=
  ctrl < Q ∧ ab + d ≤ Q ∧ fB + (2 ^ (d + 1) - 1) ≤ Q ∧ Disj ab d fB (2 ^ (d + 1) - 1) ∧
    Disj ctrl 1 fB (2 ^ (d + 1) - 1) ∧
    (∀ j < W, pos pb ps sl ss j < Q ∧ Disj (pos pb ps sl ss j) 1 fB (2 ^ (d + 1) - 1)) ∧
    Q ≤ cb ∧ cb + (2 ^ d - 1) ≤ D

/-- The phase fixup: address, the two phase-product registers, the positions, and `W` records. -/
def prePhaseFix (W pb ps sl ss w ab lo hi cb : Nat) : Prop :=
  2 ≤ w ∧ ab + w ≤ lo ∧ lo + 2 ^ (w / 2) ≤ hi ∧ hi + 2 ^ (w - w / 2) ≤ Q ∧
    (∀ j < W, pos pb ps sl ss j < Q) ∧ Q ≤ cb ∧ cb + W ≤ D

def preUnlookupC (W pb ps sl ss w ab lo hi cb : Nat) : Prop :=
  prePhaseFix Q D W pb ps sl ss w ab lo hi cb ∧
    cb + W + 2 ^ (w / 2) - w / 2 - 1 + 2 ^ (w - w / 2) - (w - w / 2) - 1 ≤ D

/-! ### The carry-lookahead adder, stride one -/

def preB (n qb st : Nat) : Prop := st = 1 ∧ qb + n ≤ Q

def preBZ (n qb st qz : Nat) : Prop := st = 1 ∧ qb + n ≤ Q ∧ qz + n ≤ Q ∧ Disj qb n qz n

def preAB (n qa qb st : Nat) : Prop := st = 1 ∧ qa + n ≤ Q ∧ qb + n ≤ Q ∧ Disj qa n qb n

def preABZ (n qa qb st qz : Nat) : Prop :=
  preAB Q n qa qb st ∧ qz + n + 1 ≤ Q ∧ Disj qa n qz (n + 1) ∧ Disj qb n qz (n + 1)

def preBX (n qb st qx : Nat) : Prop := st = 1 ∧ qb + n ≤ Q ∧ qx + n ≤ Q ∧ Disj qb n qx n

def preBZX (n qb st qz qx : Nat) : Prop :=
  st = 1 ∧ qb + n ≤ Q ∧ qz + n + 1 ≤ Q ∧ qx + n ≤ Q ∧ Disj qb n qz (n + 1) ∧ Disj qb n qx n ∧
    Disj qz (n + 1) qx n

def preABZX (n qa qb st qz qx : Nat) : Prop :=
  preBZX Q n qb st qz qx ∧ qa + n ≤ Q ∧ Disj qa n qb n ∧ Disj qa n qz (n + 1) ∧ Disj qa n qx n

def prePieceC (n acc add qanc : Nat) : Prop :=
  2 ≤ n ∧ acc + n ≤ Q ∧ add + n ≤ Q ∧ Disj acc n add n ∧ qanc + (2 * n + 1) ≤ Q ∧
    Disj acc n qanc (2 * n + 1) ∧ Disj add n qanc (2 * n + 1)

/-- The runway layout: `gSep = pieceLen = bits`, one piece. -/
def Runway (W bits gSep pieceLen : Nat) : Prop :=
  gSep = bits ∧ pieceLen = bits ∧ 2 < bits ∧ W ≤ bits

def preRunwayAddC (bits gSep pieceLen rb anz : Nat) : Prop :=
  gSep = bits ∧ pieceLen = bits ∧ 2 < bits ∧ rb + (2 * bits + 1) ≤ anz ∧
    anz + (2 * bits + 1) ≤ Q

/-! ### The lookup-add chain -/

def preRunwayAtC (w W bits gSep pieceLen ab anc lo hi rb anz ctrl cb : Nat) : Prop :=
  Runway W bits gSep pieceLen ∧ 2 ≤ w ∧ 2 ^ (w + 1) - 1 ≤ 2 * bits + 1 ∧ anc = ab + w ∧
    lo = ab + 2 * w ∧ hi = lo + 2 ^ (w / 2) ∧
    hi + 2 ^ (w - w / 2) ≤ ctrl ∧ rb + (2 * bits + 1) ≤ anz ∧ anz + (2 * bits + 1) ≤ ab ∧
    ctrl < Q ∧ Q ≤ cb ∧ cb + span w W ≤ D

def preLaAtC (wExp wMul W bits gSep pieceLen src tgt anz zn eb ew k ctrl cb : Nat) : Prop :=
  Runway W bits gSep pieceLen ∧ 2 ≤ wExp + wMul ∧ 2 ^ (wExp + wMul + 1) - 1 ≤ 2 * bits + 1 ∧
    src + k * wMul + wMul ≤ anz ∧
    tgt + (2 * bits + 1) ≤ anz ∧ anz + (2 * bits + 1) ≤ zn ∧
    zn + k * zone (wExp + wMul) + zone (wExp + wMul) ≤ eb ∧
    eb + ew * wExp + wExp ≤ ctrl ∧ ctrl < Q ∧ Q ≤ cb ∧ cb + span (wExp + wMul) W ≤ D

/-- The multiplication layout: two work registers, the adder ancillas (which hold the decoded
lookup's flags and copies), then `nw` address zones, then the exponent window, all below the
control. -/
def GeoC (wExp wMul W bits gSep pieceLen pB wB anz zn eb ew nw ctrl : Nat) : Prop :=
  Runway W bits gSep pieceLen ∧ 2 ≤ wExp + wMul ∧ 2 ^ (wExp + wMul + 1) - 1 ≤ 2 * bits + 1 ∧
    pB + (2 * bits + 1) ≤ wB ∧
    wB + (2 * bits + 1) ≤ anz ∧ anz + (2 * bits + 1) ≤ zn ∧ nw * wMul ≤ 2 * bits + 1 ∧
    zn + nw * zone (wExp + wMul) ≤ eb ∧ eb + ew * wExp + wExp ≤ ctrl ∧ ctrl < Q

def preMulAddC (wExp wMul W bits gSep pieceLen pB wB anz zn eb ew nw ctrl cb : Nat) : Prop :=
  GeoC Q wExp wMul W bits gSep pieceLen pB wB anz zn eb ew nw ctrl ∧ Q ≤ cb ∧
    cb + nw * span (wExp + wMul) W ≤ D

def preMultC (wExp wMul W bits gSep pieceLen pB wB anz zn eb ew nw ctrl cb : Nat) : Prop :=
  GeoC Q wExp wMul W bits gSep pieceLen pB wB anz zn eb ew nw ctrl ∧ Q ≤ cb ∧
    cb + 2 * nw * span (wExp + wMul) W ≤ D

def preModExpC (wExp wMul W bits gSep pieceLen pB wB anz zn ew nm nw ctrl cb : Nat) : Prop :=
  Runway W bits gSep pieceLen ∧ 2 ≤ wExp + wMul ∧ 2 ^ (wExp + wMul + 1) - 1 ≤ 2 * bits + 1 ∧
    pB + (2 * bits + 1) ≤ wB ∧
    wB + (2 * bits + 1) ≤ anz ∧ anz + (2 * bits + 1) ≤ zn ∧ nw * wMul ≤ 2 * bits + 1 ∧
    zn + nw * zone (wExp + wMul) ≤ ew ∧ ew + nm * wExp ≤ ctrl ∧ ctrl < Q ∧ Q ≤ cb ∧
    cb + nm * (2 * nw * span (wExp + wMul) W) ≤ D

def preExpMeas (wExp ew rb nm cb : Nat) : Prop :=
  ew + nm * wExp ≤ rb ∧ rb + nm * wExp ≤ Q ∧ Q ≤ cb ∧ cb + nm * wExp ≤ D

/-! ## The contract table -/

/-- **The CainXu2026 contracts.**  Gadgets the program never calls get `False`. -/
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
  | "cxIQFTRead" =>
      ⟨fun e o ↦ o = 0 ∧ val e "expWire" + val e "m" * val e "wExp" + val e "wExp" ≤ Q,
        fun _ ↦ 0⟩
  | "cxExpMeasure" =>
      ⟨fun e o ↦ o = 0 ∧ preExpMeas Q D (val e "wExp") (val e "expWire") (val e "recBase")
        (val e "numMults") (val e "cb"), fun _ ↦ 0⟩
  | "qclaInitG" =>
      ⟨fun e o ↦ o = 0 ∧ preABZ Q (val e "n") (val e "qa") (val e "qb") (val e "st") (val e "qz"),
        fun _ ↦ 0⟩
  | "qclaInitP" =>
      ⟨fun e o ↦ o = 0 ∧ preAB Q (val e "n") (val e "qa") (val e "qb") (val e "st"), fun _ ↦ 0⟩
  | "qclaPLevel" =>
      ⟨fun e o ↦ o = 0 ∧ 1 ≤ val e "s" ∧ preBX Q (val e "n") (val e "qb") (val e "st")
        (val e "qx"), fun _ ↦ 0⟩
  | "qclaGLevel" =>
      ⟨fun e o ↦ o = 0 ∧ 1 ≤ val e "s" ∧
        preBZX Q (val e "n") (val e "qb") (val e "st") (val e "qz") (val e "qx"), fun _ ↦ 0⟩
  | "qclaCLevel" =>
      ⟨fun e o ↦ o = 0 ∧ preBZX Q (val e "n") (val e "qb") (val e "st") (val e "qz") (val e "qx"),
        fun _ ↦ 0⟩
  | "qclaSumIn" =>
      ⟨fun e o ↦ o = 0 ∧ preBZ Q (val e "n") (val e "qb") (val e "st") (val e "qz"), fun _ ↦ 0⟩
  | "qclaNotB" => ⟨fun e o ↦ o = 0 ∧ preB Q (val e "n") (val e "qb") (val e "st"), fun _ ↦ 0⟩
  | "qclaPRounds" | "qclaPRoundsInv" =>
      ⟨fun e o ↦ o = 0 ∧ preBX Q (val e "n") (val e "qb") (val e "st") (val e "qx"), fun _ ↦ 1⟩
  | "qclaGRounds" | "qclaGRoundsInv" | "qclaCRounds" | "qclaCRoundsInv" =>
      ⟨fun e o ↦ o = 0 ∧ preBZX Q (val e "n") (val e "qb") (val e "st") (val e "qz") (val e "qx"),
        fun _ ↦ 1⟩
  | "relocMajChain" | "relocUmaChainRev" =>
      ⟨fun e o ↦ o = 0 ∧ preAdder Q (val e "n") (val e "accBase") (val e "addBase"), fun _ ↦ 1⟩
  | "accYSwapG" =>
      ⟨fun e o ↦ o = 0 ∧ preCascade Q (val e "bits") (val e "aStride") (val e "aBase")
        (val e "yStride") (val e "yBase"), fun _ ↦ 1⟩
  | "cxIQFT" =>
      ⟨fun e o ↦ o = 0 ∧ val e "expWire" + val e "nE" ≤ Q, fun _ ↦ 1⟩
  | "cxPhaseFixup" =>
      ⟨fun e o ↦ o = 0 ∧ prePhaseFix Q D (val e "W") (val e "posBase") (val e "posStride")
        (val e "segLen") (val e "segStride") (val e "w") (val e "addrBase") (val e "ppLow")
        (val e "ppHigh") (val e "cb"), fun _ ↦ 1⟩
  | "qclaCarry" | "qclaCarryInv" =>
      ⟨fun e o ↦ o = 0 ∧ preBZX Q (val e "n") (val e "qb") (val e "st") (val e "qz") (val e "qx"),
        fun _ ↦ 2⟩
  | "relocAdder" =>
      ⟨fun e o ↦ o = 0 ∧ preAdder Q (val e "n") (val e "accBase") (val e "addBase"), fun _ ↦ 2⟩
  | "cxUnlookup" =>
      ⟨fun e o ↦ o = 0 ∧ preUnlookupC Q D (val e "W") (val e "posBase") (val e "posStride")
        (val e "segLen") (val e "segStride") (val e "w") (val e "addrBase") (val e "ppLow")
        (val e "ppHigh") (val e "cb"), fun _ ↦ 2⟩
  | "qclaComputeInv" =>
      ⟨fun e o ↦ o = 0 ∧ 1 ≤ val e "n" ∧ preABZX Q (val e "n") (val e "qa") (val e "qb")
        (val e "st") (val e "qz") (val e "qx"), fun _ ↦ 3⟩
  | "ctrlAddConst" =>
      ⟨fun e o ↦ o = 0 ∧ preAdder Q (val e "bits") (val e "accBase") (val e "addBase") ∧
        preMasked Q (val e "ctrlIdx") (val e "addBase") (val e "bits"), fun _ ↦ 3⟩
  | "addConstInto" =>
      ⟨fun e o ↦ o = 0 ∧ preAdder Q (val e "bits") (val e "accBase") (val e "addBase"), fun _ ↦ 3⟩
  | "qclaInPlace" =>
      ⟨fun e o ↦ o = 0 ∧ 2 ≤ val e "n" ∧ preABZX Q (val e "n") (val e "qa") (val e "qb")
        (val e "st") (val e "qz") (val e "qx"), fun _ ↦ 4⟩
  | "mulAccConst" =>
      ⟨fun e o ↦ o = 0 ∧ preMulAcc Q (val e "bits") (val e "srcBase") (val e "accBase")
        (val e "addBase"), fun _ ↦ 4⟩
  | "mulAccConstLow" =>
      ⟨fun e o ↦ o = 0 ∧ preMulAccLow Q (val e "bits") (val e "low") (val e "srcBase")
        (val e "accBase") (val e "addBase"), fun _ ↦ 4⟩
  | "qclaPieceAddC" =>
      ⟨fun e o ↦ o = 0 ∧ prePieceC Q (val e "n") (val e "accBase") (val e "addBase")
        (val e "qanc"), fun _ ↦ 5⟩
  | "mulFromLowConst" =>
      ⟨fun e o ↦ o = 0 ∧ preMulFromLow Q (val e "bits") (val e "low") (val e "regBase")
        (val e "accBase") (val e "addBase"), fun _ ↦ 5⟩
  | "qclaRunwayAddC" =>
      ⟨fun e o ↦ o = 0 ∧ preRunwayAddC Q (val e "bits") (val e "gSep") (val e "pieceLen")
        (val e "runBase") (val e "ancBase"), fun _ ↦ 6⟩
  | "cosetPrepFromZero" =>
      ⟨fun e o ↦ o = 0 ∧ preMulFromLow Q (val e "bits") (val e "cm") (val e "regBase")
        (val e "accBase") (val e "addBase"), fun _ ↦ 6⟩
  | "decQROMCopies" | "decQROMCopiesInv" =>
      ⟨fun e o ↦ o = 0 ∧ preCopies Q (val e "d") (val e "addrBase") (val e "cBase"), fun _ ↦ 0⟩
  | "decQROMLevel" =>
      ⟨fun e o ↦ o = 0 ∧ preLevel Q (val e "j") (val e "fBase") (val e "cBase"), fun _ ↦ 0⟩
  | "decQROMUnlevel" =>
      ⟨fun e o ↦ o = 0 ∧ preUnlevel Q D (val e "j") (val e "fBase") (val e "cBase") (val e "cb"),
        fun _ ↦ 0⟩
  | "decQROMWrite" =>
      ⟨fun e o ↦ o = 0 ∧ preWrite Q (val e "d") (val e "W") (val e "fBase") (val e "posBase")
        (val e "posStride") (val e "segLen") (val e "segStride"), fun _ ↦ 0⟩
  | "decodedQROMSegCoh" =>
      ⟨fun e o ↦ o = 0 ∧ preDecQROM Q D (val e "d") (val e "W") (val e "addrBase") (val e "fBase")
        (val e "posBase") (val e "posStride") (val e "segLen") (val e "segStride")
        (val e "ctrlIdx") (val e "cb"), fun _ ↦ 1⟩
  | "cxLaRunwayAt" =>
      ⟨fun e o ↦ o = 0 ∧ preRunwayAtC Q D (val e "w") (val e "W") (val e "bits") (val e "gSep")
        (val e "pieceLen") (val e "addrBase") (val e "ancBase") (val e "ppLow") (val e "ppHigh")
        (val e "runBase") (val e "anzBase") (val e "ctrlIdx") (val e "cb"),
        fun e ↦ val e "w" + 7⟩
  | "cxLaAt" =>
      ⟨fun e o ↦ o = 0 ∧ preLaAtC Q D (val e "wExp") (val e "wMul") (val e "W") (val e "bits")
        (val e "gSep") (val e "pieceLen") (val e "srcBase") (val e "tgtBase") (val e "anzBase")
        (val e "addrZone") (val e "eBase") (val e "eWin") (val e "k") (val e "ctrlIdx")
        (val e "cb"), fun e ↦ val e "wExp" + val e "wMul" + 8⟩
  | "cxMultiplyAdd" =>
      ⟨fun e o ↦ o = 0 ∧ preMulAddC Q D (val e "wExp") (val e "wMul") (val e "W") (val e "bits")
        (val e "gSep") (val e "pieceLen") (val e "pBase") (val e "wBase") (val e "anzBase")
        (val e "addrZone") (val e "eBase") (val e "eWin") (val e "numWinMul") (val e "ctrlIdx")
        (val e "cb"), fun e ↦ val e "wExp" + val e "wMul" + 9⟩
  | "cxMultiplication" =>
      ⟨fun e o ↦ o = 0 ∧ preMultC Q D (val e "wExp") (val e "wMul") (val e "W") (val e "bits")
        (val e "gSep") (val e "pieceLen") (val e "pBase") (val e "wBase") (val e "anzBase")
        (val e "addrZone") (val e "eBase") (val e "eWin") (val e "numWinMul") (val e "ctrlIdx")
        (val e "cb"), fun e ↦ val e "wExp" + val e "wMul" + 10⟩
  | "cxModExp" =>
      ⟨fun e o ↦ o = 0 ∧ preModExpC Q D (val e "wExp") (val e "wMul") (val e "W") (val e "bits")
        (val e "gSep") (val e "pieceLen") (val e "pBase") (val e "wBase") (val e "anzBase")
        (val e "addrZone") (val e "eBase") (val e "numMults") (val e "numWinMul")
        (val e "ctrlIdx") (val e "cb"), fun e ↦ val e "wExp" + val e "wMul" + 11⟩
  | _ => ⟨fun _ _ ↦ False, fun _ ↦ 0⟩

variable (ae : ArrEnv)

/-! ## The obligations -/

/-- **A gadget meets its contract**: its body is admitted under its precondition, every call
in it discharged by the callee's contract below the gadget's rank. -/
abbrev GadgetOK (g : String) : Prop := GadgetK cxSourceGadgets (SynthOK D ae) D ae (K Q D) g

attribute [admission] span preCopies preLevel preUnlevel preWrite preDecQROM prePhaseFix
  preUnlookupC preB preBZ preAB preABZ preBX preBZX preABZX prePieceC Runway preRunwayAddC
  preRunwayAtC preLaAtC GeoC preMulAddC preMultC preModExpC preExpMeas K
attribute [admission_library] cxSourceGadgets

end FormalRV.Audit.CainXu2026.Compilation.Admission
